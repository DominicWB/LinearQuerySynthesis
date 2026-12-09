import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aa.RBMath

set_option autoImplicit false

/-!
Exact heap effect (`iterB_run`), work and fit of one restoring step on the state `R ++ Y` at the top of
the heap: it pushes `T`, `D`, the borrow chain, `R' = T - q D` and `Y' = 2 Y + q`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5aa

open Exec Gen W5q

theorem heapAt_top {b H l : List ℤ} {a : ℕ} (ha : a = H.length) : HeapAt ⟨b, H ++ l⟩ a l := by
  subst ha; exact heapAt_app b H l

theorem heapAt_mid {b H l t : List ℤ} {a : ℕ} (ha : a = H.length) : HeapAt ⟨b, H ++ l ++ t⟩ a l :=
  heapAt_ext (b := b) (heapAt_top (b := b) ha)

theorem heapAt_grow {b b' H H' t l : List ℤ} {a : ℕ} (h : HeapAt ⟨b, H⟩ a l) (e : H' = H ++ t) :
    HeapAt ⟨b', H'⟩ a l := by
  subst e; exact heapAt_ext h

/-- A call of a closed program (side condition as one goal). -/
theorem callR {k d : ℕ} {args : List Atom} {env : List ℤ} (P : LProg) (m : Mem)
    (h : env.length = d ∧ args.length = k ∧ ∀ a ∈ args, a.WS d) :
    (P.call k d args).run env m = P.run (argVals env args) m := run_call h.1 h.2.1 h.2.2 P m

theorem callW {k d : ℕ} {args : List Atom} {env : List ℤ} (P : LProg) (m : Mem)
    (h : env.length = d ∧ args.length = k ∧ ∀ a ∈ args, a.WS d) :
    (P.call k d args).work env m = P.work (argVals env args) m := work_call h.1 h.2.1 h.2.2 P m

theorem callF {k d : ℕ} {args : List Atom} {env : List ℤ} (P : LProg) (Z : ℕ) (m : Mem)
    (h : env.length = d ∧ args.length = k ∧ ∀ a ∈ args, a.WS d) :
    (P.call k d args).Fits Z env m = P.Fits Z (argVals env args) m := fits_call h.1 h.2.1 h.2.2 Z P m

theorem gen_le (x b : ℕ) (h : x ≤ b) : ∃ W, x = W ∧ W ≤ b := ⟨x, rfl, h⟩

/-- The side condition of a call. -/
macro "ws_tac" : tactic => `(tactic| simp only [List.length_cons, List.length_nil, List.forall_mem_cons,
  List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, Atom.WS, Nat.reduceLT, Nat.reduceAdd, and_self,
  true_and])

/-- Evaluate the arguments of a call. -/
macro "args_tac" : tactic => `(tactic| simp only [argVals, List.map_cons, List.map_nil, ev_var, ev_lit,
  List.getD_cons_succ, List.getD_cons_zero])

@[simp] theorem length_tabL (l : List ℤ) (s : ℕ) (v0 v1 e : ℤ) (len : ℕ) : (tabL l s v0 v1 e len).length = len := by
  simp [tabL]

@[simp] theorem length_borL (T D : List ℤ) (L : ℕ) : (borL T D L).length = L + 1 := by simp [borL]

@[simp] theorem length_selL (T D B : List ℤ) (q : ℤ) (L : ℕ) : (selL T D B q L).length = L := by simp [selL]

theorem tab_runZ {a s len : ℕ} {A S N v0 v1 e : ℤ} {l : List ℤ} (hA' : A = (a : ℤ)) (hS : S = (s : ℤ))
    (hN : N = (len : ℤ)) (hl : len ≤ s + l.length) {m : Mem} (hA : HeapAt m a l) :
    tabP.run [A, S, v0, v1, e, N] m = ⟨m.buf, m.heap ++ tabL l s v0 v1 e len⟩ ∧
      tabP.work [A, S, v0, v1, e, N] m ≤ 2 + len * 13 := by
  subst hA' hS hN; exact tab_run hl hA

theorem tab_fitsZ {Z a s len : ℕ} {A S N v0 v1 e : ℤ} {l : List ℤ} (hA' : A = (a : ℤ)) (hS : S = (s : ℤ))
    (hN : N = (len : ℤ)) (hl : len ≤ s + l.length) {m : Mem} (hA : HeapAt m a l) (hb : Bits l)
    (hv0 : 0 ≤ v0 ∧ v0 ≤ 1) (hv1 : 0 ≤ v1 ∧ v1 ≤ 1) (hZ : 4 ≤ 2 ^ Z)
    (hroom : m.heap.length + (2 + len * 13) < 2 ^ Z) :
    tabP.Fits Z [A, S, v0, v1, e, N] m := by
  subst hA' hS hN; exact tab_fits hl hA hb hv0 hv1 hZ hroom

/-- The shifted remainder of one step. -/
def iTl (L s M V n i r : ℕ) : List ℤ :=
  tabL (bitsOf L r) s ((bitsOf n V).getD (s * (M - 1 - i)) 0) ((bitsOf n V).getD (s * (M - 1 - i) + s - 1) 0)
    (-1) L

/-- The trial of one step. -/
def iDl (L f dv y : ℕ) : List ℤ := tabL (if f = 1 then bitsOf L y else bitsOf L dv) (f + f) 1 0 (-1) L

/-- **The cells one restoring step pushes.** -/
def iPush (L s M V f dv n i r y : ℕ) : List ℤ :=
  iTl L s M V n i r ++ iDl L f dv y ++ borL (iTl L s M V n i r) (iDl L f dv y) L ++
    selL (iTl L s M V n i r) (iDl L f dv y) (borL (iTl L s M V n i r) (iDl L f dv y) L)
      (1 - (borL (iTl L s M V n i r) (iDl L f dv y) L).getD L 0) L ++
    tabL (bitsOf L y) 1 (1 - (borL (iTl L s M V n i r) (iDl L f dv y) L).getD L 0) 0 (-1) L

section Iter

variable {L s aSrc M f aDv i n V r y dv : ℕ} {G : List ℤ} {m : Mem}

theorem iterB_run (hs : s = 1 ∨ s = 2) (hf : f = 0 ∨ f = 1) (hi : i < M) (hn : s * M ≤ n)
    (hm : m.heap = G ++ bitsOf L r ++ bitsOf L y) (hSrc : HeapAt m aSrc (bitsOf n V))
    (hDv : f = 0 → HeapAt m aDv (bitsOf L dv)) :
    iterB.run [(L : ℤ), (s : ℤ), (aSrc : ℤ), (M : ℤ), (f : ℤ), (aDv : ℤ), (i : ℤ)] m =
      ⟨m.buf, m.heap ++ iPush L s M V f dv n i r y⟩ := by
  have hlen : m.heap.length = G.length + L + L := by rw [hm]; simp; omega
  have hs1 : 1 ≤ s := by omega
  have hp : s * (M - 1 - i) + s ≤ n := by
    have : s * (M - 1 - i) + s = s * (M - 1 - i + 1) := by ring
    rw [this]; exact le_trans (Nat.mul_le_mul_left s (by omega)) hn
  have r0 : m.heap.getD (aSrc + s * (M - 1 - i)) 0 = (bitsOf n V).getD (s * (M - 1 - i)) 0 :=
    hSrc.2 _ (by simp; omega)
  have r1 : m.heap.getD (aSrc + s * (M - 1 - i) + s - 1) 0 = (bitsOf n V).getD (s * (M - 1 - i) + s - 1) 0 := by
    have := hSrc.2 (s * (M - 1 - i) + s - 1) (by simp; omega)
    rwa [show aSrc + (s * (M - 1 - i) + s - 1) = aSrc + s * (M - 1 - i) + s - 1 by omega] at this
  have e9 : (M : ℤ) - (i : ℤ) - 1 = ((M - 1 - i : ℕ) : ℤ) := by omega
  have e10 : (s : ℤ) * ((M - 1 - i : ℕ) : ℤ) = ((s * (M - 1 - i) : ℕ) : ℤ) := by push_cast; ring
  have e11 : (aSrc : ℤ) + ((s * (M - 1 - i) : ℕ) : ℤ) = ((aSrc + s * (M - 1 - i) : ℕ) : ℤ) := by push_cast; ring
  have e13 : ((aSrc + s * (M - 1 - i) : ℕ) : ℤ) + (s : ℤ) - 1 = ((aSrc + s * (M - 1 - i) + s - 1 : ℕ) : ℤ) := by
    omega
  have e17 : ((m.heap.length : ℕ) : ℤ) - ((L : ℤ) + (L : ℤ)) = ((G.length : ℕ) : ℤ) := by omega
  have e18 : ((m.heap.length : ℕ) : ℤ) - (L : ℤ) = ((G.length + L : ℕ) : ℤ) := by omega
  have e22 : (f : ℤ) * ((G.length + L : ℕ) : ℤ) + (1 - (f : ℤ)) * (aDv : ℤ) =
      ((if f = 1 then G.length + L else aDv : ℕ) : ℤ) := by rcases hf with rfl | rfl <;> simp
  have e23 : (f : ℤ) + (f : ℤ) = ((f + f : ℕ) : ℤ) := by push_cast; ring
  have e24 : ((m.heap.length : ℕ) : ℤ) + (L : ℤ) = ((m.heap.length + L : ℕ) : ℤ) := by push_cast; ring
  have e25 : ((m.heap.length + L : ℕ) : ℤ) + (L : ℤ) = ((m.heap.length + L + L : ℕ) : ℤ) := by push_cast; ring
  have e26 : ((m.heap.length + L + L : ℕ) : ℤ) + (L : ℤ) = ((m.heap.length + L + L + L : ℕ) : ℤ) := by
    push_cast; ring
  simp only [iterB, LProg.run, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, e9, e10, e11, Int.toNat_natCast, r0, e13, r1, e17, e18, e22, e23, e24,
    e25, e26]
  have hR : HeapAt m G.length (bitsOf L r) := by
    have h := heapAt_mid (b := m.buf) (H := G) (l := bitsOf L r) (t := bitsOf L y) rfl
    rw [← hm] at h; exact h
  have hY0 : HeapAt m (G.length + L) (bitsOf L y) := by
    have h := heapAt_top (b := m.buf) (H := G ++ bitsOf L r) (l := bitsOf L y) (a := G.length + L) (by simp)
    rw [← hm] at h; exact h
  have hZ : HeapAt ⟨m.buf, m.heap ++ iTl L s M V n i r⟩ (if f = 1 then G.length + L else aDv)
      (if f = 1 then bitsOf L y else bitsOf L dv) := by
    rcases hf with rfl | rfl
    · exact heapAt_ext (hDv rfl)
    · exact heapAt_ext hY0
  have hZl : L ≤ f + f + (if f = 1 then bitsOf L y else bitsOf L dv).length := by split_ifs <;> simp
  have hβ : (m.heap ++ iTl L s M V n i r ++ iDl L f dv y ++ borL (iTl L s M V n i r) (iDl L f dv y) L).getD
      (m.heap.length + L + L + L) 0 = (borL (iTl L s M V n i r) (iDl L f dv y) L).getD L 0 := by
    have e : m.heap.length + L + L + L = (m.heap ++ iTl L s M V n i r ++ iDl L f dv y).length + L := by
      simp [iTl, iDl]; omega
    rw [e, getD_append_len]
  rw [callR (d := 19) tabP]; on_goal 2 => ws_tac
  args_tac
  rw [(tab_run (by simp) hR).1]
  rw [callR (d := 24) tabP]; on_goal 2 => ws_tac
  args_tac
  rw [show tabL (bitsOf L r) s ((bitsOf n V).getD (s * (M - 1 - i)) 0)
      ((bitsOf n V).getD (s * (M - 1 - i) + s - 1) 0) (-1) L = iTl L s M V n i r from rfl]
  rw [(tab_run hZl hZ).1]
  try dsimp only
  rw [show tabL (if f = 1 then bitsOf L y else bitsOf L dv) (f + f) 1 0 (-1) L = iDl L f dv y from rfl]
  rw [callR (d := 25) borP]; on_goal 2 => ws_tac
  args_tac
  rw [(bor_run (T := iTl L s M V n i r) (D := iDl L f dv y) (by simp [iTl]) (by simp [iDl])
    (heapAt_mid rfl) (heapAt_top (by simp [iTl]))).1]
  try dsimp only
  rw [hβ]
  rw [callR (d := 29) selP]; on_goal 2 => ws_tac
  args_tac
  rw [(sel_run (T := iTl L s M V n i r) (D := iDl L f dv y) (B := borL (iTl L s M V n i r) (iDl L f dv y) L)
    (by simp [iTl]) (by simp [iDl]) (by simp) (heapAt_grow (heapAt_app m.buf m.heap (iTl L s M V n i r))
      (t := iDl L f dv y ++ borL (iTl L s M V n i r) (iDl L f dv y) L) (by simp))
      (heapAt_mid (by simp [iTl])) (heapAt_top (by simp [iTl, iDl]; omega))).1]
  try dsimp only
  rw [callR (d := 29) tabP]; on_goal 2 => ws_tac
  args_tac
  rw [(tab_runZ rfl Nat.cast_one.symm rfl (by simp) (heapAt_grow hY0 (t := iTl L s M V n i r ++ iDl L f dv y ++
    borL (iTl L s M V n i r) (iDl L f dv y) L ++ selL (iTl L s M V n i r) (iDl L f dv y)
      (borL (iTl L s M V n i r) (iDl L f dv y) L) (1 - (borL (iTl L s M V n i r) (iDl L f dv y) L).getD L 0) L)
    (by simp))).1]
  simp [iPush]


theorem iterB_work (hs : s = 1 ∨ s = 2) (hf : f = 0 ∨ f = 1) (hi : i < M) (hn : s * M ≤ n)
    (hm : m.heap = G ++ bitsOf L r ++ bitsOf L y) (hSrc : HeapAt m aSrc (bitsOf n V))
    (hDv : f = 0 → HeapAt m aDv (bitsOf L dv)) :
    iterB.work [(L : ℤ), (s : ℤ), (aSrc : ℤ), (M : ℤ), (f : ℤ), (aDv : ℤ), (i : ℤ)] m ≤ 72 * L + 40 := by
  have hlen : m.heap.length = G.length + L + L := by rw [hm]; simp; omega
  have hs1 : 1 ≤ s := by omega
  have hp : s * (M - 1 - i) + s ≤ n := by
    have : s * (M - 1 - i) + s = s * (M - 1 - i + 1) := by ring
    rw [this]; exact le_trans (Nat.mul_le_mul_left s (by omega)) hn
  have r0 : m.heap.getD (aSrc + s * (M - 1 - i)) 0 = (bitsOf n V).getD (s * (M - 1 - i)) 0 :=
    hSrc.2 _ (by simp; omega)
  have r1 : m.heap.getD (aSrc + s * (M - 1 - i) + s - 1) 0 = (bitsOf n V).getD (s * (M - 1 - i) + s - 1) 0 := by
    have := hSrc.2 (s * (M - 1 - i) + s - 1) (by simp; omega)
    rwa [show aSrc + (s * (M - 1 - i) + s - 1) = aSrc + s * (M - 1 - i) + s - 1 by omega] at this
  have e9 : (M : ℤ) - (i : ℤ) - 1 = ((M - 1 - i : ℕ) : ℤ) := by omega
  have e10 : (s : ℤ) * ((M - 1 - i : ℕ) : ℤ) = ((s * (M - 1 - i) : ℕ) : ℤ) := by push_cast; ring
  have e11 : (aSrc : ℤ) + ((s * (M - 1 - i) : ℕ) : ℤ) = ((aSrc + s * (M - 1 - i) : ℕ) : ℤ) := by push_cast; ring
  have e13 : ((aSrc + s * (M - 1 - i) : ℕ) : ℤ) + (s : ℤ) - 1 = ((aSrc + s * (M - 1 - i) + s - 1 : ℕ) : ℤ) := by
    omega
  have e17 : ((m.heap.length : ℕ) : ℤ) - ((L : ℤ) + (L : ℤ)) = ((G.length : ℕ) : ℤ) := by omega
  have e18 : ((m.heap.length : ℕ) : ℤ) - (L : ℤ) = ((G.length + L : ℕ) : ℤ) := by omega
  have e22 : (f : ℤ) * ((G.length + L : ℕ) : ℤ) + (1 - (f : ℤ)) * (aDv : ℤ) =
      ((if f = 1 then G.length + L else aDv : ℕ) : ℤ) := by rcases hf with rfl | rfl <;> simp
  have e23 : (f : ℤ) + (f : ℤ) = ((f + f : ℕ) : ℤ) := by push_cast; ring
  have e24 : ((m.heap.length : ℕ) : ℤ) + (L : ℤ) = ((m.heap.length + L : ℕ) : ℤ) := by push_cast; ring
  have e25 : ((m.heap.length + L : ℕ) : ℤ) + (L : ℤ) = ((m.heap.length + L + L : ℕ) : ℤ) := by push_cast; ring
  have e26 : ((m.heap.length + L + L : ℕ) : ℤ) + (L : ℤ) = ((m.heap.length + L + L + L : ℕ) : ℤ) := by
    push_cast; ring
  have hR : HeapAt m G.length (bitsOf L r) := by
    have h := heapAt_mid (b := m.buf) (H := G) (l := bitsOf L r) (t := bitsOf L y) rfl
    rw [← hm] at h; exact h
  have hY0 : HeapAt m (G.length + L) (bitsOf L y) := by
    have h := heapAt_top (b := m.buf) (H := G ++ bitsOf L r) (l := bitsOf L y) (a := G.length + L) (by simp)
    rw [← hm] at h; exact h
  have hZ : HeapAt ⟨m.buf, m.heap ++ iTl L s M V n i r⟩ (if f = 1 then G.length + L else aDv)
      (if f = 1 then bitsOf L y else bitsOf L dv) := by
    rcases hf with rfl | rfl
    · exact heapAt_ext (hDv rfl)
    · exact heapAt_ext hY0
  have hZl : L ≤ f + f + (if f = 1 then bitsOf L y else bitsOf L dv).length := by split_ifs <;> simp
  have hβ : (m.heap ++ iTl L s M V n i r ++ iDl L f dv y ++ borL (iTl L s M V n i r) (iDl L f dv y) L).getD
      (m.heap.length + L + L + L) 0 = (borL (iTl L s M V n i r) (iDl L f dv y) L).getD L 0 := by
    have e : m.heap.length + L + L + L = (m.heap ++ iTl L s M V n i r ++ iDl L f dv y).length + L := by
      simp [iTl, iDl]; omega
    rw [e, getD_append_len]
  simp only [iterB, LProg.work, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, e9, e10, e11, Int.toNat_natCast, r0, e13, r1, e17, e18, e22, e23, e24,
    e25, e26]
  rw [callW (d := 19) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 19) tabP]; on_goal 2 => ws_tac
  args_tac
  obtain ⟨r1', w1⟩ := tab_run (v0 := (bitsOf n V).getD (s * (M - 1 - i)) 0)
    (v1 := (bitsOf n V).getD (s * (M - 1 - i) + s - 1) 0) (e := -1) (len := L) (by simp) hR
  rw [r1']
  obtain ⟨W1, ew1, w1⟩ := gen_le _ _ w1
  rw [ew1]
  rw [callW (d := 24) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 24) tabP]; on_goal 2 => ws_tac
  args_tac
  rw [show tabL (bitsOf L r) s ((bitsOf n V).getD (s * (M - 1 - i)) 0)
      ((bitsOf n V).getD (s * (M - 1 - i) + s - 1) 0) (-1) L = iTl L s M V n i r from rfl]
  obtain ⟨r2', w2⟩ := tab_run (v0 := 1) (v1 := 0) (e := -1) hZl hZ
  rw [r2']
  obtain ⟨W2, ew2, w2⟩ := gen_le _ _ w2
  rw [ew2]
  try dsimp only
  rw [show tabL (if f = 1 then bitsOf L y else bitsOf L dv) (f + f) 1 0 (-1) L = iDl L f dv y from rfl]
  rw [callW (d := 25) borP]; on_goal 2 => ws_tac
  rw [callR (d := 25) borP]; on_goal 2 => ws_tac
  args_tac
  obtain ⟨r3', w3⟩ := bor_run (aT := m.heap.length) (aD := m.heap.length + L) (L := L) (T := iTl L s M V n i r)
    (D := iDl L f dv y) (m := ⟨m.buf, m.heap ++ iTl L s M V n i r ++ iDl L f dv y⟩) (by simp [iTl]) (by simp [iDl])
    (heapAt_mid (b := m.buf) rfl) (heapAt_top (by simp [iTl]))
  rw [r3']
  obtain ⟨W3, ew3, w3⟩ := gen_le _ _ w3
  rw [ew3]
  try dsimp only
  rw [hβ]
  rw [callW (d := 29) selP]; on_goal 2 => ws_tac
  rw [callR (d := 29) selP]; on_goal 2 => ws_tac
  args_tac
  obtain ⟨r4', w4⟩ := sel_run (aT := m.heap.length) (aD := m.heap.length + L) (aB := m.heap.length + L + L)
    (L := L) (T := iTl L s M V n i r) (D := iDl L f dv y)
    (m := ⟨m.buf, m.heap ++ iTl L s M V n i r ++ iDl L f dv y ++ borL (iTl L s M V n i r) (iDl L f dv y) L⟩)
    (B := borL (iTl L s M V n i r) (iDl L f dv y) L)
    (q := 1 - (borL (iTl L s M V n i r) (iDl L f dv y) L).getD L 0)
    (by simp [iTl]) (by simp [iDl]) (by simp) (heapAt_grow (heapAt_app m.buf m.heap (iTl L s M V n i r))
      (t := iDl L f dv y ++ borL (iTl L s M V n i r) (iDl L f dv y) L) (by simp))
      (heapAt_mid (by simp [iTl])) (heapAt_top (by simp [iTl, iDl]; omega))
  rw [r4']
  obtain ⟨W4, ew4, w4⟩ := gen_le _ _ w4
  rw [ew4]
  try dsimp only
  rw [callW (d := 29) tabP]; on_goal 2 => ws_tac
  args_tac
  have w5 := (tab_runZ (v0 := 1 - (borL (iTl L s M V n i r) (iDl L f dv y) L).getD L 0) (v1 := 0) (e := -1)
    (a := G.length + L) (s := 1) (len := L) (A := ((G.length + L : ℕ) : ℤ)) (S := 1) (N := (L : ℤ))
    (m := ⟨m.buf, m.heap ++ iTl L s M V n i r ++ iDl L f dv y ++ borL (iTl L s M V n i r) (iDl L f dv y) L ++
      selL (iTl L s M V n i r) (iDl L f dv y) (borL (iTl L s M V n i r) (iDl L f dv y) L)
        (1 - (borL (iTl L s M V n i r) (iDl L f dv y) L).getD L 0) L⟩)
    rfl Nat.cast_one.symm rfl (by simp) (heapAt_grow hY0 (t := iTl L s M V n i r ++ iDl L f dv y ++
    borL (iTl L s M V n i r) (iDl L f dv y) L ++ selL (iTl L s M V n i r) (iDl L f dv y)
      (borL (iTl L s M V n i r) (iDl L f dv y) L) (1 - (borL (iTl L s M V n i r) (iDl L f dv y) L).getD L 0) L)
    (by simp))).2
  obtain ⟨W5, ew5, w5⟩ := gen_le _ _ w5
  rw [ew5]
  clear * - w1 w2 w3 w4 w5
  simp only [← Nat.add_assoc, Nat.reduceAdd]
  omega


theorem iterB_fits {Z : ℕ} (hs : s = 1 ∨ s = 2) (hf : f = 0 ∨ f = 1) (hi : i < M) (hn : s * M ≤ n)
    (hm : m.heap = G ++ bitsOf L r ++ bitsOf L y) (hSrc : HeapAt m aSrc (bitsOf n V))
    (hDv : f = 0 → HeapAt m aDv (bitsOf L dv)) (hZ4 : 4 ≤ 2 ^ Z) (hMZ : M < 2 ^ Z)
    (hroom : m.heap.length + (72 * L + 40) < 2 ^ Z) :
    iterB.Fits Z [(L : ℤ), (s : ℤ), (aSrc : ℤ), (M : ℤ), (f : ℤ), (aDv : ℤ), (i : ℤ)] m := by
  have hlen : m.heap.length = G.length + L + L := by rw [hm]; simp; omega
  have hs1 : 1 ≤ s := by omega
  have hp : s * (M - 1 - i) + s ≤ n := by
    have : s * (M - 1 - i) + s = s * (M - 1 - i + 1) := by ring
    rw [this]; exact le_trans (Nat.mul_le_mul_left s (by omega)) hn
  have r0 : m.heap.getD (aSrc + s * (M - 1 - i)) 0 = (bitsOf n V).getD (s * (M - 1 - i)) 0 :=
    hSrc.2 _ (by simp; omega)
  have r1 : m.heap.getD (aSrc + s * (M - 1 - i) + s - 1) 0 = (bitsOf n V).getD (s * (M - 1 - i) + s - 1) 0 := by
    have := hSrc.2 (s * (M - 1 - i) + s - 1) (by simp; omega)
    rwa [show aSrc + (s * (M - 1 - i) + s - 1) = aSrc + s * (M - 1 - i) + s - 1 by omega] at this
  have e9 : (M : ℤ) - (i : ℤ) - 1 = ((M - 1 - i : ℕ) : ℤ) := by omega
  have e10 : (s : ℤ) * ((M - 1 - i : ℕ) : ℤ) = ((s * (M - 1 - i) : ℕ) : ℤ) := by push_cast; ring
  have e11 : (aSrc : ℤ) + ((s * (M - 1 - i) : ℕ) : ℤ) = ((aSrc + s * (M - 1 - i) : ℕ) : ℤ) := by push_cast; ring
  have e13 : ((aSrc + s * (M - 1 - i) : ℕ) : ℤ) + (s : ℤ) - 1 = ((aSrc + s * (M - 1 - i) + s - 1 : ℕ) : ℤ) := by
    omega
  have e17 : ((m.heap.length : ℕ) : ℤ) - ((L : ℤ) + (L : ℤ)) = ((G.length : ℕ) : ℤ) := by omega
  have e18 : ((m.heap.length : ℕ) : ℤ) - (L : ℤ) = ((G.length + L : ℕ) : ℤ) := by omega
  have e22 : (f : ℤ) * ((G.length + L : ℕ) : ℤ) + (1 - (f : ℤ)) * (aDv : ℤ) =
      ((if f = 1 then G.length + L else aDv : ℕ) : ℤ) := by rcases hf with rfl | rfl <;> simp
  have e23 : (f : ℤ) + (f : ℤ) = ((f + f : ℕ) : ℤ) := by push_cast; ring
  have e24 : ((m.heap.length : ℕ) : ℤ) + (L : ℤ) = ((m.heap.length + L : ℕ) : ℤ) := by push_cast; ring
  have e25 : ((m.heap.length + L : ℕ) : ℤ) + (L : ℤ) = ((m.heap.length + L + L : ℕ) : ℤ) := by push_cast; ring
  have e26 : ((m.heap.length + L + L : ℕ) : ℤ) + (L : ℤ) = ((m.heap.length + L + L + L : ℕ) : ℤ) := by
    push_cast; ring
  have hR : HeapAt m G.length (bitsOf L r) := by
    have h := heapAt_mid (b := m.buf) (H := G) (l := bitsOf L r) (t := bitsOf L y) rfl
    rw [← hm] at h; exact h
  have hY0 : HeapAt m (G.length + L) (bitsOf L y) := by
    have h := heapAt_top (b := m.buf) (H := G ++ bitsOf L r) (l := bitsOf L y) (a := G.length + L) (by simp)
    rw [← hm] at h; exact h
  have hZ : HeapAt ⟨m.buf, m.heap ++ iTl L s M V n i r⟩ (if f = 1 then G.length + L else aDv)
      (if f = 1 then bitsOf L y else bitsOf L dv) := by
    rcases hf with rfl | rfl
    · exact heapAt_ext (hDv rfl)
    · exact heapAt_ext hY0
  have hZl : L ≤ f + f + (if f = 1 then bitsOf L y else bitsOf L dv).length := by split_ifs <;> simp
  have hβ : (m.heap ++ iTl L s M V n i r ++ iDl L f dv y ++ borL (iTl L s M V n i r) (iDl L f dv y) L).getD
      (m.heap.length + L + L + L) 0 = (borL (iTl L s M V n i r) (iDl L f dv y) L).getD L 0 := by
    have e : m.heap.length + L + L + L = (m.heap ++ iTl L s M V n i r ++ iDl L f dv y).length + L := by
      simp [iTl, iDl]; omega
    rw [e, getD_append_len]
  have hS1 : aSrc + n ≤ m.heap.length := by have := hSrc.1; simp at this; exact this
  have hZa : (if f = 1 then G.length + L else aDv) ≤ m.heap.length := by
    have h1 : (if f = 1 then G.length + L else aDv) + (if f = 1 then bitsOf L y else bitsOf L dv).length ≤
        (m.heap ++ iTl L s M V n i r).length := hZ.1
    have h2 : (if f = 1 then bitsOf L y else bitsOf L dv).length = L := by split_ifs <;> simp
    have h3 : (m.heap ++ iTl L s M V n i r).length = m.heap.length + L := by simp [iTl]
    omega
  have nf1 : ((f : ℤ) * ((G.length + L : ℕ) : ℤ)).natAbs < 2 ^ Z := by
    rcases hf with rfl | rfl
    · simp only [Nat.cast_zero, zero_mul, Int.natAbs_zero]; omega
    · simp only [Nat.cast_one, one_mul]; omega
  have nf2 : ((1 - (f : ℤ)) * (aDv : ℤ)).natAbs < 2 ^ Z := by
    rcases hf with rfl | rfl
    · have h1 : aDv + (bitsOf L dv).length ≤ m.heap.length := (hDv rfl).1
      simp only [length_bitsOf] at h1
      simp only [Nat.cast_zero, sub_zero, one_mul]; omega
    · simp only [Nat.cast_one, sub_self, zero_mul, Int.natAbs_zero]; omega
  have nf3 : (1 - (f : ℤ)).natAbs < 2 ^ Z := by omega
  have hb0 := bits_bitsOf n V (s * (M - 1 - i))
  have hb1 := bits_bitsOf n V (s * (M - 1 - i) + s - 1)
  have hβb := bits_borL (iTl L s M V n i r) (iDl L f dv y) L L
  have hZb : Bits (if f = 1 then bitsOf L y else bitsOf L dv) := by split_ifs <;> exact bits_bitsOf _ _
  simp only [iterB, LProg.Fits, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, e9, e10, e11, Int.toNat_natCast, r0, e13, r1, e17, e18, e22, e23, e24,
    e25, e26]
  rw [callF (d := 19) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 19) tabP]; on_goal 2 => ws_tac
  args_tac
  rw [(tab_run (by simp) hR).1]
  rw [callF (d := 24) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 24) tabP]; on_goal 2 => ws_tac
  args_tac
  rw [show tabL (bitsOf L r) s ((bitsOf n V).getD (s * (M - 1 - i)) 0)
      ((bitsOf n V).getD (s * (M - 1 - i) + s - 1) 0) (-1) L = iTl L s M V n i r from rfl]
  rw [(tab_run hZl hZ).1]
  try dsimp only
  rw [show tabL (if f = 1 then bitsOf L y else bitsOf L dv) (f + f) 1 0 (-1) L = iDl L f dv y from rfl]
  rw [callF (d := 25) borP]; on_goal 2 => ws_tac
  rw [callR (d := 25) borP]; on_goal 2 => ws_tac
  args_tac
  rw [(bor_run (T := iTl L s M V n i r) (D := iDl L f dv y) (by simp [iTl]) (by simp [iDl])
    (heapAt_mid rfl) (heapAt_top (by simp [iTl]))).1]
  try dsimp only
  rw [hβ]
  rw [callF (d := 29) selP]; on_goal 2 => ws_tac
  rw [callR (d := 29) selP]; on_goal 2 => ws_tac
  args_tac
  rw [(sel_run (T := iTl L s M V n i r) (D := iDl L f dv y) (B := borL (iTl L s M V n i r) (iDl L f dv y) L)
    (by simp [iTl]) (by simp [iDl]) (by simp) (heapAt_grow (heapAt_app m.buf m.heap (iTl L s M V n i r))
      (t := iDl L f dv y ++ borL (iTl L s M V n i r) (iDl L f dv y) L) (by simp))
      (heapAt_mid (by simp [iTl])) (heapAt_top (by simp [iTl, iDl]; omega))).1]
  try dsimp only
  rw [callF (d := 29) tabP]; on_goal 2 => ws_tac
  args_tac
  clear hβ r0 r1 e9 e10 e11 e13 e17 e18 e22 e23 e24 e25 e26
  have lT : (iTl L s M V n i r).length = L := by simp [iTl]
  have lD : (iDl L f dv y).length = L := by simp [iDl]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, ?_, nf1, nf3, nf2, by omega, by omega, ?_, by omega, ?_, by omega, by omega, ?_, by omega, ?_, ?_⟩
  · exact tab_fits (by simp) hR (bits_bitsOf L r) hb0 hb1 hZ4 (by omega)
  · exact tab_fits hZl hZ hZb (by norm_num) (by norm_num) hZ4 (by simp only [List.length_append, lT]; omega)
  · exact bor_fits (aT := m.heap.length) (aD := m.heap.length + L) (L := L)
      (m := ⟨m.buf, m.heap ++ iTl L s M V n i r ++ iDl L f dv y⟩) (by simp [iTl]) (by simp [iDl])
      (heapAt_mid rfl) (heapAt_top (by simp [iTl])) (bits_tabL _ _ _ _ _ _) (bits_tabL _ _ _ _ _ _) hZ4
      (by simp only [List.length_append, lT, lD]; omega)
  · simp only [List.length_append, lT, lD, length_borL]; omega
  · exact sel_fits (aT := m.heap.length) (aD := m.heap.length + L) (aB := m.heap.length + L + L) (L := L)
      (m := ⟨m.buf, m.heap ++ iTl L s M V n i r ++ iDl L f dv y ++ borL (iTl L s M V n i r) (iDl L f dv y) L⟩)
      (by simp [iTl]) (by simp [iDl]) (by simp)
      (heapAt_grow (heapAt_app m.buf m.heap (iTl L s M V n i r))
        (t := iDl L f dv y ++ borL (iTl L s M V n i r) (iDl L f dv y) L) (by simp))
      (heapAt_mid (by simp [iTl])) (heapAt_top (by simp [iTl, iDl]; omega))
      (bits_tabL _ _ _ _ _ _) (bits_tabL _ _ _ _ _ _) (bits_borL _ _ _) (by omega) hZ4
      (by simp only [List.length_append, lT, lD, length_borL]; omega)
  · exact tab_fitsZ (a := G.length + L) (s := 1) (len := L) rfl Nat.cast_one.symm rfl (by simp)
      (heapAt_grow hY0 (t := iTl L s M V n i r ++ iDl L f dv y ++ borL (iTl L s M V n i r) (iDl L f dv y) L ++
        selL (iTl L s M V n i r) (iDl L f dv y) (borL (iTl L s M V n i r) (iDl L f dv y) L)
          (1 - (borL (iTl L s M V n i r) (iDl L f dv y) L).getD L 0) L) (by simp))
      (bits_bitsOf L y) (by omega) (by norm_num) hZ4
      (by simp only [List.length_append, lT, lD, length_borL, length_selL]; omega)

end Iter

end W5aa

end LP

end IBC

end LinearQuerySynthesis
