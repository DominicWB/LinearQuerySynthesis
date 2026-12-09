import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Tbl
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue2
import LinearQuerySynthesis.Consistency.TerminalRows.W5ae.Kit
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinLibD
import LinearQuerySynthesis.Consistency.TerminalRows.TwinNum.Stage
import LinearQuerySynthesis.Consistency.TerminalRows.TwinNum.Lib
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinDefs
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinComb
set_option autoImplicit false

/-! Generic, reusable pieces (namespace `IBC.LP.TW12K`, so that they never clash with their sources) (see `stableH_run`, `heapAt_get`, `exI`, `seqK`, `leaf_call`, `mat_K`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW12K

open Exec Gen

/-!  ### Preconditions that survive heap growth -/

export _root_.LinearQuerySynthesis.IBC.LP.W5aeK (StableH)

theorem stableH_run {P : Mem → Prop} (hS : StableH P) (Q : LProg) (env : List ℤ) {m : Mem} (h : P m) :
    P (Q.run env m) := by
  obtain ⟨t, ht⟩ := run_hprefix Q env m
  exact hS m _ h ⟨t, ht.symm⟩

export _root_.LinearQuerySynthesis.IBC.LP.W5aeK (stableH_and)

export _root_.LinearQuerySynthesis.IBC.LP.W5aeK (stableH_const)

export _root_.LinearQuerySynthesis.IBC.LP.W5aeK (stableH_heapAt)

export _root_.LinearQuerySynthesis.IBC.LP.W5aeK (heapAt_append_self)

theorem heapAt_get {m : Mem} {h : ℕ} {v : List ℤ} (hH : HeapAt m h v) {j : ℕ} (hj : j < v.length) :
    h + j < m.heap.length ∧ m.heap.getD (h + j) 0 = v.getD j 0 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinRC.HeapAt.read, *]

/-!  ### Combinators with fixed parameters -/

/-- A family of twins with the same program, work and widths is a twin under the union of the
preconditions. -/
theorem exI {T : LProg} {k : ℕ} {α : Type} [Inhabited α] {pre : α → List ℤ → Mem → Prop}
    {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} (h : ∀ a, IsTwin T k (pre a) out W B) :
    IsTwin T k (fun xs m => ∃ a, pre a xs m) out W B := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.W5aeK.exI, *]

/-- **Concatenation** under a fixed parameter list and a stable precondition. -/
theorem seqK {T₁ T₂ : LProg} {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop} (hQ : StableH Q) {v₁ v₂ : List ℤ}
    {w₁ w₂ : ℕ} {B : List ℤ → ℕ}
    (h₁ : IsTwin T₁ k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => v₁) (fun _ => w₁) B)
    (h₂ : IsTwin T₂ k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => v₂) (fun _ => w₂) B) :
    IsTwin (.seq T₁ T₂) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => v₁ ++ v₂) (fun _ => w₁ + w₂) B :=
  h₁.seq h₂ fun xs _ _ hp => ⟨hp.1, stableH_run hQ T₁ xs hp.2⟩

/-- **A leaf twin, called** on arguments evaluating to its parameters. -/
theorem leaf_call {T : LProg} {k d : ℕ} {xs₀ ys₀ : List ℤ} {A : Prop} {v : List ℤ} {W B : ℕ}
    (h : IsTwin T k (fun xs _ => xs = ys₀ ∧ A) (fun _ _ => v) (fun _ => W) (fun _ => B))
    {args : List Atom} (hk : args.length = k) (hargs : ∀ a ∈ args, a.WS d) (hv : argVals xs₀ args = ys₀)
    {R : Mem → Prop} (hA : ∀ m, R m → A) (B' : ℕ) (hB : B ≤ B') (hlit : ∀ Z, B' ≤ Z → ∀ a ∈ args, a.Lit Z) :
    IsTwin (T.call k d args) d (fun xs m => xs = xs₀ ∧ R m) (fun _ _ => v) (fun _ => W) (fun _ => B') :=
  h.callT hk hargs (fun xs m => xs = xs₀ ∧ R m)
    (fun ys m _ hp => by obtain ⟨rfl, hr⟩ := hp; exact ⟨hv, hA m hr⟩) (fun _ => W) (fun _ => B')
    (fun _ _ _ _ => le_refl _) (fun Z _ _ _ _ hZ => ⟨le_trans hB hZ, hlit Z hZ⟩)

/-- **Copy a twin's output to the heap, then continue** (fixed parameters). -/
theorem mat_K {TR body : LProg} {k : ℕ} {xs₀ : List ℤ} (hk : xs₀.length = k) {Q : Mem → Prop}
    (hQ : StableH Q) {v u : List ℤ} {WR Wb B : ℕ}
    (hR : IsTwin TR k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => v) (fun _ => WR) (fun _ => B))
    (hb : ∀ h : ℕ, IsTwin body (k + 3)
      (fun ys m => ys = xs₀ ++ [(v.length : ℤ), ((h + v.length : ℕ) : ℤ), (h : ℤ)] ∧ Q m ∧ HeapAt m h v)
      (fun _ _ => u) (fun _ => Wb) (fun _ => B)) :
    IsTwin (matP k (shiftP TR k 1) body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u)
      (fun _ => 8 * WR + Wb + 10) (fun _ => B) := by
  have hb' := exI (α := ℕ) hb
  refine (IsTwin.mat hR hb' ?_ _ _ ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_refl _)
    (fun _ => le_refl _)
  · rintro xs m _ ⟨rfl, hq⟩
    refine ⟨(TR.run xs m).heap.length, rfl, ?_, heapAt_append_self _ _ _⟩
    obtain ⟨t, ht⟩ := run_hprefix TR xs m
    exact hQ m _ hq ⟨t ++ v, by simp [matMem, ht]⟩
  · intro xs m hl hp
    have e := hR.run xs m hl hp
    have w := hR.work xs m hl hp
    have l1 := run_len_work TR xs m
    rw [e, List.length_append] at l1
    have : v.length ≤ WR := by omega
    omega
  · intro _ _ _ _
    exact ⟨le_refl _, le_refl _⟩

/-- **One bound value**, known in advance (fixed parameters). -/
theorem bind_K {body : LProg} {k : ℕ} {xs₀ : List ℤ} (hk : xs₀.length = k) {Q : Mem → Prop} {u : List ℤ}
    {Wb B : ℕ} (o : Op) {a b : Atom} (ha : a.WS k) (hb : b.WS k) {x : ℤ}
    (hx : o.app (a.ev xs₀) (b.ev xs₀) = x)
    (hxB : ∀ Z m, B ≤ Z → Q m → MemB Z m → x.natAbs < 2 ^ Z)
    (hbody : IsTwin body (k + 1) (fun ys m => ys = xs₀ ++ [x] ∧ Q m) (fun _ _ => u) (fun _ => Wb)
      (fun _ => B)) :
    IsTwin (.bind o a b body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 1 + Wb)
      (fun _ => B) := by
  refine (hbody.bind o ha hb ?_ _ _ ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro xs m _ ⟨rfl, hq⟩
    exact ⟨by rw [hx], hq⟩
  · intro _ _ _ _; exact le_refl _
  · rintro Z xs m _ ⟨rfl, hq⟩ hBZ _ hM _ _
    rw [hx]
    exact ⟨hxB Z m hBZ hq hM, hBZ⟩

/-- **One heap cell**, known in advance (fixed parameters). -/
theorem hget_K {body : LProg} {k : ℕ} {xs₀ : List ℤ} (hk : xs₀.length = k) {Q : Mem → Prop} {u : List ℤ}
    {Wb B : ℕ} {a : Atom} (ha : a.WS k) {A : ℕ} (hA : (a.ev xs₀).toNat = A) {x : ℤ}
    (hQx : ∀ m, Q m → A < m.heap.length ∧ m.heap.getD A 0 = x)
    (hbody : IsTwin body (k + 1) (fun ys m => ys = xs₀ ++ [x] ∧ Q m) (fun _ _ => u) (fun _ => Wb)
      (fun _ => B)) :
    IsTwin (.hget a body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 2 + Wb)
      (fun _ => B) := by
  refine (hbody.hget ha ?_ _ _ ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro xs m _ ⟨rfl, hq⟩
    exact ⟨by rw [hA, (hQx m hq).2], hq⟩
  · intro _ _ _ _; exact le_refl _
  · rintro Z xs m _ ⟨rfl, hq⟩ hBZ _ _ _ _
    rw [hA]
    exact ⟨(hQx m hq).1, hBZ⟩

export _root_.LinearQuerySynthesis.IBC.LP.W5aeK (mono_K)

/-!  ### Ranges -/

/-- `[s, s + 1, …, s + len - 1]` over `[s, len, M]`. -/
def rangeP : LProg := .loop (.var 1) (.bind .add (.var 0) (.var 3) (.out (.var 4)))

theorem encL_range' (s len : ℕ) :
    encL (List.range' s len) = (List.range len).flatMap fun i => [((s + i : ℕ) : ℤ)] := by
  induction len generalizing s with
  | zero => rfl
  | succ len ih =>
    rw [List.range'_succ, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [encL, List.map_cons, Nat.add_zero] at ih ⊢
    rw [ih (s + 1)]
    simp only [List.singleton_append, Nat.add_assoc, Nat.add_comm 1]

theorem rangeT_twin (s len M : ℕ) (h : s + len ≤ M) :
    IsTwin rangeP 3 (fun xs _ => xs = [(s : ℤ), (len : ℤ), (M : ℤ)])
      (fun _ _ => encL (List.range' s len)) (fun _ => 5 * len + 2) (fun _ => 0) := by
  have hb : IsTwin (.bind .add (.var 0) (.var 3) (.out (.var 4))) 4
      (fun ys _ => ∃ i, i < len ∧ ys = [(s : ℤ), (len : ℤ), (M : ℤ), (i : ℤ)])
      (fun ys _ => [ys.getD 0 0 + ys.getD 3 0]) (fun _ => 3) (fun _ => 0) :=
    TW5.bind .add (.var 0) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS])
      (TW5.out (.var 4) (by simp [Atom.WS]) (fun _ _ => True))
      (fun _ _ _ _ => trivial)
      (fun ys m hl _ => by
        simp only [Atom.ev, Op.app]
        rw [getD_snoc_len hl.symm])
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      (fun Z ys m _ hp _ hE _ _ _ => by
        obtain ⟨i, hi, rfl⟩ := hp
        have hM := hE (M : ℤ) (by simp)
        simp only [Atom.ev, Op.app, List.getD_cons_zero, List.getD_cons_succ]
        rw [show ((s : ℤ) + (i : ℤ)) = ((s + i : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
        rw [Int.natAbs_natCast] at hM
        omega)
  refine TW5.loop (.var 1) (by simp [Atom.WS]) hb (fun _ _ _ _ => True)
    (fun _ i => [((s + i : ℕ) : ℤ)]) (fun _ _ _ _ => trivial) ?_ ?_ ?_ (fun _ _ _ _ _ _ => le_rfl) rfl
  · rintro xs m i m' - rfl hi -
    simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast] at hi
    refine ⟨⟨i, hi, rfl⟩, ?_, trivial⟩
    simp
  · rintro xs m - rfl
    simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    exact encL_range' s len
  · rintro xs m - rfl
    simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

/-! ### Runs of a table on the heap (new) -/

/-- **The run `[V[i], V[i] + V[j])`** at depth `d`, the table `V` at the address bound at level `ia`:
levels `d` `a + i`, `d + 1` `V[i]`, `d + 2` `a + j`, `d + 3` `V[j]`, `d + 4` their sum. -/
def blkP (d ia i j : ℕ) : LProg :=
  .bind .add (.var ia) (.lit i) <| .hget (.var d) <|
  .bind .add (.var ia) (.lit j) <| .hget (.var (d + 2)) <|
  .bind .add (.var (d + 1)) (.var (d + 3)) <|
  rangeP.call 3 (d + 5) [.var (d + 1), .var (d + 3), .var (d + 4)]

/-- **The runs of a list of index pairs.** -/
def runsB (d ia : ℕ) : List (ℕ × ℕ) → LProg
  | [] => .skip
  | (i, j) :: ps => .seq (blkP d ia i j) (runsB d ia ps)

/-- The runs read off a table. -/
def runsOf (V : List ℕ) (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.flatMap fun ij => List.range' (V.getD ij.1 0) (V.getD ij.2 0)

/-- The work of the runs. -/
def runsW (V : List ℕ) (ps : List (ℕ × ℕ)) : ℕ := (ps.map fun ij => 5 * V.getD ij.2 0 + 9).sum

theorem encL_append (l₁ l₂ : List ℕ) : encL (l₁ ++ l₂) = encL l₁ ++ encL l₂ := by
  simp [encL]

export _root_.LinearQuerySynthesis.IBC.LP.TW5 (encL_getD)


theorem blk_twin {d ia : ℕ} {xs₀ : List ℤ} (hk : xs₀.length = d) (hia : ia < d) {a : ℕ}
    (ha : xs₀.getD ia 0 = (a : ℤ)) {V : List ℕ} {Q : Mem → Prop} (hQV : ∀ m, Q m → HeapAt m a (encL V))
    {i j : ℕ} (hi : i < V.length) (hj : j < V.length) {B : ℕ} (hVB : ∀ x ∈ V, 2 * x < 2 ^ B) :
    IsTwin (blkP d ia i j) d (fun xs m => xs = xs₀ ∧ Q m)
      (fun _ _ => encL (List.range' (V.getD i 0) (V.getD j 0))) (fun _ => 5 * V.getD j 0 + 9)
      (fun _ => B) := by
  have hl : (encL V).length = V.length := by simp [encL]
  have hrd : ∀ m, Q m → ∀ t, t < V.length →
      a + t < m.heap.length ∧ m.heap.getD (a + t) 0 = ((V.getD t 0 : ℕ) : ℤ) := by
    intro m hq t ht
    have := heapAt_get (hQV m hq) (j := t) (by rw [hl]; exact ht)
    rw [encL_getD] at this
    exact this
  have hlt : ∀ Z m, Q m → MemB Z m → ∀ t, t < V.length → ((a + t : ℕ) : ℤ).natAbs < 2 ^ Z := by
    intro Z m hq hM t ht
    rw [Int.natAbs_natCast]
    have := (hrd m hq t ht).1
    have := hM.2.2.2
    omega
  have hvi := hVB _ (List.getElem_mem hi)
  have hvj := hVB _ (List.getElem_mem hj)
  rw [← List.getD_eq_getElem _ 0 hi] at hvi
  rw [← List.getD_eq_getElem _ 0 hj] at hvj
  set s := V.getD i 0 with hs
  set l := V.getD j 0 with hl'
  have hx1 : Op.app .add ((Atom.var ia).ev xs₀) ((Atom.lit (i : ℤ)).ev xs₀) = ((a + i : ℕ) : ℤ) := by
    simp only [Op.app, Atom.ev, ha]; push_cast; ring
  suffices H : IsTwin (blkP d ia i j) d (fun xs m => xs = xs₀ ∧ Q m)
      (fun _ _ => encL (List.range' s l)) (fun _ => 1 + (2 + (1 + (2 + (1 + (5 * l + 2)))))) (fun _ => B) from
    mono_K H (by omega) le_rfl
  unfold blkP
  refine bind_K hk .add (show (Atom.var ia).WS d from hia) (show (Atom.lit (i : ℤ)).WS d from trivial) hx1
    (fun Z m _ hq hM => hlt Z m hq hM i hi) ?_
  refine hget_K (by simp [hk]) (show (Atom.var d).WS (d + 1) by simp [Atom.WS])
    (A := a + i) (by simp only [Atom.ev]; rw [getD_snoc_len hk.symm]; omega) (x := (s : ℤ))
    (fun m hq => hrd m hq i hi) ?_
  have hx2 : Op.app .add ((Atom.var ia).ev (xs₀ ++ [((a + i : ℕ) : ℤ), (s : ℤ)]))
      ((Atom.lit (j : ℤ)).ev (xs₀ ++ [((a + i : ℕ) : ℤ), (s : ℤ)])) = ((a + j : ℕ) : ℤ) := by
    simp only [Op.app, Atom.ev]
    rw [getD_append_lt (by omega), ha]; push_cast; ring
  have e2 : xs₀ ++ [((a + i : ℕ) : ℤ)] ++ [(s : ℤ)] = xs₀ ++ [((a + i : ℕ) : ℤ), (s : ℤ)] := by simp
  rw [e2]
  refine bind_K (by simp [hk]) .add (show (Atom.var ia).WS (d + 2) by simp [Atom.WS]; omega)
    (show (Atom.lit (j : ℤ)).WS (d + 2) from trivial) hx2
    (fun Z m _ hq hM => hlt Z m hq hM j hj) ?_
  refine hget_K (by simp [hk]) (show (Atom.var (d + 2)).WS (d + 3) by simp [Atom.WS])
    (A := a + j) (by
      simp only [Atom.ev]
      rw [show d + 2 = (xs₀ ++ [((a + i : ℕ) : ℤ), (s : ℤ)]).length by simp [hk], getD_snoc_len rfl]
      omega) (x := (l : ℤ))
    (fun m hq => hrd m hq j hj) ?_
  have e3 : xs₀ ++ [((a + i : ℕ) : ℤ), (s : ℤ)] ++ [((a + j : ℕ) : ℤ)] ++ [(l : ℤ)] =
      xs₀ ++ [((a + i : ℕ) : ℤ), (s : ℤ), ((a + j : ℕ) : ℤ), (l : ℤ)] := by simp
  rw [e3]
  have hgs : (xs₀ ++ [((a + i : ℕ) : ℤ), (s : ℤ), ((a + j : ℕ) : ℤ), (l : ℤ)]).getD (d + 1) 0 = (s : ℤ) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [hk]
  have hgl : (xs₀ ++ [((a + i : ℕ) : ℤ), (s : ℤ), ((a + j : ℕ) : ℤ), (l : ℤ)]).getD (d + 3) 0 = (l : ℤ) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [hk]
  have hx3 : Op.app .add ((Atom.var (d + 1)).ev (xs₀ ++ [((a + i : ℕ) : ℤ), (s : ℤ), ((a + j : ℕ) : ℤ), (l : ℤ)]))
      ((Atom.var (d + 3)).ev (xs₀ ++ [((a + i : ℕ) : ℤ), (s : ℤ), ((a + j : ℕ) : ℤ), (l : ℤ)])) =
      ((s + l : ℕ) : ℤ) := by
    simp only [Op.app, Atom.ev, hgs, hgl]; push_cast; ring
  refine bind_K (by simp [hk]) .add (show (Atom.var (d + 1)).WS (d + 4) by simp [Atom.WS])
    (show (Atom.var (d + 3)).WS (d + 4) by simp [Atom.WS]) hx3
    (fun Z m hZ _ _ => by
      rw [Int.natAbs_natCast]
      have : 2 ^ B ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
      omega) ?_
  have hR := (rangeT_twin s l (s + l) le_rfl).mono (pre' := fun xs _ => xs = [(s : ℤ), (l : ℤ),
      ((s + l : ℕ) : ℤ)] ∧ True) (fun _ _ _ h => h.1) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
      (fun _ => le_rfl)
  have hW := leaf_call hR (d := d + 5) (args := [.var (d + 1), .var (d + 3), .var (d + 4)]) rfl
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> simp [Atom.WS])
    (xs₀ := xs₀ ++ [((a + i : ℕ) : ℤ), (s : ℤ), ((a + j : ℕ) : ℤ), (l : ℤ)] ++ [((s + l : ℕ) : ℤ)])
    (by
      simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
      have e4 : xs₀ ++ [((a + i : ℕ) : ℤ), (s : ℤ), ((a + j : ℕ) : ℤ), (l : ℤ)] ++ [((s + l : ℕ) : ℤ)] =
          xs₀ ++ [((a + i : ℕ) : ℤ), (s : ℤ), ((a + j : ℕ) : ℤ), (l : ℤ), ((s + l : ℕ) : ℤ)] := by simp
      rw [e4]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega)]
      simp [hk])
    (R := Q) (fun _ _ => trivial) B (Nat.zero_le _)
    (by intro Z _ a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> trivial)
  exact hW

theorem runsB_twin {d ia : ℕ} {xs₀ : List ℤ} (hk : xs₀.length = d) (hia : ia < d) {a : ℕ}
    (ha : xs₀.getD ia 0 = (a : ℤ)) {V : List ℕ} {Q : Mem → Prop} (hQ : StableH Q)
    (hQV : ∀ m, Q m → HeapAt m a (encL V)) {B : ℕ} (hVB : ∀ x ∈ V, 2 * x < 2 ^ B) :
    ∀ (ps : List (ℕ × ℕ)), (∀ ij ∈ ps, ij.1 < V.length ∧ ij.2 < V.length) →
    IsTwin (runsB d ia ps) d (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => encL (runsOf V ps))
      (fun _ => runsW V ps) (fun _ => B)
  | [], _ => by
    simp only [runsB, runsOf, runsW, List.flatMap_nil, List.map_nil, List.sum_nil]
    exact isTwin_skip _
  | (i, j) :: ps, hps => by
    have h1 := hps (i, j) (by simp)
    have h2 := runsB_twin hk hia ha hQ hQV hVB ps (fun ij hij => hps ij (by simp [hij]))
    have h3 := seqK hQ (blk_twin hk hia ha hQV h1.1 h1.2 hVB) h2
    simp only [runsB, runsOf, runsW, List.flatMap_cons, List.map_cons, List.sum_cons, encL_append]
    exact h3

/-!  ### Straight-line tables over the naturals -/

def nOp : Op → ℕ → ℕ → ℕ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .monus, a, b => a - b
  | .lt, a, b => if a < b then 1 else 0
  | .le, a, b => if a ≤ b then 1 else 0
  | .eq, a, b => if a = b then 1 else 0

def aN (V : List ℕ) : Atom → ℕ
  | .lit k => k.toNat
  | .var i => V.getD i 0

def nLets : List TN.Stp → List ℕ → List ℕ
  | [], V => V
  | (o, a, b) :: L, V => nLets L (V ++ [nOp o (aN V a) (aN V b)])

def aOK : Atom → Bool
  | .lit k => decide (0 ≤ k)
  | .var _ => true

def opOK : Op → Bool
  | .sub => false
  | _ => true

def stpOK (s : TN.Stp) : Bool := opOK s.1 && aOK s.2.1 && aOK s.2.2

theorem nOp_cast (o : Op) (ho : opOK o = true) (x y : ℕ) :
    o.app (x : ℤ) (y : ℤ) = ((nOp o x y : ℕ) : ℤ) := by
  cases o <;> simp only [Op.app, nOp, opOK] at ho ⊢
  · push_cast; rfl
  · exact absurd ho (by decide)
  · push_cast; rfl
  · push_cast; rfl
  · push_cast; rfl
  · omega
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all

export _root_.LinearQuerySynthesis.IBC.LP.TN (getD_map_cast)

theorem aN_cast (V : List ℕ) (a : Atom) (ha : aOK a = true) :
    a.ev (V.map (fun x : ℕ => (x : ℤ))) = ((aN V a : ℕ) : ℤ) := by
  cases a with
  | lit k =>
    simp only [aOK, decide_eq_true_eq] at ha
    simp only [Atom.ev, aN]
    omega
  | var i => exact getD_map_cast V i

theorem letsEnv_cast : ∀ (L : List TN.Stp) (V : List ℕ), L.all stpOK = true →
    TN.letsEnv L (V.map (fun x : ℕ => (x : ℤ))) = (nLets L V).map (fun x : ℕ => (x : ℤ))
  | [], _, _ => rfl
  | (o, a, b) :: L, V, h => by
    simp only [List.all_cons, Bool.and_eq_true, stpOK] at h
    obtain ⟨⟨⟨ho, ha⟩, hb⟩, hL⟩ := h
    simp only [TN.letsEnv, nLets]
    rw [aN_cast V a ha, aN_cast V b hb, nOp_cast o ho]
    have e : V.map (fun x : ℕ => (x : ℤ)) ++ [((nOp o (aN V a) (aN V b) : ℕ) : ℤ)] =
        (V ++ [nOp o (aN V a) (aN V b)]).map (fun x : ℕ => (x : ℤ)) := by simp
    rw [e, letsEnv_cast L _ hL]

theorem nLets_length : ∀ (L : List TN.Stp) (V : List ℕ), (nLets L V).length = V.length + L.length
  | [], V => by simp [nLets]
  | (o, a, b) :: L, V => by
    simp only [nLets, nLets_length L, List.length_append, List.length_cons, List.length_nil]
    omega

/-- **A table is a twin**: its environment is the natural mirror. -/
theorem tbl_twin (L : List TN.Stp) (V : List ℕ) {k : ℕ} (hV : V.length = k) (hok : L.all stpOK = true)
    (hws : TN.LetsWS k L) {T : LProg} {O : List ℤ} {WT BT : ℕ}
    (hT : IsTwin T (k + L.length) (fun ys _ => ys = (nLets L V).map (fun x : ℕ => (x : ℤ)))
      (fun _ _ => O) (fun _ => WT) (fun _ => BT))
    (W B : ℕ) (hW : L.length + WT ≤ W) (hB : BT ≤ B) (hv : ∀ x ∈ nLets L V, x < 2 ^ B) :
    IsTwin (TN.letsP L T) k (fun xs _ => xs = V.map (fun x : ℕ => (x : ℤ))) (fun _ _ => O) (fun _ => W)
      (fun _ => B) := by
  refine TN.lets_twin' L (V.map (fun x : ℕ => (x : ℤ))) (by simp [hV])
    (by rw [letsEnv_cast L V hok]; exact hT) hws W B hW hB ?_
  rw [letsEnv_cast L V hok]
  intro v hv'
  have hm : v ∈ (nLets L V).map (fun x : ℕ => (x : ℤ)) := List.mem_of_mem_drop hv'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
  simpa using hv x hx

/-- The variables `0, …, N - 1`. -/
def allVars (N : ℕ) : List Atom := (List.range N).map Atom.var

/-- **A straight-line table written out**: the binders `L` on `V`, then every value. -/
def letsOutP (L : List TN.Stp) (N : ℕ) : LProg := TN.letsP L (outsP (allVars N))

theorem map_ev_allVars (ys : List ℤ) : (allVars ys.length).map (Atom.ev ys) = ys := by
  apply List.ext_getElem
  · simp [allVars]
  · intro i h1 h2
    simp only [allVars, List.getElem_map, List.getElem_range, Atom.ev]
    rw [List.getD_eq_getElem _ _ h2]

theorem lets_out_twin (L : List TN.Stp) (V : List ℕ) {k : ℕ} (hV : V.length = k) (hok : L.all stpOK = true)
    (hws : TN.LetsWS k L) (B : ℕ) (hv : ∀ x ∈ nLets L V, x < 2 ^ B) :
    IsTwin (letsOutP L (k + L.length)) k (fun xs _ => xs = V.map (fun x : ℕ => (x : ℤ)))
      (fun _ _ => encL (nLets L V)) (fun _ => L.length + 2 * (k + L.length)) (fun _ => B) := by
  have hT : IsTwin (outsP (allVars (k + L.length))) (k + L.length)
      (fun ys _ => ys = (nLets L V).map (fun x : ℕ => (x : ℤ)))
      (fun _ _ => encL (nLets L V)) (fun _ => 2 * (k + L.length)) (fun _ => B) := by
    have h := isTwin_outs (k := k + L.length) (pre := fun ys _ => ys = (nLets L V).map (fun x : ℕ => (x : ℤ)))
      (B := fun _ => B) (allVars (k + L.length))
      (by intro a ha; simp only [allVars, List.mem_map, List.mem_range] at ha
          obtain ⟨i, hi, rfl⟩ := ha; exact hi)
      (by intro _ _ _ a ha; simp only [allVars, List.mem_map] at ha; obtain ⟨i, _, rfl⟩ := ha; trivial)
    refine h.mono (fun _ _ _ h => h) (fun xs _ hl hp => ?_) (fun _ => by simp [allVars]) (fun _ => le_rfl)
    rw [hp]
    have hlen : ((nLets L V).map (fun x : ℕ => (x : ℤ))).length = k + L.length := by
      simp [nLets_length, hV]
    rw [← hlen, map_ev_allVars]
    rfl
  exact tbl_twin L V hV hok hws hT _ B le_rfl le_rfl hv

/-!  ### Bounds `c s^d t^e` -/

abbrev Bd : Type := ℕ × ℕ × ℕ

def bev (s t : ℕ) (b : Bd) : ℕ := b.1 * s ^ b.2.1 * t ^ b.2.2

def bOp : Op → Bd → Bd → Bd
  | .add, a, b => (a.1 + b.1, max a.2.1 b.2.1, max a.2.2 b.2.2)
  | .mul, a, b => (a.1 * b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  | .lt, _, _ => (1, 0, 0)
  | .le, _, _ => (1, 0, 0)
  | .eq, _, _ => (1, 0, 0)
  | _, a, _ => a

def bA (bs : List Bd) : Atom → Bd
  | .lit k => (k.toNat, 0, 0)
  | .var i => bs.getD i (0, 0, 0)

def bLets : List TN.Stp → List Bd → List Bd
  | [], bs => bs
  | (o, a, b) :: L, bs => bLets L (bs ++ [bOp o (bA bs a) (bA bs b)])

variable {s t : ℕ}

theorem bev_mono (hs : 1 ≤ s) (ht : 1 ≤ t) {c d e d' e' : ℕ} (hd : d ≤ d') (he : e ≤ e') :
    bev s t (c, d, e) ≤ bev s t (c, d', e') := by
  unfold bev
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs hd)) (Nat.pow_le_pow_right ht he)

theorem nOp_le (hs : 1 ≤ s) (ht : 1 ≤ t) (o : Op) {x y : ℕ} {a b : Bd} (hx : x ≤ bev s t a)
    (hy : y ≤ bev s t b) : nOp o x y ≤ bev s t (bOp o a b) := by
  obtain ⟨ca, da, ea⟩ := a
  obtain ⟨cb, db, eb⟩ := b
  cases o
  · simp only [nOp, bOp]
    have h1 := bev_mono hs ht (c := ca) (le_max_left da db) (le_max_left ea eb)
    have h2 := bev_mono hs ht (c := cb) (le_max_right da db) (le_max_right ea eb)
    have h3 : bev s t (ca + cb, max da db, max ea eb) =
        bev s t (ca, max da db, max ea eb) + bev s t (cb, max da db, max ea eb) := by
      unfold bev; ring
    omega
  · exact le_trans (Nat.sub_le _ _) hx
  · simp only [nOp, bOp]
    have h3 : bev s t (ca * cb, da + db, ea + eb) = bev s t (ca, da, ea) * bev s t (cb, db, eb) := by
      unfold bev; ring
    rw [h3]
    exact Nat.mul_le_mul hx hy
  · exact le_trans (Nat.div_le_self _ _) hx
  · exact le_trans (Nat.mod_le _ _) hx
  · exact le_trans (Nat.sub_le _ _) hx
  · simp only [nOp, bOp, bev]; split_ifs <;> simp
  · simp only [nOp, bOp, bev]; split_ifs <;> simp
  · simp only [nOp, bOp, bev]; split_ifs <;> simp

/-- The values are below their bounds. -/
def BdOK (s t : ℕ) (V : List ℕ) (bs : List Bd) : Prop :=
  V.length = bs.length ∧ ∀ i, V.getD i 0 ≤ bev s t (bs.getD i (0, 0, 0))

theorem bdOK_append {V : List ℕ} {bs : List Bd} (h : BdOK s t V bs) {x : ℕ} {b : Bd}
    (hx : x ≤ bev s t b) : BdOK s t (V ++ [x]) (bs ++ [b]) := by
  obtain ⟨hl, hi⟩ := h
  refine ⟨by simp [hl], fun i => ?_⟩
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : i < V.length
  · rw [List.getElem?_append_left h1, List.getElem?_append_left (by omega)]
    have := hi i
    simpa [List.getD_eq_getElem?_getD] using this
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl]
    by_cases h2 : i - bs.length = 0
    · rw [h2]; simpa using hx
    · have h3 : 1 ≤ i - bs.length := by omega
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      simp [bev]

theorem bdOK_aN {V : List ℕ} {bs : List Bd} (h : BdOK s t V bs) (a : Atom) :
    aN V a ≤ bev s t (bA bs a) := by
  cases a with
  | lit k => simp [aN, bA, bev]
  | var i => exact h.2 i

theorem bLets_ok (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∀ (L : List TN.Stp) (V : List ℕ) (bs : List Bd), BdOK s t V bs → BdOK s t (nLets L V) (bLets L bs)
  | [], _, _, h => h
  | (o, a, b) :: L, _, _, h =>
    bLets_ok hs ht L _ _ (bdOK_append h (nOp_le hs ht o (bdOK_aN h a) (bdOK_aN h b)))

/-- **Every value below one bound** `c s^d t^e`. -/
theorem bdOK_le (hs : 1 ≤ s) (ht : 1 ≤ t) {V : List ℕ} {bs : List Bd} (h : BdOK s t V bs) {c d e : ℕ}
    (hb : ∀ b ∈ bs, b.1 ≤ c ∧ b.2.1 ≤ d ∧ b.2.2 ≤ e) : ∀ x ∈ V, x ≤ c * s ^ d * t ^ e := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have h1 := h.2 i
  have hi' : i < bs.length := by rw [← h.1]; exact hi
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at h1
  obtain ⟨hc, hd, he⟩ := hb _ (List.getElem_mem hi')
  refine le_trans h1 ?_
  unfold bev
  exact Nat.mul_le_mul (Nat.mul_le_mul hc (Nat.pow_le_pow_right hs hd)) (Nat.pow_le_pow_right ht he)

end TW12K

end LP

end IBC

end LinearQuerySynthesis

