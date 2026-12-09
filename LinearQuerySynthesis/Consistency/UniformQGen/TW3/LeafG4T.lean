import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafG4

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `leaf_callM`, `np_and`, `IsTwin.of_imp`: calls and preconditions;
* atom-list checks by evaluation (`Atom.wsb`, `Atom.litb`);
* **`dtTm_twin`**, **`dtTp_twin`**: the two let-program templates; **`dtO_twin`**: the output map
  (two loops);
* Downstream: `g4_chainG` is proved in `TW3/LeafG4C.lean`, and `g4Leaf` (`G4Leaf`) in `TW3/LeafG4F.lean`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX

/-! ### Calls and preconditions -/

/-- **A twin called** on arguments evaluating to its parameters (memory precondition). -/
theorem leaf_callM {T : LProg} {k d : ℕ} {xs₀ ys₀ : List ℤ} {A : Mem → Prop} {v : List ℤ} {W B : ℕ}
    (h : IsTwin T k (fun xs m => xs = ys₀ ∧ A m) (fun _ _ => v) (fun _ => W) (fun _ => B))
    {args : List Atom} (hk : args.length = k) (hargs : ∀ a ∈ args, a.WS d) (hv : argVals xs₀ args = ys₀)
    {R : Mem → Prop} (hA : ∀ m, R m → A m) (B' : ℕ) (hB : B ≤ B') (hlit : ∀ Z, B' ≤ Z → ∀ a ∈ args, a.Lit Z) :
    IsTwin (T.call k d args) d (fun xs m => xs = xs₀ ∧ R m) (fun _ _ => v) (fun _ => W) (fun _ => B') :=
  h.callT hk hargs (fun xs m => xs = xs₀ ∧ R m)
    (fun ys m _ hp => by obtain ⟨rfl, hr⟩ := hp; exact ⟨hv, hA m hr⟩) (fun _ => W) (fun _ => B')
    (fun _ _ _ _ => le_refl _) (fun Z _ _ _ _ hZ => ⟨le_trans hB hZ, hlit Z hZ⟩)

theorem np_and {T : LProg} {k : ℕ} {ys₀ : List ℤ} {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ}
    (h : IsTwin T k (fun xs _ => xs = ys₀) out W B) :
    IsTwin T k (fun xs _ => xs = ys₀ ∧ True) out W B :=
  h.mono (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ => le_refl _) (fun _ => le_refl _)

/-- **A twin under a hypothesis**, given its well-scopedness. -/
theorem IsTwin.of_imp {T : LProg} {k : ℕ} {ys₀ : List ℤ} {A : Prop} {R : Mem → Prop}
    {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} (hws : T.WS k)
    (h : A → IsTwin T k (fun xs m => xs = ys₀ ∧ R m) out W B) :
    IsTwin T k (fun xs m => xs = ys₀ ∧ (A ∧ R m)) out W B where
  ws := hws
  run xs m hl hp := (h hp.2.1).run xs m hl ⟨hp.1, hp.2.2⟩
  work xs m hl hp := (h hp.2.1).work xs m hl ⟨hp.1, hp.2.2⟩
  fits Z xs m hl hp := (h hp.2.1).fits Z xs m hl ⟨hp.1, hp.2.2⟩

/-!
 ### The chain steps, their checks last

The checks of a chain step (the parameter list's length, the bound value, the heap address, the
arguments of a call) come last, as auto-parameters proved by `evx`: rewriting flattens the parameter
list and reads the entry (the lesson: `simp only` instead of unfolding by `rfl`/`show`). Elaborated
as one term, a chain of forty steps then takes seconds.
-/

/-- Rewrite a parameter list to a flat list and read its entries (no closing step). -/
macro "evs" : tactic => `(tactic| simp only [Atom.ev, Op.app, argVals, List.map_cons, List.map_nil,
  List.append_assoc, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
  Int.toNat_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, List.length_append,
  List.length_cons, List.length_nil])

/-- `evs`, then close by `rfl`, `ring_nf` or `omega`. -/
macro "evx" : tactic => `(tactic| (evs <;> (try rfl) <;> (try ring_nf) <;> (try omega)))

/-- `mat_K`, the length check last. -/
theorem mat_A {TR body : LProg} {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop}
    (hQ : StableH Q) {v u : List ℤ} {WR Wb B : ℕ}
    (hR : IsTwin TR k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => v) (fun _ => WR) (fun _ => B))
    (hb : ∀ h : ℕ, IsTwin body (k + 3)
      (fun ys m => ys = xs₀ ++ [(v.length : ℤ), ((h + v.length : ℕ) : ℤ), (h : ℤ)] ∧ Q m ∧ HeapAt m h v)
      (fun _ _ => u) (fun _ => Wb) (fun _ => B)) (hk : xs₀.length = k := by evx) :
    IsTwin (matP k (shiftP TR k 1) body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u)
      (fun _ => 8 * WR + Wb + 10) (fun _ => B) := mat_K hk hQ hR hb

/-- `bind_K`, the value and length checks last. -/
theorem bind_A {body : LProg} {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop} {u : List ℤ}
    {Wb B : ℕ} (o : Op) {a b : Atom} (ha : a.WS k) (hb : b.WS k) {x : ℤ}
    (hxB : ∀ Z m, B ≤ Z → Q m → MemB Z m → x.natAbs < 2 ^ Z)
    (hbody : IsTwin body (k + 1) (fun ys m => ys = xs₀ ++ [x] ∧ Q m) (fun _ _ => u) (fun _ => Wb)
      (fun _ => B)) (hx : o.app (a.ev xs₀) (b.ev xs₀) = x := by evx) (hk : xs₀.length = k := by evx) :
    IsTwin (.bind o a b body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 1 + Wb)
      (fun _ => B) := bind_K hk o ha hb hx hxB hbody

/-- `hget_K`, the address and length checks last. -/
theorem hget_A {body : LProg} {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop} {u : List ℤ}
    {Wb B : ℕ} {a : Atom} (ha : a.WS k) {A : ℕ} {x : ℤ}
    (hQx : ∀ m, Q m → A < m.heap.length ∧ m.heap.getD A 0 = x)
    (hbody : IsTwin body (k + 1) (fun ys m => ys = xs₀ ++ [x] ∧ Q m) (fun _ _ => u) (fun _ => Wb)
      (fun _ => B)) (hA : (a.ev xs₀).toNat = A := by evx) (hk : xs₀.length = k := by evx) :
    IsTwin (.hget a body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 2 + Wb)
      (fun _ => B) := hget_K hk ha hA hQx hbody

/-- `leaf_callM`, the two checks last. -/
theorem call_A {T : LProg} {k d : ℕ} {xs₀ ys₀ : List ℤ} {A : Mem → Prop} {v : List ℤ} {W B : ℕ}
    (h : IsTwin T k (fun xs m => xs = ys₀ ∧ A m) (fun _ _ => v) (fun _ => W) (fun _ => B))
    {args : List Atom} (hargs : ∀ a ∈ args, a.WS d)
    {R : Mem → Prop} (hA : ∀ m, R m → A m) (B' : ℕ) (hB : B ≤ B') (hlit : ∀ Z, B' ≤ Z → ∀ a ∈ args, a.Lit Z)
    (hk : args.length = k := by rfl) (hv : argVals xs₀ args = ys₀ := by evx) :
    IsTwin (T.call k d args) d (fun xs m => xs = xs₀ ∧ R m) (fun _ _ => v) (fun _ => W) (fun _ => B') :=
  leaf_callM h hk hargs hv hA B' hB hlit

/-- The body of `lpermCan_twin` (TwinLX IfaceB). -/
def LPT (T : LProg) (C j : ℕ) : Prop :=
  ∀ (Wd K n G : ℕ) (dflt : LocW Wd K n G)
    (xsF xsI : List LE) (oF oI : Fin (n * K) → ℕ × ℕ) (ν : LocW Wd K n G → ℕ)
    (z aν aF aI aoF aoI : ℕ),
    IsTwin T 13 (fun ys m => ys = [(Wd : ℤ), (K : ℤ), (n : ℤ), (G : ℤ),
        (((Enum.equiv dflt : Fin (Enum.card (LocW Wd K n G))) : ℕ) : ℤ), (z : ℤ), (aν : ℤ), (aF : ℤ),
        ((encLEs xsF).length : ℤ), (aI : ℤ), ((encLEs xsI).length : ℤ), (aoF : ℤ), (aoI : ℤ)] ∧
        HeapAt m aν (encL ((Enum.labels (LocW Wd K n G)).map ν)) ∧
        HeapAt m aF (encLEs xsF) ∧ HeapAt m aI (encLEs xsI) ∧
        HeapAt m aoF (TwinRC.encPr (List.ofFn oF)) ∧ HeapAt m aoI (TwinRC.encPr (List.ofFn oI)) ∧
        LLetsOK xsF n ∧ LLetsOK xsI n ∧ 1 ≤ Wd ∧
        (∀ q, (oF q).1 < n + xsF.length ∧ (oF q).2 < Wd) ∧
        (∀ q, (oI q).1 < n + xsI.length ∧ (oI q).2 < Wd))
      (fun _ _ => encCz z (ECirc.map ν (lpermCan Wd K n G dflt xsF xsI oF oI)))
      (fun _ => C * (n * (Wd + K) + Wd + G + (encLEs xsF).length + (encLEs xsI).length + z + 1) ^ j)
      (fun _ => C)

theorem lpermCan_twin' : ∃ (T : LProg) (C j : ℕ), LPT T C j := lpermCan_twin

/-! ### Small facts -/

theorem ws_var {i d : ℕ} (h : i < d) : (Atom.var i).WS d := h

theorem heapAt_read {m : Mem} {h : ℕ} {v : List ℤ} (hH : HeapAt m h v) {j : ℕ} (hj : j < v.length) {x : ℤ}
    (hx : v.getD j 0 = x) : h + j < m.heap.length ∧ m.heap.getD (h + j) 0 = x := by
  obtain ⟨h1, h2⟩ := tw3_heapAt_get hH hj
  exact ⟨h1, h2.trans hx⟩

theorem heapAt_addr {Z : ℕ} {m : Mem} {h : ℕ} {v : List ℤ} (hH : HeapAt m h v) {j : ℕ} (hj : j < v.length)
    (hM : MemB Z m) : ((h + j : ℕ) : ℤ).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]
  have := hH.1
  have := hM.2.2.2
  omega

theorem val_lt {v B Z : ℕ} (hv : v ≤ B) (hZ : B ≤ Z) : ((v : ℕ) : ℤ).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]
  exact lt_of_le_of_lt (hv.trans hZ) Nat.lt_two_pow_self

macro "stab" : tactic =>
  `(tactic| repeat' first | exact stableH_heapAt _ _ | exact stableH_const _ | apply stableH_and)

/-! ### Atom lists checked by evaluation -/

def Atom.wsb (d : ℕ) : Atom → Bool
  | .lit _ => true
  | .var i => decide (i < d)

def Atom.litb (c : ℕ) : Atom → Bool
  | .lit k => decide (k.natAbs < c)
  | .var _ => true

theorem atoms_ws {d : ℕ} {as : List Atom} (h : as.all (Atom.wsb d) = true) : ∀ a ∈ as, a.WS d := by
  intro a ha
  have := List.all_eq_true.1 h a ha
  cases a with
  | lit _ => trivial
  | var i => simpa [Atom.wsb, Atom.WS] using this

theorem atoms_lit {as : List Atom} (h : as.all (Atom.litb 32) = true) :
    ∀ Z, 5 ≤ Z → ∀ a ∈ as, a.Lit Z := by
  intro Z hZ a ha
  have := List.all_eq_true.1 h a ha
  cases a with
  | var _ => trivial
  | lit k =>
    have h1 : k.natAbs < 32 := by simpa [Atom.litb] using this
    have h2 : (32 : ℕ) ≤ 2 ^ Z := by
      calc (32 : ℕ) = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
    show k.natAbs < 2 ^ Z
    omega

/-! ### The templates and the output map -/

set_option maxRecDepth 20000 in
theorem dtTm_twin (k mb L B : ℕ) (hB : 5 ≤ B) :
    IsTwin (outsP (dtAtoms 3)) 6 (fun xs _ => xs = dtPar k mb L ∧ True)
      (fun _ _ => encLEs (ldtProg k mb L (-1))) (fun _ => 400) (fun _ => B) :=
  (isTwin_outs (B := fun _ => B) (dtAtoms 3) (atoms_ws (by rfl))
      (fun _ Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))).mono (fun _ _ _ h => h)
    (fun _ _ _ hp => by rw [hp.1]; exact dtAtoms_ev_m k mb L) (fun _ => by rw [dtAtoms_length])
    (fun _ => le_refl _)

set_option maxRecDepth 20000 in
theorem dtTp_twin (k mb L B : ℕ) (hB : 5 ≤ B) :
    IsTwin (outsP (dtAtoms 2)) 6 (fun xs _ => xs = dtPar k mb L ∧ True)
      (fun _ _ => encLEs (ldtProg k mb L 1)) (fun _ => 400) (fun _ => B) :=
  (isTwin_outs (B := fun _ => B) (dtAtoms 2) (atoms_ws (by rfl))
      (fun _ Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))).mono (fun _ _ _ h => h)
    (fun _ _ _ hp => by rw [hp.1]; exact dtAtoms_ev_p k mb L) (fun _ => by rw [dtAtoms_length])
    (fun _ => le_refl _)

set_option maxRecDepth 20000 in
theorem encLEs_dt_len (k mb L : ℕ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : (encLEs (ldtProg k mb L σ)).length = 200 := by
  rcases hσ with rfl | rfl
  · rw [← dtAtoms_ev_p, List.length_map, dtAtoms_length]
  · rw [← dtAtoms_ev_m, List.length_map, dtAtoms_length]

/-- One loop writing `[c, j]` for `j < K`, `K` the parameter at `v`. -/
theorem pairLoop_twin (c : ℤ) (hc : c.natAbs < 32) {v : ℕ} (hv : v < 2) (xs₀ : List ℤ) (hl : xs₀.length = 2)
    (K : ℕ) (hK : xs₀.getD v 0 = (K : ℤ)) (B : ℕ) (hB : 5 ≤ B) :
    IsTwin (.loop (.var v) (outsP [.lit c, .var 2])) 2 (fun xs _ => xs = xs₀ ∧ True)
      (fun _ _ => (List.range K).flatMap fun j : ℕ => [c, (j : ℤ)]) (fun _ => 2 + K * (4 + 2))
      (fun _ => B) := by
  have hb := isTwin_outs (k := 3) (pre := fun _ _ => True) (B := fun _ => B) [.lit c, .var 2]
    (atoms_ws (by simp [Atom.wsb]))
    (fun _ Z hZ => atoms_lit (by simp [Atom.litb, hc]) Z (le_trans hB hZ))
  refine (hb.loop (.var v) (by simp [Atom.WS]; omega) (fun _ => K) (fun _ => 4) ?_ (fun _ _ _ _ _ _ => trivial)
    ?_ (fun _ _ _ _ _ _ => by simp) (fun _ => B) (fun _ _ _ _ _ _ => le_refl _)).mono (fun _ _ _ h => h) ?_
    (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro xs m - ⟨rfl, -⟩
    show (xs.getD v 0).toNat = K
    rw [hK]
    simp
  · rintro xs m i - ⟨rfl, -⟩ -
    exact ⟨rfl, trivial⟩
  · rintro xs m - ⟨rfl, -⟩
    congr 1
    funext j
    simp only [List.map_cons, List.map_nil, Atom.ev]
    rw [getD_snoc_len hl.symm]

/-- The writer of the degree test's output map over `[k, mb]`. -/
def dtOP : LProg :=
  .seq (.loop (.var 0) (outsP [.lit 0, .var 2]))
    (.seq (.loop (.var 1) (outsP [.lit 20, .var 2])) (outsP [.lit 22, .lit 0]))

theorem dtO_twin (k mb B : ℕ) (hB : 5 ≤ B) :
    IsTwin dtOP 2 (fun xs _ => xs = [(k : ℤ), (mb : ℤ)] ∧ True)
      (fun _ _ => TwinRC.encPr (List.ofFn (ldtO k mb))) (fun _ => 2 + k * (4 + 2) + (2 + mb * (4 + 2) + 4))
      (fun _ => B) := by
  have h0 := pairLoop_twin 0 (by norm_num) (v := 0) (by norm_num) [(k : ℤ), (mb : ℤ)] rfl k rfl B hB
  have h1 := pairLoop_twin 20 (by norm_num) (v := 1) (by norm_num) [(k : ℤ), (mb : ℤ)] rfl mb rfl B hB
  have h2 := isTwin_outs (k := 2) (pre := fun xs _ => xs = [(k : ℤ), (mb : ℤ)] ∧ True) (B := fun _ => B)
    [.lit 22, .lit 0] (atoms_ws (by simp [Atom.wsb]))
    (fun _ Z hZ => atoms_lit (by simp [Atom.litb]) Z (le_trans hB hZ))
  have h12 := h1.seq h2 (fun xs m _ hp => hp)
  have h012 := h0.seq h12 (fun xs m _ hp => hp)
  refine h012.mono (fun _ _ _ h => h) ?_ (fun _ => le_refl _) (fun _ => le_refl _)
  intro xs m _ _
  rw [encPr_ldtO]
  rfl

end GenA2

end RS

end Refined

end LinearQuerySynthesis
