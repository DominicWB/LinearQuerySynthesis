import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcRows

set_option autoImplicit false

/-!
`buildP_pt`: over `bA`, `buildP ec` pushes the powers, the rows (`rowsC`) and the index (`idxC`), then
runs `ec` at the levels `eEnv` (the heap length at entry `h0`, the rows at `h0 + jW + 1`, the index
right after them), with the facts `HeapAt` of the rows and of the index.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen

/-- The rows of all tag codes below `nT`. -/
def rowsC (J jW cE K q KW G S A nT : ℕ) : List ℤ :=
  (List.range nT).flatMap fun c => encRow (rowZ J jW cE K q KW G S A c)

/-- The index: the start of each row and its length. -/
def idxC (aR A nT : ℕ) : List ℤ := (List.range nT).flatMap fun c => [((aR + c * (A * 2) : ℕ) : ℤ), (A : ℤ)]

/-- The levels at which `buildP` runs `ec`. -/
def eEnv (J jW cE K q KW G S A nT a Lin cW cWK resp h0 : ℕ) : List ℤ :=
  bA J jW cE K q KW G S A nT a Lin cW cWK resp ++ [(h0 : ℤ), ((h0 + jW + 1 : ℕ) : ℤ), ((jW + 3 : ℕ) : ℤ),
    ((K * 3 : ℕ) : ℤ), ((K * 3 + q : ℕ) : ℤ), ((K * 2 : ℕ) : ℤ), ((K * 2 + G : ℕ) : ℤ),
    ((K * 2 + G + 1 : ℕ) : ℤ), ((G + 1 : ℕ) : ℤ), ((A * 2 : ℕ) : ℤ), ((h0 + jW + 1 + nT * (A * 2) : ℕ) : ℤ)]

/-- The work of the builder before `ec`. -/
def wBuild (jW A nT : ℕ) : ℕ := 30 + 8 * jW + nT * (wRow A + 2) + nT * 8

theorem length_encRow_rowZ (J jW cE K q KW G S A c : ℕ) : (encRow (rowZ J jW cE K q KW G S A c)).length = A * 2 := by
  rw [length_encRow]; simp [rowZ]; ring

theorem length_rowsC (J jW cE K q KW G S A nT : ℕ) : (rowsC J jW cE K q KW G S A nT).length = nT * (A * 2) := by
  induction nT with
  | zero => simp [rowsC]
  | succ n ih =>
    rw [rowsC, List.range_succ, List.flatMap_append, List.length_append, ← rowsC, ih]
    simp [length_encRow_rowZ]; ring

theorem pwL_succ (i : ℕ) : pwL (i + 1) = pwL i ++ [((2 ^ i * 2 : ℕ) : ℤ)] := by
  simp only [pwL, List.range_succ (n := i + 1), List.map_append, List.map_singleton, pow_succ]

theorem pwL_flat (jW : ℕ) : [((1 : ℕ) : ℤ)] ++ (List.range jW).flatMap (fun i => [((2 ^ i * 2 : ℕ) : ℤ)]) = pwL jW := by
  induction jW with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, ← List.append_assoc, ih, pwL_succ]; simp

theorem heapAt_of_eq {m : Mem} {H l : List ℤ} {a : ℕ} (h : m.heap = H ++ l) (ha : H.length = a) :
    HeapAt m a l := by
  subst ha
  refine ⟨by rw [h, List.length_append], fun j hj => ?_⟩
  rw [h]
  simp [List.getD_eq_getElem?_getD, hj]

theorem heapAt_ext {m m' : Mem} {t : List ℤ} (h : m'.heap = m.heap ++ t) {a : ℕ} {l : List ℤ}
    (hl : HeapAt m a l) : HeapAt m' a l := by
  refine ⟨by rw [h, List.length_append]; have := hl.1; omega, fun j hj => ?_⟩
  rw [h, getD_append_lt (by have := hl.1; omega)]
  exact hl.2 j hj

theorem heapAt_snoc {m m' : Mem} {a : ℕ} {l : List ℤ} {x : ℤ} (hl : HeapAt m a l)
    (hlen : m.heap.length = a + l.length) (h : m'.heap = m.heap ++ [x]) : HeapAt m' a (l ++ [x]) := by
  refine ⟨by rw [h]; simp [hlen]; omega, fun j hj => ?_⟩
  rw [h]
  rcases Nat.lt_or_ge j l.length with hj' | hj'
  · rw [getD_append_lt (by omega), getD_append_lt hj']
    exact hl.2 j hj'
  · have e : j = l.length := by simp at hj; omega
    subst e
    rw [← hlen, getD_snoc_eq, getD_snoc_eq]

theorem pt_bindN {L : List ℤ} {Q : Mem → Prop} (o : Op) (a b : Atom) (ha : a.WS L.length) (hb : b.WS L.length)
    {body : LProg} {x : ℕ} {ob : List ℤ} {Wb Bb : ℕ} (hx : o.app (a.ev L) (b.ev L) = (x : ℤ))
    (hxB : x < 2 ^ Bb) (h : PT body (L ++ [(x : ℤ)]) Q ob Wb Bb) :
    PT (.bind o a b body) L Q ob (1 + Wb) Bb :=
  pt_bind o a b ha hb hx h (fun _ _ hB _ _ _ _ => by
    rw [Int.natAbs_natCast]; exact lt_of_lt_of_le hxB (Nat.pow_le_pow_right (by norm_num) hB))

/-! ### The powers -/

theorem pwB_ph {Q₀ : Mem → Prop} {J jW cE K q KW G S A nT a Lin cW cWK resp h0 Bb i : ℕ}
    (hi : i < jW) (hpw : jW < Bb) :
    PH pwB (bA J jW cE K q KW G S A nT a Lin cW cWK resp ++ [(h0 : ℤ)] ++ [(i : ℤ)])
      (fun m => Q₀ m ∧ m.heap.length = h0 + 1 + i ∧ HeapAt m h0 (pwL i)) [] 6 Bb [((2 ^ i * 2 : ℕ) : ℤ)] := by
  unfold pwB bA
  simp only [List.cons_append, List.nil_append]
  refine ph_mono (W := 1 + (2 + (1 + 2))) ?_ (by norm_num) le_rfl
  refine ph_bindP .add (v 15) (v 16) (by wsr) (by wsr) (x := h0 + i) (app_add' h0 i)
    (fun m hm => by rw [hm.2.1]; omega) ?_
  flat
  refine ph_hget (v 17) (by wsr) (x := ((2 ^ i : ℕ) : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · show m.heap.getD ((((h0 + i : ℕ) : ℤ)).toNat) 0 = _
    rw [Int.toNat_natCast, heapAt_read hm.2.2 (by rw [length_pwL]; omega), pwL_getD (by omega)]
  · show (((h0 + i : ℕ) : ℤ)).toNat < _
    rw [Int.toNat_natCast, hm.2.1]; omega
  flat
  have h2 : 2 ^ i * 2 < 2 ^ Bb := by
    rw [← pow_succ]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine ph_bindN .mul (v 18) (c 2) (by wsr) (by wsr) (x := 2 ^ i * 2) (app_mul' _ 2) h2 ?_
  flat
  exact ph_mono (ph_push (v 19) (by wsr) rfl) le_rfl (Nat.zero_le _)

theorem pw2P_ph {Q₀ : Mem → Prop} (hS : StableM Q₀) {J jW cE K q KW G S A nT a Lin cW cWK resp h0 Bb : ℕ}
    (hpw : jW < Bb) :
    PH pw2P (bA J jW cE K q KW G S A nT a Lin cW cWK resp ++ [(h0 : ℤ)]) (fun m => Q₀ m ∧ m.heap.length = h0)
      [] (2 + (2 + jW * (6 + 2))) (max 1 Bb) (pwL jW) := by
  unfold pw2P
  have hloop := ph_loopS (L := bA J jW cE K q KW G S A nT a Lin cW cWK resp ++ [(h0 : ℤ)]) (v 1) (by wsr) rfl
    (C := jW) (Int.toNat_natCast jW) (body := pwB) (by simp [pwB, LProg.WS, Atom.WS, bA])
    (fun i m => Q₀ m ∧ m.heap.length = h0 + 1 + i ∧ HeapAt m h0 (pwL i)) (fun _ => []) (fun _ => 6) Bb
    (fun i => [((2 ^ i * 2 : ℕ) : ℤ)]) (fun i hi => pwB_ph hi hpw) (fun i hi m hm => ?_)
  · refine ph_eq (ph_mono (ph_seq (ph_push (c 1) trivial (x := ((1 : ℕ) : ℤ)) rfl) (fun m hm => ?_) hloop)
      (le_of_eq ?_) le_rfl) (by simp) (pwL_flat jW)
    · refine ⟨hS m _ _ hm.1, ?_, ?_⟩
      · show (m.heap ++ [_]).length = _; simp [hm.2]
      · refine heapAt_of_eq (H := m.heap) (show (m.heap ++ [_]) = _ ++ _ from rfl) hm.2
    · simp [Finset.sum_const]
  · have e := (pwB_ph (Q₀ := Q₀) (J := J) (cE := cE) (K := K) (q := q) (KW := KW) (G := G) (S := S) (A := A)
      (nT := nT) (a := a) (Lin := Lin) (cW := cW) (cWK := cWK) (resp := resp) (h0 := h0) hi hpw).2 m hm
    refine ⟨hS m _ _ hm.1, by rw [e, List.length_append, hm.2.1]; simp; omega, ?_⟩
    rw [pwL_succ]
    exact heapAt_snoc hm.2.2 (by rw [hm.2.1, length_pwL]; omega) e

end TW5

end LP

end IBC

end LinearQuerySynthesis

