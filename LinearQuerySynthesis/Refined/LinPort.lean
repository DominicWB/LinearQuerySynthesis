/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.LinSwap

/-!
# The port test with a linear number of gates

The bit `[all z_i = 0 ∧ c < D]` (or its negation) of `n` bits `z` and a `K`-bit number `c`, read as
one word `V = Z + 2^n c` of `n + K` data bits and width `n + K + 3`: `c = ⌊V / 2^n⌋`,
`Z = V - 2^n c`, `[Z = 0]`, `[c < D]` and their conjunction. It uses `46 (n + K + 3)` gates per
program.

* `lportProg`, **`lportProg_spec`**;
* `lportC`, **`Impl.of_lportTest`**: the analogue of `Elem.Impl.of_portTest`;
* `length_lportC_le`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Refined

namespace LX

open Matrix SLC Elem

/-! ### Bits -/

/-- The number of `a + b` bits: the low `a` bits and the high `b` bits. -/
theorem lbitsNat_add {a b : ℕ} (w : Fin (a + b) → ZMod 2) :
    bitsNat w = bitsNat (fun j : Fin a => w ⟨j, by omega⟩) +
      2 ^ a * bitsNat (fun j : Fin b => w ⟨a + j, by omega⟩) := by
  rw [bitsNat_eq_sum, bitsNat_eq_sum, bitsNat_eq_sum, Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : Fin.natAdd a j = ⟨a + j, by omega⟩ := rfl
  rw [e]
  simp only [pow_add]
  ring

theorem lbitsNat_eq_zero_iff {K : ℕ} (w : Fin K → ZMod 2) : bitsNat w = 0 ↔ ∀ j, w j = 0 := by
  constructor
  · intro h j
    have := natBits_bitsNat w
    rw [h] at this
    rw [← this]
    apply ZMod.val_injective
    rw [natBits_apply]; simp
  · intro h
    rw [bitsNat_eq_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [h j]; simp

/-! ### The program -/

/-- **The port-test program** on the word `V = Z + 2^n c` (variable `0`): `1` is `c`, `2` is
`2^n c`, `3` is `Z`, `4` is `[Z = 0]`, `5` is `[c < D]`, `6` the conjunction, `7` its negation. -/
def lportProg (n K D : ℕ) : List LE :=
  [.e (.sar (.var 0) n), .shl 1 n, .e (.sub (.var 0) (.var 2)),
    .e (.sub (.cst 0) (.sar (.sub (.var 3) (.cst 1)) n)),
    .e (.sub (.cst 0) (.sar (.sub (.var 1) (.cst D)) K)),
    .e (.sar (.add (.var 4) (.var 5)) 1),
    .e (.sub (.cst 1) (.var 6))]

theorem lportProg_ok (n K D : ℕ) : LLetsOK (lportProg n K D) 1 := by
  refine lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_
    (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_nil _)))))))
  all_goals simp only [LE.VarsLt, WExp.VarsLt, true_and, and_true]
  all_goals omega

theorem lletsCost_lportProg (n K D W : ℕ) : lletsCost W (lportProg n K D) = 46 * W := by
  simp only [lletsCost, lportProg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    LE.cost, wcostE]
  ring

/-- **The port-test program is in range and computes the conjunction and its negation.** -/
theorem lportProg_spec {n K D : ℕ} (hD : D ≤ 2 ^ K) (b : Fin (1 * (n + K)) → ZMod 2) {Z c : ℕ}
    (hZ : Z < 2 ^ n) (hV : wordsZ b 0 = ((Z + 2 ^ n * c : ℕ) : ℤ)) (hc : c < 2 ^ K) :
    LLetsIn (n + K + 3) (lportProg n K D) (wordsZ b) 1 ∧
      lletsEval (lportProg n K D) (wordsZ b) 1 6 = (if Z = 0 ∧ c < D then 1 else 0) ∧
      lletsEval (lportProg n K D) (wordsZ b) 1 7 = (if Z = 0 ∧ c < D then 0 else 1) := by
  obtain ⟨F, hF⟩ : ∃ F, lletsEval (lportProg n K D) (wordsZ b) 1 = F := ⟨_, rfl⟩
  have hok := lportProg_ok n K D
  have hfix : ∀ j (hj : j < 7), F (1 + j) =
      ((lportProg n K D)[j]'(by simp [lportProg]; omega)).eval F :=
    fun j hj => by rw [← hF]; exact lletsEval_fix _ _ _ hok j _
  have pn : (0 : ℤ) < 2 ^ n := by positivity
  have pK : (0 : ℤ) < 2 ^ K := by positivity
  have hZz : (Z : ℤ) < 2 ^ n := by exact_mod_cast hZ
  have hcz : (c : ℤ) < 2 ^ K := by exact_mod_cast hc
  have hDz : (D : ℤ) ≤ 2 ^ K := by exact_mod_cast hD
  have hnK : (2 : ℤ) ^ (n + K) = 2 ^ n * 2 ^ K := pow_add _ _ _
  have f0 : F 0 = Z + 2 ^ n * c := by
    rw [← hF, lletsEval_lt _ _ _ (by norm_num), hV]; push_cast; ring
  have hq : F 0 / 2 ^ n = c := by
    rw [f0, Int.add_mul_ediv_left _ _ pn.ne', Int.ediv_eq_zero_of_lt (by positivity) hZz, zero_add]
  have f1 : F 1 = c := by
    rw [hfix 0 (by omega)]
    exact hq
  have f2 : F 2 = c * 2 ^ n := by
    rw [hfix 1 (by omega)]
    show F 1 * 2 ^ n = _
    rw [f1]
  have f3 : F 3 = Z := by
    rw [hfix 2 (by omega)]
    show F 0 - F 2 = _
    rw [f0, f2]; ring
  have hs1 : ((Z : ℤ) - 1) / 2 ^ n = if Z = 0 then -1 else 0 := by
    split_ifs with h
    · rw [h]; exact ediv_pow_neg_one (by simp; omega) (by norm_num)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have f4 : F 4 = if Z = 0 then 1 else 0 := by
    rw [hfix 3 (by omega)]
    show 0 - (F 3 - 1) / 2 ^ n = _
    rw [f3, hs1]; split_ifs <;> simp
  have hs2 : ((c : ℤ) - D) / 2 ^ K = if c < D then -1 else 0 := by
    split_ifs with h
    · exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have f5 : F 5 = if c < D then 1 else 0 := by
    rw [hfix 4 (by omega)]
    show 0 - (F 1 - D) / 2 ^ K = _
    rw [f1, hs2]; split_ifs <;> simp
  have f6 : F 6 = if Z = 0 ∧ c < D then 1 else 0 := by
    rw [hfix 5 (by omega)]
    show (F 4 + F 5) / 2 ^ 1 = _
    rw [f4, f5]
    by_cases h1 : Z = 0 <;> by_cases h2 : c < D <;> simp [h1, h2]
  have f7 : F 7 = if Z = 0 ∧ c < D then 0 else 1 := by
    rw [hfix 6 (by omega)]
    show 1 - F 6 = _
    rw [f6]; split_ifs <;> simp
  obtain ⟨A, hA⟩ : ∃ A, (2 : ℤ) ^ n * 2 ^ K = A := ⟨_, rfl⟩
  have hin : ∀ x : ℤ, InRange (n + K + 3) x ↔ -(4 * A) ≤ x ∧ x < 4 * A := fun x => by
    have : (2 : ℤ) ^ (n + K + 3 - 1) = 4 * A := by
      rw [show n + K + 3 - 1 = n + K + 2 by omega, pow_add, hnK, ← hA]; ring
    rw [InRange, this]
  have hcK : (c : ℤ) + 1 ≤ 2 ^ K := by omega
  have hA1 : (2 : ℤ) ^ n * c + 2 ^ n ≤ A := by
    rw [← hA]; nlinarith
  have hA2 : (2 : ℤ) ^ K ≤ A := by rw [← hA]; nlinarith
  have hcomm : (c : ℤ) * 2 ^ n = 2 ^ n * c := mul_comm _ _
  have hpc : (0 : ℤ) ≤ 2 ^ n * c := by positivity
  have hApos : (0 : ℤ) < A := by omega
  have hZ0 : (0 : ℤ) ≤ Z := by positivity
  have hc0 : (0 : ℤ) ≤ c := by positivity
  refine ⟨?_, by rw [hF]; exact f6, by rw [hF]; exact f7⟩
  refine LLetsIn_of_fix _ _ _ _ hok fun j hj => ?_
  rw [hF]
  have hj7 : j < 7 := by simpa [lportProg] using hj
  interval_cases j
  · simp only [lportProg, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, WExp.eval, hin]
    rw [hq, f0]
    and_intros <;> omega
  · simp only [lportProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, hin, f1]
    and_intros <;> omega
  · simp only [lportProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, hin, f0, f2]
    and_intros <;> omega
  · simp only [lportProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, hin, f3, hs1]
    split_ifs <;> and_intros <;> omega
  · simp only [lportProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, hin, f1, hs2]
    split_ifs <;> and_intros <;> omega
  · simp only [lportProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, hin, f4, f5, pow_one]
    split_ifs <;> and_intros <;> omega
  · simp only [lportProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, hin, f6]
    split_ifs <;> and_intros <;> omega

/-! ### The port test -/

section PortGate

variable {W : Type*} [DecidableEq W] [Fintype W]

variable (n K : ℕ)

/-- The number of work wires of a linear port test. -/
def lptG : ℕ := 2 + 46 * (n + K + 3)

/-- The ancillas of a linear port test: padding, work, the phase target. -/
abbrev LPtA := (Fin 1 × Fin (n + K + 3 - (n + K))) ⊕ (Fin (lptG n K) ⊕ Unit)

variable {n K}

omit [DecidableEq W] [Fintype W] in
/-- **Two disjoint blocks of wires as one word.** -/
def lappEmb1 (ιz : Fin n ↪ W) (ιb : Fin K ↪ W) (hzb : ∀ i j, ιz i ≠ ιb j) :
    Fin (1 * (n + K)) ↪ W :=
  ⟨fun d => appF ιz ιb ⟨d, by have := d.2; omega⟩, fun x y h => by
    have := (appEmb ιz ιb hzb).injective h
    ext; simpa using congrArg Fin.val this⟩

omit [DecidableEq W] [Fintype W] in
theorem lappEmb1_lo (ιz : Fin n ↪ W) (ιb : Fin K ↪ W) (hzb : ∀ i j, ιz i ≠ ιb j)
    {q : Fin (1 * (n + K))} (h : (q : ℕ) < n) : lappEmb1 ιz ιb hzb q = ιz ⟨q, h⟩ :=
  appF_lo ιz ιb (q := ⟨q, _⟩) h

omit [DecidableEq W] [Fintype W] in
theorem lappEmb1_hi (ιz : Fin n ↪ W) (ιb : Fin K ↪ W) (hzb : ∀ i j, ιz i ≠ ιb j)
    {q : Fin (1 * (n + K))} (h : ¬ (q : ℕ) < n) :
    lappEmb1 ιz ιb hzb q = ιb ⟨q - n, by have := q.2; omega⟩ :=
  appF_hi ιz ιb (q := ⟨q, _⟩) h

variable (D : ℕ) (ιz : Fin n ↪ W) (ιb : Fin K ↪ W) (hzb : ∀ i j, ιz i ≠ ιb j)
  (pa : LPtA n K ↪ W)

/-- **The linear port test**: the phase oracle of the conjunction (or of its negation). -/
def lportC (neg : Bool) : ECirc W :=
  lwordPhaseC (n + K + 3) (n + K) (n := 1) (lappEmb1 ιz ιb hzb) (fun p => pa (Sum.inl p))
    (fun g => pa (Sum.inr (Sum.inl g))) (pa (Sum.inr (Sum.inr ()))) (pa (Sum.inr (Sum.inr ())))
    (lportProg n K D) (if neg then 7 else 6, 0)

/-- The gates of a linear port test. -/
abbrev lportB (n K : ℕ) : ℕ := 2 * (19 * (4 * lptG n K + 1)) + 4

theorem length_lportC_le (neg : Bool) : (lportC D ιz ιb hzb pa neg).length ≤ lportB n K := by
  have h := length_lwordPhaseC_le (n + K + 3) (n + K) (n := 1) (lappEmb1 ιz ιb hzb)
    (fun p => pa (Sum.inl p)) (fun g => pa (Sum.inr (Sum.inl g))) (pa (Sum.inr (Sum.inr ())))
    (pa (Sum.inr (Sum.inr ()))) (lportProg n K D) (if neg then 7 else 6, 0)
  rw [lletsCost_lportProg] at h
  unfold lportC lportB lptG
  exact h

variable {D ιz ιb hzb pa}

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {E : Enc Y W}

omit [DecidableEq W] [Fintype W] in
/-- The value of the word of a port test. -/
theorem wordsZ_lappEmb1 (x : W → ZMod 2) :
    wordsZ (fun i => x (lappEmb1 ιz ιb hzb i)) 0 =
      ((bitsNat (fun i => x (ιz i)) + 2 ^ n * bitsNat (fun j => x (ιb j)) : ℕ) : ℤ) := by
  rw [wordsZ, dite_eq_left (by norm_num)]
  congr 1
  rw [lbitsNat_add (a := n) (b := K)]
  congr 1
  · congr 1
    funext i
    rw [lappEmb1_lo _ _ _ (by simp)]
    congr 2
  · congr 2
    funext j
    rw [lappEmb1_hi _ _ _ (by simp)]
    first | (congr 2; done) | (congr 2; ext; done) | (congr 2; ext; simp)

variable (y₀ : Y) (hD : D ≤ 2 ^ K)
  (hpa : ∀ a, (∀ i, pa a ≠ ιz i) ∧ ∀ j, pa a ≠ ιb j) (h0 : ∀ y a, E.enc y (pa a) = 0)
  {fb : Y → ℕ} (hfb : ∀ y, fb y < 2 ^ K) (hb : ∀ y j, E.enc y (ιb j) = natBits K (fb y) j)
  (Pr : Y → Prop) [DecidablePred Pr]
  (hPr : ∀ y, Pr y ↔ (∀ i, E.enc y (ιz i) = 0) ∧ fb y < D)

include hD hfb hb hPr in
omit [Fintype W] [Fintype Y] [DecidableEq Y] [DecidableEq W] in
/-- The linear port-test program computes the conjunction and its negation. -/
theorem lportBits (y : Y) (neg : Bool) :
    LProgBits (n + K + 3) (lportProg n K D) (fun _ : Fin 1 => (if neg then 7 else 6, 0))
      (fun i => E.enc y (lappEmb1 ιz ιb hzb i))
      (fun _ => if neg then (if Pr y then 0 else 1) else (if Pr y then 1 else 0)) := by
  have hw := wordsZ_lappEmb1 (ιz := ιz) (ιb := ιb) (hzb := hzb) (E.enc y)
  have e1 : bitsNat (fun j => E.enc y (ιb j)) = fb y := by
    rw [show (fun j => E.enc y (ιb j)) = natBits K (fb y) from funext (hb y),
      bitsNat_natBits (hfb y)]
  rw [e1] at hw
  obtain ⟨hLets, h7, h8⟩ := lportProg_spec hD _ (bitsNat_lt _) hw (hfb y)
  have hc : ((bitsNat (fun i => E.enc y (ιz i)) = 0) ∧ fb y < D) ↔ Pr y := by
    rw [lbitsNat_eq_zero_iff, hPr]
  refine ⟨hLets, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · show (if neg then 7 else 6) < 1 + (lportProg n K D).length
    simp only [lportProg, List.length_cons, List.length_nil]; split_ifs <;> omega
  · show 0 < n + K + 3; omega
  · cases neg
    · simp only [Bool.false_eq_true, ite_false]; rw [h7]; split_ifs <;> norm_num
    · simp only [ite_true]; rw [h8]; split_ifs <;> norm_num
  · cases neg
    · simp only [Bool.false_eq_true, ite_false]
      rw [h7]
      by_cases hp : Pr y
      · rw [ite_eq_left (hc.2 hp), ite_eq_left hp]; rfl
      · rw [ite_eq_right (fun h => hp (hc.1 h)), ite_eq_right hp]; rfl
    · simp only [ite_true]
      rw [h8]
      by_cases hp : Pr y
      · rw [ite_eq_left (hc.2 hp), ite_eq_left hp]; rfl
      · rw [ite_eq_right (fun h => hp (hc.1 h)), ite_eq_right hp]; rfl

include y₀ hD hpa h0 hfb hb hPr in
/-- **A linear port test**: the phase oracle of `[P y]` (or of `[¬ P y]`) for a predicate `P` of
the form `[all z_i = 0 ∧ c < D]`, exactly. The analogue of `Elem.Impl.of_portTest`. -/
theorem Impl.of_lportTest (neg : Bool) :
    Impl E (ECirc.eval (lportC D ιz ιb hzb pa neg))
      (diagonal fun y => sgn (if neg then (if Pr y then 0 else 1) else (if Pr y then 1 else 0)))
      0 := by
  have hpi : ∀ a q, pa a ≠ lappEmb1 ιz ιb hzb q := fun a q => by
    by_cases h : (q : ℕ) < n
    · rw [lappEmb1_lo _ _ _ h]; exact (hpa a).1 _
    · rw [lappEmb1_hi _ _ _ h]; exact (hpa a).2 _
  have hinj : Function.Injective (Sum.elim (lappEmb1 ιz ιb hzb)
      (Sum.elim (fun p => pa (Sum.inl p)) (fun g => pa (Sum.inr (Sum.inl g))))) := by
    rintro (i | i | i) (i' | i' | i') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(lappEmb1 ιz ιb hzb).injective h]
    all_goals first
      | exact absurd h.symm (hpi _ _)
      | exact absurd h (hpi _ _)
      | (have := pa.injective h; simp at this; try rw [this])
  have ha : ∀ x, Sum.elim (lappEmb1 ιz ιb hzb)
      (Sum.elim (fun p => pa (Sum.inl p)) (fun g => pa (Sum.inr (Sum.inl g)))) x ≠
        pa (Sum.inr (Sum.inr ())) := by
    rintro (i | i | i) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact hpi _ _ h.symm
    all_goals (have := pa.injective h; simp at this)
  have hG : 2 + lletsCost (n + K + 3) (lportProg n K D) ≤ lptG n K := by
    rw [lletsCost_lportProg]; unfold lptG; omega
  exact Impl.of_lwordPhase y₀ (by omega) hinj ha (lportProg_ok _ _ _) hG (fun y _ => h0 y _)
    (fun y _ => h0 y _) (fun y => h0 y _) _ (fun y => lportBits hD hfb hb Pr hPr y neg)

end PortGate

end LX

end Refined

end LinearQuerySynthesis
