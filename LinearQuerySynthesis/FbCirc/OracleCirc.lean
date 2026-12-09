/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.OutRange

/-!
# One oracle bit from a raw address as one Boolean circuit

The word sizes `E₁ = size(Σ_i (M_i + Q_i) + 2^{6A_w + K₁ + 10})` (the static bounds of the
selectors and feedback words of all transitions, and of the decoder and output words) and
`W = 5E₁ + 4` depend on `n` and `p` only.

**`oracle_bit_circuit`**: for every supplied matrix within `2^{-800(n+p+1)}` of a unitary
(entrywise), the straight-line Boolean circuit generated from `Prm.oprog` (one circuit, its
constants the numerators of the supplied matrix):

* is well formed;
* on **every** address `a` (its bits as input words), holds every program word on its output wires
  (`W`-bit two's complement): all words are in range on every address;
* on every address whose tag number is out of range (padding) or whose tag has field `6` or `7`
  (the row permutation of a stage or its inverse, at any level), its output word is the oracle bit
  `oracleBitX U_in a`;
* has at most `2 + 6 W² · size(program)` gates.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

/-- The sum of the static bounds. -/
def eSum : ℕ :=
  ∑ i ∈ Finset.range (J n), ((trF n p 0 0 i).P1.Mb + (trF n p 0 0 i).QB) +
    2 ^ (6 * Aw n p + K₁ n p + 10)

/-- The word-size parameter of the oracle bit. -/
@[irreducible] def eJ : ℕ := (eSum n p).size

/-- The word size of the oracle bit. -/
def wJ : ℕ := 5 * eJ n p + 4

theorem eJ_eq : eJ n p = (eSum n p).size := by unfold eJ; rfl

theorem eSum_lt : eSum n p < 2 ^ eJ n p := by rw [eJ_eq]; exact Nat.lt_size_self _

theorem MbQB_le {i : ℕ} (hi : i < J n) (W E1 : ℕ) :
    (trF n p W E1 i).P1.Mb + (trF n p W E1 i).QB ≤ eSum n p := by
  have e1 : (trF n p W E1 i).P1.Mb = (trF n p 0 0 i).P1.Mb := rfl
  have e2 : (trF n p W E1 i).QB = (trF n p 0 0 i).QB := rfl
  rw [e1, e2]
  unfold eSum
  have := Finset.single_le_sum (f := fun i => (trF n p 0 0 i).P1.Mb + (trF n p 0 0 i).QB)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
  exact le_trans this (Nat.le_add_right _ _)

theorem wJ_ranges : ∀ i < J n, (trF n p (wJ n p) (eJ n p) i).P1.Ranges := fun _ hi =>
  ⟨lt_of_le_of_lt ((Nat.le_add_right _ _).trans (MbQB_le n p hi _ _)) (eSum_lt n p), rfl⟩

theorem wJ_QB {i : ℕ} (hi : i < J n) : (trF n p (wJ n p) (eJ n p) i).QB < 2 ^ (wJ n p - 1) := by
  have h1 := lt_of_le_of_lt ((Nat.le_add_left _ _).trans (MbQB_le n p hi (wJ n p) (eJ n p)))
    (eSum_lt n p)
  have h2 : 2 ^ eJ n p ≤ 2 ^ (wJ n p - 1) := Nat.pow_le_pow_right (by norm_num) (by unfold wJ; omega)
  omega

theorem wJ_big : 6 * Aw n p + K₁ n p + 9 < wJ n p - 1 := by
  have h1 : 2 ^ (6 * Aw n p + K₁ n p + 10) < 2 ^ eJ n p :=
    lt_of_le_of_lt (by unfold eSum; omega) (eSum_lt n p)
  have h2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h1
  unfold wJ; omega

theorem wJ_dec : 3 * Aw n p + 2 < wJ n p - 1 := by have := wJ_big n p; omega

theorem inOf_range (a : Fin (widthX n p) → ZMod 2) {i : ℕ} (hi : i < widthX n p) :
    InRange (wJ n p) (inOf n p a i) := by
  have h2 : (2 : ℤ) ≤ 2 ^ (wJ n p - 1) := by
    have : (2 : ℤ) ^ 1 ≤ 2 ^ (wJ n p - 1) := pow_le_pow_right₀ (by norm_num) (by unfold wJ; omega)
    simpa using this
  rw [inOf, dite_eq_left hi]
  have := ZMod.val_lt (a ⟨i, hi⟩)
  have h0 : (0 : ℤ) ≤ ((a ⟨i, hi⟩).val : ℤ) := by positivity
  have h1 : ((a ⟨i, hi⟩).val : ℤ) ≤ 1 := by exact_mod_cast (by omega : (a ⟨i, hi⟩).val ≤ 1)
  constructor <;> linarith

/-- **One oracle bit from a raw address as one Boolean circuit, at every depth.** For every
supplied matrix within `2^{-800(n+p+1)}` of a unitary entrywise, the circuit generated from
`oprog` is well formed, holds every word on every address, outputs the oracle bit on every
address whose tag number is out of range or whose tag has field `6` or `7`, and has at most
`2 + 6 W² size(program)` gates. -/
theorem oracle_bit_circuit (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    let P := oprog n p (wJ n p) (eJ n p) Uin
    let C := wcirc (wJ n p) (widthX n p) (letsProg (widthX n p) P)
    WF (widthX n p * wJ n p) C ∧
      (∀ a : Fin (widthX n p) → ZMod 2,
        (∀ u < widthX n p + P.length,
          Holds (run (inBits (wJ n p) (widthX n p) (inOf n p a)) (widthX n p * wJ n p) C)
            (wout (wJ n p) (widthX n p) (letsProg (widthX n p) P) (letsReg (widthX n p) P u))
            (wJ n p) (letsEval P (inOf n p a) (widthX n p) u)) ∧
        ((J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 →
          Holds (run (inBits (wJ n p) (widthX n p) (inOf n p a)) (widthX n p * wJ n p) C)
            (wout (wJ n p) (widthX n p) (letsProg (widthX n p) P)
              (letsReg (widthX n p) P (outPos n p (wJ n p) (eJ n p))))
            (wJ n p) ((oracleBitX n p Uin a).val : ℤ))) ∧
      C.length ≤ 2 + 6 * wJ n p ^ 2 * letsSize P := by
  intro P C
  have hok := oprog_ok n p (wJ n p) (eJ n p) Uin
  have hW1 : 1 ≤ wJ n p := by unfold wJ; omega
  have hlets : ∀ a : Fin (widthX n p) → ZMod 2, LetsIn (wJ n p) P (inOf n p a) (widthX n p) := by
    intro a
    obtain ⟨-, -, D, hch, hfB, O⟩ := oprog_setup n p (wJ_ranges n p) (wJ_dec n p) Uin U hU a
    apply LetsIn_of_fix _ _ _ _ hok
    intro j hj
    have hmem := List.getElem_mem hj
    simp only [oprog, List.mem_append] at hmem
    rcases hmem with (h | h) | h
    · exact Dec_allIn n p D _ h
    · exact blocks_allIn (zsrcD n p) (fun i hi => wJ_QB n p hi) (fun i u => ⟨_, rfl⟩) (J n)
        le_rfl _ _ _ hch hfB (fun u => Or.inr ⟨_, rfl⟩) _ h
    · exact O.out_allIn (wJ_big n p) _ h
  have hspec := fun a => letCirc_spec hW1 hok (inOf n p a) (fun i hi => inOf_range n p a hi)
    (hlets a)
  obtain ⟨hwf, -, hlen⟩ := hspec fun _ => 0
  refine ⟨hwf, fun a => ⟨(hspec a).2.1, fun ha => ?_⟩, hlen⟩
  have h := (hspec a).2.1 _ (outPos_lt n p _ _ Uin)
  rwa [oprog_val n p (wJ_ranges n p) (wJ_dec n p) Uin U hU a ha] at h

end Prm

end LinearQuerySynthesis
