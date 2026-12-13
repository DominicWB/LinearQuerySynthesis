/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.ConstructionF
import LinearQuerySynthesis.GateOracle

/-!
# The flagged construction at the equal-register parameters

The circuit with flagged interval preparations (`ConstructionF.lean`) at the parameters `Prm`
of the executable evaluator (`EvalMain.lean`): the interval size `Q = 2^{qQ}` and the phase
resolution `B = 2^{D+3}` are powers of two, and the record words are the complete records of
`GateRecord.lean` (record part of `K₂` bits, the interval width in `Kh` bits and the flag residue in
`bF = D + 5` bits). The preparation family is the exact-angle family `prepFamE` of `PrepF.lean`,
whose interval unitaries are within `(3/2)(π + 1/8) 2^{-bF}` of the gate-level ones.

* `Prm.KW`, `Prm.famF`, `Prm.wF`;
* `LevelSpecF.mono`;
* **`levelSpecF_top`**: for every `n` and `p`, the level-`J` circuit has error at most
  `2^{-(p+1)}/8` for every unitary `U` on `n` qubits and every supplied matrix within
  `2^{-799(n+p+1)}` of it, with `26 J + 106` lookups, `J ≤ 180 n`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

open Matrix

theorem LevelSpecF.mono {J L K₁ KW i d w : ℕ} {α α' τ τ' : ℝ}
    (h : LevelSpecF J L K₁ KW i d α w τ) (hα : α ≤ α') (hτ : τ' ≤ τ) :
    LevelSpecF J L K₁ KW i d α' w τ' := by
  obtain ⟨V, R, RW, iV, jV, nV, eV, iR, jR, iW, jW, idxEq, rw₀, a₀, c, wd, h0, h1, h2, h3, h4,
    h5⟩ := h
  exact ⟨V, R, RW, iV, jV, nV, eV, iR, jR, iW, jW, idxEq, rw₀, a₀, c, wd, h0, h1, h2, h3, h4,
    fun U hU U' hU' => (h5 U hU U' (hU'.trans hτ)).trans hα⟩

namespace Prm

variable (n p : ℕ)

/-- The width of the complete record words: record part and gate fields. -/
abbrev KW : ℕ := K₂ n p + (Kh n p + bF n p)

theorem hKh : flagH (2 ^ qQ n p) < 2 ^ Kh n p := flagH_lt_Kh n p le_rfl

theorem hbF : 2 ≤ bF n p := by unfold bF; omega

/-- **The preparation family of the equal-register construction**: the exact-angle interval unitaries on complete
records, with the Hadamards on all offset bits. -/
noncomputable def famF : PrepFam (KW n p) (Q n p) (B n p) :=
  prepFamE (qQ n p) (K₂ n p) (Kh n p) (bF n p) (B n p) (ok n p).hrec (hKh n p) (hbF n p)

/-- The register width of the level-`J` flagged circuit. -/
def wF : ℕ :=
  4 * K₁ n p + 2 * KW n p + 1 + J n * (6 * K₁ n p + 4 * KW n p + 1 + KM n p * (L n p + 1))

theorem two_Q_le : 2 * Q n p ≤ 2 ^ KW n p := by
  have h1 : Q n p ≤ 2 ^ K₂ n p :=
    le_trans (le_rec_bound (NeZero.pos (B n p))) (ok n p).hrec
  have h2 : 2 ≤ 2 ^ (Kh n p + bF n p) := by
    have := hbF n p
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (Kh n p + bF n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2 * Q n p ≤ 2 ^ (Kh n p + bF n p) * 2 ^ K₂ n p := Nat.mul_le_mul h2 h1
    _ = 2 ^ KW n p := by rw [← pow_add]; simp only [KW]; congr 1; omega

end Prm

/-- **The flagged construction at the equal-register parameters**: for
every `n` and `p`, the level-`J` circuit with the exact-angle flagged preparations has error at
most `2^{-(p+1)}/8` for every unitary `U` on `n` qubits and every supplied matrix within
`2^{-799(n+p+1)}` of it. -/
theorem levelSpecF_top (n p : ℕ) :
    LevelSpecF (Prm.J n) (Prm.L n p) (Prm.K₁ n p) (Prm.KW n p) (Prm.J n) (2 ^ n)
      ((1 / 2 : ℝ) ^ (p + 1) / 8) (Prm.wF n p) ((1 / 2 : ℝ) ^ (799 * (n + p + 1))) := by
  have hok := Prm.ok n p
  have hchain := levelSpecF_chain (J := Prm.J n) (L := Prm.L n p) (K₁ := Prm.K₁ n p)
    (KW := Prm.KW n p) (D := dimR (Prm.d₀ n) (Prm.s n)) (Nmax := 2 ^ n) hok.hd0 hok.hd0'
    (fun i hi => ⟨(hok.hstep i hi).1, by
      show dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) = _
      rw [← (hok.hstep i hi).2]⟩)
    hok.hDmax (P := Prm.P n p) (M := Prm.M n p) (Q := Prm.Q n p) (B := Prm.B n p)
    (KM := Prm.KM n p) (Prm.famF n p) hok.hP hok.hNP hok.hLP hok.hM hok.hL1 hok.hLM hok.hη
    hok.hδ hok.hτ₀ hok.hτ1 hok.hτ3 hok.hδτ hok.hK hok.hK' (Prm.two_Q_le n p) hok.hMK hok.hQ
    hok.hBB (Prm.J n) le_rfl
  rw [Prm.dimR_top] at hchain
  refine hchain.mono ?_ hok.htol
  have e : Prm.ν n p = Prm.δ n p + Prm.τ₀ n p / 2 := rfl
  rw [← e]
  exact hok.hacc

end LinearQuerySynthesis
