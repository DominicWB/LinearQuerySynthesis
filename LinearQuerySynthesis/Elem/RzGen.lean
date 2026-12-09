/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.QFT
import LinearQuerySynthesis.Gen.Basic

/-!
# A costed deterministic rotation synthesis

`RzSynth` (`Elem/Rot.lean`) asserts that a short word exists for every angle; it says nothing about
the time to find it. The uniform generator of the circuit needs a deterministic algorithm with a
running time. The angles of the circuit are finitely specified (`sec:assembly`, "the sine
and cosine of the specified constant angles are computable to this precision"), so it suffices to
synthesise `R_z` of a **dyadic** angle `m / 2^k` (radians): the generator rounds each specified
angle to `k` bits first, and `‖R_z(β) - R_z(β')‖ ≤ |β - β'|/2` (`norm_rz_sub_le`).

* **`RzGen`**: the interface. A word-and-cost specification `gen m k t` in the `Cnt` value-cost
  wrapper returning a word of `H, T, T†` within `2^{-t}` of `e^{iγ} R_z(m/2^k)` for some phase `γ`,
  of length at most `c (t + 1)^e`, paired with a declared cost field at most
  `c (t + k + ‖m‖ + 1)^e` (`‖m‖` the bit length of `|m|`).
* **`RzGen.rzSynth`**: an `RzGen` gives `RzSynth`, so every theorem stated under `RzSynth` holds with
  the words of the specification (after rounding the angle to `t` bits).
* `RzGen.words`, `RzGen.wordsOK`: the words of the specification at the precision `t` for every real
  angle, within `(3/2) 2^{-t}`.

**External hypotheses and machine-backed cost.** Bare `RzGen` is a word-and-cost specification
whose `Cnt` cost field carries no machine execution (`Elem.rzGen_of_rzSynth` derives it from
`RzSynth` with cost `0`, and `RzSynth` follows from [vmw, Theorem 4.3] with [boykin, Sec. 3] via
`Cited.rzSynth_of_published`). The exponent `e = 4` is the length of [sk, Sec. 3]
(`log 5/log(3/2) < 4`); [vmw] states `polylog` only. A machine-backed indexed bit-cost rotation
synthesis contract (`Cited.VMW_PolyTimeGen`, built over `IBC.Prog` and `IBC.Writes`) is formalised
separately in `LinearQuerySynthesis/Consistency/VMWPolyTimeGen.lean`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Elem

open Matrix Exec Gen

/-! ### `R_z` is Lipschitz -/

theorem rz_sub_one_norm_le (δ : ℝ) : ‖rz δ - 1‖ ≤ |δ| / 2 := by
  have e : rz δ - 1 = diagonal fun a : ZMod 2 =>
      Complex.exp ((((if a = 1 then δ / 2 else -(δ / 2)) : ℝ) : ℂ) * Complex.I) - 1 := by
    rw [rz, ← diagonal_one, diagonal_sub]
  rw [e, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  have h1 : ‖Complex.exp ((((if a = 1 then δ / 2 else -(δ / 2)) : ℝ) : ℂ) * Complex.I) - 1‖ ≤
      ‖((if a = 1 then δ / 2 else -(δ / 2)) : ℝ)‖ := by
    rw [mul_comm]; exact Real.norm_exp_I_mul_ofReal_sub_one_le
  refine h1.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs]
  split_ifs
  · rw [abs_div, abs_two]
  · rw [abs_neg, abs_div, abs_two]

/-- **`R_z` is `½`-Lipschitz** in the operator norm. -/
theorem norm_rz_sub_le (β β' : ℝ) : ‖rz β - rz β'‖ ≤ |β - β'| / 2 := by
  have e : rz β - rz β' = rz β' * (rz (β - β') - 1) := by
    rw [Matrix.mul_sub, rz_mul, Matrix.mul_one]; ring_nf
  rw [e, norm_unitary_mul (rz_mem_unitaryGroup β')]
  exact rz_sub_one_norm_le _

/-! ### The interface -/

/-- **A word-and-cost specification for `R_z` rotations of dyadic angles**: `gen m k t` pairs
a word of `H, T, T†` within `2^{-t}` of `e^{iγ} R_z(m / 2^k)` (for some phase `γ`), of length
at most `c (t + 1)^e`, with an integer cost annotation at most `c (t + k + size |m| + 1)^e`.
As a bare Lean structure, `RzGen` imposes no machine-time executability constraint; algorithmic
cost bounds require a machine-backed contract such as `Cited.VMW_PolyTimeGen`. -/
structure RzGen where
  /-- The word-and-cost map: numerator `m`, denominator exponent `k`, precision `t`. -/
  gen : ℤ → ℕ → ℕ → Cnt (List OG)
  /-- The constant. -/
  c : ℕ
  /-- The exponent. -/
  e : ℕ
  approx : ∀ (m : ℤ) (k t : ℕ), ∃ γ : ℝ,
    ‖owEval (gen m k t).val - Complex.exp ((γ : ℂ) * Complex.I) • rz ((m : ℝ) / 2 ^ k)‖ ≤
      (1 / 2 : ℝ) ^ t
  length_le : ∀ (m : ℤ) (k t : ℕ), (gen m k t).val.length ≤ c * (t + 1) ^ e
  cost_le : ∀ (m : ℤ) (k t : ℕ), (gen m k t).cost ≤ c * (t + k + m.natAbs.size + 1) ^ e

namespace RzGen

/-- The numerator of the angle `β` rounded down to `t` binary digits. -/
noncomputable def num (β : ℝ) (t : ℕ) : ℤ := ⌊β * 2 ^ t⌋

theorem abs_sub_num_le (β : ℝ) (t : ℕ) : |β - (num β t : ℝ) / 2 ^ t| ≤ (1 / 2 : ℝ) ^ t := by
  have h2 : (0 : ℝ) < 2 ^ t := by positivity
  have h1 : ((⌊β * 2 ^ t⌋ : ℤ) : ℝ) ≤ β * 2 ^ t := Int.floor_le (β * 2 ^ t)
  have h3 : β * 2 ^ t < ((⌊β * 2 ^ t⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one (β * 2 ^ t)
  have e : (1 / 2 : ℝ) ^ t = 1 / 2 ^ t := by rw [_root_.one_div_pow]
  have e2 : β - (num β t : ℝ) / 2 ^ t = (β * 2 ^ t - (num β t : ℝ)) / 2 ^ t := by
    field_simp
  rw [e, e2, abs_div, abs_of_pos h2, div_le_div_iff_of_pos_right h2, abs_le]
  unfold num
  constructor <;> linarith

/-- **The words of the algorithm at precision `t`**: the angle rounded down to `t` bits. -/
noncomputable def words (G : RzGen) (t : ℕ) (β : ℝ) : List OG := (G.gen (num β t) t t).val

/-- The words at precision `t` are within `(3/2) 2^{-t}` of `R_z` up to a phase. -/
theorem wordsOK (G : RzGen) (t : ℕ) : WordsOK (G.words t) ((3 / 2 : ℝ) * (1 / 2) ^ t) := by
  intro β
  obtain ⟨γ, hγ⟩ := G.approx (num β t) t t
  refine ⟨γ, ?_⟩
  have h2 := norm_rz_sub_le ((num β t : ℝ) / 2 ^ t) β
  rw [abs_sub_comm] at h2
  have h3 := (abs_sub_num_le β t)
  have e : owEval (words G t β) - Complex.exp ((γ : ℂ) * Complex.I) • rz β =
      (owEval (G.gen (num β t) t t).val - Complex.exp ((γ : ℂ) * Complex.I) •
        rz ((num β t : ℝ) / 2 ^ t)) +
      Complex.exp ((γ : ℂ) * Complex.I) • (rz ((num β t : ℝ) / 2 ^ t) - rz β) := by
    rw [words, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have : (1 / 2 : ℝ) ^ t / 2 * 1 = (1 / 2) ^ t / 2 := by ring
  linarith

theorem length_words (G : RzGen) (t : ℕ) (β : ℝ) : (G.words t β).length ≤ G.c * (t + 1) ^ G.e :=
  G.length_le _ _ _

/-- **A costed synthesis gives `RzSynth`.** -/
theorem rzSynth (G : RzGen) : RzSynth := by
  refine ⟨(G.c : ℝ) * 3 ^ G.e, G.e, fun β η h0 h1 => ?_⟩
  -- the precision `t` with `(3/2) 2^{-t} ≤ η`
  set t : ℕ := ⌈Real.logb 2 (1 / η)⌉₊ + 1 with ht
  have hl0 : 0 ≤ Real.logb 2 (1 / η) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ h0]; linarith)
  have hpow : (1 / 2 : ℝ) ^ (⌈Real.logb 2 (1 / η)⌉₊) ≤ η := by
    have h2 : Real.logb 2 (1 / η) ≤ (⌈Real.logb 2 (1 / η)⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (1 / η) ≤ (2 : ℝ) ^ (⌈Real.logb 2 (1 / η)⌉₊ : ℝ) := by
      rw [← Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]; exact h2
    rw [Real.rpow_natCast] at h3
    rw [_root_.one_div_pow, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ h0] at h3
    linarith
  have hη : (3 / 2 : ℝ) * (1 / 2) ^ t ≤ η := by
    rw [ht, pow_succ]
    have : (0 : ℝ) ≤ (1 / 2) ^ (⌈Real.logb 2 (1 / η)⌉₊) := by positivity
    nlinarith
  obtain ⟨γ, hγ⟩ := G.wordsOK t β
  refine ⟨G.words t β, γ, ?_, hγ.trans hη⟩
  -- the length
  have hlen := G.length_words t β
  have hc : (t : ℝ) + 1 ≤ 3 * (Real.logb 2 (1 / η) + 1) := by
    have := Nat.ceil_lt_add_one hl0
    rw [ht]; push_cast; linarith
  have h4 : ((t : ℝ) + 1) ^ G.e ≤ (3 * (Real.logb 2 (1 / η) + 1)) ^ G.e :=
    pow_le_pow_left₀ (by positivity) hc _
  calc ((G.words t β).length : ℝ) ≤ (G.c * (t + 1) ^ G.e : ℕ) := by exact_mod_cast hlen
    _ = (G.c : ℝ) * ((t : ℝ) + 1) ^ G.e := by push_cast; ring
    _ ≤ (G.c : ℝ) * (3 * (Real.logb 2 (1 / η) + 1)) ^ G.e := by gcongr
    _ = (G.c : ℝ) * 3 ^ G.e * (Real.logb 2 (1 / η) + 1) ^ G.e := by rw [mul_pow]; ring

end RzGen

end Elem

end LinearQuerySynthesis
