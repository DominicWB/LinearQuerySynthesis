import LinearQuerySynthesis.Consistency.ElementaryGateBound

/-!
# Elementary gate bound with rotation word length from `RzSynthWith`

Derives the elementary gate bound of Eq. (`eq:elementarygatebound`) with the rotation word length
of `RzSynthWith c e` (`e ≤ 4` for the `O((1 + b_work)⁴)` bound).
-/

/-!
## Summary of declarations

* `Elem.RzSynthWith c e`: the body of `Elem.RzSynth` with its two constants named
  (`RzSynth ↔ ∃ c e, RzSynthWith c e`, by definition).
* **`Elem.thm11_elementary_bit_ms_rz`**: applies `Elem.thm11_elementary_bit_ms` to the rotation
  words of `RzSynthWith c e` at precision `ηE n p` (`WordsOK wd (ηE n p)`), obtaining an elementary
  circuit with at most `11·10⁹ (J+1)[(J+1) X + X²](b⁴ + ⌈c (4n+5p+65)^e⌉)` gates and
  discarded-workspace diamond error at most `2^{-p}`.
* `Elem.lin_le_bE`: `4n + 5p + 65 ≤ 4 b` (`b = Elem.bE n p`).
* **`Elem.thm11_elementary_bit_ms_rz4`**: for `e ≤ 4`, the gate count is at most
  `11·10⁹ (⌈256 c⌉ + 1) (J+1)[(J+1) X + X²] b⁴`.
* `Elem.thm11_elementary_bit_ms_rz_of_synth`: `RzSynth` gives constants `c ≥ 0` and `e` with
  `RzSynthWith c e`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-- **Rotation synthesis with its constants named** ([vmw] Theorem 4.3 with the density result of [boykin]; [sk, rs] do not state it in this form): the body of `RzSynth` for a given
constant `c` and exponent `e`. Ross and Selinger bound the T-count, not this word length. -/
def RzSynthWith (c : ℝ) (e : ℕ) : Prop :=
  ∀ (β η : ℝ), 0 < η → η ≤ 1 →
    ∃ (V : List OG) (γ : ℝ), (V.length : ℝ) ≤ c * (Real.logb 2 (1 / η) + 1) ^ e ∧
      ‖owEval V - Complex.exp ((γ : ℂ) * Complex.I) • rz β‖ ≤ η

theorem rzSynth_iff_with : RzSynth ↔ ∃ (c : ℝ) (e : ℕ), RzSynthWith c e := Iff.rfl

theorem RzSynthWith.nonneg {c : ℝ} {e : ℕ} (h : RzSynthWith c e) : 0 ≤ c := by
  obtain ⟨V, γ, hV, -⟩ := h 0 1 one_pos le_rfl
  have h0 : (0 : ℝ) ≤ (V.length : ℝ) := Nat.cast_nonneg _
  rw [div_one, Real.logb_one, zero_add, one_pow, mul_one] at hV
  linarith

/-- **Rotation words within `ηE n p`** of length at most `⌈c (4n + 5p + 65)^e⌉`, with the constants
of the synthesis. -/
theorem RzSynthWith.wordsE {c : ℝ} {e : ℕ} (h : RzSynthWith c e) (n p : ℕ) :
    ∃ wd : ℝ → List OG, WordsOK wd (ηE n p) ∧
      ∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ e⌉₊ := by
  have hc := h.nonneg
  choose V γ hV using fun β => h β (ηE n p) (ηE_pos n p) (ηE_le_one n p)
  refine ⟨V, fun β => ⟨γ β, (hV β).2⟩, fun β => ?_⟩
  have h2 := (hV β).1
  have h0 := logb_ηE_nonneg n p
  have h1 : Real.logb 2 (1 / ηE n p) + 1 ≤ ((4 * n + 5 * p + 65 : ℕ) : ℝ) := by
    have := logb_ηE_le n p
    push_cast
    linarith
  have h3 : c * (Real.logb 2 (1 / ηE n p) + 1) ^ e ≤ c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ e := by
    gcongr
  have h4 := Nat.le_ceil (c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ e)
  exact_mod_cast (h2.trans h3).trans h4

/-- The precision parameter of the rotation words is at most four times the bit length:
`4n + 5p + 65 ≤ 4 b`. -/
theorem lin_le_bE (n p : ℕ) : 4 * n + 5 * p + 65 ≤ 4 * bE n p := by
  have hok := Prm.ok n p
  have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) hok.hK'
  have hnK : n ≤ Prm.K₁ n p := (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  have h2 := qQ_le_K₂ n p
  have h3 : Prm.qQ n p = Prm.K₁ n p + 2 * Prm.D n p + 3 := rfl
  have h4 : Prm.D n p = 85 + (p + 9 + Prm.cJ n) := rfl
  unfold bE
  omega

/-- For an exponent `e ≤ 4` the rotation words have length at most `⌈256 c⌉ b⁴`. -/
theorem rzLen_le_bE {c : ℝ} (hc : 0 ≤ c) {e : ℕ} (he : e ≤ 4) (n p : ℕ) :
    ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ e⌉₊ ≤ ⌈256 * c⌉₊ * bE n p ^ 4 := by
  have hb := one_le_bE n p
  have hlin := lin_le_bE n p
  have h1 : (1 : ℝ) ≤ ((4 * bE n p : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 4 * bE n p by omega)
  have h2 : ((4 * n + 5 * p + 65 : ℕ) : ℝ) ≤ ((4 * bE n p : ℕ) : ℝ) := by exact_mod_cast hlin
  have h3 : ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ e ≤ ((4 * bE n p : ℕ) : ℝ) ^ 4 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 e).trans (pow_le_pow_right₀ h1 he)
  have h4 : c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ e ≤ ((⌈256 * c⌉₊ * bE n p ^ 4 : ℕ) : ℝ) := by
    calc c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ e ≤ c * ((4 * bE n p : ℕ) : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left h3 hc
      _ = 256 * c * (bE n p : ℝ) ^ 4 := by push_cast; ring
      _ ≤ (⌈256 * c⌉₊ : ℝ) * (bE n p : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
      _ = ((⌈256 * c⌉₊ * bE n p ^ 4 : ℕ) : ℝ) := by push_cast; ring
  exact Nat.ceil_le.2 h4

/-- **Theorem A.1 in elementary gates with the compiled Boolean oracle, the gate count of
Eq. (elementarygatebound) and the rotation synthesis.** For constants `c`, `e` of the cited
rotation synthesis (`RzSynthWith c e`) and every `n`, `p`, with rotation words of length at most
`⌈c (4n + 5p + 65)^e⌉`: the circuit of `thm11_elementary_bit_ms` at the rotation precision `ηE n p`
has at most `11·10⁹ (J+1)[(J+1) X + X²](b⁴ + ⌈c (4n + 5p + 65)^e⌉)` elementary gates
(`X = XE n p`, `b = bE n p`), and for every unitary `U` and promised input `U_in` the channel that
discards the workspace is within diamond norm `2^{-p}` of `ρ ↦ U ρ U†`. -/
theorem thm11_elementary_bit_ms_rz {c : ℝ} {e : ℕ} (hRz : RzSynthWith c e) (n p : ℕ) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n p) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n p) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n p) → ℕ),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧
      Fintype.card (CW Wr (Kq n p) (Aq n)) ≤ widthE n p ∧
      EOps.gates ops ≤ 11000000000 *
        ((Prm.J n + 1) * ((Prm.J n + 1) * XE n p + XE n p ^ 2)) *
          (bE n p ^ 4 + ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ e⌉₊) ∧
      nIn ≤ widthE n p ∧ Wd = awq n p + 1 ∧ WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((EOps.eval (qWord (qOracle n p Wd eIn adC adO Uin)) ops).submatrix
              (dataSplit dW).symm (dataSplit dW).symm * basisEmb fun u : Fin (2 ^ n) =>
                (u, (0 : {x : CW Wr (Kq n p) (Aq n) // ∀ j, dW j ≠ x} → ZMod 2)))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨wd, hok, hlen⟩ := hRz.wordsE n p
  obtain ⟨Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3, h4, h5, h6, h7, h8, hb⟩ :=
    thm11_elementary_bit_ms n p hok hlen
  refine ⟨Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3, h4, h5, h6, h7, h8,
    fun U Uin hU => ?_⟩
  obtain ⟨g1, g2⟩ := hb U Uin hU
  refine ⟨g1, Channels.DiamondNormLE.mono g2 ?_⟩
  have h3 := εE_ηE n p
  have h4 : (1 / 2 : ℝ) ^ (p + 1) ≤ (1 / 2 : ℝ) ^ p :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ p)
  linarith

/-- **Eq. (elementarygatebound) for a rotation synthesis of exponent at most four.** For
`RzSynthWith c e` with `e ≤ 4` (rotation words of length `O((1 + b_work)⁴)`, the manuscript's
choice), the circuit of `thm11_elementary_bit_ms_rz` has at most
`11·10⁹ (⌈256 c⌉ + 1) (J+1)[(J+1) X + X²] b⁴` elementary gates (`X = XE n p`, the manuscript's
`K + b_work`; `b = bE n p`, its `b_work`): the expression of Eq. (elementarygatebound) with an
explicit constant. -/
theorem thm11_elementary_bit_ms_rz4 {c : ℝ} {e : ℕ} (hRz : RzSynthWith c e) (he : e ≤ 4)
    (n p : ℕ) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n p) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n p) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n p) → ℕ),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧
      Fintype.card (CW Wr (Kq n p) (Aq n)) ≤ widthE n p ∧
      EOps.gates ops ≤ 11000000000 * (⌈256 * c⌉₊ + 1) *
        ((Prm.J n + 1) * ((Prm.J n + 1) * XE n p + XE n p ^ 2)) * bE n p ^ 4 ∧
      nIn ≤ widthE n p ∧ Wd = awq n p + 1 ∧ WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((EOps.eval (qWord (qOracle n p Wd eIn adC adO Uin)) ops).submatrix
              (dataSplit dW).symm (dataSplit dW).symm * basisEmb fun u : Fin (2 ^ n) =>
                (u, (0 : {x : CW Wr (Kq n p) (Aq n) // ∀ j, dW j ≠ x} → ZMod 2)))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3, h4, h5⟩ :=
    thm11_elementary_bit_ms_rz hRz n p
  have hL := rzLen_le_bE hRz.nonneg he n p
  refine ⟨Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3,
    h4.trans ?_, h5⟩
  calc 11000000000 * ((Prm.J n + 1) * ((Prm.J n + 1) * XE n p + XE n p ^ 2)) *
        (bE n p ^ 4 + ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ e⌉₊)
      ≤ 11000000000 * ((Prm.J n + 1) * ((Prm.J n + 1) * XE n p + XE n p ^ 2)) *
        ((⌈256 * c⌉₊ + 1) * bE n p ^ 4) := Nat.mul_le_mul_left _ (by
          have e1 : (⌈256 * c⌉₊ + 1) * bE n p ^ 4 = ⌈256 * c⌉₊ * bE n p ^ 4 + bE n p ^ 4 := by ring
          rw [e1, Nat.add_comm]; exact Nat.add_le_add_right hL _)
    _ = _ := by ring

/-- **The same from `RzSynth`**: its constants `c ≥ 0`, `e` are those of
`thm11_elementary_bit_ms_rz` and `thm11_elementary_bit_ms_rz4`. -/
theorem thm11_elementary_bit_ms_rz_of_synth (hRz : RzSynth) :
    ∃ (c : ℝ) (e : ℕ), 0 ≤ c ∧ RzSynthWith c e := by
  obtain ⟨c, e, h⟩ := hRz
  exact ⟨c, e, RzSynthWith.nonneg h, h⟩

end Elem

end LinearQuerySynthesis
