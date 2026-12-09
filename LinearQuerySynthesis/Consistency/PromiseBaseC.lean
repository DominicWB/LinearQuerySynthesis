import LinearQuerySynthesis.Consistency.PromiseBaseB
import LinearQuerySynthesis.Consistency.PromiseA2WireFull
import LinearQuerySynthesis.Consistency.PromiseA2ChanW
import LinearQuerySynthesis.MainTheorem
import LinearQuerySynthesis.EvalMain

/-! # Input promise: the leaves of the complex-input endpoints at the operator tolerance `tolW` -/

/-!
* `levelSpec_top_w`: `levelSpec_top` (MainTheorem.lean) at the input tolerance `tolW`, with the
  parameters `Prm` of `EvalMain.lean`: the chain `levelSpec_chain` started at the terminal tolerance
  `capW = aW + τ₀/16` in place of `τ₀`, whose level-`J` tolerance `capW 16^{-J}` contains `tolW`
  (`Prm.tolW_le_capW16`), with the accuracy budget `Prm.acc_capW`;
* `Prm.GoodTopW`: `Prm.GoodTop` with the terminal tolerance `δ + capW/2` (the terminal error of the
  exact evaluator started at `capW`) in place of `ν = δ + τ₀/2`; `good_mono_nu` and
  `Prm.GoodTop.goodTopW`: a tolerance met at `ν` is met at every larger one, and `ν ≤ δ + capW/2`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option autoImplicit false

namespace LinearQuerySynthesis

open Matrix

/-- **`levelSpec_top` (MainTheorem.lean) at the input tolerance `tolW`**: for every `n` and `p`
the level-`J` circuit of `levelSpec_chain`, error `2^{-(p+1)}/8`, for every input within `tolW` of a
unitary, with the register width of `levelSpec_top`. The parameters are those of `Prm`
(`Prm.ok`); the chain is started at the terminal tolerance `capW` (`Prm.capW_nonneg`,
`Prm.capW_le`, `Prm.capW_3`, `Prm.capW_δτ`), whose level-`J` tolerance `capW 16^{-J}` contains
`tolW` (`Prm.tolW_le_capW16`), with the accuracy budget `Prm.acc_capW`. -/
theorem levelSpec_top_w (n p : ℕ) : ∃ J L K₁ K₂ w : ℕ, J ≤ 180 * n ∧
    K₁ + K₂ + Nat.clog 2 (8 * (J + 1) + 1) + (n + w) + 3 ≤
      464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) ∧
    LevelSpec J L K₁ K₂ J (2 ^ n) ((1 / 2 : ℝ) ^ (p + 1) / 8) w (Prm.tolW n p) := by
  have hok := Prm.ok n p
  have hchain := levelSpec_chain (J := Prm.J n) (L := Prm.L n p) (K₁ := Prm.K₁ n p)
    (K₂ := Prm.K₂ n p) (D := dimR (Prm.d₀ n) (Prm.s n)) (Nmax := 2 ^ n) hok.hd0 hok.hd0'
    (fun i hi => ⟨(hok.hstep i hi).1, by
      show dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) = _
      rw [← (hok.hstep i hi).2]⟩)
    hok.hDmax (P := Prm.P n p) (M := Prm.M n p) (Q := Prm.Q n p) (B := Prm.B n p)
    (KM := Prm.KM n p) hok.hP hok.hNP hok.hLP hok.hM hok.hL1 hok.hLM hok.hη hok.hδ
    (Prm.capW_nonneg n p) (Prm.capW_le n p) (Prm.capW_3 n p) (Prm.capW_δτ n p) hok.hK hok.hK'
    hok.hrec hok.hMK hok.hQ hok.hBB (Prm.J n) le_rfl
  rw [Prm.dimR_top] at hchain
  exact ⟨Prm.J n, Prm.L n p, Prm.K₁ n p, Prm.K₂ n p, Prm.w n p, hok.hJ, hok.hwidth,
    hchain.mono (Prm.acc_capW n p) (Prm.tolW_le_capW16 n p)⟩

/-- **A tolerance met at `ν` is met at every larger terminal tolerance** (`Good`, Evaluator.lean). -/
theorem good_mono_nu {M L : ℕ} [NeZero M] {P Q B : ℕ} {η ν ν' : ℝ} (h0 : 0 ≤ ν) (h : ν ≤ ν')
    {d₀ : ℕ} {s : ℕ → ℕ} (i : ℕ) :
    ∀ (U : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) ℂ) (o : EvalTree M L d₀ s i),
      Good P Q B η ν d₀ s i U o → Good P Q B η ν' d₀ s i U o := by
  induction i with
  | zero =>
    intro U o hg j
    exact ⟨(hg j).1, (hg j).2.trans (pow_le_pow_left₀ h0 h 2)⟩
  | succ i ih =>
    intro U o hg
    exact ⟨hg.1, fun z => ih _ _ (hg.2 z)⟩

namespace Prm

variable (n p : ℕ)

/-- **The tolerances at the top, terminal tolerance `δ + capW/2`**: `GoodTop` with the terminal
tolerance of the exact evaluator started at `capW` (`exTree_good` at `τ₀ := capW`) in place of
`ν = δ + τ₀/2`. -/
def GoodTopW (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (o : Tree n p) : Prop :=
  Good (P n p) (Q n p) (B n p) (η n p) (δ n p + capW n p / 2) (d₀ n) (s n) (J n) (toTop n U) o

/-- `ν = δ + τ₀/2 ≤ δ + capW/2`. -/
theorem ν_le_capW : ν n p ≤ δ n p + capW n p / 2 := by
  have h1 := τ₀_le_aW n p
  have h2 := (ok n p).hτ₀
  have h3 := aW_nonneg n p
  show δ n p + τ₀ n p / 2 ≤ δ n p + capW n p / 2
  unfold capW
  linarith

variable {n p}

/-- An output good at `ν` is good at `δ + capW/2`. -/
theorem GoodTop.goodTopW {U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {o : Tree n p}
    (h : GoodTop n p U o) : GoodTopW n p U o :=
  good_mono_nu (by have := (ok n p).hδ; have := (ok n p).hτ₀; show 0 ≤ δ n p + τ₀ n p / 2; linarith)
    (ν_le_capW n p) (J n) _ _ h

end Prm

end LinearQuerySynthesis
