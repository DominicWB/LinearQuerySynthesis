import LinearQuerySynthesis.RandomSubcubic.JointOutputSchedule
import LinearQuerySynthesis.RandomSubcubic.ComplexRootWords
/-! Componentwise interface for an externally supplied dense dyadic matrix.
Any rounding satisfying the two half-cell inequalities suffices, including
either convention at an exact tie. -/
namespace LinearQuerySynthesis.RandomSubcubic.DenseInputGuarantee
noncomputable section
open Matrix Exec OracleRecords RecordHistory RecursiveSchedule RecursiveCircuit JointOutputSchedule
open scoped Matrix Matrix.Norms.L2Operator

def data {d e : ℕ} (y : Fin d → Fin d → DyC e) : QArr d d :=
  QArr.ofMat (fun i j => (y i j).toQC)
def Near {d e : ℕ} (y : Fin d → Fin d → DyC e) (U : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j, |((y i j).toC - U i j).re| ≤ ((1/2:ℝ)^e)/2 ∧
    |((y i j).toC - U i j).im| ≤ ((1/2:ℝ)^e)/2

theorem entry {d e : ℕ} {y : Fin d → Fin d → DyC e} {U : Matrix (Fin d) (Fin d) ℂ}
    (near : Near y U) (i j : Fin d) : ‖(y i j).toC-U i j‖≤(1/2:ℝ)^e := by
  have H := near i j
  linarith [Complex.norm_le_abs_re_add_abs_im ((y i j).toC-U i j)]

theorem fit {d e : ℕ} {y : Fin d → Fin d → DyC e} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U∈unitaryGroup _ ℂ) (near : Near y U) : StageWidths.Fits e 2 (data y).get := by
  intro i j
  rw [show (data y).get i j=(y i j).toQC from QArr.get_ofMat_apply ..]
  refine ⟨DyC.denC_toQC _,?_⟩
  have dist := entry near i j
  have hnorm : ‖U i j‖≤1 := (norm_apply_le_norm _ i j).trans (norm_le_one_of_mem_unitaryGroup hU)
  have hb : (1/2:ℝ)^e≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hn := norm_sub_norm_le (y i j).toC (U i j)
  change ‖(y i j).toC‖≤(2:ℝ)^2
  nlinarith

theorem root_error (C₀ n p : ℕ) (U : Target C₀ n p)
    (y : D (scheduled C₀ n p) → D (scheduled C₀ n p) → DyC (inputBits C₀ n p))
    (near : Near y U) :
    ‖Exec.cm (data y).get-U‖ ≤ PrecisionSchedule.budget (u n p+8) (scheduled C₀ n p).J := by
  apply le_trans (b:=(dim (scheduled C₀ n p) (scheduled C₀ n p).J:ℝ)*(1/2:ℝ)^(inputBits C₀ n p))
  · apply norm_le_card_mul_of_entry_le (by positivity)
    intro i j
    rw [Matrix.sub_apply,Exec.cm_apply,show (data y).get i j=(y i j).toQC from QArr.get_ofMat_apply ..]
    exact entry near i j
  · rw [top_dim]
    simp only [inputBits, PrecisionSchedule.budget, pow_add, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
    field_simp
    exact le_rfl

theorem oracle (C₀ n p r : ℕ) (mix : ScheduledBank.Mixing C₀) (U : Target C₀ n p)
    (hU : U∈unitaryGroup _ ℂ)
    (y : D (scheduled C₀ n p) → D (scheduled C₀ n p) → DyC (inputBits C₀ n p))
    (near : Near y U) {ε δ : ℝ} (hp : (1/2:ℝ)^p≤ε) (hr : (1/2:ℝ)^r≤δ) :
    StageWidths.Fits (inputBits C₀ n p) 2 (data y).get ∧
    (badCount C₀ n p r (event Strassen.formula (by decide) C₀ n p (data y) U ε):ℝ) /
      2^(RecursiveTape.fairBits C₀ n p r) ≤ δ :=
  ⟨fit hU near,probability C₀ n p r mix (data y) U hU (root_error C₀ n p U y near) hp hr⟩
end
end LinearQuerySynthesis.RandomSubcubic.DenseInputGuarantee
