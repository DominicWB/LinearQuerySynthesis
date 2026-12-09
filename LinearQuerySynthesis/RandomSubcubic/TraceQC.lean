import LinearQuerySynthesis.RandomSubcubic.FeedbackM10b
import LinearQuerySynthesis.RandomSubcubic.ScreenMatrix

/-!
# Executing the exact trace-power screen on the stored matrix

The input is a finite array of Gaussian rational entries. The whole Gram
matrix and each successive power are stored as arrays, so a recursive call
does not recompute separate entries of the preceding power. The Boolean
decision compares natural integers, and agrees with the strict real
operator-moment test without assuming a supplied trace certificate.
-/
namespace LinearQuerySynthesis.RandomSubcubic.TraceQC
open Matrix Exec
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {s : ℕ}

/-- One stored Gram matrix, followed by u exact matrix products. -/
def gram (D : QArr s s) : QArr s s := QArr.ofMat (D.getᴴ * D.get)

def power (A : QArr s s) : ℕ → QArr s s
  | 0 => QArr.ofMat 1
  | u + 1 => QArr.ofMat ((power A u).get * A.get)

theorem power_sem (A : QArr s s) (u : ℕ) :
    cm (power A u).get = (cm A.get)^u := by
  induction u with
  | zero => simpa only [power, QArr.get_ofMat, pow_zero] using
      (cm_one : cm (1 : Matrix (Fin s) (Fin s) QC) = 1)
  | succ u ih => simp only [power, QArr.get_ofMat, cm_mul, ih, pow_succ]

def traceRat (D : QArr s s) (u : ℕ) : ℚ :=
  let X := power (gram D) u
  ∑ i : Fin s, (X.get i i).re

theorem trace_sem (D : QArr s s) (u : ℕ) :
    (traceRat D u : ℝ) = ScreenMatrix.moment (cm D.get) u := by
  have hmat : cm (power (gram D) u).get = ((cm D.get)ᴴ * cm D.get)^u := by
    rw [power_sem]
    simp only [gram, QArr.get_ofMat, cm_mul, cm_conjTranspose]
  unfold ScreenMatrix.moment
  rw [← hmat, Matrix.trace, Complex.re_sum]
  simp [traceRat, Matrix.diag_apply]

/-- The exposed numerator is nonnegative at every exponent, including u=0
and at dimension s=0. We do not subtract signed quantities in the screen. -/
theorem trace_nonneg (D : QArr s s) (u : ℕ) : 0 ≤ traceRat D u := by
  apply (Rat.cast_nonneg (K := ℝ)).mp
  rw [trace_sem]
  have hh := ScreenMatrix.psd_trace_squeeze ((Matrix.posSemidef_conjTranspose_mul_self
    (cm D.get)).pow u)
  exact (norm_nonneg _).trans hh.1

def fraction (D : QArr s s) (u : ℕ) : ℕ × ℕ :=
  let q := traceRat D u
  (q.num.toNat, q.den)

theorem fraction_spec (D : QArr s s) (u : ℕ) :
    0 < (fraction D u).2 ∧
    ScreenMatrix.moment (cm D.get) u = ((fraction D u).1 : ℝ) / (fraction D u).2 := by
  refine ⟨Rat.den_pos _, ?_⟩
  rw [← trace_sem, Rat.cast_def]
  have hi : ((traceRat D u).num.toNat : ℤ) = (traceRat D u).num :=
    Int.toNat_of_nonneg (Rat.num_nonneg.mpr (trace_nonneg D u))
  have hr : ((traceRat D u).num.toNat : ℝ) = ((traceRat D u).num : ℝ) := by
    exact_mod_cast hi
  simp only [fraction, hr]

/-- The Boolean used in the candidate loop. -/
def accepts (D : QArr s s) (u : ℕ) : Bool :=
  let f := fraction D u
  Screen.accepts (2*u) f.1 f.2

theorem accepts_iff (D : QArr s s) (u : ℕ) :
    accepts D u = true ↔ ScreenMatrix.moment (cm D.get) u < (3/8:ℝ)^(2*u) := by
  obtain ⟨hd, hv⟩ := fraction_spec D u
  exact ScreenMatrix.accepts_iff hd hv

theorem good_passes (D : Matrix (Fin s) (Fin s) ℂ) (coarse : QArr s s)
    {k : ℕ} (hk : 0 < k) (hs : s ≤ 2^k) (hD : ‖D‖ ≤ 1/4)
    (herr : ‖cm coarse.get - D‖ ≤ 1/64) : accepts coarse (4*k) = true := by
  apply (accepts_iff _ _).2
  simpa [show 2*(4*k) = 8*k by omega] using
    ScreenMatrix.good_passes k hk (by simpa using hs) hD herr

theorem pass_certifies (D : Matrix (Fin s) (Fin s) ℂ) (coarse : QArr s s)
    {u : ℕ} (hu : u ≠ 0) (herr : ‖cm coarse.get - D‖ ≤ 1/64)
    (hpass : accepts coarse u = true) : ‖D‖ < 1/2 :=
  ScreenMatrix.pass_certifies u hu herr ((accepts_iff _ _).mp hpass)

/-- Observable, one-stage endpoint: the Boolean success flag on the coarse
copy certifies true contraction and the full-precision exact-Horner update
on the same basis word satisfies the numerical error budget. -/
theorem screened_feedback {k L : ℕ}
    (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    {R V V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ}
    (hR : R ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ)
    (hV : V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ) {e δ : ℝ}
    (hin : ‖V' - V‖ ≤ e) (hword : ‖cm W - R * V'‖ ≤ δ)
    (hsafe : e + δ ≤ 1 / 16) (coarse : QArr s s)
    {u : ℕ} (hu : u ≠ 0) (hpass : accepts coarse u = true)
    (hcopy : ‖cm coarse.get - blkD (R * V)‖ ≤ 1/64)
    (K P t : ℕ) (z : Grid (2 ^ K) L) (hδ : δ ≤ (1 / 2 : ℝ)^t / 32) :
    ‖blkD (R * V)‖ ≤ 1 / 2 ∧
    ‖cm (FeedbackM10b.eval (stepBits k s (t+1)) (stepIters (t+1)) W
            (phaseQ (phaseBits s K (t+1)) K P z)).1.get -
        feedback (R * V) (gridPhase P z)‖ ≤ 16 * e + (1 / 2) ^ t := by
  have hm := (ScreenMatrix.schatten_squeeze (cm coarse.get) u hu).1.trans_lt
    ((accepts_iff coarse u).mp hpass)
  have hcoarse : ‖cm coarse.get‖ ≤ 3/8 := by
    by_contra! hn
    exact (not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hn.le _)) hm
  exact FeedbackM10b.rounded_basis_step W hR hV hin hword hsafe (cm coarse.get) hcoarse
    hcopy K P t z hδ

end LinearQuerySynthesis.RandomSubcubic.TraceQC
