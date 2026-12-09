import LinearQuerySynthesis.Consistency.GenA2Zero
import LinearQuerySynthesis.Consistency.GenA2Succ

/-! # Theorem A.2, explicit chain: the level specification at every level -/


open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

section ChainS

variable (n p : ℕ)

/-- **Every level `i ≤ J` of the explicit chain satisfies the level specification** with the
logical error, the implementation error and the counts of `levelSpecXEI_chain`, for the
circuits `eE n p i` (reference prepared) and `eoE n p i` (cores), the reference coefficients
`abE`. -/
theorem levelE_chain : ∀ (i : ℕ) (hi : i ≤ Prm.J n),
    LevelSpecXW (Prm.J n) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (OW.famW n p (rCh n p)) (Prm.d₀ n) (Prm.ok n p).hd0 (Prm.s n) (PrmB.RR n p) i
      (dimR (Prm.d₀ n) (Prm.s n) i)
      (ampLip 26 * (Prm.ν n p +
          ((IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εU +
            (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εΦ)) +
        i * (16 * ((1 / 2 : ℝ) ^ (2 * Prm.L n p) + (Prm.η n p + 8 *
          ((IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εU +
            (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εΦ)))))
      (Bin.Good (2 ^ Prm.qQ n p) (2 ^ (Prm.D n p + 3)) (Prm.η n p) (Prm.ν n p) (PrmB.Kf n)
        (Prm.d₀ n) (Prm.s n) i)
      (53 * (Prm.d₀ n * (8 * (1 / 2 ^ rCh n p))) +
        i * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ rCh n p))))))
      (wRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) i)
      (wPX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) i)
      (gCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.d₀ n) i)
      (gOX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.d₀ n) i)
      (abE (rCh n p) (estar (Prm.L n p)))
      (RE n p i) (RWE n p i) (WRE n p i) (WPE n p) (idxEqE n p i) (rw0E n p i) (EE n p i hi)
      (hwE n p i) (lwE n p i) (eE n p i hi) (eoE n p i hi) := by
  have h := Prm.ok n p
  have hqK : Prm.qQ n p < 2 ^ Prm.Kh n p := by
    unfold Prm.Kh
    have := Nat.le_pow_clog (show 1 < 2 by norm_num) (Prm.qQ n p + 1)
    omega
  have hν : 0 ≤ Prm.ν n p := by
    show 0 ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith [h.hδ, h.hτ₀]
  have hη : 0 < Prm.η n p := h.hη
  have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
  have hε : 0 ≤ (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εU +
      (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εΦ :=
    add_nonneg (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εU_nonneg
      (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εΦ_nonneg
  intro i
  induction i with
  | zero =>
    intro _
    exact (levelSpecXW_zero (J := Prm.J n) (L := Prm.L n p) (nR := fieldDeg n)
      (F := OW.famW n p (rCh n p)) (hd0 := h.hd0) (s := Prm.s n) (RR := PrmB.RR n p)
      (abE (rCh n p) (estar (Prm.L n p))) (Prm.hKh n p) hqK (famXP_cw n p (rCh n p)) h.hd0 h.hd0'
      hν (hTE n p).hT (hTE n p).hI).mono
      (by simp) (by simp) (by simp [wRX]) (by simp [wPX]) (by simp [gCX]) (by simp [gOX])
  | succ i ih =>
    intro hi
    have hDi := h.hDmax i (by omega)
    have hDi1 := h.hDmax (i + 1) hi
    simp only [dimR] at hDi1
    have hα : 0 ≤ ampLip 26 * (Prm.ν n p +
          ((IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εU +
            (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εΦ)) +
        i * (16 * ((1 / 2 : ℝ) ^ (2 * Prm.L n p) + (Prm.η n p + 8 *
          ((IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εU +
            (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εΦ)))) := by
      positivity
    have hs := levelSpecXW_succ (F := OW.famW n p (rCh n p)) (Prm.hKh n p) hqK
      (famXP_cw n p (rCh n p)) (abE_ok (rCh n p) (estar (Prm.L n p))) (ih (by omega))
      (ciE n p i (by omega)) (ιSE n p) hi (PrmB.Kf_valid n hi) h.hL1 hη
      (by calc 2 * (Prm.L n p + 1) * dimR (Prm.d₀ n) (Prm.s n) i ≤ 2 * (Prm.L n p + 1) * 2 ^ n :=
              Nat.mul_le_mul_left _ hDi
            _ ≤ 2 ^ Prm.K₁ n p := h.hK)
      (by have := h.hK'; omega) hα (fun t => (PrmB.RR_good n p hi t).1)
      (fun t => (PrmB.RR_good n p hi t).2) (hstE n p i hi)
    refine hs.mono (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_)
      (le_of_eq ?_)
    · push_cast
      ring
    · push_cast
      ring
    · unfold wRX
      ring
    · unfold wPX
      ring
    · unfold gCX
      ring
    · unfold gOX
      ring

end ChainS

end GenA2

end RS

end Refined

end LinearQuerySynthesis
