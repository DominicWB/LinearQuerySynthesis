/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WireOracle

/-!
# The preparation family with coefficient rotations on the words of `oracleBitWire`

The coefficient record words `CoefR.cwC` keep the record part of the equal-register construction: the index of
`(l, d, k)` in mixed radix, from which the left end and the length are read by a division. The
words of the wire oracle, `CoefW.cwW`, store `l` and `d` in `q + 1` bits each and `k` in `β` bits,
followed by the same coefficient fields (the width `h_d`, the flag coefficients and the phase
coefficients). This file gives the preparation family of `IvC.famX` on these words, so that the
preparations of the quantum circuit read the words that `oracleBitWire` returns:

* `famWUW`, `famWΦW`: the interval unitary (the width read from the width field, the length from
  the binary length field, the flag coefficients from their fields) and the phase gate;
* **`famXW`**: the `PrepFamX` on the words `cwW`, with the clean-input errors `24·2^{-r}` and
  `8·2^{-r}` of `IvC.famX` (`famXW_err`);
* **`famXW_famU`**, **`famXW_famΦ`**: on the word of every record its interval unitary and phase gate
  are those of `IvC.famX` on the mixed-radix word of the same record.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace IvB

open Matrix IvC

section Fam

variable (q Kh r β : ℕ)

/-- **The interval unitary read from a word of the wire oracle**: the width from the width field,
the length from the binary length field, the flag coefficients from their fields, the identity
coefficients `(2^r, 0)` on the offsets from the length on. -/
noncomputable def famWUW (w : Fin (CoefW.KW q Kh r β) → ZMod 2) :
    Matrix (Fin (2 ^ q) × FW r) (Fin (2 ^ q) × FW r) ℂ :=
  ivW r (adW r q (CoefR.hFW (splitR w)) (CoefW.dW w)
    (wRot r (CoefR.aFW (splitR w)) (CoefR.bFW (splitR w)) pyB) (wRot r (2 ^ r) 0 pyB))

/-- The phase gate read from a word of the wire oracle. -/
noncomputable def famWΦW (w : Fin (CoefW.KW q Kh r β) → ZMod 2) :
    Matrix (Fin (2 ^ q) × FW r) (Fin (2 ^ q) × FW r) ℂ :=
  phW r (CoefR.cFW (splitR w)) (CoefR.sFW (splitR w))

variable {q Kh r β}

theorem hFW_cwW (hKh : flagH (2 ^ q) < 2 ^ Kh) (ρ : RecT (2 ^ q) (2 ^ β)) :
    CoefR.hFW (splitR (CoefW.cwW q Kh r β ρ)) = flagH ρ.2.1 := by
  rw [CoefW.coef_cwW, CoefR.coefFields, CoefR.hFW_coefW]
  have hle : (ρ.2.1 : ℕ) ≤ 2 ^ q := Nat.le_of_lt_succ ρ.2.1.2
  have hH : flagH (ρ.2.1 : ℕ) ≤ flagH (2 ^ q) := by
    unfold flagH; exact Nat.size_le_size (by omega)
  exact lt_of_le_of_lt hH hKh

theorem aFW_cwW (ρ : RecT (2 ^ q) (2 ^ β)) :
    CoefR.aFW (splitR (CoefW.cwW q Kh r β ρ)) = CoefR.flagCN r ρ.2.1 := by
  rw [CoefW.coef_cwW, CoefR.coefFields, CoefR.aFW_coefW]
  simpa using CoefR.lt_two_pow_succ_of_le (CoefR.flagCN_le r ρ.2.1)

theorem bFW_cwW (ρ : RecT (2 ^ q) (2 ^ β)) :
    CoefR.bFW (splitR (CoefW.cwW q Kh r β ρ)) = CoefR.flagSN r ρ.2.1 := by
  rw [CoefW.coef_cwW, CoefR.coefFields, CoefR.bFW_coefW]
  simpa using CoefR.lt_two_pow_succ_of_le (CoefR.flagSN_le r ρ.2.1)

theorem cFW_cwW (ρ : RecT (2 ^ q) (2 ^ β)) :
    CoefR.cFW (splitR (CoefW.cwW q Kh r β ρ)) = CoefR.phCN r β ρ.2.2 := by
  rw [CoefW.coef_cwW, CoefR.coefFields, CoefR.cFW_coefW]
  exact CoefR.lt_two_pow_succ_of_le (CoefR.phCN_natAbs_le r β _)

theorem sFW_cwW (ρ : RecT (2 ^ q) (2 ^ β)) :
    CoefR.sFW (splitR (CoefW.cwW q Kh r β ρ)) = CoefR.phSN r β ρ.2.2 := by
  rw [CoefW.coef_cwW, CoefR.coefFields, CoefR.sFW_coefW]
  exact CoefR.lt_two_pow_succ_of_le (CoefR.phSN_natAbs_le r β _)

variable (q Kh r β)

/-- **The preparation with coefficient rotations on the words of the wire oracle** (`B = 2^β`):
the record word `cwW`, the Hadamards on all offset bits, the interval unitaries `ivW` and the
phase gates `phW` read from the word, with clean-input errors `24·2^{-r}` and `8·2^{-r}`. -/
noncomputable def famXW (hKh : flagH (2 ^ q) < 2 ^ Kh) :
    PrepX.PrepFamX (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β) (FW r) where
  cw := CoefW.cwW q Kh r β
  lF := CoefW.lW
  lF_cw ρ := CoefW.lW_cwW ρ
  f₀ := fw₀ r
  had := hadW q r
  had_mem := kronecker_mem_unitary (hadAt_mem q q) (Submonoid.one_mem _)
  had_ket := hadW_ket q r
  famU := famWUW q Kh r β
  famΦ := famWΦW q Kh r β
  famU_mem w := ivW_mem r (adW_mem r q _ _ (wRot_mem r pyB_mem _ _) (wRot_mem r pyB_mem _ _))
  famΦ_mem w := phW_mem r _ _
  εU := 3 * (8 * (1 / 2 ^ r))
  εΦ := 8 * (1 / 2 ^ r)
  εU_nonneg := by positivity
  εΦ_nonneg := by positivity
  famU_col ρ hd hdQ := by
    simp only [famWUW, CoefW.dW_cwW, hFW_cwW hKh, aFW_cwW, bFW_cwW]
    have hd1 : 1 ≤ (ρ.2.1 : ℕ) := hd
    refine ivW_col r hd1 hdQ (wRot_mem r pyB_mem _ _) (wRot_mem r pyB_mem _ _) (by positivity) ?_
      (wRot_one_clean r)
    rw [← rotD_pyB]
    refine wRot_clean r pyB_mem pyB_conjTranspose
      (natAbs_natCast_le (CoefR.flagCN_le r _)) (natAbs_natCast_le (CoefR.flagSN_le r _))
      (by rw [add_comm]; exact Real.sin_sq_add_cos_sq _) ?_ ?_
    · have := CoefR.flagCN_err r hd1
      simpa using this
    · have := CoefR.flagSN_err r hd1
      simpa using this
  famΦ_col ρ hd := by
    simp only [famWΦW, cFW_cwW, sFW_cwW]
    have hk : (ρ.2.2 : ℕ) < 2 ^ β := ρ.2.2.2
    have h := phW_col (Q := 2 ^ q) r (CoefR.phCN_natAbs_le r β _) (CoefR.phSN_natAbs_le r β _)
      (c := Real.cos (2 * Real.pi * ((ρ.2.2 : ℕ) : ℤ) / (2 ^ β : ℕ)))
      (s := -Real.sin (2 * Real.pi * ((ρ.2.2 : ℕ) : ℤ) / (2 ^ β : ℕ)))
      (by rw [neg_sq, add_comm]; exact Real.sin_sq_add_cos_sq _)
      (CoefR.phCN_err r β hk) (CoefR.phSN_err r β hk) 0
    rwa [cos_sub_I_neg_sin] at h

theorem famXW_err (hKh : flagH (2 ^ q) < 2 ^ Kh) :
    (famXW q Kh r β hKh).εU + (famXW q Kh r β hKh).εΦ = 32 * (1 / 2 ^ r) := by
  show 3 * (8 * (1 / 2 ^ r)) + 8 * (1 / 2 ^ r) = _
  ring

/-- **The interval unitaries agree with those of `IvC.famX`** on the word of every record. -/
theorem famXW_famU (K₂ : ℕ) (hrec : (2 ^ q + 1) * (2 ^ q + 1) * 2 ^ β ≤ 2 ^ K₂)
    (hKh : flagH (2 ^ q) < 2 ^ Kh) (ρ : RecT (2 ^ q) (2 ^ β)) :
    (famXW q Kh r β hKh).famU (CoefW.cwW q Kh r β ρ) =
      (IvC.famX q K₂ Kh r β hrec hKh).famU (CoefR.cwC K₂ (2 ^ q) (2 ^ β) Kh r β ρ) := by
  obtain ⟨-, hd, -, hc⟩ := CoefW.cwW_same (Kh := Kh) (r := r) ρ K₂ hrec
  show famWUW q Kh r β _ = IvC.famWU q K₂ Kh r β _
  rw [famWUW, IvC.famWU, hd, hc]

/-- **The phase gates agree with those of `IvC.famX`** on the word of every record. -/
theorem famXW_famΦ (K₂ : ℕ) (hrec : (2 ^ q + 1) * (2 ^ q + 1) * 2 ^ β ≤ 2 ^ K₂)
    (hKh : flagH (2 ^ q) < 2 ^ Kh) (ρ : RecT (2 ^ q) (2 ^ β)) :
    (famXW q Kh r β hKh).famΦ (CoefW.cwW q Kh r β ρ) =
      (IvC.famX q K₂ Kh r β hrec hKh).famΦ (CoefR.cwC K₂ (2 ^ q) (2 ^ β) Kh r β ρ) := by
  obtain ⟨-, -, -, hc⟩ := CoefW.cwW_same (Kh := Kh) (r := r) ρ K₂ hrec
  show famWΦW q Kh r β _ = IvC.famWΦ q K₂ Kh r _
  rw [famWΦW, IvC.famWΦ, hc]

end Fam

end IvB

end Refined

end LinearQuerySynthesis
