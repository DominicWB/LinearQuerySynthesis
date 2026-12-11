import LinearQuerySynthesis.Refined.IvBin
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefA

/-!
# Amplitude-coefficient record words and their preparation family

The manuscript takes the phase coefficients of a record from its amplitude
(Appendix H.4: "for the phase of a nonzero dyadic amplitude they are its real
and imaginary parts divided by its modulus"; Appendix H.5, “Roots of unity and state preparation data”: "For a nonzero dyadic amplitude, dividing its
real and imaginary parts by its modulus gives the two coefficients of its phase; a zero entry
receives the fixed default."). The package keeps the residue `k` and stores `cos`, `-sin` of
`2πk/B` (`CoefR.phCN`, `CoefRec.lean:142`), which forces the angle blocks of the classical circuit.

Imported from `LinearQuerySynthesis/Consistency/Generation/Camp/D9/CoefA.lean`:
* `numXY`, `phA`, `uA`, `coefFieldsA`, `cwA`, `PrepFamXA`, `phW_phA`, `famXA`, `famXA_err`,
  `AmpOK`, and `famΦ_bin`.

Proved locally in this module:
* `phZ_zero`, `phCN_zero`, `phSN_zero`, `k0_val`: default zero-amplitude phase values;
* **`cwA_eq_cwW_of_phA`** and **`cwA_zero_eq`**: agreement between the amplitude-coefficient
  record word `cwA` and `cwW` when phase coefficients agree or vanish.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker


namespace LinearQuerySynthesis

namespace Refined

namespace CoefA

open Matrix IvC Exec


section Fam

variable (KW Q B : ℕ) [NeZero Q] [NeZero B] (F : Type*) [Fintype F] [DecidableEq F]


variable {KW Q B F}


end Fam


section Words

variable {q Kh r β : ℕ}


variable (q Kh r β)


end Words

/-! ### The row words are unchanged -/

/-- The package's approximate phase at residue `0` is exactly `1` (binary powering at exponent `0`). -/
theorem phZ_zero (r β : ℕ) : CoefR.phZ r β 0 = 1 := by
  rw [CoefR.phZ, qpow, dite_eq_left rfl]

/-- **The package's cosine numerator at residue `0` is `2^r`** (no rounding loss: `2^r · 1` is an
integer and lies in the clamp range). -/
theorem phCN_zero (r β : ℕ) : CoefR.phCN r β 0 = (((2 ^ r : ℕ) : ℤ)) := by
  rw [CoefR.phCN, phZ_zero, QC.one_re, mul_one]
  have e : round ((2 : ℚ) ^ r) = (((2 ^ r : ℕ) : ℤ)) := by
    rw [show ((2 : ℚ) ^ r) = (((2 ^ r : ℕ) : ℤ) : ℚ) by push_cast; rfl, round_intCast]
  have h0 : (0 : ℤ) ≤ ((2 ^ r : ℕ) : ℤ) := Int.natCast_nonneg _
  rw [e, CoefR.clampZ, min_self, max_eq_right (by linarith)]

/-- **The package's sine numerator at residue `0` is `0`**. -/
theorem phSN_zero (r β : ℕ) : CoefR.phSN r β 0 = 0 := by
  rw [CoefR.phSN, phZ_zero, QC.one_im, mul_zero, round_zero, CoefR.clampZ]
  have h0 : (0 : ℤ) ≤ ((2 ^ r : ℕ) : ℤ) := Int.natCast_nonneg _
  rw [min_eq_left h0, max_eq_right (by linarith)]

/-- The zero residue has value `0`. -/
theorem k0_val (β : ℕ) : ((k0 β : Fin (2 ^ β)) : ℕ) = 0 := rfl

/-- **Zero-residue compatibility (`cwA_eq_cwW_of_phA`)**: on a record with residue `0`, every amplitude whose phase
coefficients are the default `(2^r, 0)` gives the package's word. -/
theorem cwA_eq_cwW_of_phA {q Kh r β : ℕ} (ρ : RecT (2 ^ q) (2 ^ β)) (hk : (ρ.2.2 : ℕ) = 0)
    {z : QC} (hz : phA r z = (((2 ^ r : ℕ) : ℤ), 0)) :
    cwA q Kh r β ρ z = CoefW.cwW q Kh r β ρ := by
  obtain ⟨l, d, k⟩ := ρ
  have hk' : k = k0 β := Fin.ext hk
  subst hk'
  simp only [cwA, CoefW.cwW, coefFieldsA, CoefR.coefFields, hz, k0_val, phCN_zero, phSN_zero]

/--
 **On a record with residue `0` and the amplitude `0` (or any positive real amplitude), the
amplitude-coefficient word is the package's word**: the phase coefficients
`phA r 0 = (2^r, 0)` equal `(phCN r β 0, phSN r β 0)`. So the row words (residue `0`, amplitude
`0`) of the new oracle are those of `OW.oracleBitWire`, and the row stage `WireRS.circRS`
computes them unchanged.
-/
theorem cwA_zero_eq {q Kh r β : ℕ} (ρ : RecT (2 ^ q) (2 ^ β)) (hk : (ρ.2.2 : ℕ) = 0) :
    cwA q Kh r β ρ 0 = CoefW.cwW q Kh r β ρ :=
  cwA_eq_cwW_of_phA ρ hk (phA_zero r)


end CoefA

end Refined

end LinearQuerySynthesis
