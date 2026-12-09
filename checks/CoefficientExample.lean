import LinearQuerySynthesis

/-!
# Coefficient records on small cases

The rotation records of the shorter-register circuit store signed dyadic cosines and sines with
`r` fractional bits, computed by integer square roots. For an interval of length `3`
(`h = 2`, sine `√(1/3)`, cosine `√(2/3)`) and `r = 10` they are `836/2^10` and `591/2^10`; for the
amplitude `3 + 4i` they are `614/2^10` and `819/2^10`, and a zero amplitude gets the default
`(2^10, 0)`.
-/

open LinearQuerySynthesis.Refined.Coeffs

#guard flagCoeffs 10 3 == (836, 591)
#guard flagCoeffs 10 1 == (886, 512)
#guard phaseCoeffs 10 3 4 == (614, 819)
#guard phaseCoeffs 10 (-3) 4 == (-614, 819)
#guard phaseCoeffs 10 0 0 == (1024, 0)
#eval (flagCoeffs 10 3, flagCoeffs 10 1, phaseCoeffs 10 3 4, phaseCoeffs 10 0 0)
