/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.BinEncoderNorms
import LinearQuerySynthesis.Refined.DecoderGF

/-!
# The encoders on the binary grid over `𝔽_{2^m}` (Appendix H.3)

The concrete label code: `m = max(1, n)` bits of the polynomial basis of `𝔽_{2^m}`, their inverse
`ofBits`, and the labels `1, …, s`. It is valid when `s < 2^m` (`gfCode_valid`), so the encoder
blocks on the binary grid are `𝓔_L/2` and `𝓡_L/2` (`inEncoderBlock_eq_gf`, `outEncoderBlock_eq_gf`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

/-- The label code over `𝔽_{2^m}`, `m = max(1, n)`. -/
def gfCode (n s : ℕ) : Code (Fld n) s (fieldDeg n) where
  coord := bits n
  ofCoord := ofBits n
  α := label n s

theorem gfCode_valid {n s : ℕ} (hs : s < 2 ^ fieldDeg n) : (gfCode n s).Valid :=
  ⟨ofBits_bits n, label_injective hs, label_ne_zero hs⟩

variable {n s L : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The input encoder over `𝔽_{2^m}`**: its selected block is `𝓔_L/2` on the binary grid. -/
theorem inEncoderBlock_eq_gf (hs : s < 2 ^ fieldDeg n) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) :
    inEncoderBlock (L := L) (gfCode n s) V =
      (1 / 2 : ℂ) • binInFieldMap (bits n) (label n s) V L :=
  inEncoderBlock_eq (gfCode n s) V (gfCode_valid hs)

/-- **The output encoder over `𝔽_{2^m}`**: its selected block is `𝓡_L/2` on the binary grid. -/
theorem outEncoderBlock_eq_gf (hs : s < 2 ^ fieldDeg n) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) :
    outEncoderBlock (L := L) (gfCode n s) V =
      (1 / 2 : ℂ) • binOutFieldMap (bits n) (label n s) V L :=
  outEncoderBlock_eq (gfCode n s) (gfCode_valid hs) V

end Bin

end Refined

end LinearQuerySynthesis
