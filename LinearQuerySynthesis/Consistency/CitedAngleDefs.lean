import LinearQuerySynthesis.Consistency.CitedAngleArith

/-!
# Theorem F.1: flag-angle word definitions
-/


open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Sec6

open Matrix Gates

namespace FlagAngleProof

open Exec FlagRotProof

/-- Extra fractional bits of the square roots. -/
def tQ (m : ℕ) : ℕ := m + 8

/-- Resolution bits of the angle search (in turns). -/
def bA (m : ℕ) : ℕ := m + 7

/-- Precision of the roots of the angle search. -/
def precA (m : ℕ) : ℕ := 2 * m + 24

/-- Fractional bits of the constant `2π`. -/
def qPi (m : ℕ) : ℕ := m + 4

/-- The constant `⌊2π 2^q⌋` (an integer constant of the circuit; `π` to `q` bits is computable in
polynomial time, which the existence statement does not need). -/
noncomputable def twoPiNum (m : ℕ) : ℕ := ⌊2 * Real.pi * 2 ^ qPi m⌋₊

/-- **From the floor residue `k` (in units of `2π/2^B`) to the `m`-bit radian word**: multiply by
`⌊2π 2^q⌋`, round to the nearest multiple of `2^{-m}`, and cap at the largest word. -/
noncomputable def angOut (m k : ℕ) : ℕ :=
  min (2 ^ m - 1)
    ((k * twoPiNum m + 2 ^ (bA m + qPi m - m - 1)) / 2 ^ (bA m + qPi m - m))

/-- The point `max(|X|,|Y|) + i min(|X|,|Y|)`, whose argument is the acute angle. -/
def acutePt (X Y : ℤ) : QC := ⟨((max |X| |Y| : ℤ) : ℚ), ((min |X| |Y| : ℤ) : ℚ)⟩

/-- The clipped modulus at scale `2^(P + t)`: `min(⌊2^t |X + iY|⌋, (3/4) 2^(P+t))`. -/
def sInt (P m : ℕ) (X Y : ℤ) : ℕ :=
  min (Nat.sqrt ((X.natAbs ^ 2 + Y.natAbs ^ 2) * 4 ^ tQ m)) (3 * 2 ^ (P + tQ m - 2))

/-- The cosine at the same scale: `⌊√(4^(P+t) - s²)⌋`. -/
def cInt (P m : ℕ) (X Y : ℤ) : ℕ := Nat.sqrt (4 ^ (P + tQ m) - sInt P m X Y ^ 2)

/-- The point `c + i s`, whose argument is the clipped angle up to the rounding of `c` and `s`. -/
def clipPt (P m : ℕ) (X Y : ℤ) : QC := ⟨((cInt P m X Y : ℕ) : ℚ), ((sInt P m X Y : ℕ) : ℚ)⟩

/-- The numerator of the acute-angle word (zero at the origin, as the manuscript sets it). -/
noncomputable def alNum (m : ℕ) (X Y : ℤ) : ℕ :=
  if X = 0 ∧ Y = 0 then 0 else angOut m (angleFloor (precA m) (bA m) (acutePt X Y))

/-- The numerator of the clipped-angle word. -/
noncomputable def thNum (P m : ℕ) (X Y : ℤ) : ℕ :=
  angOut m (angleFloor (precA m) (bA m) (clipPt P m X Y))

theorem angOut_lt (m k : ℕ) : angOut m k < 2 ^ m := by
  have h : 0 < 2 ^ m := Nat.two_pow_pos m
  have := Nat.min_le_left (2 ^ m - 1)
    ((k * twoPiNum m + 2 ^ (bA m + qPi m - m - 1)) / 2 ^ (bA m + qPi m - m))
  unfold angOut
  omega

end FlagAngleProof

end Sec6

end LinearQuerySynthesis
