/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.CoefRec
import LinearQuerySynthesis.GateCost
import LinearQuerySynthesis.Exec.ChildCost

/-!
# The classical generator of the coefficient records (Appendix H.4)

The change to the classical generator, as counted programs in the cost model of the evaluator
(`Cnt`, with `cN`/`cQ` charges for each arithmetic operation on the numbers involved), in the same
form as the binary-angle gate fields `gRecC` (`GateCost.lean`):

* `sqrtRatioC`: `⌊2^r √(p/q)⌋` (`Coeffs.sqrtRatio`: a power, a product, a quotient and `isqrtC`);
* `flagSNC`, `flagCNC`: the flag numerators (the zero test, `h_d` by `flagHC`, `2^h`, `4d`, the
  difference, `sqrtRatioC`);
* `phCNC`, `phSNC`: the phase numerators (the root `rootQC`, the power `qpowC`, the scaling, the
  rounding and the clamp);
* `coefFieldsC`, `cRecC`: the gate fields and the complete coefficient record word from a record code
  word, decoding `d` (`dNum`) and `k` (`kNum`) as `gRecC` does.

Each value is the specification of `CoefRec.lean` (`sqrtRatioC_val`, …, `cRecC_val`), and the complete
word of a record code is the coefficient record word `cwC` (`cRec_recCode`). Compared with `gRecC`
the generator no longer runs the angle search `angleIdxC` for the flag residue; it runs two
quotients and two integer square roots for the flag, and one power of the evaluator's root of unity
at `r + 2β + 10` bits for the phase.
-/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace CoefR

open Exec

/-- The counted `⌊2^r √(p/q)⌋`: the power, the product, the quotient and the square root. -/
def sqrtRatioC (r p q : ℕ) : Cnt ℕ :=
  ⟨(isqrtC (2 ^ (2 * r) * p / q)).val,
    cN 2 (2 * r) + cN (2 ^ (2 * r)) p + cN (2 ^ (2 * r) * p) q + (isqrtC (2 ^ (2 * r) * p / q)).cost⟩

theorem sqrtRatioC_val (r p q : ℕ) : (sqrtRatioC r p q).val = Coeffs.sqrtRatio r p q := by
  simp [sqrtRatioC, Coeffs.sqrtRatio, isqrtC_val]

/-- **The counted flag sine numerator.** -/
def flagSNC (r d : ℕ) : Cnt ℕ :=
  if d = 0 then ⟨0, cN d 1⟩ else
    ⟨(sqrtRatioC r (2 ^ (flagHC d).val) (4 * d)).val,
      cN d 1 + (flagHC d).cost + cN 2 (flagHC d).val + cN 4 d +
        (sqrtRatioC r (2 ^ (flagHC d).val) (4 * d)).cost⟩

theorem flagSNC_val (r d : ℕ) : (flagSNC r d).val = flagSN r d := by
  unfold flagSNC flagSN
  split_ifs
  · rfl
  · simp [flagHC, sqrtRatioC_val]

/-- **The counted flag cosine numerator.** -/
def flagCNC (r d : ℕ) : Cnt ℕ :=
  if d = 0 then ⟨2 ^ r, cN d 1⟩ else
    ⟨(sqrtRatioC r (4 * d - 2 ^ (flagHC d).val) (4 * d)).val,
      cN d 1 + (flagHC d).cost + cN 2 (flagHC d).val + cN 4 d + cN (4 * d) (2 ^ (flagHC d).val) +
        (sqrtRatioC r (4 * d - 2 ^ (flagHC d).val) (4 * d)).cost⟩

theorem flagCNC_val (r d : ℕ) : (flagCNC r d).val = flagCN r d := by
  unfold flagCNC flagCN
  split_ifs
  · rfl
  · simp [flagHC, sqrtRatioC_val]

/-- The cost of rounding a rational and clamping it to `[-2^r, 2^r]`. -/
def cRound (r : ℕ) (x : ℚ) : ℕ := cQ x (1 / 2) + 2 * cN (round x).natAbs (2 ^ r)

/-- **The counted phase cosine numerator.** -/
def phCNC (r β k : ℕ) : Cnt ℤ :=
  ⟨clampZ (2 ^ r) (round ((2 ^ r : ℚ) *
      (qpowC (phPrec r β) (rootQC (phPrec r β) β).val k).val.re)),
    (rootQC (phPrec r β) β).cost + (qpowC (phPrec r β) (rootQC (phPrec r β) β).val k).cost +
      cQ (2 ^ r) (qpowC (phPrec r β) (rootQC (phPrec r β) β).val k).val.re +
      cRound r ((2 ^ r : ℚ) * (qpowC (phPrec r β) (rootQC (phPrec r β) β).val k).val.re)⟩

theorem phCNC_val (r β k : ℕ) : (phCNC r β k).val = phCN r β k := by
  simp [phCNC, phCN, phZ, rootQC_val, qpowC_val]

/-- **The counted phase sine numerator.** -/
def phSNC (r β k : ℕ) : Cnt ℤ :=
  ⟨clampZ (2 ^ r) (round (-(2 ^ r : ℚ) *
      (qpowC (phPrec r β) (rootQC (phPrec r β) β).val k).val.im)),
    (rootQC (phPrec r β) β).cost + (qpowC (phPrec r β) (rootQC (phPrec r β) β).val k).cost +
      cQ (2 ^ r) (qpowC (phPrec r β) (rootQC (phPrec r β) β).val k).val.im +
      cRound r (-(2 ^ r : ℚ) * (qpowC (phPrec r β) (rootQC (phPrec r β) β).val k).val.im)⟩

theorem phSNC_val (r β k : ℕ) : (phSNC r β k).val = phSN r β k := by
  simp [phSNC, phSN, phZ, rootQC_val, qpowC_val]

/-- **The counted gate fields of a coefficient record.** -/
def coefFieldsC (Kh r β d k : ℕ) : Cnt (Fin (KC Kh r) → ZMod 2) :=
  ⟨coefW Kh r (flagHC d).val (flagCNC r d).val (flagSNC r d).val (phCNC r β k).val
      (phSNC r β k).val,
    (flagHC d).cost + (flagCNC r d).cost + (flagSNC r d).cost + (phCNC r β k).cost +
      (phSNC r β k).cost + natBitsCost Kh (flagH d) + 4 * natBitsCost (r + 1) (2 ^ r)⟩

theorem coefFieldsC_val (Kh r β d k : ℕ) : (coefFieldsC Kh r β d k).val = coefFields Kh r β d k := by
  simp [coefFieldsC, coefFields, flagHC, flagCNC_val, flagSNC_val, phCNC_val, phSNC_val]

/-- The phase residue of a record word. -/
def kNum (K₂ B : ℕ) (w : Fin K₂ → ZMod 2) : ℕ := bitsNat w % B

theorem kNum_recCode {K₂ Q B : ℕ} [NeZero B] (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂)
    (ρ : RecT Q B) : kNum K₂ B (recCode K₂ Q B ρ) = (ρ.2.2 : ℕ) := by
  have hlt : ((Enum.equiv ρ : Fin (Enum.card (RecT Q B))) : ℕ) < 2 ^ K₂ := by
    have h1 := (Enum.equiv ρ).2
    have h2 : Enum.card (RecT Q B) = (Q + 1) * (Q + 1) * B := by
      simp only [Enum.card_prod, Enum.card_fin]; ring
    omega
  rw [kNum, recCode, enumCode, bitsNat_natBits hlt, index_recT, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ρ.2.2.2]

/-- **The complete coefficient record word of a record code word**: the word, then the gate
fields of the decoded length and phase residue. -/
def cRec (K₂ Q B Kh r β : ℕ) (w : Fin K₂ → ZMod 2) : Fin (K₂ + KC Kh r) → ZMod 2 :=
  Fin.append w (coefFields Kh r β (dNum K₂ Q B w) (kNum K₂ B w))

/-- The complete word of a record code is the coefficient record word of the record. -/
theorem cRec_recCode {K₂ Q B Kh r β : ℕ} [NeZero B] (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂)
    (ρ : RecT Q B) : cRec K₂ Q B Kh r β (recCode K₂ Q B ρ) = cwC K₂ Q B Kh r β ρ := by
  rw [cRec, cwC, dNum_recCode hrec, kNum_recCode hrec]

/-- **The counted complete coefficient record word**: decode the length and the phase residue
from the record code, then the counted gate fields. -/
def cRecC (K₂ Q B Kh r β : ℕ) (w : Fin K₂ → ZMod 2) : Cnt (Fin (K₂ + KC Kh r) → ZMod 2) :=
  ⟨Fin.append w (coefFieldsC Kh r β (dNum K₂ Q B w) (kNum K₂ B w)).val,
    bitsNatCost K₂ + cN (bitsNat w) B + cN (bitsNat w / B) (Q + 1) + cN (bitsNat w) B +
      (coefFieldsC Kh r β (dNum K₂ Q B w) (kNum K₂ B w)).cost⟩

theorem cRecC_val (K₂ Q B Kh r β : ℕ) (w : Fin K₂ → ZMod 2) :
    (cRecC K₂ Q B Kh r β w).val = cRec K₂ Q B Kh r β w := by
  simp [cRecC, cRec, coefFieldsC_val]

end CoefR

end Refined

end LinearQuerySynthesis
