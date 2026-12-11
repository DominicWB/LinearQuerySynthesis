/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ChanW

/-!
# Linear envelopes for the counts of the elementary circuit

`EnvL Y K₁ q Kh r β L nR`: every length parameter is at most `Y`, and so are `2^Kh`, `e_*²`,
`nR·L` and `K₁·⌈log₂(L+1)⌉`, with `L ≥ 1` and `Y ≥ 1`. Every component of the elementary circuit
is linear in these quantities (the compiled programs of the preparations, the exchanges, the
ports and the terminal rotations have work and gates linear in their word widths, the cores of
the grid transforms `O(nR L + e_*²)`), so under `EnvL` every count is at most a constant times `Y`:

* `EnvL.stGOX_le`: one stage with the cores of its transforms, `≤ 12600000 Y`;
  `EnvL.tUnGX_le`, `EnvL.trPB_le`: the terminal; **`EnvL.gOX_le`**: the word circuit of level `J`
  with the cores, `≤ 2^32 (J + 1) Y`;
* `EnvL.card_EWX_le`, `EnvL.card_TPoolX_le`, `EnvL.card_StPoolX_le`, `EnvL.card_QA_le`;
  **`EnvL.wRX_le`**: `≤ 100 (J + 1) Y`; **`EnvL.wPX_le`**: `≤ 21100 Y`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

/-- **The linear envelope hypotheses**: the length parameters, `2^Kh`, `e_*²`, `nR·L` and
`K₁·⌈log₂(L+1)⌉` are at most `Y`, `Y ≥ 1` and `L ≥ 1`. -/
structure EnvL (Y K₁ q Kh r β L nR : ℕ) : Prop where
  hY : 1 ≤ Y
  hK : K₁ ≤ Y
  hq : q ≤ Y
  hKh : Kh ≤ Y
  hKh2 : 2 ^ Kh ≤ Y
  hr : r ≤ Y
  hβ : β ≤ Y
  hL : L ≤ Y
  hL1 : 1 ≤ L
  he : estar L ≤ Y
  he2 : estar L ^ 2 ≤ Y
  hn : nR ≤ Y
  hnL : nR * L ≤ Y
  hKl : K₁ * Nat.clog 2 (L + 1) ≤ Y

namespace EnvL

variable {Y K₁ q Kh r β L nR : ℕ} (h : EnvL Y K₁ q Kh r β L nR)
include h

/-! ### The work blocks of the compiled programs -/

theorem sG_le : sG q ≤ 50 * Y := by
  have := h.hq; have := h.hY
  show 2 + 12 * (q + 3) ≤ 50 * Y
  omega

theorem gCr_le : gCr q r ≤ 1102 * Y := by
  have := h.hq; have := h.hr; have := h.hY
  show 2 + 100 * (2 * q + 2 * r + 7) ≤ 1102 * Y
  omega

theorem gPh_le : gPh r ≤ 242 * Y := by
  have := h.hr; have := h.hY
  show 2 + 48 * (r + 4) ≤ 242 * Y
  omega

theorem gNι_le : gNι q r ≤ 93 * Y := by
  have := h.hq; have := h.hr; have := h.hY
  show 2 + 13 * (q + (r + 2) + 1 + 2) ≤ 93 * Y
  omega

theorem gNυ_le : gNυ r ≤ 122 * Y := by
  have := h.hr; have := h.hY
  show 2 + 20 * ((r + 2) + 1 + 2) ≤ 122 * Y
  omega

theorem lXG_le : LHh.lXG (ppW K₁ q Kh r β) ≤ 131 * Y := by
  have := h.hq; have := h.hKh2; have := h.hY
  show 5 + 48 * 2 ^ Kh + 78 * q ≤ 131 * Y
  omega

/-- The digit steps of a stage's mixed exchange. -/
theorem clogL_le : Nat.clog 2 (L + 1) ≤ Y :=
  (Nat.clog_le_of_le_pow (Nat.succ_le_of_lt Nat.lt_two_pow_self)).trans h.hL

theorem lpMixG_eq (mX mY ℓ : ℕ) : LX.lpMixG (ppW K₁ q Kh r β) mX mY ℓ =
    2 + 55 * (mX + mY + K₁ + 4) + 42 * (mX * ℓ) + 42 * (mY * ℓ) + 42 * (K₁ * ℓ) + 168 * ℓ := by
  show 2 + (55 + 42 * ℓ) * (mX + mY + K₁ + 4) = _
  ring

/-- The work of the mixed exchange of a stage. -/
theorem lpMixG_st : LX.lpMixG (ppW K₁ q Kh r β) K₁ K₁ (Nat.clog 2 (L + 1)) ≤ 700 * Y := by
  rw [h.lpMixG_eq]
  have := h.hK; have := h.hKl; have := h.clogL_le; have := h.hY
  omega

/-- The work of the mixed exchange of the terminal. -/
theorem lpMixG_tm : LX.lpMixG (ppW K₁ q Kh r β) K₁ 0 (tLX K₁) ≤ 2400 * Y := by
  rw [h.lpMixG_eq]
  have h8 : tLX K₁ ≤ 8 := min_le_left _ _
  have hm : K₁ * tLX K₁ ≤ K₁ * 8 := Nat.mul_le_mul_left _ h8
  have := h.hK; have := h.hY
  simp only [Nat.zero_mul]
  omega

theorem lpDecG_le : LX.lpDecG (ppW K₁ q Kh r β) ≤ 62 * Y := by
  have := h.hK; have := h.hY
  show 2 + 20 * (K₁ + 2) ≤ 62 * Y
  omega

theorem lbsG_le : LX.lbsG K₁ ≤ 62 * Y := by
  have := h.hK; have := h.hY
  show 2 + 20 * (K₁ + 2) ≤ 62 * Y
  omega

theorem dtG_le {mb : ℕ} (hm : mb ≤ Y) : LX.ldtG (estar L) mb ≤ 704 * Y := by
  have := h.he; have := h.hY
  show 2 + 117 * (estar L + mb + 4) ≤ 704 * Y
  omega

theorem gGv_le : gGv K₁ r ≤ 536 * Y := by
  have := h.hK; have := h.hr; have := h.hY
  show 2 + 89 * (K₁ + r + 4) ≤ 536 * Y
  omega

theorem gAt_le : gAt r ≤ 22 * Y := by
  have := h.hr; have := h.hY
  show 2 + 4 * (r + 4) ≤ 22 * Y
  omega

/-- **The core of a grid transform**: `O(nR L + e_*²)`. -/
theorem qXC_le : qXC L nR ≤ 6579 * Y := by
  have := h.he; have := h.he2; have := h.hnL
  show 675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L) ≤ 6579 * Y
  have e1 : 6 * nR * L = 6 * (nR * L) := by ring
  have e2 : 2 * nR * L = 2 * (nR * L) := by ring
  rw [e1, e2]
  omega

/-! ### The wires of a stage and of the terminal -/

theorem sum_eu_le : nR * ∑ u : Fin L, eu L (u + 1) ≤ 2 * Y := by
  have hs := GridQ.sum_fin_eu_lt L h.hL1
  calc nR * ∑ u : Fin L, eu L (u + 1) ≤ nR * (2 * L) := Nat.mul_le_mul_left _ hs.le
    _ = 2 * (nR * L) := by ring
    _ ≤ 2 * Y := Nat.mul_le_mul_left _ h.hnL

theorem bgridBits_le : bgridBits L nR ≤ 3 * Y := by
  have := h.sum_eu_le; have := h.he
  show estar L + nR * ∑ u : Fin L, eu L (u + 1) ≤ 3 * Y
  omega

theorem KW_le : CoefW.KW q Kh r β ≤ 18 * Y := by
  have := h.hq; have := h.hKh; have := h.hr; have := h.hβ; have := h.hY
  show (q + 1) + ((q + 1) + β) + (Kh + (((r + 1) + 1) + (((r + 1) + 1) + (((r + 1) + 1) +
    ((r + 1) + 1))))) ≤ 18 * Y
  omega

theorem card_SWX_le : Fintype.card (SWX K₁ (CoefW.KW q Kh r β) q r) ≤ 40 * Y := by
  have := h.KW_le; have := h.hK; have := h.hq; have := h.hr; have := h.hY
  simp only [SWX, FWW, Fintype.card_sum, Fintype.card_fin]
  omega

theorem card_EWX_le {mb : ℕ} (hm : mb ≤ Y) :
    Fintype.card (EWX K₁ q Kh r β L nR mb) ≤ 100 * Y := by
  have := h.KW_le; have := h.hK; have := h.he; have := h.hq; have := h.hr; have := h.hY
  have hsig : ∑ u : Fin L, nR * eu L (↑u + 1) ≤ 2 * Y := by
    rw [← Finset.mul_sum]; exact h.sum_eu_le
  rw [← Nat.card_eq_fintype_card]
  simp only [EWX]
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Fintype.card_prod]
  omega

theorem nOutX_le {mb : ℕ} (hm : mb ≤ Y) : nOutX K₁ q Kh r β L nR mb ≤ 100 * Y :=
  (Fintype.card_subtype_le _).trans (h.card_EWX_le hm)

theorem nInX_le {mb : ℕ} (hm : mb ≤ Y) : nInX K₁ q Kh r β L nR mb ≤ 100 * Y :=
  (Fintype.card_subtype_le _).trans (h.card_EWX_le hm)

theorem nWTX_le : nWTX K₁ q Kh r β ≤ 45 * Y := by
  have := h.KW_le; have := h.hK; have := h.hq; have := h.hr; have := h.hY
  show Fintype.card ((MixW K₁ 0 ⊕ Fin 1) ⊕ SWX K₁ (CoefW.KW q Kh r β) q r) ≤ 45 * Y
  rw [Fintype.card_sum, Fintype.card_sum]
  simp only [MixW, Fintype.card_sum, Fintype.card_fin]
  omega

theorem card_TWrX_le : Fintype.card (TWrX K₁ q Kh r β) ≤ 50 * Y := by
  have := h.nWTX_le; have := h.hK
  rw [← Nat.card_eq_fintype_card]
  simp only [TWrX]
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  show K₁ + nWTX K₁ q Kh r β ≤ 50 * Y
  omega

/-! ### The port tests -/

theorem ptT_le : LX.lptG (nWTX K₁ q Kh r β) K₁ ≤ 2300 * Y := by
  have := h.nWTX_le; have := h.hK; have := h.hY
  show 2 + 46 * (nWTX K₁ q Kh r β + K₁ + 3) ≤ 2300 * Y
  omega

theorem ptOut_le {mb : ℕ} (hm : mb ≤ Y) :
    LX.lptG (nOutX K₁ q Kh r β L nR mb) 0 ≤ 4800 * Y := by
  have := h.nOutX_le hm; have := h.hY
  show 2 + 46 * (nOutX K₁ q Kh r β L nR mb + 0 + 3) ≤ 4800 * Y
  omega

theorem ptIn_le {mb : ℕ} (hm : mb ≤ Y) :
    LX.lptG (nInX K₁ q Kh r β L nR mb) K₁ ≤ 4800 * Y := by
  have := h.nInX_le hm; have := h.hK; have := h.hY
  show 2 + 46 * (nInX K₁ q Kh r β L nR mb + K₁ + 3) ≤ 4800 * Y
  omega

/-! ### The pools -/

theorem card_PSubWA_le : Fintype.card (PSubWA q) ≤ 60 * Y := by
  have e : Fintype.card (PSubWA q) = 2 * q + (2 * (sWd q - q) + sG q) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [e]
  have := h.sG_le; have := h.hq; have := h.hY
  have : sWd q - q = 3 := by show q + 3 - q = 3; omega
  omega

theorem card_LXorA_le : Fintype.card (LHh.LXorA (ppW K₁ q Kh r β)) ≤ 140 * Y := by
  rw [show Fintype.card (LHh.LXorA (ppW K₁ q Kh r β)) = (Kh + q) * 1 + ((Kh + q) * (3 - 1) +
    LHh.lXG (ppW K₁ q Kh r β)) by
      simp only [LHh.LXorA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]]
  have := h.lXG_le; have := h.hq; have := h.hKh
  omega

theorem card_GPA_le : Fintype.card (GPA q r) ≤ 1400 * Y := by
  have e : Fintype.card (GPA q r) = (9 * r + 11) + ((2 * r + 4) + (2 * (r + 4 - (r + 2)) +
      (gPh r + (1 * (crWd q r - (2 * q + 2 * r + 5)) + gCr q r)))) := by
    simp only [GPA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [e]
  have := h.gPh_le; have := h.gCr_le; have := h.hq; have := h.hr; have := h.hY
  have : crWd q r - (2 * q + 2 * r + 5) = 2 := by show 2 * q + 2 * r + 7 - _ = 2; omega
  omega

theorem card_RPA_le : Fintype.card (RPA q r) ≤ 220 * Y := by
  have e : Fintype.card (RPA q r) = ((1 * (q + (r + 2) + 1 + 2 - (q + (r + 2) + 1)) + gNι q r) +
      (((1 * ((r + 2) + 1 + 2 - ((r + 2) + 1)) + gNυ r) + 1))) := by
    simp only [RPA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  rw [e]
  have := h.gNι_le; have := h.gNυ_le; have := h.hY
  omega

theorem card_PrepA_le : Fintype.card (PrepA K₁ q Kh r β) ≤ 1850 * Y := by
  have e : Fintype.card (PrepA K₁ q Kh r β) = Fintype.card (GPA q r) +
      (Fintype.card (RPA q r) + (Fintype.card (LHh.LXorA (ppW K₁ q Kh r β)) +
        Fintype.card (PSubWA q))) := by
    simp only [PrepA, Fintype.card_sum]
  rw [e]
  have := h.card_GPA_le; have := h.card_RPA_le; have := h.card_LXorA_le; have := h.card_PSubWA_le
  omega

theorem card_LPMixA_eq (mX mY ℓ : ℕ) :
    Fintype.card (LX.LPMixA (ppW K₁ q Kh r β) mX mY ℓ) = 1 * (mX + mY + 1 + K₁) +
      (1 * (mX + mY + K₁ + 4 - (mX + mY + 1 + K₁)) + LX.lpMixG (ppW K₁ q Kh r β) mX mY ℓ) := by
  simp only [LX.LPMixA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem card_LPMixA_st :
    Fintype.card (LX.LPMixA (ppW K₁ q Kh r β) K₁ K₁ (Nat.clog 2 (L + 1))) ≤ 710 * Y := by
  rw [h.card_LPMixA_eq]
  have := h.lpMixG_st; have := h.hK; have := h.hY
  omega

theorem card_LPMixA_tm : Fintype.card (LX.LPMixA (ppW K₁ q Kh r β) K₁ 0 (tLX K₁)) ≤ 2410 * Y := by
  rw [h.card_LPMixA_eq]
  have := h.lpMixG_tm; have := h.hK; have := h.hY
  omega

theorem card_LBsA_le : Fintype.card (LX.LBsA K₁) ≤ 70 * Y := by
  rw [show Fintype.card (LX.LBsA K₁) = 2 * K₁ + (2 * (K₁ + 2 - K₁) + LX.lbsG K₁) by
    simp only [LX.LBsA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]]
  have := h.lbsG_le; have := h.hK; have := h.hY
  omega

theorem card_LPDecA_le : Fintype.card (LX.LPDecA (ppW K₁ q Kh r β)) ≤ 70 * Y := by
  rw [show Fintype.card (LX.LPDecA (ppW K₁ q Kh r β)) = 2 * K₁ + (2 * (K₁ + 2 - K₁) +
    LX.lpDecG (ppW K₁ q Kh r β)) by
      simp only [LX.LPDecA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]]
  have := h.lpDecG_le; have := h.hK; have := h.hY
  omega

theorem card_DtA_le {mb : ℕ} (hm : mb ≤ Y) :
    Fintype.card (LX.LDtA (estar L) mb) ≤ 720 * Y := by
  rw [show Fintype.card (LX.LDtA (estar L) mb) = 1 * (estar L + mb + 1) +
    (1 * (estar L + mb + 4 - (estar L + mb + 1)) + LX.ldtG (estar L) mb) by
      simp only [LX.LDtA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]]
  have := h.dtG_le hm; have := h.he; have := h.hY
  omega

theorem card_PtT_le : Fintype.card (LX.LPtA (nWTX K₁ q Kh r β) K₁) ≤ 2310 * Y := by
  have e : Fintype.card (LX.LPtA (nWTX K₁ q Kh r β) K₁) =
      1 * (nWTX K₁ q Kh r β + K₁ + 3 - (nWTX K₁ q Kh r β + K₁)) +
        (LX.lptG (nWTX K₁ q Kh r β) K₁ + 1) := by
    simp only [LX.LPtA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  rw [e]
  have := h.ptT_le; have := h.hY
  omega

theorem card_PtOut_le {mb : ℕ} (hm : mb ≤ Y) :
    Fintype.card (LX.LPtA (nOutX K₁ q Kh r β L nR mb) 0) ≤ 4810 * Y := by
  have e : Fintype.card (LX.LPtA (nOutX K₁ q Kh r β L nR mb) 0) =
      1 * (nOutX K₁ q Kh r β L nR mb + 0 + 3 - (nOutX K₁ q Kh r β L nR mb + 0)) +
        (LX.lptG (nOutX K₁ q Kh r β L nR mb) 0 + 1) := by
    simp only [LX.LPtA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  rw [e]
  have := h.ptOut_le hm; have := h.hY
  omega

theorem card_PtIn_le {mb : ℕ} (hm : mb ≤ Y) :
    Fintype.card (LX.LPtA (nInX K₁ q Kh r β L nR mb) K₁) ≤ 4810 * Y := by
  have e : Fintype.card (LX.LPtA (nInX K₁ q Kh r β L nR mb) K₁) =
      1 * (nInX K₁ q Kh r β L nR mb + K₁ + 3 - (nInX K₁ q Kh r β L nR mb + K₁)) +
        (LX.lptG (nInX K₁ q Kh r β L nR mb) K₁ + 1) := by
    simp only [LX.LPtA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  rw [e]
  have := h.ptIn_le hm; have := h.hY
  omega

theorem card_AtP_le : Fintype.card (AtP r) ≤ 60 * Y := by
  have e : Fintype.card (AtP r) = (nW r + 1) + ((2 * r + 4) + gAt r) := by
    simp only [AtP, AtA, Fintype.card_sum, Fintype.card_fin]
  rw [e]
  have := h.gAt_le; have := h.hr; have := h.hY
  show (10 * r + 13 + 1) + ((2 * r + 4) + gAt r) ≤ 60 * Y
  omega

theorem card_GvP_le : Fintype.card (GvP K₁ r) ≤ 1120 * Y := by
  have e : Fintype.card (GvP K₁ r) = (nW r + 1) + ((1 * (K₁ + 1) + (1 * (K₁ + 4 - (K₁ + 1)) +
      gGv K₁ r)) + ((2 * r + 4) + (1 * (K₁ + r + 4 - K₁) + gGv K₁ r))) := by
    simp only [GvP, GvA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [e]
  clear e
  have := h.gGv_le; have := h.hr; have := h.hK; have := h.hY
  have hn : nW r = 10 * r + 13 := rfl
  generalize gGv K₁ r = g at *
  omega

/-- **The reference of the grid transforms**: `O(e_* + r)` wires. -/
theorem card_QA_le : Fintype.card (QA r L) ≤ 40 * Y := by
  have e : Fintype.card (QA r L) = (GradG.gW (estar L) + (2 * r + 4)) + nW r := by
    simp only [QA, Fintype.card_sum, Fintype.card_fin]
  rw [e]
  have := h.he; have := h.hr; have := h.hY
  show (9 * estar L + 1 + (2 * r + 4)) + (10 * r + 13) ≤ 40 * Y
  omega

theorem card_TPoolX_le : Fintype.card (TPoolX K₁ q Kh r β) ≤ 7900 * Y := by
  have e : Fintype.card (TPoolX K₁ q Kh r β) = Fintype.card (PrepA K₁ q Kh r β) +
      (Fintype.card (LX.LPMixA (ppW K₁ q Kh r β) K₁ 0 (tLX K₁)) + (Fintype.card (LX.LBsA K₁) +
        (Fintype.card (LX.LPtA (nWTX K₁ q Kh r β) K₁) +
          (Fintype.card (AtP r) + Fintype.card (GvP K₁ r))))) := by
    rw [← Nat.card_eq_fintype_card]
    simp only [TPoolX]
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_sum]
  rw [e]
  have := h.card_PrepA_le; have := h.card_LPMixA_tm; have := h.card_LBsA_le
  have := h.card_PtT_le; have := h.card_AtP_le; have := h.card_GvP_le
  omega

theorem card_StPoolX_le : Fintype.card (StPoolX K₁ q Kh r β L nR K₁) ≤ 13100 * Y := by
  have e : Fintype.card (StPoolX K₁ q Kh r β L nR K₁) =
      Fintype.card (LX.LDtA (estar L) K₁) + (Fintype.card (PrepA K₁ q Kh r β) +
        (Fintype.card (LX.LPMixA (ppW K₁ q Kh r β) K₁ K₁ (Nat.clog 2 (L + 1))) +
          (Fintype.card (LX.LPDecA (ppW K₁ q Kh r β)) + (Fintype.card (LX.LBsA K₁) +
            (Fintype.card (LX.LPtA (nOutX K₁ q Kh r β L nR K₁) 0) +
              Fintype.card (LX.LPtA (nInX K₁ q Kh r β L nR K₁) K₁)))))) := by
    rw [← Nat.card_eq_fintype_card]
    simp only [StPoolX]
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_sum]
  rw [e]
  have := h.card_DtA_le h.hK; have := h.card_PrepA_le; have := h.card_LPMixA_st
  have := h.card_LPDecA_le; have := h.card_LBsA_le; have := h.card_PtOut_le h.hK
  have := h.card_PtIn_le h.hK
  omega

/-! ### The gates -/

theorem prepGW_le : prepGW K₁ q Kh r β ≤ 670000 * Y := by
  have := h.sG_le; have := h.gCr_le; have := h.gPh_le; have := h.gNι_le; have := h.gNυ_le
  have := h.lXG_le; have := h.hq; have := h.hr; have := h.hKh; have := h.hY
  unfold prepGW subBW udB crB phB reflB hhB rndB
  omega

theorem lmixB_st : LX.lmixB (ppW K₁ q Kh r β) K₁ K₁ (Nat.clog 2 (L + 1)) ≤ 107000 * Y := by
  have := h.lpMixG_st; have := h.hK; have := h.hY
  show 19 * (8 * LX.lpMixG (ppW K₁ q Kh r β) K₁ K₁ (Nat.clog 2 (L + 1)) +
    5 * (1 * (K₁ + K₁ + 1 + K₁))) ≤ 107000 * Y
  omega

theorem lmixB_tm : LX.lmixB (ppW K₁ q Kh r β) K₁ 0 (tLX K₁) ≤ 370000 * Y := by
  have := h.lpMixG_tm; have := h.hK; have := h.hY
  show 19 * (8 * LX.lpMixG (ppW K₁ q Kh r β) K₁ 0 (tLX K₁) + 5 * (1 * (K₁ + 0 + 1 + K₁))) ≤
    370000 * Y
  omega

theorem lbsB_le : LX.lbsB K₁ ≤ 9700 * Y := by
  have := h.lbsG_le; have := h.hK
  show 19 * (8 * LX.lbsG K₁ + 5 * (2 * K₁)) ≤ 9700 * Y
  omega

theorem ldecB_le : LX.ldecB (ppW K₁ q Kh r β) ≤ 9700 * Y := by
  have := h.lpDecG_le; have := h.hK
  show 19 * (8 * LX.lpDecG (ppW K₁ q Kh r β) + 5 * (2 * K₁)) ≤ 9700 * Y
  omega

theorem dtB_le {mb : ℕ} (hm : mb ≤ Y) : LX.ldtB (estar L) mb ≤ 108000 * Y := by
  have := h.dtG_le hm; have := h.he; have := h.hY
  show 19 * (8 * LX.ldtG (estar L) mb + 5 * (1 * (estar L + mb + 1))) ≤ 108000 * Y
  omega

theorem gvRB_le : gvRB K₁ r ≤ 253000 * Y := by
  have := h.gGv_le; have := h.hK; have := h.hr; have := h.hY
  unfold gvRB rndB
  generalize gGv K₁ r = g at *
  omega

theorem atB_le : atB r ≤ 10800 * Y := by
  have := h.gAt_le; have := h.hr; have := h.hY
  unfold atB rndB
  omega

theorem portT_le : LX.lportB (nWTX K₁ q Kh r β) K₁ ≤ 350000 * Y := by
  have := h.ptT_le; have := h.hY
  unfold LX.lportB
  omega

theorem tUnGX_le {d : ℕ} (hd : d ≤ 256) : tUnGX K₁ q Kh r β d ≤ 66000000 * Y := by
  have := h.prepGW_le; have := h.lmixB_tm; have := h.gvRB_le; have := h.atB_le
  have := h.lbsB_le
  have hm : (d - 1) * gvRB K₁ r ≤ 255 * gvRB K₁ r := Nat.mul_le_mul_right _ (by omega)
  unfold tUnGX
  omega

theorem trPB_le : trPB K₁ q Kh r β ≤ 700000 * Y := by
  have := h.portT_le
  unfold trPB
  omega

/-- The unamplified input encoder of a stage with the cores of its transforms. -/
theorem unInBO_le : unInBq K₁ q Kh r β L nR K₁ (qXC L nR) ≤ 1600000 * Y := by
  have := h.qXC_le; have := h.prepGW_le; have := h.lmixB_st; have := h.ldecB_le
  have := h.dtB_le h.hK
  unfold unInBq
  generalize qXC L nR = a1 at *
  generalize prepGW K₁ q Kh r β = a2 at *
  generalize LX.lmixB (ppW K₁ q Kh r β) K₁ K₁ (Nat.clog 2 (L + 1)) = a3 at *
  generalize LX.ldecB (ppW K₁ q Kh r β) = a4 at *
  generalize LX.ldtB (estar L) K₁ = a5 at *
  omega

theorem portsBX_le : portsBX K₁ q Kh r β L nR K₁ ≤ 1460000 * Y := by
  have := h.ptOut_le h.hK; have := h.ptIn_le h.hK; have := h.hY
  unfold portsBX LX.lportB
  omega

/-- **The gates of one stage with the cores of its transforms**, besides its child's. -/
theorem stGOX_le : stGOX K₁ q Kh r β L nR K₁ ≤ 12600000 * Y := by
  have := h.unInBO_le; have := h.portsBX_le; have := h.lbsB_le; have := h.qXC_le
  have := h.ldecB_le
  unfold stGOX stGq
  generalize unInBq K₁ q Kh r β L nR K₁ (qXC L nR) = a1 at *
  generalize portsBX K₁ q Kh r β L nR K₁ = a2 at *
  generalize LX.lbsB K₁ = a3 at *
  generalize qXC L nR = a4 at *
  generalize LX.ldecB (ppW K₁ q Kh r β) = a5 at *
  omega

/-- **The gates of the word circuit of level `J` with the cores of the grid transforms.** -/
theorem gOX_le {d₀ : ℕ} (hd : d₀ ≤ 256) (J : ℕ) :
    gOX K₁ q Kh r β L nR d₀ J ≤ 2 ^ 32 * ((J + 1) * Y) := by
  have := h.tUnGX_le hd; have := h.trPB_le; have hs := h.stGOX_le
  have hp : J * stGOX K₁ q Kh r β L nR K₁ ≤ J * (12600000 * Y) := Nat.mul_le_mul_left _ hs
  unfold gOX
  have e : 2 ^ 32 * ((J + 1) * Y) = 4294967296 * (J * Y) + 4294967296 * Y := by ring
  have e2 : J * (12600000 * Y) = 12600000 * (J * Y) := by ring
  rw [e]; rw [e2] at hp
  omega

/-- **The register wires of level `J`.** -/
theorem wRX_le (J : ℕ) : wRX K₁ q Kh r β L nR J ≤ 100 * ((J + 1) * Y) := by
  have := h.card_TWrX_le; have hc := h.card_EWX_le h.hK
  have hp : J * Fintype.card (EWX K₁ q Kh r β L nR K₁) ≤ J * (100 * Y) :=
    Nat.mul_le_mul_left _ hc
  unfold wRX
  have e : 100 * ((J + 1) * Y) = 100 * (J * Y) + 100 * Y := by ring
  have e2 : J * (100 * Y) = 100 * (J * Y) := by ring
  rw [e]; rw [e2] at hp
  omega

/-- **The pool wires of every level**, with the reference. -/
theorem wPX_le (J : ℕ) : wPX K₁ q Kh r β L nR J ≤ 21100 * Y := by
  have := h.card_TPoolX_le; have := h.card_StPoolX_le; have := h.card_QA_le
  unfold wPX
  omega

end EnvL

/-! ### Logarithms -/

theorem sq_le_two_pow_add (x : ℕ) : x ^ 2 ≤ 2 ^ x + 9 := by
  rcases Nat.lt_or_ge x 4 with hx | hx
  · interval_cases x <;> norm_num
  · have : x ^ 2 ≤ 2 ^ x := by
      induction x, hx using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have e1 : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
        have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        rw [e1, e2]
        nlinarith
    omega

theorem two_pow_clog_le {m : ℕ} (hm : 1 < m) : 2 ^ Nat.clog 2 m ≤ 2 * (m - 1) := by
  have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hm
  have h2 := Nat.clog_pos (b := 2) (by norm_num) hm
  have e : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m).pred := by
    rw [← pow_succ']
    exact congrArg _ (Nat.succ_pred_eq_of_pos h2).symm
  omega

/-- `⌈log₂(L+1)⌉² ≤ 2L + 9`. -/
theorem clog_sq_le {L : ℕ} (hL : 1 ≤ L) : Nat.clog 2 (L + 1) ^ 2 ≤ 2 * L + 9 := by
  have h3 := two_pow_clog_le (m := L + 1) (by omega)
  have := sq_le_two_pow_add (Nat.clog 2 (L + 1))
  omega

theorem clog_le_self (L : ℕ) : Nat.clog 2 (L + 1) ≤ L :=
  Nat.clog_le_of_le_pow (Nat.succ_le_of_lt Nat.lt_two_pow_self)

/-- `e_* ≤ ⌈log₂(L+1)⌉ + 1`. -/
theorem estar_le_clog (L : ℕ) : estar L ≤ Nat.clog 2 (L + 1) + 1 := by
  unfold estar
  apply Nat.clog_le_of_le_pow
  have := Nat.le_pow_clog (show 1 < 2 by norm_num) (L + 1)
  rw [pow_succ]
  omega

/-- `e_*² ≤ 4L + 9`. -/
theorem estar_sq_le {L : ℕ} (hL : 1 ≤ L) : estar L ^ 2 ≤ 4 * L + 9 := by
  have h3 := two_pow_clog_le (m := 2 * L + 1) (by omega)
  have := sq_le_two_pow_add (estar L)
  unfold estar at this ⊢
  omega

/-! ### At the parameters of Theorem A.2 -/

section Top

variable (n p r : ℕ)

/-- `K₁ ≤ n + ⌈log₂(L+1)⌉ + 2`. -/
theorem K₁_sharp : Prm.K₁ n p ≤ n + Nat.clog 2 (Prm.L n p + 1) + 2 := by
  unfold Prm.K₁
  apply Nat.clog_le_of_le_pow
  have h1 := Nat.le_pow_clog (show 1 < 2 by norm_num) (Prm.L n p + 1)
  have e : 2 ^ (n + Nat.clog 2 (Prm.L n p + 1) + 2) =
      4 * (2 ^ Nat.clog 2 (Prm.L n p + 1) * 2 ^ n) := by
    rw [pow_add, pow_add]; ring
  rw [e]
  have h2 : (Prm.L n p + 1) * 2 ^ n ≤ 2 ^ Nat.clog 2 (Prm.L n p + 1) * 2 ^ n :=
    Nat.mul_le_mul_right _ h1
  have h3 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h4 : Prm.L n p ≤ (Prm.L n p + 1) * 2 ^ n := by nlinarith
  have e2 : 2 * (Prm.L n p + 1) * 2 ^ n = 2 * ((Prm.L n p + 1) * 2 ^ n) := by ring
  rw [e2]
  omega

/-- **The scale of the Appendix H gate and qubit bounds**: `(n + 1) L + b + r` with `b = n + p + 1`. -/
abbrev Y0 : ℕ := (n + 1) * Prm.L n p + (n + p + 1) + r

theorem Y0_eq : Y0 n p r = (n + 1) * Prm.L n p + (n + p + 1) + r := rfl

theorem Kh_le_qQ : Prm.Kh n p ≤ Prm.qQ n p :=
  Nat.clog_le_of_le_pow (Nat.succ_le_of_lt Nat.lt_two_pow_self)

/-- **The linear envelope at the parameters of Theorem A.2**, with `Y = 1120 ((n+1) L + b + r)`. -/
theorem envL_top : EnvL (1120 * Y0 n p r) (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r
    (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) := by
  have hK := K₁_sharp n p
  have hL1 := (Prm.ok n p).hL1
  have hD := Prm.D_le' n p
  have hLle : Prm.L n p ≤ (n + 1) * Prm.L n p := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have hcl := clog_le_self (Prm.L n p)
  have hcs := clog_sq_le hL1
  have hes := estar_sq_le hL1
  have hec := estar_le_clog (Prm.L n p)
  have hKp := Kh_pow_le n p
  have hKq := Kh_le_qQ n p
  have hfd : fieldDeg n ≤ n + 1 := by unfold fieldDeg; omega
  have hnL : fieldDeg n * Prm.L n p ≤ (n + 1) * Prm.L n p := Nat.mul_le_mul_right _ hfd
  have hnL' : n * Prm.L n p ≤ (n + 1) * Prm.L n p := Nat.mul_le_mul_right _ (Nat.le_succ n)
  have hKl : Prm.K₁ n p * Nat.clog 2 (Prm.L n p + 1) ≤
      n * Prm.L n p + Nat.clog 2 (Prm.L n p + 1) ^ 2 + 2 * Nat.clog 2 (Prm.L n p + 1) :=
    calc Prm.K₁ n p * Nat.clog 2 (Prm.L n p + 1)
        ≤ (n + Nat.clog 2 (Prm.L n p + 1) + 2) * Nat.clog 2 (Prm.L n p + 1) :=
          Nat.mul_le_mul_right _ hK
      _ = n * Nat.clog 2 (Prm.L n p + 1) + Nat.clog 2 (Prm.L n p + 1) ^ 2 +
          2 * Nat.clog 2 (Prm.L n p + 1) := by ring
      _ ≤ n * Prm.L n p + Nat.clog 2 (Prm.L n p + 1) ^ 2 + 2 * Nat.clog 2 (Prm.L n p + 1) := by
          gcongr
  have hqQ : Prm.qQ n p = Prm.K₁ n p + 2 * Prm.D n p + 3 := rfl
  rw [Y0_eq]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, hL1,
    by omega, by omega, by omega, by omega, by omega⟩

theorem KM_lin : OW.KM n p r ≤ 21280 * Y0 n p r := by
  have h := envL_top n p r
  have := h.KW_le; have := h.hK
  show Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) ≤ 21280 * Y0 n p r
  omega

theorem addrW_lin : OW.jW n + 3 + OW.locW n p ≤ 5783 * Y0 n p r := by
  have h := envL_top n p r
  have hJ := Prm.J_le n
  have hs : Nat.size (Prm.J n) ≤ Prm.J n := Nat.size_le.2 Nat.lt_two_pow_self
  have := h.hK; have := h.hq
  have hY : n + p + 1 ≤ Y0 n p r := by rw [Y0_eq]; omega
  show Nat.size (Prm.J n) + 3 + (4 * Prm.K₁ n p + Prm.qQ n p) ≤ 5783 * Y0 n p r
  omega

/-- **The elementary gates of the compiled circuit, Eq. (H.31)**: with the reference prepared once,
`gatesWR ≤ 2^43 (J + 1) ((n + 1) L + b + r) + 5484 r ⌈log₂(L + 1)⌉`, `b = n + p + 1`. -/
theorem gatesWR_lin : gatesWR n p r ≤
    2 ^ 43 * ((Prm.J n + 1) * Y0 n p r) + 5484 * (r * Nat.clog 2 (Prm.L n p + 1)) := by
  have h := envL_top n p r
  have hd : Prm.d₀ n ≤ 256 := le_of_lt (Prm.ok n p).hd0'
  have hg := h.gOX_le hd (Prm.J n)
  have e1 : 2 ^ 32 * ((Prm.J n + 1) * (1120 * Y0 n p r)) =
      4810363371520 * ((Prm.J n + 1) * Y0 n p r) := by ring
  rw [e1] at hg
  have hK := KM_lin n p r; have hA := addrW_lin n p r
  have hec := estar_le_clog (Prm.L n p)
  have hY1 : 1 ≤ Y0 n p r := by rw [Y0_eq]; omega
  have hYJ : Y0 n p r ≤ (Prm.J n + 1) * Y0 n p r := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hr : r ≤ Y0 n p r := by rw [Y0_eq]; omega
  have hcl : Nat.clog 2 (Prm.L n p + 1) ≤ Y0 n p r := by
    have := clog_le_self (Prm.L n p)
    have : Prm.L n p ≤ (n + 1) * Prm.L n p := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    rw [Y0_eq]; omega
  -- the per-query cost
  obtain ⟨P, hP⟩ : ∃ P, 2 * (19 * (3 * OW.KM n p r + (OW.jW n + 3 + OW.locW n p)) + 7 +
      OW.KM n p r) = P := ⟨_, rfl⟩
  have hP1 : P ≤ 2688248 * Y0 n p r := by rw [← hP]; omega
  have hq1 : (26 * Prm.J n + 106) * P ≤ 284954288 * ((Prm.J n + 1) * Y0 n p r) :=
    calc (26 * Prm.J n + 106) * P ≤ (106 * (Prm.J n + 1)) * (2688248 * Y0 n p r) :=
          Nat.mul_le_mul (by omega) hP1
      _ = 284954288 * ((Prm.J n + 1) * Y0 n p r) := by ring
  -- the reference, prepared once
  have he : estar (Prm.L n p) * (2742 * r + 4587) ≤
      2742 * (r * Nat.clog 2 (Prm.L n p + 1)) + 2742 * r + 4587 * Nat.clog 2 (Prm.L n p + 1) +
        4587 :=
    calc estar (Prm.L n p) * (2742 * r + 4587) ≤ (Nat.clog 2 (Prm.L n p + 1) + 1) *
          (2742 * r + 4587) := Nat.mul_le_mul_right _ hec
      _ = _ := by ring
  unfold gatesWR
  rw [hP]
  have e2 : 2 ^ 43 * ((Prm.J n + 1) * Y0 n p r) = 8796093022208 * ((Prm.J n + 1) * Y0 n p r) := by
    norm_num
  rw [e2]
  omega

/-- **The wires of the compiled circuit, Eq. (H.32)**: at most `2^25 (J + 1) ((n + 1) L + b + r)`,
`b = n + p + 1`. -/
theorem qubitsW_lin : qubitsW n p r ≤ 2 ^ 25 * ((Prm.J n + 1) * Y0 n p r) := by
  have h := envL_top n p r
  have hR := h.wRX_le (Prm.J n)
  have hPw := h.wPX_le (Prm.J n)
  have hK := KM_lin n p r; have hA := addrW_lin n p r
  have hY1 : 1 ≤ Y0 n p r := by rw [Y0_eq]; omega
  have hYJ : Y0 n p r ≤ (Prm.J n + 1) * Y0 n p r := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have e1 : 100 * ((Prm.J n + 1) * (1120 * Y0 n p r)) = 112000 * ((Prm.J n + 1) * Y0 n p r) := by
    ring
  rw [e1] at hR
  have e2 : 2 ^ 25 * ((Prm.J n + 1) * Y0 n p r) = 33554432 * ((Prm.J n + 1) * Y0 n p r) := by
    norm_num
  unfold qubitsW
  rw [e2]
  omega

end Top

/-! ### The circuit with the Appendix H gate and qubit bounds -/

section Sharp

variable (n p r : ℕ)

/-- **The refined route at error `2^{-p}` with the Appendix H gate and qubit bounds.** For every `n`,
`p` and every coefficient precision `r ≥ p + 93 + 2 ⌈log₂(16384 (n + p + 1))⌉` there is one
elementary quantum circuit with `26 J + 106 ≤ 4680 n + 106` queries, at most
`2^43 (J + 1)((n + 1) L + b + r) + 5484 r ⌈log₂(L + 1)⌉` elementary gates and at most
`2^25 (J + 1)((n + 1) L + b + r)` qubits (`b = n + p + 1`; the reference of the grid transforms is
prepared once), such that for every input `U_in` within `2^{-800(n+p+1)}` of a unitary `U` the
classical circuit `WireM.oracleCircW n p r U_in` computes `OW.oracleBitWire n p r U_in` at every
address with the stated number of Boolean gates, and the block of the quantum circuit is within
`2^{-p}` of `U` when every query is answered by that oracle, or by running that circuit. -/
theorem refined_wire_sharp (hr : p + 93 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ r) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 43 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) +
        5484 * (r * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤
        2 ^ 25 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) ∧
      Function.Injective inp ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, -, hlk, hg, hq, hinp, -, hU⟩ :=
    refined_wire_compiled_ref n p r
  have he := err_le_eps n p r hr
  have hJ := Prm.J_le n
  refine ⟨W, A, iW, jW, iA, jA, os, sel, inp, hlk, by rw [hlk]; omega,
    hg.trans (gatesWR_lin n p r), hq.trans (qubitsW_lin n p r), hinp, fun U Uin hU' => ?_⟩
  have hA : AddrP.Adm n p Uin := ⟨U, hU'⟩
  have hbit : ∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a :=
    fun a => WireM.oracleCircW_bit a hA
  have e : (fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) =
      fun z => OW.oracleBitWire n p r Uin (sel z) := funext fun z => hbit (sel z)
  refine ⟨hbit, WireM.oracleCircW_gates_le hA, (hU U Uin hU').trans he, ?_⟩
  rw [e]
  exact (hU U Uin hU').trans he

/-- `⌈log₂(16384 m)⌉ ≤ m + 14`. -/
theorem clog_16384_le (m : ℕ) : Nat.clog 2 (16384 * m) ≤ m + 14 := by
  apply Nat.clog_le_of_le_pow
  have := Nat.lt_two_pow_self (n := m)
  rw [pow_add]
  norm_num
  omega

/-- **The precision of the channel theorems is linear in `b`**: `r_ch ≤ 2n + 3p + 127`. -/
theorem rCh_le : rCh n p ≤ 2 * n + 3 * p + 127 := by
  have := clog_16384_le (n + p + 1)
  unfold rCh
  omega

/-- **At the precision of the channel theorems the scale is `O((n + 1) L + b)`.** -/
theorem Y0_ch_le : Y0 n p (rCh n p) ≤ 128 * ((n + 1) * Prm.L n p + (n + p + 1)) := by
  have := rCh_le n p
  rw [Y0_eq]
  omega

end Sharp

section Channel

variable (n p : ℕ)

/-- **The channel guarantees with the Appendix H gate and qubit bounds.** At the precision
`rCh n p = O(b)` the circuit of `refined_wire_sharp` has at most
`2^50 (J + 1)((n + 1) L + b) + 5484 r_ch ⌈log₂(L + 1)⌉` elementary gates and at most
`2^32 (J + 1)((n + 1) L + b)` qubits, `b = n + p + 1` (the Appendix H gate and qubit bounds with `r = O(b)`), and
its three-call circuit `amp3Ops` at most `2^52 (J + 1)((n + 1) L + b) + 16452 r_ch ⌈log₂(L + 1)⌉`
gates and `2^34 (J + 1)((n + 1) L + b)` qubits; with one traversal the channel that discards the
workspace is within diamond norm `2^{-p}` of `ρ ↦ U ρ U†`, with three calls the clean isometry is
within `2^{-p}/2` of `J U` and the joint channel within `2^{-p}`, as in `refined_wire_channel`. -/
theorem refined_wire_sharp_channel :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 50 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
        5484 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
        2 ^ 32 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ∧
      EOps.looks (amp3Ops dW os) = 78 * Prm.J n + 318 ∧
      EOps.looks (amp3Ops dW os) ≤ 3 * (4680 * n + 106) ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 52 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
        16452 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤
        2 ^ 34 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ∧
      (∀ o ∈ amp3Ops dW os, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (∀ a, (WireM.oracleCircW n p (rCh n p) Uin).eval a =
          OW.oracleBitWire n p (rCh n p) Uin a) ∧
        (WireM.oracleCircW n p (rCh n p) Uin).gates.length ≤
          Cch p * ((2 ^ n) ^ 3 * (n + 1) ^ 2) ∧
        (fun z => (WireM.oracleCircW n p (rCh n p) Uin).eval (sel z)) =
          (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWord fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) os))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, dW, hlk, hg, hq, -, hcode, hU⟩ :=
    refined_wire_compiled_ref n p (rCh n p)
  have hgW := gatesWR_lin n p (rCh n p)
  have hqW := qubitsW_lin n p (rCh n p)
  have hY := Y0_ch_le n p
  have hJ := Prm.J_le n
  have hlk3 := looks_amp3Ops dW os
  have hg3 := gates_amp3Ops dW os
  have hw3 := card_ampW dW
  obtain ⟨B, hB⟩ : ∃ B, (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) = B := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, rCh n p * Nat.clog 2 (Prm.L n p + 1) = R := ⟨_, rfl⟩
  have hYB : (Prm.J n + 1) * Y0 n p (rCh n p) ≤ 128 * B := by
    rw [← hB]
    calc (Prm.J n + 1) * Y0 n p (rCh n p) ≤
          (Prm.J n + 1) * (128 * ((n + 1) * Prm.L n p + (n + p + 1))) :=
          Nat.mul_le_mul_left _ hY
      _ = 128 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) := by ring
  rw [hR] at hgW
  have hg1 : EOps.gates os ≤ 2 ^ 50 * B + 5484 * R := by
    have e : 2 ^ 50 * B = 2 ^ 43 * (128 * B) := by ring
    rw [e]
    calc EOps.gates os ≤ 2 ^ 43 * ((Prm.J n + 1) * Y0 n p (rCh n p)) + 5484 * R := hg.trans hgW
      _ ≤ 2 ^ 43 * (128 * B) + 5484 * R := by gcongr
  have hq1 : Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 32 * B := by
    have e : 2 ^ 32 * B = 2 ^ 25 * (128 * B) := by ring
    rw [e]
    calc Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
          2 ^ 25 * ((Prm.J n + 1) * Y0 n p (rCh n p)) := hq.trans hqW
      _ ≤ 2 ^ 25 * (128 * B) := by gcongr
  have hg1' := hg1
  have hq1' := hq1
  rw [← hB, ← hR] at hg1'
  rw [← hB] at hq1'
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, hlk, by rw [hlk]; omega, hg1', hq1',
    by rw [hlk3, hlk]; ring, by rw [hlk3, hlk]; omega, ?_, ?_, mem_amp3Ops dW os,
    fun U Uin hU' => ?_⟩
  · rw [hB, hR]
    have hB1 : 1 ≤ B := by
      rw [← hB]
      exact Nat.mul_pos (Nat.succ_pos _) (by omega)
    have e1 : (2 : ℕ) ^ 52 = 4503599627370496 := by norm_num
    have e2 : (2 : ℕ) ^ 50 = 1125899906842624 := by norm_num
    have e3 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
    rw [e1]
    rw [e2] at hg1
    rw [e3] at hq1
    omega
  · rw [hB]
    have hB1 : 1 ≤ B := by
      rw [← hB]
      exact Nat.mul_pos (Nat.succ_pos _) (by omega)
    have e1 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
    have e3 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
    rw [e1]
    rw [e3] at hq1
    omega
  -- the classical circuit of the same oracle
  have hA : AddrP.Adm n p Uin := ⟨U, hU'⟩
  have hbit : ∀ a, (WireM.oracleCircW n p (rCh n p) Uin).eval a =
      OW.oracleBitWire n p (rCh n p) Uin a := fun a => WireM.oracleCircW_bit a hA
  have hF : (fun z => (WireM.oracleCircW n p (rCh n p) Uin).eval (sel z)) =
      (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) := funext fun z => hbit (sel z)
  refine ⟨hbit, oracleCircW_gates_ch hA, hF, ?_⟩
  -- the clean block in the basis of the data wires
  set G := qWord (W := W) (K := OW.KM n p (rCh n p)) (A := A)
    (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) with hG
  have hcs : ∀ a, (dataSplit dW).symm (a, 0) = (cleanSt (inp a) : St (CW W (OW.KM n p (rCh n p)) A)) :=
    fun a => funext fun x => by rw [dataSplit_symm_zero, hcode]
  have hblk : (cleanJ dW)ᴴ * cleanV dW (EOps.eval G os) =
      Matrix.of fun a a' => EOps.eval G os (cleanSt (inp a)) (cleanSt (inp a')) := by
    rw [cleanJ_mul_cleanV]
    ext a a'
    simp only [Matrix.of_apply, hcs]
  have hB8 : ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval G os) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
    rw [hblk]
    exact (hU U Uin hU').trans (err_le_ch n p (rCh n p) le_rfl)
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  -- one traversal: the channel that discards the workspace
  have hVi : (cleanV dW (EOps.eval G os))ᴴ * cleanV dW (EOps.eval G os) = 1 :=
    cleanV_isometry dW (EOps.eval_mem_unitaryGroup G os)
  have hD := channel_error_le_four_mul (cleanV dW (EOps.eval G os)) hVi 0 U
    (α := (1 / 2 : ℝ) ^ p / 4) (by rw [workspaceKraus_cleanV]; exact hB8.trans (by linarith))
  have e4 : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e4] at hD
  refine ⟨hD, ?_⟩
  -- three calls: the clean isometry
  have hcl0 := amp3_clean dW G os U.2 hB8
  have hs2 : Real.sqrt 2 ≤ 2 := sqrt_two_le_two
  have hcl : ‖cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW os)) -
      cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 := by
    refine hcl0.trans ?_
    calc 2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ p / 8) ≤ 2 * 2 * ((1 / 2 : ℝ) ^ p / 8) := by gcongr
      _ = (1 / 2 : ℝ) ^ p / 2 := by ring
  refine ⟨hcl, ?_⟩
  -- three calls: the joint channel
  have hV := cleanV_isometry (dWA dW) (EOps.eval_mem_unitaryGroup
    (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW os))
  have hJU : (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))ᴴ *
      (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) = 1 := by
    have hUU : (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ *
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using U.2.1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cleanJ (dWA dW))ᴴ,
      cleanJ_isometry (dWA dW), Matrix.one_mul, hUU]
  have h := isometric_channel_error (norm_le_one_of_isometry hV) (norm_le_one_of_isometry hJU) hcl
  have e3 : 2 * ((1 / 2 : ℝ) ^ p / 2) = (1 / 2 : ℝ) ^ p := by ring
  rw [e3] at h
  exact h

end Channel

/-! ### At fixed accuracy -/

section Fixed

variable (n p : ℕ)

theorem one_le_clog : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)

theorem clog_le_succ : Nat.clog 2 (n + 2) ≤ n + 1 :=
  Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := n + 1); omega)

/-- `⌈log₂(J + 1)⌉ ≤ ⌈log₂(n + 2)⌉ + 8`. -/
theorem cJ_le_clog : Prm.cJ n ≤ Nat.clog 2 (n + 2) + 8 := by
  unfold Prm.cJ
  apply Nat.clog_le_of_le_pow
  have h1 := Nat.le_pow_clog (show 1 < 2 by norm_num) (n + 2)
  have hJ := Prm.J_le n
  rw [pow_add]
  norm_num
  omega

/-- **At fixed accuracy the truncation degree is logarithmic**: `L ≤ p + 18 + ⌈log₂(n + 2)⌉`. -/
theorem L_le_clog : Prm.L n p ≤ p + 18 + Nat.clog 2 (n + 2) := by
  have := cJ_le_clog n
  have := Nat.div_le_self (p + 10 + Prm.cJ n) 2
  show (p + 10 + Prm.cJ n) / 2 ≤ _
  omega

/-- `r_ch ≤ 3p + 125 + 2 ⌈log₂(n + 2)⌉`. -/
theorem rCh_le_clog : rCh n p ≤ 3 * p + 125 + 2 * Nat.clog 2 (n + 2) := by
  have h : Nat.clog 2 (16384 * (n + p + 1)) ≤ Nat.clog 2 (n + 2) + p + 14 := by
    apply Nat.clog_le_of_le_pow
    have h1 := Nat.le_pow_clog (show 1 < 2 by norm_num) (n + 2)
    have h2 : p + 1 ≤ 2 ^ p := Nat.lt_two_pow_self
    have h3 : n + p + 1 ≤ (n + 2) * (p + 1) := by nlinarith
    have h4 : (n + 2) * (p + 1) ≤ 2 ^ Nat.clog 2 (n + 2) * 2 ^ p := Nat.mul_le_mul h1 h2
    rw [pow_add, pow_add]
    norm_num
    nlinarith
  unfold rCh
  omega

/-- **The scale at the precision of the channel theorems, at fixed accuracy**:
`(J + 1)((n + 1) L + b) ≤ 3620 (p + 1) (n + 1)² ⌈log₂(n + 2)⌉`. -/
theorem B_fixed : (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) ≤
    3620 * (p + 1) * ((n + 1) ^ 2 * Nat.clog 2 (n + 2)) := by
  have hc := one_le_clog n
  have hL := L_le_clog n p
  have hJ := Prm.J_le n
  obtain ⟨c, hcd⟩ : ∃ c, Nat.clog 2 (n + 2) = c := ⟨_, rfl⟩
  rw [hcd] at hc hL ⊢
  have h1 : (n + 1) * Prm.L n p ≤ (n + 1) * (p + 18 + c) := Nat.mul_le_mul_left _ hL
  have hA : n + 1 ≤ (n + 1) * c := Nat.le_mul_of_pos_right _ hc
  have h2 : (n + 1) * (p + 18 + c) + (n + p + 1) ≤ (2 * p + 20) * ((n + 1) * c) := by
    have e1 : (n + 1) * (p + 18 + c) = (p + 18) * (n + 1) + (n + 1) * c := by ring
    have h4 : (p + 18) * (n + 1) ≤ (p + 18) * ((n + 1) * c) := Nat.mul_le_mul_left _ hA
    have h5 : n + p + 1 ≤ (p + 1) * ((n + 1) * c) :=
      calc n + p + 1 ≤ (p + 1) * (n + 1) := by nlinarith
        _ ≤ (p + 1) * ((n + 1) * c) := Nat.mul_le_mul_left _ hA
    have e2 : (2 * p + 20) * ((n + 1) * c) =
        (p + 18) * ((n + 1) * c) + (n + 1) * c + (p + 1) * ((n + 1) * c) := by ring
    rw [e1, e2]
    omega
  have h3 : Prm.J n + 1 ≤ 181 * (n + 1) := by omega
  have h6 : 181 * (2 * p + 20) ≤ 3620 * (p + 1) := by omega
  calc (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))
      ≤ (181 * (n + 1)) * ((2 * p + 20) * ((n + 1) * c)) := Nat.mul_le_mul h3 (by omega)
    _ = 181 * (2 * p + 20) * ((n + 1) ^ 2 * c) := by ring
    _ ≤ 3620 * (p + 1) * ((n + 1) ^ 2 * c) := Nat.mul_le_mul_right _ h6

/-- **The preparation of the reference at fixed accuracy**:
`r_ch ⌈log₂(L + 1)⌉ ≤ 2413 (p + 1)² (n + 1)² ⌈log₂(n + 2)⌉`. -/
theorem R_fixed : rCh n p * Nat.clog 2 (Prm.L n p + 1) ≤
    2413 * (p + 1) ^ 2 * ((n + 1) ^ 2 * Nat.clog 2 (n + 2)) := by
  have hc := one_le_clog n
  have hcn := clog_le_succ n
  have hL := L_le_clog n p
  have hr := rCh_le_clog n p
  have hl := clog_le_self (Prm.L n p)
  obtain ⟨c, hcd⟩ : ∃ c, Nat.clog 2 (n + 2) = c := ⟨_, rfl⟩
  rw [hcd] at hc hcn hL hr ⊢
  have h1 : rCh n p * Nat.clog 2 (Prm.L n p + 1) ≤ (3 * p + 125 + 2 * c) * (p + 18 + c) :=
    Nat.mul_le_mul hr (hl.trans hL)
  have h2 : (3 * p + 125 + 2 * c) * (p + 18 + c) ≤ 2413 * (p + 1) ^ 2 * (c * c) := by
    have hpc : p ≤ p * c := Nat.le_mul_of_pos_right _ hc
    have k1 : 3 * p + 125 + 2 * c ≤ (3 * p + 127) * c := by
      have e : (3 * p + 127) * c = 3 * (p * c) + 127 * c := by ring
      rw [e]; omega
    have k2 : p + 18 + c ≤ (p + 19) * c := by
      have e : (p + 19) * c = p * c + 19 * c := by ring
      rw [e]; omega
    have k5 : (3 * p + 127) * (p + 19) ≤ 2413 * (p + 1) ^ 2 := by nlinarith
    calc (3 * p + 125 + 2 * c) * (p + 18 + c) ≤ ((3 * p + 127) * c) * ((p + 19) * c) :=
          Nat.mul_le_mul k1 k2
      _ = ((3 * p + 127) * (p + 19)) * (c * c) := by ring
      _ ≤ 2413 * (p + 1) ^ 2 * (c * c) := Nat.mul_le_mul_right _ k5
  have h3 : c * c ≤ (n + 1) ^ 2 * c := by
    have : c ≤ (n + 1) ^ 2 := hcn.trans (by nlinarith)
    exact Nat.mul_le_mul_right _ this
  calc rCh n p * Nat.clog 2 (Prm.L n p + 1) ≤ 2413 * (p + 1) ^ 2 * (c * c) := h1.trans h2
    _ ≤ 2413 * (p + 1) ^ 2 * ((n + 1) ^ 2 * c) := Nat.mul_le_mul_left _ h3

/-- **Eq. (H.31) at fixed accuracy**: `O_p(n² log(n+1))` elementary gates at the precision of the
channel theorems. -/
theorem gatesWR_fixed : gatesWR n p (rCh n p) ≤
    2 ^ 62 * (p + 1) ^ 2 * ((n + 1) ^ 2 * Nat.clog 2 (n + 2)) := by
  have hg := gatesWR_lin n p (rCh n p)
  have hY := Y0_ch_le n p
  have hB := B_fixed n p
  have hR := R_fixed n p
  obtain ⟨M, hM⟩ : ∃ M, (n + 1) ^ 2 * Nat.clog 2 (n + 2) = M := ⟨_, rfl⟩
  rw [hM] at hB hR ⊢
  have h1 : (Prm.J n + 1) * Y0 n p (rCh n p) ≤ 128 * (3620 * (p + 1) * M) :=
    calc (Prm.J n + 1) * Y0 n p (rCh n p) ≤
          (Prm.J n + 1) * (128 * ((n + 1) * Prm.L n p + (n + p + 1))) := Nat.mul_le_mul_left _ hY
      _ = 128 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) := by ring
      _ ≤ 128 * (3620 * (p + 1) * M) := Nat.mul_le_mul_left _ hB
  have hp : (p + 1) * M ≤ (p + 1) ^ 2 * M := Nat.mul_le_mul_right _ (by nlinarith)
  have h2 : 2 ^ 43 * ((Prm.J n + 1) * Y0 n p (rCh n p)) ≤
      2 ^ 43 * (128 * (3620 * (p + 1) * M)) := Nat.mul_le_mul_left _ h1
  have e1 : 2 ^ 43 * (128 * (3620 * (p + 1) * M)) = 4075757662770298880 * ((p + 1) * M) := by
    ring
  have h3 : 5484 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ≤ 5484 * (2413 * (p + 1) ^ 2 * M) :=
    Nat.mul_le_mul_left _ hR
  have e2 : 5484 * (2413 * (p + 1) ^ 2 * M) = 13232892 * ((p + 1) ^ 2 * M) := by ring
  have e3 : 2 ^ 62 * (p + 1) ^ 2 * M = 4611686018427387904 * ((p + 1) ^ 2 * M) := by ring
  rw [e1] at h2
  rw [e2] at h3
  rw [e3]
  obtain ⟨X, hX⟩ : ∃ X, 2 ^ 43 * ((Prm.J n + 1) * Y0 n p (rCh n p)) = X := ⟨_, rfl⟩
  rw [hX] at hg h2
  omega

/-- **Eq. (H.32) at fixed accuracy**: `O_p(n² log(n+1))` qubits at the precision of the channel
theorems. -/
theorem qubitsW_fixed : qubitsW n p (rCh n p) ≤
    2 ^ 44 * (p + 1) * ((n + 1) ^ 2 * Nat.clog 2 (n + 2)) := by
  have hq := qubitsW_lin n p (rCh n p)
  have hY := Y0_ch_le n p
  have hB := B_fixed n p
  obtain ⟨M, hM⟩ : ∃ M, (n + 1) ^ 2 * Nat.clog 2 (n + 2) = M := ⟨_, rfl⟩
  rw [hM] at hB ⊢
  have h1 : (Prm.J n + 1) * Y0 n p (rCh n p) ≤ 128 * (3620 * (p + 1) * M) :=
    calc (Prm.J n + 1) * Y0 n p (rCh n p) ≤
          (Prm.J n + 1) * (128 * ((n + 1) * Prm.L n p + (n + p + 1))) := Nat.mul_le_mul_left _ hY
      _ = 128 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) := by ring
      _ ≤ 128 * (3620 * (p + 1) * M) := Nat.mul_le_mul_left _ hB
  calc qubitsW n p (rCh n p) ≤ 2 ^ 25 * ((Prm.J n + 1) * Y0 n p (rCh n p)) := hq
    _ ≤ 2 ^ 25 * (128 * (3620 * (p + 1) * M)) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ 44 * (p + 1) * M := by
        have e : 2 ^ 25 * (128 * (3620 * (p + 1) * M)) = (2 ^ 32 * 3620) * ((p + 1) * M) := by ring
        have e' : 2 ^ 44 * (p + 1) * M = 2 ^ 44 * ((p + 1) * M) := by ring
        rw [e, e']
        exact Nat.mul_le_mul_right _ (by norm_num)

/-- **The counts of `refined_wire_sharp_channel` at fixed accuracy**: for each `p`, the circuit and
its three-call circuit have `O_p(n² log(n+1))` elementary gates and qubits. -/
theorem sharp_channel_fixed :
    2 ^ 50 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
        5484 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ≤
      2 ^ 62 * (p + 1) ^ 2 * ((n + 1) ^ 2 * Nat.clog 2 (n + 2)) ∧
    2 ^ 32 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ≤
      2 ^ 44 * (p + 1) * ((n + 1) ^ 2 * Nat.clog 2 (n + 2)) ∧
    2 ^ 52 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
        16452 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ≤
      2 ^ 64 * (p + 1) ^ 2 * ((n + 1) ^ 2 * Nat.clog 2 (n + 2)) ∧
    2 ^ 34 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ≤
      2 ^ 46 * (p + 1) * ((n + 1) ^ 2 * Nat.clog 2 (n + 2)) := by
  have hB := B_fixed n p
  have hR := R_fixed n p
  obtain ⟨M, hM⟩ : ∃ M, (n + 1) ^ 2 * Nat.clog 2 (n + 2) = M := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B, (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) = B := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, rCh n p * Nat.clog 2 (Prm.L n p + 1) = R := ⟨_, rfl⟩
  rw [hM] at hB hR ⊢
  rw [hBd] at hB ⊢
  rw [hRd] at hR ⊢
  obtain ⟨Q, hQ⟩ : ∃ Q, (p + 1) * M = Q := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q2, (p + 1) ^ 2 * M = Q2 := ⟨_, rfl⟩
  have hQQ : Q ≤ Q2 := by
    rw [← hQ, ← hQ2]; exact Nat.mul_le_mul_right _ (by nlinarith)
  have hB' : B ≤ 3620 * Q := by rw [← hQ]; linarith
  have hR' : R ≤ 2413 * Q2 := by rw [← hQ2]; linarith
  have e1 : 2 ^ 62 * (p + 1) ^ 2 * M = 2 ^ 62 * Q2 := by rw [← hQ2]; ring
  have e2 : 2 ^ 44 * (p + 1) * M = 2 ^ 44 * Q := by rw [← hQ]; ring
  have e3 : 2 ^ 64 * (p + 1) ^ 2 * M = 2 ^ 64 * Q2 := by rw [← hQ2]; ring
  have e4 : 2 ^ 46 * (p + 1) * M = 2 ^ 46 * Q := by rw [← hQ]; ring
  rw [e1, e2, e3, e4]
  norm_num
  refine ⟨by omega, by omega, by omega, by omega⟩

end Fixed

end RS

end Refined

end LinearQuerySynthesis
