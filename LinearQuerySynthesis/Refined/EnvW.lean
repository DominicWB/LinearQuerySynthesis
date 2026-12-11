/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.FinW

/-!
# Polynomial envelopes for the counts of the elementary circuit

`EnvP X K₁ q Kh r β L nR`: every length parameter is at most `X`, `X ≥ 64` and `L ≥ 1`. Under it every
size of the elementary circuit is at most a constant times a power of `X`: the work wires of a
compiled let-program `2 + 6 W² s` with `W, s = O(X)` are `O(X³)`, those of the mask flip `O(X⁴)`, the
wires of a stage `O(X²)`, and so on.

* `EnvP.stGX_le`: the gates of one stage, besides its child's, are at most `8400000 X⁴`;
  `EnvP.gCX_le`: the gates of the word circuit of level `J ≤ X` are at most `2^31 X⁵ - 2^20 X²`;
* `EnvP.wRX_le`, `EnvP.wPX_le`: its register wires are at most `5 X³`, its pool wires `4500 X⁵`.
* At the parameters of Theorem A.2, with `X = V = 16384 (n + p + 1) + r` (`envP_top`):
  **`gatesW_le`**: at most `2^31 V⁵` elementary gates; **`qubitsW_le`**: at most `2^13 V⁵` qubits;
  **`refined_wire_final_poly`**: `refined_wire_final` with these envelopes.

These envelopes are crude: they are much larger than the Appendix H gate and qubit bounds.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

/-- **The envelope hypotheses**: every length parameter is at most `X`, `X ≥ 64` and `L ≥ 1`. -/
structure EnvP (X K₁ q Kh r β L nR : ℕ) : Prop where
  hX : 64 ≤ X
  hK : K₁ ≤ X
  hq : q ≤ X
  hKh : Kh ≤ X
  hr : r ≤ X
  hβ : β ≤ X
  hL : L ≤ X
  hL1 : 1 ≤ L
  he : estar L ≤ X
  hn : nR ≤ X
  hKh2 : 2 ^ Kh ≤ X

/-- The wires of a work block of a compiled program. -/
theorem card_wk (a b c : ℕ) :
    Fintype.card (Fin a ⊕ ((Fin a × Fin b) ⊕ Fin c)) = a + (a * b + c) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

namespace EnvP

variable {X K₁ q Kh r β L nR : ℕ} (h : EnvP X K₁ q Kh r β L nR)
include h

theorem xs (k : ℕ) : 64 * X ^ k ≤ X ^ (k + 1) := by
  rw [pow_succ, mul_comm 64]
  exact Nat.mul_le_mul_left _ h.hX

theorem x12 : 64 * X ≤ X ^ 2 := by simpa using h.xs 1

theorem x23 : 64 * X ^ 2 ≤ X ^ 3 := h.xs 2

theorem x34 : 64 * X ^ 3 ≤ X ^ 4 := h.xs 3

theorem x45 : 64 * X ^ 4 ≤ X ^ 5 := h.xs 4

/-- The powers of `X` for `omega`. -/
theorem pows : 64 ≤ X ∧ 64 * X ≤ X ^ 2 ∧ 64 * X ^ 2 ≤ X ^ 3 ∧ 64 * X ^ 3 ≤ X ^ 4 ∧
    64 * X ^ 4 ≤ X ^ 5 :=
  ⟨h.hX, h.x12, h.x23, h.x34, h.x45⟩

/-! ### The work blocks of the compiled programs -/

theorem sG_le : sG q ≤ 169 * X ^ 3 := by
  have := h.hq; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  calc sG q = 2 + 12 * (q + 3) := rfl
    _ ≤ 169 * X ^ 3 := by omega

theorem gCr_le : gCr q r ≤ 703 * X ^ 3 := by
  have := h.hq; have := h.hr; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  calc gCr q r = 2 + 100 * (2 * q + 2 * r + 7) := rfl
    _ ≤ 703 * X ^ 3 := by omega

theorem gPh_le : gPh r ≤ 169 * X ^ 3 := by
  have := h.hr; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  calc gPh r = 2 + 48 * (r + 4) := rfl
    _ ≤ 169 * X ^ 3 := by omega

theorem gNι_le : gNι q r ≤ 379 * X ^ 3 := by
  have := h.hq; have := h.hr; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  calc gNι q r = 2 + 13 * (q + (r + 2) + 1 + 2) := rfl
    _ ≤ 379 * X ^ 3 := by omega

theorem gNυ_le : gNυ r ≤ 97 * X ^ 3 := by
  have := h.hr; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  calc gNυ r = 2 + 20 * ((r + 2) + 1 + 2) := rfl
    _ ≤ 97 * X ^ 3 := by omega

theorem lXG_le : LHh.lXG (ppW K₁ q Kh r β) ≤ 169 * X ^ 4 := by
  have := h.hq; have := h.hKh2; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  calc LHh.lXG (ppW K₁ q Kh r β) = 5 + 48 * 2 ^ Kh + 78 * q := rfl
    _ ≤ 169 * X ^ 4 := by omega

/-- The digit steps of a stage's mixed exchange. -/
theorem clogL_le : Nat.clog 2 (L + 1) ≤ X :=
  (Nat.clog_le_of_le_pow (Nat.succ_le_of_lt Nat.lt_two_pow_self)).trans h.hL

theorem lpMixG_le {mX mY ℓ : ℕ} (hx : mX ≤ X) (hy : mY ≤ X) (hl : ℓ ≤ X) :
    LX.lpMixG (ppW K₁ q Kh r β) mX mY ℓ ≤ 961 * X ^ 3 := by
  have := h.hK; have := h.hX
  have e1 : mX + mY + K₁ + 4 ≤ 4 * X := by omega
  have e2 : 55 + 42 * ℓ ≤ 43 * X := by omega
  calc LX.lpMixG (ppW K₁ q Kh r β) mX mY ℓ = 2 + (55 + 42 * ℓ) * (mX + mY + K₁ + 4) := rfl
    _ ≤ 2 + (43 * X) * (4 * X) := by gcongr
    _ ≤ 961 * X ^ 3 := by obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows; ring_nf; omega

theorem lpDecG_le : LX.lpDecG (ppW K₁ q Kh r β) ≤ 169 * X ^ 3 := by
  have := h.hK; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  calc LX.lpDecG (ppW K₁ q Kh r β) = 2 + 20 * (K₁ + 2) := rfl
    _ ≤ 169 * X ^ 3 := by omega

theorem lbsG_le : LX.lbsG K₁ ≤ 169 * X ^ 3 := by
  have := h.hK; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  calc LX.lbsG K₁ = 2 + 20 * (K₁ + 2) := rfl
    _ ≤ 169 * X ^ 3 := by omega

theorem dtG_le {mb : ℕ} (hm : mb ≤ X) : LX.ldtG (estar L) mb ≤ 379 * X ^ 3 := by
  have := h.he; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  show 2 + 117 * (estar L + mb + 4) ≤ 379 * X ^ 3
  omega

theorem gGv_le : gGv K₁ r ≤ 217 * X ^ 3 := by
  have := h.hK; have := h.hr; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  calc gGv K₁ r = 2 + 89 * (K₁ + r + 4) := rfl
    _ ≤ 217 * X ^ 3 := by omega

theorem gAt_le : gAt r ≤ 97 * X ^ 2 := by
  have := h.hr; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  calc gAt r = 2 + 4 * (r + 4) := rfl
    _ ≤ 97 * X ^ 2 := by omega

theorem qXB_le : qXB L nR r ≤ 12300 * X ^ 2 := by
  have := h.he; have := h.hr; have := h.hn; have := h.hL; have := h.hX
  calc qXB L nR r = 2 * estar L * (2742 * r + 4587) + 675 * (estar L ^ 2 + 6 * nR * L) +
        618 * (estar L + 2 * nR * L) := rfl
    _ ≤ 2 * X * (2742 * X + 4587) + 675 * (X ^ 2 + 6 * X * X) + 618 * (X + 2 * X * X) := by
        gcongr
    _ ≤ 12300 * X ^ 2 := by obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows; ring_nf; omega

/-! ### The wires of a stage and of the terminal -/

theorem bgridBits_le : bgridBits L nR ≤ 3 * X ^ 2 := by
  have hs := GridQ.sum_fin_eu_lt L h.hL1
  have := h.he; have := h.hn; have := h.hL; have := h.hX
  have hs' : ∑ u : Fin L, eu L (u + 1) ≤ 2 * X := by omega
  calc bgridBits L nR = estar L + nR * ∑ u : Fin L, eu L (u + 1) := rfl
    _ ≤ X + X * (2 * X) := by gcongr
    _ ≤ 3 * X ^ 2 := by obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows; ring_nf; omega

theorem KW_le : CoefW.KW q Kh r β ≤ 9 * X := by
  have := h.hq; have := h.hKh; have := h.hr; have := h.hβ; have := h.hX
  show (q + 1) + ((q + 1) + β) + (Kh + (((r + 1) + 1) + (((r + 1) + 1) + (((r + 1) + 1) +
    ((r + 1) + 1))))) ≤ 9 * X
  omega

theorem card_SWX_le : Fintype.card (SWX K₁ (CoefW.KW q Kh r β) q r) ≤ 14 * X := by
  have := h.KW_le; have := h.hK; have := h.hq; have := h.hr; have := h.hX
  simp only [SWX, FWW, Fintype.card_sum, Fintype.card_fin]
  omega

theorem card_EWX_le {mb : ℕ} (hm : mb ≤ X) :
    Fintype.card (EWX K₁ q Kh r β L nR mb) ≤ 4 * X ^ 2 := by
  have := h.KW_le; have := h.hK; have := h.he; have := h.hq; have := h.hr
  obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  have hsig : ∑ u : Fin L, nR * eu L (↑u + 1) ≤ 2 * X ^ 2 := by
    rw [← Finset.mul_sum]
    have := GridQ.sum_fin_eu_lt L h.hL1; have := h.hL
    calc nR * ∑ u : Fin L, eu L (↑u + 1) ≤ X * (2 * X) := Nat.mul_le_mul h.hn (by omega)
      _ = 2 * X ^ 2 := by ring
  rw [← Nat.card_eq_fintype_card]
  simp only [EWX]
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Fintype.card_prod]
  omega

theorem nOutX_le {mb : ℕ} (hm : mb ≤ X) : nOutX K₁ q Kh r β L nR mb ≤ 4 * X ^ 2 :=
  (Fintype.card_subtype_le _).trans (h.card_EWX_le hm)

theorem nInX_le {mb : ℕ} (hm : mb ≤ X) : nInX K₁ q Kh r β L nR mb ≤ 4 * X ^ 2 :=
  (Fintype.card_subtype_le _).trans (h.card_EWX_le hm)

theorem clog_le {m : ℕ} (hm : m ≤ 4 * X ^ 2) : Nat.clog 2 (m + 1) ≤ X + 5 := by
  apply Nat.clog_le_of_le_pow
  have h1 := GateX.pow_le_two_pow 2 X
  have e : Nat.factorial 2 * 2 ^ 2 = 8 := by norm_num [Nat.factorial]
  rw [e] at h1
  have h2 : 4 * X ^ 2 + 1 ≤ 4 * (X + 1) ^ 2 := by
    have : (X + 1) ^ 2 = X ^ 2 + 2 * X + 1 := by ring
    omega
  calc m + 1 ≤ 32 * 2 ^ X := by omega
    _ = 2 ^ (X + 5) := by rw [pow_add]; ring

theorem wdOutX_le {mb : ℕ} (hm : mb ≤ X) : wdOutX K₁ q Kh r β L nR mb ≤ 2 * X := by
  have := h.clog_le (h.nOutX_le hm); have := h.hX
  show Nat.clog 2 (nOutX K₁ q Kh r β L nR mb + 1) + 2 ≤ 2 * X
  omega

theorem wdInX_le {mb : ℕ} (hm : mb ≤ X) : wdInX K₁ q Kh r β L nR mb ≤ 3 * X := by
  have := h.clog_le (h.nInX_le hm); have := h.hX; have := h.hK
  show Nat.clog 2 (nInX K₁ q Kh r β L nR mb + 1) + K₁ + 2 ≤ 3 * X
  omega

theorem nWTX_le : nWTX K₁ q Kh r β ≤ 16 * X := by
  have := h.card_SWX_le; have := h.hK; have := h.hX; have := h.KW_le; have := h.hq
  have := h.hr
  show Fintype.card ((MixW K₁ 0 ⊕ Fin 1) ⊕ SWX K₁ (CoefW.KW q Kh r β) q r) ≤ 16 * X
  rw [Fintype.card_sum, Fintype.card_sum]
  simp only [MixW, Fintype.card_sum, Fintype.card_fin]
  omega

theorem card_TWrX_le : Fintype.card (TWrX K₁ q Kh r β) ≤ 17 * X := by
  have := h.nWTX_le; have := h.hK
  rw [← Nat.card_eq_fintype_card]
  simp only [TWrX]
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  show K₁ + nWTX K₁ q Kh r β ≤ 17 * X
  omega

theorem wdTX_le : wdTX K₁ q Kh r β ≤ 3 * X := by
  have h1 := h.nWTX_le; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  have := h.clog_le (m := nWTX K₁ q Kh r β) (by omega); have := h.hK
  show Nat.clog 2 (nWTX K₁ q Kh r β + 1) + K₁ + 2 ≤ 3 * X
  omega

/-! ### The port tests -/

theorem ptT_le : LX.lptG (nWTX K₁ q Kh r β) K₁ ≤ 2809 * X ^ 3 := by
  have := h.nWTX_le; have := h.hK; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  show 2 + 46 * (nWTX K₁ q Kh r β + K₁ + 3) ≤ 2809 * X ^ 3
  omega

theorem ptOut_le {mb : ℕ} (hm : mb ≤ X) :
    LX.lptG (nOutX K₁ q Kh r β L nR mb) 0 ≤ 313 * X ^ 4 := by
  have := h.nOutX_le hm; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  show 2 + 46 * (nOutX K₁ q Kh r β L nR mb + 0 + 3) ≤ 313 * X ^ 4
  omega

theorem ptIn_le {mb : ℕ} (hm : mb ≤ X) :
    LX.lptG (nInX K₁ q Kh r β L nR mb) K₁ ≤ 703 * X ^ 4 := by
  have := h.nInX_le hm; have := h.hK; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  show 2 + 46 * (nInX K₁ q Kh r β L nR mb + K₁ + 3) ≤ 703 * X ^ 4
  omega

/-! ### The pools -/

theorem card_PSubWA_le : Fintype.card (PSubWA q) ≤ 170 * X ^ 3 := by
  have e : Fintype.card (PSubWA q) = 2 * q + (2 * (sWd q - q) + sG q) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [e]
  have := h.sG_le; have := h.hq; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  have : sWd q - q = 3 := by show q + 3 - q = 3; omega
  omega

theorem card_LXorA_le : Fintype.card (LHh.LXorA (ppW K₁ q Kh r β)) ≤ 170 * X ^ 4 := by
  rw [show Fintype.card (LHh.LXorA (ppW K₁ q Kh r β)) = (Kh + q) * 1 + ((Kh + q) * (3 - 1) +
    LHh.lXG (ppW K₁ q Kh r β)) by
      simp only [LHh.LXorA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]]
  have := h.lXG_le; have := h.hq; have := h.hKh; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  omega

theorem card_GPA_le : Fintype.card (GPA q r) ≤ 873 * X ^ 3 := by
  have e : Fintype.card (GPA q r) = (9 * r + 11) + ((2 * r + 4) + (2 * (r + 4 - (r + 2)) +
      (gPh r + (1 * (crWd q r - (2 * q + 2 * r + 5)) + gCr q r)))) := by
    simp only [GPA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [e]
  have := h.gPh_le; have := h.gCr_le; have := h.hq; have := h.hr; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  have : crWd q r - (2 * q + 2 * r + 5) = 2 := by show 2 * q + 2 * r + 7 - _ = 2; omega
  omega

theorem card_RPA_le : Fintype.card (RPA q r) ≤ 477 * X ^ 3 := by
  have e : Fintype.card (RPA q r) = ((1 * (q + (r + 2) + 1 + 2 - (q + (r + 2) + 1)) + gNι q r) +
      (((1 * ((r + 2) + 1 + 2 - ((r + 2) + 1)) + gNυ r) + 1))) := by
    simp only [RPA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  rw [e]
  have := h.gNι_le; have := h.gNυ_le; have := h.hq; have := h.hr; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  omega

theorem card_PrepA_le : Fintype.card (PrepA K₁ q Kh r β) ≤ 1690 * X ^ 4 := by
  have e : Fintype.card (PrepA K₁ q Kh r β) = Fintype.card (GPA q r) +
      (Fintype.card (RPA q r) + (Fintype.card (LHh.LXorA (ppW K₁ q Kh r β)) +
        Fintype.card (PSubWA q))) := by
    simp only [PrepA, Fintype.card_sum]
  rw [e]
  have := h.card_GPA_le; have := h.card_RPA_le; have := h.card_LXorA_le; have := h.card_PSubWA_le
  obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  omega

theorem card_LPMixA_le {mX mY ℓ : ℕ} (hx : mX ≤ X) (hy : mY ≤ X) (hl : ℓ ≤ X) :
    Fintype.card (LX.LPMixA (ppW K₁ q Kh r β) mX mY ℓ) ≤ 962 * X ^ 3 := by
  rw [show Fintype.card (LX.LPMixA (ppW K₁ q Kh r β) mX mY ℓ) = 1 * (mX + mY + 1 + K₁) +
      (1 * (mX + mY + K₁ + 4 - (mX + mY + 1 + K₁)) + LX.lpMixG (ppW K₁ q Kh r β) mX mY ℓ) by
    simp only [LX.LPMixA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]]
  have := h.lpMixG_le (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β) hx hy hl
  have := h.hK; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  omega

theorem card_LBsA_le : Fintype.card (LX.LBsA K₁) ≤ 170 * X ^ 3 := by
  rw [show Fintype.card (LX.LBsA K₁) = 2 * K₁ + (2 * (K₁ + 2 - K₁) + LX.lbsG K₁) by
    simp only [LX.LBsA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]]
  have := h.lbsG_le; have := h.hK; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  omega

theorem card_LPDecA_le : Fintype.card (LX.LPDecA (ppW K₁ q Kh r β)) ≤ 170 * X ^ 3 := by
  rw [show Fintype.card (LX.LPDecA (ppW K₁ q Kh r β)) = 2 * K₁ + (2 * (K₁ + 2 - K₁) +
    LX.lpDecG (ppW K₁ q Kh r β)) by
      simp only [LX.LPDecA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]]
  have := h.lpDecG_le; have := h.hK; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  omega

theorem card_DtA_le {mb : ℕ} (hm : mb ≤ X) :
    Fintype.card (LX.LDtA (estar L) mb) ≤ 380 * X ^ 3 := by
  rw [show Fintype.card (LX.LDtA (estar L) mb) = 1 * (estar L + mb + 1) +
    (1 * (estar L + mb + 4 - (estar L + mb + 1)) + LX.ldtG (estar L) mb) by
      simp only [LX.LDtA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]]
  have := h.dtG_le hm; have := h.he; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  omega

theorem card_PtT_le : Fintype.card (LX.LPtA (nWTX K₁ q Kh r β) K₁) ≤ 2810 * X ^ 3 := by
  have e : Fintype.card (LX.LPtA (nWTX K₁ q Kh r β) K₁) =
      1 * (nWTX K₁ q Kh r β + K₁ + 3 - (nWTX K₁ q Kh r β + K₁)) +
        (LX.lptG (nWTX K₁ q Kh r β) K₁ + 1) := by
    simp only [LX.LPtA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  rw [e]
  have := h.ptT_le; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  omega

theorem card_PtOut_le {mb : ℕ} (hm : mb ≤ X) :
    Fintype.card (LX.LPtA (nOutX K₁ q Kh r β L nR mb) 0) ≤ 314 * X ^ 4 := by
  have e : Fintype.card (LX.LPtA (nOutX K₁ q Kh r β L nR mb) 0) =
      1 * (nOutX K₁ q Kh r β L nR mb + 0 + 3 - (nOutX K₁ q Kh r β L nR mb + 0)) +
        (LX.lptG (nOutX K₁ q Kh r β L nR mb) 0 + 1) := by
    simp only [LX.LPtA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  rw [e]
  have := h.ptOut_le hm; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  omega

theorem card_PtIn_le {mb : ℕ} (hm : mb ≤ X) :
    Fintype.card (LX.LPtA (nInX K₁ q Kh r β L nR mb) K₁) ≤ 704 * X ^ 4 := by
  have e : Fintype.card (LX.LPtA (nInX K₁ q Kh r β L nR mb) K₁) =
      1 * (nInX K₁ q Kh r β L nR mb + K₁ + 3 - (nInX K₁ q Kh r β L nR mb + K₁)) +
        (LX.lptG (nInX K₁ q Kh r β L nR mb) K₁ + 1) := by
    simp only [LX.LPtA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  rw [e]
  have := h.ptIn_le hm; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  omega

theorem card_AtP_le : Fintype.card (AtP r) ≤ 99 * X ^ 2 := by
  have e : Fintype.card (AtP r) = (nW r + 1) + ((2 * r + 4) + gAt r) := by
    simp only [AtP, AtA, Fintype.card_sum, Fintype.card_fin]
  rw [e]
  have := h.gAt_le; have := h.hr; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  show (10 * r + 13 + 1) + ((2 * r + 4) + gAt r) ≤ 99 * X ^ 2
  omega

theorem card_GvP_le : Fintype.card (GvP K₁ r) ≤ 436 * X ^ 3 := by
  have e : Fintype.card (GvP K₁ r) = (nW r + 1) + ((1 * (K₁ + 1) + (1 * (K₁ + 4 - (K₁ + 1)) +
      gGv K₁ r)) + ((2 * r + 4) + (1 * (K₁ + r + 4 - K₁) + gGv K₁ r))) := by
    simp only [GvP, GvA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [e]
  clear e
  have := h.gGv_le; have := h.hr; have := h.hK; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  have hn : nW r = 10 * r + 13 := rfl
  generalize gGv K₁ r = g at *
  omega

theorem card_QA_le : Fintype.card (QA r L) ≤ 22 * X := by
  have e : Fintype.card (QA r L) = (GradG.gW (estar L) + (2 * r + 4)) + nW r := by
    simp only [QA, Fintype.card_sum, Fintype.card_fin]
  rw [e]
  have := h.he; have := h.hr; have := h.hX
  show (9 * estar L + 1 + (2 * r + 4)) + (10 * r + 13) ≤ 22 * X
  omega

theorem card_TPoolX_le : Fintype.card (TPoolX K₁ q Kh r β) ≤ 6200 * X ^ 4 := by
  have e : Fintype.card (TPoolX K₁ q Kh r β) = Fintype.card (PrepA K₁ q Kh r β) +
      (Fintype.card (LX.LPMixA (ppW K₁ q Kh r β) K₁ 0 (tLX K₁)) + (Fintype.card (LX.LBsA K₁) +
        (Fintype.card (LX.LPtA (nWTX K₁ q Kh r β) K₁) +
          (Fintype.card (AtP r) + Fintype.card (GvP K₁ r))))) := by
    rw [← Nat.card_eq_fintype_card]
    simp only [TPoolX]
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_sum]
  rw [e]
  have := h.card_PrepA_le
  have := h.card_LPMixA_le (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β) h.hK (Nat.zero_le X)
    ((tLX_le K₁).trans h.hK)
  have := h.card_LBsA_le; have := h.card_PtT_le; have := h.card_AtP_le; have := h.card_GvP_le
  obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  omega

theorem card_StPoolX_le : Fintype.card (StPoolX K₁ q Kh r β L nR K₁) ≤ 4400 * X ^ 4 := by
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
  have := h.card_QA_le; have := h.card_DtA_le h.hK; have := h.card_PrepA_le
  have := h.card_LPMixA_le (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β) h.hK h.hK h.clogL_le
  have := h.card_LPDecA_le; have := h.card_LBsA_le; have := h.card_PtOut_le h.hK
  have := h.card_PtIn_le h.hK
  obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  omega

/-! ### The gates -/

theorem prepGW_le : prepGW K₁ q Kh r β ≤ 523000 * X ^ 4 := by
  have := h.sG_le; have := h.gCr_le; have := h.gPh_le; have := h.gNι_le; have := h.gNυ_le
  have := h.lXG_le; have := h.hq; have := h.hr; have := h.hKh; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  unfold prepGW subBW udB crB phB reflB hhB rndB
  omega

theorem lmixB_le {mX mY ℓ : ℕ} (hx : mX ≤ X) (hy : mY ≤ X) (hl : ℓ ≤ X) :
    LX.lmixB (ppW K₁ q Kh r β) mX mY ℓ ≤ 146500 * X ^ 3 := by
  have := h.lpMixG_le (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β) hx hy hl
  have := h.hK; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  show 19 * (8 * LX.lpMixG (ppW K₁ q Kh r β) mX mY ℓ + 5 * (1 * (mX + mY + 1 + K₁))) ≤
    146500 * X ^ 3
  omega

theorem lbsB_le : LX.lbsB K₁ ≤ 25700 * X ^ 3 := by
  have := h.lbsG_le; have := h.hK; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  show 19 * (8 * LX.lbsG K₁ + 5 * (2 * K₁)) ≤ 25700 * X ^ 3
  omega

theorem ldecB_le : LX.ldecB (ppW K₁ q Kh r β) ≤ 25700 * X ^ 3 := by
  have := h.lpDecG_le; have := h.hK; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  show 19 * (8 * LX.lpDecG (ppW K₁ q Kh r β) + 5 * (2 * K₁)) ≤ 25700 * X ^ 3
  omega

theorem dtB_le {mb : ℕ} (hm : mb ≤ X) : LX.ldtB (estar L) mb ≤ 57700 * X ^ 3 := by
  have := h.dtG_le hm; have := h.he; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  show 19 * (8 * LX.ldtG (estar L) mb + 5 * (1 * (estar L + mb + 1))) ≤ 57700 * X ^ 3
  omega

theorem gvRB_le : gvRB K₁ r ≤ 99000 * X ^ 3 := by
  have := h.gGv_le; have := h.hK; have := h.hr; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  unfold gvRB rndB
  generalize gGv K₁ r = g at *
  omega

theorem atB_le : atB r ≤ 15000 * X ^ 2 := by
  have := h.gAt_le; have := h.hr; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  unfold atB rndB
  omega

theorem portT_le : LX.lportB (nWTX K₁ q Kh r β) K₁ ≤ 427000 * X ^ 3 := by
  have := h.ptT_le; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  unfold LX.lportB
  omega

theorem tUnGX_le {d : ℕ} (hd : d ≤ 256) : tUnGX K₁ q Kh r β d ≤ 26000000 * X ^ 4 := by
  have := h.prepGW_le
  have := h.lmixB_le (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β) h.hK (Nat.zero_le X)
    ((tLX_le K₁).trans h.hK)
  have := h.gvRB_le; have := h.atB_le; have := h.lbsB_le; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  have hm : (d - 1) * gvRB K₁ r ≤ 255 * gvRB K₁ r := Nat.mul_le_mul_right _ (by omega)
  unfold tUnGX
  omega

theorem trPB_le : trPB K₁ q Kh r β ≤ 854000 * X ^ 3 := by
  have := h.portT_le
  unfold trPB
  omega

theorem unInBX_le : unInBX K₁ q Kh r β L nR K₁ ≤ 1313000 * X ^ 4 := by
  have := h.qXB_le; have := h.prepGW_le
  have := h.lmixB_le (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β) h.hK h.hK h.clogL_le
  have := h.ldecB_le; have := h.dtB_le h.hK; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  unfold unInBX unInBq
  generalize qXB L nR r = a1 at *
  generalize prepGW K₁ q Kh r β = a2 at *
  generalize LX.lmixB (ppW K₁ q Kh r β) K₁ K₁ (Nat.clog 2 (L + 1)) = a3 at *
  generalize LX.ldecB (ppW K₁ q Kh r β) = a4 at *
  generalize LX.ldtB (estar L) K₁ = a5 at *
  omega

theorem portsBX_le : portsBX K₁ q Kh r β L nR K₁ ≤ 154500 * X ^ 4 := by
  have := h.ptOut_le h.hK; have := h.ptIn_le h.hK; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  unfold portsBX LX.lportB
  omega

/-- **The gates of one stage**, besides its child's. -/
theorem stGX_le : stGX K₁ q Kh r β L nR K₁ ≤ 8400000 * X ^ 4 := by
  have : unInBq K₁ q Kh r β L nR K₁ (qXB L nR r) ≤ 1313000 * X ^ 4 := h.unInBX_le
  have := h.portsBX_le; have := h.lbsB_le; have := h.qXB_le
  have := h.ldecB_le; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  unfold stGX stGq
  generalize unInBq K₁ q Kh r β L nR K₁ (qXB L nR r) = a1 at *
  generalize portsBX K₁ q Kh r β L nR K₁ = a2 at *
  generalize LX.lbsB K₁ = a3 at *
  generalize qXB L nR r = a4 at *
  generalize LX.ldecB (ppW K₁ q Kh r β) = a5 at *
  omega

/-- **The gates of the word circuit of level `J`.** -/
theorem gCX_le {d₀ J : ℕ} (hd : d₀ ≤ 256) (hJ : J ≤ X) :
    gCX K₁ q Kh r β L nR d₀ J ≤ 2 ^ 31 * X ^ 5 - 2 ^ 20 * X ^ 2 := by
  have := h.tUnGX_le hd; have := h.trPB_le; have hs := h.stGX_le; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  have hp : J * stGX K₁ q Kh r β L nR K₁ ≤ 8400000 * X ^ 5 :=
    calc J * stGX K₁ q Kh r β L nR K₁ ≤ X * (8400000 * X ^ 4) := Nat.mul_le_mul hJ hs
      _ = 8400000 * X ^ 5 := by ring
  unfold gCX
  norm_num
  omega

/-- **The register wires of level `J`.** -/
theorem wRX_le {J : ℕ} (hJ : J ≤ X) : wRX K₁ q Kh r β L nR J ≤ 5 * X ^ 3 := by
  have := h.card_TWrX_le; have hc := h.card_EWX_le h.hK; obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  have hp : J * Fintype.card (EWX K₁ q Kh r β L nR K₁) ≤ 4 * X ^ 3 :=
    calc J * Fintype.card (EWX K₁ q Kh r β L nR K₁) ≤ X * (4 * X ^ 2) := Nat.mul_le_mul hJ hc
      _ = 4 * X ^ 3 := by ring
  unfold wRX
  omega

/-- **The pool wires of level `J`.** -/
theorem wPX_le {J : ℕ} : wPX K₁ q Kh r β L nR J ≤ 4500 * X ^ 5 := by
  have := h.card_TPoolX_le; have := h.card_StPoolX_le; have := h.card_QA_le
  obtain ⟨f0, f1, f2, f3, f4⟩ := h.pows
  unfold wPX
  omega

end EnvP

/-! ### At the parameters of Theorem A.2 -/

section Top

variable (n p r : ℕ)

/-- The width of the offset: `2^Kh ≤ 2 qQ + 1`. -/
theorem Kh_pow_le : 2 ^ Prm.Kh n p ≤ 2 * Prm.qQ n p + 1 := by
  have hq1 : 1 ≤ Prm.qQ n p := by unfold Prm.qQ; omega
  have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < Prm.qQ n p + 1 by omega)
  have h2 := Nat.clog_pos (b := 2) (by norm_num) (show 1 < Prm.qQ n p + 1 by omega)
  have e : 2 ^ Prm.Kh n p = 2 * 2 ^ (Nat.clog 2 (Prm.qQ n p + 1)).pred := by
    rw [← pow_succ']
    congr 1
  omega

/-- **The envelope at the parameters of Theorem A.2**, with `X = V = 16384 (n + p + 1) + r`. -/
theorem envP_top :
    EnvP (WireM.V n p r) (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) := by
  have hE := GateX.env n p
  have hU : GateX.U n p ≤ WireM.V n p r := by unfold WireM.V; omega
  have hU' := GateX.U_big n p
  have hD := GateX.D_le n p
  have hUe : GateX.U n p = 16384 * (n + p + 1) := rfl
  have hq := GateX.qQ_le n p
  have hKp := Kh_pow_le n p
  refine ⟨by omega, by omega, by omega, by omega, by unfold WireM.V; omega, by omega, by omega,
    (Prm.ok n p).hL1, by omega, by omega, by omega⟩

theorem KM_le : OW.KM n p r ≤ 10 * WireM.V n p r := by
  have h := envP_top n p r
  have := h.KW_le; have := h.hK
  show Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) ≤ 10 * WireM.V n p r
  omega

theorem addrW_le : OW.jW n + 3 + OW.locW n p ≤ 7 * WireM.V n p r := by
  have h := envP_top n p r
  have hJ : Prm.J n ≤ WireM.V n p r := by
    have := (GateX.env n p).2.2.2.1; unfold WireM.V; omega
  have hs : Nat.size (Prm.J n) ≤ Prm.J n := Nat.size_le.2 Nat.lt_two_pow_self
  have := h.hK; have := h.hq; have := h.hX
  show Nat.size (Prm.J n) + 3 + (4 * Prm.K₁ n p + Prm.qQ n p) ≤ 7 * WireM.V n p r
  omega

/-- **The elementary gates of the compiled circuit**: at most `2^31 V⁵`. -/
theorem gatesW_le : gatesW n p r ≤ 2 ^ 31 * WireM.V n p r ^ 5 := by
  have h := envP_top n p r
  have hJ : Prm.J n ≤ WireM.V n p r := by
    have := (GateX.env n p).2.2.2.1; unfold WireM.V; omega
  have hd : Prm.d₀ n ≤ 256 := le_of_lt (Prm.ok n p).hd0'
  have hg := h.gCX_le hd hJ
  have hK := KM_le n p r; have hA := addrW_le n p r
  have := h.hX; have := h.x12
  have hq : (26 * Prm.J n + 106) * (2 * (19 * (3 * OW.KM n p r + (OW.jW n + 3 + OW.locW n p)) +
      7 + OW.KM n p r)) ≤ 2 ^ 20 * WireM.V n p r ^ 2 :=
    calc (26 * Prm.J n + 106) * (2 * (19 * (3 * OW.KM n p r + (OW.jW n + 3 + OW.locW n p)) +
          7 + OW.KM n p r)) ≤ (28 * WireM.V n p r) * (1500 * WireM.V n p r) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 42000 * WireM.V n p r ^ 2 := by ring
      _ ≤ 2 ^ 20 * WireM.V n p r ^ 2 := by gcongr; norm_num
  have h5 : 2 ^ 20 * WireM.V n p r ^ 2 ≤ 2 ^ 31 * WireM.V n p r ^ 5 := by
    have := h.x23; have := h.x34; have := h.x45; norm_num; omega
  unfold gatesW
  omega

/-- **The qubits of the compiled circuit**: at most `2^13 V⁵`. -/
theorem qubitsW_le : qubitsW n p r ≤ 2 ^ 13 * WireM.V n p r ^ 5 := by
  have h := envP_top n p r
  have hJ : Prm.J n ≤ WireM.V n p r := by
    have := (GateX.env n p).2.2.2.1; unfold WireM.V; omega
  have := h.wRX_le hJ; have := h.wPX_le (J := Prm.J n)
  have hK := KM_le n p r; have hA := addrW_le n p r
  have := h.hX; have := h.x12; have := h.x23; have := h.x34; have := h.x45
  unfold qubitsW
  norm_num
  omega

/-- **The refined route with one Boolean oracle and polynomial envelopes.** `refined_wire_final`,
with the elementary gates of the quantum circuit at most `2^31 V⁵` and its qubits at most `2^13 V⁵`,
`V = 16384 (n + p + 1) + r`. -/
theorem refined_wire_final_poly :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W),
      EOps.looks os = 26 * Prm.J n + 106 ∧
      EOps.gates os ≤ 2 ^ 31 * (16384 * (n + p + 1) + r) ^ 5 ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ 2 ^ 13 * (16384 * (n + p + 1) + r) ^ 5 ∧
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
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, hlk, hg, hq, hinp, hU⟩ := refined_wire_final n p r
  have hV : WireM.V n p r = 16384 * (n + p + 1) + r := rfl
  refine ⟨W, A, iW, jW, iA, jA, os, sel, inp, hlk, ?_, ?_, hinp, hU⟩
  · rw [← hV]; exact hg.trans (gatesW_le n p r)
  · rw [← hV]; exact hq.trans (qubitsW_le n p r)

end Top

end RS

end Refined

end LinearQuerySynthesis
