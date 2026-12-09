import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Cards

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
**`cardWL_le`**: `Enum.card (WL n p (i + 1)) ≤ 100000 (33000 (n + p + 1))^3` for `i ≤ J`, from the closed
forms (`TNC.card_WL`) and bounds on the parameters (`K₁, qQ, Kh, 2^Kh, rCh, D, L, fieldDeg, estar, ∑ e_u`
all at most `33000 (n + p + 1)`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW11

open Elem Elem.GenQ TNC

theorem clog2_le (x : ℕ) : Nat.clog 2 x ≤ x := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-- `2^(⌈log₂ (q + 1)⌉) ≤ 2 (q + 1)`. -/
theorem pow_clog_le (q : ℕ) : 2 ^ Nat.clog 2 (q + 1) ≤ 2 * (q + 1) := by
  set k := Nat.clog 2 (q + 1) with hk
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · rw [h0]; omega
  · by_contra hc
    have e : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h1 : q + 1 ≤ 2 ^ (k - 1) := by omega
    have h2 : Nat.clog 2 (q + 1) ≤ k - 1 := Nat.clog_le_of_le_pow h1
    omega

/-! ### The closed forms, bounded -/

section F

variable {Y : ℕ}

theorem kwF_le {q h r β : ℕ} (hq : q ≤ Y) (hh : h ≤ Y) (hr : r ≤ Y) (hβ : β ≤ Y) (hY : 1 ≤ Y) :
    kwF q h r β ≤ 18 * Y := by unfold kwF; omega

theorem swxF_le {K q h r β : ℕ} (hK : K ≤ Y) (hq : q ≤ Y) (hh : h ≤ Y) (hr : r ≤ Y) (hβ : β ≤ Y)
    (hY : 1 ≤ Y) : swxF K q h r β ≤ 25 * Y := by
  have := kwF_le hq hh hr hβ hY
  unfold swxF; omega

theorem ewxF_le {K q h r β L nR mb : ℕ} (hK : K ≤ Y) (hq : q ≤ Y) (hh : h ≤ Y) (hr : r ≤ Y) (hβ : β ≤ Y)
    (hmb : mb ≤ Y) (hE : estar L ≤ Y) (hS : nR * eSF L ≤ Y * Y) (hY : 1 ≤ Y) :
    ewxF K q h r β L nR mb ≤ 57 * (Y * Y) := by
  have := swxF_le hK hq hh hr hβ hY
  have hYY : Y ≤ Y * Y := Nat.le_mul_of_pos_right _ hY
  unfold ewxF; omega

theorem mixF_le {K mX mY l : ℕ} (hK : K ≤ Y) (hX : mX ≤ Y) (hYm : mY ≤ Y) (hl : l ≤ Y) (hY : 1 ≤ Y) :
    mixF K mX mY l ≤ 700 * (Y * Y) := by
  have h1 : (55 + 42 * l) * (mX + mY + K + 4) ≤ (55 + 42 * Y) * (3 * Y + 4) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e : (55 + 42 * Y) * (3 * Y + 4) = 126 * (Y * Y) + 333 * Y + 220 := by ring
  have hYY : Y ≤ Y * Y := Nat.le_mul_of_pos_right _ hY
  unfold mixF; omega

end F

/-! ### The parameters, bounded -/

section Prm

variable (n p : ℕ)

theorem cJ_le : Prm.cJ n ≤ Prm.J n + 1 := clog2_le _

theorem L_le' : Prm.L n p ≤ 100 * (n + p + 1) := by
  have h1 := cJ_le n
  have h2 := Prm.J_le n
  show (p + 10 + Prm.cJ n) / 2 ≤ _
  omega

theorem K₁_le : Prm.K₁ n p ≤ n + Prm.L n p + 2 := by
  show Nat.clog 2 (2 * (Prm.L n p + 1) * 2 ^ n + Prm.L n p) ≤ _
  apply Nat.clog_le_of_le_pow
  set L := Prm.L n p
  have h1 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h3 : (L + 1) * 2 ^ n ≤ 2 ^ L * 2 ^ n := Nat.mul_le_mul_right _ h1
  have h4 : 2 ^ L ≤ 2 ^ L * 2 ^ n := Nat.le_mul_of_pos_right _ h2
  have e : 2 ^ (n + L + 2) = 4 * (2 ^ L * 2 ^ n) := by rw [pow_add, pow_add]; ring
  have e2 : 2 * (L + 1) * 2 ^ n = 2 * ((L + 1) * 2 ^ n) := by ring
  omega

theorem rCh_le : rCh n p ≤ p + 97 + 2 * (16384 * (n + p + 1)) := by
  show p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ _
  have := clog2_le (16384 * (n + p + 1))
  omega

theorem eSF_le (L : ℕ) : eSF L ≤ 2 * L := by
  unfold eSF
  rw [← TNA.list_sum_map_range (fun u => eu L (u + 1)) L]
  exact sum_eusL_le L

end Prm

/-- **The stage wires are polynomially many.** -/
theorem cardWL_le (n p i : ℕ) (hi : i ≤ Prm.J n) :
    Enum.card (WL n p (i + 1)) ≤ 100000 * (33000 * (n + p + 1)) ^ 3 := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 33000 * (n + p + 1) := ⟨_, rfl⟩
  rw [← hY]
  have hY1 : 1 ≤ Y := by omega
  have hYY : Y ≤ Y * Y := Nat.le_mul_of_pos_right _ hY1
  have hJ := Prm.J_le n
  have hcJ := cJ_le n
  have hL := L_le' n p
  have hK : Prm.K₁ n p ≤ Y := by have := K₁_le n p; omega
  have hDe : Prm.D n p = 85 + (p + 9 + Prm.cJ n) := rfl
  have hqe : Prm.qQ n p = Prm.K₁ n p + 2 * Prm.D n p + 3 := rfl
  have hq2 : 2 * (Prm.qQ n p + 1) ≤ Y := by have := K₁_le n p; omega
  have hD : Prm.D n p + 3 ≤ Y := by omega
  have hq : Prm.qQ n p ≤ Y := by omega
  have hh : Prm.Kh n p ≤ Y := by
    show Nat.clog 2 (Prm.qQ n p + 1) ≤ Y; have := clog2_le (Prm.qQ n p + 1); omega
  have h2h : 2 ^ Prm.Kh n p ≤ Y := by
    have := pow_clog_le (Prm.qQ n p)
    show 2 ^ Nat.clog 2 (Prm.qQ n p + 1) ≤ Y; omega
  have hr : rCh n p ≤ Y := by have := rCh_le n p; omega
  have hnR : fieldDeg n ≤ Y := by show max 1 n ≤ Y; omega
  have hE : estar (Prm.L n p) ≤ Y := by
    show Nat.clog 2 (2 * Prm.L n p + 1) ≤ Y; have := clog2_le (2 * Prm.L n p + 1); omega
  have heS : eSF (Prm.L n p) ≤ Y := by have := eSF_le (Prm.L n p); omega
  have hl : Nat.clog 2 (Prm.L n p + 1) ≤ Y := by have := clog2_le (Prm.L n p + 1); omega
  have hS : fieldDeg n * eSF (Prm.L n p) ≤ Y * Y := Nat.mul_le_mul hnR heS
  have hi1 : i + 1 ≤ Y := by omega
  -- the parts
  have hew : ewxN n p ≤ 57 * (Y * Y) := ewxF_le hK hq hh hr hD hK hE hS hY1
  have hew' : ewxF (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p) ≤ 57 * (Y * Y) := hew
  have hsw := swxF_le hK hq hh hr hD hY1 (K := Prm.K₁ n p)
  have hmix0 : mixF (Prm.K₁ n p) (Prm.K₁ n p) 0 (min 8 (Prm.K₁ n p)) ≤ 700 * (Y * Y) :=
    mixF_le hK hK (by omega) (by omega) hY1
  have hmix1 : mixF (Prm.K₁ n p) (Prm.K₁ n p) (Prm.K₁ n p) (Nat.clog 2 (Prm.L n p + 1)) ≤ 700 * (Y * Y) :=
    mixF_le hK hK hK hl hY1
  have hiew : (i + 1) * ewxN n p ≤ Y * (57 * (Y * Y)) := Nat.mul_le_mul hi1 hew
  have e3 : Y * (57 * (Y * Y)) = 57 * Y ^ 3 := by ring
  have e2 : Y * Y ≤ Y ^ 3 := by
    have : Y * Y * 1 ≤ Y * Y * Y := Nat.mul_le_mul_left _ hY1
    rw [show Y ^ 3 = Y * Y * Y by ring]; omega
  have htw : twrxN n p ≤ 28 * Y := by simp only [twrxN, twrxF]; omega
  have hqa : qaN n p ≤ 39 * Y := by simp only [qaN, qaF]; omega
  have hpr : prepF (Prm.qQ n p) (Prm.Kh n p) (rCh n p) ≤ 1140 + 651 * Y := by simp only [prepF]; omega
  have hnw : nwtF (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) ≤ 27 * Y := by
    simp only [nwtF]; omega
  have htp : tpoolN n p ≤ 1140 + 742 + 144 + 46 + 36 + 4000 * Y + 700 * (Y * Y) := by
    simp only [tpoolN, tpoolF, bsF, ptF, atF, gvF]; omega
  have hno : nOutN n p ≤ 57 * (Y * Y) := by simp only [nOutN, nOutF]; omega
  have hni : nInN n p ≤ 57 * (Y * Y) := by simp only [nInN, nInF]; omega
  have hst : (stPartsN n p).sum ≤ 3000 + 4000 * Y + 7000 * (Y * Y) := by
    simp only [stPartsN, stPartsF, dtF, bsF, ptF, List.sum_cons, List.sum_nil]; omega
  rw [card_WL]
  simp only [wlN, wpeN]
  omega

end TW11

end GenA2

end RS

end Refined

end LinearQuerySynthesis

