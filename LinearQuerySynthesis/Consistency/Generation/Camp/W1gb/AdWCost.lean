import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.AEv
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Tabs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.MatL
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Nums

set_option autoImplicit false

/-!
**`cost_fit`**: the sum of the explicit times of the six parts of `adwP` (numbers, widths, offsets, powers,
matrix words, the eight numbers), at register width `Zr = Zi + 6`, table width `Zw = Zr + W`, value width
`3 v + 30`, is at most `10¹² · BdA n p · cB Zi` with `BdA n p = N² b² + b³ v²` (`b = n + p + 1`, `v = vA2 n p`).
The matrix words give the `N² b²` term (each word: index arithmetic of `O(n)` bits, one read of `O(b)` bits,
the counter); every other part is `O(b³ v²)` per unit `cB Zi`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gb

open Exec Gen W1jB Refined Refined.GenS Refined.Bin

/-- **The budget of the generator of `envAdW`**: `N² b² + b³ v²`. -/
def BdA (n p : ℕ) : ℕ := 2 ^ n * 2 ^ n * (n + p + 1) ^ 2 + (n + p + 1) ^ 3 * vA2 n p ^ 2

theorem cB_le_sq {x k M : ℕ} (h : 2 * x + 1 ≤ k * M) : cB x ≤ 4 * (k * k) * (M * M) := by
  unfold cB
  have := Nat.mul_le_mul h h
  calc 4 * (2 * x + 1) ^ 2 = 4 * ((2 * x + 1) * (2 * x + 1)) := by ring
    _ ≤ 4 * ((k * M) * (k * M)) := Nat.mul_le_mul_left _ this
    _ = 4 * (k * k) * (M * M) := by ring

theorem mul_le_of {a b ca cb A B : ℕ} (ha : a ≤ ca * A) (hb : b ≤ cb * B) : a * b ≤ (ca * cb) * (A * B) :=
  (Nat.mul_le_mul ha hb).trans (le_of_eq (by ring))

theorem cost_fit (n p Zi L qQ : ℕ) (hL : L ≤ 191 * (n + p + 1)) (hq : qQ ≤ 748 * (n + p + 1)) :
    cNums (Zi + 6) n p +
      ((3 * (Zi + 6 + dN n p) + 4) + L * (3 * cB (Zi + 6 + dN n p) +
        cEu (Zi + 6) (3 * vA2 n p + 30) (dN n p) + 10 * (Zi + 6 + dN n p) + 2 * (3 * vA2 n p + 30) + 8)) +
      cRoL (Zi + 6) (Zi + 6 + dN n p) (3 * vA2 n p + 30) (dN n p) L +
      cPwL (Zi + 6) (Zi + 6 + dN n p) (qQ + 1) qQ +
      ((3 * (Zi + 6 + dN n p) + 4) + 2 * (2 ^ n * 2 ^ n) * (3 * cB (Zi + 6 + dN n p) +
        cMw (Zi + 6) (2 * n + 3) (Prm.inExp n p + 2) + 10 * (Zi + 6 + dN n p) + 2 * (Prm.inExp n p + 2) + 8)) +
      9 * (7 * (Zi + 6 + dN n p + 1) + cB (dN n p)) ≤
    1000000000000 * BdA n p * cB Zi := by
  -- the atoms
  obtain ⟨B, hB⟩ : ∃ B, B = n + p + 1 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = cB Zi := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = vA2 n p := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ : ∃ N2, N2 = 2 ^ n * 2 ^ n := ⟨_, rfl⟩
  obtain ⟨DN, hDN⟩ : ∃ DN, DN = dN n p := ⟨_, rfl⟩
  have hDN' : DN = 4 * B + 64 := by rw [hDN, hB]; unfold dN; ring
  have hB1 : 1 ≤ B := by omega
  have hv1 : 1 ≤ v := by rw [hv]; unfold vA2; omega
  have hN1 : 1 ≤ N2 := by rw [hN2]; exact Nat.mul_le_mul Nat.one_le_two_pow Nat.one_le_two_pow
  have hX4 : 4 ≤ X := hX ▸ _root_.LinearQuerySynthesis.IBC.W1ga.cB_ge Zi
  have hZX : Zi + 1 ≤ X := hX ▸ le_cB Zi
  have hDm : Prm.inExp n p + 2 ≤ 802 * B := by unfold Prm.inExp; omega
  -- the units `Y1 = X b²`, `Y2 = X b² v²`, `U1 = N² Y1`, `U2 = b Y2`
  obtain ⟨Y1, hY1⟩ : ∃ y, y = X * (B * B) := ⟨_, rfl⟩
  obtain ⟨Y2, hY2⟩ : ∃ y, y = X * (B * B) * (v * v) := ⟨_, rfl⟩
  have hBB : B ≤ B * B := Nat.le_mul_of_pos_right B hB1
  have hY1p : 1 ≤ Y1 := by
    have := Nat.mul_le_mul (show 1 ≤ X by omega) (Nat.mul_le_mul hB1 hB1)
    rw [hY1]; simpa using this
  have hvv1 : 1 ≤ v * v := Nat.mul_le_mul hv1 hv1
  have hvv : v ≤ v * v := Nat.le_mul_of_pos_right v hv1
  have hY12 : Y1 ≤ Y2 := by rw [hY1, hY2]; exact Nat.le_mul_of_pos_right _ hvv1
  have hXY1 : X ≤ Y1 := by rw [hY1]; exact Nat.le_mul_of_pos_right X (by omega)
  have hBBY1 : B * B ≤ Y1 := by rw [hY1]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hvvY2 : v * v ≤ Y2 := by rw [hY2]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have hXvvY2 : X * (v * v) ≤ Y2 := by
    rw [hY2]; exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right X (by omega))
  have hBXvv : B * (X * (v * v)) ≤ Y2 := by
    rw [hY2]
    calc B * (X * (v * v)) = X * B * (v * v) := by ring
      _ ≤ X * (B * B) * (v * v) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hBB)
  -- the widths
  have cZr : cB (Zi + 6) ≤ 2 * X + 1352 := by
    have := cB_add Zi 6
    have h6 : cB 6 = 676 := by norm_num [cB]
    omega
  have cDN : cB DN ≤ 4 * (137 * 137) * (B * B) := cB_le_sq (by omega)
  have cZw : cB (Zi + 6 + DN) ≤ 2 * cB (Zi + 6) + 2 * cB DN := cB_add _ _
  have cDT : cB (3 * v + 30) ≤ 4 * (67 * 67) * (v * v) := cB_le_sq (by omega)
  have cDq : cB (2 * n + 3) ≤ 4 * (7 * 7) * (B * B) := cB_le_sq (by omega)
  have cq1 : cB (qQ + 1) ≤ 4 * (1499 * 1499) * (B * B) := cB_le_sq (by omega)
  have cn10 : cB (n + 10) ≤ 4 * (21 * 21) * (B * B) := cB_le_sq (by omega)
  -- per-entry quantities in units of `Y1` and `Y2`
  have eZw : cB (Zi + 6 + DN) ≤ 160000 * Y1 := by omega
  have eNums1 : 7 * cB (n + 10) + 16 * (Zi + 6 + n + 11) ≤ 13000 * Y1 := by omega
  have eNums2 : cB DN + 3 * (Zi + 6 + DN + 1) + cB DN ≤ 151000 * Y1 := by omega
  have eNums3 : 5 * cB DN + 12 * (Zi + 6 + DN + 1) ≤ 400000 * Y1 := by omega
  have eDT : 5 * cB (3 * v + 30) + 12 * (Zi + 6 + (3 * v + 30) + 1) ≤ 90500 * (X * (v * v)) := by
    have h1 : X ≤ X * (v * v) := Nat.le_mul_of_pos_right X (by omega)
    have h2 : v * v ≤ X * (v * v) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have eEuP : DN * (5 * cB (3 * v + 30) + 12 * (Zi + 6 + (3 * v + 30) + 1)) ≤ (68 * 90500) * Y2 := by
    have := mul_le_of (show DN ≤ 68 * B by omega) eDT
    have h := Nat.mul_le_mul_left (68 * 90500) hBXvv
    omega
  have eEu : cEu (Zi + 6) (3 * v + 30) DN ≤ 6300000 * Y2 := by
    unfold cEu
    have h1 : X * (v * v) ≤ Y2 := hXvvY2
    have h2 : X ≤ X * (v * v) := Nat.le_mul_of_pos_right X (by omega)
    omega
  have eTab : 3 * cB (Zi + 6 + DN) + cEu (Zi + 6) (3 * v + 30) DN + 10 * (Zi + 6 + DN) + 2 * (3 * v + 30) + 8 ≤
      7000000 * Y2 := by omega
  have eTabR : 3 * cB (Zi + 6 + DN) + cRo (Zi + 6) (3 * v + 30) DN + 10 * (Zi + 6 + DN) + 2 * (3 * v + 30) + 8 ≤
      7500000 * Y2 := by
    unfold cRo
    have h2 : X ≤ X * (v * v) := Nat.le_mul_of_pos_right X (by omega)
    omega
  have eTabP : 3 * cB (Zi + 6 + DN) + 2 * (3 * (Zi + 6 + (qQ + 1) + 1) + cB (qQ + 1)) + 10 * (Zi + 6 + DN) +
      2 * (qQ + 1) + 8 ≤ 20000000 * Y1 := by omega
  have eMat : 3 * cB (Zi + 6 + DN) + cMw (Zi + 6) (2 * n + 3) (Prm.inExp n p + 2) + 10 * (Zi + 6 + DN) +
      2 * (Prm.inExp n p + 2) + 8 ≤ 500000 * Y1 := by
    unfold cMw; omega
  -- the products by the lengths
  have pN1 := mul_le_of (show 181 * n + 5 ≤ 186 * B by omega) eNums1
  have pN2 := mul_le_of (show n ≤ 1 * B by omega) eNums2
  have pN3 := mul_le_of (show DN ≤ 68 * B by omega) eNums3
  have pEu := mul_le_of (show L ≤ 191 * B by omega) eTab
  have pRo := mul_le_of (show L ≤ 191 * B by omega) eTabR
  have pPw := mul_le_of (show qQ ≤ 748 * B by omega) eTabP
  have pMat := mul_le_of (show 2 * N2 ≤ 2 * N2 by omega) eMat
  have hBY : B * Y1 ≤ B * Y2 := Nat.mul_le_mul_left _ hY12
  have hY2B : Y2 ≤ B * Y2 := Nat.le_mul_of_pos_left _ hB1
  have hfin : BdA n p * cB Zi = N2 * Y1 + B * Y2 := by
    rw [← hX, hY1, hY2, hN2]; unfold BdA; rw [← hB, ← hv]; ring
  -- the sum
  rw [← hDN, ← hv, ← hN2]
  unfold cNums cRoL cPwL
  rw [← hDN, Nat.mul_assoc 1000000000000, hfin]
  omega

end W1gb

end IBC

end LinearQuerySynthesis

