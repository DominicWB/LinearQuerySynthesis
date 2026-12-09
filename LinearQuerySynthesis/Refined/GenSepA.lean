/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCostAll

set_option autoImplicit false

/-!
# The separated cost of generation: tools

* `SepB N T c₁ b₁ c₂ b₂ x` states `x ≤ c₁ N³ T^{b₁} + c₂ N² T^{b₂}`, a bound with a cubic and a quadratic part in
  `N`; sums, and products with factors depending on `T` only, compose;
* **`GenX.asmC_cost_stages2`**: the cost of the assembly with the first stage charged at its own number size `Z₁`
  and the three appended stages at `Z`;
* `RT.XP.flatRC_cost_sum`: the cost of a flattened family of counted programs, summed over the members;
* `poly_ltg`: a polynomial size is below `2^{Z_g}`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenX

open Exec SLC Gen XC

/-- **The cost of the assembly, the first stage at its own number size `Z₁`**: as `asmC_cost_stages`, with the
compilation and relocation of the first stage charged at `cB Z₁` and the three appended stages at `cB Z`. -/
theorem asmC_cost_stages2 {Z1 Z : ℕ} {srcTC srcCC srcRC : ℕ → Cnt ℕ} {srcT srcC srcR : ℕ → ℕ}
    {csT csC csR : ℕ} {Wh nIn WT nT WC nC WR nR o1 oT oC oR : ℕ} {P1 PT PC PR : List XE}
    (hZ : Wh + 2 ≤ Z1) (h161 : 16 < 2 ^ Z1)
    (hB : nIn + xletsSize P1 + P1.length + nIn * Wh + (xwcirc Wh nIn (xletsProg nIn P1)).length +
      Wh + nIn + 2 < 2 ^ Z1)
    (hs : ∀ ins ∈ xletsProg nIn P1, xinsSmall Z1 Z1 ins)
    (hrd : ∀ g ∈ xwcirc Wh nIn (xletsProg nIn P1), ∀ i, readsW i g →
      i < nIn * Wh + (xwcirc Wh nIn (xletsProg nIn P1)).length)
    (hout : (xwout Wh nIn (xletsProg nIn P1) (xletsReg nIn P1 o1)).headD 0 <
      nIn * Wh + (xwcirc Wh nIn (xletsProg nIn P1)).length)
    (h16 : 16 < 2 ^ Z)
    -- the terminal stage at `b₂`
    (hsvT : ∀ q, (srcTC q).val = srcT q) (hcsT : ∀ q < nT, (srcTC q).cost ≤ csT)
    (hZT : WT + 2 ≤ Z)
    (hBT : nT + xletsSize PT + PT.length + nT * WT + (xwcirc WT nT (xletsProg nT PT)).length +
      (nIn + (xwcirc Wh nIn (xletsProg nIn P1)).length) + nIn * Wh + Wh + WT + nIn + 2 < 2 ^ Z)
    (hsT : ∀ ins ∈ xletsProg nT PT, xinsSmall Z Z ins)
    (hrdT : ∀ g ∈ xwcirc WT nT (xletsProg nT PT), ∀ i, readsW i g →
      i < nT * WT + (xwcirc WT nT (xletsProg nT PT)).length)
    (houtT : (xwout WT nT (xletsProg nT PT) (xletsReg nT PT oT)).headD 0 <
      nT * WT + (xwcirc WT nT (xletsProg nT PT)).length)
    (hxT : ∀ t < nT * WT, ∀ x ∈ xwout Wh nIn (xletsProg nIn P1) (xletsReg nIn P1 (srcT (t / WT))),
      x + nIn < 2 ^ Z)
    -- the column stage at `b₃`
    (hsvC : ∀ q, (srcCC q).val = srcC q) (hcsC : ∀ q < nC, (srcCC q).cost ≤ csC)
    (hZC : WC + 2 ≤ Z)
    (hBC : nC + xletsSize PC + PC.length + nC * WC + (xwcirc WC nC (xletsProg nC PC)).length +
      (nIn + (xwcirc Wh nIn (xletsProg nIn P1)).length + (xwcirc WT nT (xletsProg nT PT)).length + 1) +
      nIn * Wh + Wh + WC + nIn + 2 < 2 ^ Z)
    (hsC : ∀ ins ∈ xletsProg nC PC, xinsSmall Z Z ins)
    (hrdC : ∀ g ∈ xwcirc WC nC (xletsProg nC PC), ∀ i, readsW i g →
      i < nC * WC + (xwcirc WC nC (xletsProg nC PC)).length)
    (houtC : (xwout WC nC (xletsProg nC PC) (xletsReg nC PC oC)).headD 0 <
      nC * WC + (xwcirc WC nC (xletsProg nC PC)).length)
    (hxC : ∀ t < nC * WC, ∀ x ∈ xwout Wh nIn (xletsProg nIn P1) (xletsReg nIn P1 (srcC (t / WC))),
      x + nIn < 2 ^ Z)
    -- the erasure stage at `b₄`
    (hsvR : ∀ q, (srcRC q).val = srcR q) (hcsR : ∀ q < nR, (srcRC q).cost ≤ csR)
    (hZR : WR + 2 ≤ Z)
    (hBR : nR + xletsSize PR + PR.length + nR * WR + (xwcirc WR nR (xletsProg nR PR)).length +
      (nIn + (xwcirc Wh nIn (xletsProg nIn P1)).length + (xwcirc WT nT (xletsProg nT PT)).length + 1 +
        (xwcirc WC nC (xletsProg nC PC)).length + 1) + nIn * Wh + Wh + WR + nIn + 2 < 2 ^ Z)
    (hsR : ∀ ins ∈ xletsProg nR PR, xinsSmall Z Z ins)
    (hrdR : ∀ g ∈ xwcirc WR nR (xletsProg nR PR), ∀ i, readsW i g →
      i < nR * WR + (xwcirc WR nR (xletsProg nR PR)).length)
    (houtR : (xwout WR nR (xletsProg nR PR) (xletsReg nR PR oR)).headD 0 <
      nR * WR + (xwcirc WR nR (xletsProg nR PR)).length)
    (hxR : ∀ t < nR * WR, ∀ x ∈ xwout Wh nIn (xletsProg nIn P1) (xletsReg nIn P1 (srcR (t / WR))),
      x + nIn < 2 ^ Z) :
    (asmC srcTC srcCC srcRC Wh nIn WT nT WC nC WR nR o1 oT oC oR P1 PT PC PR).cost ≤
      (xletsSize P1 + P1.length + (Wh + 1 + nIn * (Wh + 1) + xletsSize P1 * (60 * (Wh + 1) ^ 2) + 4) +
        1 + 9 * (xwcirc Wh nIn (xletsProg nIn P1)).length + 5) * cB Z1 +
      ((xletsSize PT + PT.length + (WT + 1 + nT * (WT + 1) + xletsSize PT * (60 * (WT + 1) ^ 2) + 4) +
        2 + nT * WT * (Wh + 8) + 7 * (xwcirc WT nT (xletsProg nT PT)).length + 5) * cB Z +
        nT * WT * csT) +
      ((xletsSize PC + PC.length + (WC + 1 + nC * (WC + 1) + xletsSize PC * (60 * (WC + 1) ^ 2) + 4) +
        2 + nC * WC * (Wh + 8) + 7 * (xwcirc WC nC (xletsProg nC PC)).length + 5) * cB Z +
        nC * WC * csC) +
      ((xletsSize PR + PR.length + (WR + 1 + nR * (WR + 1) + xletsSize PR * (60 * (WR + 1) ^ 2) + 4) +
        2 + nR * WR * (Wh + 8) + 7 * (xwcirc WR nR (xletsProg nR PR)).length + 5) * cB Z +
        nR * WR * csR) := by
  have h0 := asmC_cost_reached (Z := Z1) (srcTC := srcTC) (srcCC := srcCC) (srcRC := srcRC) (WT := WT)
    (nT := nT) (WC := WC) (nC := nC) (WR := WR) (nR := nR) (oT := oT) (oC := oC) (oR := oR) (PT := PT)
    (PC := PC) (PR := PR) hZ h161 hB hs hrd hout
  have hT := stageC_cost_le (Wh := Wh) (nIn := nIn) (base := nIn + (xwcirc Wh nIn (xletsProg nIn P1)).length)
    (o2 := oT) (o0 := relocW Wh (nIn * Wh) nIn ((xwout Wh nIn (xletsProg nIn P1)
      (xletsReg nIn P1 o1)).headD 0)) (reg1 := xletsReg nIn P1) (out1 := xwout Wh nIn (xletsProg nIn P1))
    hsvT hcsT hZT h16 (by omega) hsT hrdT houtT hxT
  have hC := stageC_cost_le (Wh := Wh) (nIn := nIn) (base := nIn + (xwcirc Wh nIn
      (xletsProg nIn P1)).length + (xwcirc WT nT (xletsProg nT PT)).length + 1)
    (o2 := oC) (o0 := nIn + (xwcirc Wh nIn (xletsProg nIn P1)).length +
      (xwcirc WT nT (xletsProg nT PT)).length) (reg1 := xletsReg nIn P1)
    (out1 := xwout Wh nIn (xletsProg nIn P1)) hsvC hcsC hZC h16 (by omega) hsC hrdC houtC hxC
  have hR := stageC_cost_le (Wh := Wh) (nIn := nIn) (base := nIn + (xwcirc Wh nIn
      (xletsProg nIn P1)).length + (xwcirc WT nT (xletsProg nT PT)).length + 1 +
      (xwcirc WC nC (xletsProg nC PC)).length + 1)
    (o2 := oR) (o0 := nIn + (xwcirc Wh nIn (xletsProg nIn P1)).length +
      (xwcirc WT nT (xletsProg nT PT)).length + 1 + (xwcirc WC nC (xletsProg nC PC)).length)
    (reg1 := xletsReg nIn P1) (out1 := xwout Wh nIn (xletsProg nIn P1)) hsvR hcsR hZR h16 (by omega)
    hsR hrdR houtR hxR
  omega

end GenX

namespace RT

namespace XP

open Exec SLC Gen XC

/-- **The cost of a flattened family of counted programs**, summed over its members. -/
theorem flatRC_cost_sum {f : ℕ → Cnt (List XE)} {c : ℕ → ℕ} {Z : ℕ} (hZ : 1 ≤ Z) : ∀ u k,
    u + k < 2 ^ Z → (∀ j < k, (f (u + j)).cost ≤ c (u + j)) →
    (flatRC f u k).cost ≤ ∑ j ∈ Finset.range k, c (u + j) + k * cB Z
  | _, 0, _, _ => by simp [flatRC]
  | u, k + 1, h, hf => by
    have h1 : (f u).cost ≤ c u := by simpa using hf 0 (by omega)
    have h2 := cN_le_cB (a := u) (b := 1) (Z := Z) (by omega) (one_lt_two_pow hZ)
    have ih := flatRC_cost_sum hZ (u + 1) k (by omega) (fun j hj => by
      have := hf (j + 1) (by omega)
      rwa [show u + (j + 1) = u + 1 + j by omega] at this)
    have hs : ∑ j ∈ Finset.range (k + 1), c (u + j) = c u + ∑ j ∈ Finset.range k, c (u + 1 + j) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [show u + (j + 1) = u + 1 + j by omega]
    simp only [flatRC, cost_bind, addN_cost, addN_val, cost_pure]
    rw [hs, add_one_mul]
    omega

end XP

end RT

end Refined

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

/-! ### Bounds with a cubic and a quadratic part -/

/-- `x ≤ c₁ N³ T^{b₁} + c₂ N² T^{b₂}`: a bound with a cubic and a quadratic part in `N`. -/
def SepB (N T c₁ b₁ c₂ b₂ x : ℕ) : Prop := x ≤ c₁ * (N ^ 3 * T ^ b₁) + c₂ * (N ^ 2 * T ^ b₂)

section SepBs

variable {N T : ℕ}

theorem sb_le {c₁ b₁ c₂ b₂ x y : ℕ} (h : SepB N T c₁ b₁ c₂ b₂ x) (hy : y ≤ x) : SepB N T c₁ b₁ c₂ b₂ y :=
  hy.trans h

/-- A cubic monomial bound. -/
theorem sb_cube {c b x : ℕ} (h : PB N T c 3 b x) : SepB N T c b 0 0 x := by
  unfold SepB; unfold PB at h; simpa using h

/-- A monomial bound of degree at most two in `N`. -/
theorem sb_sq (hN : 1 ≤ N) {c a b x : ℕ} (h : PB N T c a b x) (ha : a ≤ 2) : SepB N T 0 0 c b x := by
  unfold SepB; unfold PB at h
  have h1 : c * (N ^ a * T ^ b) ≤ c * (N ^ 2 * T ^ b) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN ha))
  simp only [zero_mul, zero_add]
  exact h.trans h1

theorem sb_add (hT : 1 ≤ T) {c₁ b₁ c₂ b₂ d₁ e₁ d₂ e₂ x y : ℕ} (hx : SepB N T c₁ b₁ c₂ b₂ x)
    (hy : SepB N T d₁ e₁ d₂ e₂ y) : SepB N T (c₁ + d₁) (max b₁ e₁) (c₂ + d₂) (max b₂ e₂) (x + y) := by
  unfold SepB at *
  have k1 : c₁ * (N ^ 3 * T ^ b₁) ≤ c₁ * (N ^ 3 * T ^ max b₁ e₁) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT (le_max_left _ _)))
  have k2 : d₁ * (N ^ 3 * T ^ e₁) ≤ d₁ * (N ^ 3 * T ^ max b₁ e₁) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT (le_max_right _ _)))
  have k3 : c₂ * (N ^ 2 * T ^ b₂) ≤ c₂ * (N ^ 2 * T ^ max b₂ e₂) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT (le_max_left _ _)))
  have k4 : d₂ * (N ^ 2 * T ^ e₂) ≤ d₂ * (N ^ 2 * T ^ max b₂ e₂) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT (le_max_right _ _)))
  rw [Nat.add_mul, Nat.add_mul]
  omega

/-- A product with a factor depending on `T` only. -/
theorem sb_mulT {c₁ b₁ c₂ b₂ c b x y : ℕ} (hx : SepB N T c₁ b₁ c₂ b₂ x) (hy : PB N T c 0 b y) :
    SepB N T (c₁ * c) (b₁ + b) (c₂ * c) (b₂ + b) (x * y) := by
  unfold SepB at *; unfold PB at hy
  calc x * y ≤ (c₁ * (N ^ 3 * T ^ b₁) + c₂ * (N ^ 2 * T ^ b₂)) * (c * (N ^ 0 * T ^ b)) := Nat.mul_le_mul hx hy
    _ = c₁ * c * (N ^ 3 * T ^ (b₁ + b)) + c₂ * c * (N ^ 2 * T ^ (b₂ + b)) := by rw [pow_add, pow_add]; ring

theorem sb_Tmul {c₁ b₁ c₂ b₂ c b x y : ℕ} (hy : PB N T c 0 b y) (hx : SepB N T c₁ b₁ c₂ b₂ x) :
    SepB N T (c₁ * c) (b₁ + b) (c₂ * c) (b₂ + b) (y * x) := by
  have h := sb_mulT hx hy
  rwa [Nat.mul_comm x y] at h

/-- Collecting a separated bound at the stated constants and exponents. -/
theorem sb_fin (hT : 1 ≤ T) {c₁ b₁ c₂ b₂ C₁ B₁ C₂ B₂ x : ℕ} (h : SepB N T c₁ b₁ c₂ b₂ x) (h1 : c₁ ≤ C₁)
    (h2 : b₁ ≤ B₁) (h3 : c₂ ≤ C₂) (h4 : b₂ ≤ B₂) : x ≤ C₁ * (N ^ 3 * T ^ B₁) + C₂ * (N ^ 2 * T ^ B₂) := by
  unfold SepB at h
  have k1 : c₁ * (N ^ 3 * T ^ b₁) ≤ C₁ * (N ^ 3 * T ^ B₁) :=
    Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT h2))
  have k2 : c₂ * (N ^ 2 * T ^ b₂) ≤ C₂ * (N ^ 2 * T ^ B₂) :=
    Nat.mul_le_mul h3 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT h4))
  omega

/-- A separated bound from a cubic part and a part of degree at most two. -/
theorem sb_of (hN : 1 ≤ N) {c b c' a' b' x X Y : ℕ} (hX : PB N T c 3 b X) (hY : PB N T c' a' b' Y) (ha : a' ≤ 2)
    (h : x ≤ X + Y) : SepB N T c b c' b' x := by
  have h1 := sb_cube hX
  have h2 := sb_sq hN hY ha
  unfold SepB at *
  simp only [zero_mul, add_zero, zero_add] at h1 h2
  omega

end SepBs

variable (n p : ℕ)

/-- A polynomial size is below `2^{Z_g}`. -/
theorem poly_ltg {c a b x : ℕ} (h : PB (2 ^ n) (Tb n p) c a b x) (hc : c ≤ 2 ^ 200) (ha : a ≤ 3) (hb : b ≤ 20) :
    x < 2 ^ Zg n p := by
  have hT := Tb_ge n p
  have hN : 2 ^ n ≤ 2 ^ Tb n p := N_le_T n p
  have hTT : Tb n p ≤ 2 ^ Tb n p := Nat.lt_two_pow_self.le
  have h1 : (2 ^ n) ^ a ≤ 2 ^ (3 * Tb n p) := by
    calc (2 ^ n) ^ a ≤ (2 ^ Tb n p) ^ a := Nat.pow_le_pow_left hN a
      _ = 2 ^ (Tb n p * a) := by rw [← pow_mul]
      _ ≤ 2 ^ (3 * Tb n p) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h2 : Tb n p ^ b ≤ 2 ^ (20 * Tb n p) := by
    calc Tb n p ^ b ≤ (2 ^ Tb n p) ^ b := Nat.pow_le_pow_left hTT b
      _ = 2 ^ (Tb n p * b) := by rw [← pow_mul]
      _ ≤ 2 ^ (20 * Tb n p) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h3 : x ≤ 2 ^ (200 + 3 * Tb n p + 20 * Tb n p) := by
    calc x ≤ c * ((2 ^ n) ^ a * Tb n p ^ b) := h
      _ ≤ 2 ^ 200 * (2 ^ (3 * Tb n p) * 2 ^ (20 * Tb n p)) := Nat.mul_le_mul hc (Nat.mul_le_mul h1 h2)
      _ = 2 ^ (200 + 3 * Tb n p + 20 * Tb n p) := by rw [← pow_add, ← pow_add, Nat.add_assoc]
  exact lt_Zg n p (h3.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- `m^{13} ≤ 13^{13} 2^m`. -/
theorem pow13_le (m : ℕ) : m ^ 13 ≤ 13 ^ 13 * 2 ^ m := by
  have h1 : m ≤ 13 * (m / 13 + 1) := by omega
  have h2 : m / 13 + 1 ≤ 2 ^ (m / 13) := Nat.lt_two_pow_self
  have h3 : 2 ^ (m / 13 * 13) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self m 13)
  calc m ^ 13 ≤ (13 * (m / 13 + 1)) ^ 13 := Nat.pow_le_pow_left h1 13
    _ = 13 ^ 13 * (m / 13 + 1) ^ 13 := by rw [mul_pow]
    _ ≤ 13 ^ 13 * (2 ^ (m / 13)) ^ 13 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 13)
    _ = 13 ^ 13 * 2 ^ (m / 13 * 13) := by rw [← pow_mul]
    _ ≤ 13 ^ 13 * 2 ^ m := Nat.mul_le_mul_left _ h3

end PrmC

end Gen

end LinearQuerySynthesis
