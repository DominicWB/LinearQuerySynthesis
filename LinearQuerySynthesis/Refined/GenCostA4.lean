/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCostA3

set_option autoImplicit false

/-!
# The cost of the counted assembly

**The counted assembly of the four stages costs at most `2¹²⁰ N³ T¹⁷`**: `GenX.asmC_cost_stages` at the bound
`Z_a = 21000 T²` of the word sizes, with the entries of the four programs small, their circuits well formed, their
source maps reading words of the first stage and all their sizes polynomial.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

variable (n p : ℕ)

/-- The number size of the assembly. -/
abbrev Za : ℕ := 21000 * Tb n p ^ 2

theorem Zg_le_Za : Zg n p ≤ Za n p := by
  have hT := Tb_ge n p
  have : 2000 * Tb n p ≤ Tb n p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hT
  unfold Zg Za; omega

theorem cBZa_le : cB (Za n p) ≤ 2 ^ 33 * Tb n p ^ 4 := by
  have hT := Tb_ge n p
  have h1 : 2 * Za n p + 1 ≤ 42001 * Tb n p ^ 2 := by
    have : 1 ≤ Tb n p ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold Za; omega
  have h2 := Nat.pow_le_pow_left h1 2
  unfold cB
  calc 4 * (2 * Za n p + 1) ^ 2 ≤ 4 * (42001 * Tb n p ^ 2) ^ 2 := Nat.mul_le_mul_left _ h2
    _ = 7056336004 * Tb n p ^ 4 := by ring
    _ ≤ 2 ^ 33 * Tb n p ^ 4 := Nat.mul_le_mul_right _ (by norm_num)

theorem cBZr_le : cB (Zr n p) ≤ 2 ^ 32 * Tb n p ^ 8 := by
  have hT := Tb_ge n p
  have h1 : 2 * Zr n p + 1 ≤ 28033 * Tb n p ^ 4 := by
    have : 1 ≤ Tb n p ^ 4 := Nat.one_le_pow _ _ (by omega)
    unfold Zr; omega
  have h2 := Nat.pow_le_pow_left h1 2
  unfold cB
  calc 4 * (2 * Zr n p + 1) ^ 2 ≤ 4 * (28033 * Tb n p ^ 4) ^ 2 := Nat.mul_le_mul_left _ h2
    _ = 3143396356 * Tb n p ^ 8 := by ring
    _ ≤ 2 ^ 32 * Tb n p ^ 8 := Nat.mul_le_mul_right _ (by norm_num)

/-- A polynomial size is below `2^{Z_a}`. -/
theorem poly_lt {c a b x : ℕ} (h : PB (2 ^ n) (Tb n p) c a b x) (hc : c ≤ 2 ^ 200) (ha : a ≤ 3) (hb : b ≤ 20) :
    x < 2 ^ Za n p := by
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
  refine lt_of_le_of_lt h3 (Nat.pow_lt_pow_right (by norm_num) ?_)
  have : Tb n p ≤ Tb n p ^ 2 := Nat.le_self_pow (by norm_num) _
  unfold Za; nlinarith

/-- A polynomial size is at most `M_g`. -/
theorem poly_le_Mg {c a b x : ℕ} (h : PB (2 ^ n) (Tb n p) c a b x) (hc : c ≤ 2 ^ 200) (ha : a ≤ 3)
    (hb : b ≤ 20) : x ≤ Mg n p := by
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
  calc x ≤ c * ((2 ^ n) ^ a * Tb n p ^ b) := h
    _ ≤ 2 ^ 200 * (2 ^ (3 * Tb n p) * 2 ^ (20 * Tb n p)) := Nat.mul_le_mul hc (Nat.mul_le_mul h1 h2)
    _ = 2 ^ (200 + 3 * Tb n p + 20 * Tb n p) := by rw [← pow_add, ← pow_add, Nat.add_assoc]
    _ ≤ Mg n p := pow_le_Mg n p (by omega)

theorem Mg_lt_Za : 183 * Mg n p ^ 3 < 2 ^ Za n p := by
  have hT := Tb_ge n p
  have h : 183 * Mg n p ^ 3 < 2 ^ (6000 * Tb n p + 8) := by
    have e : Mg n p ^ 3 = 2 ^ (6000 * Tb n p) := by rw [Mg, ← pow_mul]; ring_nf
    rw [e, pow_add]
    have : 0 < 2 ^ (6000 * Tb n p) := by positivity
    nlinarith
  refine lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) ?_)
  have : Tb n p ≤ Tb n p ^ 2 := Nat.le_self_pow (by norm_num) _
  unfold Za; nlinarith

/-! ### The first stage as a circuit -/

/-- **The words of the variables of the first stage lie below the end of its circuit.** -/
theorem prog1_below (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (hA : AddrP.Adm n p Uin) :
    ∀ u < AddrP.nIn n p + (AddrP.prog n p (AddrP.Mtop n p Uin)).length,
      Below (AddrP.nIn n p * Bin.PrmB.Wh n p + (XC.xwcirc (Bin.PrmB.Wh n p) (AddrP.nIn n p)
        (XC.xletsProg (AddrP.nIn n p) (AddrP.prog n p (AddrP.Mtop n p Uin)))).length)
        (XC.xwout (Bin.PrmB.Wh n p) (AddrP.nIn n p) (XC.xletsProg (AddrP.nIn n p) (AddrP.prog n p (AddrP.Mtop n p Uin)))
          (XC.xletsReg (AddrP.nIn n p) (AddrP.prog n p (AddrP.Mtop n p Uin)) u)) := by
  obtain ⟨a⟩ : Nonempty (Fin (Bin.PrmB.width n p) → ZMod 2) := ⟨fun _ => 0⟩
  exact XC.xletCirc_below AddrM.Wh_pos (AddrP.prog_ok' hA)
    (fun u hu => by rw [AddrP.G_inp a hu]; exact AddrP.inp_range a u) (AddrP.G_fix a hA) (AddrP.prog_allIn a hA)

end PrmC

end Gen

end LinearQuerySynthesis
