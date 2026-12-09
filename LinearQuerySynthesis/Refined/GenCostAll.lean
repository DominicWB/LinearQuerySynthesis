/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCostA5

set_option autoImplicit false

/-!
# The time to construct the refined oracle circuit at fixed accuracy

* **`genR_cost_le`**: for every admissible input matrix `U_in`, the counted generator `genR n p U_in` (whose value is
  the gate list of `AddrM.oracleCircR n p U_in`, `genR_val`) costs at most `2¹²¹ N³ T¹⁷` in the cost model of `Gen.Basic`
  (arithmetic charged by operand size), with `N = 2^n` and `T = 2000 (n + p + 1)`. The cost covers reading the matrix, the schedule, the field, the
  data of the levels, the four stage programs with their numbers, tables and source maps, and the assembly.
* **`genR_cost_fixed`**: for each fixed accuracy `p` there is a constant `C` with cost at most `C N³ (n + 1)¹⁷`.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

variable (n p : ℕ)

theorem add4_le {a b c d r A B : ℕ} (h : a + b + c + d ≤ A) (hr : r ≤ B) : a + (b + (c + (d + r))) ≤ A + B := by
  omega

set_option maxHeartbeats 8000000 in
/-- **The time to construct the refined oracle circuit**: at most `2¹²¹ N³ T¹⁷` for every admissible input
matrix. -/
theorem genR_cost_le (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (hA : AddrP.Adm n p Uin) :
    (genR n p Uin).cost ≤ 2 ^ 121 * ((2 ^ n) ^ 3 * Tb n p ^ 17) := by
  have hsm : smallE.map (AE.eval [n, p, J n]) = sms n p := rfl
  have hds : (mapC (lvDataC n p (J n) (d₀ n) (sLs n) (dLs n) (L n p) (fieldDeg n) (modulus n) (modulus n).size
      (2 ^ ((modulus n).size - 1))) 0 (J n)).val = lvDs n p := by
    rw [mapC_val0]; rfl
  have hs1 : (sLs n).getD 1 0 = s n 1 := by rw [sLs, getD_map_range _ _ (by omega)]
  have hsm0 : (sms n p).getD 0 0 = L n p := by rw [sms, smallE_val]; rfl
  have hsm1 : (sms n p).getD 1 0 = fieldDeg n := by rw [sms, smallE_val]; rfl
  have hsm7 : (sms n p).getD 7 0 = Bin.PrmB.Wh n p := by rw [sms, smallE_val]; rfl
  have hmod : (GenS.FieldC.findIrrGD (fieldDeg n)).val = modulus n := GenS.FieldC.findIrrGD_val _
  have haT : [n, p, J n, d₀ n, s n 1] = aT n p := rfl
  have hb0 : (bLC (lvDs n p) (J n) 0).val = AddrT.b0 n p := bLC_val n p (J n) le_rfl 0
  have hwc : wcE.map (AE.eval [n, p, J n]) = [AddrC.WC n p, AddrR.WR n p, Bin.PrmB.bZ n p, estar (L n p)] :=
    wcE_val n p
  have hrg : rgE.map (AE.eval [n, p, J n]) = rgs n p := rfl
  have hg2 : (gls n p).getD 2 0 = AddrP.nIn n p := by rw [gls_eq]; rfl
  have hg26 : (gls n p).getD 26 0 = AddrP.outPos n p := by rw [gls_eq]; rfl
  simp only [genR, cost_bind, st1C_val, evalLC_val, hsm, radsC_val, hsm0, hsm1, hsm7, hmod, sizeC_val,
    subN_val, pw2C_val, hds, prog1R_val, tn3_val, hb0, shRC_val, hs1, haT, stageTR_val, hwc, hrg,
    List.getD_cons_zero, List.getD_cons_succ, rootNumC_val, stageCR_val, stageRR_val, hg2, hg26]
  refine (Nat.add_le_add (st1_cost n p) (Nat.add_le_add (small_cost n p) (Nat.add_le_add (rads_cost n p)
    (add4_le (field_costGD n p) (Nat.add_le_add (lvDs_cost n p) (Nat.add_le_add (prog1R_cost n p Uin hA)
    (Nat.add_le_add (p1_c9 n p) (Nat.add_le_add (b0_cost n p) (Nat.add_le_add (shE_cost n p)
    (Nat.add_le_add (sh_cost n p) (Nat.add_le_add (stageT_cost n p) (Nat.add_le_add (wc_cost n p)
    (Nat.add_le_add (wz_cost n p) (Nat.add_le_add (stageC_cost n p) (Nat.add_le_add (rg_cost n p)
    (Nat.add_le_add (stageR_cost n p) (asm_cost n p Uin hA))))))))))))))))).trans ?_
  have hT0 := Tb_ge n p
  have hN := one_le_N n
  have hT := one_le_T n p
  have hpT : ∀ {x : ℕ} (c b : ℕ), x ≤ c * Tb n p ^ b → PB (2 ^ n) (Tb n p) c 0 b x := fun c b h => by
    unfold PB; simpa using h
  have c : ∀ k, PB (2 ^ n) (Tb n p) k 0 0 k := fun k => pb_const le_rfl
  have hX : ∀ c a b, PB (2 ^ n) (Tb n p) c a b (c * ((2 ^ n) ^ a * Tb n p ^ b)) := fun _ _ _ => le_rfl
  have hNN : PB (2 ^ n) (Tb n p) 1 1 0 (2 ^ n) := pb_N le_rfl
  have hTT : PB (2 ^ n) (Tb n p) 1 0 1 (Tb n p) := pb_T (by omega)
  have hJ : PB (2 ^ n) (Tb n p) 1 0 1 (J n) := pb_T (by have := J_le_T n p; omega)
  have hog : PB (2 ^ n) (Tb n p) (2 ^ 39) 0 3 (og n p) := hpT _ _ (og_le n p)
  have hcg : PB (2 ^ n) (Tb n p) (2 ^ 32) 0 2 (cg n p) := hpT _ _ (cg_le n p)
  have hZg : PB (2 ^ n) (Tb n p) 12016 0 1 (Zg n p) := pb_T (by unfold Zg; omega)
  have hZr : PB (2 ^ n) (Tb n p) 14016 0 4 (Zr n p) := hpT _ _ (by
    have : 1 ≤ Tb n p ^ 4 := Nat.one_le_pow _ _ (by omega)
    unfold Zr; omega)
  have hcBZr : PB (2 ^ n) (Tb n p) (2 ^ 32) 0 8 (cB (Zr n p)) := hpT _ _ (cBZr_le n p)
  have B1 : PB (2 ^ n) (Tb n p) _ _ _ (2 ^ 10 * Tb n p ^ 9) := hpT _ _ le_rfl
  have B3 : PB (2 ^ n) (Tb n p) _ _ _ (2 ^ 17 * Tb n p ^ 2 * cg n p + 1458 * Tb n p ^ 3 * cB (Zr n p)) :=
    pb_add hN hT (pb_mul (hpT (2 ^ 17) 2 le_rfl) hcg) (pb_mul (hpT 1458 3 le_rfl) hcBZr)
  have B4 : PB (2 ^ n) (Tb n p) _ _ _ (2 ^ 18 * ((2 ^ n) ^ 2 * Tb n p ^ 4) + (3 * Zg n p + 3 + Tb n p) * cg n p) :=
    pb_add hN hT (hX _ _ _) (pb_mul (pb_add hN hT (pb_add hN hT (pb_mul (c 3) hZg) (c 3)) hTT) hcg)
  have B5 : PB (2 ^ n) (Tb n p) _ _ _
      (J n * (1100 * og n p + 2 ^ 41 * Tb n p ^ 4 + 2 ^ 47 * (2 ^ n * Tb n p ^ 7) + cg n p)) :=
    pb_mul hJ (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_mul (c 1100) hog) (hpT (2 ^ 41) 4 le_rfl))
      (pb_mul (c (2 ^ 47)) (pb_mul hNN (pb_pow hTT 7)))) hcg)
  have B6 : PB (2 ^ n) (Tb n p) _ _ _ ((2 ^ 34 * ((2 ^ n) ^ 2 * Tb n p ^ 7) + 2 ^ 25 * ((2 ^ n) ^ 3 * Tb n p ^ 4)) *
      cg n p + (3 * Zr n p + 7) * cB (Zr n p) + 1747 * og n p) :=
    pb_add hN hT (pb_add hN hT (pb_mul (pb_add hN hT (hX _ _ _) (hX _ _ _)) hcg)
      (pb_mul (pb_add hN hT (pb_mul (c 3) hZr) (c 7)) hcBZr)) (pb_mul (c 1747) hog)
  have B7 : PB (2 ^ n) (Tb n p) _ _ _ (J n * ((3 * J n + 1) * cg n p + cg n p)) :=
    pb_mul hJ (pb_add hN hT (pb_mul (pb_add hN hT (pb_mul (c 3) hJ) (c 1)) hcg) hcg)
  have B8 : PB (2 ^ n) (Tb n p) _ _ _ (3 * J n * cg n p) := pb_mul (pb_mul (c 3) hJ) hcg
  have B10 : PB (2 ^ n) (Tb n p) _ _ _ (2 ^ 14 * Tb n p ^ 9 + 2 ^ 49 * Tb n p ^ 5) :=
    pb_add hN hT (hpT _ _ le_rfl) (hpT _ _ le_rfl)
  have B11 : PB (2 ^ n) (Tb n p) _ _ _ (6101 * og n p + 2 ^ 28 * Tb n p ^ 2 * cg n p) :=
    pb_add hN hT (pb_mul (c 6101) hog) (pb_mul (hpT (2 ^ 28) 2 le_rfl) hcg)
  have B13 : PB (2 ^ n) (Tb n p) _ _ _ (2 ^ 41 * Tb n p ^ 4) := hpT _ _ le_rfl
  have B14 : PB (2 ^ n) (Tb n p) _ _ _ (4749 * J n * og n p + 2 ^ 27 * ((2 ^ n) ^ 3 * Tb n p ^ 3) * cg n p) :=
    pb_add hN hT (pb_mul (pb_mul (c 4749) hJ) hog) (pb_mul (hX _ _ _) hcg)
  exact pb_fin hN hT (pb_add hN hT B1 (pb_add hN hT (pb_mul (c 341) hog) (pb_add hN hT B3 (pb_add hN hT B4
    (pb_add hN hT B5 (pb_add hN hT B6 (pb_add hN hT B7 (pb_add hN hT B8 (pb_add hN hT (pb_mul (c 201) hog)
    (pb_add hN hT B10 (pb_add hN hT B11 (pb_add hN hT (pb_mul (c 804) hog) (pb_add hN hT B13 (pb_add hN hT B14
    (pb_add hN hT (pb_mul (c 544) hog) (pb_add hN hT (hX (2 ^ 52) 2 10) (hX (2 ^ 120) 3 17)))))))))))))))))
    (by norm_num) (by norm_num) (by norm_num)

/-- **The time to construct the refined oracle circuit at fixed accuracy**: for each `p` there is a constant `C`
with `cost (genR n p U_in) ≤ C N³ (n + 1)¹⁷` for every `n` and every admissible input matrix. -/
theorem genR_cost_fixed (p : ℕ) : ∃ C : ℕ, ∀ (n : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
    AddrP.Adm n p Uin → (genR n p Uin).cost ≤ C * ((2 ^ n) ^ 3 * (n + 1) ^ 17) := by
  refine ⟨2 ^ 121 * (2000 * (p + 1)) ^ 17, fun n Uin hA => (genR_cost_le n p Uin hA).trans ?_⟩
  have hT : Tb n p ≤ 2000 * (p + 1) * (n + 1) := by unfold Tb; nlinarith
  have h1 : Tb n p ^ 17 ≤ (2000 * (p + 1) * (n + 1)) ^ 17 := Nat.pow_le_pow_left hT 17
  calc 2 ^ 121 * ((2 ^ n) ^ 3 * Tb n p ^ 17) ≤ 2 ^ 121 * ((2 ^ n) ^ 3 * (2000 * (p + 1) * (n + 1)) ^ 17) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
    _ = 2 ^ 121 * (2000 * (p + 1)) ^ 17 * ((2 ^ n) ^ 3 * (n + 1) ^ 17) := by ring

end PrmC

end Gen

end LinearQuerySynthesis
