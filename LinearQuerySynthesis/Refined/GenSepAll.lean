/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenSepD

set_option autoImplicit false

/-!
# The time to construct the refined oracle circuit: the separated estimate

* **`genR_cost_sep`**: for every admissible input matrix `U_in`, the counted generator `genR n p U_in` (whose value is
  the gate list of `AddrM.oracleCircR n p U_in`, `genR_val`) costs at most `2⁶⁷ N³ T⁴ + 2¹²¹ N² T¹⁷` in
  the cost model of `Gen.Basic`, `N = 2^n`, `T = 2000 (n + p + 1)`. The cubic part has `T⁴`; the larger power of `T` is
  confined to the part of degree two in `N`.
* **`genR_cost_sep_fixed`**: for each fixed accuracy `p` there is a constant `C` with cost at most `C N³ (n + 1)⁴`
  (the part of degree two is absorbed with `(n + 1)¹³ ≤ 13¹³ 2^{n+1}`).

`genR_cost_le` (`2¹²¹ N³ T¹⁷`) is kept as stated.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

variable (n p : ℕ)

set_option maxHeartbeats 8000000 in
/-- **The time to construct the refined oracle circuit, separated**: at most `2⁶⁷ N³ T⁴ + 2¹²¹ N² T¹⁷` for every
admissible input matrix. The cubic part comes from the first stage (its program, its compilation at word length
`W_h ≤ 9 T` and its arithmetic on numbers of `Z_g = O(T)` bits) and from the chain and column-word operations
(geometric sums over the levels); the part of degree two in `N` carries the larger power of `T`. -/
theorem genR_cost_sep (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (hA : AddrP.Adm n p Uin) :
    (genR n p Uin).cost ≤ 2 ^ 67 * ((2 ^ n) ^ 3 * Tb n p ^ 4) + 2 ^ 121 * ((2 ^ n) ^ 2 * Tb n p ^ 17) := by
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
    (add4_le (field_costGD n p) (Nat.add_le_add (lvDs_cost n p) (Nat.add_le_add (prog1R_cost_sep n p Uin hA)
    (Nat.add_le_add (p1_c9 n p) (Nat.add_le_add (b0_cost n p) (Nat.add_le_add (shE_cost n p)
    (Nat.add_le_add (sh_cost n p) (Nat.add_le_add (stageT_cost n p) (Nat.add_le_add (wc_cost n p)
    (Nat.add_le_add (wz_cost n p) (Nat.add_le_add (stageC_cost_sep n p) (Nat.add_le_add (rg_cost n p)
    (Nat.add_le_add (stageR_cost n p) (asm_cost_sep n p Uin hA))))))))))))))))).trans ?_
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
  have hX3 : PB (2 ^ n) (Tb n p) (2 ^ 25) 3 0 (2 ^ 25 * (2 ^ n) ^ 3) := by unfold PB; simp
  have S6 := sb_add hT (sb_mulT (sb_cube hX3) hcg) (sb_sq hN (pb_add hN hT (pb_add hN hT
    (pb_mul (pb_add hN hT (hX (2 ^ 34) 2 7) (hX (2 ^ 23) 2 4)) hcg)
    (pb_mul (pb_add hN hT (pb_mul (c 3) hZr) (c 7)) hcBZr)) (pb_mul (c 1747) hog)) (by norm_num))
  have B7 : PB (2 ^ n) (Tb n p) _ _ _ (J n * ((3 * J n + 1) * cg n p + cg n p)) :=
    pb_mul hJ (pb_add hN hT (pb_mul (pb_add hN hT (pb_mul (c 3) hJ) (c 1)) hcg) hcg)
  have B8 : PB (2 ^ n) (Tb n p) _ _ _ (3 * J n * cg n p) := pb_mul (pb_mul (c 3) hJ) hcg
  have B10 : PB (2 ^ n) (Tb n p) _ _ _ (2 ^ 14 * Tb n p ^ 9 + 2 ^ 49 * Tb n p ^ 5) :=
    pb_add hN hT (hpT _ _ le_rfl) (hpT _ _ le_rfl)
  have B11 : PB (2 ^ n) (Tb n p) _ _ _ (6101 * og n p + 2 ^ 28 * Tb n p ^ 2 * cg n p) :=
    pb_add hN hT (pb_mul (c 6101) hog) (pb_mul (hpT (2 ^ 28) 2 le_rfl) hcg)
  have B13 : PB (2 ^ n) (Tb n p) _ _ _ (2 ^ 41 * Tb n p ^ 4) := hpT _ _ le_rfl
  have hX19 : PB (2 ^ n) (Tb n p) (2 ^ 19) 3 1 (2 ^ 19 * (Tb n p * (2 ^ n) ^ 3)) := by
    unfold PB; rw [pow_one, Nat.mul_comm (Tb n p)]
  have S14 := sb_add hT (sb_mulT (sb_cube hX19) hcg) (sb_sq hN (pb_add hN hT (pb_mul (pb_mul (c 4749) hJ) hog)
    (pb_mul (hX (2 ^ 21) 2 3) hcg)) (by norm_num))
  have SA : SepB (2 ^ n) (Tb n p) (2 ^ 66) 4 (2 ^ 120) 17
      (2 ^ 66 * ((2 ^ n) ^ 3 * Tb n p ^ 4) + 2 ^ 120 * ((2 ^ n) ^ 2 * Tb n p ^ 17)) := le_rfl
  have q : ∀ {c a b x : ℕ}, PB (2 ^ n) (Tb n p) c a b x → a ≤ 2 → SepB (2 ^ n) (Tb n p) 0 0 c b x :=
    fun h ha => sb_sq hN h ha
  exact sb_fin hT (sb_add hT (q B1 (by norm_num)) (sb_add hT (q (pb_mul (c 341) hog) (by norm_num))
    (sb_add hT (q B3 (by norm_num)) (sb_add hT (q B4 (by norm_num)) (sb_add hT (q B5 (by norm_num))
    (sb_add hT S6 (sb_add hT (q B7 (by norm_num)) (sb_add hT (q B8 (by norm_num))
    (sb_add hT (q (pb_mul (c 201) hog) (by norm_num)) (sb_add hT (q B10 (by norm_num))
    (sb_add hT (q B11 (by norm_num)) (sb_add hT (q (pb_mul (c 804) hog) (by norm_num))
    (sb_add hT (q B13 (by norm_num)) (sb_add hT S14 (sb_add hT (q (pb_mul (c 544) hog) (by norm_num))
    (sb_add hT (q (hX (2 ^ 52) 2 10) (by norm_num)) SA))))))))))))))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The time to construct the refined oracle circuit at fixed accuracy, separated**: for each `p` there is a
constant `C` with `cost (genR n p U_in) ≤ C N³ (n + 1)⁴` for every `n` and every admissible input matrix. -/
theorem genR_cost_sep_fixed (p : ℕ) : ∃ C : ℕ, ∀ (n : ℕ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
    AddrP.Adm n p Uin → (genR n p Uin).cost ≤ C * ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by
  refine ⟨2 ^ 67 * (2000 * (p + 1)) ^ 4 + 2 ^ 122 * 13 ^ 13 * (2000 * (p + 1)) ^ 17,
    fun n Uin hA => (genR_cost_sep n p Uin hA).trans ?_⟩
  have hT : Tb n p ≤ 2000 * (p + 1) * (n + 1) := by unfold Tb; nlinarith
  have h4 : Tb n p ^ 4 ≤ (2000 * (p + 1)) ^ 4 * (n + 1) ^ 4 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hT 4
  have h17 : Tb n p ^ 17 ≤ (2000 * (p + 1)) ^ 17 * (n + 1) ^ 17 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hT 17
  have h13 := pow13_le (n + 1)
  have hq : (2 ^ n) ^ 2 * (n + 1) ^ 17 ≤ 2 * 13 ^ 13 * ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by
    calc (2 ^ n) ^ 2 * (n + 1) ^ 17 = (2 ^ n) ^ 2 * (n + 1) ^ 4 * (n + 1) ^ 13 := by ring
      _ ≤ (2 ^ n) ^ 2 * (n + 1) ^ 4 * (13 ^ 13 * 2 ^ (n + 1)) := Nat.mul_le_mul_left _ h13
      _ = 2 * 13 ^ 13 * ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by rw [pow_succ]; ring
  calc 2 ^ 67 * ((2 ^ n) ^ 3 * Tb n p ^ 4) + 2 ^ 121 * ((2 ^ n) ^ 2 * Tb n p ^ 17)
      ≤ 2 ^ 67 * ((2 ^ n) ^ 3 * ((2000 * (p + 1)) ^ 4 * (n + 1) ^ 4)) +
          2 ^ 121 * ((2 ^ n) ^ 2 * ((2000 * (p + 1)) ^ 17 * (n + 1) ^ 17)) := by gcongr
    _ = 2 ^ 67 * (2000 * (p + 1)) ^ 4 * ((2 ^ n) ^ 3 * (n + 1) ^ 4) +
          2 ^ 121 * (2000 * (p + 1)) ^ 17 * ((2 ^ n) ^ 2 * (n + 1) ^ 17) := by ring
    _ ≤ 2 ^ 67 * (2000 * (p + 1)) ^ 4 * ((2 ^ n) ^ 3 * (n + 1) ^ 4) +
          2 ^ 121 * (2000 * (p + 1)) ^ 17 * (2 * 13 ^ 13 * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) := by gcongr
    _ = (2 ^ 67 * (2000 * (p + 1)) ^ 4 + 2 ^ 122 * 13 ^ 13 * (2000 * (p + 1)) ^ 17) *
          ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by ring

end PrmC

end Gen

end LinearQuerySynthesis
