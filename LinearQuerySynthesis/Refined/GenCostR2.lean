/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCostR

set_option autoImplicit false

/-!
# The cost of counted generation: the erasure stage

The parts of the counted erasure stage: the exponents, their powers, the field table `rt`, the constants of the
divisions, the rounds of the decoders, the numbers of entries, the first entries, the data of the levels and the
program (with the bounds of its environments and of the operations of its decoders and row-word blocks).
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

variable (n p : ℕ)

theorem LZ : 0 + L n p < 2 ^ Zg n p := by
  have := lt_Zg n p (show L n p ≤ 2 ^ (12000 * Tb n p) from
    (show L n p ≤ Tb n p by have := L_le_T n p; omega).trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) (by have := Tb_ge n p; omega))))
  omega

theorem L1Z : 0 + (L n p + 1) < 2 ^ Zg n p := by
  have := lt_Zg n p (show L n p + 1 ≤ 2 ^ (12000 * Tb n p) from
    (show L n p + 1 ≤ Tb n p from L_le_T n p).trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) (by have := Tb_ge n p; omega))))
  omega

theorem T_le11 {x : ℕ} (h : x ≤ Tb n p) : x ≤ 2 ^ (11000 * Tb n p) :=
  h.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-! ### The exponents and their powers -/

theorem eu_cost : (euLC (L n p)).cost ≤ L n p * ((3 * Zg n p + 5) * cg n p + cg n p) := by
  have hT := Tb_ge n p
  have hL := L_le_T n p
  refine mapC_cost_le _ (one_le_Zg n p) 0 _ (LZ n p) fun u _ hu => ?_
  simp only [cost_bind, addN_cost, addN_val, divN_cost, divN_val, subN_cost, subN_val]
  have hq : L n p / (u + 1) ≤ L n p := Nat.div_le_self _ _
  have hsz : (L n p / (u + 1)).size ≤ L n p := (Nat.size_le_size hq).trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  have c1 := cN_le_cg n p (T_le11 n p (show u ≤ Tb n p by omega)) (T_le11 n p (show 1 ≤ Tb n p by omega))
  have c2 := cN_le_cg n p (T_le11 n p (show L n p ≤ Tb n p by omega)) (T_le11 n p (show u + 1 ≤ Tb n p by omega))
  have c3 := sizeC_cost_le (Z := Zg n p) (w := L n p / (u + 1)) (by unfold Zg; omega)
    (lt_Zg n p ((hq.trans (show L n p ≤ Tb n p by omega)).trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega)))))
  rw [sizeC_val] at *
  have c4 := cN_le_cg n p (T_le11 n p (show (L n p / (u + 1)).size ≤ Tb n p by omega))
    (T_le11 n p (show 1 ≤ Tb n p by omega))
  have c5 := cN_le_cg n p (T_le11 n p (show (L n p / (u + 1)).size - 1 ≤ Tb n p by omega))
    (T_le11 n p (show 1 ≤ Tb n p by omega))
  have e : (3 * Zg n p + 5) * cg n p = (3 * Zg n p + 1) * cg n p + 4 * cg n p := by ring
  rw [e]
  have c3' : (sizeC (L n p / (u + 1))).cost ≤ (3 * Zg n p + 1) * cg n p := c3
  omega

theorem peu_cost : (mapC (fun u => do
    let x ← pw2C ((List.map (fun u => eu (L n p) (u + 1)) (List.range (L n p))).getD u 0)
    pure (x : ℤ)) 0 (L n p)).cost ≤ L n p * (9 * Tb n p * cg n p + cg n p) := by
  have hT := Tb_ge n p
  refine mapC_cost_le _ (one_le_Zg n p) 0 _ (LZ n p) fun u _ hu => ?_
  have hu' : u < L n p := by omega
  simp only [cost_bind, cost_pure, Nat.add_zero, getD_map_range _ _ hu']
  have he : eu (L n p) (u + 1) ≤ 9 * Tb n p :=
    (Bin.eu_le_estar (by omega) (by omega)).trans ((GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (U_le9 n p))
  exact (pw2C_cost_le _).trans (Nat.mul_le_mul he (cB_le_cg n p (by unfold Zg; omega)))

theorem rt_cost : (tabC (GenS.FieldC.rtC (GenS.FieldC.fM n) (GenS.FieldC.fS n) (GenS.FieldC.fP n) (fieldDeg n))
    (fieldDeg n * fieldDeg n * fieldDeg n)).cost ≤ fieldDeg n * fieldDeg n * fieldDeg n * (10 * Yc n p + cg n p) := by
  have hT := Tb_ge n p
  have hm := m_le_T n p
  have hk : fieldDeg n * fieldDeg n * fieldDeg n ≤ 2 ^ (3 * Tb n p) := by
    have : fieldDeg n * fieldDeg n * fieldDeg n ≤ Tb n p * Tb n p * 2 ^ Tb n p :=
      Nat.mul_le_mul (Nat.mul_le_mul hm hm) (hm.trans Nat.lt_two_pow_self.le)
    exact T2N_le n p _ this
  refine mapC_cost_le _ (one_le_Zg n p) 0 _ (kZg n p hk) fun x _ hx => ?_
  simp only [cost_bind, cost_pure, Nat.add_zero]
  have hfS := fS_eq n
  exact GenS.FieldC.rtC_cost_le (fM_ne n) (fZ n p) (one_le_fieldDeg n)
    (by show fieldDeg n < GenS.FieldC.fS n; omega) (by omega) (by have := TZc n p (x := x) (by omega); omega)

theorem tD_le : AddrR.tD n p ≤ 127 * Tb n p := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ := GateX.env n p
  have hU := U_le9 n p
  have hT := Tb_ge n p
  unfold AddrR.tD AddrR.Aq
  omega

theorem mg_cost : (mgLC (AddrR.tD n p) (L n p)).cost ≤ AddrR.tD n p * cb n p + L n p * (3 * cb n p + cb n p) := by
  have hT := Tb_ge n p
  have htD := tD_le n p
  have hZ0 : 127 * Tb n p + 1 < Z0 n p := by
    unfold Z0
    have : Tb n p ^ 4 = Tb n p * Tb n p ^ 3 := by ring
    have : 129 ≤ Tb n p ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 6 ≤ Tb n p by omega) 3)
    nlinarith
  refine mgLC_cost n p (by omega) ?_
  have h1 : 2 ^ AddrR.tD n p ≤ 2 ^ (127 * Tb n p) := Nat.pow_le_pow_right (by norm_num) htD
  have h2 : L n p < 2 ^ (127 * Tb n p) := by
    have := L_le_T n p
    exact lt_of_lt_of_le (show L n p < 2 ^ Tb n p from lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3 : 2 ^ (127 * Tb n p) + 2 ^ (127 * Tb n p) ≤ 2 ^ Z0 n p := by
    have : 2 ^ (127 * Tb n p) + 2 ^ (127 * Tb n p) = 2 ^ (127 * Tb n p + 1) := by rw [pow_succ]; ring
    rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem tb_cost : (pw2C (AddrR.tD n p)).cost ≤ AddrR.tD n p * cg n p :=
  (pw2C_cost_le _).trans (Nat.mul_le_mul_left _ (cB_le_cg n p (by have := tD_le n p; unfold Zg; omega)))

/-! ### The rounds of the decoders -/

theorem nRd_leM {i j : ℕ} (hi : i ≤ J n) (hj : j ≤ Tb n p) : (dP0 n p i).nRd j ≤ Mg n p :=
  le_Mg_of_meets n p (nRd_meets n p hi hj) (by decide) (by decide)

theorem rds_cost_i {i : ℕ} (hi : i < J n) :
    (rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)).cost ≤
      (L n p + 1) * (246 * og n p + cg n p) + (L n p + 1) * (cg n p + cg n p) := by
  have hT := Tb_ge n p
  have hL := L_le_T n p
  have hrd : (mapC (fun j => evalLC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++ [j]) rdE) 0 (L n p + 1)).val =
      (List.range (L n p + 1)).map fun j => [(dP0 n p i).tt j, (dP0 n p i).nRd j, (dP0 n p i).oD j 0] := by
    rw [mapC_val0]
    refine List.map_congr_left fun j _ => ?_
    rw [evalLC_val, aMro_eq n p hi.le, rdE_val]
  simp only [rdsC, cost_bind, cost_pure, hrd, Nat.add_zero]
  have c1 : (mapC (fun j => evalLC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++ [j]) rdE) 0 (L n p + 1)).cost ≤
      (L n p + 1) * (246 * og n p + cg n p) := by
    refine mapC_cost_le _ (one_le_Zg n p) 0 _ (L1Z n p) fun j _ hj => ?_
    rw [aMro_eq n p hi.le]
    have h := aeG_cost n p (atomsRd n p (i := i) (j := j) hi.le (by omega)) rdE_wfG rdE_mxG
    rwa [rdE_opsG] at h
  have c2 : (recC (fun j x => addN x (((List.map (fun j => [(dP0 n p i).tt j, (dP0 n p i).nRd j,
      (dP0 n p i).oD j 0]) (List.range (L n p + 1))).getD j []).getD 1 0)) 0 0 (L n p + 1)).cost ≤
      (L n p + 1) * (cg n p + cg n p) := by
    have h0 : (0 : ℕ) = (dP0 n p i).oRd 0 := rfl
    rw [h0]
    refine recC_cost_le' _ (dP0 n p i).oRd (one_le_Zg n p) 0 _ (L1Z n p) (fun j _ hj => ?_) (fun j _ hj => ?_)
    · simp only [addN_val, getD_map_range _ _ (show j < L n p + 1 by omega), List.getD_cons_zero,
        List.getD_cons_succ]
      rfl
    · simp only [addN_cost, getD_map_range _ _ (show j < L n p + 1 by omega), List.getD_cons_zero,
        List.getD_cons_succ]
      exact cN_le_cg n p (Mg_le11 n p ((oRd_le_L n p (by omega)).trans (oRdL_leM n p hi.le)))
        (Mg_le11 n p (nRd_leM n p hi.le (by omega)))
  omega

theorem rds_cost : (mapC (fun i => rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)) 0 (J n)).cost ≤
    J n * ((L n p + 1) * (246 * og n p + cg n p) + (L n p + 1) * (cg n p + cg n p) + cg n p) :=
  mapC_cost_le _ (one_le_Zg n p) 0 (J n) (JZ' n p) fun i _ hi => rds_cost_i n p (by omega)

theorem rds_get {i : ℕ} (hi : i < J n) :
    (mapC (fun i => rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)) 0 (J n)).val.getD i ([], []) =
      (rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)).val := by
  rw [mapC_val0, getD_map_range _ _ hi]

theorem nes_cost : (mapC (fun i => evalLC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++
    [(((mapC (fun i => rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)) 0 (J n)).val.getD i
      ([], [])).2).getD (L n p + 1) 0]) rowNE) 0 (J n)).cost ≤ J n * (140 * og n p + cg n p) := by
  refine mapC_cost_le _ (one_le_Zg n p) 0 (J n) (JZ' n p) fun i _ hi => ?_
  have hi' : i < J n := by omega
  rw [rds_get n p hi', rdsC_val hi'.le, aMro_eq n p hi'.le, getD_map_range _ _ (by omega)]
  have h := aeG_cost n p (atomsRN n p hi'.le) rowNE_wfG rowNE_mxG
  rwa [rowNE_opsG] at h

theorem ocR_leM {i : ℕ} (hi : i ≤ J n) : AddrR.oc n p i ≤ Mg n p :=
  le_Mg_of_meets n p (ocR_meets n p hi) (by decide) (by decide)

theorem nER_leM {i : ℕ} (hi : i ≤ J n) : AddrR.nE n p i ≤ Mg n p :=
  le_Mg_of_meets n p (nER_meets n p hi) (by decide) (by decide)

theorem ocsR_cost : (recC (fun i x => addN x ((((List.range (J n)).map fun i => [AddrR.nE n p i]).getD i
    []).getD 0 0)) 0 (AddrR.nIn n p) (J n)).cost ≤ J n * (cg n p + cg n p) := by
  have h0 : AddrR.nIn n p = AddrR.oc n p 0 := rfl
  rw [h0]
  refine recC_cost_le' _ (AddrR.oc n p) (one_le_Zg n p) 0 (J n) (JZ' n p) (fun j _ hj => ?_) (fun j _ hj => ?_)
  · simp only [addN_val, getD_map_range _ _ (show j < J n by omega), List.getD_cons_zero]; rfl
  · simp only [addN_cost, getD_map_range _ _ (show j < J n by omega), List.getD_cons_zero]
    exact cN_le_cg n p (Mg_le11 n p (ocR_leM n p (by omega))) (Mg_le11 n p (nER_leM n p (by omega)))

theorem lvs_cost : (mapC (fun i => rowLvC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i)
    ((List.map (AddrR.oc n p) (List.range (J n + 1))).getD i 0) (AddrR.WR n p)
    ((mapC (fun i => rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)) 0 (J n)).val.getD i ([], [])).1
    ((mapC (fun i => rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)) 0 (J n)).val.getD i ([], [])).2
    (L n p) (fieldDeg n) (GenS.FieldC.fM n) (GenS.FieldC.fS n) (GenS.FieldC.fP n) (shVR n p).pw (peuV n p)
    (rtV n) (eusV n p)) 0 (J n)).cost ≤ J n * (3602 * og n p + 2 ^ 31 * ((2 ^ n) ^ 2 * Tb n p ^ 7) + cg n p) := by
  refine mapC_cost_le _ (one_le_Zg n p) 0 (J n) (JZ' n p) fun i _ hi => ?_
  have hi' : i < J n := by omega
  rw [rds_get n p hi', getD_map_range _ _ (by omega)]
  exact rowLv_cost n p hi'

theorem rep_cost {α : Type} (x : α) : (repC (J n) x).cost ≤ J n * cg n p := by
  show J n * cN (J n) 1 ≤ _
  exact Nat.mul_le_mul_left _ (cN_le_cB (JZ_lt n p) (Nat.one_lt_two_pow (by unfold Zg; omega)))

end PrmC

end Gen

end LinearQuerySynthesis
