/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCostR3

set_option autoImplicit false

/-!
# The cost of the counted erasure stage

**The counted erasure stage costs at most `2⁵² N² T¹⁰`**, `N = 2^n` and `T = Tb n p`: the sum of the costs of its
exponents, field table, division constants, decoder rounds, numbers of entries, first entries, level data, copies
and program.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

variable (n p : ℕ)

set_option maxHeartbeats 4000000 in
/-- **The cost of the counted erasure stage.** -/
theorem stageR_cost : (stageRR n p (J n) (d₀ n) (sLs n) (dLs n) (gls n p) (rgs n p) (L n p) (fieldDeg n)
    (GenS.FieldC.fM n) (GenS.FieldC.fS n) (GenS.FieldC.fP n) (shVR n p)).cost ≤
    2 ^ 52 * ((2 ^ n) ^ 2 * Tb n p ^ 10) := by
  have hrg : rgs n p = [AddrR.WR n p, AddrR.tD n p, AddrR.nIn n p, AddrR.nB n p, AddrR.KMr n p] := rgE_val n p
  have hpeu : (mapC (fun u => do
      let x ← pw2C ((eusV n p).getD u 0)
      pure (x : ℤ)) 0 (L n p)).val = peuV n p := by
    rw [mapC_val0]
    refine List.map_congr_left fun u hu => ?_
    rw [List.mem_range] at hu
    simp only [val_bind, val_pure, pw2C_val, eusV, getD_map_range _ _ hu]
  have hnes : (mapC (fun i => evalLC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++
      [(((mapC (fun i => rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)) 0 (J n)).val.getD i
        ([], [])).2).getD (L n p + 1) 0]) rowNE) 0 (J n)).val = (List.range (J n)).map fun i => [AddrR.nE n p i] := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [mapC_val0, getD_map_range _ _ hi, rdsC_val (le_of_lt hi), evalLC_val, aMro_eq n p (by omega),
      getD_map_range _ _ (by omega)]
    exact rowNE_val n p i
  set lvsV := (List.range (J n)).map fun i => (rowLvC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (AddrR.oc n p i)
    (AddrR.WR n p) (rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)).val.1
    (rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)).val.2 (L n p) (fieldDeg n) (GenS.FieldC.fM n)
    (GenS.FieldC.fS n) (GenS.FieldC.fP n) (shVR n p).pw (peuV n p) (rtV n) (eusV n p)).val with hlvsV
  have hlvs : (mapC (fun i => rowLvC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i)
      (((List.range (J n + 1)).map (AddrR.oc n p)).getD i 0) (AddrR.WR n p)
      ((mapC (fun i => rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)) 0 (J n)).val.getD i ([], [])).1
      ((mapC (fun i => rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)) 0 (J n)).val.getD i ([], [])).2
      (L n p) (fieldDeg n) (GenS.FieldC.fM n) (GenS.FieldC.fS n) (GenS.FieldC.fP n) (shVR n p).pw (peuV n p)
      (rtV n) (eusV n p)) 0 (J n)).val = lvsV := by
    rw [mapC_val0, hlvsV]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [getD_map_range _ _ (by omega), mapC_val0, getD_map_range _ _ hi]
  have hlp : lvsV.map RowLv.lp = (List.range (J n)).map (GenS.prmRP n p (AddrR.WR n p)) := by
    rw [hlvsV, List.map_map]
    exact List.map_congr_left fun i hi => (rowLvC_val (List.mem_range.1 hi)).1
  have hlr : lvsV.map RowLv.lr = (List.range (J n)).map (GenS.prmRB n p (AddrR.WR n p)) := by
    rw [hlvsV, List.map_map]
    exact List.map_congr_left fun i hi => (rowLvC_val (List.mem_range.1 hi)).2.1
  have hsel : lvsV.map RowLv.sel = GenS.tabRF n p := by
    rw [hlvsV, List.map_map]
    exact List.map_congr_left fun i hi => (rowLvC_val (List.mem_range.1 hi)).2.2.1
  have hmg : List.replicate (J n) ((List.range (L n p)).map fun j => RowT.mg (AddrR.tD n p) (j + 1)) =
      (List.range (J n)).map fun i => RowT.mgL (AddrR.rP n p (AddrR.WR n p) i) := by
    rw [show (fun i => RowT.mgL (AddrR.rP n p (AddrR.WR n p) i)) =
      fun _ => (List.range (L n p)).map fun j => RowT.mg (AddrR.tD n p) (j + 1) from rfl, List.map_const',
      List.length_range]
  have htb : List.replicate (J n) (2 ^ AddrR.tD n p) =
      (List.range (J n)).map fun i => 2 ^ (AddrR.rP n p (AddrR.WR n p) i).tD := by
    rw [show (fun i => 2 ^ (AddrR.rP n p (AddrR.WR n p) i).tD) = fun _ => 2 ^ AddrR.tD n p from rfl,
      List.map_const', List.length_range]
  have hf : [(gls n p).getD 3 0, J n] = GenS.prmRF n p := by rw [gls_eq]; rfl
  -- the bounds of the program
  have hEd : ∀ i < J n, EnvB (GenS.envDL ((lvsV.map RowLv.ld).getD i []) ((lvsV.map RowLv.tz).getD i [])
      ((lvsV.map RowLv.tn).getD i [])) (Mg n p) := by
    intro i hi
    rw [hlvsV, List.map_map, List.map_map, List.map_map, getD_map_range _ _ hi, getD_map_range _ _ hi,
      getD_map_range _ _ hi]
    exact rowLv_envB n p hi
  have hCD : ∀ i < J n, GenS.DecT.levX.ob (GenS.envDL ((lvsV.map RowLv.ld).getD i [])
      ((lvsV.map RowLv.tz).getD i []) ((lvsV.map RowLv.tn).getD i [])) [] ≤ 7876 * ((2 ^ n + 1) * Tb n p ^ 7) := by
    intro i hi
    rw [hlvsV, List.map_map, List.map_map, List.map_map, getD_map_range _ _ hi, getD_map_range _ _ hi,
      getD_map_range _ _ hi]
    exact rowLv_ob n p hi
  have hprog := GenS.progRC_cost_le (n := n) (p := p) (lds := lvsV.map RowLv.ld) (tzls := lvsV.map RowLv.tz)
    (tnls := lvsV.map RowLv.tn) (tzP := fun _ i => (shVR n p).pw.getD i 0) (tabs := tabRC (shVR n p))
    (M := Mg n p) (Z := Zg n p) (CD := 7876 * ((2 ^ n + 1) * Tb n p ^ 7))
    (CR := 2 ^ 17 * ((2 ^ n) ^ 2 * Tb n p ^ 2)) (AddrR.WR n p) (one_le_Mg n p)
    (fun i hi => GenS.envL_bnd (rowP_leM n p hi.le) (fun _ j => shVR_pw_le n p j)) hEd
    (fun i hi => envR_B (rowB_leM n p hi.le) (tabRC_le n p) (mgL_le n p _ i))
    (envLT_B (prmRF_le n p) (fun _ j => shVR_pw_le n p j) (tabRF_le n p)) (one_le_Zg n p)
    (by have := Mg_pow6 n p; omega) (JZ_lt n p) hCD (fun i hi => rowOps_leR n p (AddrR.WR n p) i hi)
  -- the cost
  simp only [stageRR, cost_bind, cost_pure, euLC_val, hpeu, mulN_val, hnes, ocsR_val, hlvs, repC_val, mgLC_val,
    pw2C_val, hrg, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
  rw [hlp, hlr, hsel, hmg, htb, hf]
  refine (Nat.add_le_add (eu_cost n p) (Nat.add_le_add (peu_cost n p) (Nat.add_le_add (mm_cost n p)
    (Nat.add_le_add (m3_cost n p) (Nat.add_le_add (rt_cost n p) (Nat.add_le_add (mg_cost n p)
    (Nat.add_le_add (tb_cost n p) (Nat.add_le_add (rds_cost n p) (Nat.add_le_add (nes_cost n p)
    (Nat.add_le_add (ocsR_cost n p) (Nat.add_le_add (lvs_cost n p) (Nat.add_le_add (rep_cost n p _)
    (Nat.add_le_add (rep_cost n p _) (Nat.add_le_add hprog (Lm_cost n p))))))))))))))).trans ?_
  -- the units
  have hN := one_le_N n
  have hT := one_le_T n p
  have hT0 := Tb_ge n p
  have hog : PB (2 ^ n) (Tb n p) (2 ^ 39) 0 3 (og n p) := by unfold PB; simpa using og_le n p
  have hcg : PB (2 ^ n) (Tb n p) (2 ^ 32) 0 2 (cg n p) := by unfold PB; simpa using cg_le n p
  have hcb : PB (2 ^ n) (Tb n p) (2 ^ 6) 0 8 (cb n p) := by unfold PB; simpa using cb_le n p
  have hYc : PB (2 ^ n) (Tb n p) (2 ^ 22) 0 5 (Yc n p) := by unfold PB; simpa using Yc_le n p
  have hZg : PB (2 ^ n) (Tb n p) 12016 0 1 (Zg n p) := pb_T (by unfold Zg; omega)
  have hTT : PB (2 ^ n) (Tb n p) 1 0 1 (Tb n p) := pb_T (by omega)
  have hL : PB (2 ^ n) (Tb n p) 1 0 1 (L n p) := pb_T (by have := L_le_T n p; omega)
  have hL1 : PB (2 ^ n) (Tb n p) 1 0 1 (L n p + 1) := pb_T (by have := L_le_T n p; omega)
  have hJ : PB (2 ^ n) (Tb n p) 1 0 1 (J n) := pb_T (by have := J_le_T n p; omega)
  have hm : PB (2 ^ n) (Tb n p) 1 0 1 (fieldDeg n) := pb_T (by have := m_le_T n p; omega)
  have htD : PB (2 ^ n) (Tb n p) 127 0 1 (AddrR.tD n p) := pb_T (tD_le n p)
  have hK : PB (2 ^ n) (Tb n p) 9 0 1 (K₁ n p) := pbT n p _ (GateX.env n p).2.2.2.2.2.1
  have hNN : PB (2 ^ n) (Tb n p) 1 1 0 (2 ^ n) := pb_N le_rfl
  have hX : ∀ c a b, PB (2 ^ n) (Tb n p) c a b (c * ((2 ^ n) ^ a * Tb n p ^ b)) := fun _ _ _ => le_rfl
  have c : ∀ k, PB (2 ^ n) (Tb n p) k 0 0 k := fun k => pb_const le_rfl
  have p1 : PB (2 ^ n) (Tb n p) _ _ _ (L n p * ((3 * Zg n p + 5) * cg n p + cg n p)) :=
    pb_mul hL (pb_add hN hT (pb_mul (pb_add hN hT (pb_mul (c 3) hZg) (c 5)) hcg) hcg)
  have p2 : PB (2 ^ n) (Tb n p) _ _ _ (L n p * (9 * Tb n p * cg n p + cg n p)) :=
    pb_mul hL (pb_add hN hT (pb_mul (pb_mul (c 9) hTT) hcg) hcg)
  have p5 : PB (2 ^ n) (Tb n p) _ _ _ (fieldDeg n * fieldDeg n * fieldDeg n * (10 * Yc n p + cg n p)) :=
    pb_mul (pb_mul (pb_mul hm hm) hm) (pb_add hN hT (pb_mul (c 10) hYc) hcg)
  have p6 : PB (2 ^ n) (Tb n p) _ _ _ (AddrR.tD n p * cb n p + L n p * (3 * cb n p + cb n p)) :=
    pb_add hN hT (pb_mul htD hcb) (pb_mul hL (pb_add hN hT (pb_mul (c 3) hcb) hcb))
  have p7 : PB (2 ^ n) (Tb n p) _ _ _ (AddrR.tD n p * cg n p) := pb_mul htD hcg
  have p8 : PB (2 ^ n) (Tb n p) _ _ _ (J n * ((L n p + 1) * (246 * og n p + cg n p) +
      (L n p + 1) * (cg n p + cg n p) + cg n p)) :=
    pb_mul hJ (pb_add hN hT (pb_add hN hT (pb_mul hL1 (pb_add hN hT (pb_mul (c 246) hog) hcg))
      (pb_mul hL1 (pb_add hN hT hcg hcg))) hcg)
  have p9 : PB (2 ^ n) (Tb n p) _ _ _ (J n * (140 * og n p + cg n p)) :=
    pb_mul hJ (pb_add hN hT (pb_mul (c 140) hog) hcg)
  have p10 : PB (2 ^ n) (Tb n p) _ _ _ (J n * (cg n p + cg n p)) := pb_mul hJ (pb_add hN hT hcg hcg)
  have p11 : PB (2 ^ n) (Tb n p) _ _ _ (J n * (3602 * og n p + 2 ^ 31 * ((2 ^ n) ^ 2 * Tb n p ^ 7) + cg n p)) :=
    pb_mul hJ (pb_add hN hT (pb_add hN hT (pb_mul (c 3602) hog) (hX (2 ^ 31) 2 7)) hcg)
  have p12 : PB (2 ^ n) (Tb n p) _ _ _ (J n * cg n p) := pb_mul hJ hcg
  have p14 : PB (2 ^ n) (Tb n p) _ _ _ ((J n * (55 + 25 * K₁ n p + 3 * K₁ n p ^ 2 +
      7876 * ((2 ^ n + 1) * Tb n p ^ 7) + 2 ^ 17 * ((2 ^ n) ^ 2 * Tb n p ^ 2)) + 1 + 2 * J n) * cg n p) :=
    pb_mul (pb_add hN hT (pb_add hN hT (pb_mul hJ (pb_add hN hT (pb_add hN hT (pb_add hN hT
      (pb_add hN hT (c 55) (pb_mul (c 25) hK)) (pb_mul (c 3) (pb_pow hK 2)))
      (pb_mul (c 7876) (pb_mul (pb_add hN hT hNN (c 1)) (pb_pow hTT 7)))) (hX (2 ^ 17) 2 2))) (c 1))
      (pb_mul (c 2) hJ)) hcg
  exact pb_fin hN hT (pb_add hN hT p1 (pb_add hN hT p2 (pb_add hN hT hcg (pb_add hN hT hcg (pb_add hN hT p5
    (pb_add hN hT p6 (pb_add hN hT p7 (pb_add hN hT p8 (pb_add hN hT p9 (pb_add hN hT p10 (pb_add hN hT p11
    (pb_add hN hT p12 (pb_add hN hT p12 (pb_add hN hT p14 hcg))))))))))))))
    (by norm_num) (by norm_num) (by norm_num)

end PrmC

end Gen

end LinearQuerySynthesis
