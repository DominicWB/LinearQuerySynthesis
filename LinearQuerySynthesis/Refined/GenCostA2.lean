/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCostA1

set_option autoImplicit false

/-!
# The cost of the assembly: the entries of the four programs are small

Every constant and shift of the programs of the four stages is below `2^{Z_g}`: they are the values of the counted
programs, whose environments are bounded by `M_g` with `431 M_g⁶ < 2^{Z_g}`.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

variable (n p : ℕ)

/-! ### The first stage -/

/-- **The program of the first stage is the counted program at its environments.** -/
theorem prog1_eq (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    AddrP.prog n p (AddrP.Mtop n p Uin) = (GenS.FirstT.prog1C (P1t n p Uin)).val := by
  have hT := Tb_ge n p
  have hJT := J_le_T n p
  have hdJ : (dLs n).getD (J n) 0 = dimR (d₀ n) (s n) (J n) := by rw [dLs, getD_map_range _ _ (by omega)]
  have hcl := chLenC_val n p (J n) le_rfl
  have hat : [n, p, J n, d₀ n, dimR (d₀ n) (s n) (J n), addrW (J n) (2 ^ n) (Bin.PrmB.cRTop n p),
      (ChainC.chP (L n p) (fieldDeg n) (d₀ n) (Bin.PrmB.Wh n p) (Prm.Dτ n p) (s n) (Bin.PrmB.Kf n)
        (Bin.PrmB.eS n p) (J n)).length, (AddrP.rads n p).length, (AddrP.rads n p).length - 3] = aG n p := by
    simp only [aG, AddrP.FD_eq n p, Nat.add_sub_cancel]
  have htn1 : (mapC (fun i => addN ((dLs n).getD i 0) ((sLs n).getD (i + 1) 0)) 0 (J n)).val = tn1R n := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    simp only [addN_val, dLs, sLs, getD_map_range _ _ (by omega : i < J n + 2),
      getD_map_range _ _ (by omega : i + 1 < J n + 3)]
  have htn2 : (mapC (prC (gls n p)) 0 (J n)).val = tn2R n p := by
    rw [mapC_val0]
    exact List.map_congr_left fun i _ => prC_val n p i
  have htn4 : (mapC (fun i => (pure (((lvDs n p).getD i dflt).1.getD 10 0) : Cnt ℕ)) 0 (J n)).val = tn4R n := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    simp only [val_pure]
    rw [lvDs_num n p hi, lvRE_val]
    rfl
  have h := prog1R_val n p Uin
  have h2 : (prog1R n p Uin (J n) (d₀ n) (sLs n) (dLs n) (AddrP.rads n p) (Bin.PrmB.cRTop n p) (lvDs n p)).val.1 =
      (GenS.FirstT.prog1C (P1t n p Uin)).val := by
    simp only [prog1R, val_bind, val_pure, hcl, lenC_val, subN_val, pw2C_val, anC_val, evalLC_val, hdJ, hat]
    rw [htn1, htn2, tn3_val, htn4]
  rw [← h2, h]

/-- **The entries of the program of the first stage are small.** -/
theorem prog1_small (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (hA : AddrP.Adm n p Uin) :
    ∀ x ∈ AddrP.prog n p (AddrP.Mtop n p Uin), XSmall (Zg n p) x := by
  rw [prog1_eq n p Uin]
  obtain ⟨e1, e2, e3, e4, e5⟩ := p1_envB (ds := lvDs n p) (gls_leM n p) (rads_leM n p) (tn1R_le n p)
    (tn2R_le n p) (tn3V_le n p) (tn4R_le n p) (mw_le n p Uin hA)
  exact GenS.prog1C_small (one_le_Mg n p) e1 e2 e3 e4 e5 (P1t_ch n p Uin) (Mg_pow6 n p)

/-! ### The terminal stage -/

theorem prmTP_le : ∀ x ∈ GenS.prmTP n p, x ≤ Mg n p := by
  rw [← termPE_val]; exact mem_le_of_getD (aeG_le n p (atomsT n p) termPE_KG)

theorem prmTB_le : ∀ x ∈ GenS.prmTB n p, x ≤ Mg n p := by
  rw [← termBE_val]; exact mem_le_of_getD (aeG_le n p (atomsT n p) termBE_KG)

theorem progT_eq : AddrT.progT n p =
    (GenS.progTC (GenS.prmTP n p) (GenS.prmTB n p) (fun _ i => (shVR n p).pw.getD i 0) (tabTC (shVR n p))).val :=
  (GenS.progTC_val (fun i hi => pw_get n p (by unfold PW AddrT.eSc at *; omega)) (termTabs_ok n p)).symm

/-- **The entries of the program of the terminal stage are small.** -/
theorem progT_small : ∀ x ∈ AddrT.progT n p, XSmall (Zg n p) x := by
  rw [progT_eq n p]
  exact GenS.progTC_small (one_le_Mg n p) (GenS.envL_bnd (prmTP_le n p) fun _ i => shVR_pw_le n p i)
    (GenS.envL_bnd (prmTB_le n p) (tabTC_le n p)) (Mg_pow6 n p)

/-! ### The column stage -/

theorem prmCF_le : ∀ x ∈ GenS.prmCF n p, x ≤ Mg n p := by
  intro x hx
  simp only [GenS.prmCF, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact lin_le_Mg n p (c := 19) (by have := KMc_le n p; omega) (by norm_num)
  · exact lin_le_Mg n p (c := 1) (by have := J_le_T n p; omega) (by norm_num)

theorem progC_eq : AddrC.progC n p = (GenS.progCC (J n) ((List.range (J n)).map (GenS.prmCP n p (AddrC.WC n p)))
    ((List.range (J n)).map (GenS.prmCB n p (AddrC.WC n p))) ((List.range (J n)).map (GenS.zprmCB n p (AddrC.WC n p)))
    (GenS.prmCF n p) (GenS.tabCF n p) (fun _ i => (shVR n p).pw.getD i 0) (tabTC (shVR n p))).val :=
  (GenS.progCC_val (n := n) (p := p) (tzP := fun _ i => (shVR n p).pw.getD i 0) (tabs := tabTC (shVR n p))
    (fun j hj => pw_get n p (by unfold PW AddrC.eScC at *; omega)) (fun i => colTabs_ok n p _ i)).symm

/-- **The entries of the program of the column stage are small.** -/
theorem progC_small : ∀ x ∈ AddrC.progC n p, XSmall (Zg n p) x := by
  rw [progC_eq n p]
  refine GenS.progCC_small (one_le_Mg n p) (fun i => ?_) (fun i => ?_)
    (envLT_B (prmCF_le n p) (fun _ j => shVR_pw_le n p j) (tabCF_leM n p)) (Mg_pow6 n p)
  · rcases Nat.lt_or_ge i (J n) with hi | hi
    · rw [getD_map_range _ _ hi]; exact GenS.envL_bnd (colP_leM n p hi.le) (fun _ j => shVR_pw_le n p j)
    · rw [List.getD_eq_default _ _ (by simpa using hi)]
      exact GenS.envL_bnd (by simp) (fun _ j => shVR_pw_le n p j)
  · rcases Nat.lt_or_ge i (J n) with hi | hi
    · rw [getD_map_range _ _ hi, getD_map_range _ _ hi]
      exact envLZ_B (colB_leM n p hi.le) (zprmCB_leM n p hi) (tabTC_le n p)
    · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by simpa using hi)]
      exact envLZ_B (by simp) (by simp) (tabTC_le n p)

/-! ### The erasure stage -/

/-- The data of the levels of the erasure stage. -/
abbrev lvsR : List RowLv := (List.range (J n)).map (rLv n p)

theorem progR_eq : AddrR.progR n p = (GenS.progRC (J n) ((List.range (J n)).map (GenS.prmRP n p (AddrR.WR n p)))
    ((lvsR n p).map RowLv.ld) ((lvsR n p).map RowLv.tz) ((lvsR n p).map RowLv.tn)
    ((List.range (J n)).map (GenS.prmRB n p (AddrR.WR n p)))
    ((List.range (J n)).map fun i => RowT.mgL (AddrR.rP n p (AddrR.WR n p) i))
    ((List.range (J n)).map fun i => 2 ^ (AddrR.rP n p (AddrR.WR n p) i).tD) (GenS.prmRF n p) (GenS.tabRF n p)
    (fun _ i => (shVR n p).pw.getD i 0) (tabRC (shVR n p))).val := by
  have hD : ∀ i < J n, GenS.DecT.DecOK (AddrR.dP n p (AddrR.WR n p) i) (AddrR.iB n p i + 4) (AddrR.oDe n p i)
      (GenS.envDL (((lvsR n p).map RowLv.ld).getD i []) (((lvsR n p).map RowLv.tz).getD i [])
        (((lvsR n p).map RowLv.tn).getD i [])) := by
    intro i hi
    simp only [lvsR, List.map_map]
    rw [getD_map_range _ _ hi, getD_map_range _ _ hi, getD_map_range _ _ hi]
    exact (rowLvC_val hi).2.2.2
  exact (GenS.progRC_val (fun j hj => pw_get n p (by unfold PW; omega)) hD (fun i => rowTabs_ok n p _ i)).symm

/-- **The entries of the program of the erasure stage are small.** -/
theorem progR_small : ∀ x ∈ AddrR.progR n p, XSmall (Zg n p) x := by
  rw [progR_eq n p]
  refine GenS.progRC_small (one_le_Mg n p) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (envLT_B (prmRF_le n p) (fun _ j => shVR_pw_le n p j) (tabRF_le n p)) (Mg_pow6 n p)
  · rcases Nat.lt_or_ge i (J n) with hi | hi
    · rw [getD_map_range _ _ hi]; exact GenS.envL_bnd (rowP_leM n p hi.le) (fun _ j => shVR_pw_le n p j)
    · rw [List.getD_eq_default _ _ (by simpa using hi)]
      exact GenS.envL_bnd (by simp) (fun _ j => shVR_pw_le n p j)
  · rcases Nat.lt_or_ge i (J n) with hi | hi
    · simp only [lvsR, List.map_map]
      rw [getD_map_range _ _ hi, getD_map_range _ _ hi, getD_map_range _ _ hi]
      exact rowLv_envB n p hi
    · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by simpa using hi),
        List.getD_eq_default _ _ (by simpa using hi)]
      exact envD_B (by simp) (fun _ _ => by simp) (by simp)
  · rcases Nat.lt_or_ge i (J n) with hi | hi
    · rw [getD_map_range _ _ hi, getD_map_range _ _ hi, getD_map_range _ _ hi]
      exact envR_B (rowB_leM n p hi.le) (tabRC_le n p) (mgL_le n p _ i)
    · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by simpa using hi),
        List.getD_eq_default _ _ (by simpa using hi)]
      exact envR_B (by simp) (tabRC_le n p) (by simp)

end PrmC

end Gen

end LinearQuerySynthesis
