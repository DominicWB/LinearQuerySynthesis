/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenSepB

set_option autoImplicit false

/-!
# The separated cost of generation: the column stage

The operations of the column-word block of a level are at most `5617 T d³` plus a part of degree two in `N`
(`colOps_sep`), `d` the dimension of the level; summed geometrically over the levels:

* **`stageC_cost_sep`**: the counted column stage costs at most `2¹⁹ T N³ c_g` plus a part of degree two in `N`;
* **`progC_len_sep`**: the program of the column stage has at most `2⁹ N² T³ + 1` entries (each block has a number
  of entries quadratic in its dimension).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenS

open Exec SLC SLC.WExp Gen FbC ClC RT XC

variable {n p : ℕ}

/-- **The cost of the counted program of the column stage**, the operations of the column-word blocks summed over
the levels. -/
theorem progCC_cost_sum {tzP tabs : ℕ → ℕ → ℤ} {M Z : ℕ} (W : ℕ) (hM : 1 ≤ M)
    (hEp : ∀ i < Prm.J n, EnvB (envL (prmCP n p W i) tzP) M)
    (hEc : ∀ i < Prm.J n, EnvB (envLZ (prmCB n p W i) (zprmCB n p W i) tabs) M)
    (hEf : EnvB (envLT (prmCF n p) tzP (tabCF n p)) M) (hZ : 1 ≤ Z) (h : 63 * M ^ 2 < 2 ^ Z)
    (hJ : Prm.J n < 2 ^ Z) :
    (progCC (Prm.J n) ((List.range (Prm.J n)).map (prmCP n p W))
      ((List.range (Prm.J n)).map (prmCB n p W))
      ((List.range (Prm.J n)).map (zprmCB n p W)) (prmCF n p) (tabCF n p) tzP tabs).cost ≤
      (∑ i ∈ Finset.range (Prm.J n), ColT.colOps (AddrC.cP n p W i) +
        Prm.J n * (57 + 22 * Prm.K₁ n p + 3 * Prm.K₁ n p ^ 2) + 1 + 2 * Prm.J n) * cB Z := by
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have h1 := XP.flatRC_cost_sum (f := fun i => blkCC (((List.range (Prm.J n)).map (prmCP n p W)).getD i [])
      (((List.range (Prm.J n)).map (prmCB n p W)).getD i [])
      (((List.range (Prm.J n)).map (zprmCB n p W)).getD i []) tzP tabs)
    (c := fun i => (56 + 22 * Prm.K₁ n p + 3 * Prm.K₁ n p ^ 2 + ColT.colOps (AddrC.cP n p W i)) * cB Z)
    hZ 0 (Prm.J n) (by omega)
    (fun j hj => by
      simp only [Nat.zero_add]
      rw [getD_map_range _ _ hj, getD_map_range _ _ hj, getD_map_range _ _ hj]
      exact blkCC_cost_le W j hM (hEp j hj) (hEc j hj) hZ h)
  have h2 := XP.cost_le_of_cdA (E := envLT (prmCF n p) tzP (tabCF n p)) (b := 0) finCX hM hEf
    (envLT_tabOK _ _ _) hZ (by positivity) (by rw [finCX_cdA]; show 1 * M ^ 1 < 2 ^ Z; rw [pow_one]; omega)
  have hJ' : (envLT (prmCF n p) tzP (tabCF n p)).en 1 = Prm.J n := rfl
  rw [finCX_ob, hJ'] at h2
  have e1 : ∑ j ∈ Finset.range (Prm.J n), (fun i => (56 + 22 * Prm.K₁ n p + 3 * Prm.K₁ n p ^ 2 +
      ColT.colOps (AddrC.cP n p W i)) * cB Z) (0 + j) =
      (Prm.J n * (56 + 22 * Prm.K₁ n p + 3 * Prm.K₁ n p ^ 2) +
        ∑ i ∈ Finset.range (Prm.J n), ColT.colOps (AddrC.cP n p W i)) * cB Z := by
    simp only [Nat.zero_add]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [e1] at h1
  simp only [progCC, cost_bind, cost_pure, add_zero]
  have e : (∑ i ∈ Finset.range (Prm.J n), ColT.colOps (AddrC.cP n p W i) +
        Prm.J n * (57 + 22 * Prm.K₁ n p + 3 * Prm.K₁ n p ^ 2) + 1 + 2 * Prm.J n) * cB Z =
      (Prm.J n * (56 + 22 * Prm.K₁ n p + 3 * Prm.K₁ n p ^ 2) +
        ∑ i ∈ Finset.range (Prm.J n), ColT.colOps (AddrC.cP n p W i)) * cB Z + Prm.J n * cB Z +
        (1 + Prm.J n * 2) * cB Z := by ring
  rw [e]
  omega

end GenS

end Refined

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

/-! ### The operations of a column-word block -/

theorem colOps_split (C : ClC.CPar) : ColT.colOps C =
    (496 * C.k * C.s ^ 2 + 416 * C.k * C.s ^ 2 * C.L + 76 * C.k ^ 2 * C.s + 208 * C.k ^ 2 * C.s * C.L +
      688 * C.s ^ 3) + (33309 + 5748 * C.k + 2720 * C.k * C.s + 228 * C.k * C.s * C.K + 624 * C.k * C.s * C.K * C.L + 1592 * C.k * C.s * C.L + 208 * C.k * C.s * C.L ^ 2 + 8317 * C.k * C.L + 228 * C.k ^ 2 + 890 * C.k ^ 2 * C.L + 728 * C.k ^ 2 * C.L ^ 2 + 7005 * C.s + 4722 * C.s * C.K + 1574 * C.s * C.L + 3664 * C.s ^ 2 + 1032 * C.s ^ 2 * C.K + 344 * C.s ^ 2 * C.L + 1220 * C.bB + 48 * C.bB ^ 2 + 292 * C.qQ + 12 * C.qQ ^ 2 + 3136 * C.bF + 96 * C.bF ^ 2 + 20 * C.K₁ + 28 * C.K₂ + 24 * C.Kh) := by
  unfold ColT.colOps; ring

theorem colCub_le (k s L T : ℕ) (hL : L ≤ 9 * T) (hT : 1260 ≤ T) :
    496 * k * s ^ 2 + 416 * k * s ^ 2 * L + 76 * k ^ 2 * s + 208 * k ^ 2 * s * L + 688 * s ^ 3 ≤
      5617 * (T * (k + s) ^ 3) := by
  have a1 : k * s ^ 2 ≤ (k + s) ^ 3 := by
    calc k * s ^ 2 ≤ (k + s) * (k + s) ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
      _ = (k + s) ^ 3 := by ring
  have a2 : k ^ 2 * s ≤ (k + s) ^ 3 := by
    calc k ^ 2 * s ≤ (k + s) ^ 2 * (k + s) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
      _ = (k + s) ^ 3 := by ring
  have a3 : s ^ 3 ≤ (k + s) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have e : 496 * k * s ^ 2 + 416 * k * s ^ 2 * L + 76 * k ^ 2 * s + 208 * k ^ 2 * s * L + 688 * s ^ 3 =
      (496 + 416 * L) * (k * s ^ 2) + (76 + 208 * L) * (k ^ 2 * s) + 688 * s ^ 3 := by ring
  rw [e]
  calc (496 + 416 * L) * (k * s ^ 2) + (76 + 208 * L) * (k ^ 2 * s) + 688 * s ^ 3 ≤
        (496 + 416 * L) * (k + s) ^ 3 + (76 + 208 * L) * (k + s) ^ 3 + 688 * (k + s) ^ 3 :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ a1) (Nat.mul_le_mul_left _ a2))
          (Nat.mul_le_mul_left _ a3)
    _ = (1260 + 624 * L) * (k + s) ^ 3 := by ring
    _ ≤ (5617 * T) * (k + s) ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = 5617 * (T * (k + s) ^ 3) := by ring

variable (n p : ℕ)

/-- **The operations of a column-word block, separated**: `5617 T d_{i+1}³` plus a part of degree two. -/
theorem colOps_sep (W i : ℕ) (hi : i < J n) :
    ColT.colOps (AddrC.cP n p W i) ≤ 5617 * (Tb n p * dimR (d₀ n) (s n) (i + 1) ^ 3) +
      2 ^ 20 * ((2 ^ n) ^ 2 * Tb n p ^ 2) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ := GateX.env n p
  have hN := one_le_N n
  have hT := one_le_T n p
  have hT0 := Tb_ge n p
  have hk : PB (2 ^ n) (Tb n p) 1 1 0 (AddrC.cP n p W i).k := pb_N (dimR_le_N n hi.le)
  have hs : PB (2 ^ n) (Tb n p) 1 1 0 (AddrC.cP n p W i).s := pb_N (s_le_N n _)
  have hK : PB (2 ^ n) (Tb n p) 9 0 1 (AddrC.cP n p W i).K := pbT n p _ hes
  have hLL : PB (2 ^ n) (Tb n p) 9 0 1 (AddrC.cP n p W i).L := pbT n p _ hL
  have hb := pbT n p _ hbB
  have hq := pbT n p _ hqQ
  have hf := pbT n p _ hbF
  have h1 := pbT n p _ hK₁
  have h2 := pbT n p _ hK₂
  have h3 := pbT n p _ hKh
  have c : ∀ k, PB (2 ^ n) (Tb n p) k 0 0 k := fun k => pb_const le_rfl
  have hL9 : (AddrC.cP n p W i).L ≤ 9 * Tb n p := hL.trans (U_le9 n p)
  have ed : dimR (d₀ n) (s n) (i + 1) = (AddrC.cP n p W i).k + (AddrC.cP n p W i).s := rfl
  rw [colOps_split, ed]
  refine Nat.add_le_add (colCub_le _ _ _ _ hL9 (by omega)) ?_
  exact pb_fin hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (c 33309) (pb_mul (c 5748) hk)) (pb_mul (pb_mul (c 2720) hk) hs)) (pb_mul (pb_mul (pb_mul (c 228) hk) hs) hK)) (pb_mul (pb_mul (pb_mul (pb_mul (c 624) hk) hs) hK) hLL)) (pb_mul (pb_mul (pb_mul (c 1592) hk) hs) hLL)) (pb_mul (pb_mul (pb_mul (c 208) hk) hs) (pb_pow hLL 2))) (pb_mul (pb_mul (c 8317) hk) hLL)) (pb_mul (c 228) (pb_pow hk 2))) (pb_mul (pb_mul (c 890) (pb_pow hk 2)) hLL)) (pb_mul (pb_mul (c 728) (pb_pow hk 2)) (pb_pow hLL 2))) (pb_mul (c 7005) hs)) (pb_mul (pb_mul (c 4722) hs) hK)) (pb_mul (pb_mul (c 1574) hs) hLL)) (pb_mul (c 3664) (pb_pow hs 2))) (pb_mul (pb_mul (c 1032) (pb_pow hs 2)) hK)) (pb_mul (pb_mul (c 344) (pb_pow hs 2)) hLL)) (pb_mul (c 1220) hb)) (pb_mul (c 48) (pb_pow hb 2))) (pb_mul (c 292) hq)) (pb_mul (c 12) (pb_pow hq 2))) (pb_mul (c 3136) hf)) (pb_mul (c 96) (pb_pow hf 2))) (pb_mul (c 20) h1)) (pb_mul (c 28) h2)) (pb_mul (c 24) h3)) (by norm_num) (by norm_num) (by norm_num)

/-- **The operations of the column-word blocks of all levels**: at most `2¹⁹ T N³ + 2²⁰ N² T³`. -/
theorem colSum_le (W : ℕ) : ∑ i ∈ Finset.range (J n), ColT.colOps (AddrC.cP n p W i) ≤
    2 ^ 19 * (Tb n p * (2 ^ n) ^ 3) + 2 ^ 20 * ((2 ^ n) ^ 2 * Tb n p ^ 3) := by
  have hJ := J_le_T n p
  refine (Finset.sum_le_sum fun i hi => colOps_sep n p W i (Finset.mem_range.1 hi)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    smul_eq_mul]
  have hc := Bin.PrmB.sum_cube_le n (J n) le_rfl
  rw [dimR_top n] at hc
  have hJ' : J n * (2 ^ 20 * ((2 ^ n) ^ 2 * Tb n p ^ 2)) ≤ 2 ^ 20 * ((2 ^ n) ^ 2 * Tb n p ^ 3) := by
    calc J n * (2 ^ 20 * ((2 ^ n) ^ 2 * Tb n p ^ 2)) ≤ Tb n p * (2 ^ 20 * ((2 ^ n) ^ 2 * Tb n p ^ 2)) :=
          Nat.mul_le_mul_right _ hJ
      _ = 2 ^ 20 * ((2 ^ n) ^ 2 * Tb n p ^ 3) := by ring
  have hS : Tb n p * ∑ l ∈ Finset.range (J n), dimR (d₀ n) (s n) (l + 1) ^ 3 ≤ Tb n p * (86 * (2 ^ n) ^ 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : Tb n p * (86 * (2 ^ n) ^ 3) = 86 * (Tb n p * (2 ^ n) ^ 3) := by ring
  rw [e] at hS
  generalize Tb n p * ∑ l ∈ Finset.range (J n), dimR (d₀ n) (s n) (l + 1) ^ 3 = S at *
  generalize Tb n p * (2 ^ n) ^ 3 = Q at *
  omega

theorem cP10_sep : (GenS.progCC (J n) ((List.range (J n)).map (GenS.prmCP n p (AddrC.WC n p)))
    ((List.range (J n)).map (GenS.prmCB n p (AddrC.WC n p))) ((List.range (J n)).map (GenS.zprmCB n p (AddrC.WC n p)))
    (GenS.prmCF n p) (GenS.tabCF n p) (fun _ i => (shVR n p).pw.getD i 0) (tabTC (shVR n p))).cost ≤
    (∑ i ∈ Finset.range (J n), ColT.colOps (AddrC.cP n p (AddrC.WC n p) i) +
      J n * (57 + 22 * K₁ n p + 3 * K₁ n p ^ 2) + 1 + 2 * J n) * cg n p := by
  have hF : ∀ x ∈ GenS.prmCF n p, x ≤ Mg n p := by
    intro x hx
    simp only [GenS.prmCF, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact lin_le_Mg n p (c := 19) (by have := KMc_le n p; omega) (by norm_num)
    · exact lin_le_Mg n p (c := 1) (by have := J_le_T n p; omega) (by norm_num)
  exact GenS.progCC_cost_sum (AddrC.WC n p) (one_le_Mg n p)
    (fun i hi => GenS.envL_bnd (colP_leM n p hi.le) (fun _ j => shVR_pw_le n p j))
    (fun i hi => envLZ_B (colB_leM n p hi.le) (zprmCB_leM n p hi) (tabTC_le n p))
    (envLT_B hF (fun _ j => shVR_pw_le n p j) (tabCF_leM n p))
    (one_le_Zg n p) (M2_lt n p) (JZ_lt n p)

/-- **The cost of the counted column stage, separated**: `2¹⁹ T N³ c_g` plus a part of degree two in `N`. -/
theorem stageC_cost_sep : (stageCR n p (J n) (d₀ n) (sLs n) (dLs n) (gls n p) (estar (L n p)) (AddrC.WC n p)
    (lvDs n p) (tn3V n p) (wzR n p) (shVR n p)).cost ≤
    2 ^ 19 * (Tb n p * (2 ^ n) ^ 3) * cg n p +
      (4749 * J n * og n p + 2 ^ 21 * ((2 ^ n) ^ 2 * Tb n p ^ 3) * cg n p) := by
  have hb0 : ((gls n p).getD 3 0) = AddrC.KMc n p := by rw [gls_eq]; rfl
  have hlp : (mapC (fun i => evalLC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++
      [((List.range (J n + 1)).map (AddrC.iB n p)).getD i 0, ((List.range (J n + 1)).map (AddrC.oc n p)).getD i 0,
        AddrC.WC n p]) colPE) 0 (J n)).val = (List.range (J n)).map (GenS.prmCP n p (AddrC.WC n p)) := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [evalLC_val, aC_eq n p hi, colPE_val]
  have hlc : (mapC (fun i => evalLC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++
      [((List.range (J n + 1)).map (AddrC.iB n p)).getD i 0, ((List.range (J n + 1)).map (AddrC.oc n p)).getD i 0,
        AddrC.WC n p]) colBE) 0 (J n)).val = (List.range (J n)).map (GenS.prmCB n p (AddrC.WC n p)) := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [evalLC_val, aC_eq n p hi, colBE_val]
  have hz : (mapC (fun i => evalLC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++
      [((List.range (J n + 1)).map (AddrC.iB n p)).getD i 0, ((List.range (J n + 1)).map (AddrC.oc n p)).getD i 0,
        AddrC.WC n p]) colZE) 0 (J n)).val = (List.range (J n)).map fun i => colZE.map (AE.eval (aC n p i)) := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [evalLC_val, aC_eq n p hi]
  have hlz : (mapC (fun i => zprmC (((List.range (J n)).map fun i => colZE.map (AE.eval (aC n p i))).getD i [])
      (wzR n p)) 0 (J n)).val = (List.range (J n)).map (GenS.zprmCB n p (AddrC.WC n p)) := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [getD_map_range _ _ hi, colZE_val]
    exact zprmC_val _
  have htl : (mapC (fun i => (pure ((((List.range (J n)).map fun i => colZE.map (AE.eval (aC n p i))).getD i
      []).getD 8 0) : Cnt ℕ)) 0 (J n)).val = GenS.tabCF n p := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [val_pure, getD_map_range _ _ hi, colZE_val]
    rfl
  have hf : [(gls n p).getD 3 0, J n] = GenS.prmCF n p := by rw [hb0]; rfl
  simp only [stageCR, cost_bind, cost_pure, nbe_val, addN_val, iBs_val, ocs_val, hlp, hlc, hz, hlz, htl, hf,
    Nat.add_zero]
  have c := Nat.add_le_add (cP1 n p) (Nat.add_le_add (cP2 n p) (Nat.add_le_add (cP3 n p) (Nat.add_le_add (cP4 n p)
    (Nat.add_le_add (cP5 n p) (Nat.add_le_add (cP6 n p) (Nat.add_le_add (cP7 n p) (Nat.add_le_add (cP8 n p)
      (Nat.add_le_add (cP9 n p) (Nat.add_le_add (cP10_sep n p) (cP11 n p))))))))))
  refine c.trans ?_
  have hJ := J_le_T n p
  have hT := Tb_ge n p
  have hK : K₁ n p ≤ 9 * Tb n p := (GateX.env n p).2.2.2.2.2.1.trans (U_le9 n p)
  have hK2 : K₁ n p ^ 2 ≤ 81 * Tb n p ^ 2 := by
    calc K₁ n p ^ 2 ≤ (9 * Tb n p) ^ 2 := Nat.pow_le_pow_left hK 2
      _ = 81 * Tb n p ^ 2 := by ring
  have hs : J n * (95 + 22 * K₁ n p + 3 * K₁ n p ^ 2) + 2 ≤ 2 ^ 20 * ((2 ^ n) ^ 2 * Tb n p ^ 3) := by
    have e1 : J n * (95 + 22 * K₁ n p + 3 * K₁ n p ^ 2) ≤ Tb n p * (95 + 22 * (9 * Tb n p) + 3 * (81 * Tb n p ^ 2)) :=
      Nat.mul_le_mul hJ (by omega)
    have e2 : Tb n p * (95 + 22 * (9 * Tb n p) + 3 * (81 * Tb n p ^ 2)) = 95 * Tb n p + 198 * Tb n p ^ 2 +
        243 * Tb n p ^ 3 := by ring
    have e3 : Tb n p ≤ Tb n p ^ 3 := Nat.le_self_pow (by norm_num) _
    have e4 : Tb n p ^ 2 ≤ Tb n p ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have e5 : Tb n p ^ 3 ≤ (2 ^ n) ^ 2 * Tb n p ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hs2 := colSum_le n p (AddrC.WC n p)
  generalize og n p = O
  generalize cg n p = C
  generalize ∑ i ∈ Finset.range (J n), ColT.colOps (AddrC.cP n p (AddrC.WC n p) i) = S at *
  generalize (2 ^ n) ^ 2 * Tb n p ^ 3 = X at *
  generalize Tb n p * (2 ^ n) ^ 3 = Y at *
  nlinarith

/-! ### The length of the program of the column stage -/

/-- **The entries of the block of a level of the column stage**: at most `2⁹ N² T²`. -/
theorem nE_pb {i : ℕ} (hi : i < J n) : AddrC.nE n p i ≤ 2 ^ 9 * ((2 ^ n) ^ 2 * Tb n p ^ 2) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ := GateX.env n p
  have hN := one_le_N n
  have hT := one_le_T n p
  have hk : PB (2 ^ n) (Tb n p) 1 1 0 (AddrC.cP n p 0 i).k := pb_N (dimR_le_N n hi.le)
  have hs : PB (2 ^ n) (Tb n p) 1 1 0 (AddrC.cP n p 0 i).s := pb_N (s_le_N n _)
  have hK : PB (2 ^ n) (Tb n p) 9 0 1 (AddrC.cP n p 0 i).K := pbT n p _ hes
  have hLL : PB (2 ^ n) (Tb n p) 9 0 1 (AddrC.cP n p 0 i).L := pbT n p _ hL
  have hb : PB (2 ^ n) (Tb n p) 9 0 1 (AddrC.cP n p 0 i).bB := pbT n p _ hbB
  have hq : PB (2 ^ n) (Tb n p) 9 0 1 (AddrC.cP n p 0 i).qQ := pbT n p _ hqQ
  have hf : PB (2 ^ n) (Tb n p) 9 0 1 (AddrC.cP n p 0 i).bF := pbT n p _ hbF
  have h1 : PB (2 ^ n) (Tb n p) 9 0 1 (K₁ n p) := pbT n p _ hK₁
  have c : ∀ k, PB (2 ^ n) (Tb n p) k 0 0 k := fun k => pb_const le_rfl
  have pd : PB (2 ^ n) (Tb n p) _ _ _ (AddrC.cP n p 0 i).d := pb_add hN hT hk hs
  have pnA : PB (2 ^ n) (Tb n p) _ _ _ (AddrC.cP n p 0 i).nA := pb_add hN hT (c 10) pd
  have poCs : PB (2 ^ n) (Tb n p) _ _ _ (AddrC.cP n p 0 i).oCs := pb_add hN hT pnA (pb_mul (c 2) (pb_mul hs hs))
  have poZ : PB (2 ^ n) (Tb n p) _ _ _ (AddrC.cP n p 0 i).oZ := pb_add hN hT poCs (pb_mul (c 2) (pb_mul hs hk))
  have pnZ : PB (2 ^ n) (Tb n p) _ _ _ (AddrC.cP n p 0 i).nZ := pb_add hN hT (pb_mul (c 6) hK) (c 2)
  have poX : PB (2 ^ n) (Tb n p) _ _ _ (AddrC.cP n p 0 i).oX := pb_add hN hT poZ (pb_mul hs pnZ)
  have poU : PB (2 ^ n) (Tb n p) _ _ _ (AddrC.cP n p 0 i).oU := pb_add hN hT poX (pb_mul (c 2) (pb_mul hs hs))
  have poG : PB (2 ^ n) (Tb n p) _ _ _ (AddrC.cP n p 0 i).oG := pb_add hN hT poU (pb_mul (c 2) (pb_mul hLL hs))
  have poM : PB (2 ^ n) (Tb n p) _ _ _ (AddrC.cP n p 0 i).oM := pb_add hN hT poG (pb_mul (c 2) (pb_mul hLL hk))
  have pD : PB (2 ^ n) (Tb n p) _ _ _ (AddrC.cP n p 0 i).D := pb_mul (pb_add hN hT hLL (c 1)) hk
  have poP : PB (2 ^ n) (Tb n p) _ _ _ (AddrC.cP n p 0 i).oP := pb_add hN hT poM pD
  have poF : PB (2 ^ n) (Tb n p) _ _ _ (AddrC.cP n p 0 i).oF := pb_add hN hT poP (pb_add hN hT pD (c 1))
  have poE : PB (2 ^ n) (Tb n p) _ _ _ (AddrC.cP n p 0 i).oE := pb_add hN hT poF (pb_add hN hT pD (c 1))
  have poE2 : PB (2 ^ n) (Tb n p) _ _ _ (AddrC.cP n p 0 i).oE2 := pb_add hN hT poE (pb_add hN hT pD (c 1))
  have poS : PB (2 ^ n) (Tb n p) _ _ _ (AddrC.cP n p 0 i).oS := pb_add hN hT poE2 (pb_add hN hT pD (c 1))
  have pPre : PB (2 ^ n) (Tb n p) _ _ _ (AddrC.cP n p 0 i).nPre := pb_add hN hT poS (c 13)
  have pAb : PB (2 ^ n) (Tb n p) _ _ _ (AngC.nA (AddrC.cP n p 0 i).bB) :=
    pb_add hN hT (c 8) (pb_mul (c 3) (pb_le hb (Nat.sub_le _ 1)))
  have pAf : PB (2 ^ n) (Tb n p) _ _ _ (AngC.nA (AddrC.cP n p 0 i).bF) :=
    pb_add hN hT (c 8) (pb_mul (c 3) (pb_le hf (Nat.sub_le _ 1)))
  have pn1 : PB (2 ^ n) (Tb n p) _ _ _ (GtC.n1 (AddrC.cP n p 0 i).qQ) := pb_add hN hT (pb_add hN hT hq (c 1)) (c 6)
  have pKs : PB (2 ^ n) (Tb n p) _ _ _ (GtC.Ks (AddrC.cP n p 0 i).qQ (AddrC.cP n p 0 i).bF) :=
    pb_add hN hT (pb_add hN hT hq (pb_add hN hT (pb_mul (c 2) hf) (c 10))) (c 2)
  have pG : PB (2 ^ n) (Tb n p) _ _ _ (GtC.nG (AddrC.cP n p 0 i).qQ (AddrC.cP n p 0 i).bF) :=
    pb_add hN hT (pb_add hN hT (pb_add hN hT pn1 pKs) pAf) (c 1)
  have pCol : PB (2 ^ n) (Tb n p) _ _ _ (AddrC.cP n p 0 i).nCol :=
    pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT pPre (pb_mul (c 2) pAb)) (c 2)) (pb_mul (c 2) pG)) (c 2)
  have pE : PB (2 ^ n) (Tb n p) _ _ _ (AddrC.nE n p i) := pb_add hN hT (pb_add hN hT h1 (c 3)) pCol
  exact pb_fin hN hT pE (by norm_num) (by norm_num) (by norm_num)

/-- **The length of the program of the column stage, separated**: at most `2⁹ N² T³ + 1`; it has no cubic part. -/
theorem progC_len_sep : (AddrC.progC n p).length ≤ 2 ^ 9 * ((2 ^ n) ^ 2 * Tb n p ^ 3) + 1 := by
  have h := AddrC.progC_length n p
  have h2 := ocC_sum n p (J n)
  rw [show AddrC.outC n p = AddrC.oc n p (J n) from rfl, h2] at h
  have hsum : ∑ l ∈ Finset.range (J n), AddrC.nE n p l ≤ J n * (2 ^ 9 * ((2 ^ n) ^ 2 * Tb n p ^ 2)) := by
    have := Finset.sum_le_card_nsmul (Finset.range (J n)) (AddrC.nE n p) _
      (fun l hl => nE_pb n p (Finset.mem_range.1 hl))
    rwa [Finset.card_range, smul_eq_mul] at this
  have hJ : J n * (2 ^ 9 * ((2 ^ n) ^ 2 * Tb n p ^ 2)) ≤ 2 ^ 9 * ((2 ^ n) ^ 2 * Tb n p ^ 3) := by
    calc J n * (2 ^ 9 * ((2 ^ n) ^ 2 * Tb n p ^ 2)) ≤ Tb n p * (2 ^ 9 * ((2 ^ n) ^ 2 * Tb n p ^ 2)) :=
          Nat.mul_le_mul_right _ (J_le_T n p)
      _ = 2 ^ 9 * ((2 ^ n) ^ 2 * Tb n p ^ 3) := by ring
  omega

end PrmC

end Gen

end LinearQuerySynthesis
