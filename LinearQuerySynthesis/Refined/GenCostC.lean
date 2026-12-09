/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCostT

set_option autoImplicit false

/-!
# The cost of counted generation: the column stage

**`stageC_cost`**: the counted column stage (the numbers of the levels, their first input words and entries, the
numbers of the words and of the column-word blocks, the integer constants, the program and the numbers of the source
map) costs at most `4749 J og + 2^23 N³ T³ cg`.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

/-! ### Bounds of powers of two -/

section Pw

variable {T : ℕ}

theorem pw_le_mono {x a b : ℕ} (h : x ≤ 2 ^ (a * T)) (hab : a ≤ b) : x ≤ 2 ^ (b * T) :=
  h.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hab))

theorem pw_add (hT : 1 ≤ T) {x y a : ℕ} (hx : x ≤ 2 ^ (a * T)) (hy : y ≤ 2 ^ (a * T)) :
    x + y ≤ 2 ^ ((a + 1) * T) := by
  have h1 : 2 ^ (a * T) + 2 ^ (a * T) = 2 ^ (a * T + 1) := by rw [pow_succ]; ring
  have h2 : 2 ^ (a * T + 1) ≤ 2 ^ ((a + 1) * T) := Nat.pow_le_pow_right (by norm_num) (by rw [Nat.add_mul]; omega)
  omega

theorem pw_mul {x y a b : ℕ} (hx : x ≤ 2 ^ (a * T)) (hy : y ≤ 2 ^ (b * T)) : x * y ≤ 2 ^ ((a + b) * T) := by
  rw [Nat.add_mul, pow_add]; exact Nat.mul_le_mul hx hy

theorem pw_one {x : ℕ} (hx : x ≤ T) : x ≤ 2 ^ (1 * T) := by
  rw [one_mul]; exact hx.trans Nat.lt_two_pow_self.le

end Pw

variable (n p : ℕ)

theorem cN_le_cg {a b : ℕ} (ha : a ≤ 2 ^ (11000 * Tb n p)) (hb : b ≤ 2 ^ (11000 * Tb n p)) : cN a b ≤ cg n p :=
  cN_le_cB (lt_Zg n p (ha.trans (Nat.pow_le_pow_right (by norm_num) (by omega))))
    (lt_Zg n p (hb.trans (Nat.pow_le_pow_right (by norm_num) (by omega))))

theorem Mg_le11 {x : ℕ} (h : x ≤ Mg n p) : x ≤ 2 ^ (11000 * Tb n p) :=
  h.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem cI_le_cg {a b : ℤ} (ha : a.natAbs ≤ Mg n p) (hb : b.natAbs ≤ Mg n p) : cI a b ≤ cg n p :=
  cN_le_cg n p (Mg_le11 n p ha) (Mg_le11 n p hb)

/-! ### The numbers of the levels -/

theorem iB_leM {i : ℕ} (hi : i ≤ J n) : AddrC.iB n p i ≤ Mg n p :=
  le_Mg_of_meets n p (iBC_meets n p hi) (by decide) (by decide)

theorem oc_leM {i : ℕ} (hi : i ≤ J n) : AddrC.oc n p i ≤ Mg n p :=
  le_Mg_of_meets n p (ocC_meets n p hi) (by decide) (by decide)

theorem nBC_leM {i : ℕ} (hi : i ≤ J n) : AddrC.nB n p i ≤ Mg n p :=
  le_Mg_of_meets n p (nBC_meets n p hi) (by decide) (by decide)

theorem nEC_leM {i : ℕ} (hi : i ≤ J n) : AddrC.nE n p i ≤ Mg n p :=
  le_Mg_of_meets n p (nEC_meets n p hi) (by decide) (by decide)

theorem colP_leM {i : ℕ} (hi : i ≤ J n) : ∀ x ∈ GenS.prmCP n p (AddrC.WC n p) i, x ≤ Mg n p := by
  rw [← colPE_val]; exact mem_le_of_getD (aeG_le n p (atomsC n p hi) colPE_KG)

theorem colB_leM {i : ℕ} (hi : i ≤ J n) : ∀ x ∈ GenS.prmCB n p (AddrC.WC n p) i, x ≤ Mg n p := by
  rw [← colBE_val]; exact mem_le_of_getD (aeG_le n p (atomsC n p hi) colBE_KG)

set_option maxRecDepth 100000 in
theorem colZE_K1000 : expK saC colZE ≤ 1000 := by decide

theorem colZ_le {i : ℕ} (hi : i ≤ J n) (k : ℕ) :
    (colZE.map (AE.eval (aC n p i))).getD k 0 ≤ 2 ^ (1000 * Tb n p) :=
  le_of_expK (one_le_T n p) (atomsC n p hi) colZE_K1000 (by norm_num) k

/-- The roots of the phases of the column stage. -/
abbrev wzR : ℤ × ℤ := (PhaseC.rootRe (Bin.PrmB.bZ n p) (estar (L n p)), PhaseC.rootIm (Bin.PrmB.bZ n p) (estar (L n p)))

theorem bZ_leT : Bin.PrmB.bZ n p ≤ 9 * Tb n p := (GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (U_le9 n p)

theorem wz_le : (wzR n p).1.natAbs ≤ 2 ^ (1000 * Tb n p) ∧ (wzR n p).2.natAbs ≤ 2 ^ (1000 * Tb n p) := by
  have hb := bZ_leT n p
  have hT := Tb_ge n p
  have h8 : 8 ≤ Bin.PrmB.bZ n p := by unfold Bin.PrmB.bZ; omega
  exact ⟨(rootRe_le h8).trans (Nat.pow_le_pow_right (by norm_num) (by omega)),
    (rootIm_le h8).trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

theorem zprm_le {z : List ℕ} (hz : ∀ k, z.getD k 0 ≤ 2 ^ (1000 * Tb n p)) :
    ∀ x ∈ (zprmC z (wzR n p)).val, x.natAbs ≤ Mg n p := by
  have hT := one_le_T n p
  obtain ⟨w1, w2⟩ := wz_le n p
  have hM : ∀ x : ℕ, x ≤ 2 ^ ((1000 + 1) * Tb n p) → x ≤ Mg n p := fun x hx =>
    hx.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hn : ∀ k, (((z.getD k 0 : ℕ) : ℤ)).natAbs ≤ Mg n p := fun k => by
    rw [Int.natAbs_natCast]; exact hM _ (pw_le_mono (hz k) (by norm_num))
  have hs : ∀ k, (((z.getD k 0 : ℕ) : ℤ) - 1).natAbs ≤ Mg n p := fun k => by
    refine (Int.natAbs_sub_le _ _).trans (hM _ ?_)
    rw [Int.natAbs_natCast]
    exact pw_add hT (hz k) (le_trans (by norm_num) (Nat.one_le_two_pow))
  have hw : ((wzR n p).1 - ((z.getD 5 0 : ℕ) : ℤ)).natAbs ≤ Mg n p := by
    refine (Int.natAbs_sub_le _ _).trans (hM _ ?_)
    rw [Int.natAbs_natCast]
    exact pw_add hT w1 (hz 5)
  intro x hx
  simp only [zprmC, val_bind, val_pure, subI_val, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hn 0
  · exact hn 1
  · exact hs 2
  · exact hs 3
  · exact hs 4
  · exact hn 5
  · exact hw
  · exact w2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact hn 6
  · exact hn 7

theorem zprmCB_leM {i : ℕ} (hi : i < J n) : ∀ x ∈ GenS.zprmCB n p (AddrC.WC n p) i, x.natAbs ≤ Mg n p := by
  rw [← zprmC_val (n := n) (p := p) (i := i) (AddrC.WC n p), ← colZE_val]
  exact zprm_le n p (colZ_le n p hi.le)

theorem tabCF_leM : ∀ x ∈ GenS.tabCF n p, x ≤ Mg n p := by
  intro x hx
  simp only [GenS.tabCF, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have h := aeG_le n p (atomsC n p hi.le) colZE_KG 8
  rw [colZE_val] at h
  exact h

/-! ### The operations of a column-word block -/

theorem colOps_le (W i : ℕ) (hi : i < J n) :
    ColT.colOps (AddrC.cP n p W i) ≤ 2 ^ 26 * ((2 ^ n) ^ 3 * Tb n p ^ 2) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ := GateX.env n p
  have hN := one_le_N n
  have hT := one_le_T n p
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
  have h := (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (c 33309) (pb_mul (c 5748) hk)) (pb_mul (pb_mul (c 2720) hk) hs)) (pb_mul (pb_mul (pb_mul (c 228) hk) hs) hK)) (pb_mul (pb_mul (pb_mul (pb_mul (c 624) hk) hs) hK) hLL)) (pb_mul (pb_mul (pb_mul (c 1592) hk) hs) hLL)) (pb_mul (pb_mul (pb_mul (c 208) hk) hs) (pb_pow hLL 2))) (pb_mul (pb_mul (c 496) hk) (pb_pow hs 2))) (pb_mul (pb_mul (pb_mul (c 416) hk) (pb_pow hs 2)) hLL)) (pb_mul (pb_mul (c 8317) hk) hLL)) (pb_mul (c 228) (pb_pow hk 2))) (pb_mul (pb_mul (c 76) (pb_pow hk 2)) hs)) (pb_mul (pb_mul (pb_mul (c 208) (pb_pow hk 2)) hs) hLL)) (pb_mul (pb_mul (c 890) (pb_pow hk 2)) hLL)) (pb_mul (pb_mul (c 728) (pb_pow hk 2)) (pb_pow hLL 2))) (pb_mul (c 7005) hs)) (pb_mul (pb_mul (c 4722) hs) hK)) (pb_mul (pb_mul (c 1574) hs) hLL)) (pb_mul (c 3664) (pb_pow hs 2))) (pb_mul (pb_mul (c 1032) (pb_pow hs 2)) hK)) (pb_mul (pb_mul (c 344) (pb_pow hs 2)) hLL)) (pb_mul (c 688) (pb_pow hs 3))) (pb_mul (c 1220) hb)) (pb_mul (c 48) (pb_pow hb 2))) (pb_mul (c 292) hq)) (pb_mul (c 12) (pb_pow hq 2))) (pb_mul (c 3136) hf)) (pb_mul (c 96) (pb_pow hf 2))) (pb_mul (c 20) h1)) (pb_mul (c 28) h2)) (pb_mul (c 24) h3))
  unfold ColT.colOps
  exact pb_fin hN hT h (by norm_num) (by norm_num) (by norm_num)

/-! ### The parts of the column stage -/

theorem JZ' : 0 + J n < 2 ^ Zg n p := by have := JZ_lt n p; omega

theorem cP1 : (mapC (fun i => evalLC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) colNE) 0 (J n)).cost ≤
    J n * (204 * og n p + cg n p) :=
  mapC_cost_le _ (one_le_Zg n p) 0 (J n) (JZ' n p) fun i _ hi => by
    rw [aMro_eq n p (i := i) (by omega)]
    have h := aeG_cost n p (atomsMr n p (i := i) (by omega)) colNE_wfG colNE_mxG
    rwa [colNE_opsG] at h

theorem g_le11 (k : ℕ) : (gls n p).getD k 0 ≤ 2 ^ (11000 * Tb n p) :=
  (gls_le n p k).trans (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem small_le11 {x : ℕ} (h : x ≤ 16) : x ≤ 2 ^ (11000 * Tb n p) :=
  h.trans (le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) (by have := Tb_ge n p; omega)))

theorem cP2 : (addN ((gls n p).getD 3 0) 3).cost ≤ cg n p := cN_le_cg n p (g_le11 n p 3) (small_le11 n p (by norm_num))

theorem iB0 : (gls n p).getD 3 0 + 3 = AddrC.iB n p 0 := by rw [gls_eq]; rfl

theorem cP3 : (recC (fun i x => addN x ((((List.range (J n)).map fun i => [AddrC.nB n p i, AddrC.nE n p i]).getD i
      []).getD 0 0)) 0 ((gls n p).getD 3 0 + 3) (J n)).cost ≤ J n * (cg n p + cg n p) := by
  rw [iB0]
  refine recC_cost_le' _ (AddrC.iB n p) (one_le_Zg n p) 0 (J n) (JZ' n p) (fun j _ hj => ?_) (fun j _ hj => ?_)
  · simp only [addN_val, getD_map_range _ _ (show j < J n by omega), List.getD_cons_zero]; rfl
  · simp only [addN_cost, getD_map_range _ _ (show j < J n by omega), List.getD_cons_zero]
    exact cN_le_cg n p (Mg_le11 n p (iB_leM n p (by omega))) (Mg_le11 n p (nBC_leM n p (by omega)))

theorem oc0 : ((List.range (J n + 1)).map (AddrC.iB n p)).getD (J n) 0 = AddrC.oc n p 0 := by
  rw [getD_map_range _ _ (by omega)]; rfl

theorem cP4 : (recC (fun i x => addN x ((((List.range (J n)).map fun i => [AddrC.nB n p i, AddrC.nE n p i]).getD i
      []).getD 1 0)) 0 (((List.range (J n + 1)).map (AddrC.iB n p)).getD (J n) 0) (J n)).cost ≤
    J n * (cg n p + cg n p) := by
  rw [oc0]
  refine recC_cost_le' _ (AddrC.oc n p) (one_le_Zg n p) 0 (J n) (JZ' n p) (fun j _ hj => ?_) (fun j _ hj => ?_)
  · simp only [addN_val, getD_map_range _ _ (show j < J n by omega), List.getD_cons_zero, List.getD_cons_succ]; rfl
  · simp only [addN_cost, getD_map_range _ _ (show j < J n by omega), List.getD_cons_zero, List.getD_cons_succ]
    exact cN_le_cg n p (Mg_le11 n p (oc_leM n p (by omega))) (Mg_le11 n p (nEC_leM n p (by omega)))

theorem cP5 : (mapC (fun i => evalLC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++
      [((List.range (J n + 1)).map (AddrC.iB n p)).getD i 0, ((List.range (J n + 1)).map (AddrC.oc n p)).getD i 0,
        AddrC.WC n p]) colPE) 0 (J n)).cost ≤ J n * (602 * og n p + cg n p) :=
  mapC_cost_le _ (one_le_Zg n p) 0 (J n) (JZ' n p) fun i _ hi => by
    rw [aC_eq n p (i := i) (by omega)]
    have h := aeG_cost n p (atomsC n p (i := i) (by omega)) colPE_wfG colPE_mxG
    rwa [colPE_opsG] at h

theorem cP6 : (mapC (fun i => evalLC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++
      [((List.range (J n + 1)).map (AddrC.iB n p)).getD i 0, ((List.range (J n + 1)).map (AddrC.oc n p)).getD i 0,
        AddrC.WC n p]) colBE) 0 (J n)).cost ≤ J n * (3527 * og n p + cg n p) :=
  mapC_cost_le _ (one_le_Zg n p) 0 (J n) (JZ' n p) fun i _ hi => by
    rw [aC_eq n p (i := i) (by omega)]
    have h := aeG_cost n p (atomsC n p (i := i) (by omega)) colBE_wfG colBE_mxG
    rwa [colBE_opsG] at h

theorem cP7 : (mapC (fun i => evalLC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++
      [((List.range (J n + 1)).map (AddrC.iB n p)).getD i 0, ((List.range (J n + 1)).map (AddrC.oc n p)).getD i 0,
        AddrC.WC n p]) colZE) 0 (J n)).cost ≤ J n * (416 * og n p + cg n p) :=
  mapC_cost_le _ (one_le_Zg n p) 0 (J n) (JZ' n p) fun i _ hi => by
    rw [aC_eq n p (i := i) (by omega)]
    have h := aeG_cost n p (atomsC n p (i := i) (by omega)) colZE_wfG colZE_mxG
    rwa [colZE_opsG] at h

theorem cP8 : (mapC (fun i => zprmC (((List.range (J n)).map fun i => colZE.map (AE.eval (aC n p i))).getD i [])
    (wzR n p)) 0 (J n)).cost ≤ J n * (4 * cg n p + cg n p) :=
  mapC_cost_le _ (one_le_Zg n p) 0 (J n) (JZ' n p) fun i _ hi => by
    rw [getD_map_range _ _ (by omega)]
    have hz := colZ_le n p (i := i) (by omega)
    obtain ⟨w1, -⟩ := wz_le n p
    have hM : ∀ x : ℕ, x ≤ 2 ^ (1000 * Tb n p) → x ≤ Mg n p := fun x hx =>
      hx.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hn : ∀ k, (((colZE.map (AE.eval (aC n p i))).getD k 0 : ℕ) : ℤ).natAbs ≤ Mg n p := fun k => by
      rw [Int.natAbs_natCast]; exact hM _ (hz k)
    have h1 : ((1 : ℤ)).natAbs ≤ Mg n p := by simpa using one_le_Mg n p
    simp only [zprmC, cost_bind, cost_pure, subI_cost, subI_val, Nat.add_zero]
    have c2 := cI_le_cg n p (hn 2) h1
    have c3 := cI_le_cg n p (hn 3) h1
    have c4 := cI_le_cg n p (hn 4) h1
    have c6 : cI (PhaseC.rootRe (Bin.PrmB.bZ n p) (estar (L n p)))
        (((colZE.map (AE.eval (aC n p i))).getD 5 0 : ℕ) : ℤ) ≤ cg n p := cI_le_cg n p (hM _ w1) (hn 5)
    omega

theorem cP9 : (mapC (fun i => (pure ((((List.range (J n)).map fun i => colZE.map (AE.eval (aC n p i))).getD i
    []).getD 8 0) : Cnt ℕ)) 0 (J n)).cost ≤ J n * (0 + cg n p) :=
  mapC_cost_le _ (one_le_Zg n p) 0 (J n) (JZ' n p) fun _ _ _ => by simp

theorem M2_lt : 63 * Mg n p ^ 2 < 2 ^ Zg n p :=
  lt_of_le_of_lt (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (one_le_Mg n p) (by norm_num))) (Mg_pow6 n p)

theorem cP10 : (GenS.progCC (J n) ((List.range (J n)).map (GenS.prmCP n p (AddrC.WC n p)))
    ((List.range (J n)).map (GenS.prmCB n p (AddrC.WC n p))) ((List.range (J n)).map (GenS.zprmCB n p (AddrC.WC n p)))
    (GenS.prmCF n p) (GenS.tabCF n p) (fun _ i => (shVR n p).pw.getD i 0) (tabTC (shVR n p))).cost ≤
    (J n * (57 + 22 * K₁ n p + 3 * K₁ n p ^ 2 + 2 ^ 26 * ((2 ^ n) ^ 3 * Tb n p ^ 2)) + 1 + 2 * J n) * cg n p := by
  have hF : ∀ x ∈ GenS.prmCF n p, x ≤ Mg n p := by
    intro x hx
    simp only [GenS.prmCF, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact lin_le_Mg n p (c := 19) (by have := KMc_le n p; omega) (by norm_num)
    · exact lin_le_Mg n p (c := 1) (by have := J_le_T n p; omega) (by norm_num)
  exact GenS.progCC_cost_le (AddrC.WC n p) (one_le_Mg n p)
    (fun i hi => GenS.envL_bnd (colP_leM n p hi.le) (fun _ j => shVR_pw_le n p j))
    (fun i hi => envLZ_B (colB_leM n p hi.le) (zprmCB_leM n p hi) (tabTC_le n p))
    (envLT_B hF (fun _ j => shVR_pw_le n p j) (tabCF_leM n p))
    (one_le_Zg n p) (M2_lt n p) (JZ_lt n p) (fun i hi => colOps_le n p _ i hi)

theorem prC_cost_i {i : ℕ} (hi : i < J n) : (prC (gls n p) i).cost ≤ 5 * cg n p := by
  have hT := Tb_ge n p
  have hG' : ∀ k, (gls n p).getD k 0 ≤ 2 ^ (531 * Tb n p) := gls_le n p
  have hiT : i ≤ 2 ^ Tb n p := (show i ≤ Tb n p by have := J_le_T n p; omega).trans Nat.lt_two_pow_self.le
  have e1 : i * (gls n p).getD 27 0 + (gls n p).getD 28 0 ≤ 2 ^ (533 * Tb n p) := by
    have := Nat.mul_le_mul hiT (hG' 27)
    have h28 := hG' 28
    rw [← pow_add] at this
    have a1 : 2 ^ (Tb n p + 531 * Tb n p) ≤ 2 ^ (533 * Tb n p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a2 : 2 ^ (531 * Tb n p) ≤ 2 ^ (533 * Tb n p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a3 := pow_eq_two_mul (k := 533 * Tb n p) (by omega)
    omega
  have e2 : (gls n p).getD 2 0 + (gls n p).getD 29 0 * (i * (gls n p).getD 27 0 + (gls n p).getD 28 0) +
      (gls n p).getD 30 0 ≤ 2 ^ (1066 * Tb n p) := by
    have := Nat.mul_le_mul (hG' 29) e1
    rw [← pow_add] at this
    have h2 := hG' 2
    have h30 := hG' 30
    have a1 : 2 ^ (531 * Tb n p + 533 * Tb n p) ≤ 2 ^ (1066 * Tb n p - 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have a2 : 2 ^ (531 * Tb n p) ≤ 2 ^ (1066 * Tb n p - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a3 := pow_eq_four_mul (k := 1066 * Tb n p) (by omega)
    omega
  have hz : ∀ x, x ≤ 2 ^ (1066 * Tb n p) → x < 2 ^ Zg n p := fun x hx =>
    lt_Zg n p (hx.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  exact prC_cost_le (hz _ (hiT.trans (Nat.pow_le_pow_right (by norm_num) (by omega))))
    (hz _ ((hG' 27).trans (Nat.pow_le_pow_right (by norm_num) (by omega))))
    (hz _ ((hG' 29).trans (Nat.pow_le_pow_right (by norm_num) (by omega))))
    (hz _ (e1.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))) (hz _ e2)

set_option maxHeartbeats 1000000 in
theorem prmCLC_cost {i : ℕ} (hi : i < J n) :
    (prmCLC (gls n p) (estar (L n p)) (dLs n) (sLs n) (lvDs n p) (tn3V n p) i).cost ≤ 21 * cg n p := by
  have hT := Tb_ge n p
  have hT1 : 1 ≤ Tb n p := by omega
  have c0 := prC_cost_i n p hi
  have hg : ∀ k, (gls n p).getD k 0 ≤ 2 ^ (600 * Tb n p) := fun k =>
    (gls_le n p k).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hi1 : i ≤ 2 ^ (1 * Tb n p) := pw_one (show i ≤ Tb n p by have := J_le_T n p; omega)
  have h16 : 16 ≤ 2 ^ (1 * Tb n p) := pw_one (show 16 ≤ Tb n p by omega)
  have h19 : 19 ≤ 2 ^ (1 * Tb n p) := pw_one (show 19 ≤ Tb n p by omega)
  have hdL : (dLs n).getD i 0 ≤ 2 ^ (1 * Tb n p) := by
    rw [dLs, getD_map_range _ _ (by omega)]
    exact ((dimR_le_N n hi.le).trans (N_le_T n p)).trans (by rw [one_mul])
  have hsL : (sLs n).getD (i + 1) 0 ≤ 2 ^ (1 * Tb n p) := by
    rw [sLs, getD_map_range _ _ (by omega)]
    exact ((s_le_N n _).trans (N_le_T n p)).trans (by rw [one_mul])
  have htn : (tn3V n p).getD i 0 ≤ 2 ^ (2000 * Tb n p) := getD_le_of (tn3V_le n p) i
  have hds : ((lvDs n p).getD i dflt).1.getD 42 0 ≤ 2 ^ (400 * Tb n p) := lvDs_le n p i 42
  have hb : ∀ x a, x ≤ 2 ^ (a * Tb n p) → a ≤ 11000 → x ≤ 2 ^ (11000 * Tb n p) := fun x a hx ha =>
    pw_le_mono hx ha
  have x1 := pw_mul hi1 (hg 27)
  have x2 := pw_add hT1 (pw_le_mono x1 (le_refl _)) (pw_le_mono h16 (show 1 ≤ 1 + 600 by norm_num))
  have x3 := pw_mul (hg 29) x2
  have x4 := pw_add hT1 (pw_le_mono (hg 2) (show 600 ≤ 600 + (1 + 600 + 1) by norm_num)) x3
  have y2 := pw_add hT1 (pw_le_mono x1 (le_refl _)) (pw_le_mono h19 (show 1 ≤ 1 + 600 by norm_num))
  have y3 := pw_mul (hg 29) y2
  have y4 := pw_add hT1 (pw_le_mono (hg 2) (show 600 ≤ 600 + (1 + 600 + 1) by norm_num)) y3
  have d1 := pw_add hT1 hdL hsL
  have d2 := pw_mul d1 d1
  have z1 := pw_mul hi1 (hg 7)
  have z2 := pw_add hT1 htn (pw_le_mono z1 (show 1 + 600 ≤ 2000 by norm_num))
  have z3 := pw_add hT1 (pw_le_mono (hg 16) (show 600 ≤ 2000 + 1 by norm_num)) z2
  simp only [prmCLC, cost_bind, cost_pure, mulN_cost, addN_cost, mulN_val, addN_val, Nat.add_zero]
  have k1 := cN_le_cg n p (hb _ _ hi1 (by norm_num)) (hb _ _ (hg 27) (by norm_num))
  have k2 := cN_le_cg n p (hb _ _ x1 (by norm_num)) (hb _ _ h16 (by norm_num))
  have k3 := cN_le_cg n p (hb _ _ (hg 29) (by norm_num)) (hb _ _ x2 (by norm_num))
  have k4 := cN_le_cg n p (hb _ _ (hg 2) (by norm_num)) (hb _ _ x3 (by norm_num))
  have k5 := cN_le_cg n p (hb _ _ x4 (by norm_num)) (hb _ _ (hg 30) (by norm_num))
  have k6 := cN_le_cg n p (hb _ _ x1 (by norm_num)) (hb _ _ h19 (by norm_num))
  have k7 := cN_le_cg n p (hb _ _ (hg 29) (by norm_num)) (hb _ _ y2 (by norm_num))
  have k8 := cN_le_cg n p (hb _ _ (hg 2) (by norm_num)) (hb _ _ y3 (by norm_num))
  have k9 := cN_le_cg n p (hb _ _ y4 (by norm_num)) (hb _ _ (hg 30) (by norm_num))
  have k10 := cN_le_cg n p (hb _ _ hdL (by norm_num)) (hb _ _ hsL (by norm_num))
  have k11 := cN_le_cg n p (hb _ _ d1 (by norm_num)) (hb _ _ d1 (by norm_num))
  have k12 := cN_le_cg n p (hb _ _ d2 (by norm_num)) (hb _ _ d2 (by norm_num))
  have k13 := cN_le_cg n p (hb _ _ hi1 (by norm_num)) (hb _ _ (hg 7) (by norm_num))
  have k14 := cN_le_cg n p (hb _ _ htn (by norm_num)) (hb _ _ z1 (by norm_num))
  have k15 := cN_le_cg n p (hb _ _ (hg 16) (by norm_num)) (hb _ _ z2 (by norm_num))
  have k16 := cN_le_cg n p (hb _ _ z3 (by norm_num)) (hb _ _ hds (by norm_num))
  omega

theorem cP11 : (mapC (prmCLC (gls n p) (estar (L n p)) (dLs n) (sLs n) (lvDs n p) (tn3V n p)) 0 (J n)).cost ≤
    J n * (21 * cg n p + cg n p) :=
  mapC_cost_le _ (one_le_Zg n p) 0 (J n) (JZ' n p) fun i _ hi => prmCLC_cost n p (by omega)

/-! ### The column stage -/

/-- **The cost of the counted column stage**: at most `4749 J og + 2^27 N³ T³ cg`. -/
theorem stageC_cost : (stageCR n p (J n) (d₀ n) (sLs n) (dLs n) (gls n p) (estar (L n p)) (AddrC.WC n p)
    (lvDs n p) (tn3V n p) (wzR n p) (shVR n p)).cost ≤
    4749 * J n * og n p + 2 ^ 27 * ((2 ^ n) ^ 3 * Tb n p ^ 3) * cg n p := by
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
      (Nat.add_le_add (cP9 n p) (Nat.add_le_add (cP10 n p) (cP11 n p))))))))))
  refine c.trans ?_
  have hJ := J_le_T n p
  have hT := Tb_ge n p
  have hK : K₁ n p ≤ 9 * Tb n p := (GateX.env n p).2.2.2.2.2.1.trans (U_le9 n p)
  have hK2 : K₁ n p ^ 2 ≤ 81 * Tb n p ^ 2 := by
    calc K₁ n p ^ 2 ≤ (9 * Tb n p) ^ 2 := Nat.pow_le_pow_left hK 2
      _ = 81 * Tb n p ^ 2 := by ring
  have hs : J n * (95 + 22 * K₁ n p + 3 * K₁ n p ^ 2) + 2 ≤ 2 ^ 10 * ((2 ^ n) ^ 3 * Tb n p ^ 3) := by
    have e1 : J n * (95 + 22 * K₁ n p + 3 * K₁ n p ^ 2) ≤ Tb n p * (95 + 22 * (9 * Tb n p) + 3 * (81 * Tb n p ^ 2)) :=
      Nat.mul_le_mul hJ (by omega)
    have e2 : Tb n p * (95 + 22 * (9 * Tb n p) + 3 * (81 * Tb n p ^ 2)) = 95 * Tb n p + 198 * Tb n p ^ 2 +
        243 * Tb n p ^ 3 := by ring
    have e3 : Tb n p ≤ Tb n p ^ 3 := Nat.le_self_pow (by norm_num) _
    have e4 : Tb n p ^ 2 ≤ Tb n p ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have e5 : Tb n p ^ 3 ≤ (2 ^ n) ^ 3 * Tb n p ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hs2 : J n * (2 ^ 26 * ((2 ^ n) ^ 3 * Tb n p ^ 2)) ≤ 2 ^ 26 * ((2 ^ n) ^ 3 * Tb n p ^ 3) := by
    calc J n * (2 ^ 26 * ((2 ^ n) ^ 3 * Tb n p ^ 2)) ≤ Tb n p * (2 ^ 26 * ((2 ^ n) ^ 3 * Tb n p ^ 2)) :=
          Nat.mul_le_mul_right _ hJ
      _ = 2 ^ 26 * ((2 ^ n) ^ 3 * Tb n p ^ 3) := by ring
  generalize og n p = O
  generalize cg n p = C
  generalize (2 ^ n) ^ 3 * Tb n p ^ 3 = X at *
  generalize (2 ^ n) ^ 3 * Tb n p ^ 2 = Y at *
  nlinarith

end PrmC

end Gen

end LinearQuerySynthesis
