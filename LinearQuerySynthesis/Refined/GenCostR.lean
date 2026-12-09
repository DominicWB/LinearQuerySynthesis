/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCostC

set_option autoImplicit false

/-!
# The cost of counted generation: the levels of the erasure stage

The cost of the data of a level of the erasure stage (its numbers, the tables of its decoder over the field and the
positions of its decoder): at most `3602 og + 2^31 N² T⁷` (`rowLv_cost`).
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

variable (n p : ℕ)

/-! ### The field tables -/

theorem pow_congr2 {a b : ℕ} (h : a = b) : (2 : ℕ) ^ a = 2 ^ b := by rw [h]

/-- The cost bound of an entry of a field table. -/
abbrev Yc : ℕ := (Zc n p + 2) ^ 3 * cB (Zc n p)

theorem Yc_le : Yc n p ≤ 2 ^ 22 * Tb n p ^ 5 := by
  have hT := Tb_ge n p
  have h1 : (Zc n p + 2) ^ 3 ≤ 1331 * Tb n p ^ 3 := by
    calc (Zc n p + 2) ^ 3 ≤ (11 * Tb n p) ^ 3 := Nat.pow_le_pow_left (by unfold Zc; omega) 3
      _ = 1331 * Tb n p ^ 3 := by ring
  have h2 : cB (Zc n p) ≤ 1764 * Tb n p ^ 2 := by
    unfold cB Zc
    calc 4 * (2 * (10 * Tb n p) + 1) ^ 2 ≤ 4 * (21 * Tb n p) ^ 2 := by gcongr; omega
      _ = 1764 * Tb n p ^ 2 := by ring
  calc Yc n p ≤ (1331 * Tb n p ^ 3) * (1764 * Tb n p ^ 2) := Nat.mul_le_mul h1 h2
    _ = 2347884 * Tb n p ^ 5 := by ring
    _ ≤ 2 ^ 22 * Tb n p ^ 5 := Nat.mul_le_mul_right _ (by norm_num)

theorem fM_ne : GenS.FieldC.fM n ≠ 0 := by
  intro h0
  have h := modulus_size n
  rw [show modulus n = GenS.FieldC.fM n from rfl, h0] at h
  simp at h

theorem fS_eq : GenS.FieldC.fS n = fieldDeg n + 1 := modulus_size n

theorem fZ : 2 * (GenS.FieldC.fM n).size + 2 ≤ Zc n p := by
  have := fS_eq n
  have := m_le_T n p
  have := Tb_ge n p
  show 2 * GenS.FieldC.fS n + 2 ≤ 10 * Tb n p
  omega

theorem TZc {x : ℕ} (h : x ≤ 2 ^ (3 * Tb n p)) : 2 * x + 1 < 2 ^ Zc n p := by
  have hT := Tb_ge n p
  have h2 : 2 * 2 ^ (3 * Tb n p) + 1 < 2 ^ (3 * Tb n p + 2) := by
    rw [pow_add]; have := Nat.one_le_two_pow (n := 3 * Tb n p); omega
  calc 2 * x + 1 ≤ 2 * 2 ^ (3 * Tb n p) + 1 := by omega
    _ < 2 ^ (3 * Tb n p + 2) := h2
    _ ≤ 2 ^ Zc n p := Nat.pow_le_pow_right (by norm_num) (by unfold Zc; omega)

theorem T2N_le (x : ℕ) (hx : x ≤ Tb n p * Tb n p * 2 ^ Tb n p) : x ≤ 2 ^ (3 * Tb n p) := by
  have h1 : Tb n p ≤ 2 ^ Tb n p := Nat.lt_two_pow_self.le
  calc x ≤ Tb n p * Tb n p * 2 ^ Tb n p := hx
    _ ≤ 2 ^ Tb n p * 2 ^ Tb n p * 2 ^ Tb n p := by gcongr
    _ = 2 ^ (3 * Tb n p) := by rw [← pow_add, ← pow_add]; ring_nf

theorem sm_facts (i : ℕ) : s n (i + 1) ≤ 2 ^ Tb n p ∧ fieldDeg n ≤ Tb n p ∧ L n p ≤ Tb n p :=
  ⟨(s_le_N n _).trans (N_le_T n p), m_le_T n p, by have := L_le_T n p; omega⟩

theorem kZg {k : ℕ} (hk : k ≤ 2 ^ (3 * Tb n p)) : 0 + k < 2 ^ Zg n p :=
  by have := lt_Zg n p (hk.trans (Nat.pow_le_pow_right (by norm_num) (by omega))); omega

theorem bn_cost (i : ℕ) : (tabC (GenS.FieldC.bnC (GenS.FieldC.fM n) (GenS.FieldC.fS n) (GenS.FieldC.fP n)
    (s n (i + 1)) (fieldDeg n)) (L n p * fieldDeg n * s n (i + 1))).cost ≤
    L n p * fieldDeg n * s n (i + 1) * (20 * Yc n p + cg n p) := by
  obtain ⟨hs, hm, hL⟩ := sm_facts n p i
  have hk : L n p * fieldDeg n * s n (i + 1) ≤ 2 ^ (3 * Tb n p) :=
    T2N_le n p _ (Nat.mul_le_mul (Nat.mul_le_mul hL hm) hs)
  refine mapC_cost_le _ (one_le_Zg n p) 0 _ (kZg n p hk) fun x _ hx => ?_
  simp only [cost_bind, cost_pure, Nat.add_zero]
  have hm1 := one_le_fieldDeg n
  have hfS := fS_eq n
  exact GenS.FieldC.bnC_cost_le (fM_ne n) (fZ n p) (by have := TZc n p (x := s n (i + 1)) (by
      exact hs.trans (Nat.pow_le_pow_right (by norm_num) (by omega))); omega) hm1
    (by show fieldDeg n < GenS.FieldC.fS n; omega) (TZc n p (by omega))

theorem ca_cost (i : ℕ) : (tabC (GenS.FieldC.caC (GenS.FieldC.fM n) (GenS.FieldC.fS n) (GenS.FieldC.fP n)
    (s n (i + 1)) (fieldDeg n)) (s n (i + 1) * (s n (i + 1) + 1) * fieldDeg n)).cost ≤
    s n (i + 1) * (s n (i + 1) + 1) * fieldDeg n * (20 * Yc n p + cg n p) := by
  obtain ⟨hs, hm, hL⟩ := sm_facts n p i
  have hT0 := Tb_ge n p
  have hk : s n (i + 1) * (s n (i + 1) + 1) * fieldDeg n ≤ 2 ^ (3 * Tb n p) := by
    have h2 : s n (i + 1) + 1 ≤ 2 ^ (Tb n p + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := Tb n p); omega
    have hm' : fieldDeg n ≤ 2 ^ (Tb n p - 1) := by
      have := Nat.lt_two_pow_self (n := Tb n p - 1); have := Tb_ge n p; omega
    calc s n (i + 1) * (s n (i + 1) + 1) * fieldDeg n ≤ 2 ^ Tb n p * 2 ^ (Tb n p + 1) * 2 ^ (Tb n p - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul hs h2) hm'
      _ = 2 ^ (3 * Tb n p) := by rw [← pow_add, ← pow_add]; exact pow_congr2 (by omega)
  refine mapC_cost_le _ (one_le_Zg n p) 0 _ (kZg n p hk) fun x _ hx => ?_
  simp only [cost_bind, cost_pure, Nat.add_zero]
  have hm1 := one_le_fieldDeg n
  have hfS := fS_eq n
  have hsZ := TZc n p (x := s n (i + 1)) (hs.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  exact GenS.FieldC.caC_cost_le (fM_ne n) (fZ n p) (by omega) hm1 (by show fieldDeg n < GenS.FieldC.fS n; omega)
    (by have := TZc n p (x := x) (by omega); omega)

theorem cm_cost (i : ℕ) : (tabC (GenS.FieldC.cmC (GenS.FieldC.fM n) (GenS.FieldC.fS n) (GenS.FieldC.fP n)
    (s n (i + 1)) (fieldDeg n)) (s n (i + 1) * (s n (i + 1) + 1) * fieldDeg n * fieldDeg n)).cost ≤
    s n (i + 1) * (s n (i + 1) + 1) * fieldDeg n * fieldDeg n * (30 * Yc n p + cg n p) := by
  obtain ⟨hs, hm, hL⟩ := sm_facts n p i
  have hT0 := Tb_ge n p
  have hk : s n (i + 1) * (s n (i + 1) + 1) * fieldDeg n * fieldDeg n ≤ 2 ^ (3 * Tb n p) := by
    have h2 : s n (i + 1) + 1 ≤ 2 ^ (Tb n p + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := Tb n p); omega
    have hm2 : fieldDeg n * fieldDeg n ≤ 2 ^ (Tb n p - 1) := by
      have : fieldDeg n * fieldDeg n ≤ Tb n p * Tb n p := Nat.mul_le_mul hm hm
      have h3 : Tb n p * Tb n p ≤ 2 ^ (Tb n p - 1) := by
        have hT := Tb_ge n p
        have a := Nat.lt_two_pow_self (n := (Tb n p - 1) / 2)
        have b : 2 ^ ((Tb n p - 1) / 2) * 2 ^ ((Tb n p - 1) / 2) ≤ 2 ^ (Tb n p - 1) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have c : Tb n p ≤ 2 ^ ((Tb n p - 1) / 2) := by
          have : 2 ^ 11 ≤ 2 ^ ((Tb n p - 1) / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h4 : Tb n p ≤ 2 * ((Tb n p - 1) / 2) + 2 := by omega
          have h5 : 2 * ((Tb n p - 1) / 2) + 2 ≤ 2 ^ ((Tb n p - 1) / 2) := by
            have := Nat.lt_two_pow_self (n := (Tb n p - 1) / 2 - 10)
            have e : 2 ^ ((Tb n p - 1) / 2) = 2 ^ ((Tb n p - 1) / 2 - 10) * 1024 := by
              rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, ← pow_add]; congr 1; omega
            omega
          omega
        nlinarith
      omega
    calc s n (i + 1) * (s n (i + 1) + 1) * fieldDeg n * fieldDeg n
        = s n (i + 1) * (s n (i + 1) + 1) * (fieldDeg n * fieldDeg n) := by ring
      _ ≤ 2 ^ Tb n p * 2 ^ (Tb n p + 1) * 2 ^ (Tb n p - 1) := Nat.mul_le_mul (Nat.mul_le_mul hs h2) hm2
      _ = 2 ^ (3 * Tb n p) := by rw [← pow_add, ← pow_add]; exact pow_congr2 (by omega)
  refine mapC_cost_le _ (one_le_Zg n p) 0 _ (kZg n p hk) fun x _ hx => ?_
  simp only [cost_bind, cost_pure, Nat.add_zero]
  have hm1 := one_le_fieldDeg n
  have hfS := fS_eq n
  have hsZ := TZc n p (x := s n (i + 1)) (hs.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  exact GenS.FieldC.cmC_cost_le (fM_ne n) (fZ n p) (by omega) hm1 (by show fieldDeg n < GenS.FieldC.fS n; omega)
    (by have := TZc n p (x := x) (by omega); omega)

/-! ### The data of a level -/

theorem oRd_le_L {i j : ℕ} (hj : j ≤ L n p + 1) : (dP0 n p i).oRd j ≤ oRdL n p i := by
  unfold oRdL
  rw [oRd_sum, oRd_sum]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (show j ≤ (dP0 n p i).L + 1 from hj))

theorem oRdL_leM {i : ℕ} (hi : i ≤ J n) : oRdL n p i ≤ Mg n p :=
  le_Mg_of_meets n p (oRdL_meets n p hi) (by decide) (by decide)

theorem rowDE_le {i : ℕ} (hi : i ≤ J n) (k : ℕ) : (rowDE.map (AE.eval (aRw n p i))).getD k 0 ≤ Mg n p :=
  aeG_le n p (atomsRw n p hi) rowDE_KG k

theorem oD_leM {i j : ℕ} (hi : i ≤ J n) (hj : j ≤ Tb n p) : (dP0 n p i).oD j 0 ≤ Mg n p := by
  have h := aeG_le n p (atomsRd n p hi hj) rdE_KG 2
  rw [rdE_val] at h
  exact h

theorem tt_le {i j : ℕ} : (dP0 n p i).tt j ≤ Prm.L n p := by
  show Min.min _ _ ≤ Prm.L n p
  exact (_root_.min_le_right _ _).trans (Nat.div_le_self _ _)

set_option maxHeartbeats 1000000 in
/-- **The cost of the data of a level of the erasure stage.** -/
theorem rowLv_cost {i : ℕ} (hi : i < J n) :
    (rowLvC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (AddrR.oc n p i) (AddrR.WR n p)
      (rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)).val.1
      (rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)).val.2 (L n p) (fieldDeg n) (GenS.FieldC.fM n)
      (GenS.FieldC.fS n) (GenS.FieldC.fP n) (shVR n p).pw (peuV n p) (rtV n) (eusV n p)).cost ≤
      3602 * og n p + 2 ^ 31 * ((2 ^ n) ^ 2 * Tb n p ^ 7) := by
  have hT := Tb_ge n p
  have hax : aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++ [AddrR.oc n p i, AddrR.WR n p,
      ((List.range (L n p + 2)).map (dP0 n p i).oRd).getD (L n p + 1) 0,
      ((List.range (L n p + 2)).map (dP0 n p i).oRd).getD (L n p + 1) 0] = aRw n p i := by
    rw [aMro_eq n p (by omega), getD_map_range _ _ (by omega), aRw, oRdLW, oRd_W n p i (AddrR.WR n p) 0]
    rfl
  have hDE := rowDE_val n p i
  have h6 : AddrR.oDe n p i ≤ Mg n p := by
    have := rowDE_le n p (i := i) hi.le 6; rw [hDE] at this; exact this
  have h8 : (AddrR.dP n p (AddrR.WR n p) i).oR0 (AddrR.oDe n p i) ≤ Mg n p := by
    have := rowDE_le n p (i := i) hi.le 8; rw [hDE] at this; exact this
  simp only [rowLvC, rdsC_val (le_of_lt hi), cost_bind, cost_pure, evalLC_val, hax, rowDE_val, mulN_val, addN_val,
    mulN_cost, addN_cost, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
  have e1 : (evalLC (aRw n p i) rowPE).cost ≤ 678 * og n p := by
    have h := aeG_cost n p (atomsRw n p hi.le) rowPE_wfG rowPE_mxG; rwa [rowPE_opsG] at h
  have e2 : (evalLC (aRw n p i) rowBE).cost ≤ 2563 * og n p := by
    have h := aeG_cost n p (atomsRw n p hi.le) rowBE_wfG rowBE_mxG; rwa [rowBE_opsG] at h
  have e3 : (evalLC (aRw n p i) rowDE).cost ≤ 361 * og n p := by
    have h := aeG_cost n p (atomsRw n p hi.le) rowDE_wfG rowDE_mxG; rwa [rowDE_opsG] at h
  obtain ⟨hs, hm, hL⟩ := sm_facts n p i
  have hT1 : 1 ≤ Tb n p := by omega
  have hb : ∀ x a, x ≤ 2 ^ (a * Tb n p) → a ≤ 11000 → x ≤ 2 ^ (11000 * Tb n p) := fun x a hx ha =>
    pw_le_mono hx ha
  have hL1 : L n p ≤ 2 ^ (1 * Tb n p) := pw_one hL
  have hm1 : fieldDeg n ≤ 2 ^ (1 * Tb n p) := pw_one hm
  have hs1 : s n (i + 1) ≤ 2 ^ (1 * Tb n p) := by rw [one_mul]; exact hs
  have hone : 1 ≤ 2 ^ (1 * Tb n p) := Nat.one_le_two_pow
  have hLm := pw_mul hL1 hm1
  have hss := pw_add hT1 hs1 hone
  have hs2 := pw_mul hs1 hss
  have hs3 := pw_mul hs2 hm1
  have hMg : ∀ x, x ≤ Mg n p → x ≤ 2 ^ (2000 * Tb n p) := fun x hx => hx
  have k1 := cN_le_cg n p (hb _ _ hL1 (by norm_num)) (hb _ _ hm1 (by norm_num))
  have k2 := cN_le_cg n p (hb _ _ hLm (by norm_num)) (hb _ _ hs1 (by norm_num))
  have k3 := cN_le_cg n p (hb _ _ hs1 (by norm_num)) (hb _ _ hone (by norm_num))
  have k4 := cN_le_cg n p (hb _ _ hs1 (by norm_num)) (hb _ _ hss (by norm_num))
  have k5 := cN_le_cg n p (hb _ _ hs2 (by norm_num)) (hb _ _ hm1 (by norm_num))
  have k6 := cN_le_cg n p (hb _ _ hs3 (by norm_num)) (hb _ _ hm1 (by norm_num))
  have k7 := cN_le_cg n p (hb _ _ (hMg _ h6) (by norm_num)) (hb _ _ hLm (by norm_num))
  have t1 := bn_cost n p i
  have t2 := ca_cost n p i
  have t3 := cm_cost n p i
  have hJZ : 0 + (L n p + 1) < 2 ^ Zg n p := by
    have := lt_Zg n p (show L n p + 1 ≤ 2 ^ (12000 * Tb n p) from
      (show L n p + 1 ≤ Tb n p by have := L_le_T n p; omega).trans (Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))))
    omega
  have t4 : (mapC (fun j => do
      let x ← addN ((AddrR.dP n p (AddrR.WR n p) i).oR0 (AddrR.oDe n p i))
        ((List.map (dP0 n p i).oRd (List.range (L n p + 2))).getD j 0)
      addN x (((List.map (fun j => [(dP0 n p i).tt j, (dP0 n p i).nRd j, (dP0 n p i).oD j 0])
        (List.range (L n p + 1))).getD j []).getD 2 0)) 0 (L n p + 1)).cost ≤ (L n p + 1) * (2 * cg n p + cg n p) := by
    refine mapC_cost_le _ (one_le_Zg n p) 0 _ hJZ fun j _ hj => ?_
    have hj' : j < L n p + 1 := by omega
    simp only [cost_bind, addN_cost, addN_val, getD_map_range _ _ hj', getD_map_range _ _ (show j < L n p + 2 by omega),
      List.getD_cons_zero, List.getD_cons_succ]
    have o1 : (dP0 n p i).oRd j ≤ 2 ^ (2000 * Tb n p) :=
      (oRd_le_L n p (by omega)).trans (oRdL_leM n p hi.le)
    have o2 : (dP0 n p i).oD j 0 ≤ 2 ^ (2000 * Tb n p) := oD_leM n p hi.le (by have := L_le_T n p; omega)
    have o3 := pw_add hT1 (hMg _ h8) o1
    have c1 := cN_le_cg n p (hb _ _ (hMg _ h8) (by norm_num)) (hb _ _ o1 (by norm_num))
    have c2 := cN_le_cg n p (hb _ _ o3 (by norm_num)) (hb _ _ (pw_le_mono o2 (show 2000 ≤ 2001 by norm_num))
      (by norm_num))
    omega
  have t5 : (mapC (fun j => (pure (((List.map (fun j => [(dP0 n p i).tt j, (dP0 n p i).nRd j, (dP0 n p i).oD j 0])
      (List.range (L n p + 1))).getD j []).getD 0 0) : Cnt ℕ)) 0 (L n p + 1)).cost ≤ (L n p + 1) * (0 + cg n p) :=
    mapC_cost_le _ (one_le_Zg n p) 0 _ hJZ fun _ _ _ => by simp
  -- the numbers
  have hY := Yc_le n p
  have hcg := cg_le n p
  have hk2 : L n p * fieldDeg n * s n (i + 1) ≤ Tb n p * Tb n p * 2 ^ n :=
    Nat.mul_le_mul (Nat.mul_le_mul hL hm) (s_le_N n _)
  have hk4 : s n (i + 1) * (s n (i + 1) + 1) * fieldDeg n ≤ 2 ^ n * (2 * 2 ^ n) * Tb n p :=
    Nat.mul_le_mul (Nat.mul_le_mul (s_le_N n _) (by have := s_le_N n (i + 1); have := one_le_N n; omega)) hm
  have hk5 : s n (i + 1) * (s n (i + 1) + 1) * fieldDeg n * fieldDeg n ≤ 2 ^ n * (2 * 2 ^ n) * Tb n p * Tb n p :=
    Nat.mul_le_mul hk4 hm
  have hT3 : Tb n p ^ 2 * 2 ^ 32 ≤ 2 ^ 26 * Tb n p ^ 5 := by
    have : 2 ^ 6 ≤ Tb n p ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ Tb n p by omega) 3)
    calc Tb n p ^ 2 * 2 ^ 32 = 2 ^ 26 * (2 ^ 6 * Tb n p ^ 2) := by ring
      _ ≤ 2 ^ 26 * (Tb n p ^ 3 * Tb n p ^ 2) := by gcongr
      _ = 2 ^ 26 * Tb n p ^ 5 := by ring
  have hY30 : 30 * Yc n p + cg n p ≤ 2 ^ 28 * Tb n p ^ 5 := by
    have : cg n p ≤ 2 ^ 26 * Tb n p ^ 5 := hcg.trans (by rw [Nat.mul_comm]; exact hT3)
    omega
  have hY20 : 20 * Yc n p + cg n p ≤ 2 ^ 28 * Tb n p ^ 5 :=
    le_trans (by omega : 20 * Yc n p + cg n p ≤ 30 * Yc n p + cg n p) hY30
  have b1 := Nat.mul_le_mul hk2 hY20
  have b2 := Nat.mul_le_mul hk4 hY20
  have b3 := Nat.mul_le_mul hk5 hY30
  have hN := one_le_N n
  have hX1 : Tb n p * Tb n p * 2 ^ n * (2 ^ 28 * Tb n p ^ 5) ≤ 2 ^ 28 * ((2 ^ n) ^ 2 * Tb n p ^ 7) := by
    have e : Tb n p * Tb n p * 2 ^ n * (2 ^ 28 * Tb n p ^ 5) = 2 ^ 28 * (2 ^ n * Tb n p ^ 7) := by ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _))
  have hX2 : 2 ^ n * (2 * 2 ^ n) * Tb n p * (2 ^ 28 * Tb n p ^ 5) ≤ 2 ^ 29 * ((2 ^ n) ^ 2 * Tb n p ^ 7) := by
    have e : 2 ^ n * (2 * 2 ^ n) * Tb n p * (2 ^ 28 * Tb n p ^ 5) = 2 ^ 29 * ((2 ^ n) ^ 2 * Tb n p ^ 6) := by ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num)))
  have hX3 : 2 ^ n * (2 * 2 ^ n) * Tb n p * Tb n p * (2 ^ 28 * Tb n p ^ 5) ≤ 2 ^ 29 * ((2 ^ n) ^ 2 * Tb n p ^ 7) := by
    have e : 2 ^ n * (2 * 2 ^ n) * Tb n p * Tb n p * (2 ^ 28 * Tb n p ^ 5) = 2 ^ 29 * ((2 ^ n) ^ 2 * Tb n p ^ 7) := by
      ring
    rw [e]
  have hsmall : (7 + 4 * (L n p + 1)) * cg n p ≤ 2 ^ 28 * ((2 ^ n) ^ 2 * Tb n p ^ 7) := by
    have h1 : 7 + 4 * (L n p + 1) ≤ 5 * Tb n p := by have := L_le_T n p; omega
    have h2 : (7 + 4 * (L n p + 1)) * cg n p ≤ (5 * Tb n p) * (2 ^ 32 * Tb n p ^ 2) := Nat.mul_le_mul h1 hcg
    have h3 : (5 * Tb n p) * (2 ^ 32 * Tb n p ^ 2) = 5 * 2 ^ 32 * Tb n p ^ 3 := by ring
    have h4 : 5 * 2 ^ 32 * Tb n p ^ 3 ≤ 2 ^ 28 * Tb n p ^ 7 := by
      have : 5 * 2 ^ 4 ≤ Tb n p ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 3 ≤ Tb n p by omega) 4)
      calc 5 * 2 ^ 32 * Tb n p ^ 3 = 2 ^ 28 * (5 * 2 ^ 4 * Tb n p ^ 3) := by ring
        _ ≤ 2 ^ 28 * (Tb n p ^ 4 * Tb n p ^ 3) := by gcongr
        _ = 2 ^ 28 * Tb n p ^ 7 := by ring
    have h5 : Tb n p ^ 7 ≤ (2 ^ n) ^ 2 * Tb n p ^ 7 := Nat.le_mul_of_pos_left _ (by positivity)
    calc (7 + 4 * (L n p + 1)) * cg n p ≤ 5 * 2 ^ 32 * Tb n p ^ 3 := by rw [← h3]; exact h2
      _ ≤ 2 ^ 28 * Tb n p ^ 7 := h4
      _ ≤ 2 ^ 28 * ((2 ^ n) ^ 2 * Tb n p ^ 7) := Nat.mul_le_mul_left _ h5
  have hX : (7 + 4 * (L n p + 1)) * cg n p = 7 * cg n p + (L n p + 1) * (2 * cg n p + cg n p) +
      (L n p + 1) * (0 + cg n p) := by ring
  generalize og n p = O at *
  generalize cg n p = C at *
  generalize (2 ^ n) ^ 2 * Tb n p ^ 7 = X at *
  omega

end PrmC

end Gen

end LinearQuerySynthesis
