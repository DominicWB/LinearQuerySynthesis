/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCostR2

set_option autoImplicit false

/-!
# The cost of counted generation: the erasure stage, assembled

The bounds of the environments of the counted program of the erasure stage (the numbers of its words, of its
row-word blocks and of its decoders, and its tables), the operations of its decoders and row-word blocks, and the
cost of the whole counted erasure stage: at most `2⁵² N² T¹⁰` in the cost model of `Gen.Basic`.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

/-! ### The bits of the field tables -/

theorem bitC_le1 (x h : ℕ) : (GenS.FieldC.bitC x h).val ≤ 1 := by
  rw [GenS.FieldC.bitC_val]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))

theorem bnC_le1 (f fs pw s m x : ℕ) : (GenS.FieldC.bnC f fs pw s m x).val ≤ 1 := by
  simp only [GenS.FieldC.bnC, val_bind]; exact bitC_le1 _ _

theorem rtC_le1 (f fs pw m x : ℕ) : (GenS.FieldC.rtC f fs pw m x).val ≤ 1 := by
  simp only [GenS.FieldC.rtC, val_bind]; exact bitC_le1 _ _

theorem caC_le1 (f fs pw s m x : ℕ) : (GenS.FieldC.caC f fs pw s m x).val ≤ 1 := by
  simp only [GenS.FieldC.caC, val_bind]; exact bitC_le1 _ _

theorem cmC_le1 (f fs pw s m x : ℕ) : (GenS.FieldC.cmC f fs pw s m x).val ≤ 1 := by
  simp only [GenS.FieldC.cmC, val_bind]; exact bitC_le1 _ _

theorem tabC_le1 {f : ℕ → Cnt ℕ} (hf : ∀ x, (f x).val ≤ 1) (k i : ℕ) : ((tabC f k).val.getD i 0).natAbs ≤ 1 := by
  rcases Nat.lt_or_ge i k with hi | hi
  · rw [tabC_get hi]; exact hf i
  · have hl : (tabC f k).val.length = k := by rw [tabC, mapC_val0, List.length_map, List.length_range]
    rw [List.getD_eq_default _ _ (by omega)]; simp

/-! ### The data of a level, in general -/

section RowLvG

variable {a : List ℕ} {oc W : ℕ} {rd : List (List ℕ)} {oR : List ℕ} {L m fM fS fP M : ℕ} {pw peu rt : List ℤ}
  {eus : List ℕ}

theorem rowLvC_ld : (rowLvC a oc W rd oR L m fM fS fP pw peu rt eus).val.ld =
    (rowDE.map (AE.eval (a ++ [oc, W, oR.getD (L + 1) 0, oR.getD (L + 1) 0]))).take 10 := by
  simp only [rowLvC, val_bind, val_pure, evalLC_val]

theorem rowLvC_tn2 : ((rowLvC a oc W rd oR L m fM fS fP pw peu rt eus).val.tn).getD 2 [] =
    (List.range (L + 1)).map fun j => (rd.getD j []).getD 0 0 := by
  simp only [rowLvC, val_bind, val_pure, mapC_val0, List.getD_cons_succ, List.getD_cons_zero]

theorem rowLvC_tz_le (hM : 1 ≤ M) (hpw : ∀ i, (pw.getD i 0).natAbs ≤ M)
    (hpeu : ∀ i, (peu.getD i 0).natAbs ≤ M) (hrt : ∀ i, (rt.getD i 0).natAbs ≤ M) (t i : ℕ) :
    (((rowLvC a oc W rd oR L m fM fS fP pw peu rt eus).val.tz.getD t []).getD i 0).natAbs ≤ M := by
  simp only [rowLvC, val_bind, val_pure]
  match t with
  | 0 => exact hpw i
  | 1 => exact hpeu i
  | 2 => exact (tabC_le1 (fun x => bnC_le1 _ _ _ _ _ x) _ i).trans hM
  | 3 => exact hrt i
  | 4 => exact (tabC_le1 (fun x => caC_le1 _ _ _ _ _ x) _ i).trans hM
  | 5 => exact (tabC_le1 (fun x => cmC_le1 _ _ _ _ _ x) _ i).trans hM
  | _ + 6 => simp

theorem rowLvC_tn_le (heus : ∀ x ∈ eus, x ≤ M) (hoR : ∀ x ∈ oR, x ≤ M)
    (htt : ∀ j < L + 1, (rd.getD j []).getD 0 0 ≤ M)
    (hp0 : (rowDE.map (AE.eval (a ++ [oc, W, oR.getD (L + 1) 0, oR.getD (L + 1) 0]))).getD 6 0 +
      (rowDE.map (AE.eval (a ++ [oc, W, oR.getD (L + 1) 0, oR.getD (L + 1) 0]))).getD 7 0 ≤ M)
    (hpd : ∀ j < L + 1, (rowDE.map (AE.eval (a ++ [oc, W, oR.getD (L + 1) 0, oR.getD (L + 1) 0]))).getD 8 0 +
      oR.getD j 0 + (rd.getD j []).getD 2 0 ≤ M) :
    ∀ l ∈ (rowLvC a oc W rd oR L m fM fS fP pw peu rt eus).val.tn, ∀ x ∈ l, x ≤ M := by
  intro l hl x hx
  simp only [rowLvC, val_bind, val_pure, evalLC_val, addN_val, mapC_val0, List.mem_cons, List.not_mem_nil,
    or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact heus x hx
  · exact hoR x hx
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact htt j (List.mem_range.1 hj)
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact hp0
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact hpd j (List.mem_range.1 hj)

end RowLvG

variable (n p : ℕ)

/-! ### The numbers and tables of the erasure stage -/

theorem T_le_Mg {x : ℕ} (h : x ≤ Tb n p) : x ≤ Mg n p := lin_le_Mg n p (c := 1) (by omega) (by norm_num)

theorem rowP_leM {i : ℕ} (hi : i ≤ J n) : ∀ x ∈ GenS.prmRP n p (AddrR.WR n p) i, x ≤ Mg n p := by
  rw [← rowPE_val]; exact mem_le_of_getD (aeG_le n p (atomsRw n p hi) rowPE_KG)

theorem rowB_leM {i : ℕ} (hi : i ≤ J n) : ∀ x ∈ GenS.prmRB n p (AddrR.WR n p) i, x ≤ Mg n p := by
  rw [← rowBE_val]; exact mem_le_of_getD (aeG_le n p (atomsRw n p hi) rowBE_KG)

theorem tabRC_le (t i : ℕ) : (tabRC (shVR n p) t i).natAbs ≤ Mg n p := by
  match t with
  | 0 => exact shVR_pw_le n p i
  | 1 => exact tabTC_le n p 3 i
  | 2 => exact tabTC_le n p 4 i
  | _ + 3 => simp [tabRC]

theorem mgL_le (W i : ℕ) : ∀ x ∈ RowT.mgL (AddrR.rP n p W i), x ≤ Mg n p := by
  intro x hx
  simp only [RowT.mgL, List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  have hj' : j < L n p := hj
  have hL := L_le_T n p
  have htD := tD_le n p
  have hT := Tb_ge n p
  show (2 ^ AddrR.tD n p + (j + 1) - 1) / (j + 1) ≤ Mg n p
  refine (Nat.div_le_self _ _).trans ?_
  have h1 : 2 ^ AddrR.tD n p ≤ 2 ^ (127 * Tb n p) := Nat.pow_le_pow_right (by norm_num) htD
  have h2 : Tb n p ≤ 2 ^ (127 * Tb n p) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3 : 2 ^ (127 * Tb n p) + 2 ^ (127 * Tb n p) ≤ Mg n p := by
    rw [← two_mul, ← pow_succ']; exact pow_le_Mg n p (by omega)
  omega

theorem prmRF_le : ∀ x ∈ GenS.prmRF n p, x ≤ Mg n p := by
  intro x hx
  simp only [GenS.prmRF, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact lin_le_Mg n p (c := 19) (by have := KMr_le n p; omega) (by norm_num)
  · exact T_le_Mg n p (J_le_T n p)

theorem tabRF_le : ∀ x ∈ GenS.tabRF n p, x ≤ Mg n p := by
  intro x hx
  simp only [GenS.tabRF, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have h := rowDE_le n p hi.le 10
  rw [rowDE_val] at h
  exact h

theorem eus_leM : ∀ x ∈ eusV n p, x ≤ Mg n p := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
  rw [List.mem_range] at hu
  have hT := Tb_ge n p
  have he : eu (L n p) (u + 1) ≤ 9 * Tb n p :=
    (Bin.eu_le_estar (by omega) (by omega)).trans ((GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (U_le9 n p))
  exact lin_le_Mg n p (c := 9) he (by norm_num)

theorem peu_leM (u : ℕ) : ((peuV n p).getD u 0).natAbs ≤ Mg n p := by
  refine getDz_le_of (fun x hx => ?_) u
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
  rw [List.mem_range] at hv
  have hT := Tb_ge n p
  have he : eu (L n p) (v + 1) ≤ 9 * Tb n p :=
    (Bin.eu_le_estar (by omega) (by omega)).trans ((GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (U_le9 n p))
  exact pow_le_Mg n p (k := eu (L n p) (v + 1)) (by omega)

theorem rt_leM (i : ℕ) : ((rtV n).getD i 0).natAbs ≤ Mg n p :=
  (tabC_le1 (fun x => rtC_le1 _ _ _ _ x) _ i).trans (one_le_Mg n p)

theorem oR_leM {i : ℕ} (hi : i < J n) : ∀ x ∈ (List.range (L n p + 2)).map (dP0 n p i).oRd, x ≤ Mg n p := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  rw [List.mem_range] at hj
  exact (oRd_le_L n p (by omega)).trans (oRdL_leM n p hi.le)

set_option maxRecDepth 100000 in
theorem rowDE_K526 : expK saRw rowDE ≤ 526 := by decide

set_option maxRecDepth 100000 in
theorem rdE_K16 : expK saRd rdE ≤ 16 := by decide

theorem dd_le {i : ℕ} (hi : i ≤ J n) (k : ℕ) : (rowDE.map (AE.eval (aRw n p i))).getD k 0 ≤ 2 ^ (526 * Tb n p) :=
  le_of_expK (one_le_T n p) (atomsRw n p hi) rowDE_K526 (by norm_num) k

theorem oD_le16 {i j : ℕ} (hi : i ≤ J n) (hj : j ≤ Tb n p) : (dP0 n p i).oD j 0 ≤ 2 ^ (16 * Tb n p) := by
  have h := le_of_expK (one_le_T n p) (atomsRd n p hi hj) rdE_K16 (by norm_num) 2
  rw [rdE_val] at h
  exact h

theorem oRdL_le17 {i : ℕ} (hi : i ≤ J n) : oRdL n p i ≤ 2 ^ (17 * Tb n p) := by
  have e1 : sbORd.2.2.1 = 17 := by decide
  have e2 : sbORd.2.2.2 = 1 := by decide
  have h := (oRdL_meets n p hi).2 (by rw [e2]; decide)
  rwa [e1, e2, pow_one] at h

theorem sum3_le {a b c : ℕ} (ha : a ≤ 2 ^ (526 * Tb n p)) (hb : b ≤ 2 ^ (526 * Tb n p))
    (hc : c ≤ 2 ^ (526 * Tb n p)) : a + b + c ≤ Mg n p := by
  have h : 4 * 2 ^ (526 * Tb n p) ≤ Mg n p := by
    have e : 4 * 2 ^ (526 * Tb n p) = 2 ^ (526 * Tb n p + 2) := by rw [pow_add]; ring
    rw [e]; exact pow_le_Mg n p (by have := Tb_ge n p; omega)
  omega

/-! ### The data of a level -/

theorem axR {i : ℕ} (hi : i < J n) : aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++ [AddrR.oc n p i, AddrR.WR n p,
      ((List.range (L n p + 2)).map (dP0 n p i).oRd).getD (L n p + 1) 0,
      ((List.range (L n p + 2)).map (dP0 n p i).oRd).getD (L n p + 1) 0] = aRw n p i := by
  rw [aMro_eq n p (by omega), getD_map_range _ _ (by omega), aRw, oRdLW, oRd_W n p i (AddrR.WR n p) 0]
  rfl

/-- The data of level `i + 1` of the erasure stage. -/
abbrev rLv (i : ℕ) : RowLv := (rowLvC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (AddrR.oc n p i) (AddrR.WR n p)
  (rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)).val.1
  (rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)).val.2 (L n p) (fieldDeg n) (GenS.FieldC.fM n)
  (GenS.FieldC.fS n) (GenS.FieldC.fP n) (shVR n p).pw (peuV n p) (rtV n) (eusV n p)).val

theorem rLv_ld {i : ℕ} (hi : i < J n) : (rLv n p i).ld = (rowDE.map (AE.eval (aRw n p i))).take 10 := by
  simp only [rLv, rowLvC_ld, rdsC_val hi.le]
  rw [axR n p hi]

theorem rLv_tn2 {i : ℕ} (hi : i < J n) :
    (rLv n p i).tn.getD 2 [] = (List.range (L n p + 1)).map (dP0 n p i).tt := by
  simp only [rLv, rowLvC_tn2, rdsC_val hi.le]
  refine List.map_congr_left fun j hj => ?_
  rw [getD_map_range _ _ (List.mem_range.1 hj)]
  rfl

/-- **The numbers and tables of the decoder of a level are at most `M_g`.** -/
theorem rowLv_envB {i : ℕ} (hi : i < J n) :
    EnvB (GenS.envDL (rLv n p i).ld (rLv n p i).tz (rLv n p i).tn) (Mg n p) := by
  have hT := Tb_ge n p
  have hL := L_le_T n p
  refine envD_B ?_ (fun t j => rowLvC_tz_le (one_le_Mg n p) (shVR_pw_le n p) (peu_leM n p) (rt_leM n p) t j) ?_
  · rw [rLv_ld n p hi]
    intro x hx
    exact mem_le_of_getD (rowDE_le n p hi.le) x (List.mem_of_mem_take hx)
  · refine rowLvC_tn_le (eus_leM n p) ?_ ?_ ?_ ?_
    · rw [rdsC_val hi.le]; exact oR_leM n p hi
    · intro j hj
      rw [rdsC_val hi.le]
      dsimp only
      rw [getD_map_range _ _ hj]
      exact (tt_le n p).trans (T_le_Mg n p (by omega))
    · rw [rdsC_val hi.le]
      dsimp only
      rw [axR n p hi]
      have h6 := dd_le n p hi.le 6
      have h7 := dd_le n p hi.le 7
      have := sum3_le n p h6 h7 (Nat.zero_le (2 ^ (526 * Tb n p)))
      omega
    · intro j hj
      rw [rdsC_val hi.le]
      dsimp only
      rw [axR n p hi, getD_map_range _ _ (show j < L n p + 2 by omega), getD_map_range _ _ hj]
      exact sum3_le n p (dd_le n p hi.le 8)
        ((oRd_le_L n p (by omega)).trans ((oRdL_le17 n p hi.le).trans (Nat.pow_le_pow_right (by norm_num) (by omega))))
        ((oD_le16 n p hi.le (by omega)).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- **The operations of the decoder of a level.** -/
theorem rowLv_ob {i : ℕ} (hi : i < J n) :
    GenS.DecT.levX.ob (GenS.envDL (rLv n p i).ld (rLv n p i).tz (rLv n p i).tn) [] ≤
      7876 * ((2 ^ n + 1) * Tb n p ^ 7) := by
  have hT := one_le_T n p
  have hL := L_le_T n p
  have hm := m_le_T n p
  have hld := rLv_ld n p hi
  have hdd := rowDE_val n p i
  have e1 : (rLv n p i).ld.getD 1 0 = s n (i + 1) := by rw [hld, hdd]; rfl
  have e2 : (rLv n p i).ld.getD 2 0 = L n p := by rw [hld, hdd]; rfl
  have e3 : (rLv n p i).ld.getD 3 0 = fieldDeg n := by rw [hld, hdd]; rfl
  have e7 : (rLv n p i).ld.getD 7 0 = L n p * fieldDeg n := by rw [hld, hdd]; rfl
  have hB : lmax ((rLv n p i).tn.getD 2 []) ≤ Tb n p := by
    rw [rLv_tn2 n p hi]
    exact lmax_le fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      exact (tt_le n p).trans (by omega)
  have h := GenS.DecT.levX_ob_le (E := GenS.envDL (rLv n p i).ld (rLv n p i).tz (rLv n p i).tn) hT
    (show (rLv n p i).ld.getD 2 0 ≤ Tb n p by rw [e2]; omega)
    (show (rLv n p i).ld.getD 3 0 ≤ Tb n p by rw [e3]; exact hm)
    (show (rLv n p i).ld.getD 7 0 ≤ Tb n p * Tb n p by rw [e7]; exact Nat.mul_le_mul (by omega) hm)
    hB
  refine h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_))
  show (rLv n p i).ld.getD 1 0 + 1 ≤ 2 ^ n + 1
  rw [e1]
  have := s_le_N n (i + 1)
  omega

/-- **The operations of a row-word block of the erasure stage.** -/
theorem rowOps_leR (W i : ℕ) (hi : i < J n) :
    RowT.rowOps (AddrR.rP n p W i) ≤ 2 ^ 17 * ((2 ^ n) ^ 2 * Tb n p ^ 2) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ := GateX.env n p
  have hN := one_le_N n
  have hT := one_le_T n p
  have hk : PB (2 ^ n) (Tb n p) 1 1 0 (AddrR.rP n p W i).k := pb_N (dimR_le_N n hi.le)
  have hs : PB (2 ^ n) (Tb n p) 1 1 0 (AddrR.rP n p W i).s := pb_N (s_le_N n _)
  have hLL : PB (2 ^ n) (Tb n p) 9 0 1 (AddrR.rP n p W i).L := pbT n p _ hL
  have hq : PB (2 ^ n) (Tb n p) 9 0 1 (AddrR.rP n p W i).qQ := pbT n p _ hqQ
  have hf : PB (2 ^ n) (Tb n p) 9 0 1 (AddrR.rP n p W i).bF := pbT n p _ hbF
  have h1 : PB (2 ^ n) (Tb n p) 9 0 1 (AddrR.rP n p W i).K₁ := pbT n p _ hK₁
  have h2 : PB (2 ^ n) (Tb n p) 9 0 1 (AddrR.rP n p W i).K₂ := pbT n p _ hK₂
  have h3 : PB (2 ^ n) (Tb n p) 9 0 1 (AddrR.rP n p W i).Kh := pbT n p _ hKh
  have c : ∀ k, PB (2 ^ n) (Tb n p) k 0 0 k := fun k => pb_const le_rfl
  have h := pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT
    (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT
    (pb_add hN hT (pb_add hN hT (c 13930) (pb_mul (c 2474) hLL)) (pb_mul (pb_mul (c 481) hLL) hk))
    (pb_mul (pb_mul (c 496) hLL) hs)) (pb_mul (c 295) (pb_pow hLL 2))) (pb_mul (c 2026) hk))
    (pb_mul (pb_mul (c 404) hk) hs)) (pb_mul (c 196) (pb_pow hk 2))) (pb_mul (c 2104) hs))
    (pb_mul (c 208) (pb_pow hs 2))) (pb_mul (c 284) hq)) (pb_mul (c 12) (pb_pow hq 2))) (pb_mul (c 3136) hf))
    (pb_mul (c 96) (pb_pow hf 2))) (pb_mul (c 12) h1)) (pb_mul (c 32) h2)) (pb_mul (c 24) h3)
  unfold RowT.rowOps
  exact pb_fin hN hT h (by norm_num) (by norm_num) (by norm_num)

/-! ### The small products -/

theorem TT_le11 : Tb n p * Tb n p ≤ 2 ^ (11000 * Tb n p) := by
  have h : Tb n p * Tb n p ≤ 2 ^ Tb n p * 2 ^ Tb n p :=
    Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
  rw [← pow_add] at h
  exact h.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem mm_cost : (mulN (fieldDeg n) (fieldDeg n)).cost ≤ cg n p := by
  rw [mulN_cost]; exact cN_le_cg n p (T_le11 n p (m_le_T n p)) (T_le11 n p (m_le_T n p))

theorem m3_cost : (mulN (fieldDeg n * fieldDeg n) (fieldDeg n)).cost ≤ cg n p := by
  rw [mulN_cost]
  exact cN_le_cg n p ((Nat.mul_le_mul (m_le_T n p) (m_le_T n p)).trans (TT_le11 n p)) (T_le11 n p (m_le_T n p))

theorem Lm_cost : (mulN (L n p) (fieldDeg n)).cost ≤ cg n p := by
  rw [mulN_cost]
  exact cN_le_cg n p (T_le11 n p (by have := L_le_T n p; omega)) (T_le11 n p (m_le_T n p))

end PrmC

end Gen

end LinearQuerySynthesis
