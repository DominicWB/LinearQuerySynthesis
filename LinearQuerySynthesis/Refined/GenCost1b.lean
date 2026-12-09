/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCost1

set_option autoImplicit false

/-!
# The cost of counted generation: the first stage

**`prog1R_cost`**: for an admissible input, the counted first stage (the chain length, the width of the number of
the address, the numbers of the stage, the tables of the permutation blocks, the matrix words and the program) costs
at most `(2^34 N² T⁷ + 2^25 N³ T⁴) cg + (3 Zr + 7) cB Zr + 1747 og`, where `Zr = 14000 T⁴ + 16` is the word size
of the number of register values.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

variable (n p : ℕ)

/-- The word size of the number of register values. -/
abbrev Zr : ℕ := 14000 * Tb n p ^ 4 + 16

/-! ### The data of the levels -/

theorem lvDs_zero {i : ℕ} (hi : J n ≤ i) (k : ℕ) : ((lvDs n p).getD i dflt).1.getD k 0 = 0 := by
  have h : (lvDs n p).length ≤ i := by simp only [lvDs, List.length_map, List.length_range]; omega
  rw [List.getD_eq_default _ _ h]
  rfl

theorem lvDs_le (i k : ℕ) : ((lvDs n p).getD i dflt).1.getD k 0 ≤ 2 ^ (400 * Tb n p) := by
  rcases Nat.lt_or_ge i (J n) with hi | hi
  · rw [lvDs_num n p hi]; exact lvRE_le400 n p hi.le k
  · rw [lvDs_zero n p hi]; exact Nat.zero_le _

theorem chLenC_val_le : ∀ i, (chLenC (lvDs n p) i).val ≤ min i (J n) * (2 * 2 ^ (400 * Tb n p))
  | 0 => by simp [chLenC]
  | i + 1 => by
    have ih := chLenC_val_le i
    simp only [chLenC, val_bind, addN_val]
    rcases Nat.lt_or_ge i (J n) with hi | hi
    · have h1 := lvDs_le n p i 43
      have h2 := lvDs_le n p i 57
      rw [min_eq_left (by omega : i + 1 ≤ J n)]
      rw [min_eq_left hi.le] at ih
      generalize 2 ^ (400 * Tb n p) = B at *
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [lvDs_zero n p hi, lvDs_zero n p hi, min_eq_right (by omega : J n ≤ i + 1)]
      rw [min_eq_right hi] at ih
      omega

theorem bLC_val_le : ∀ i l, (bLC (lvDs n p) i l).val ≤ min i (J n) * (2 * 2 ^ (400 * Tb n p))
  | 0, _ => by simp [bLC]
  | i + 1, l => by
    have ih := bLC_val_le i l
    simp only [bLC, val_bind, eqN_val]
    by_cases h : i + 1 = l
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, val_bind, addN_val]
      rcases Nat.lt_or_ge i (J n) with hi | hi
      · have h1 := lvDs_le n p i 45
        have h2 := lvDs_le n p i 57
        rw [min_eq_left (by omega : i + 1 ≤ J n)]
        rw [min_eq_left hi.le] at ih
        generalize 2 ^ (400 * Tb n p) = B at *
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · rw [lvDs_zero n p hi, lvDs_zero n p hi, min_eq_right (by omega : J n ≤ i + 1)]
        rw [min_eq_right hi] at ih
        omega

theorem minJ_le (i : ℕ) : min i (J n) * (2 * 2 ^ (400 * Tb n p)) ≤ 2 ^ (402 * Tb n p) := by
  have hT := Tb_ge n p
  have h1 : min i (J n) ≤ 2 ^ Tb n p := (min_le_right _ _).trans ((J_le_T n p).trans Nat.lt_two_pow_self.le)
  have h2 : 2 ^ Tb n p * (2 * 2 ^ (400 * Tb n p)) ≤ 2 ^ (402 * Tb n p) := by
    rw [show 402 * Tb n p = Tb n p + 1 + 400 * Tb n p + (Tb n p - 1) by omega, pow_add, pow_add, pow_add]
    have : 1 ≤ 2 ^ (Tb n p - 1) := Nat.one_le_two_pow
    calc 2 ^ Tb n p * (2 * 2 ^ (400 * Tb n p)) = 2 ^ Tb n p * 2 ^ 1 * 2 ^ (400 * Tb n p) * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  exact (Nat.mul_le_mul_right _ h1).trans h2

theorem X500_lt : 2 ^ (500 * Tb n p) < 2 ^ Zg n p := lt_Zg n p (Nat.pow_le_pow_right (by norm_num) (by omega))

/-! ### The cost of the first stage -/

theorem cB_le_cg {Z : ℕ} (h : Z ≤ Zg n p) : cB Z ≤ cg n p := cB_mono h

theorem gls_lt (k : ℕ) : (gls n p).getD k 0 < 2 ^ (531 * Tb n p + 1) :=
  lt_of_le_of_lt (gls_le n p k) (Nat.pow_lt_pow_right (by norm_num) (by omega))

theorem pow_eq_two_mul {k : ℕ} (h : 1 ≤ k) : 2 ^ k = 2 * 2 ^ (k - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel h]
  rw [pow_succ]; ring

theorem pow_eq_four_mul {k : ℕ} (h : 2 ≤ k) : 2 ^ k = 4 * 2 ^ (k - 2) := by
  conv_lhs => rw [← Nat.sub_add_cancel h]
  rw [pow_add]; ring

/-! #### The parts of the first stage -/

theorem p1_c1 : (chLenC (lvDs n p) (J n)).cost ≤ 2 * J n * cg n p :=
  chLenC_cost_le (X500_lt n p) (fun i => (lvDs_le n p i 43).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (fun i => (lvDs_le n p i 57).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (fun i => (chLenC_val_le n p i).trans ((minJ_le n p i).trans (Nat.pow_le_pow_right (by norm_num) (by omega))))
    (J n)

theorem FD_leT : AddrP.FD n p ≤ 1458 * Tb n p ^ 3 := by simpa using (FD_meets n p).1 (by decide)

theorem rads_len_lt : (AddrP.rads n p).length < 2 ^ Zg n p :=
  lt_Zg n p ((show (AddrP.rads n p).length = AddrP.FD n p from rfl) ▸
    ((FD_leT n p).trans (poly_le_exp (small_le_T n p (by norm_num)))).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem p1_c2 : (lenC (AddrP.rads n p)).cost ≤ AddrP.FD n p * cg n p := lenC_cost_le (rads_len_lt n p)

theorem p1_c3 : (subN (AddrP.rads n p).length 3).cost ≤ cg n p :=
  cN_le_cB (rads_len_lt n p) (lt_Zg n p (show 3 ≤ 2 ^ (12000 * Tb n p) from
    le_trans (by norm_num : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by have := Tb_ge n p; omega))))

theorem p1_c4 : (pw2C n).cost ≤ n * cg n p :=
  (pw2C_cost_le n).trans (Nat.mul_le_mul_left _ (cB_le_cg n p (by unfold Zg; have := (Tb_facts n p).1; omega)))

theorem cRTop_leZ : Bin.PrmB.cRTop n p ≤ 2 ^ (13122 * Tb n p ^ 4) := by
  have hw := AddrP.cRTop_le n p
  have hw2 := GateX.w_le n p
  have hU := U_le9 n p
  have hU4 : GateX.U n p ^ 4 ≤ 6561 * Tb n p ^ 4 := by
    calc GateX.U n p ^ 4 ≤ (9 * Tb n p) ^ 4 := Nat.pow_le_pow_left hU 4
      _ = 6561 * Tb n p ^ 4 := by ring
  exact hw.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem p1_c5 : (anC (J n) (2 ^ n) (Bin.PrmB.cRTop n p)).cost ≤ (3 * Zr n p + 7) * cB (Zr n p) := by
  have hT := Tb_ge n p
  refine anC_cost_le (by unfold Zr; omega) ?_ (one_le_N n) (AddrS.cRTop_pos n p)
  have hcR := cRTop_leZ n p
  have hNT : 2 ^ n ≤ 2 ^ Tb n p := N_le_T n p
  have hJ8 : (J n + 1) * 8 + 1 ≤ 2 ^ Tb n p := by
    have := T_small n p; have := J_le_T n p; omega
  have hT4 : Tb n p ≤ Tb n p ^ 4 := Nat.le_self_pow (by norm_num) _
  calc ((J n + 1) * 8 + 1) * (2 ^ n * Bin.PrmB.cRTop n p)
      ≤ 2 ^ Tb n p * (2 ^ Tb n p * 2 ^ (13122 * Tb n p ^ 4)) := by gcongr
    _ = 2 ^ (Tb n p + Tb n p + 13122 * Tb n p ^ 4) := by rw [← pow_add, ← pow_add, Nat.add_assoc]
    _ < 2 ^ Zr n p := Nat.pow_lt_pow_right (by norm_num) (by unfold Zr; omega)

theorem p1_c6 : (evalLC (aG n p) globE).cost ≤ 1747 * og n p := by
  have h := aeG_cost n p (atomsG n p) globE_wf (globE_mx.trans (by norm_num))
  rwa [globE_ops] at h

theorem NZ_lt : 2 ^ n < 2 ^ Zg n p :=
  lt_Zg n p (Nat.pow_le_pow_right (by norm_num) (by have := (Tb_facts n p).1; omega))

theorem JZ_lt : J n < 2 ^ Zg n p :=
  lt_Zg n p (((J_le_T n p).trans Nat.lt_two_pow_self.le).trans
    (Nat.pow_le_pow_right (by norm_num) (by have := Tb_ge n p; omega)))

theorem p1_c7 : (mapC (fun i => addN ((dLs n).getD i 0) ((sLs n).getD (i + 1) 0)) 0 (J n)).cost ≤
    J n * (cg n p + cg n p) := by
  refine mapC_cost_le _ (one_le_Zg n p) 0 (J n) (by have := JZ_lt n p; omega) fun j _ hj => ?_
  have hj' : j < J n := by omega
  simp only [dLs, sLs, getD_map_range _ _ (by omega : j < J n + 2), getD_map_range _ _ (by omega : j + 1 < J n + 3)]
  exact cN_le_cB (lt_of_le_of_lt (dimR_le_N n hj'.le) (NZ_lt n p)) (lt_of_le_of_lt (s_le_N n _) (NZ_lt n p))

theorem p1_c8 : (mapC (prC (gls n p)) 0 (J n)).cost ≤ J n * (5 * cg n p + cg n p) := by
  have hT := Tb_ge n p
  have hG' : ∀ k, (gls n p).getD k 0 ≤ 2 ^ (531 * Tb n p) := gls_le n p
  refine mapC_cost_le _ (one_le_Zg n p) 0 (J n) (by have := JZ_lt n p; omega) fun i _ hi => ?_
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

theorem p1_c9 : (mapC (fun i => do
    let i1 ← addN i 1
    bLC (lvDs n p) (J n) i1) 0 (J n)).cost ≤ J n * ((3 * J n + 1) * cg n p + cg n p) := by
  have hT := Tb_ge n p
  have hJT := J_le_T n p
  refine mapC_cost_le _ (one_le_Zg n p) 0 (J n) (by have := JZ_lt n p; omega) fun i _ hi => ?_
  simp only [cost_bind, addN_cost, addN_val]
  have h2T : 2 * Tb n p < 2 ^ Zg n p := lt_Zg n p ((show 2 * Tb n p ≤ 2 ^ (2 * Tb n p) from
    Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have d1 : cN i 1 ≤ cg n p := cN_le_cB (by omega) (by omega)
  have d2 := bLC_cost_le (X500_lt n p) (one_le_Zg n p)
    (fun i => (lvDs_le n p i 45).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (fun i => (lvDs_le n p i 57).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (fun i l => by
      have h1 := lvDs_le n p i 45
      have h2 := lvDs_le n p i 57
      have h3 := (bLC_val_le n p i l).trans (minJ_le n p i)
      have a1 : 2 ^ (400 * Tb n p) ≤ 2 ^ (500 * Tb n p - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have a2 : 2 ^ (402 * Tb n p) ≤ 2 ^ (500 * Tb n p - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have a3 := pow_eq_four_mul (k := 500 * Tb n p) (by omega)
      omega)
    (J n) (i + 1) (by omega)
  calc cN i 1 + (bLC (lvDs n p) (J n) (i + 1)).cost ≤ cg n p + 3 * J n * cg n p := Nat.add_le_add d1 d2
    _ = (3 * J n + 1) * cg n p := by ring

theorem p1_c10 : (mapC (fun i => (pure (((lvDs n p).getD i dflt).1.getD 10 0) : Cnt ℕ)) 0 (J n)).cost ≤
    J n * (0 + cg n p) :=
  mapC_cost_le _ (one_le_Zg n p) 0 (J n) (by have := JZ_lt n p; omega) fun _ _ _ => by simp

theorem p1_c11 (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    (mwsC n Uin (dimR (d₀ n) (s n) (J n))).cost ≤ (10 * (2 ^ n * 2 ^ n) + 2) * cg n p := by
  have hT := Tb_ge n p
  rw [dimR_top n]
  refine mwsC_cost_le Uin (one_le_Zg n p) ?_ (NZ_lt n p)
  refine lt_Zg n p ?_
  have : 2 ^ n * 2 ^ n ≤ 2 ^ (2 * Tb n p) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by have := (Tb_facts n p).1; omega)
  have h2 : 2 * 2 ^ (2 * Tb n p) + 1 ≤ 2 ^ (2 * Tb n p + 2) := by
    rw [pow_add]; have : 1 ≤ 2 ^ (2 * Tb n p) := Nat.one_le_two_pow
    omega
  calc 2 * (2 ^ n * 2 ^ n) + 1 ≤ 2 * 2 ^ (2 * Tb n p) + 1 := by omega
    _ ≤ 2 ^ (2 * Tb n p + 2) := h2
    _ ≤ 2 ^ (12000 * Tb n p) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The environments of the first stage at its true numbers and tables. -/
abbrev P1t (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) : GenS.FirstT.P1Envs :=
  p1EnvsOf (gls n p) (AddrP.rads n p) (tn1R n) (tn2R n p) (tn3V n p) (tn4R n)
    (mwsC n Uin (dimR (d₀ n) (s n) (J n))).val (lvDs n p)

theorem P1t_ch (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    GenS.LvT.ChFit (P1t n p Uin).ch (Mg n p) (Zg n p) (P1t n p Uin).J (P1t n p Uin).oA := by
  have hT := Tb_ge n p
  have hJg : (gls n p).getD 22 0 = J n := by rw [gls_eq]; rfl
  show GenS.LvT.ChFit (chEnvsOf (lvDs n p)) (Mg n p) (Zg n p) ((gls n p).getD 22 0) ((gls n p).getD 16 0)
  rw [hJg]
  refine chFit_lvDs n p (J n) le_rfl _ ?_
  have h16 := gls_le n p 16
  have hJ1 : J n + 1 ≤ 2 ^ Tb n p := ((Tb_facts n p).2.1).trans Nat.lt_two_pow_self.le
  have : 8 * 2 ^ (400 * Tb n p) * (J n + 1) ≤ 2 ^ (404 * Tb n p) := by
    calc 8 * 2 ^ (400 * Tb n p) * (J n + 1) ≤ 2 ^ 3 * 2 ^ (400 * Tb n p) * 2 ^ Tb n p := by gcongr; norm_num
      _ = 2 ^ (3 + 400 * Tb n p + Tb n p) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (404 * Tb n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a1 : 2 ^ (531 * Tb n p) ≤ 2 ^ (12000 * Tb n p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a2 : 2 ^ (404 * Tb n p) ≤ 2 ^ (12000 * Tb n p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a3 := pow_eq_two_mul (k := 12000 * Tb n p) (by omega)
  exact lt_Zg n p (by omega)

theorem p1_c12 (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (hA : AddrP.Adm n p Uin) :
    (GenS.FirstT.prog1C (P1t n p Uin)).cost ≤
      (2 ^ 33 * ((2 ^ n) ^ 2 * Tb n p ^ 7) + 2 ^ 25 * ((2 ^ n) ^ 3 * Tb n p ^ 4)) * cg n p := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := p1_envB (ds := lvDs n p) (gls_leM n p) (rads_leM n p) (tn1R_le n p)
    (tn2R_le n p) (tn3V_le n p) (tn4R_le n p) (mw_le n p Uin hA)
  have c := GenS.FirstT.prog1C_cost_le (one_le_Mg n p) (one_le_Zg n p) e1 e2 e3 e4 e5 (GenS.envG_tabOK _ _ _ _)
    (GenS.envG_tabOK _ _ _ _) (GenS.envG_tabOK _ _ _ _) (GenS.envG_tabOK _ _ _ _) (GenS.envG_tabOK _ _ _ _)
    (P1t_ch n p Uin)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (one_le_Mg n p) (by norm_num))) (Mg_pow6 n p))
  refine c.trans (Nat.mul_le_mul_right _ ?_)
  have hp1 := p1Ops_le n p (tn2R n p) (tn3V n p) (tn4R n) (mwsC n Uin (dimR (d₀ n) (s n) (J n))).val (lvDs n p)
  have hJg : (gls n p).getD 22 0 = J n := by rw [gls_eq]; rfl
  have hch : GenS.LvT.chOps (P1t n p Uin).ch (P1t n p Uin).J ≤ J n * (2 ^ 25 * ((2 ^ n) ^ 3 * Tb n p ^ 3)) := by
    show GenS.LvT.chOps (chEnvsOf (lvDs n p)) ((gls n p).getD 22 0) ≤ _
    rw [hJg]
    exact chOps_le n p (J n) le_rfl
  have hB1 : J n * (2 ^ 25 * ((2 ^ n) ^ 3 * Tb n p ^ 3)) ≤ 2 ^ 25 * ((2 ^ n) ^ 3 * Tb n p ^ 4) := by
    calc J n * (2 ^ 25 * ((2 ^ n) ^ 3 * Tb n p ^ 3)) ≤ Tb n p * (2 ^ 25 * ((2 ^ n) ^ 3 * Tb n p ^ 3)) :=
          Nat.mul_le_mul_right _ (J_le_T n p)
      _ = 2 ^ 25 * ((2 ^ n) ^ 3 * Tb n p ^ 4) := by ring
  exact Nat.add_le_add hp1 (hch.trans hB1)

/-- **The cost of the counted first stage.** -/
theorem prog1R_cost (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (hA : AddrP.Adm n p Uin) :
    (prog1R n p Uin (J n) (d₀ n) (sLs n) (dLs n) (AddrP.rads n p) (Bin.PrmB.cRTop n p) (lvDs n p)).cost ≤
      (2 ^ 34 * ((2 ^ n) ^ 2 * Tb n p ^ 7) + 2 ^ 25 * ((2 ^ n) ^ 3 * Tb n p ^ 4)) * cg n p +
        (3 * Zr n p + 7) * cB (Zr n p) + 1747 * og n p := by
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
  simp only [prog1R, cost_bind, hcl, lenC_val, subN_val, pw2C_val, anC_val, evalLC_val, hdJ, hat, cost_pure,
    Nat.add_zero]
  rw [htn1, htn2, tn3_val, htn4]
  have hsum : 2 * J n + AddrP.FD n p + 1 + n + J n * 2 + J n * 6 + J n * (3 * J n + 2) + J n +
      (10 * (2 ^ n * 2 ^ n) + 2) ≤ 2 ^ 33 * ((2 ^ n) ^ 2 * Tb n p ^ 7) := by
    have hn' : n ≤ Tb n p := by have := (Tb_facts n p).1; omega
    have hJJ : J n * (3 * J n + 2) ≤ 5 * Tb n p ^ 2 := by
      calc J n * (3 * J n + 2) ≤ Tb n p * (3 * Tb n p + 2) := Nat.mul_le_mul hJT (by omega)
        _ ≤ 5 * Tb n p ^ 2 := by nlinarith
    have hFD := FD_leT n p
    have hA1 : Tb n p ^ 3 ≤ (2 ^ n) ^ 2 * Tb n p ^ 7 :=
      calc Tb n p ^ 3 ≤ Tb n p ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
        _ ≤ (2 ^ n) ^ 2 * Tb n p ^ 7 := Nat.le_mul_of_pos_left _ (by positivity)
    have hA2 : Tb n p ^ 2 ≤ Tb n p ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hA3 : Tb n p ≤ Tb n p ^ 2 := Nat.le_self_pow (by norm_num) _
    have hA4 : 2 ^ n * 2 ^ n ≤ (2 ^ n) ^ 2 * Tb n p ^ 7 := by
      rw [← sq]; exact Nat.le_mul_of_pos_right _ (by positivity)
    generalize (2 ^ n) ^ 2 * Tb n p ^ 7 = A at *
    generalize 2 ^ n * 2 ^ n = Q at *
    omega
  have c := Nat.add_le_add (p1_c1 n p) (Nat.add_le_add (p1_c2 n p) (Nat.add_le_add (p1_c3 n p)
    (Nat.add_le_add (p1_c4 n p) (Nat.add_le_add (p1_c5 n p) (Nat.add_le_add (p1_c6 n p)
      (Nat.add_le_add (p1_c7 n p) (Nat.add_le_add (p1_c8 n p) (Nat.add_le_add (p1_c9 n p)
        (Nat.add_le_add (p1_c10 n p) (Nat.add_le_add (p1_c11 n p Uin) (p1_c12 n p Uin hA)))))))))))
  refine c.trans ?_
  generalize cg n p = C
  generalize (3 * Zr n p + 7) * cB (Zr n p) = R
  generalize og n p = O
  generalize (2 ^ n) ^ 2 * Tb n p ^ 7 = A at *
  generalize (2 ^ n) ^ 3 * Tb n p ^ 4 = B at *
  nlinarith

end PrmC

end Gen

end LinearQuerySynthesis
