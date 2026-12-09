/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenSepA

set_option autoImplicit false

/-!
# The separated cost of generation: the first stage

The operations of a level of the chain are at most `312541 d³` plus a part of degree two in `N`, `d` the dimension
of the level (`lvOps_sep`); the dimensions shrink geometrically (`Bin.PrmB.sum_cube_le`), so the operations of the
whole chain are at most `2²⁵ N³ + 2²³ N² T⁴` (`chOps_J`). Hence:

* **`prog1R_cost_sep`**: the counted first stage costs at most `2²⁵ N³ c_g` plus a part of degree two in `N`;
* **`prog1_len_sep`**: the program of the first stage has at most `688 N³ + 2²⁸ N² T⁷` entries.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

theorem pb_Nc {N T c x : ℕ} (h : x ≤ c * N) : PB N T c 1 0 x := by unfold PB; simpa using h

variable (n p : ℕ)

/-! ### The operations of the chain -/

theorem cube_succ_le (d : ℕ) : (d + 1) ^ 3 ≤ d ^ 3 + 3 * (d + 1) ^ 2 := by
  have e1 : (d + 1) ^ 3 = d ^ 3 + 3 * d ^ 2 + 3 * d + 1 := by ring
  have e2 : (d + 1) ^ 2 = d ^ 2 + 2 * d + 1 := by ring
  omega

theorem bc_term_le (k s : ℕ) : (s + 1) ^ 2 * (CholC.bc s + k + 1) ≤ 10 * (k + s) ^ 3 + 23 * (k + s + 1) ^ 2 := by
  have h1 : (s + 1) ^ 2 ≤ (k + s + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : CholC.bc s + k + 1 ≤ 10 * (k + s) + 3 := by unfold CholC.bc; omega
  have h3 := Nat.mul_le_mul h1 h2
  have e : (k + s + 1) ^ 2 * (10 * (k + s) + 3) = 10 * (k + s) ^ 3 + 23 * (k + s) ^ 2 + 16 * (k + s) + 3 := by
    ring
  have e2 : (k + s + 1) ^ 2 = (k + s) ^ 2 + 2 * (k + s) + 1 := by ring
  omega

/-- The part of degree at most two in `N` of the operations of a level of the chain. -/
abbrev lvR (l : ℕ) : ℕ :=
  727823 * (dimL n l + s n (l + 1) + 1) ^ 2 + 7 * StageC.nW (dimL n l) (s n (l + 1)) +
    7 * (1 + L n p * fieldDeg n) +
    1239 * ((s n (l + 1) + 1) * ((1 + L n p * fieldDeg n) + estar (L n p) + 1)) + 6

/-- **The operations of a level of the chain, separated**: `312541 d_{l+1}³` plus a part of degree two. -/
theorem lvOps_sep {l : ℕ} (hl : l < J n) :
    GenS.LvT.lvOps ((chEnvsOf (lvDs n p)).lv l) ≤ 312541 * dimR (d₀ n) (s n) (l + 1) ^ 3 + lvR n p l := by
  rw [lvOps_eq n p hl]
  have e : dimR (d₀ n) (s n) (l + 1) = dimL n l + s n (l + 1) := rfl
  rw [e]
  have h1 := cube_succ_le (dimL n l + s n (l + 1))
  have h2 := bc_term_le (dimL n l) (s n (l + 1))
  unfold lvR
  omega

theorem lvR_le {l : ℕ} (hl : l < J n) : lvR n p l ≤ 2 ^ 22 * ((2 ^ n) ^ 2 * Tb n p ^ 2) := by
  have hN := one_le_N n
  have hT := one_le_T n p
  have hd : dimL n l + s n (l + 1) ≤ 2 ^ n := dimR_le_N n (i := l + 1) (by omega)
  have hd1 : PB (2 ^ n) (Tb n p) 2 1 0 (dimL n l + s n (l + 1) + 1) := pb_Nc (by omega)
  have hs1 : PB (2 ^ n) (Tb n p) 2 1 0 (s n (l + 1) + 1) := pb_Nc (by have := s_le_N n (l + 1); omega)
  have hZ : PB (2 ^ n) (Tb n p) 2 0 2 (1 + L n p * fieldDeg n) := by
    have hL := L_le_T n p
    have hm := m_le_T n p
    have : L n p * fieldDeg n ≤ Tb n p * Tb n p := Nat.mul_le_mul (by omega) hm
    have hT1 : 1 ≤ Tb n p ^ 2 := Nat.one_le_pow _ _ hT
    unfold PB; rw [sq] at hT1 ⊢; simp; nlinarith
  have hK : PB (2 ^ n) (Tb n p) 9 0 1 (estar (L n p)) := pbT n p _ (GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW : PB (2 ^ n) (Tb n p) 2 2 0 (StageC.nW (dimL n l) (s n (l + 1))) := by
    unfold StageC.nW PB
    have := Nat.mul_le_mul hd hd
    simp only [pow_zero, mul_one]
    rw [sq]; omega
  have c : ∀ k, PB (2 ^ n) (Tb n p) k 0 0 k := fun k => pb_const le_rfl
  have h := pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_mul (c 727823) (pb_pow hd1 2))
    (pb_mul (c 7) hW)) (pb_mul (c 7) hZ)) (pb_mul (c 1239) (pb_mul hs1 (pb_add hN hT (pb_add hN hT hZ hK) (c 1)))))
    (c 6)
  unfold lvR
  exact pb_fin hN hT h (by norm_num) (by norm_num) (by norm_num)

theorem inCh_sq {l : ℕ} (hl : l ≤ J n) :
    ChainC.inCh (L n p) (fieldDeg n) (d₀ n) (s n) l ≤ 4 * ((2 ^ n) ^ 2 * Tb n p ^ 3) := by
  have hN := one_le_N n
  have hT := one_le_T n p
  have hl' : PB (2 ^ n) (Tb n p) 1 0 1 l := pb_T (by have := J_le_T n p; omega)
  have hZ : PB (2 ^ n) (Tb n p) 2 0 2 (1 + L n p * fieldDeg n) := by
    have hL := L_le_T n p
    have hm := m_le_T n p
    have : L n p * fieldDeg n ≤ Tb n p * Tb n p := Nat.mul_le_mul (by omega) hm
    have hT1 : 1 ≤ Tb n p ^ 2 := Nat.one_le_pow _ _ hT
    unfold PB; rw [sq] at hT1 ⊢; simp; nlinarith
  have hd : PB (2 ^ n) (Tb n p) 1 1 0 (dimR (d₀ n) (s n) l) := pb_N (dimR_le_N n hl)
  have h := pb_add hN hT (pb_mul hl' hZ) (pb_mul (pb_const (le_refl 2)) (pb_mul hd hd))
  unfold ChainC.inCh
  exact pb_fin hN hT h (by norm_num) (by norm_num) (by norm_num)

/-- **The operations of the chain below `i`, separated.** -/
theorem chOps_sep : ∀ i ≤ J n, GenS.LvT.chOps (chEnvsOf (lvDs n p)) i ≤
    312541 * ∑ l ∈ Finset.range i, dimR (d₀ n) (s n) (l + 1) ^ 3 + i * (2 ^ 23 * ((2 ^ n) ^ 2 * Tb n p ^ 3))
  | 0, _ => by simp [GenS.LvT.chOps]
  | i + 1, hi => by
    have ih := chOps_sep i (by omega)
    have h1 := lvOps_sep n p (l := i) (by omega)
    have h1' := lvR_le n p (l := i) (by omega)
    have h2 : ((chEnvsOf (lvDs n p)).Ead i).en 0 = ChainC.inCh (L n p) (fieldDeg n) (d₀ n) (s n) i := by
      simp only [chEnvsOf, lvDs_get n p (show i < J n by omega), GenS.envLZ]
      rw [lvRE_val]; rfl
    have h3 := inCh_sq n p (l := i) (by omega)
    have hT := one_le_T n p
    have hX : (2 ^ n) ^ 2 * Tb n p ^ 2 ≤ (2 ^ n) ^ 2 * Tb n p ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT (by norm_num))
    have hX1 : 1 ≤ (2 ^ n) ^ 2 * Tb n p ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [GenS.LvT.chOps, h2, Finset.sum_range_succ, Nat.mul_add, add_one_mul]
    generalize (2 ^ n) ^ 2 * Tb n p ^ 3 = X at *
    generalize (2 ^ n) ^ 2 * Tb n p ^ 2 = Y at *
    omega

/-- **The operations of the chain**: at most `2²⁵ N³ + 2²³ N² T⁴`. -/
theorem chOps_J : GenS.LvT.chOps (chEnvsOf (lvDs n p)) (J n) ≤
    2 ^ 25 * (2 ^ n) ^ 3 + 2 ^ 23 * ((2 ^ n) ^ 2 * Tb n p ^ 4) := by
  have h := chOps_sep n p (J n) le_rfl
  have hc := Bin.PrmB.sum_cube_le n (J n) le_rfl
  rw [dimR_top n] at hc
  have hJ : J n * (2 ^ 23 * ((2 ^ n) ^ 2 * Tb n p ^ 3)) ≤ 2 ^ 23 * ((2 ^ n) ^ 2 * Tb n p ^ 4) := by
    calc J n * (2 ^ 23 * ((2 ^ n) ^ 2 * Tb n p ^ 3)) ≤ Tb n p * (2 ^ 23 * ((2 ^ n) ^ 2 * Tb n p ^ 3)) :=
          Nat.mul_le_mul_right _ (J_le_T n p)
      _ = 2 ^ 23 * ((2 ^ n) ^ 2 * Tb n p ^ 4) := by ring
  generalize ∑ l ∈ Finset.range (J n), dimR (d₀ n) (s n) (l + 1) ^ 3 = S at *
  generalize (2 ^ n) ^ 3 = Q at *
  omega

/-! ### The counted first stage -/

theorem p1_c12_sep (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (hA : AddrP.Adm n p Uin) :
    (GenS.FirstT.prog1C (P1t n p Uin)).cost ≤
      (2 ^ 25 * (2 ^ n) ^ 3 + (2 ^ 33 * ((2 ^ n) ^ 2 * Tb n p ^ 7) + 2 ^ 23 * ((2 ^ n) ^ 2 * Tb n p ^ 4))) *
        cg n p := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := p1_envB (ds := lvDs n p) (gls_leM n p) (rads_leM n p) (tn1R_le n p)
    (tn2R_le n p) (tn3V_le n p) (tn4R_le n p) (mw_le n p Uin hA)
  have c := GenS.FirstT.prog1C_cost_le (one_le_Mg n p) (one_le_Zg n p) e1 e2 e3 e4 e5 (GenS.envG_tabOK _ _ _ _)
    (GenS.envG_tabOK _ _ _ _) (GenS.envG_tabOK _ _ _ _) (GenS.envG_tabOK _ _ _ _) (GenS.envG_tabOK _ _ _ _)
    (P1t_ch n p Uin)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (one_le_Mg n p) (by norm_num))) (Mg_pow6 n p))
  refine c.trans (Nat.mul_le_mul_right _ ?_)
  have hp1 := p1Ops_le n p (tn2R n p) (tn3V n p) (tn4R n) (mwsC n Uin (dimR (d₀ n) (s n) (J n))).val (lvDs n p)
  have hJg : (gls n p).getD 22 0 = J n := by rw [gls_eq]; rfl
  have hch : GenS.LvT.chOps (P1t n p Uin).ch (P1t n p Uin).J ≤
      2 ^ 25 * (2 ^ n) ^ 3 + 2 ^ 23 * ((2 ^ n) ^ 2 * Tb n p ^ 4) := by
    show GenS.LvT.chOps (chEnvsOf (lvDs n p)) ((gls n p).getD 22 0) ≤ _
    rw [hJg]
    exact chOps_J n p
  refine (Nat.add_le_add hp1 hch).trans (le_of_eq ?_)
  ring

/-- **The cost of the counted first stage, separated**: `2²⁵ N³ c_g` plus a part of degree two in `N`. -/
theorem prog1R_cost_sep (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (hA : AddrP.Adm n p Uin) :
    (prog1R n p Uin (J n) (d₀ n) (sLs n) (dLs n) (AddrP.rads n p) (Bin.PrmB.cRTop n p) (lvDs n p)).cost ≤
      2 ^ 25 * (2 ^ n) ^ 3 * cg n p +
        ((2 ^ 34 * ((2 ^ n) ^ 2 * Tb n p ^ 7) + 2 ^ 23 * ((2 ^ n) ^ 2 * Tb n p ^ 4)) * cg n p +
          (3 * Zr n p + 7) * cB (Zr n p) + 1747 * og n p) := by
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
        (Nat.add_le_add (p1_c10 n p) (Nat.add_le_add (p1_c11 n p Uin) (p1_c12_sep n p Uin hA)))))))))))
  refine c.trans ?_
  generalize cg n p = C
  generalize (3 * Zr n p + 7) * cB (Zr n p) = R
  generalize og n p = O
  generalize (2 ^ n) ^ 2 * Tb n p ^ 7 = A at *
  generalize (2 ^ n) ^ 2 * Tb n p ^ 4 = B at *
  generalize (2 ^ n) ^ 3 = Q at *
  nlinarith

/-! ### The length of the first stage -/

theorem selSS_le (k s' : ℕ) :
    (k + s') * SelC.SS s' ≤ 8 * (k + s') ^ 3 + (4 * ((k + s') * (k + s')) + 6 * (k + s')) := by
  unfold SelC.SS
  have h1 : 4 * s' + 6 + 8 * (s' * s') ≤ 4 * (k + s') + 6 + 8 * ((k + s') * (k + s')) := by
    have := Nat.mul_le_mul (show s' ≤ k + s' by omega) (show s' ≤ k + s' by omega)
    omega
  calc (k + s') * (4 * s' + 6 + 8 * (s' * s')) ≤ (k + s') * (4 * (k + s') + 6 + 8 * ((k + s') * (k + s'))) :=
        Nat.mul_le_mul_left _ h1
    _ = 8 * (k + s') ^ 3 + (4 * ((k + s') * (k + s')) + 6 * (k + s')) := by ring

/-- **The entries of a level of the chain, separated**: `8 d_{l+1}³` plus a part of degree two. -/
theorem lvLen_sep {i : ℕ} (hi : i < J n) :
    lvLen n p i ≤ 8 * dimR (d₀ n) (s n) (i + 1) ^ 3 + 2 ^ 8 * ((2 ^ n) ^ 2 * Tb n p ^ 2) := by
  have hN := one_le_N n
  have hT := one_le_T n p
  have hL0 := L_le_T n p
  have e : dimR (d₀ n) (s n) (i + 1) = dimL n i + s n (i + 1) := rfl
  rw [e]
  have h0 : lvLen n p i ≤ (SelC.oO (dimL n i) (s n (i + 1)) +
        2 * ((dimL n i + s n (i + 1)) * (dimL n i + s n (i + 1)))) +
      StageC.nIn0 (dimL n i) (s n (i + 1)) (1 + L n p * fieldDeg n) +
      (PhaseC.nPh (s n (i + 1)) (estar (L n p)) + ChildC.nI (dimL n i) (s n (i + 1)) +
        (ChildC.oF (dimL n i) (s n (i + 1)) + 2 * (dimL n i * dimL n i))) := by
    unfold lvLen
    exact Nat.add_le_add (Nat.add_le_add (Nat.sub_le _ _) le_rfl) (Nat.add_le_add le_rfl (Nat.sub_le _ _))
  have hO : SelC.oO (dimL n i) (s n (i + 1)) = SelC.oS (dimL n i) (s n (i + 1)) +
      (dimL n i + s n (i + 1)) * SelC.SS (s n (i + 1)) + 5 * (dimL n i + s n (i + 1)) +
      (dimL n i + s n (i + 1)) * (dimL n i + s n (i + 1)) := rfl
  have hSS := selSS_le (dimL n i) (s n (i + 1))
  have hk : PB (2 ^ n) (Tb n p) 1 1 0 (dimL n i) := pb_N (dimR_le_N n hi.le)
  have hs : PB (2 ^ n) (Tb n p) 1 1 0 (s n (i + 1)) := pb_N (s_le_N n _)
  have hK : PB (2 ^ n) (Tb n p) 1 0 1 (estar (L n p)) := pb_T (by have := estar_le (L n p); omega)
  have hLL : PB (2 ^ n) (Tb n p) 1 0 1 (L n p) := pb_T (by omega)
  have hm : PB (2 ^ n) (Tb n p) 1 0 1 (fieldDeg n) := pb_T (by have := m_le_T n p; omega)
  have c : ∀ k, PB (2 ^ n) (Tb n p) k 0 0 k := fun k => pb_const le_rfl
  have hx := pb_add hN hT hk hs
  have pnW : PB (2 ^ n) (Tb n p) _ _ _ (StageC.nW (dimL n i) (s n (i + 1))) := pb_mul (c 2) (pb_mul hx hx)
  have pR0 : PB (2 ^ n) (Tb n p) _ _ _ (SelC.oR0 (dimL n i) (s n (i + 1))) :=
    pb_add hN hT pnW (pb_mul (c 2) (pb_mul hx hs))
  have pS : PB (2 ^ n) (Tb n p) _ _ _ (SelC.oS (dimL n i) (s n (i + 1))) :=
    pb_add hN hT pR0 (pb_mul (c 2) (pb_mul hs hs))
  have pIn0 : PB (2 ^ n) (Tb n p) _ _ _ (StageC.nIn0 (dimL n i) (s n (i + 1)) (1 + L n p * fieldDeg n)) :=
    pb_add hN hT pnW (pb_add hN hT (c 1) (pb_mul hLL hm))
  have pPh : PB (2 ^ n) (Tb n p) _ _ _ (PhaseC.nPh (s n (i + 1)) (estar (L n p))) :=
    pb_add hN hT (pb_add hN hT hs (pb_mul hs hK)) (pb_mul hs (pb_mul (c 2) (pb_add hN hT hK (c 1))))
  have pnI : PB (2 ^ n) (Tb n p) _ _ _ (ChildC.nI (dimL n i) (s n (i + 1))) :=
    pb_add hN hT (pb_mul (c 2) (pb_mul hx hx)) (pb_mul (c 2) (pb_mul hs hs))
  have pCc : PB (2 ^ n) (Tb n p) _ _ _ (ChildC.oC (dimL n i) (s n (i + 1))) :=
    pb_add hN hT pnI (pb_mul (c 2) (pb_mul hs hs))
  have pG : PB (2 ^ n) (Tb n p) _ _ _ (ChildC.oG (dimL n i) (s n (i + 1))) :=
    pb_add hN hT pCc (pb_mul (c 2) (pb_mul hs hk))
  have pChIn : PB (2 ^ n) (Tb n p) _ _ _ (CholC.nIn (s n (i + 1)) (dimL n i)) :=
    pb_add hN hT (pb_mul (c 2) (pb_mul hs hs)) (pb_mul (c 2) (pb_mul hs hk))
  have pEnt : PB (2 ^ n) (Tb n p) _ _ _ (CholC.nEnt (s n (i + 1)) (dimL n i)) :=
    pb_add hN hT (pb_mul hs (pb_add hN hT (c 2) (pb_mul (c 10) hs))) (pb_mul (c 20) (pb_mul hs hk))
  have pZ : PB (2 ^ n) (Tb n p) _ _ _ (ChildC.oZ (dimL n i) (s n (i + 1))) :=
    pb_add hN hT (pb_add hN hT pG pChIn) pEnt
  have pF : PB (2 ^ n) (Tb n p) _ _ _ (ChildC.oF (dimL n i) (s n (i + 1))) :=
    pb_add hN hT pZ (pb_mul (c 2) (pb_mul hk hs))
  have hR := pb_fin hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT pS
      (pb_add hN hT (pb_mul (c 4) (pb_mul hx hx)) (pb_mul (c 6) hx))) (pb_mul (c 5) hx)) (pb_mul hx hx))
      (pb_mul (c 2) (pb_mul hx hx))) pIn0)
    (pb_add hN hT (pb_add hN hT pPh pnI) (pb_add hN hT pF (pb_mul (c 2) (pb_mul hk hk)))))
    (show _ ≤ 2 ^ 8 by norm_num) (show _ ≤ 2 by norm_num) (show _ ≤ 2 by norm_num)
  rw [hO] at h0
  omega

/-- **The length of the chain, separated**: at most `688 N³ + 2⁹ N² T⁴`. -/
theorem chainLen_sep : (AddrP.chainP n p).length ≤ 688 * (2 ^ n) ^ 3 + 2 ^ 9 * ((2 ^ n) ^ 2 * Tb n p ^ 4) := by
  have hT := one_le_T n p
  have hJ := J_le_T n p
  unfold AddrP.chainP
  rw [chP_length_eq n p (J n)]
  have hlv : ∀ l ∈ Finset.range (J n), lvLen n p l + ChainC.inCh (L n p) (fieldDeg n) (d₀ n) (s n) l ≤
      8 * dimR (d₀ n) (s n) (l + 1) ^ 3 + 2 ^ 9 * ((2 ^ n) ^ 2 * Tb n p ^ 3) := by
    intro l hl
    have hl' := Finset.mem_range.1 hl
    have h1 := lvLen_sep n p hl'
    have h2 := inCh_sq n p (l := l) hl'.le
    have hX : (2 ^ n) ^ 2 * Tb n p ^ 2 ≤ (2 ^ n) ^ 2 * Tb n p ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT (by norm_num))
    omega
  refine (Finset.sum_le_sum hlv).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hc := Bin.PrmB.sum_cube_le n (J n) le_rfl
  rw [dimR_top n] at hc
  have hJ' : J n * (2 ^ 9 * ((2 ^ n) ^ 2 * Tb n p ^ 3)) ≤ 2 ^ 9 * ((2 ^ n) ^ 2 * Tb n p ^ 4) := by
    calc J n * (2 ^ 9 * ((2 ^ n) ^ 2 * Tb n p ^ 3)) ≤ Tb n p * (2 ^ 9 * ((2 ^ n) ^ 2 * Tb n p ^ 3)) :=
          Nat.mul_le_mul_right _ hJ
      _ = 2 ^ 9 * ((2 ^ n) ^ 2 * Tb n p ^ 4) := by ring
  generalize ∑ l ∈ Finset.range (J n), dimR (d₀ n) (s n) (l + 1) ^ 3 = S at *
  generalize (2 ^ n) ^ 3 = Q at *
  omega

/-- **The length of the program of the first stage, separated**: at most `688 N³ + 2²⁸ N² T⁷`. -/
theorem prog1_len_sep (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    (AddrP.prog n p (AddrP.Mtop n p Uin)).length ≤ 688 * (2 ^ n) ^ 3 + 2 ^ 28 * ((2 ^ n) ^ 2 * Tb n p ^ 7) := by
  have hN := one_le_N n
  have hT := one_le_T n p
  have hJ := J_le_T n p
  have h := AddrM.prog_len n p Uin
  unfold AddrP.outPos AddrP.oR AddrP.oP AddrP.oA AddrP.oV at h
  have hlen : (AddrP.prog n p (AddrP.Mtop n p Uin)).length ≤ 3 * (AddrP.AN n p * AddrP.FD n p) + AddrP.AN n p +
      AddrP.nCh n p + (AddrP.chainP n p).length + J n * AddrP.Bsz n + J n + 11 := by
    have e : 3 * AddrP.AN n p * AddrP.FD n p = 3 * (AddrP.AN n p * AddrP.FD n p) := by ring
    rw [e] at h
    omega
  have c : ∀ k, PB (2 ^ n) (Tb n p) k 0 0 k := fun k => pb_const le_rfl
  have hU : PB (2 ^ n) (Tb n p) 9 0 1 (GateX.U n p) := pb_T (U_le9 n p)
  have hNN : PB (2 ^ n) (Tb n p) 1 1 0 (2 ^ n) := pb_N le_rfl
  have hJJ : PB (2 ^ n) (Tb n p) 1 0 1 (J n) := pb_T (by omega)
  have hAN := pb_le (pb_mul (c 3) (pb_pow hU 4)) (GateX.AN_le' n p)
  have hFD := pb_le (pb_mul (c 2) (pb_pow hU 3)) (GateX.FD_le n p)
  have hnC := pb_le (pb_add hN hT (pb_mul (c 2) (pb_pow hU 3)) (pb_mul (c 2) (pb_mul hNN hNN))) (GateX.nCh_le n p)
  have hB : PB (2 ^ n) (Tb n p) _ _ _ (AddrP.Bsz n) := pb_add hN hT (pb_mul (c 2) hNN) (c 5)
  have hch := chainLen_sep n p
  have hR := pb_fin hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT
    (pb_add hN hT (pb_mul (c 3) (pb_mul hAN hFD)) hAN) hnC) (show PB (2 ^ n) (Tb n p) (2 ^ 9) 2 4 (2 ^ 9 * ((2 ^ n) ^ 2 * Tb n p ^ 4)) from le_rfl)) (pb_mul hJJ hB)) hJJ) (c 11))
    (show _ ≤ 2 ^ 28 by norm_num) (show _ ≤ 2 by norm_num) (show _ ≤ 7 by norm_num)
  omega

end PrmC

end Gen

end LinearQuerySynthesis
