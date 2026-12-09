/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCostA4

set_option autoImplicit false

/-!
# The cost of the counted assembly

**`asm_cost`: the counted assembly of the four stages of `AddrM.oracleCircR n p U_in` costs at most
`2¹²⁰ N³ T¹⁷`**, for every admissible input matrix.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

variable (n p : ℕ)

theorem UU_le : GateX.U n p * GateX.U n p ≤ 81 * Tb n p ^ 2 := by
  have h := U_le9 n p
  calc GateX.U n p * GateX.U n p ≤ (9 * Tb n p) * (9 * Tb n p) := Nat.mul_le_mul h h
    _ = 81 * Tb n p ^ 2 := by ring

theorem W_le_Za {W : ℕ} (h : W ≤ 256 * (GateX.U n p * GateX.U n p)) : W + 2 ≤ Za n p := by
  have h1 := UU_le n p
  have hT := Tb_ge n p
  have : 1 ≤ Tb n p ^ 2 := Nat.one_le_pow _ _ (by omega)
  unfold Za; omega

theorem tabCL_le : ∀ i, ∀ x ∈ (GenS.tabCL n p).getD i [], x ≤ Mg n p := by
  intro i
  rcases Nat.lt_or_ge i (J n) with hi | hi
  · rw [GenS.tabCL, getD_map_range _ _ hi]; exact prmCL_le n p hi
  · rw [List.getD_eq_default _ _ (by simpa [GenS.tabCL] using hi)]; simp

set_option maxHeartbeats 8000000 in
/-- **The cost of the counted assembly.** -/
theorem asm_cost (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (hA : AddrP.Adm n p Uin) :
    (GenX.asmC (GenS.srcTC (GenS.prmTS n p)) (GenS.srcCC (GenS.prmCH n p) (GenS.tabCB n p) (GenS.tabCL n p) (J n))
      (GenS.srcRC (GenS.prmRS n p)) (Bin.PrmB.Wh n p) (AddrP.nIn n p) (AddrT.WT n p) (AddrT.nT n p)
      (AddrC.WC n p) (AddrC.nC n p) (AddrR.WR n p) (AddrR.nIn n p) (AddrP.outPos n p) (AddrT.outT n p)
      (AddrC.outC n p) (AddrR.outR n p) (AddrP.prog n p (AddrP.Mtop n p Uin)) (AddrT.progT n p)
      (AddrC.progC n p) (AddrR.progR n p)).cost ≤ 2 ^ 120 * ((2 ^ n) ^ 3 * Tb n p ^ 17) := by
  obtain ⟨a⟩ : Nonempty (Fin (Bin.PrmB.width n p) → ZMod 2) := ⟨fun _ => 0⟩
  obtain ⟨hL, hD, hlam, hJ0, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ := GateX.env n p
  have hT0 := Tb_ge n p
  have hN := one_le_N n
  have hT := one_le_T n p
  have c1 := AddrP.prog_circuit a hA
  have cT := AddrT.stage_circuit a hA
  have cC := AddrC.stage_circuitC a hA
  have cR := AddrR.stage_circuitR a hA
  have hU9 := U_le9 n p
  have hMg := Mg_lt_Za n p
  have hM1 : Mg n p ≤ Mg n p ^ 3 := Nat.le_self_pow (by norm_num) _
  have hM2 : Mg n p ^ 2 ≤ Mg n p ^ 3 := Nat.pow_le_pow_right (one_le_Mg n p) (by norm_num)
  -- the bounds of the sizes
  have hpT : ∀ {x : ℕ} (c b : ℕ), x ≤ c * Tb n p ^ b → PB (2 ^ n) (Tb n p) c 0 b x := fun c b h => by
    unfold PB; simpa using h
  have c : ∀ k, PB (2 ^ n) (Tb n p) k 0 0 k := fun k => pb_const le_rfl
  have hU : PB (2 ^ n) (Tb n p) 9 0 1 (GateX.U n p) := pb_T hU9
  have hNN : PB (2 ^ n) (Tb n p) 1 1 0 (2 ^ n) := pb_N le_rfl
  have hJ : PB (2 ^ n) (Tb n p) 1 0 1 (J n) := pb_T (by have := J_le_T n p; omega)
  have pWh : PB (2 ^ n) (Tb n p) 9 0 1 (Bin.PrmB.Wh n p) := pbT n p _ hWh
  have pcB : PB (2 ^ n) (Tb n p) (2 ^ 33) 0 4 (cB (Za n p)) := hpT _ _ (cBZa_le n p)
  have pS1 := pb_le (pb_add hN hT (pb_mul (c 415552) (pb_pow hNN 3))
    (pb_mul (c 512) (pb_mul (pb_pow hU 7) (pb_mul hNN hNN)))) (GateX.S1_le n p (AddrP.Mtop n p Uin))
  have pl1 : PB (2 ^ n) (Tb n p) (2 ^ 28) 3 7 (AddrP.prog n p (AddrP.Mtop n p Uin)).length := prog1_len_le n p Uin
  have pnIn : PB (2 ^ n) (Tb n p) 26244 0 4 (AddrP.nIn n p) := hpT _ _ (nIn1_le n p)
  have pC1 := pb_le (pb_add hN hT (c 2) (pb_mul (pb_mul (c 32) (pb_pow pWh 2)) pS1)) c1.2.2
  have pST := pb_le (pb_mul (c 128) (pb_mul hU hU)) (GateX.ST_le n p)
  have pWT := pb_le (pb_mul (c 256) (pb_mul hU hU)) (GateX.WT_le n p)
  have plT : PB (2 ^ n) (Tb n p) (2 ^ 32) 0 2 (AddrT.progT n p).length := hpT _ _ (progT_len_le n p)
  have pnT : PB (2 ^ n) (Tb n p) 85 0 1 (AddrT.nT n p) := pb_T (nT_le n p)
  have pCT := pb_le (pb_add hN hT (c 2) (pb_mul (pb_mul (c 32) (pb_pow pWT 2)) pST)) cT.2.2.2
  have pSC := pb_le (pb_mul (c 8193) (pb_mul hU (pb_mul (pb_mul hU hU) (pb_mul hNN hNN)))) (GateX.SC_le n p)
  have pWC := pb_le (pb_mul (c 256) (pb_mul hU hU)) (GateX.WC_le n p)
  have plC : PB (2 ^ n) (Tb n p) (2 ^ 32) 3 3 (AddrC.progC n p).length := progC_len_le n p
  have pnC : PB (2 ^ n) (Tb n p) 31 2 2 (AddrC.nC n p) := nC_le n p
  have pCC := pb_le (pb_add hN hT (c 2) (pb_mul (pb_mul (c 32) (pb_pow pWC 2)) pSC)) cC.2.2.2
  have pSR := pb_le (pb_mul (c 8193) (pb_mul hU (pb_mul (pb_pow hU 8) (pb_mul hNN hNN)))) (GateX.SR_le n p)
  have pWR := pb_le (pb_mul (c 256) (pb_mul hU hU)) (GateX.WR_le n p)
  have plR : PB (2 ^ n) (Tb n p) (2 ^ 23) 2 8 (AddrR.progR n p).length := progR_len_le n p
  have pnR : PB (2 ^ n) (Tb n p) 25 0 3 (AddrR.nIn n p) := hpT _ _ (nR_le n p)
  have pCR := pb_le (pb_add hN hT (c 2) (pb_mul (pb_mul (c 32) (pb_pow pWR 2)) pSR)) cR.2.2.2
  have hl1 := AddrM.prog_len n p Uin
  have hlC := AddrC.progC_length n p
  have hlR := AddrR.progR_length n p
  have hx1 : ∀ u < AddrP.nIn n p + (AddrP.prog n p (AddrP.Mtop n p Uin)).length,
      ∀ x ∈ XC.xwout (Bin.PrmB.Wh n p) (AddrP.nIn n p)
        (XC.xletsProg (AddrP.nIn n p) (AddrP.prog n p (AddrP.Mtop n p Uin)))
        (XC.xletsReg (AddrP.nIn n p) (AddrP.prog n p (AddrP.Mtop n p Uin)) u), x + AddrP.nIn n p < 2 ^ Za n p := by
    intro u hu x hx
    have hb := prog1_below n p Uin hA u hu x hx
    have := poly_lt n p (pb_add hN hT (pb_add hN hT (pb_mul pnIn pWh) pC1) pnIn) (by norm_num) (by norm_num)
      (by norm_num)
    omega
  refine (GenX.asmC_cost_stages (Z := Za n p) (srcT := AddrT.src1 n p) (srcC := AddrC.srcC n p)
    (srcR := AddrR.srcR n p) (csT := 16 * cB (Za n p)) (csC := (J n + 34) * cB (Za n p))
    (csR := 127 * cB (Za n p)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_).trans ?_
  -- the first stage
  · have : Tb n p ≤ Tb n p ^ 2 := Nat.le_self_pow (by norm_num) _
    unfold Za; omega
  · exact poly_lt n p (c 16) (by norm_num) (by norm_num) (by norm_num)
  · exact poly_lt n p (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT
      (pb_add hN hT pnIn pS1) pl1) (pb_mul pnIn pWh)) pC1) pWh) pnIn) (c 2)) (by norm_num) (by norm_num) (by norm_num)
  · exact xletsProg_small _ _ (fun x hx => XSmall.mono (Zg_le_Za n p) (prog1_small n p Uin hA x hx))
  · exact GenX.reads_lt_of_WF c1.1
  · have hb := prog1_below n p Uin hA (AddrP.outPos n p) (by omega)
    refine GenX.headD_lt_of_Below hb ?_
    have := GenX.xwcirc_length (Bin.PrmB.Wh n p) (AddrP.nIn n p)
      (XC.xletsProg (AddrP.nIn n p) (AddrP.prog n p (AddrP.Mtop n p Uin)))
    omega
  -- the terminal stage
  · exact GenS.srcTC_val n p
  · intro q hq
    exact GenS.srcTC_cost_le (one_le_Mg n p) (prmTS_le n p)
      (lin_le_Mg n p (c := 85) (by have := nT_le n p; omega) (by norm_num)) (by omega)
  · exact W_le_Za n p (GateX.WT_le n p)
  · exact poly_lt n p (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT
      (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT pnT pST) plT) (pb_mul pnT pWT)) pCT)
      (pb_add hN hT pnIn pC1)) (pb_mul pnIn pWh)) pWh) pWT) pnIn) (c 2)) (by norm_num) (by norm_num) (by norm_num)
  · exact xletsProg_small _ _ (fun x hx => XSmall.mono (Zg_le_Za n p) (progT_small n p x hx))
  · exact GenX.reads_lt_of_WF cT.1
  · have hb := cT.2.2.1 (AddrT.outT n p) (AddrT.outT_lt n p)
    refine GenX.headD_lt_of_Below hb ?_
    show 0 < AddrT.nT n p * AddrT.WT n p + (XC.xwcirc (AddrT.WT n p) (AddrT.nT n p)
      (XC.xletsProg (AddrT.nT n p) (AddrT.progT n p))).length
    have := GenX.xwcirc_length (AddrT.WT n p) (AddrT.nT n p) (XC.xletsProg (AddrT.nT n p) (AddrT.progT n p))
    omega
  · intro t ht x hx
    have hq : t / AddrT.WT n p < AddrT.nT n p := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)
    exact hx1 _ (AddrM.src1_lt (Uin := Uin) hq) x hx
  -- the column stage
  · exact GenS.srcCC_val n p
  · intro q hq
    exact GenS.srcCC_cost_le (one_le_Mg n p) (prmCH_le n p) (tabCB_le n p) (tabCL_le n p)
      (poly_le_Mg n p (pb_le pnC hq.le) (by norm_num) (by norm_num) (by norm_num)) (by omega)
  · exact W_le_Za n p (GateX.WC_le n p)
  · exact poly_lt n p (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT
      (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT pnC pSC) plC) (pb_mul pnC pWC)) pCC)
      (pb_add hN hT (pb_add hN hT (pb_add hN hT pnIn pC1) pCT) (c 1))) (pb_mul pnIn pWh)) pWh) pWC) pnIn) (c 2))
      (by norm_num) (by norm_num) (by norm_num)
  · exact xletsProg_small _ _ (fun x hx => XSmall.mono (Zg_le_Za n p) (progC_small n p x hx))
  · exact GenX.reads_lt_of_WF cC.1
  · have hb := cC.2.2.1 (AddrC.outC n p) (by omega)
    refine GenX.headD_lt_of_Below hb ?_
    show 0 < AddrC.nC n p * AddrC.WC n p + (XC.xwcirc (AddrC.WC n p) (AddrC.nC n p)
      (XC.xletsProg (AddrC.nC n p) (AddrC.progC n p))).length
    have := GenX.xwcirc_length (AddrC.WC n p) (AddrC.nC n p) (XC.xletsProg (AddrC.nC n p) (AddrC.progC n p))
    omega
  · intro t ht x hx
    have hq : t / AddrC.WC n p < AddrC.nC n p := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)
    exact hx1 _ (AddrC.srcC_lt (Uin := Uin) hq) x hx
  -- the erasure stage
  · exact GenS.srcRC_val n p
  · intro q hq
    exact GenS.srcRC_cost_le (one_le_Mg n p) (prmRS_le n p)
      (poly_le_Mg n p (pb_le pnR hq.le) (by norm_num) (by norm_num) (by norm_num)) hMg
  · exact W_le_Za n p (GateX.WR_le n p)
  · exact poly_lt n p (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT
      (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT pnR pSR) plR) (pb_mul pnR pWR)) pCR)
      (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT pnIn pC1) pCT) (c 1)) pCC) (c 1)))
      (pb_mul pnIn pWh)) pWh) pWR) pnIn) (c 2)) (by norm_num) (by norm_num) (by norm_num)
  · exact xletsProg_small _ _ (fun x hx => XSmall.mono (Zg_le_Za n p) (progR_small n p x hx))
  · exact GenX.reads_lt_of_WF cR.1
  · have hb := cR.2.2.1 (AddrR.outR n p) (by omega)
    refine GenX.headD_lt_of_Below hb ?_
    show 0 < AddrR.nIn n p * AddrR.WR n p + (XC.xwcirc (AddrR.WR n p) (AddrR.nIn n p)
      (XC.xletsProg (AddrR.nIn n p) (AddrR.progR n p))).length
    have := GenX.xwcirc_length (AddrR.WR n p) (AddrR.nIn n p) (XC.xletsProg (AddrR.nIn n p) (AddrR.progR n p))
    omega
  · intro t ht x hx
    have hq : t / AddrR.WR n p < AddrR.nIn n p := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)
    exact hx1 _ (AddrM.srcR_lt (Uin := Uin) hq) x hx
  -- the bound
  · have pW1 := pb_add hN hT pWh (c 1)
    have pA1 := pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT pS1 pl1)
      (pb_add hN hT (pb_add hN hT (pb_add hN hT pW1 (pb_mul pnIn pW1)) (pb_mul pS1 (pb_mul (c 60) (pb_pow pW1 2))))
        (c 4))) (c 1)) (pb_mul (c 9) pC1)) (c 5)
    have pWT1 := pb_add hN hT pWT (c 1)
    have pAT := pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT pST plT)
      (pb_add hN hT (pb_add hN hT (pb_add hN hT pWT1 (pb_mul pnT pWT1)) (pb_mul pST (pb_mul (c 60) (pb_pow pWT1 2))))
        (c 4))) (c 2)) (pb_mul (pb_mul pnT pWT) (pb_add hN hT pWh (c 8)))) (pb_mul (c 7) pCT)) (c 5)
    have pWC1 := pb_add hN hT pWC (c 1)
    have pAC := pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT pSC plC)
      (pb_add hN hT (pb_add hN hT (pb_add hN hT pWC1 (pb_mul pnC pWC1)) (pb_mul pSC (pb_mul (c 60) (pb_pow pWC1 2))))
        (c 4))) (c 2)) (pb_mul (pb_mul pnC pWC) (pb_add hN hT pWh (c 8)))) (pb_mul (c 7) pCC)) (c 5)
    have pWR1 := pb_add hN hT pWR (c 1)
    have pAR := pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT pSR plR)
      (pb_add hN hT (pb_add hN hT (pb_add hN hT pWR1 (pb_mul pnR pWR1)) (pb_mul pSR (pb_mul (c 60) (pb_pow pWR1 2))))
        (c 4))) (c 2)) (pb_mul (pb_mul pnR pWR) (pb_add hN hT pWh (c 8)))) (pb_mul (c 7) pCR)) (c 5)
    exact pb_fin hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_mul pA1 pcB)
      (pb_add hN hT (pb_mul pAT pcB) (pb_mul (pb_mul pnT pWT) (pb_mul (c 16) pcB))))
      (pb_add hN hT (pb_mul pAC pcB) (pb_mul (pb_mul pnC pWC) (pb_mul (pb_add hN hT hJ (c 34)) pcB))))
      (pb_add hN hT (pb_mul pAR pcB) (pb_mul (pb_mul pnR pWR) (pb_mul (c 127) pcB))))
      (by norm_num) (by norm_num) (by norm_num)

end PrmC

end Gen

end LinearQuerySynthesis
