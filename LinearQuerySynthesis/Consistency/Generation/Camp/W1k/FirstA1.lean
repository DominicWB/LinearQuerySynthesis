import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.HstA1
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.FirstCost

set_option autoImplicit false

/-!
`coreInB_cost_A1 k (5 ≤ k)`: the field `CoreInB.cost` at A1's budget `BdA1 k`: the counted cost and traffic
`stepsCost` of the `8 J + 2` first-stage steps from `initS` is at most
`C ((|gates1| + stH₁) cB Tb + BdA1 k)`.

* `stepsCost_le_gen`: for any list of steps fit at `(M, Z)` (`StepOK`), every step's counted
 `stepC` is evaluation (`RT.XP.cost_le_of_cdA`, `ob · cB Z`) + let-compile (`xletsCompC_cost_le`) + gate
 compile (`xcompWC_cost_sharp`, SharpC); summed, `stepsCost ≤ (2 (Σ ob + |l| (W + 1)) + (xletsSize + |xs|)
 + 21 gates + 62 (W + 1) xletsSize) cB Z`.
* The first stage: `first_ok` (every step fits at `(Mg, Zg)`), `first_ops_le`
 (`Σ ob + |l| (W_h + 1) ≤ 10¹⁴ QB`), at `Z = cz Tb`, `QB · cB Z ≤ C (p + 1)^5 N³ (n + 1)⁴`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin


/-- The gate compiler keeps every word of width `W`. -/
theorem xcomp_rows_len {W z0 z1 : ℕ} : ∀ (prog : List XIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (∀ i, (R i).length = W) → ∀ i, ((xcomp W z0 z1 k R n prog).2 i).length = W
  | [], _, _, _, hR, i => by simpa [xcomp] using hR i
  | ins :: is, k, R, n, hR, i => by
    have hR' : ∀ i, (Function.update R n (xcompIns W z0 z1 k R ins).2 i).length = W := by
      intro i
      by_cases h : i = n
      · subst h; rw [Function.update_self, GenX.xcompIns_snd_length hR]
      · rw [Function.update_of_ne h, hR]
    exact xcomp_rows_len is _ _ (n + 1) hR' i

/-- **The counted cost and traffic of a list of fit compile steps.** -/
theorem stepsCost_le_gen {W z0 z1 Zt Z M : ℕ} (hWZ : W + 2 ≤ Z) (hZt : Zt ≤ Z) (h16 : 16 < 2 ^ Z)
    (hM : 1 ≤ M) (hb : bd M (431, 3) < 2 ^ Z) :
    ∀ (l : List Step) (σ : CSt), (∀ st ∈ l, W12f.StepOK M Z st) → (∀ i, (σ.2.1 i).length = W) →
      σ.1 + (foldS W z0 z1 l σ).1.length < 2 ^ Z → σ.2.2.2.2 + xletsSize (runSteps l) < 2 ^ Z →
      σ.2.2.2.1 + (runSteps l).length < 2 ^ Z →
      stepsCost W z0 z1 Zt l σ ≤ (2 * ((l.map W12f.obS).sum + l.length * (W + 1)) +
        (xletsSize (runSteps l) + (runSteps l).length) + 21 * (foldS W z0 z1 l σ).1.length +
        62 * ((W + 1) * xletsSize (runSteps l))) * cB Z
  | [], _, _, _, _, _, _ => by simp [stepsCost]
  | st :: l, (k, R, vm, t, nv), hok, hR, hk, hn, ht => by
    dsimp only at hR hk hn ht
    obtain ⟨hE, hT, hsh, hc1, hc2⟩ := hok st (List.mem_cons_self ..)
    obtain ⟨c, hc⟩ : ∃ c, c = cmpX W z0 z1 st.xs k R vm t nv := ⟨_, rfl⟩
    have hfold1 : foldS W z0 z1 [st] (k, R, vm, t, nv) =
        (c.1.1, (k + c.1.1.length, c.1.2, c.2.2, t + st.xs.length, nv + c.2.1.length)) := by
      rw [hc]; simp only [foldS, List.append_nil]
    have hfold : (foldS W z0 z1 (st :: l) (k, R, vm, t, nv)).1 =
        c.1.1 ++ (foldS W z0 z1 l (k + c.1.1.length, c.1.2, c.2.2, t + st.xs.length, nv + c.2.1.length)).1 := by
      rw [hc]; rfl
    have hrun : runSteps (st :: l) = st.xs ++ runSteps l := runSteps_cons st l
    have hL : c.2.1.length = xletsSize st.xs := by rw [hc]; exact _root_.LinearQuerySynthesis.Refined.GenX.xletsComp_length st.xs vm t nv
    have hcost : stepsCost W z0 z1 Zt (st :: l) (k, R, vm, t, nv) =
        (stepC st.2.1 st.2.2 st.1 W z0 z1 (2 ^ W) k R vm t nv).cost + (RT.XP.ob st.2.1 [] st.1 + W + 1) * cB Zt +
          stepsCost W z0 z1 Zt l (k + c.1.1.length, c.1.2, c.2.2, t + st.xs.length, nv + c.2.1.length) := by
      simp only [stepsCost]; rw [hfold1]
    have hv : (st.1.evalC st.2.1 st.2.2 []).val = st.xs := RT.XP.evalC_val _ _ _ _
    have hv2 : (GenX.xletsCompC st.xs vm t nv).val = c.2 := by rw [GenX.xletsCompC_val, hc]; rfl
    have hstep : (stepC st.2.1 st.2.2 st.1 W z0 z1 (2 ^ W) k R vm t nv).cost =
        (st.1.evalC st.2.1 st.2.2 []).cost + ((GenX.xletsCompC st.xs vm t nv).cost +
          (GenX.xcompWC W z0 z1 (2 ^ W) k R nv c.2.1).cost) := by
      simp only [stepC, cost_bind, cost_pure, add_zero, hv, hv2]
    have hbd : bd M (st.1.cdA []) < 2 ^ Z := lt_of_le_of_lt (bd_mono hM hc1 hc2) hb
    have e1 : (st.1.evalC st.2.1 st.2.2 []).cost ≤ RT.XP.ob st.2.1 [] st.1 * cB Z :=
      RT.XP.cost_le_of_cdA st.1 hM hE hT (by omega) hsh hbd
    rw [hrun, xletsSize_append] at hn
    rw [hrun, List.length_append] at ht
    rw [hfold, List.length_append] at hk
    have e2 : (GenX.xletsCompC st.xs vm t nv).cost ≤ (xletsSize st.xs + st.xs.length) * cB Z :=
      GenX.xletsCompC_cost_le (Z := Z) st.xs vm t nv (by omega) (by omega)
    have hsmall : ∀ ins ∈ c.2.1, GenX.xinsSmall Z Z ins := by
      rw [hc]
      exact xletsComp_small st.xs vm t nv
        (fun x hx => RT.XP.small_of_cdA st.1 st.2.2 hM hE hbd x (by rw [hv]; exact hx))
    have hG : (xcomp W z0 z1 k R nv c.2.1).1 = c.1.1 := by rw [hc]; rfl
    have h2Z : Z < 2 ^ Z := Nat.lt_two_pow_self
    have e3 := GenX.W1kS.xcompWC_cost_sharp (Z := Z) (Zc := Z) (W := W) (z0 := z0) (z1 := z1) le_rfl hWZ
      (by omega) h16 k R nv c.2.1 hR hsmall (by rw [hG]; omega) (by omega)
    rw [hG, hL] at e3
    have e4 : (RT.XP.ob st.2.1 [] st.1 + W + 1) * cB Zt ≤ (RT.XP.ob st.2.1 [] st.1 + W + 1) * cB Z :=
      Nat.mul_le_mul_left _ (cB_mono hZt)
    have hR' : ∀ i, (c.1.2 i).length = W := by
      intro i; rw [hc]; exact xcomp_rows_len _ k R nv hR i
    have ih := stepsCost_le_gen (W := W) (z0 := z0) (z1 := z1) (Zt := Zt) (Z := Z) (M := M) hWZ hZt h16 hM hb l
      (k + c.1.1.length, c.1.2, c.2.2, t + st.xs.length, nv + c.2.1.length)
      (fun s hs => hok s (List.mem_cons_of_mem _ hs)) hR' (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega)
    rw [hcost, hstep, hrun, hfold]
    simp only [List.map_cons, List.sum_cons, List.length_cons, xletsSize_append, List.length_append, W12f.obS]
    nlinarith [e1, e2, e3, e4, ih]

/-- The template terms of the first stage within A1's budget at `Z = cz Tb`. -/
theorem QB_cB_le (n p cz : ℕ) (hcz : 1 ≤ cz) :
    W12f.QB n p * cB (cz * Prm.Tb n p) ≤ 36 * cz ^ 2 * 2000 ^ 4 * ((p + 1) ^ 5 * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) := by
  have hv := W12f.v_le_Tb n p
  obtain ⟨T, hT⟩ : ∃ T, T = Prm.Tb n p := ⟨_, rfl⟩
  rw [← hT] at hv ⊢
  have hT' : T = 2000 * (n + p + 1) := by rw [hT]; rfl
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ n := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_two_pow
  have hQ : W12f.QB n p = N ^ 2 * (N + p) * vA2 n p ^ 2 := by rw [hN]; rfl
  rw [hQ, ← hN]
  have h1 : cB (cz * T) ≤ 36 * cz ^ 2 * T ^ 2 := by
    unfold cB
    have : 1 ≤ cz * T := by rw [hT']; nlinarith
    nlinarith
  have h2 : vA2 n p ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hv 2
  have h3 : N + p ≤ N * (p + 1) := by nlinarith
  have h4 : n + p + 1 ≤ (n + 1) * (p + 1) := by nlinarith
  have h5 : T ^ 4 ≤ 2000 ^ 4 * ((n + 1) ^ 4 * (p + 1) ^ 4) := by
    have h6 : T ≤ 2000 * ((n + 1) * (p + 1)) := by rw [hT']; exact Nat.mul_le_mul_left _ h4
    calc T ^ 4 ≤ (2000 * ((n + 1) * (p + 1))) ^ 4 := Nat.pow_le_pow_left h6 4
      _ = 2000 ^ 4 * ((n + 1) ^ 4 * (p + 1) ^ 4) := by ring
  calc N ^ 2 * (N + p) * vA2 n p ^ 2 * cB (cz * T)
      ≤ N ^ 2 * (N * (p + 1)) * T ^ 2 * (36 * cz ^ 2 * T ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h2) h1
    _ = 36 * cz ^ 2 * (N ^ 3 * (p + 1) * T ^ 4) := by ring
    _ ≤ 36 * cz ^ 2 * (N ^ 3 * (p + 1) * (2000 ^ 4 * ((n + 1) ^ 4 * (p + 1) ^ 4))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h5)
    _ = 36 * cz ^ 2 * 2000 ^ 4 * ((p + 1) ^ 5 * (N ^ 3 * (n + 1) ^ 4)) := by ring

set_option maxHeartbeats 1000000 in
/-- **`CoreInB.cost` for A1** at the budget `BdA1 k`, `k ≥ 5`. -/
theorem coreInB_cost_A1 (k : ℕ) (hk : 5 ≤ k) : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
    stepsCost (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
        (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (Prm.Tb n p) (firstSteps n p Uin)
        (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) ≤
      C * (((WireM.gates1 n p (RS.rCh n p) Uin).length +
        stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))) *
          cB (Prm.Tb n p) + BdA1 k n p) := by
  obtain ⟨cs, hcs⟩ := size_A1
  obtain ⟨cz, hcz⟩ : ∃ c, c = cs + 12100 := ⟨_, rfl⟩
  refine ⟨2 * 10 ^ 14 * (36 * cz ^ 2 * 2000 ^ 4) + 63 * cz ^ 2, fun n p Uin hA => ?_⟩
  have hTb : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = cz * Prm.Tb n p := ⟨_, rfl⟩
  have hcz1 : 1 ≤ cz := by omega
  have hTZ : Prm.Tb n p ≤ Z := by rw [hZ]; exact Nat.le_mul_of_pos_left _ hcz1
  have hWh := PrmB.Wh_le n p
  have hWZ : PrmB.Wh n p + 2 ≤ Z := by rw [hZ, hTb]; nlinarith
  have h2Z : Z < 2 ^ Z := Nat.lt_two_pow_self
  have h16 : 16 < 2 ^ Z := by
    have : 2 ^ 5 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hT1 : 1 ≤ Prm.Tb n p := by omega
  have hb : bd (PrmC.Mg n p) (431, 3) < 2 ^ Z := by
    have h := W12f.bd431_lt (M := PrmC.Mg n p) hT1 le_rfl
    have : 2 ^ (6009 * Prm.Tb n p) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by rw [hZ]; nlinarith)
    omega
  have hok : ∀ st ∈ firstSteps n p Uin, W12f.StepOK (PrmC.Mg n p) Z st := fun st hs =>
    W12f.stepOK_mono (by show 12000 * Prm.Tb n p + 16 ≤ Z; rw [hZ]; nlinarith) (W12f.first_ok n p Uin hA.admW st hs).1
  -- the sizes
  have hrun := W12f.first_run n p Uin
  have hfold : (foldS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
      (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (firstSteps n p Uin)
      (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)))).1.length + 2 =
      (WireM.gates1 n p (RS.rCh n p) Uin).length := by
    have hg : (WireM.gates1 n p (RS.rCh n p) Uin).length = (WireM.wordCirc n p (RS.rCh n p) Uin).length := by
      simp [WireM.gates1]
    rw [hg]
    show _ = (xwcirc _ _ _).length
    rw [xwcirc_cmpX]
    simp only [initS]
    rw [foldS_eq, hrun]
    simp
  have hxs := GenX.xletsProg_length (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))
  have hst : (WireP.nIn n p (RS.rCh n p) + xletsSize (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) +
      (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length + 1) * (PrmB.Wh n p + 1) =
      stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) := by
    unfold stH; rw [hxs]
  obtain ⟨S, hS⟩ : ∃ S, S = stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))
      (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) := ⟨_, rfl⟩
  rw [← hS] at hst ⊢
  have hS1 : WireP.nIn n p (RS.rCh n p) + xletsSize (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) +
      (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length + 1 ≤ S := by
    rw [← hst]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hS2 : (PrmB.Wh n p + 1) * xletsSize (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) ≤ S := by
    rw [← hst, Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  have hkr : WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p ≤ S := by
    rw [← hst]; exact Nat.mul_le_mul (by omega) (by omega)
  have hsz := hcs n p Uin hA
  have hSH : S ≤ Hw n p Uin := by rw [hS]; unfold Hw; omega
  have hGG : (WireM.gates1 n p (RS.rCh n p) Uin).length ≤ (Gw n p Uin).length := by
    rw [Gw_length]; omega
  have hsZ : 2 ^ (cs * Prm.Tb n p) ≤ 2 ^ Z :=
    Nat.pow_le_pow_right (by norm_num) (by rw [hZ]; exact Nat.mul_le_mul_right _ (by omega))
  have hmain := stepsCost_le_gen (W := PrmB.Wh n p) (z0 := WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
    (z1 := WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (Zt := Prm.Tb n p) (Z := Z) (M := PrmC.Mg n p)
    hWZ hTZ h16 Nat.one_le_two_pow hb (firstSteps n p Uin) (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)))
    hok (fun i => by simp [initS, inWords])
    (by show WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 2 + _ < _; omega)
    (by show WireP.nIn n p (RS.rCh n p) + _ < _; rw [hrun]; omega)
    (by show WireP.nIn n p (RS.rCh n p) + _ < _; rw [hrun]; omega)
  rw [hrun] at hmain
  have hops := W12f.first_ops_le n p Uin
  have hQB := QB_cB_le n p cz hcz1
  rw [← hZ] at hQB
  have hcB : cB Z ≤ cz ^ 2 * cB (Prm.Tb n p) := by rw [hZ]; exact cB_mul_le hcz1
  have hBd : (p + 1) ^ 5 * ((2 ^ n) ^ 3 * (n + 1) ^ 4) ≤ BdA1 k n p := by
    unfold BdA1; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hk)
  -- collect
  obtain ⟨G, hG⟩ : ∃ G, G = (WireM.gates1 n p (RS.rCh n p) Uin).length := ⟨_, rfl⟩
  rw [← hG] at hfold ⊢
  obtain ⟨O, hO⟩ : ∃ O, O = ((firstSteps n p Uin).map W12f.obS).sum + (firstSteps n p Uin).length * (PrmB.Wh n p + 1) :=
    ⟨_, rfl⟩
  have hmain' : stepsCost (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
      (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (Prm.Tb n p) (firstSteps n p Uin)
      (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) ≤ (2 * O + 63 * (G + S)) * cB Z := by
    refine le_trans hmain (Nat.mul_le_mul_right _ ?_)
    rw [hO]
    omega
  have hO' : O * cB Z ≤ 10 ^ 14 * (36 * cz ^ 2 * 2000 ^ 4) * BdA1 k n p := by
    calc O * cB Z ≤ 10 ^ 14 * W12f.QB n p * cB Z := Nat.mul_le_mul_right _ (by rw [hO]; exact hops)
      _ = 10 ^ 14 * (W12f.QB n p * cB Z) := by ring
      _ ≤ 10 ^ 14 * (36 * cz ^ 2 * 2000 ^ 4 * ((p + 1) ^ 5 * ((2 ^ n) ^ 3 * (n + 1) ^ 4))) :=
          Nat.mul_le_mul_left _ hQB
      _ ≤ 10 ^ 14 * (36 * cz ^ 2 * 2000 ^ 4 * BdA1 k n p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBd)
      _ = 10 ^ 14 * (36 * cz ^ 2 * 2000 ^ 4) * BdA1 k n p := by ring
  have hGS : (G + S) * cB Z ≤ cz ^ 2 * ((G + S) * cB (Prm.Tb n p)) := by
    calc (G + S) * cB Z ≤ (G + S) * (cz ^ 2 * cB (Prm.Tb n p)) := Nat.mul_le_mul_left _ hcB
      _ = cz ^ 2 * ((G + S) * cB (Prm.Tb n p)) := by ring
  calc _ ≤ (2 * O + 63 * (G + S)) * cB Z := hmain'
    _ = 2 * (O * cB Z) + 63 * ((G + S) * cB Z) := by ring
    _ ≤ 2 * (10 ^ 14 * (36 * cz ^ 2 * 2000 ^ 4) * BdA1 k n p) + 63 * (cz ^ 2 * ((G + S) * cB (Prm.Tb n p))) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hO') (Nat.mul_le_mul_left _ hGS)
    _ ≤ (2 * 10 ^ 14 * (36 * cz ^ 2 * 2000 ^ 4) + 63 * cz ^ 2) * ((G + S) * cB (Prm.Tb n p) + BdA1 k n p) := by
        nlinarith [Nat.zero_le ((G + S) * cB (Prm.Tb n p)), Nat.zero_le (BdA1 k n p),
          Nat.zero_le (cz ^ 2), Nat.zero_le (36 * cz ^ 2 * 2000 ^ 4)]

/--
 **`CoreInB (BdA1 k) T`** from the fields of the other units, with `chFit` (`chFit_wire_rCh`, the
local instance) and `cost` (`coreInB_cost_A1`).
-/
theorem coreInB_A1 {k T : ℕ} (hk : 5 ≤ k) (hT : 1 ≤ T) (f1b : F1bW1l.F1bStmtT') (f1a : F1aNETmpl)
    (dec : (∀ g, 4 ≤ g → W1jB.EnvGenZAB (BdA1 k) (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) g T) ∧
      W1jB.EnvOKA (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) T)
    (ad : (∀ g, 4 ≤ g →
        W1jB.EnvGenZAB (BdA1 k) (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) g T) ∧
      W1jB.EnvOKA (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) T)
    (lv : ∃ BdL : ℕ → ℕ → ℕ, (∀ g, 4 ≤ g → EnvGenLvB BdL g T) ∧
      ∃ C : ℕ, ∀ n p, Prm.J n * BdL n p ≤ C * BdA1 k n p)
    (nums : W1jB.NumsInB (BdA1 k) 5 (fun n p _ j => [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
      WireP.oA n p (RS.rCh n p), Aw n p].getD j 0) T) :
    CoreInB (BdA1 k) T :=
  ⟨hT, f1b, f1a, dec, ad, lv, fun n p => W12fE.chFit_wire_rCh n p, nums, coreInB_cost_A1 k hk⟩

end W1k

end IBC

end LinearQuerySynthesis

