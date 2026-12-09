import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.CntRow

set_option autoImplicit false

/-!
# The flagged constants of the row-stage template

* `levBX_cnt`: the decoder of a level (view `dEnv`): `3 n_W + (L + 1) s + 2`;
* `blkRBX_cnt`: one level: `2` (the word `q_r`) + the decoder + the row-word block + two coefficient blocks;
* **`progRBX_cnt`**: `xpC fR E [] progRBX ≤ 3 K₁ + Σ_{i<J} blkB E i`, in any environment `E`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12d

open Gen Refined Refined.Bin Refined.WRowBT RelT

set_option maxHeartbeats 2000000 in
/-- **The flagged constants of the decoder of level `i`.** -/
theorem levBX_cnt (E : Env) (i : ℕ) : xpC fR E [i] (RelT.XP.rel relD GenS.DecT.levBX) ≤
    3 * E.tn 17 i + (E.tn 12 i + 1) * E.tn 11 i + 2 := by
  rw [xpC_rel_nil (relD_view i) fR]
  have z1 : xpNF (fR ∘ RelT.ZE.rel relD) GenS.DecT.d0X = true := by decide +kernel
  have z2 : xpNF (fR ∘ RelT.ZE.rel relD) GenS.DecT.sBX = true := by decide +kernel
  have z3 : xpNF (fR ∘ RelT.ZE.rel relD) GenS.DecT.colsXB = true := by decide +kernel
  have z4 : xpNF (fR ∘ RelT.ZE.rel relD) GenS.DecT.e2BX = true := by decide +kernel
  have z5 : xpNF (fR ∘ RelT.ZE.rel relD) GenS.DecT.zeroX = true := by decide +kernel
  have z6 : xpNF (fR ∘ RelT.ZE.rel relD) GenS.DecT.apX = true := by decide +kernel
  have z7 : xpNF (fR ∘ RelT.ZE.rel relD) GenS.DecT.fnX = true := by decide +kernel
  have z8 : xpNF (fR ∘ RelT.ZE.rel relD) GenS.DecT.zX = true := by decide +kernel
  have z9 : xpNF (fR ∘ RelT.ZE.rel relD) GenS.DecT.hX = true := by decide +kernel
  simp only [GenS.DecT.levBX, xpC, xpC_zero _ _ _ z1, zero_add]
  have hw : xpC (fR ∘ RelT.ZE.rel relD) (dEnv E i) [] GenS.DecT.wvX = E.tn 17 i := by
    simp (config := {decide := true}) only [GenS.DecT.wvX, xpC, xtC, reC, GenS.DecT.eqT,
      List.map_const', List.sum_replicate, smul_eq_mul, add_zero, zero_add, NE.eval, dEnv, ↓reduceIte,
      List.length_range, mul_one]
  have hr : xpC (fR ∘ RelT.ZE.rel relD) (dEnv E i) [] GenS.DecT.rdsXB = (E.tn 12 i + 1) * E.tn 11 i := by
    simp (config := {decide := true}) only [GenS.DecT.rdsXB, GenS.DecT.roundXB, GenS.DecT.bodyXB, xpC,
      xpC_zero _ _ _ z2, xpC_zero _ _ _ z3, xpC_zero _ _ _ z4, xpC_zero _ _ _ z5, xpC_zero _ _ _ z6,
      xpC_zero _ _ _ z7, xpC_zero _ _ _ z8, xpC_zero _ _ _ z9, GenS.DecT.dX, xtC, reC,
      List.map_const', List.sum_replicate, smul_eq_mul, add_zero, zero_add, NE.eval, dEnv, ↓reduceIte,
      List.length_range, mul_one, GenS.DecT.Sp]
  have hf : xpC (fR ∘ RelT.ZE.rel relD) (dEnv E i) [] GenS.DecT.finX = 2 * E.tn 17 i + 2 := by
    simp (config := {decide := true}) only [GenS.DecT.finX, xpC, xtC, reC, GenS.DecT.eqT, GenS.DecT.dvT,
      List.map_const', List.sum_replicate, smul_eq_mul, add_zero, zero_add, NE.eval, dEnv, ↓reduceIte,
      List.length_range]
    norm_num
    ring
  rw [hw, hr, hf]; omega

/-- The bound of one level. -/
def blkB (E : Env) (i : ℕ) : ℕ :=
  2 + (3 * E.tn 17 i + (E.tn 12 i + 1) * E.tn 11 i + 2) +
    ((rEnv E i).en 20 * 2 + (rEnv E i).en 3 + gateB (rEnv E i) + gateB (rEnv E i)) +
    coefB (cEnv E 70 i) + coefB (cEnv E 80 i)

set_option maxHeartbeats 2000000 in
/-- **The flagged constants of one level.** -/
theorem blkRBX_cnt (E : Env) (i : ℕ) : xpC fR E [i] blkRBX ≤ blkB E i := by
  have hd := levBX_cnt E i
  have hr : xpC fR E [i] (RelT.XP.rel relR (PE.toXP RowT.rowST)) ≤
      (rEnv E i).en 20 * 2 + (rEnv E i).en 3 + gateB (rEnv E i) + gateB (rEnv E i) := by
    rw [xpC_rel_nil (rEnv_view E i) fR]; exact rowST_cnt _
  have hc7 : xpC fR E [i] (RelT.XP.rel (relCo 70) CoefT.coefX) ≤ coefB (cEnv E 70 i) := by
    rw [xpC_rel_nil (relCo_view 70 i) fR]; exact coefX_cnt70 _
  have hc8 : xpC fR E [i] (RelT.XP.rel (relCo 80) CoefT.coefX) ≤ coefB (cEnv E 80 i) := by
    rw [xpC_rel_nil (relCo_view 80 i) fR]; exact coefX_cnt80 _
  have hq : xtC fR E [i] (.e qrT) = 2 := by
    simp (config := {decide := true}) only [qrT, xtC, reC, add_zero, zero_add, ↓reduceIte]
  have h0 : xtC fR E [i] (.e vrT) + xtC fR E [i] (.e mrT) + xtC fR E [i] (.e arT) +
      xtC fR E [i] (.e selT) + xtC fR E [i] (.e (.cst (CoefT.zk 0))) +
      xpC fR E [i] (.ofFn (.lit 2) (.e parRT)) = 0 := by
    have hz : reNF fR parRT = true := by decide +kernel
    have hz' : ∀ ctx, reC fR E ctx parRT = 0 := fun ctx => reC_zero fR parRT ctx hz
    simp (config := {decide := true}) only [vrT, mrT, arT, selT, geW, eqWT, xtC, xpC, reC, NE.eval, add_zero,
      ↓reduceIte, hz', List.map_const', List.sum_replicate, smul_eq_mul, mul_zero]
  simp only [blkRBX, rowRBX, xpC] at *
  unfold blkB
  omega

set_option maxHeartbeats 2000000 in
/-- **The flagged constants of the row-stage template**, in any environment. -/
theorem progRBX_cnt (E : Env) :
    xpC fR E [] progRBX ≤ 3 * E.en 3 + ((List.range (E.en 1)).map fun i => blkB E i).sum := by
  have hp : ∀ o : NE, xtC fR E [] (.e (preNT o)) = E.en 3 := by
    intro o
    simp (config := {decide := true}) only [preNT, xtC, reC, NE.eval, add_zero, ↓reduceIte,
      List.map_const', List.sum_replicate, smul_eq_mul, mul_one, List.length_range, k1N]
  have hfin : xtC fR E [] (.e finRT) = 0 := by
    simp (config := {decide := true}) only [finRT, xtC, reC, NE.eval, add_zero,
      List.map_const', List.sum_replicate, smul_eq_mul, mul_zero]
  have hl : ((List.range (E.en 1)).map fun i => xpC fR E ([] ++ [i]) blkRBX).sum ≤
      ((List.range (E.en 1)).map fun i => blkB E i).sum :=
    sum_map_le _ fun i _ => by simpa using blkRBX_cnt E i
  simp only [progRBX, xpC, hp, hfin, jN, NE.eval] at *
  omega

end W12d

end D12

end IBC

end LinearQuerySynthesis

