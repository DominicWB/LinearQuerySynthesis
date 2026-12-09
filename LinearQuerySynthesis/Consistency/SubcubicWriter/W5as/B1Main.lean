import LinearQuerySynthesis.Consistency.SubcubicWriter.W5as.B1Inst2
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.Kit

set_option autoImplicit false

/-! # Seed and floor column-stage twins (`floorsG_twin`, `seedR_twin`, `massF_twin`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC HornerTwin GateTwin RecordColumn RecordColumn.Arrays ColumnWords
  ComplexFeedbackInput B1

namespace B1

/-- **The stage**: the context with any finisher of work at most `10 tB + 10`, at the plan's work and fit. -/
theorem stage {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ)
    {Tsz Tsi Tes Tcl Tco Taf Tec Tme Tee body : LProg} {Csz Csi Ces Ccl Cco Caf Cec Cme Cee N : ℕ}
    (hsz : RawSZ Tsz Csz) (hsi : RawSI Tsi Csi) (hes : RawES Tes Ces) (hcl : RawCL Tcl Ccl)
    (hco : RawCO Tco Cco) (haf : RawAF Taf Caf) (hec : RawEC Tec Cec) (hme : RawME Tme Cme)
    (hee : RawEE Tee Cee) (hN : Csz + Csi + Ces + Ccl + Cco + Caf + Cec + Cme + Cee + 1 ≤ N)
    {u : List ℤ} {Wb : ℕ} (hWb : Wb ≤ 10 * tB G wa wz N + 10)
    (hbody : ∀ hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE : ℕ, IsTwin body 108
      (fun ys m => ys = env108 G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE ∧
        Q108 G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE m)
      (fun _ _ => u) (fun _ => Wb) (fun _ => BtB G wa wz N)) :
    IsTwin (ctxP Tsz Tsi Tes Tcl Tco Taf Tec usRP Tme Tee body) 33
      (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧ PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => u) (fun _ => planWork G wa wz (cB N) 7) (fun _ => planFit G wa wz (cB N) 7) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hsD, hsL⟩ := inst_sz G wa wz hsz (by omega) hN1
  obtain ⟨hES', lS⟩ := inst_es G wa wz hes (by omega) hN1
  obtain ⟨hEC', lC⟩ := inst_ec G wa wz hec (by omega) hN1
  obtain ⟨hEE', lE⟩ := inst_ee G wa wz hee (by omega) hN1
  obtain ⟨hAF1, -⟩ := inst_af G wa wz haf (by omega) hN1
  have hl1 := len_c1 G wa wz hcl (by omega) hN1 lS
  have hp1 : (prepG G).1.length ≤ tB G wa wz N := by rw [encGtL_length] at hl1; omega
  have hl2 := len_c2 G wa wz hcl (by omega) hN1 lC hp1
  have hV := Vb_le G wa wz hN1
  have hpw := pw_eq2 G wa wz (N := N)
  have hM : 1 ≤ MM G wa wz := (mf G wa wz).M1
  refine mono_K (ctx_twin G wa wz aA aZ aR aT aL aRR aDR aCR (t := tB G wa wz N) (Bt := BtB G wa wz N)
    (V := Vb G) (one_le_Bt G wa wz N) hl1 hl2 hsD hsL (inst_si G wa wz hsi (by omega) hN1 aA aZ aR aT aL aRR aDR aCR)
    hES' (inst_c1 G wa wz hcl (by omega) hN1 lS) hAF1 (inst_co1 G wa wz hco (by omega) hN1 lS) hEC'
    (inst_c2 G wa wz hcl (by omega) hN1 lC hp1) (inst_ur G wa wz hN1) (inst_co2 G wa wz hco (by omega) hN1 lC hp1)
    (inst_me G wa wz hme (by omega) hN1) hEE' (smallB G)
    (fun x hx => val_fit G wa wz (N := N) (by omega)) hbody) (by omega) le_rfl

end B1

/--  **The seed and the cumulative floors** `G.floorsG`. -/
theorem floorsG_twin : ∃ (T : LProg) (c j : ℕ), ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d)
    (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
    IsTwin T 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
        PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => encGtL G.floorsG)
      (fun _ => planWork G wa wz c j) (fun _ => planFit G wa wz c j) := by
  obtain ⟨Tsz, Csz, hsz⟩ := Kit.size_twin
  obtain ⟨Tsi, Csi, hsi⟩ := B1.seedIn_twin
  obtain ⟨Tes, Ces, hes⟩ := B1.encSeed_twin
  obtain ⟨Tcl, Ccl, hcl⟩ := compLets_twin
  obtain ⟨Tco, Cco, hco⟩ := compLetsOut_twin
  obtain ⟨Taf, Caf, haf⟩ := affine_twin
  obtain ⟨Tec, Cec, hec⟩ := B1.encCode_twin
  obtain ⟨Tme, Cme, hme⟩ := B1.massIn_twin
  obtain ⟨Tee, Cee, hee⟩ := B1.encEs_twin
  refine ⟨ctxP Tsz Tsi Tes Tcl Tco Taf Tec usRP Tme Tee (floorsP Tcl),
    cB (Csz + Csi + Ces + Ccl + Cco + Caf + Cec + Cme + Cee + 1), 7, ?_⟩
  intro P d G wa wz aA aZ aR aT aL aRR aDR aCR
  set N := Csz + Csi + Ces + Ccl + Cco + Caf + Cec + Cme + Cee + 1 with hNdef
  have hN1 : 1 ≤ N := by omega
  obtain ⟨-, lS⟩ := inst_es G wa wz hes (N := N) (by omega) hN1
  obtain ⟨-, lC⟩ := inst_ec G wa wz hec (N := N) (by omega) hN1
  obtain ⟨-, lE⟩ := inst_ee G wa wz hee (N := N) (by omega) hN1
  have hl1 := len_c1 G wa wz hcl (N := N) (by omega) hN1 lS
  have hp1 : (prepG G).1.length ≤ tB G wa wz N := by rw [encGtL_length] at hl1; omega
  have hl2 := len_c2 G wa wz hcl (N := N) (by omega) hN1 lC hp1
  have hp2 : (planG G).1.length ≤ tB G wa wz N := by rw [encGtL_length] at hl2; omega
  exact stage (N := N) G wa wz aA aZ aR aT aL aRR aDR aCR hsz hsi hes hcl hco haf hec hme hee le_rfl
    (Wb := tB G wa wz N + (tB G wa wz N + tB G wa wz N)) (by omega)
    (fun hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE =>
      floorsP_twin G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE (one_le_Bt G wa wz N)
        (inst_c1 G wa wz hcl (by omega) hN1 lS hIn hES) (inst_c2 G wa wz hcl (by omega) hN1 lC hp1 hP hEC)
        (inst_c3 G wa wz hcl (by omega) hN1 lE hp1 hp2 hMI hEE))

/--  **The seed-port table** `encR G`. -/
theorem seedR_twin : ∃ (T : LProg) (c j : ℕ), ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d)
    (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
    IsTwin T 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
        PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => encR G)
      (fun _ => planWork G wa wz c j) (fun _ => planFit G wa wz c j) := by
  obtain ⟨Tsz, Csz, hsz⟩ := Kit.size_twin
  obtain ⟨Tsi, Csi, hsi⟩ := B1.seedIn_twin
  obtain ⟨Tes, Ces, hes⟩ := B1.encSeed_twin
  obtain ⟨Tcl, Ccl, hcl⟩ := compLets_twin
  obtain ⟨Tco, Cco, hco⟩ := compLetsOut_twin
  obtain ⟨Taf, Caf, haf⟩ := affine_twin
  obtain ⟨Tec, Cec, hec⟩ := B1.encCode_twin
  obtain ⟨Tme, Cme, hme⟩ := B1.massIn_twin
  obtain ⟨Tee, Cee, hee⟩ := B1.encEs_twin
  refine ⟨ctxP Tsz Tsi Tes Tcl Tco Taf Tec usRP Tme Tee (seedRP Tco),
    cB (Csz + Csi + Ces + Ccl + Cco + Caf + Cec + Cme + Cee + 1), 7, ?_⟩
  intro P d G wa wz aA aZ aR aT aL aRR aDR aCR
  set N := Csz + Csi + Ces + Ccl + Cco + Caf + Cec + Cme + Cee + 1 with hNdef
  have hN1 : 1 ≤ N := by omega
  obtain ⟨-, lS⟩ := inst_es G wa wz hes (N := N) (by omega) hN1
  obtain ⟨-, lC⟩ := inst_ec G wa wz hec (N := N) (by omega) hN1
  have hl1 := len_c1 G wa wz hcl (N := N) (by omega) hN1 lS
  have hp1 : (prepG G).1.length ≤ tB G wa wz N := by rw [encGtL_length] at hl1; omega
  exact stage (N := N) G wa wz aA aZ aR aT aL aRR aDR aCR hsz hsi hes hcl hco haf hec hme hee le_rfl
    (Wb := tB G wa wz N) (by omega)
    (fun hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE =>
      seedRP_twin G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE (one_le_Bt G wa wz N)
        (inst_co2 G wa wz hco (by omega) hN1 lC hp1 hP hEC hUR))

/--  **The floor-port table** `encF G`. -/
theorem massF_twin : ∃ (T : LProg) (c j : ℕ), ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d)
    (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
    IsTwin T 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
        PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => encF G)
      (fun _ => planWork G wa wz c j) (fun _ => planFit G wa wz c j) := by
  obtain ⟨Tsz, Csz, hsz⟩ := Kit.size_twin
  obtain ⟨Tsi, Csi, hsi⟩ := B1.seedIn_twin
  obtain ⟨Tes, Ces, hes⟩ := B1.encSeed_twin
  obtain ⟨Tcl, Ccl, hcl⟩ := compLets_twin
  obtain ⟨Tco, Cco, hco⟩ := compLetsOut_twin
  obtain ⟨Taf, Caf, haf⟩ := affine_twin
  obtain ⟨Tec, Cec, hec⟩ := B1.encCode_twin
  obtain ⟨Tme, Cme, hme⟩ := B1.massIn_twin
  obtain ⟨Tee, Cee, hee⟩ := B1.encEs_twin
  refine ⟨ctxP Tsz Tsi Tes Tcl Tco Taf Tec usRP Tme Tee (massFP Taf Tco),
    cB (Csz + Csi + Ces + Ccl + Cco + Caf + Cec + Cme + Cee + 1), 7, ?_⟩
  intro P d G wa wz aA aZ aR aT aL aRR aDR aCR
  set N := Csz + Csi + Ces + Ccl + Cco + Caf + Cec + Cme + Cee + 1 with hNdef
  have hN1 : 1 ≤ N := by omega
  obtain ⟨-, lS⟩ := inst_es G wa wz hes (N := N) (by omega) hN1
  obtain ⟨-, lC⟩ := inst_ec G wa wz hec (N := N) (by omega) hN1
  obtain ⟨-, lE⟩ := inst_ee G wa wz hee (N := N) (by omega) hN1
  obtain ⟨-, hAF2⟩ := inst_af G wa wz haf (N := N) (by omega) hN1
  have hl1 := len_c1 G wa wz hcl (N := N) (by omega) hN1 lS
  have hp1 : (prepG G).1.length ≤ tB G wa wz N := by rw [encGtL_length] at hl1; omega
  have hl2 := len_c2 G wa wz hcl (N := N) (by omega) hN1 lC hp1
  have hp2 : (planG G).1.length ≤ tB G wa wz N := by rw [encGtL_length] at hl2; omega
  exact stage (N := N) G wa wz aA aZ aR aT aL aRR aDR aCR hsz hsi hes hcl hco haf hec hme hee le_rfl
    (Wb := 8 * tB G wa wz N + tB G wa wz N + 10) (by omega)
    (fun hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE =>
      massFP_twin G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE (one_le_Bt G wa wz N)
        hAF2 (fun hUF => inst_co3 G wa wz hco (by omega) hN1 lE hp1 hp2 hMI hEE hUF))

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis

