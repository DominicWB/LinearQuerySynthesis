import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19DispC
set_option autoImplicit false

/-!
`passC_twin`: from the counts at `hC` and the register table at `hE`, `passC` writes
`encLIs (lletsProg nIn xs)`, token by token (`fC`, `prog_spec`).
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW19

open IBC IBC.LP Elem SLC Refined Refined.LX
open TW9 (V isTwin_of natAbs_lt')

section PassC

variable (nIn : ℕ) (xs : List LE) (a : ℕ)

/-- The instruction of token `p`. -/
def fC (p : ℕ) : List ℤ := emC (Rt nIn xs) (curA (toks xs) nIn p : ℤ) ((toks xs).getD p dT)

theorem fC_full (hok : LLetsOK xs nIn) :
    (List.range (toks xs).length).flatMap (fC nIn xs) = encLIs (lletsProg nIn xs) := by
  have h := (prog_spec nIn xs hok).1
  rw [foldT_eq] at h
  rw [← h]
  rfl

/-- The parameters of pass C (`hC`, `hE` the addresses of the counts and of the register table). -/
def psC0 (hC hE : ℕ) : List ℤ :=
  psB0 nIn xs a hC ++ [((encL (regL nIn xs)).length : ℤ), ((hE + (encL (regL nIn xs)).length : ℕ) : ℤ),
    (hE : ℤ)]

/-- The parameters of the loop of pass C. -/
def psC (hC hE : ℕ) : List ℤ := psC0 nIn xs a hC hE ++ [((toks xs).length : ℤ)]

/-- The heap of pass C. -/
def HeapC (hC hE : ℕ) (m : Mem) : Prop := HeapB nIn xs a hC m ∧ HeapAt m hE (encL (regL nIn xs))

theorem HeapC.run {hC hE : ℕ} {m : Mem} (h : HeapC nIn xs a hC hE m) (P : LProg) (env : List ℤ) :
    HeapC nIn xs a hC hE (P.run env m) := ⟨HeapB.run nIn xs a h.1 _ _, TW9.HeapAt.run' h.2 _ _⟩

theorem bodyC_noLoop : noLoop bodyC = true := by
  simp [noLoop, bodyC, dispC, binC, rvC, rvAt]

theorem bodyC_wmax : wmax bodyC ≤ 60 := by decide

theorem reg_read {m : Mem} {hE : ℕ} (h : HeapAt m hE (encL (regL nIn xs))) {i : ℕ} (hi : i < xs.length) :
    hE + i < m.heap.length ∧ m.heap.getD (hE + i) 0 = ((lletsReg nIn xs (nIn + i) : ℕ) : ℤ) := by
  have := TW9.HeapAt.read h (j := i) (by rw [TW9.length_encL]; simpa [regL] using hi)
  rw [TW9.getD_encL _ (by simpa [regL] using hi)] at this
  refine ⟨this.1, ?_⟩
  rw [this.2]
  simp [regL, List.getD_eq_getElem?_getD, hi]

set_option maxHeartbeats 1000000 in
theorem bodyC_spec {hC hE p : ℕ} (hp : p < (toks xs).length) {m : Mem} (hm : HeapC nIn xs a hC hE m) :
    (bodyC.run (psC nIn xs a hC hE ++ [(p : ℤ)]) m).buf = m.buf ++ fC nIn xs p ∧
      bodyC.work (psC nIn xs a hC hE ++ [(p : ℤ)]) m ≤ 60 ∧
      ∀ Z, 1 ≤ Z → (encLEs xs).length < 2 ^ Z → m.buf.length + 4 < 2 ^ Z → m.heap.length < 2 ^ Z →
        MemB Z m → bodyC.Fits Z (psC nIn xs a hC hE ++ [(p : ℤ)]) m := by
  obtain ⟨⟨hH, hCH, hok⟩, hEH⟩ := hm
  have hL := length_encLEs xs
  obtain ⟨hr0, hv0⟩ := tok_read hH hp (f := 0) (by omega)
  obtain ⟨hr1, hv1⟩ := tok_read hH hp (f := 1) (by omega)
  obtain ⟨hr2, hv2⟩ := tok_read hH hp (f := 2) (by omega)
  obtain ⟨hr3, hv3⟩ := tok_read hH hp (f := 3) (by omega)
  obtain ⟨hc1, hc2⟩ := cur_read nIn xs hCH hp.le
  simp only [Nat.add_zero] at hr0 hv0
  have hok' := tokOK_at nIn xs hok hp
  have hcl := clsA_le xs (p := p)
  have hEl : hE + xs.length ≤ m.heap.length := by
    have := hEH.1; simpa [regL, encL] using this
  have hagree : ∀ o, 0 ≤ o → o < ((nIn + clsA (toks xs) 0 p : ℕ) : ℤ) →
      Rlk (nIn : ℤ) m.heap (hE : ℤ) o = Rt nIn xs o :=
    rlkB_eq nIn xs (fun i hi => (reg_read nIn xs hEH (by omega)).2)
  have hcg := (tok_congr hagree (curA (toks xs) nIn p : ℤ) hok').1
  have hcle := curA_le (toks xs) nIn p
  generalize ht : (toks xs).getD p dT = t at hv0 hv1 hv2 hv3 hok' hcg
  obtain ⟨ty, f1, f2, f3⟩ := t
  simp only [tokE, List.getD_cons_zero, List.getD_cons_succ] at hv0 hv1 hv2 hv3
  have hfC : fC nIn xs p = emC (Rt nIn xs) (curA (toks xs) nIn p : ℤ) (ty, f1, f2, f3) := by rw [fC, ht]
  refine ⟨?_, le_trans (work_le_wmax bodyC _ m bodyC_noLoop) bodyC_wmax, fun Z hZ hLZ hB hH' hM => ?_⟩
  · rw [hfC, ← hcg]
    simp only [bodyC, psC, psC0, psB0, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, toNat_a4, toNat_a41, toNat_a42, toNat_a43, toNat_ab, hv0, hv1,
      hv2, hv3, hc2]
    rw [dispC_run]
    · simp only [List.getD_cons_succ, List.getD_cons_zero]
    · rfl
  · have hcur0 : (((curA (toks xs) nIn p : ℕ) : ℤ)).natAbs < 2 ^ Z := by
      rw [← hc2]; exact getD_lt_of hM.2.1 _
    have hf1 : f1.natAbs < 2 ^ Z := by rw [← hv1]; exact getD_lt_of hM.2.1 _
    have hf2 : f2.natAbs < 2 ^ Z := by rw [← hv2]; exact getD_lt_of hM.2.1 _
    have hf3 : f3.natAbs < 2 ^ Z := by rw [← hv3]; exact getD_lt_of hM.2.1 _
    simp only [bodyC, psC, psC0, psB0, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, toNat_a4, toNat_a41, toNat_a42, toNat_a43, toNat_ab, hv0, hv1,
      hv2, hv3, hc2]
    refine ⟨natAbs_le_lt (n := (encLEs xs).length) (by omega) (by omega) hLZ,
      natAbs_le_lt (n := m.heap.length) (by omega) (by omega) hH', by omega,
      natAbs_le_lt (n := m.heap.length) (by omega) (by omega) hH', by omega,
      natAbs_le_lt (n := m.heap.length) (by omega) (by omega) hH', by omega,
      natAbs_le_lt (n := m.heap.length) (by omega) (by omega) hH', by omega,
      natAbs_le_lt (n := m.heap.length) (by omega) (by omega) hH', by omega, ?_⟩
    refine dispC_fits _ rfl m Z hZ (B := ((nIn + clsA (toks xs) 0 p : ℕ) : ℤ)) hB hH' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [List.getD_cons_succ, List.getD_cons_zero]
    · exact hok'
    · exact hf1
    · exact hf2
    · exact hf3
    · omega
    · exact hcur0
    · omega
    · intro o h0 h1 h2
      push_cast at h2
      omega

/-- **The instructions, as a loop.** -/
theorem loopC_twin (hC hE : ℕ) :
    IsTwin (.loop (V 9) bodyC) 10 (fun ys m => ys = psC nIn xs a hC hE ∧ HeapC nIn xs a hC hE m)
      (fun _ _ => (List.range (toks xs).length).flatMap (fC nIn xs))
      (fun _ => 2 + (toks xs).length * 62) (fun _ => 8) := by
  refine loopT (k := 10) (psC nIn xs a hC hE) (by simp [psC, psC0, psB0]) (HeapC nIn xs a hC hE)
    (toks xs).length (fC nIn xs) 60 8 (by simp [bodyC, dispC, binC, rvC, rvAt, LProg.WS, Atom.WS])
    (by simp [bodyC, dispC, binC, rvC, rvAt, LProg.lmax, Atom.lmax])
    (fun m p _ hm => HeapC.run nIn xs a hm _ _)
    (fun m p hp hm => (bodyC_spec nIn xs a hp hm).1)
    (fun m p hp hm => (bodyC_spec nIn xs a hp hm).2.1)
    (fun Z m p hp hm hZ hE hM h1 h2 => (bodyC_spec nIn xs a hp hm).2.2 Z (by omega)
      (by have := hE ((encLEs xs).length : ℤ) (by simp [psC, psC0, psB0]); simpa using this)
      (by omega) (by omega) hM)
    (V 9) (by simp [Atom.WS]) (by simp [psC, psC0, psB0, Atom.ev])

/-- The work bound of pass C. -/
def WCw : ℕ := 62 * (toks xs).length + 3

/-- **The instructions**, for the counts at `hC` and the register table at `hE`. -/
theorem passC_twin (hC hE : ℕ) :
    IsTwin passC 9 (fun ys m => ys = psC0 nIn xs a hC hE ∧ HeapC nIn xs a hC hE m)
      (fun _ _ => encLIs (lletsProg nIn xs)) (fun _ => WCw xs) (fun _ => 8) := by
  have hL := length_encLEs xs
  have hdiv := div4_L xs
  have hrun : ∀ m : Mem, passC.run (psC0 nIn xs a hC hE) m =
      (LProg.loop (V 9) bodyC).run (psC nIn xs a hC hE) m := by
    intro m
    simp only [passC, psC0, psB0, psC, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, hdiv]
  have hwork : ∀ m : Mem, passC.work (psC0 nIn xs a hC hE) m =
      1 + (LProg.loop (V 9) bodyC).work (psC nIn xs a hC hE) m := by
    intro m
    simp only [passC, psC0, psB0, psC, LProg.work, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, hdiv]
  refine isTwin_of (by simp [passC, bodyC, dispC, binC, rvC, rvAt, LProg.WS, Atom.WS]) ?_ ?_ ?_
    (fun _ => by simp [passC, bodyC, dispC, binC, rvC, rvAt, LProg.lmax, Atom.lmax])
  · rintro ys m - ⟨rfl, hH⟩
    rw [hrun, (loopC_twin nIn xs a hC hE).run _ _ (by simp [psC, psC0, psB0]) ⟨rfl, hH⟩,
      fC_full nIn xs hH.1.2.2]
  · rintro ys m - ⟨rfl, hH⟩
    have := (loopC_twin nIn xs a hC hE).work _ _ (by simp [psC, psC0, psB0]) ⟨rfl, hH⟩
    rw [hwork]; unfold WCw; omega
  · rintro Z ys m - ⟨rfl, hH⟩ hZ hEv hM h1 h2
    have hZ0 : 1 ≤ Z := by omega
    have e2 := hEv ((encLEs xs).length : ℤ) (by simp [psC0, psB0])
    simp only [Int.natAbs_natCast] at e2
    have hEk : EnvB Z (psC nIn xs a hC hE) := by
      intro x hx
      simp only [psC, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with hx | rfl
      · exact hEv x hx
      · simp only [Int.natAbs_natCast]; omega
    have hF := ((loopC_twin nIn xs a hC hE).fits Z _ _ (by simp [psC, psC0, psB0]) ⟨rfl, hH⟩ hZ hEk hM
      (by unfold WCw at h1; omega) (by unfold WCw at h2; omega)).1
    simp only [passC, psC0, psB0, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, hdiv]
    exact ⟨by rw [Int.natAbs_natCast]; omega, hF⟩

end PassC

end TW19

end TwinLX

end LinearQuerySynthesis
