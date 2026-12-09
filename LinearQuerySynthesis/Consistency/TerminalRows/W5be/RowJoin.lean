import LinearQuerySynthesis.Consistency.TerminalRows.W5be.RowBudget
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowTwin.ReadsR
open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC GateTwin OracleRecords RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin

attribute [-instance] Refined.instEnumPiFin
noncomputable section

theorem prefixG {TA : LProg} {ca : ℕ}
    (hA : ∀ a s m : ℕ, IsTwin TA 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a+s*i))
      (fun _ => ca*(m+1)) (fun _ => (a+s*m).size+ca))
    (x : Inputs) (B : ℕ) (hB : (2+x.U+1*x.U).size + ca ≤ B) :
    fixed (k := 3) TA [((2+x.U : ℕ) : ℤ), 1, (x.U : ℤ)] (fun _ => True)
      (encL x.reg) (ca*(x.U+1)) B := by
  have h := pureT (hA (2+x.U) 1 x.U)
  simpa only [fixed, Inputs.reg, one_mul, Nat.cast_one] using (mono_K h le_rfl hB)

theorem restR {TR : LProg} {cr : ℕ} (hR : FGTwin TR cr)
    (x : Inputs) (hi : x.i < x.C.J) (B : ℕ)
    (hB : (x.b+x.readWork cr).size+(cr+16)*(x.U+1) ≤ B)
    (hReg : regPins_eq_statement) (aN aR : ℕ) :
    fixed (k := 36) (rdC (rlP TR)) (x.e36 aN aR) (x.Q2 aN aR)
      (encGtL (rowReadsAt x.C₀ x.n x.p x.i x.b)) (x.readWork cr) B := by
  let _ : NeZero x.C.Q := inferInstanceAs (NeZero (config x.n x.p).Q)
  obtain ⟨hl, hv⟩ := cfgPairBounds x.C hi
  have h := readsL_gen (aD := aN+2) (aR := aR) (b := x.b) (reg := x.reg) hR hl hv
  have eqr := x.reg_real hReg
  have e : rds x.U x.dm x.reg x.b (x.C.L+2) = rowReadsAt x.C₀ x.n x.p x.i x.b := by
    rw [eqr]
    exact cfg_row_reads _ _ _ _
  rw [e] at h
  apply callP h rfl (by simp [Atom.WS])
  · rintro ys rfl
    rw [x.reg_length]
    rfl
  · intro m hq
    exact ⟨x.suffix hq.1.2, hq.2⟩
  · exact hB
  · intro Z hZ a ha
    simp [Atom.Lit] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem restP {TR TP : LProg} {cr cp : ℕ} (hR : FGTwin TR cr) (hP : FPTwin TP cp)
    (x : Inputs) (hi : x.i < x.C.J) (B : ℕ)
    (hB : (x.b+x.pinWork cr cp).size+(cr+cp+36)*(x.U+1) ≤ B)
    (hReg : regPins_eq_statement) (aN aR : ℕ) :
    fixed (k := 36) (.hget (.var 29) (pnC (plP (rlP TR) TP))) (x.e36 aN aR) (x.Q2 aN aR)
      (encL (inPinsAt x.C₀ x.n x.p x.i x.b)) (2+x.pinWork cr cp) B := by
  let _ : NeZero x.C.Q := inferInstanceAs (NeZero (config x.n x.p).Q)
  obtain ⟨hl, hv⟩ := cfgPairBounds x.C hi
  have h := pinsL_gen (aD := aN+2) (aR := aR) (b := x.b) (reg := x.reg) (B := x.width) hR hP hl hv
  have e : (List.range (x.C.L+2)).flatMap (fun j =>
      FieldRead.pins (x.b + (rds x.U x.dm x.reg x.b j).length) x.U (Dd x.dm j) (Md x.dm j) x.width x.reg) =
      inPinsAt x.C₀ x.n x.p x.i x.b := by
    rw [x.reg_real hReg]
    exact cfg_row_pins _ _ _ _ _
  rw [e] at h
  refine hget_K (k := 36) (xs₀ := x.e36 aN aR) (xs₁ := x.e36 aN aR ++ [(x.width : ℤ)]) (A := aN)
    (by simp [Atom.WS]) rfl (fun m hq => ?_) rfl ?_
  · have hz : 0 < x.nums.length := lt_of_lt_of_le (by decide : 0 < 2) x.nums2
    have lt0 := TW5.heapAt_lt hq.1.2 hz
    have pos := TW5.heapAt_read hq.1.2 hz
    have first : x.nums.getD 0 0 = (x.width : ℤ) := rfl
    exact ⟨by simpa using lt0, by simpa only [Nat.add_zero, first] using pos⟩
  · apply callP h rfl (by simp [Atom.WS])
    · rintro ys rfl
      rw [x.reg_length]
      rfl
    · intro m hq
      exact ⟨x.suffix hq.1.2, hq.2⟩
    · exact hB
    · intro Z hZ a ha
      simp [Atom.Lit] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem rows_join_of (hN : rowNums_twinJ_statement) (hA : type_of% @affine_twin)
    (hR : ∃ T c, FGTwin T c) (hP : ∃ T c, FPTwin T c) (hReg : regPins_eq_statement) :
    (reads_twinJ_statement) ∧ (inPins_twinJ_statement) := by
  obtain ⟨TN,cn,j,hN⟩ := hN
  obtain ⟨TA,ca,hA⟩ := hA
  obtain ⟨TR,cr,hR⟩ := hR
  obtain ⟨TP,cp,hP⟩ := hP
  let c := Inputs.constant cn ca cr cp
  constructor
  · refine ⟨readsTop TN TA (rlP TR), c, j+8, fun C₀ n p i b hi => ?_⟩
    let x : Inputs := ⟨C₀,n,p,i,b⟩
    obtain ⟨-,hNf,hU,hL,h1,hAf,hRf,-,hr,-⟩ := x.bounds hi cn j ca cr cp
    have hh := pre_spec x (mono_K (pureT (hN C₀ n p i b hi)) le_rfl hNf)
      (prefixG hA x _ hAf) hU hL h1 (restR hR x hi _ hRf hReg)
    exact (mono_K hh hr le_rfl).mono (fun _ _ _ hp => ⟨hp,trivial⟩)
      (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)
  · refine ⟨pinsTop TN TA (plP (rlP TR) TP), c, j+8, fun C₀ n p i b hi => ?_⟩
    let x : Inputs := ⟨C₀,n,p,i,b⟩
    obtain ⟨-,hNf,hU,hL,h1,hAf,-,hPf,-,hp⟩ := x.bounds hi cn j ca cr cp
    have hh := pre_spec x (mono_K (pureT (hN C₀ n p i b hi)) le_rfl hNf)
      (prefixG hA x _ hAf) hU hL h1 (restP hR hP x hi _ hPf hReg)
    exact (mono_K hh hp le_rfl).mono (fun _ _ _ hx => ⟨hx,trivial⟩)
      (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)

end
end LinearQuerySynthesis.RandomSubcubic.RowTwin.ReadsR
