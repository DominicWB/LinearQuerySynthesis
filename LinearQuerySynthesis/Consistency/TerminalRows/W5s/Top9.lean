import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Top8
set_option autoImplicit false

/-! Supporting definitions and lemmas (`hPre3_I`, `hPre3_J`, `hPre3_RT`, `hPre3_RF`, `hPre3_hm`, `cI_length`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TermTwin RecordTerminalRead TW5

section Acc3

variable {d a Q B K₁ K₂ base z o : ℕ} {Hc : Mem → Prop} {aE aG aP aEp aCd aR0 aR2 aH aI aJ aRo aRT aRF : ℕ}
  {m : Mem}

theorem hPre3_I (h : hPre3 d a Q B K₁ K₂ base z o Hc aE aG aP aEp aCd aR0 aR2 aH aI aJ aRo aRT aRF m) :
    HeapAt m aI (IL d a Q base) := by unfold hPre3 at h; exact h.1.1.1.1.2
theorem hPre3_J (h : hPre3 d a Q B K₁ K₂ base z o Hc aE aG aP aEp aCd aR0 aR2 aH aI aJ aRo aRT aRF m) :
    HeapAt m aJ (JL d a Q base) := by unfold hPre3 at h; exact h.1.1.1.2
theorem hPre3_RT (h : hPre3 d a Q B K₁ K₂ base z o Hc aE aG aP aEp aCd aR0 aR2 aH aI aJ aRo aRT aRF m) :
    HeapAt m aRT (rowsL true d a Q B K₁ K₂ base z o) := by unfold hPre3 at h; exact h.1.2
theorem hPre3_RF (h : hPre3 d a Q B K₁ K₂ base z o Hc aE aG aP aEp aCd aR0 aR2 aH aI aJ aRo aRT aRF m) :
    HeapAt m aRF (rowsL false d a Q B K₁ K₂ base z o) := by unfold hPre3 at h; exact h.2

theorem hPre3_hm (hH : HM Hc) : HM (hPre3 d a Q B K₁ K₂ base z o Hc aE aG aP aEp aCd aR0 aR2 aH aI aJ aRo aRT aRF) := by
  intro m m' ht h
  unfold hPre3 at h ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hPre2_hm hH m m' ht h.1.1.1.1.1.1.1.1, heapAt_mono ht h.1.1.1.1.1.1.1.2⟩,
    heapAt_mono ht h.1.1.1.1.1.1.2⟩, heapAt_mono ht h.1.1.1.1.1.2⟩, heapAt_mono ht h.1.1.1.1.2⟩,
    heapAt_mono ht h.1.1.1.2⟩, heapAt_mono ht h.1.1.2⟩, heapAt_mono ht h.1.2⟩, heapAt_mono ht h.2⟩

end Acc3

theorem cI_length (d a Q base : ℕ) : (cI d a Q base).length = hI d a := by
  rw [cI, idword_length]; rfl

theorem cJ_length (d a Q base : ℕ) : (cJ d a Q base).length = hI d a := by
  rw [cJ, idword_length]; rfl

theorem row_length' (fst : Bool) (a d Q B K₁ K₂ base z o i : ℕ) :
    (RecordTerminalWriter.row fst a d Q B K₁ K₂ base z o i).length = wq a K₁ K₂ := row_length _ _ _ _ _ _ _ _ _ _ _

theorem ctop_eq (d a Q B base z : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ) :
    ctop d a Q B base z Ts Ns F A = nPre d a Q base + 1 + (d + 1) * RecordTerminalBatch.cost a Q B := by
  rw [ctop, cn_eq, cLay_length]

theorem cl_len (d a Q B K₁ K₂ base z o : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ) :
    (cl d a Q B K₁ K₂ base z o Ts Ns F A).code.length = 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) ∧
      (cl d a Q B K₁ K₂ base z o Ts Ns F A).out.length = wq a K₁ K₂ := by
  have h := emit_len' (ctop d a Q B base z Ts Ns F A) (wq a K₁ K₂) (cI d a Q base)
    (RecordTerminalWriter.row true a d Q B K₁ K₂ (cn d a Q base Ts Ns F + 1) z o)
    (fun i _ => row_length' _ _ _ _ _ _ _ _ _ _ _)
  rw [cI_length] at h
  exact h

theorem cr_len (d a Q B K₁ K₂ base z o : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ) :
    (cr d a Q B K₁ K₂ base z o Ts Ns F A).code.length = 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) ∧
      (cr d a Q B K₁ K₂ base z o Ts Ns F A).out.length = wq a K₁ K₂ := by
  have h := emit_len' (cn2 d a Q B K₁ K₂ base z o Ts Ns F A) (wq a K₁ K₂) (cJ d a Q base)
    (RecordTerminalWriter.row false a d Q B K₁ K₂ (cn d a Q base Ts Ns F + 1) z o)
    (fun i _ => row_length' _ _ _ _ _ _ _ _ _ _ _)
  rw [cJ_length] at h
  exact h

theorem cn2_eq (d a Q B K₁ K₂ base z o : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ) :
    cn2 d a Q B K₁ K₂ base z o Ts Ns F A = nPre d a Q base + 1 + (d + 1) * RecordTerminalBatch.cost a Q B +
      3 * wq a K₁ K₂ * (2 ^ hI d a - 1) := by
  rw [cn2, ctop_eq, (cl_len _ _ _ _ _ _ _ _ _ _ _ _ _).1]

theorem cm_eq (d a Q B K₁ K₂ base z o : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ) :
    cm d a Q B K₁ K₂ base z o Ts Ns F A = nPre d a Q base + 1 + (d + 1) * RecordTerminalBatch.cost a Q B +
      3 * wq a K₁ K₂ * (2 ^ hI d a - 1) + 3 * wq a K₁ K₂ * (2 ^ hI d a - 1) := by
  rw [cm, cn2_eq, (cr_len _ _ _ _ _ _ _ _ _ _ _ _ _).1]

theorem rowsL_eq (fst : Bool) (d a Q B K₁ K₂ base z o : ℕ) (Ts Ns : List ℕ) (F : ℕ → List ℕ) (k : ℕ)
    (hk : k = hI d a) :
    GateTwin.encRows (RecordTerminalWriter.row fst a d Q B K₁ K₂ (cn d a Q base Ts Ns F + 1) z o) k =
      rowsL fst d a Q B K₁ K₂ base z o := by
  subst hk
  have h3 : 3 * RecordTerminalPayload.width a = RecordTerminalPayload.width a * 3 := Nat.mul_comm _ _
  simp only [GateTwin.encRows, rowsL, row_eq, cn_eq, h3]

/-- The selection tree with every parameter given up to an equation. -/
theorem table_v : ∃ (T : LProg) (C : ℕ), ∀ (b b' w nA : ℕ) (row : ℕ → List ℕ) (as : List ℕ) (aR aZ : ℕ)
    (rl : List ℤ), (∀ i < 2 ^ as.length, (row i).length = w) → b' = b → nA = as.length →
    rl = GateTwin.encRows row as.length →
    IsTwin T 5 (fun xs m => xs = [(b' : ℤ), (w : ℤ), (aR : ℤ), (aZ : ℤ), (nA : ℤ)] ∧ HeapAt m aR rl ∧
        HeapAt m aZ (encL as))
      (fun _ _ => encGtL (RecordTerminalTable.emit b row as).code)
      (fun _ => C * 2 ^ as.length * (as.length + w + 1))
      (fun _ => (b + 3 * w * 2 ^ as.length + 2 ^ as.length + as.length).size + C) := by
  obtain ⟨T, C, hT⟩ := GateTwin.table_twin
  refine ⟨T, C, fun b b' w nA row as aR aZ rl hrow hb hn hr => ?_⟩
  subst hn hr hb
  exact hT _ w row as aR aZ hrow

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis
