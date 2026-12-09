import LinearQuerySynthesis.Consistency.SubcubicCounts.LeafDefs

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.LeafPrefix` (`state_facts`, `W_pos`, `stage₁`, `tagP_length`, `stage₂`, `stage₃`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordTerminalLeaf
open SLC Exec TermS WiredProduct WiredChain OracleRecords ComplexFeedbackInput RecordRoot
attribute [local instance 2000] Enum.instPi
set_option synthInstance.maxSize 8192

section
variable (C : Config) [NeZero C.Q] (es : ℕ → ℕ)

theorem state_facts (x : WiredChainOracle.State C 0) (hx : admissible C es 0 x) :
    m₀ C es x (zP C es)=0 ∧ m₀ C es x (oP C es)=1 ∧ zP C es<base₀ C es ∧ oP C es<base₀ C es ∧
    Holds (m₀ C es x) (tagP C es) (AssembledBit.W C) (tagNat x.2.1:ℤ) ∧
    Below (base₀ C es) (tagP C es) ∧ InRange (AssembledBit.W C) (tagNat x.2.1:ℤ) ∧
    Holds (m₀ C es x) (regP C es) (AssembledBit.W C) (x.2.2:ℤ) ∧ Below (base₀ C es) (regP C es) ∧
    InRange (AssembledBit.W C) (x.2.2:ℤ) ∧
    ArrayAtPins (es 0+4) (base₀ C es) (es 0) 2 x.1 (mat C es) (m₀ C es x) := by
  obtain ⟨z0,o1,tH,tB,tR,rH,rB,rR,A⟩ := request C es 0 (Nat.zero_le _) x hx
  exact ⟨z0,o1,(Enum.equiv (z (dim C 0) (AssembledBit.W C) (es 0))).isLt,
    (Enum.equiv (o (dim C 0) (AssembledBit.W C) (es 0))).isLt,tH,tB,tR,rH,rB,rR,A⟩

omit [NeZero C.Q] in
theorem W_pos : 0<AssembledBit.W C := by unfold AssembledBit.W SignedDivision.width;omega

theorem stage₁ (x : WiredChainOracle.State C 0) (hx : admissible C es 0 x) :
    WF (base₀ C es) (capG C es) ∧ flagP C es<base₁ C es ∧
    (capG C es).length≤WiredArrayCap.N C.d₀*WiredArrayCap.dimW (es 0+4) (es 0)+3+
      6*(WiredArrayCap.dimW (es 0+4) (es 0))^2*(12*WiredArrayCap.N C.d₀+1) ∧
    m₁ C es x (flagP C es)=if fits x.1 then 1 else 0 :=
  WiredArrayCap.physical x.1 (mat C es) (m₀ C es x) (state_facts C es x hx).2.2.2.2.2.2.2.2.2.2

omit [NeZero C.Q] in
theorem tagP_length : (tagP C es).length=AssembledBit.W C := by
  simp [tagP,RecordRoot.word,WiredScreen.wordPins]

-- Without this, closing a goal about `RecordDispatchTags.test _ (tagP C es) _` makes `whnf` unfold
-- the pin list through `AssembledBit.W` and time out.
attribute [local irreducible] tagP

theorem stage₂ (x : WiredChainOracle.State C 0) (hx : admissible C es 0 x) :
    WF (base₁ C es) (t1G C es) ∧ (t1G C es).length=2*AssembledBit.W C+1 ∧ q₁ C es<base₂ C es ∧
    (m₂ C es x (q₁ C es)=1 ↔ x.2.1=recordTag C 0 0) := by
  obtain ⟨_,_,_,_,tH,tB,tR,_⟩ := state_facts C es x hx
  have b : base₀ C es≤base₁ C es := Nat.le_add_right _ _
  obtain ⟨w,v⟩ := RecordDispatchTags.compare (m₁ C es x) (base₁ C es) (tagP C es) (tag₁ C) (tB.mono b)
  have l : (t1G C es).length=2*AssembledBit.W C+1 := by
    rw [t1G,RecordDispatchTags.length,tagP_length]
  have n : numW (m₁ C es x) (tagP C es)=numW (m₀ C es x) (tagP C es) := numW_run _ _ tB
  refine ⟨w,l,by unfold q₁ base₂;rw [l];omega,?_⟩
  change run (m₁ C es x) (base₁ C es) (t1G C es) (base₁ C es+(t1G C es).length-1)=1 ↔ _
  rw [t1G,v,n]
  exact tag_test C tH tR (recordTag C 0 0)

theorem stage₃ (x : WiredChainOracle.State C 0) (hx : admissible C es 0 x) :
    WF (base₂ C es) (t2G C es) ∧ (t2G C es).length=2*AssembledBit.W C+1 ∧ q₂ C es<base₃ C es ∧
    (m₃ C es x (q₂ C es)=1 ↔ x.2.1=recordTag C 0 1) := by
  obtain ⟨_,_,_,_,tH,tB,tR,_⟩ := state_facts C es x hx
  have b : base₀ C es≤base₂ C es := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  obtain ⟨w,v⟩ := RecordDispatchTags.compare (m₂ C es x) (base₂ C es) (tagP C es) (tag₂ C) (tB.mono b)
  have l : (t2G C es).length=2*AssembledBit.W C+1 := by
    rw [t2G,RecordDispatchTags.length,tagP_length]
  have n : numW (m₂ C es x) (tagP C es)=numW (m₀ C es x) (tagP C es) :=
    (numW_run _ _ (tB.mono (Nat.le_add_right _ _))).trans (numW_run _ _ tB)
  refine ⟨w,l,by unfold q₂ base₃;rw [l];omega,?_⟩
  change run (m₂ C es x) (base₂ C es) (t2G C es) (base₂ C es+(t2G C es).length-1)=1 ↔ _
  rw [t2G,v,n]
  exact tag_test C tH tR (recordTag C 0 1)

omit [NeZero C.Q] in
theorem b03 : base₀ C es≤base₃ C es := by unfold base₃ base₂ base₁;omega

theorem reg₃ (x : WiredChainOracle.State C 0) (hx : admissible C es 0 x) :
    Holds (m₃ C es x) (regP C es) (AssembledBit.W C) (x.2.2:ℤ) := by
  obtain ⟨_,_,_,_,_,_,_,rH,rB,_⟩ := state_facts C es x hx
  have b1 : base₀ C es≤base₁ C es := Nat.le_add_right _ _
  have b2 : base₀ C es≤base₂ C es := b1.trans (Nat.le_add_right _ _)
  exact ((rH.run rB _).run (rB.mono b1) _).run (rB.mono b2) _

theorem stage₄ (x : WiredChainOracle.State C 0) (hx : admissible C es 0 x) :
    WF (base₃ C es) (jG C es) ∧
    (jG C es).length≤FieldRead.cost (AssembledBit.W C) (colD C) (C.d₀+C.L) ∧
    Below (base₄ C es) (jP C es) ∧ (jP C es).length=colBits C ∧
    numW (m₄ C es x) (jP C es)=x.2.2/colD C := by
  obtain ⟨_,_,_,_,_,_,_,_,rB,rR,_⟩ := state_facts C es x hx
  obtain ⟨w,l,b,h⟩ := FieldRead.spec (colD C) (C.d₀+C.L) (colBits C) (m₃ C es x) (regP C es)
    (W_pos C) rR (reg₃ C es x hx) (rB.mono (b03 C es)) (colD_pos C) (by have := C.positive;omega)
  have jlt : x.2.2/colD C<C.d₀+C.L := (Nat.div_lt_iff_lt_mul (colD_pos C)).mpr hx.2
  have jm : x.2.2/colD C%(C.d₀+C.L)=x.2.2/colD C := Nat.mod_eq_of_lt jlt
  have jb : x.2.2/colD C%(C.d₀+C.L)<2^colBits C := by
    rw [jm];exact jlt.trans_le (Nat.le_pow_clog (by decide) _)
  refine ⟨w,l,b,h.1,?_⟩
  rw [←jm]
  exact numW_of_lt h jb

theorem reg₄ (x : WiredChainOracle.State C 0) (hx : admissible C es 0 x) :
    Holds (m₄ C es x) (regP C es) (AssembledBit.W C) (x.2.2:ℤ) := by
  obtain ⟨_,_,_,_,_,_,_,_,rB,_⟩ := state_facts C es x hx
  exact (reg₃ C es x hx).run (rB.mono (b03 C es)) _

theorem stage₅ (x : WiredChainOracle.State C 0) (hx : admissible C es 0 x) :
    WF (base₄ C es) (tG C es) ∧ (tG C es).length≤FieldRead.cost (AssembledBit.W C) 1 C.Q ∧
    Below (base₅ C es) (tP C es) ∧ Holds (m₅ C es x) (tP C es) (idxW C) ((x.2.2%C.Q:ℕ):ℤ) := by
  obtain ⟨_,_,_,_,_,_,_,_,rB,rR,_⟩ := state_facts C es x hx
  have b : base₀ C es≤base₄ C es := (b03 C es).trans (Nat.le_add_right _ _)
  obtain ⟨w,l,bb,h⟩ := FieldRead.spec 1 C.Q (idxW C) (m₄ C es x) (regP C es)
    (W_pos C) rR (reg₄ C es x hx) (rB.mono b) (by decide) (NeZero.pos C.Q)
  rw [Nat.div_one] at h
  exact ⟨w,l,bb,h⟩

theorem stage₆ (x : WiredChainOracle.State C 0) (hx : admissible C es 0 x) :
    WF (base₅ C es) (nG C es) ∧
    (nG C es).length≤FieldRead.cost (AssembledBit.W C) (labD C) (2^C.K₁) ∧
    Below (base₆ C es) (nP C es) ∧
    Holds (m₆ C es x) (nP C es) (idxW C) ((x.2.2/labD C%2^C.K₁:ℕ):ℤ) := by
  obtain ⟨_,_,_,_,_,_,_,_,rB,rR,_⟩ := state_facts C es x hx
  have b4 : base₀ C es≤base₄ C es := (b03 C es).trans (Nat.le_add_right _ _)
  have b : base₀ C es≤base₅ C es := b4.trans (Nat.le_add_right _ _)
  exact FieldRead.spec (labD C) (2^C.K₁) (idxW C) (m₅ C es x) (regP C es)
    (W_pos C) rR ((reg₄ C es x hx).run (rB.mono b4) _) (rB.mono b) (labD_pos C) (by positivity)

omit [NeZero C.Q] in
theorem pre_run (x : WiredChainOracle.State C 0) :
    run (m₀ C es x) (base₀ C es) (pre C es)=m₆ C es x := by
  rw [pre,run_append,run_append,run_append,run_append,run_append]
  rfl

omit [NeZero C.Q] in
theorem pre_len : base₀ C es+(pre C es).length=base₆ C es := by
  simp only [pre,List.length_append]
  unfold base₆ base₅ base₄ base₃ base₂ base₁
  omega

end
end LinearQuerySynthesis.RandomSubcubic.RecordTerminalLeaf
