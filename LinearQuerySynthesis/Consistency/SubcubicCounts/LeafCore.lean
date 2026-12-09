import LinearQuerySynthesis.Consistency.SubcubicCounts.LeafPrefix

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.LeafCore` (`b01`, `b12`, `b23`, `b34`, `b45`, `b56`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordTerminalLeaf
open SLC Exec TermS WiredProduct WiredChain OracleRecords ComplexFeedbackInput RecordRoot
attribute [local instance 2000] Enum.instPi
attribute [local irreducible] tagP
set_option synthInstance.maxSize 8192

section Mem
variable (C : Config) (es : ℕ → ℕ) (x : WiredChainOracle.State C 0) {i : ℕ}

theorem b01 : base₀ C es≤base₁ C es := Nat.le_add_right _ _
theorem b12 : base₁ C es≤base₂ C es := Nat.le_add_right _ _
theorem b23 : base₂ C es≤base₃ C es := Nat.le_add_right _ _
theorem b34 : base₃ C es≤base₄ C es := Nat.le_add_right _ _
theorem b45 : base₄ C es≤base₅ C es := Nat.le_add_right _ _
theorem b56 : base₅ C es≤base₆ C es := Nat.le_add_right _ _
theorem b67 : base₆ C es≤base₇ C es := Nat.le_add_right _ _
theorem b78 : base₇ C es≤base₈ C es := Nat.le_add_right _ _

/-- Every stage leaves the cells below its base untouched. -/
theorem m₇_of₂ (h : i<base₂ C es) : m₇ C es x i=m₂ C es x i := by
  have h3 := h.trans_le (b23 C es); have h4 := h3.trans_le (b34 C es)
  have h5 := h4.trans_le (b45 C es); have h6 := h5.trans_le (b56 C es)
  change run (m₆ C es x) (base₆ C es) (sel C es).code i=_
  rw [run_lt _ _ _ h6]
  change run (m₅ C es x) (base₅ C es) (nG C es) i=_
  rw [run_lt _ _ _ h5]
  change run (m₄ C es x) (base₄ C es) (tG C es) i=_
  rw [run_lt _ _ _ h4]
  change run (m₃ C es x) (base₃ C es) (jG C es) i=_
  rw [run_lt _ _ _ h3]
  exact run_lt _ _ _ h

theorem m₇_of₃ (h : i<base₃ C es) : m₇ C es x i=m₃ C es x i := by
  have h4 := h.trans_le (b34 C es)
  have h5 := h4.trans_le (b45 C es); have h6 := h5.trans_le (b56 C es)
  change run (m₆ C es x) (base₆ C es) (sel C es).code i=_
  rw [run_lt _ _ _ h6]
  change run (m₅ C es x) (base₅ C es) (nG C es) i=_
  rw [run_lt _ _ _ h5]
  change run (m₄ C es x) (base₄ C es) (tG C es) i=_
  rw [run_lt _ _ _ h4]
  exact run_lt _ _ _ h

theorem m₂_of₀ (h : i<base₀ C es) : m₂ C es x i=m₀ C es x i := by
  have h1 := h.trans_le (b01 C es)
  change run (m₁ C es x) (base₁ C es) (t1G C es) i=_
  rw [run_lt _ _ _ h1]
  exact run_lt _ _ _ h

theorem m₇_of₀ (h : i<base₀ C es) : m₇ C es x i=m₀ C es x i := by
  rw [m₇_of₂ C es x (h.trans_le ((b01 C es).trans (b12 C es))),m₂_of₀ C es x h]

theorem m₆_of₀ (h : i<base₀ C es) : m₆ C es x i=m₀ C es x i := by
  rw [←pre_run C es x]
  exact run_lt _ _ _ h

theorem m₈_of₁ (h : i<base₁ C es) : m₈ C es x i=m₁ C es x i := by
  have h2 := h.trans_le (b12 C es)
  have h7 := h2.trans_le ((b23 C es).trans ((b34 C es).trans ((b45 C es).trans ((b56 C es).trans (b67 C es)))))
  change run (m₇ C es x) (base₇ C es) (stack C es).code i=_
  rw [run_lt _ _ _ h7,m₇_of₂ C es x h2]
  exact run_lt _ _ _ h

end Mem

section Core
variable (C : Config) [NeZero C.Q] (es : ℕ → ℕ)

/-- The canonical admissible state: zero array, the first level-0 tag, register zero. -/
def demo : WiredChainOracle.State C 0 := (QArr.ofMat 0,recordTag C 0 0,0)

theorem demo_adm : admissible C es 0 (demo C) := by
  refine ⟨?_,AssembledBit.card_pos C 0⟩
  show StageWidths.Fits (es 0) 2 (QArr.ofMat 0).get
  rw [QArr.get_ofMat]
  exact fun _ _ => ⟨DenC.zero _,by simp [QC.toC_zero]⟩

omit [NeZero C.Q] in
theorem demo_fits : fits (demo C).1=true := by
  apply decide_eq_true
  intro i j
  show |((QArr.ofMat 0).get i j).re|≤2 ∧ |((QArr.ofMat 0).get i j).im|≤2
  rw [QArr.get_ofMat]
  simp

theorem sel_facts (x : WiredChainOracle.State C 0) (hx : admissible C es 0 x) :
    CircuitOK (base₆ C es) (2*dim C 0*(es 0+4)) (sel C es) ∧
    (sel C es).code.length=3*(2*dim C 0*(es 0+4))*(2^colBits C-1) ∧
    ∀ t<2*dim C 0,Holds (m₇ C es x) (cols C es t) (es 0+4)
        (RecordTerminalColumn.value x.1 (es 0) (x.2.2/colD C) t) ∧
      Below (base₇ C es) (cols C es t) ∧
      InRange (es 0+4) (RecordTerminalColumn.value x.1 (es 0) (x.2.2/colD C) t) := by
  obtain ⟨z0,_,zlt,_,_,_,_,_,_,_,A⟩ := state_facts C es x hx
  have A6 : ArrayAtPins (es 0+4) (base₆ C es) (es 0) 2 x.1 (mat C es) (m₆ C es x) := by
    have h := A.persist (pre C es)
    rw [pre_len,pre_run] at h
    exact h
  have b06 : base₀ C es≤base₆ C es := by rw [←pre_len C es];exact Nat.le_add_right _ _
  obtain ⟨_,_,jB,jl,jn⟩ := stage₄ C es x hx
  have jB6 : Below (base₆ C es) (jP C es) := jB.mono ((b45 C es).trans (b56 C es))
  have jn6 : numW (m₆ C es x) (jP C es)=x.2.2/colD C := by
    have e : numW (m₆ C es x) (jP C es)=numW (m₄ C es x) (jP C es) :=
      (numW_run _ _ (jB.mono (b45 C es))).trans (numW_run _ _ jB)
    rw [e,jn]
  have z6 : m₆ C es x (zP C es)=0 := by rw [m₆_of₀ C es x zlt];exact z0
  obtain ⟨ok,len,vals⟩ := RecordTerminalColumn.read (m₆ C es x) x.1 (mat C es) (jP C es) A6
    (zlt.trans_le b06) z6 jB6 jn6
  rw [jl] at len
  exact ⟨ok,len,vals⟩

/-- The column masses and phase indices of the dense terminal word. -/
def msOf (x : WiredChainOracle.State C 0) : Fin C.d₀ → ℚ :=
  fun i => if h:x.2.2/colD C<C.d₀ then QC.normSq (x.1.get i ⟨x.2.2/colD C,h⟩)/4 else 0

def phOf (x : WiredChainOracle.State C 0) : Fin C.d₀ → ℕ :=
  fun i => if h:x.2.2/colD C<C.d₀ then angleIdx C.prec C.Bbits (x.1.get i ⟨x.2.2/colD C,h⟩) else 0

omit [NeZero C.Q] in
theorem scr_card : Enum.card (Scr C.K₁ C.K₂ C.Q)=2^C.K₁*(2^C.K₂*2^C.K₁)*C.Q := rfl

omit [NeZero C.Q] in
theorem dense_form (x : WiredChainOracle.State C 0) (hx : admissible C es 0 x) (hf : fits x.1=true) :
    WiredTerminal.numeric x.1 x.2.1 x.2.2=
      if x.2.1=recordTag C 0 0 then
        WiredTerminal.first C.K₁ C.K₂ C.Q (2^C.Bbits) (msOf C x) (phOf C x) (x.2.2%C.Q)
      else if x.2.1=recordTag C 0 1 then
        WiredTerminal.second C.K₁ C.K₂ C.Q (2^C.Bbits) (msOf C x) (phOf C x) (x.2.2/labD C%2^C.K₁)
      else 0 := by
  have hv : x.2.2<Enum.card (TReg C.d₀ C.L C.K₁ C.K₂ C.Q) := hx.2
  have e1 : x.2.2%Enum.card (Scr C.K₁ C.K₂ C.Q)%C.Q=x.2.2%C.Q :=
    Nat.mod_mod_of_dvd _ ⟨2^C.K₁*(2^C.K₂*2^C.K₁),by rw [scr_card];ring⟩
  have e2 : x.2.2%Enum.card (Scr C.K₁ C.K₂ C.Q)/C.Q/(2^C.K₂*2^C.K₁)=x.2.2/labD C%2^C.K₁ := by
    rw [Nat.div_div_eq_div_mul,scr_card,
      show 2^C.K₁*(2^C.K₂*2^C.K₁)*C.Q=labD C*2^C.K₁ by unfold labD;ring,
      show C.Q*(2^C.K₂*2^C.K₁)=labD C from rfl]
    exact Nat.mod_mul_right_div_self _ _ _
  simp only [WiredTerminal.numeric,hf,ite_true,WiredTerminal.dense,hv,e1,e2]
  rfl


/-- The selected column, as the stack's signed coordinate words. -/
abbrev colV (x : WiredChainOracle.State C 0) : ℕ → ℤ := RecordTerminalColumn.value x.1 (es 0) (x.2.2/colD C)

theorem col_entry (x : WiredChainOracle.State C 0) (hx : admissible C es 0 x) (i : Fin C.d₀) :
    RecordTerminalJobs.Z (colV C es x) (es 0) i.val=
      if h:x.2.2/colD C<C.d₀ then x.1.get i ⟨x.2.2/colD C,h⟩ else 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,A⟩ := state_facts C es x hx
  exact RecordTerminalColumn.gaussian (N:=x.2.2/colD C) (m₀ C es x) x.1 (mat C es) A i

theorem mass_col (x : WiredChainOracle.State C 0) (hx : admissible C es 0 x) :
    (prm C es).mass (colV C es x)=msOf C x := by
  funext i
  change WiredTerminalFloor.mass (colV C es x) (es 0) i.val=msOf C x i
  rw [WiredTerminalFloor.mass_eq]
  change QC.normSq (RecordTerminalJobs.Z (colV C es x) (es 0) i.val)/4=_
  rw [col_entry C es x hx i]
  unfold msOf
  split_ifs
  · rfl
  · exact normSq_zero

theorem phase_col (hb : 1≤C.Bbits) (x : WiredChainOracle.State C 0) (hx : admissible C es 0 x) :
    (prm C es).phase (colV C es x)=phOf C x := by
  funext i
  change angleIdx C.prec C.Bbits (RecordTerminalJobs.Z (colV C es x) (es 0) i.val)=phOf C x i
  rw [col_entry C es x hx i]
  unfold phOf
  split_ifs
  · rfl
  · exact RecordTerminalColumn.zero_angle _ _ hb

theorem mass_bounds (x : WiredChainOracle.State C 0) (hx : admissible C es 0 x) (hf : fits x.1=true) :
    ∀ k≤C.d₀,cumF C.Q ((prm C es).mass (colV C es x)) k≤2^fexp C := by
  intro k hk
  rw [mass_col C es x hx]
  have F := of_decide_eq_true hf
  have pos : ∀ i,0≤msOf C x i := by
    intro i
    unfold msOf
    split_ifs
    · unfold QC.normSq
      exact div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by norm_num)
    · exact le_refl 0
  have two : ∀ i,msOf C x i≤2 := by
    intro i
    unfold msOf
    split_ifs with h
    · exact small_mass _ (F i ⟨x.2.2/colD C,h⟩).1 (F i ⟨x.2.2/colD C,h⟩).2
    · norm_num
  exact (WiredTerminalBounds.floor_le C.Q (msOf C x) pos two k hk).trans (fexp_facts C).2.2.2.2.1

/-- The tag code the stack expects: 1 for the first-slot tag, 2 for the second, 0 otherwise. -/
def tagN (x : WiredChainOracle.State C 0) : ℕ :=
  if x.2.1=recordTag C 0 0 then 1 else if x.2.1=recordTag C 0 1 then 2 else 0

theorem stack_spec (hp : 7≤C.prec) (hb : 1≤C.Bbits) (x : WiredChainOracle.State C 0)
    (hx : admissible C es 0 x) (hf : fits x.1=true) :
    CircuitOK (base₇ C es) (C.K₁+C.K₂) (stack C es) ∧
    (stack C es).code.length≤(prm C es).cap+RecordTerminalPort.bound C.d₀ (fexp C) C.K₁ C.K₂ ∧
    evaluate (base₇ C es) (stack C es) (m₇ C es x)=List.ofFn (WiredTerminal.numeric x.1 x.2.1 x.2.2) := by
  obtain ⟨z0,o1,zlt,olt,_,_,_,_,_,_,_⟩ := state_facts C es x hx
  obtain ⟨_,_,q1lt,q1v⟩ := stage₂ C es x hx
  obtain ⟨_,_,q2lt,q2v⟩ := stage₃ C es x hx
  obtain ⟨_,_,tB,tH⟩ := stage₅ C es x hx
  obtain ⟨_,_,nB,nH⟩ := stage₆ C es x hx
  obtain ⟨_,_,V⟩ := sel_facts C es x hx
  obtain ⟨F0,F1,F2,F3,_,F5,F6,F7,F8⟩ := fexp_facts C
  have b37 : base₃ C es≤base₇ C es :=
    (b34 C es).trans ((b45 C es).trans ((b56 C es).trans (b67 C es)))
  have b27 : base₂ C es≤base₇ C es := (b23 C es).trans b37
  have b07 : base₀ C es≤base₇ C es := (b01 C es).trans ((b12 C es).trans b27)
  have wf1 : floorW C es-1=fexp C+(es 0+3)+(es 0+3)+3 := by unfold floorW;omega
  have tH7 : Holds (m₇ C es x) (tP C es) (idxW C) ((x.2.2%C.Q:ℕ):ℤ) :=
    (tH.run tB (nG C es)).run (tB.mono (b56 C es)) (sel C es).code
  have nH7 : Holds (m₇ C es x) (nP C es) (idxW C) ((x.2.2/labD C%2^C.K₁:ℕ):ℤ) :=
    nH.run nB (sel C es).code
  have hv : ∀ i<2*C.d₀,(colV C es x i).natAbs≤2^(es 0+3) := by
    intro i hi
    have h := natAbs_le (V i hi).2.2
    rwa [show es 0+4-1=es 0+3 by omega] at h
  have hc : (C.Q+1)*((C.d₀+1)*(2^(es 0+3)*2^(es 0+3)+2^(es 0+3)*2^(es 0+3)))<
      2^(floorW C es-1) := by
    rw [wf1,show (C.Q+1)*((C.d₀+1)*(2^(es 0+3)*2^(es 0+3)+2^(es 0+3)*2^(es 0+3)))=
        2*(C.d₀+1)*(C.Q+1)*(2^(es 0+3)*2^(es 0+3)) by ring,
      show 2^(fexp C+(es 0+3)+(es 0+3)+3)=2^fexp C*(2^(es 0+3)*2^(es 0+3))*8 by ring]
    have p : 0<2^fexp C*(2^(es 0+3)*2^(es 0+3)) := by positivity
    have q := Nat.mul_le_mul_right (2^(es 0+3)*2^(es 0+3)) F5
    omega
  have K := RecordTerminalStack.complete (prm C es) (a:=fexp C) (U:=es 0+4) (K₁:=C.K₁) (K₂:=C.K₂)
    (base:=base₇ C es) (z:=zP C es) (o:=oP C es) (q₁:=q₁ C es) (q₂:=q₂ C es) (t:=x.2.2%C.Q)
    (N:=x.2.2/labD C%2^C.K₁) (tag:=tagN C x) (m₇ C es x) (cols C es) (tP C es) (nP C es) (colV C es x)
    (by omega) V (by show 0<floorW C es;unfold floorW;omega) hp hb hv
    (Nat.pow_lt_pow_right (by norm_num) (by show es 0+3<floorW C es-1;rw [wf1];omega))
    ((Nat.lt_succ_self _).trans_le (F1.trans (Nat.pow_le_pow_right (by norm_num)
      (by show fexp C≤floorW C es-1;rw [wf1];omega))))
    hc (mass_bounds C es x hx hf)
    (Nat.pow_lt_pow_right (by norm_num) (by show fexp C<floorW C es-1;rw [wf1];omega))
    ⟨tH7,tB.mono ((b56 C es).trans (b67 C es))⟩ ⟨nH7,nB.mono (b67 C es)⟩
    F0 F1 F2 (by unfold RecordTerminalPayload.width;omega)
    (by unfold RecordTerminalRead.Idx.W RecordTerminalIndex.width;omega)
    (by show Nat.clog 2 (C.d₀+1)≤(fexp C+2)*40+2;omega)
    (((Nat.mod_lt _ (NeZero.pos C.Q)).le.trans (Nat.le_succ _)).trans F1)
    ((Nat.mod_lt _ (by positivity)).le.trans F6) F3
    (zlt.trans_le b07) (olt.trans_le b07) (by rw [m₇_of₀ C es x zlt];exact z0)
    (by rw [m₇_of₀ C es x olt];exact o1) (q1lt.trans_le b27) (q2lt.trans_le b37) ?fok ?gok
  case fok =>
    rw [m₇_of₂ C es x q1lt,q1v]
    unfold tagN
    split_ifs with a b
    · exact ⟨fun _ => rfl,fun _ => a⟩
    · exact ⟨fun h => absurd h a,fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h a,fun h => absurd h (by decide)⟩
  case gok =>
    rw [m₇_of₃ C es x q2lt,q2v]
    unfold tagN
    split_ifs with a b
    · exact ⟨fun h => absurd (a.symm.trans h) (tags_ne C),fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => rfl,fun _ => b⟩
    · exact ⟨fun h => absurd h b,fun h => absurd h (by decide)⟩
  obtain ⟨ok,len,ev⟩ := K
  refine ⟨ok,len,?_⟩
  rw [stack,ev,mass_col C es x hx,phase_col C es hb x hx,dense_form C es x hx hf]
  by_cases a : x.2.1=recordTag C 0 0
  · simp only [tagN,a,↓reduceIte]
    rfl
  · by_cases b : x.2.1=recordTag C 0 1
    · simp only [tagN,b,↓reduceIte]
      rfl
    · simp only [tagN,a,b,↓reduceIte]
      rfl

end Core
end LinearQuerySynthesis.RandomSubcubic.RecordTerminalLeaf
