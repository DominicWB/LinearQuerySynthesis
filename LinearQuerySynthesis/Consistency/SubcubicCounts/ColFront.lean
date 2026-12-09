import LinearQuerySynthesis.Consistency.SubcubicCounts.ColBlock

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.ColFront` (`mm₅`, `inR2`, `map_run`, `front`). -/
namespace LinearQuerySynthesis.RandomSubcubic.ColumnKinds
open SLC Exec OracleRecords WiredProduct RecordDispatchStage WiredChain ComplexFeedbackInput
open RecordColumn RecordColumn.Arrays ColumnWords ColumnSelect ColumnAdjoint RecordTerminalJobs
set_option synthInstance.maxSize 8192
attribute [-instance] Refined.instEnumPiFin

/-- The memory after the first three stages. -/
def mm₅ (C : Config) (es : ℕ→ℕ) (i : ℕ) (mem : Mem) (b : ℕ) : Mem :=
  run (run (run (run (run mem b (phS C es i b).full) (pos₁ C es i b) (rdT C es i b))
    (pos₂ C es i b) (rdO C es i b)) (pos₃ C es i b) (rdL C es i b)) (pos₄ C es i b) (clG C es i b)

theorem inR2 {M y : ℕ} (h : y<2^M) : InRange (M+2) (y:ℤ) := by
  have h' : (y:ℤ)<2^M := by exact_mod_cast h
  have e : (2:ℤ)^(M+2-1)=2*2^M := by rw [show M+2-1=M+1 by omega,pow_succ]; ring
  have p : (0:ℤ)<2^M := by positivity
  unfold InRange
  rw [e]
  constructor <;> omega

theorem map_run {w : Mem} {k : ℕ} {ws : List ℕ} (h : Below k ws) (gs : List Gt) :
    ws.map (run w k gs)=ws.map w :=
  List.map_congr_left fun j hj => run_lt _ _ _ (h j hj)


/-- **Stages 1–3.** Phase array of the decoded grid point, the three field reads, the clamp. -/
theorem front {C : Config} [NeZero C.Q] {es : ℕ→ℕ} {i : ℕ} (hi : i+1≤C.J)
    (good : 9 ≤ C.zBits ∧ (4:ℝ)^C.K*(30*(1/2:ℝ)^C.zBits) ≤ 1/8)
    (x : WiredChainOracle.State C (i+1)) (hx : RecordRoot.admissible C es (i+1) x)
    (code : List Gt) (b : ℕ) (hb : b=width C es (i+1)+code.length) (mem : Mem)
    (hmem : mem=run (RecordRoot.state C es (i+1) x) (width C es (i+1)) code) :
    let z : LocalRecordWords.Reg C i := Enum.equiv.symm ⟨x.2.2/card C i,FieldRead.regLt hx⟩
    (WF b (phS C es i b).full ∧ (phS C es i b).full.length≤(phS C es i 0).cap) ∧
    (WF (pos₁ C es i b) (rdT C es i b) ∧
      (rdT C es i b).length≤FieldRead.cost (AssembledBit.W C) (FieldRead.Div.target C i)
        (Enum.card (TgtT C i))) ∧
    (WF (pos₂ C es i b) (rdO C es i b) ∧
      (rdO C es i b).length≤FieldRead.cost (AssembledBit.W C) (FieldRead.Div.wct C i) C.Q) ∧
    (WF (pos₃ C es i b) (rdL C es i b) ∧
      (rdL C es i b).length≤FieldRead.cost (AssembledBit.W C) (lDiv C i) (2^C.K₁)) ∧
    (WF (pos₄ C es i b) (clG C es i b) ∧ (clG C es i b).length=(clO C i).size) ∧
    (cZ C es i<b ∧ cO C es i<b ∧ mm₅ C es i mem b (cZ C es i)=0 ∧ mm₅ C es i mem b (cO C es i)=1) ∧
    ArrayAtPins (phS C es i b).phase.W (pos₅ C es i b) C.zBits 1
      (phaseQ (s:=C.drop (i+1)) C.zBits C.K C.prime z.2.1.1.1) (phS C es i b).phase.refs
      (mm₅ C es i mem b) ∧
    (Holds (mm₅ C es i mem b) (flagP C es i b) (selM C i+2)
        (if dim C i≤(Enum.equiv z.1 : ℕ) ∧ (Enum.equiv z.1 : ℕ)<dim C i+C.drop (i+1) then 1 else 0) ∧
      Below (pos₅ C es i b) (flagP C es i b)) ∧
    (Holds (mm₅ C es i mem b) (idxP C es i b) (selM C i+2)
        (((if dim C i≤(Enum.equiv z.1 : ℕ) ∧ (Enum.equiv z.1 : ℕ)<dim C i+C.drop (i+1)
          then (Enum.equiv z.1 : ℕ)-dim C i else 0 : ℕ)):ℤ) ∧
      Below (pos₅ C es i b) (idxP C es i b)) ∧
    (Holds (mm₅ C es i mem b) (pinO C es i b) (selM C i+2) (z.2.1.2.2.2.val:ℤ) ∧
      Below (pos₅ C es i b) (pinO C es i b)) ∧
    (Holds (mm₅ C es i mem b) (pinL C es i b) (selM C i+2) (bitsNat z.2.1.2.2.1.1:ℤ) ∧
      Below (pos₅ C es i b) (pinL C es i b)) ∧
    ((Enum.equiv z.1 : ℕ)<2^selM C i ∧ dim C i+C.drop (i+1)≤2^selM C i ∧ C.Q≤2^selM C i ∧
      2^C.K₁≤2^selM C i) := by
  intro z
  obtain ⟨zz,oo,_,_,_,rv,rb,rr,_⟩ := RecordRoot.request C es (i+1) hi x hx
  have zlo : cZ C es i<width C es (i+1) :=
    (Enum.equiv (RecordRoot.z (dim C (i+1)) (AssembledBit.W C) (es (i+1)))).isLt
  have olo : cO C es i<width C es (i+1) :=
    (Enum.equiv (RecordRoot.o (dim C (i+1)) (AssembledBit.W C) (es (i+1)))).isLt
  have nb : width C es (i+1)≤b := by rw [hb]; exact Nat.le_add_right _ _
  have z0 : mem (cZ C es i)=0 := by rw [hmem,run_lt _ _ _ zlo]; exact zz
  have o1 : mem (cO C es i)=1 := by rw [hmem,run_lt _ _ _ olo]; exact oo
  have regB : Below b (cRegP C es i) := rb.mono nb
  have regH : Holds mem (cRegP C es i) (AssembledBit.W C) (x.2.2:ℤ) := by
    rw [hmem]; exact rv.run rb code
  have hU : 0<AssembledBit.W C := by unfold AssembledBit.W SignedDivision.width; omega
  have valid : x.2.2/card C i<WiredPhaseAddressIndex.count C i :=
    (Nat.div_lt_iff_lt_mul (AssembledBit.card_pos C i)).mpr hx.2
  -- 1. phase array
  obtain ⟨wS,cS,arr⟩ := ZPhase.record_phase C good x.2.2 valid mem z0 (zlo.trans_le nb) hU regH regB rr
  rw [ZPhase.point_local] at arr
  -- 2. reads
  have H1 := regH.run regB (phS C es i b).full
  have B1 : Below (pos₁ C es i b) (cRegP C es i) := regB.mono (Nat.le_add_right _ _)
  obtain ⟨wT,cT,bT,vT⟩ := FieldRead.spec (FieldRead.Div.target C i) (Enum.card (TgtT C i))
    (selM C i+2) _ _ hU rr H1 B1 (FieldRead.Div.target_pos C i)
    (FieldRead.card_pos_of (Sum.inl (Sum.inl ⟨0,dimR_pos C.drop C.positive i⟩) : TgtT C i))
  have eT : (Enum.equiv z.1 : ℕ)=x.2.2/FieldRead.Div.target C i%Enum.card (TgtT C i) :=
    FieldRead.Reg.target (FieldRead.regLt hx)
  rw [← eT] at vT
  have H2 := H1.run B1 (rdT C es i b)
  have B2 : Below (pos₂ C es i b) (cRegP C es i) := B1.mono (Nat.le_add_right _ _)
  obtain ⟨wO,cO',bO,vO⟩ := FieldRead.spec (FieldRead.Div.wct C i) C.Q (selM C i+2) _ _ hU rr H2 B2
    (FieldRead.Div.wct_pos C i) (NeZero.pos C.Q)
  have eO : z.2.1.2.2.2.val=x.2.2/FieldRead.Div.wct C i%C.Q :=
    (FieldRead.Reg.wctScr (FieldRead.regLt hx)).scrOffset.val
  rw [← eO] at vO
  have H3 := H2.run B2 (rdO C es i b)
  have B3 : Below (pos₃ C es i b) (cRegP C es i) := B2.mono (Nat.le_add_right _ _)
  have lpos : 0<lDiv C i := Nat.mul_pos (Nat.mul_pos (FieldRead.Div.wct_pos C i) (NeZero.pos C.Q))
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  obtain ⟨wL,cL,bL,vL⟩ := FieldRead.spec (lDiv C i) (2^C.K₁) (selM C i+2) _ _ hU rr H3 B3 lpos
    (Nat.two_pow_pos _)
  have eL : bitsNat z.2.1.2.2.1.1=x.2.2/lDiv C i%2^C.K₁ :=
    (FieldRead.Reg.wctScr (FieldRead.regLt hx)).scrLabel.bitsVal
  rw [← eL] at vL
  -- 3. clamp
  have bnd : Enum.card (TgtT C i)+C.Q+2^C.K₁<2^selM C i := Nat.lt_size_self _
  have ce : Enum.card (TgtT C i)=dim C i+C.drop (i+1)+C.L := rfl
  have uL : (Enum.equiv z.1 : ℕ)<Enum.card (TgtT C i) := (Enum.equiv z.1).isLt
  have p23 : pos₂ C es i b≤pos₃ C es i b := Nat.le_add_right _ _
  have p34 : pos₃ C es i b≤pos₄ C es i b := Nat.le_add_right _ _
  have m4T := (vT.run bT (rdO C es i b)).run (bT.mono p23) (rdL C es i b)
  obtain ⟨cw,cl,f1,fb,r2,rb2⟩ := clamp (dim C i) (C.drop (i+1)) (selM C i) (pos₄ C es i b) _
    (pinT C es i b) (by omega) (by omega) m4T (bT.mono (p23.trans p34))
  have keepLow (j : ℕ) (hj : j<b) : mm₅ C es i mem b j=mem j := by
    have h1 : j<pos₁ C es i b := by unfold pos₁; omega
    have h2 : j<pos₂ C es i b := by unfold pos₂; omega
    have h3 : j<pos₃ C es i b := by unfold pos₃; omega
    have h4 : j<pos₄ C es i b := by unfold pos₄; omega
    unfold mm₅
    rw [run_lt _ _ _ h4,run_lt _ _ _ h3,run_lt _ _ _ h2,run_lt _ _ _ h1,run_lt _ _ _ hj]
  refine ⟨⟨wS,cS.trans_eq (cap_eq C es i b)⟩,⟨wT,cT⟩,⟨wO,cO'⟩,⟨wL,cL⟩,⟨cw,cl⟩,
    ⟨zlo.trans_le nb,olo.trans_le nb,(keepLow _ (zlo.trans_le nb)).trans z0,
      (keepLow _ (olo.trans_le nb)).trans o1⟩,
    (((arr.persist (rdT C es i b)).persist (rdO C es i b)).persist (rdL C es i b)).persist
      (clG C es i b),⟨f1,fb⟩,⟨r2,rb2⟩,
    ⟨(vO.run bO (rdL C es i b)).run (bO.mono p34) (clG C es i b),bO.mono (p34.trans (Nat.le_add_right _ _))⟩,
    ⟨vL.run bL (clG C es i b),bL.mono (Nat.le_add_right _ _)⟩,?_⟩
  refine ⟨by omega,by omega,by omega,by omega⟩

end LinearQuerySynthesis.RandomSubcubic.ColumnKinds
