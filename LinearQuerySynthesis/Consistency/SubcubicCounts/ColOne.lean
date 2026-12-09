import LinearQuerySynthesis.Consistency.SubcubicCounts.ColFront

/-!
For every admissible state of level `i+1`, after arbitrary earlier gates `code`, with live array
pins `a` of an array `A` at the block start: the block `colGates` is well formed, has at most
`colCost` gates, and its four output registers `out₀`, `out₁`, `out₄`, `out₅` carry the record
words of kinds 0, 1, 4, 5 of `LocalRecordWords.recWordC C (pre A) π`, for the decoded register.
-/
namespace LinearQuerySynthesis.RandomSubcubic.ColumnKinds
open SLC Exec OracleRecords WiredProduct RecordDispatchStage WiredChain ComplexFeedbackInput
open RecordColumn RecordColumn.Arrays ColumnWords ColumnSelect ColumnAdjoint RecordTerminalJobs
set_option synthInstance.maxSize 8192
attribute [-instance] Refined.instEnumPiFin

section Mems
variable (C : Config) (es : ℕ→ℕ) (i : ℕ) (π : Equiv.Perm (Split C i)) (ea va wa : ℕ)
  (a : ArrayPins (dim C (i+1))) (kb : ℕ → List Gt)

def mm₆ (mem : Mem) (b : ℕ) : Mem :=
  run (mm₅ C es i mem b) (pos₅ C es i b) (pl₀ C es i π ea va a b).code
def mm₇ (mem : Mem) (b : ℕ) : Mem :=
  run (mm₆ C es i π ea va a mem b) (pos₆ C es i π ea va a b) (adjG C es i π ea va wa a b)
def mm₈ (mem : Mem) (b : ℕ) : Mem :=
  run (mm₇ C es i π ea va wa a mem b) (pos₇ C es i π ea va wa a b) (kb (pos₇ C es i π ea va wa a b))
end Mems

/-! The routed blocks of the working matrix and of its adjoint, entrywise. -/
section Routes
variable {C : Config} (i : ℕ) (π : Equiv.Perm (Split C i)) (ea : ℕ) (A : ArrayAt C (i+1))

theorem rD₀ : (permRowsQ π (OracleRecords.pre (C:=C) (i:=i) A)).toBlocks₂₂=(rt₀ C i π ea).D A :=
  Matrix.ext fun _ _ => rfl
theorem rC₀ : (permRowsQ π (OracleRecords.pre (C:=C) (i:=i) A)).toBlocks₂₁=
    A.get.submatrix (rt₀ C i π ea).rr (rt₀ C i π ea).cr :=
  Matrix.ext fun _ _ => rfl
theorem rD₁ : (permRowsQ π (OracleRecords.pre (C:=C) (i:=i) A)).toBlocks₂₂=
    A.get.submatrix (rt₁ C i π ea).dr (rt₁ C i π ea).rr :=
  Matrix.ext fun _ _ => rfl
theorem rC₁ : (permRowsQ π (OracleRecords.pre (C:=C) (i:=i) A)).toBlocks₁₂=
    A.get.submatrix (rt₁ C i π ea).cr (rt₁ C i π ea).rr :=
  Matrix.ext fun _ _ => rfl
end Routes

/- The stage registers are only used through `front`; unfolding them in a definitional check
against the plan's fields evaluates the clamp and the field reads. -/
attribute [local irreducible] idxP flagP pinT pinO pinL rdT rdO rdL clG


/-- **Single-state column-kind block (`ColOne.one`) for record kinds `0, 1, 4, 5`.** -/
theorem one {C : Config} [NeZero C.Q] {es : ℕ→ℕ} {i : ℕ} (hi : i+1≤C.J)
    (good : 9 ≤ C.zBits ∧ (4:ℝ)^C.K*(30*(1/2:ℝ)^C.zBits) ≤ 1/8)
    (hp : 7≤C.prec) (hbB : 1≤C.Bbits) (hs0 : 0<C.drop (i+1))
    (π : Equiv.Perm (Split C i)) (ea va wa : ℕ) (a : ArrayPins (dim C (i+1)))
    {kb : ℕ → List Gt} {k0 k1 : ℕ → List ℕ} {kc : ℕ} (keep : KeptSpec C es i kb k0 k1 kc)
    (x : WiredChainOracle.State C (i+1)) (hx : RecordRoot.admissible C es (i+1) x)
    (code : List Gt) (b : ℕ) (hb : b=width C es (i+1)+code.length) (mem : Mem)
    (hmem : mem=run (RecordRoot.state C es (i+1) x) (width C es (i+1)) code)
    (A : ArrayAt C (i+1)) (hA : ArrayAtPins wa b ea va A a mem) :
    let z : LocalRecordWords.Reg C i := Enum.equiv.symm ⟨x.2.2/card C i,FieldRead.regLt hx⟩
    letI : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
    WF b (colGates C es i π ea va wa a kb k0 k1 b) ∧
      (colGates C es i π ea va wa a kb k0 k1 b).length≤colCost C es i ea va wa kc ∧
      (Below (b+(colGates C es i π ea va wa a kb k0 k1 b).length) (out₀ C es i π ea va wa a kb k0 b) ∧
        Below (b+(colGates C es i π ea va wa a kb k0 k1 b).length) (out₁ C es i π ea va wa a kb k1 b) ∧
        Below (b+(colGates C es i π ea va wa a kb k0 k1 b).length) (out₄ C es i π ea va wa a kb k0 b) ∧
        Below (b+(colGates C es i π ea va wa a kb k0 k1 b).length) (out₅ C es i π ea va wa a kb k1 b)) ∧
      ((out₀ C es i π ea va wa a kb k0 b).length=AssembledBit.K C ∧
        (out₁ C es i π ea va wa a kb k1 b).length=AssembledBit.K C ∧
        (out₄ C es i π ea va wa a kb k0 b).length=AssembledBit.K C ∧
        (out₅ C es i π ea va wa a kb k1 b).length=AssembledBit.K C) ∧
      (out₀ C es i π ea va wa a kb k0 b).map (run mem b (colGates C es i π ea va wa a kb k0 k1 b))=
        List.ofFn (LocalRecordWords.recWordC C (OracleRecords.pre (C:=C) (i:=i) A) π
          (recordTag C (i+1) 0) z).val ∧
      (out₁ C es i π ea va wa a kb k1 b).map (run mem b (colGates C es i π ea va wa a kb k0 k1 b))=
        List.ofFn (LocalRecordWords.recWordC C (OracleRecords.pre (C:=C) (i:=i) A) π
          (recordTag C (i+1) 1) z).val ∧
      (out₄ C es i π ea va wa a kb k0 b).map (run mem b (colGates C es i π ea va wa a kb k0 k1 b))=
        List.ofFn (LocalRecordWords.recWordC C (OracleRecords.pre (C:=C) (i:=i) A) π
          (recordTag C (i+1) 4) z).val ∧
      (out₅ C es i π ea va wa a kb k1 b).map (run mem b (colGates C es i π ea va wa a kb k0 k1 b))=
        List.ofFn (LocalRecordWords.recWordC C (OracleRecords.pre (C:=C) (i:=i) A) π
          (recordTag C (i+1) 5) z).val := by
  dsimp only
  have inst : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
  have : NeZero (shp C i ea).k := inst
  obtain ⟨⟨wS,cS⟩,⟨wT,cT⟩,⟨wO,cO'⟩,⟨wL,cL⟩,⟨wC,lC⟩,⟨zlt,olt,z0,o1⟩,arr,⟨fH,fB⟩,⟨rH,rB⟩,
    ⟨oH,oB⟩,⟨lH,lB⟩,⟨uB,ksB,qB,kB⟩⟩ := front hi good x hx code b hb mem hmem
  --
  let pre₇ := (phS C es i b).full++(rdT C es i b++(rdO C es i b++(rdL C es i b++(clG C es i b++
    ((pl₀ C es i π ea va a b).code++adjG C es i π ea va wa a b)))))
  obtain ⟨wk,ck,bk0,bk1,lk0,lk1,vk⟩ := keep (code++pre₇) x hx
  have e7 : width C es (i+1)+(code++pre₇).length=pos₇ C es i π ea va wa a b := by
    rw [List.length_append,← Nat.add_assoc,← hb]
    simp only [pre₇,List.length_append,pos₇,pos₆,pos₅,pos₄,pos₃,pos₂,pos₁]
    omega
  have r7 : run (RecordRoot.state C es (i+1) x) (width C es (i+1)) (code++pre₇)=
      mm₇ C es i π ea va wa a mem b := by
    rw [run_append,← hmem,← hb]
    simp only [pre₇,run_append]
    rfl
  rw [e7] at wk ck bk0 bk1 lk0 lk1 vk
  rw [r7] at vk
  -- the decoded register as a variable (every fact above carries the same decoding term)
  generalize (Enum.equiv.symm ⟨x.2.2/card C i,FieldRead.regLt hx⟩ : LocalRecordWords.Reg C i)=z
    at arr fH rH oH lH uB vk ⊢
  -- the clamped index as a variable
  obtain ⟨rv,hrv⟩ : ∃ rv : ℕ, rv=(if dim C i≤(Enum.equiv z.1 : ℕ) ∧
      (Enum.equiv z.1 : ℕ)<dim C i+C.drop (i+1) then (Enum.equiv z.1 : ℕ)-dim C i else 0) := ⟨_,rfl⟩
  rw [← hrv] at rH
  have rvs : rv<C.drop (i+1) := by rw [hrv]; split_ifs <;> omega
  have iR {y : ℕ} (h : y<2^selM C i) : InRange (selM C i+2) (y:ℤ) := inR2 h
  -- positions
  have p05 : b≤pos₅ C es i b := by unfold pos₅ pos₄ pos₃ pos₂ pos₁; omega
  have p56 : pos₅ C es i b≤pos₆ C es i π ea va a b := Nat.le_add_right _ _
  have p67 : pos₆ C es i π ea va a b≤pos₇ C es i π ea va wa a b := Nat.le_add_right _ _
  have p78 : pos₇ C es i π ea va wa a b≤pos₈ C es i π ea va wa a kb b := Nat.le_add_right _ _
  --
  have hA₅ : ArrayAtPins wa (pos₅ C es i b) ea va A a (mm₅ C es i mem b) :=
    ((((hA.persist (phS C es i b).full).persist (rdT C es i b)).persist (rdO C es i b)).persist
      (rdL C es i b)).persist (clG C es i b)
  have tB : z.2.1.2.2.2.val<2^selM C i := z.2.1.2.2.2.isLt.trans_le qB
  have lwB : bitsNat z.2.1.2.2.1.1<2^selM C i := (bitsNat_lt _).trans_le kB
  obtain ⟨w4,c4,b41,b42,e41,e42⟩ := ColumnWords.words (pl₀ C es i π ea va a b) (bz:=C.zBits)
    (K:=C.K) (Pr:=C.prime) (wr:=selM C i+2) (wT:=selM C i+2) (wN:=selM C i+2)
    (x:=mm₅ C es i mem b) (A:=A) (i:=⟨rv,rvs⟩) (Nat.lt_size_self _).le
    (zlt.trans_le p05) (olt.trans_le p05) z0 o1 z.2.1.1.1 hA₅ arr rH rB (by omega)
    (iR (show rv<2^selM C i by omega)) rfl hp hbB (permRowsQ π (OracleRecords.pre (C:=C) (i:=i) A))
    (rD₀ i π ea A) (rC₀ i π ea A) z.2.1.2.2.2 z.2.1.2.2.1.1 oH oB
    (by omega) (iR tB) lH lB (by omega) (iR lwB)
  --
  have mv {ws : List ℕ} {W : ℕ} {v : ℤ} (h : Holds (mm₅ C es i mem b) ws W v)
      (bd : Below (pos₅ C es i b) ws) : Holds (mm₆ C es i π ea va a mem b) ws W v :=
    h.run bd _
  have z6 : mm₆ C es i π ea va a mem b (cZ C es i)=0 :=
    (run_lt _ _ _ (zlt.trans_le p05)).trans z0
  have o6 : mm₆ C es i π ea va a mem b (cO C es i)=1 :=
    (run_lt _ _ _ (olt.trans_le p05)).trans o1
  obtain ⟨w5,c5,b51,b52,e51,e52⟩ := ColumnAdjoint.adjWords (pl₁ C es i π ea va wa a b)
    (bz:=C.zBits) (K:=C.K) (Pr:=C.prime) (wr:=selM C i+2) (wa:=wa) (wT:=selM C i+2)
    (wN:=selM C i+2) (base₀:=pos₆ C es i π ea va a b) (a:=a) (x:=mm₆ C es i π ea va a mem b) (A:=A)
    (i:=⟨rv,rvs⟩) rfl rfl (Nat.lt_size_self _).le
    (zlt.trans_le (p05.trans p56)) (olt.trans_le (p05.trans p56)) z6 o6 z.2.1.1.1
    (hA₅.persist _) (arr.persist _) (mv rH rB) (rB.mono p56) (by omega) (iR (show rv<2^selM C i by omega)) rfl hp hbB
    (permRowsQ π (OracleRecords.pre (C:=C) (i:=i) A)) (rD₁ i π ea A)
    (rC₁ i π ea A) z.2.1.2.2.2 z.2.1.2.2.1.1 (mv oH oB) (oB.mono p56) (by omega)
    (iR tB) (mv lH lB) (lB.mono p56) (by omega) (iR lwB)
  -- 7. the multiplexers
  have l41 : (pl₀ C es i π ea va a b).c₁.out.length=AssembledBit.K C := by
    have h := congrArg List.length e41; rwa [List.length_map,List.length_ofFn] at h
  have l42 : (pl₀ C es i π ea va a b).c₂.out.length=AssembledBit.K C := by
    have h := congrArg List.length e42; rwa [List.length_map,List.length_ofFn] at h
  have l51 : (pl₁ C es i π ea va wa a b).c₁.out.length=AssembledBit.K C := by
    have h := congrArg List.length e51; rwa [List.length_map,List.length_ofFn] at h
  have l52 : (pl₁ C es i π ea va wa a b).c₂.out.length=AssembledBit.K C := by
    have h := congrArg List.length e52; rwa [List.length_map,List.length_ofFn] at h
  have p68 : pos₆ C es i π ea va a b≤pos₈ C es i π ea va wa a kb b := p67.trans p78
  have fH₈ : Holds (mm₈ C es i π ea va wa a kb mem b) (flagP C es i b) (selM C i+2)
      (if dim C i≤(Enum.equiv z.1 : ℕ) ∧ (Enum.equiv z.1 : ℕ)<dim C i+C.drop (i+1) then 1 else 0) :=
    ((fH.run fB _).run (fB.mono p56) _).run (fB.mono (p56.trans p67)) _
  have cmem : ctl C es i b∈flagP C es i b := by
    unfold ctl
    have hl := fH.1
    cases h : flagP C es i b with
    | nil => rw [h] at hl; simp at hl
    | cons c t => simp
  have hc : ctl C es i b<pos₈ C es i π ea va wa a kb b := (fB _ cmem).trans_le (p56.trans p68)
  obtain ⟨wm,lm,⟨bo0,bo1,bo4,bo5⟩,⟨lo0,lo1,lo4,lo5⟩,vo0,vo1,vo4,vo5⟩ :=
    mux4_spec (mm₈ C es i π ea va wa a kb mem b) (pos₈ C es i π ea va wa a kb b) (ctl C es i b)
      (AssembledBit.K C) hc l41 lk0 l42 lk1 l51 lk0 l52 lk1 (b41.mono p68) (bk0.mono le_rfl)
      (b42.mono p68) (bk1.mono le_rfl) (b51.mono p78) (bk0.mono le_rfl) (b52.mono p78)
      (bk1.mono le_rfl)
  have rc : run mem b (colGates C es i π ea va wa a kb k0 k1 b)=
      run (mm₈ C es i π ea va wa a kb mem b) (pos₈ C es i π ea va wa a kb b)
        (muxG C es i π ea va wa a kb k0 k1 b) := by
    simp only [colGates,run_append]
    rfl
  have top : b+(colGates C es i π ea va wa a kb k0 k1 b).length=
      pos₈ C es i π ea va wa a kb b+(muxG C es i π ea va wa a kb k0 k1 b).length := by
    simp only [colGates,List.length_append,pos₈,pos₇,pos₆,pos₅,pos₄,pos₃,pos₂,pos₁]
    omega
  -- values of the internal outputs at the multiplexers
  have i41 : (pl₀ C es i π ea va a b).c₁.out.map (mm₈ C es i π ea va wa a kb mem b)=_ :=
    ((map_run (b41.mono p67) _).trans (map_run b41 _)).trans e41
  have i42 : (pl₀ C es i π ea va a b).c₂.out.map (mm₈ C es i π ea va wa a kb mem b)=_ :=
    ((map_run (b42.mono p67) _).trans (map_run b42 _)).trans e42
  have i51 : (pl₁ C es i π ea va wa a b).c₁.out.map (mm₈ C es i π ea va wa a kb mem b)=_ :=
    (map_run b51 _).trans e51
  have i52 : (pl₁ C es i π ea va wa a b).c₂.out.map (mm₈ C es i π ea va wa a kb mem b)=_ :=
    (map_run b52 _).trans e52
  -- gate count
  have lm' : (muxG C es i π ea va wa a kb k0 k1 b).length=12*AssembledBit.K C := lm
  have c4' : (pl₀ C es i π ea va a b).code.length≤
      (pl₀ C es i (Equiv.refl _) ea va (fun _ _ _ => []) 0).size := by
    rw [← size₀ C es i π ea va a b]; exact c4
  have c5' : (adjG C es i π ea va wa a b).length≤negCost (dim C (i+1)) wa+
      (pl₁ C es i (Equiv.refl _) ea va wa (fun _ _ _ => []) 0).size := by
    rw [← size₁ C es i π ea va wa a b]; exact c5
  refine ⟨?_,?_,?_,⟨lo0,lo1,lo4,lo5⟩,?_⟩
  · unfold colGates
    exact WF_append wS (WF_append wT (WF_append wO (WF_append wL (WF_append wC (WF_append w4
      (WF_append w5 (WF_append wk wm)))))))
  · unfold colCost
    simp only [colGates,List.length_append]
    omega
  · rw [top]
    exact ⟨bo0,bo1,bo4,bo5⟩
  -- the values, by the class of the target
  by_cases hint : ∃ j, z.1=.inl (.inr j)
  · obtain ⟨j,hj⟩ := hint
    have hu : (Enum.equiv z.1 : ℕ)=dim C i+j := by rw [hj]; rfl
    have fv : (if dim C i≤(Enum.equiv z.1 : ℕ) ∧ (Enum.equiv z.1 : ℕ)<dim C i+C.drop (i+1)
        then 1 else 0 : ℤ)=1 := by
      rw [ite_eq_left (by rw [hu]; exact ⟨by omega,by have := j.isLt; omega⟩)]
    have c1 : mm₈ C es i π ea va wa a kb mem b (ctl C es i b)=1 :=
      (holds_flag fH₈ (by omega) (Or.inr fv)).mpr fv
    have fin : (⟨rv,rvs⟩ : Fin (C.drop (i+1)))=j := by
      apply Fin.ext
      show rv=j.val
      rw [hrv,ite_eq_left (by rw [hu]; exact ⟨by omega,by have := j.isLt; omega⟩),hu]
      omega
    have tgt : (Sum.inl (Sum.inr ⟨rv,rvs⟩) : TgtT C i)=z.1 := by rw [fin,hj]
    refine ⟨?_,?_,?_,?_⟩
    · unfold out₀; rw [rc]; refine vo0.trans ?_; rw [ite_eq_left c1,i41,val0,← tgt]; rfl
    · unfold out₁; rw [rc]; refine vo1.trans ?_; rw [ite_eq_left c1,i42,val1,← tgt]; rfl
    · unfold out₄; rw [rc]; refine vo4.trans ?_; rw [ite_eq_left c1,i51,val4,← tgt]; rfl
    · unfold out₅; rw [rc]; refine vo5.trans ?_; rw [ite_eq_left c1,i52,val5,← tgt]; rfl
  · have hni : ∀ j, z.1≠.inl (.inr j) := fun j h => hint ⟨j,h⟩
    have key : ¬(dim C i≤(Enum.equiv z.1 : ℕ) ∧ (Enum.equiv z.1 : ℕ)<dim C i+C.drop (i+1)) := by
      rintro ⟨h1,h2⟩
      apply hni ⟨(Enum.equiv z.1 : ℕ)-dim C i,by omega⟩
      apply Enum.equiv.injective
      apply Fin.ext
      show (Enum.equiv z.1 : ℕ)=dim C i+((Enum.equiv z.1 : ℕ)-dim C i)
      omega
    have fv : (if dim C i≤(Enum.equiv z.1 : ℕ) ∧ (Enum.equiv z.1 : ℕ)<dim C i+C.drop (i+1)
        then 1 else 0 : ℤ)=0 := ite_eq_right key
    have c0 : ¬mm₈ C es i π ea va wa a kb mem b (ctl C es i b)=1 := fun h => by
      have := (holds_flag fH₈ (by omega) (Or.inl fv)).mp h
      rw [fv] at this; exact absurd this (by norm_num)
    obtain ⟨v0,v4,v1,v5⟩ := vk hni (OracleRecords.pre (C:=C) (i:=i) A) π
    refine ⟨?_,?_,?_,?_⟩
    · unfold out₀; rw [rc]; refine vo0.trans ?_; rw [ite_eq_right c0]; exact v0
    · unfold out₁; rw [rc]; refine vo1.trans ?_; rw [ite_eq_right c0]; exact v1
    · unfold out₄; rw [rc]; refine vo4.trans ?_; rw [ite_eq_right c0]; exact v4
    · unfold out₅; rw [rc]; refine vo5.trans ?_; rw [ite_eq_right c0]; exact v5

end LinearQuerySynthesis.RandomSubcubic.ColumnKinds
