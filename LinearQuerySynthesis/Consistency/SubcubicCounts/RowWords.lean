import LinearQuerySynthesis.Consistency.SubcubicCounts.RowCore
import LinearQuerySynthesis.Consistency.SubcubicCounts.FieldRead
import LinearQuerySynthesis.Consistency.SubcubicCounts.Kinds
import LinearQuerySynthesis.RandomSubcubic.RecursiveSchedule

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.RowWords` (`reads`, `readPins`, `readCost`, `reads_spec`, `regPins`, `divs`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordRowKinds
open SLC Exec OracleRecords WiredProduct RecordDispatchStage
set_option synthInstance.maxSize 8192

/-
 As in `FieldRead`: the package's registers use `Enum.instPi`, so the big-endian
`Refined.instEnumPiFin` (in scope through `RecordRootRemainder`) is erased here.
-/
attribute [-instance] Refined.instEnumPiFin

/-! ### Field reads in sequence -/

section Reads
variable (U B : ℕ) (D M : ℕ → ℕ) (reg : List ℕ) (base : ℕ)

/-- The reads of fields `0, …, m-1` of the number on `reg`, one after the other from `base`. -/
def reads : ℕ → List Gt
  | 0 => []
  | j+1 => reads j++FieldRead.gates (base+(reads j).length) U (D j) (M j) reg

/-- Output pins of read `j`. -/
def readPins (j : ℕ) : List ℕ :=
  FieldRead.pins (base+(reads U D M reg base j).length) U (D j) (M j) B reg

/-- Gate budget of the first `m` reads. -/
def readCost : ℕ → ℕ
  | 0 => 0
  | j+1 => readCost j+FieldRead.cost U (D j) (M j)
end Reads

/-- **Reads in sequence.** From a register word holding `v`, the first `m` reads put
`(v / D j) % M j` on the pins of read `j`, for every `j < m`. -/
theorem reads_spec {U B base v : ℕ} (D M : ℕ → ℕ) (mem : Mem) (reg : List ℕ) (hU : 0<U)
    (hs : InRange U (v:ℤ)) (H : Holds mem reg U (v:ℤ)) (hb : Below base reg)
    (hD : ∀ j, 0<D j) (hM : ∀ j, 0<M j) (m : ℕ) :
    WF base (reads U D M reg base m) ∧ (reads U D M reg base m).length≤readCost U D M m ∧
      ∀ j<m, Holds (run mem base (reads U D M reg base m)) (readPins U B D M reg base j) B
          ((v/D j%M j : ℕ):ℤ) ∧
        Below (base+(reads U D M reg base m).length) (readPins U B D M reg base j) := by
  induction m with
  | zero => exact ⟨fun j hj => by simp [reads] at hj,by simp [reads,readCost],fun j hj => by omega⟩
  | succ m ih =>
    obtain ⟨wf,ln,vals⟩ := ih
    have H' : Holds (run mem base (reads U D M reg base m)) reg U (v:ℤ) :=
      H.run hb (reads U D M reg base m)
    have hb' : Below (base+(reads U D M reg base m).length) reg := hb.mono (Nat.le_add_right _ _)
    obtain ⟨f,c,bd,val⟩ := FieldRead.spec (D m) (M m) B _ reg hU hs H' hb' (hD m) (hM m)
    have model : reads U D M reg base (m+1)=reads U D M reg base m++
        FieldRead.gates (base+(reads U D M reg base m).length) U (D m) (M m) reg := rfl
    rw [model,run_append,List.length_append]
    refine ⟨WF_append wf f,?_,?_⟩
    · change _≤readCost U D M m+FieldRead.cost U (D m) (M m)
      omega
    · intro j hj
      by_cases eq : j=m
      · rw [eq]
        exact ⟨val,by rw [←Nat.add_assoc]; exact bd⟩
      · obtain ⟨h,b⟩ := vals j (by omega)
        exact ⟨h.run b _,b.mono (by omega)⟩

/-! ### The row block of a level body -/

section Block
variable (C : Config) (es : ℕ→ℕ) (i qQ : ℕ)

/-- The register word of the level-`i+1` state. -/
def regPins := RecordRoot.word (@RecordRoot.reg (dim C (i+1)) (AssembledBit.W C) (es (i+1)))
/-- Divisor of row input `j` in the register number of level `i+1`. -/
def divs (j : ℕ) : ℕ := card C i*inDiv C i j
/-- The `L+2` reads of the row inputs at `base`. -/
def rowReads (base : ℕ) : List Gt :=
  reads (AssembledBit.W C) (divs C i) (inMod C i) (regPins C es i) base (C.L+2)
/-- Start of the row circuit. -/
def rowBase (base : ℕ) : ℕ := base+(rowReads C es i base).length
/-- The pins of the row inputs. -/
def rowInputs (base : ℕ) : ℕ → List ℕ :=
  readPins (AssembledBit.W C) (W C i qQ) (divs C i) (inMod C i) (regPins C es i) base
/-- The row block at `base`: the reads, then the relocated row circuit. -/
def block (base : ℕ) : List Gt :=
  rowReads C es i base++gates C i qQ (rowBase C es i base) (rowInputs C es i qQ base)
/-- Output pins of kind 2 (first row word). -/
def pins2 (base : ℕ) : List ℕ := outL C i qQ (rowBase C es i base) (rowInputs C es i qQ base)
/-- Output pins of kind 3 (second row word). -/
def pins3 (base : ℕ) : List ℕ := outR C i qQ (rowBase C es i base) (rowInputs C es i qQ base)
/-- Gate budget of the block (independent of the position and of `es`). -/
def blockCost : ℕ := readCost (AssembledBit.W C) (divs C i) (inMod C i) (C.L+2)+cost C i qQ
end Block

theorem inDiv_pos {C : Config} [NeZero C.Q] (i j : ℕ) : 0 < inDiv C i j := by
  have lp : 0<WiredPhaseAddressIndex.low C i := by
    obtain ⟨p1,p2,p3⟩ := cards_pos (C:=C) (i:=i)
    rw [low_eq]; exact Nat.mul_pos (Nat.mul_pos p1 p2) p3
  unfold inDiv; split_ifs
  · exact Nat.one_pos
  · exact Nat.mul_pos lp (Nat.pow_pos (Nat.two_pow_pos _))
  · exact Nat.mul_pos lp (Nat.pow_pos (Nat.two_pow_pos _))

theorem inMod_pos {C : Config} [NeZero C.Q] (i j : ℕ) : 0 < inMod C i j := by
  have lp : 0<WiredPhaseAddressIndex.low C i := by
    obtain ⟨p1,p2,p3⟩ := cards_pos (C:=C) (i:=i)
    rw [low_eq]; exact Nat.mul_pos (Nat.mul_pos p1 p2) p3
  unfold inMod; split_ifs
  · exact lp
  · exact Nat.two_pow_pos _

/-- The block on one admissible state: the memory after arbitrary earlier gates `code` agrees
with the canonical state of level `i+1`, so the reads see its register number and the row circuit
puts the two row words of the decoded register `z` on `pins2` and `pins3`. -/
theorem one {C : Config} [NeZero C.Q] (es : ℕ→ℕ) (i qQ : ℕ) [NeZero (dim C i)] (hi : i+1≤C.J)
    (H : Pub C i qQ) (code : List Gt) (x : WiredChainOracle.State C (i+1))
    (hx : RecordRoot.admissible C es (i+1) x) (z : LocalRecordWords.Reg C i)
    (ez : (Enum.equiv z : ℕ)=x.2.2/card C i) :
    let n := width C es (i+1)
    let base := n+code.length
    let gs := block C es i qQ base
    let mem := run (RecordRoot.state C es (i+1) x) n code
    WF base gs ∧ gs.length≤blockCost C i qQ ∧
      Below (base+gs.length) (pins2 C es i qQ base) ∧ Below (base+gs.length) (pins3 C es i qQ base) ∧
      (pins2 C es i qQ base).map (run mem base gs)=List.ofFn (rowWord₁C (s:=C.drop (i+1)) C.prime
        C.K₁ C.K₂ C.Q (2^C.Bbits) (0:Fin (dim C i)) z.2.1.1 z.2.2.1.2).val ∧
      (pins3 C es i qQ base).map (run mem base gs)=List.ofFn (rowWord₂C (s:=C.drop (i+1)) C.prime
        C.K₁ C.K₂ C.Q (2^C.Bbits) (0:Fin (dim C i)) z.2.1.1 z.2.2.1.1.1).val := by
  intro n base gs mem
  obtain ⟨_,_,_,_,_,rv,rb,rr,_⟩ := RecordRoot.request C es (i+1) hi x hx
  have hb : Below base (regPins C es i) := rb.mono (Nat.le_add_right _ _)
  have H0 : Holds mem (regPins C es i) (AssembledBit.W C) (x.2.2:ℤ) := rv.run rb code
  have wpos : 0<AssembledBit.W C := by unfold AssembledBit.W SignedDivision.width; omega
  obtain ⟨rW,rL,rV⟩ := reads_spec (B:=W C i qQ) (divs C i) (inMod C i) mem (regPins C es i) wpos
    rr H0 hb (fun j => Nat.mul_pos (AssembledBit.card_pos C i) (inDiv_pos i j)) (inMod_pos i)
    (C.L+2)
  let r := rowReads C es i base
  let b := rowBase C es i base
  let mem' := run mem base r
  have hP : ∀ j<C.L+2, Holds mem' (rowInputs C es i qQ base j) (W C i qQ)
      (inVal C i (x.2.2/card C i) j) ∧ Below b (rowInputs C es i qQ base j) := by
    intro j hj
    obtain ⟨h1,h2⟩ := rV j hj
    rw [inVal_eq,Nat.div_div_eq_div_mul]
    exact ⟨h1,h2⟩
  obtain ⟨lW,lL,lB2,lB3,l2,l3⟩ := linked H b mem' (rowInputs C es i qQ base) z _ ez hP
  have glen : gs.length=r.length+(gates C i qQ b (rowInputs C es i qQ base)).length :=
    List.length_append
  have hrun : run mem base gs=run mem' b (gates C i qQ b (rowInputs C es i qQ base)) :=
    run_append ..
  have hend : base+gs.length=b+(gates C i qQ b (rowInputs C es i qQ base)).length := by
    rw [glen]; change _=base+r.length+_; omega
  refine ⟨WF_append rW lW,?_,hend ▸ lB2,hend ▸ lB3,?_,?_⟩
  · rw [glen]; unfold blockCost
    change r.length≤_ at rL
    omega
  · rw [hrun]; exact l2
  · rw [hrun]; exact l3

/-- Auxiliary specification `demo`. -/
theorem demo (C : Config) [NeZero C.Q] (es : ℕ→ℕ) (j : ℕ) :
    RecordRoot.admissible C es j ((QArr.ofMat 0,recordTag C j 0,0) : WiredChainOracle.State C j) := by
  refine ⟨?_,AssembledBit.card_pos C j⟩
  rw [QArr.get_ofMat]
  exact fun _ _ => ⟨DenC.zero _,by simp [QC.toC_zero]⟩

/-- The record words of kinds 2 and 3 are the two row words of the register. -/
theorem rec2_eq {C : Config} [NeZero C.Q] (i : ℕ) [NeZero (dim C i)]
    (W : Matrix (Split C i) (Split C i) QC) (π : Equiv.Perm (Split C i))
    (y : LocalRecordWords.Reg C i) :
    (LocalRecordWords.recWordC C W π (recordTag C (i+1) 2) y).val=
      (rowWord₁C (s:=C.drop (i+1)) C.prime C.K₁ C.K₂ C.Q (2^C.Bbits) (0:Fin (dim C i))
        y.2.1.1 y.2.2.1.2).val := rfl

theorem rec3_eq {C : Config} [NeZero C.Q] (i : ℕ) [NeZero (dim C i)]
    (W : Matrix (Split C i) (Split C i) QC) (π : Equiv.Perm (Split C i))
    (y : LocalRecordWords.Reg C i) :
    (LocalRecordWords.recWordC C W π (recordTag C (i+1) 3) y).val=
      (rowWord₂C (s:=C.drop (i+1)) C.prime C.K₁ C.K₂ C.Q (2^C.Bbits) (0:Fin (dim C i))
        y.2.1.1 y.2.2.1.1.1).val := rfl

/--
 At any position of a level body, after arbitrary earlier gates `code`, the
block `block` is well formed, within `blockCost`, and carries the record words of kinds 2 and 3
(the two row words) on `pins2` and `pins3`, for every configuration with the public facts
`Pub C i qQ`. The words do not depend on the candidate, the bank or the engine.
-/
theorem kinds {C : Config} [NeZero C.Q] (b : Bank C) (E : Engine C) (es : ℕ→ℕ) (i qQ : ℕ)
    (hi : i+1≤C.J) (H : Pub C i qQ) (code : List Gt) :
    let base := width C es (i+1)+code.length
    let gs := block C es i qQ base
    WF base gs ∧ gs.length≤blockCost C i qQ ∧
      Below (base+gs.length) (pins2 C es i qQ base) ∧ Below (base+gs.length) (pins3 C es i qQ base) ∧
      (pins2 C es i qQ base).length=AssembledBit.K C ∧ (pins3 C es i qQ base).length=AssembledBit.K C ∧
      RecordLevelBody.KindWords b E es i (code++gs) 2 (pins2 C es i qQ base) ∧
      RecordLevelBody.KindWords b E es i (code++gs) 3 (pins3 C es i qQ base) := by
  intro base gs
  have : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
  let n := width C es (i+1)
  let x₀ : WiredChainOracle.State C (i+1) := (QArr.ofMat 0,recordTag C (i+1) 0,0)
  have h₀ := (Nat.div_lt_iff_lt_mul (AssembledBit.card_pos C i)).mpr (demo C es (i+1)).2
  obtain ⟨w,c,b2,b3,e2,e3⟩ := one es i qQ hi H code x₀ (demo C es (i+1))
    (Enum.equiv.symm ⟨x₀.2.2/card C i,h₀⟩) (by rw [Equiv.apply_symm_apply])
  have l2 := congrArg List.length e2
  have l3 := congrArg List.length e3
  rw [List.length_map,List.length_ofFn] at l2 l3
  have split (x : WiredChainOracle.State C (i+1)) :
      run (RecordRoot.state C es (i+1) x) n (code++gs)=
        run (run (RecordRoot.state C es (i+1) x) n code) base gs := run_append ..
  refine ⟨w,c,b2,b3,l2,l3,?_,?_⟩
  · intro x hx w A pk v h z
    obtain ⟨-,-,-,-,ex,-⟩ := one es i qQ hi H code x hx z (by rw [Equiv.apply_symm_apply])
    change (pins2 C es i qQ base).map (run (RecordRoot.state C es (i+1) x) n (code++gs))=_
    rw [split,ex]
    exact congrArg List.ofFn (rec2_eq (C:=C) i _ _ z).symm
  · intro x hx w A pk v h z
    obtain ⟨-,-,-,-,-,ex⟩ := one es i qQ hi H code x hx z (by rw [Equiv.apply_symm_apply])
    change (pins3 C es i qQ base).map (run (RecordRoot.state C es (i+1) x) n (code++gs))=_
    rw [split,ex]
    exact congrArg List.ofFn (rec3_eq (C:=C) i _ _ z).symm

/-! ### The scheduled configuration -/

/-- The five public facts of the row circuit hold for the scheduled configuration at every level
`i < J`, with `C.Q = 2^qQ`, `qQ = 2 * bits (precision n p)`. -/
theorem pub_final (C₀ n p i : ℕ) (hi : i<(RecursiveSchedule.final C₀ n p).J) :
    Pub (RecursiveSchedule.final C₀ n p) i (2*RecordPrecision.bits (RecursiveSchedule.precision n p)) := by
  have : NeZero (RecursiveSchedule.final C₀ n p).Q :=
    inferInstanceAs (NeZero (RecursiveSchedule.config n p).Q)
  have S : RecursiveCircuit.StageBud (RecursiveSchedule.final C₀ n p) i _ _ :=
    RecursiveCircuit.Public.stage
      (RecursiveConfidence.Parameters.circuit (RecursiveSchedule.parameters C₀ n p)) i hi
  have V : RecordPrecision.Values (RecursiveSchedule.final C₀ n p)
      (RecursiveSchedule.precision n p) :=
    RecordPrecision.configured (RecordPrecision.scheduled (RecordPrecision.fields
      (RecursiveSchedule.template n (RecursiveSchedule.precision n p) (RecursiveSchedule.trunc n p))
      (RecursiveSchedule.precision n p)) C₀ n) _ n _
  have w := S.wrap
  have l := S.posL
  have sz := S.size
  have m := Nat.le_mul_of_pos_left ((RecursiveSchedule.final C₀ n p).prime-1) l
  exact ⟨V.q,S.prime.two_le,by omega,S.sP.le,by omega⟩

/--
 `kinds` at every level `i < J` of
`final C₀ n p`, for every bank, engine, exponent schedule and earlier gates.
-/
theorem kinds_final (C₀ n p : ℕ) (i : ℕ) (hi : i<(RecursiveSchedule.final C₀ n p).J) :
    letI : NeZero (RecursiveSchedule.final C₀ n p).Q :=
      inferInstanceAs (NeZero (RecursiveSchedule.config n p).Q)
    ∀ (b : Bank (RecursiveSchedule.final C₀ n p)) (E : Engine (RecursiveSchedule.final C₀ n p))
      (es : ℕ→ℕ) (code : List Gt),
    let C := RecursiveSchedule.final C₀ n p
    let qQ := 2*RecordPrecision.bits (RecursiveSchedule.precision n p)
    let base := width C es (i+1)+code.length
    let gs := block C es i qQ base
    WF base gs ∧ gs.length≤blockCost C i qQ ∧
      Below (base+gs.length) (pins2 C es i qQ base) ∧ Below (base+gs.length) (pins3 C es i qQ base) ∧
      (pins2 C es i qQ base).length=AssembledBit.K C ∧ (pins3 C es i qQ base).length=AssembledBit.K C ∧
      RecordLevelBody.KindWords b E es i (code++gs) 2 (pins2 C es i qQ base) ∧
      RecordLevelBody.KindWords b E es i (code++gs) 3 (pins3 C es i qQ base) := by
  intro b E es code
  have : NeZero (RecursiveSchedule.final C₀ n p).Q :=
    inferInstanceAs (NeZero (RecursiveSchedule.config n p).Q)
  exact kinds b E es i _ hi (pub_final C₀ n p i hi) code

end LinearQuerySynthesis.RandomSubcubic.RecordRowKinds
