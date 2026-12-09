import LinearQuerySynthesis.Consistency.SubcubicCounts.Select
import LinearQuerySynthesis.Consistency.SubcubicCounts.Adjoint
import LinearQuerySynthesis.Consistency.SubcubicCounts.ZPhaseSite
import LinearQuerySynthesis.Consistency.SubcubicCounts.ZPhasePoint
import LinearQuerySynthesis.Consistency.SubcubicCounts.FieldRead

/-!
 # Column-kind block (record kinds 0, 1, 4, 5) of a level body

This file holds the definitions, the per-kind value lemmas, and the `KeptSpec` interface for
kept/padded column blocks (`Consistency/SubcubicCounts/ColOne.lean`).
-/
namespace LinearQuerySynthesis.RandomSubcubic.ColumnKinds
open SLC Exec OracleRecords WiredProduct RecordDispatchStage WiredChain ComplexFeedbackInput
open RecordColumn RecordColumn.Arrays ColumnWords ColumnSelect ColumnAdjoint RecordTerminalJobs
set_option synthInstance.maxSize 8192

/-
 As in `FieldRead`: the package's registers use `Enum.instPi`; the big-endian
`Refined.instEnumPiFin` (in scope through `RecordRootFront`) is erased.
-/
attribute [-instance] Refined.instEnumPiFin

/-! ### The record words of kinds 0, 1, 4, 5 as `wordR₁`, `wordR₂` -/

section Vals
open Matrix
variable {C : Config} (i : ℕ) [NeZero (dim C i)]
  (W : Matrix (Split C i) (Split C i) QC) (π : Equiv.Perm (Split C i))
  (y : LocalRecordWords.Reg C i)

theorem val0 : (LocalRecordWords.recWordC C W π (recordTag C (i+1) 0) y).val=
    wordR₁ C.K₁ C.K₂ C.Q (2^C.Bbits) (codeCol (L:=C.L) (K₁:=C.K₁) (0:Fin (dim C i)))
      (colRecsQ C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime (permRowsQ π W) y.1 y.2.1.1.1)
      (lgC 0) y.2.1.2.2.2 := by
  have e : (LocalRecordWords.recWordC C W π (recordTag C (i+1) 0) y).val=
      (colWord₁C C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime C.K₁ C.K₂ (2^C.Bbits)
        (permRowsQ π W) y.1 y.2.1.1.1 (codeColC (L:=C.L) (K₁:=C.K₁) (0:Fin (dim C i))) (lgC 0)
        y.2.1.2.2.2).val := rfl
  rw [e]
  exact colWord₁C_val _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) _ _

theorem val1 : (LocalRecordWords.recWordC C W π (recordTag C (i+1) 1) y).val=
    wordR₂ C.K₁ C.K₂ C.Q (2^C.Bbits) (decCol (L:=C.L) (K₁:=C.K₁) (0:Fin (dim C i)))
      (colRecsQ C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime (permRowsQ π W) y.1 y.2.1.1.1)
      y.2.1.2.2.1.1 := by
  have e : (LocalRecordWords.recWordC C W π (recordTag C (i+1) 1) y).val=
      (colWord₂C C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime C.K₁ C.K₂ (2^C.Bbits)
        (permRowsQ π W) y.1 y.2.1.1.1 (decColC (L:=C.L) (K₁:=C.K₁) (0:Fin (dim C i)))
        y.2.1.2.2.1.1).val := rfl
  rw [e]
  exact colWord₂C_val _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) _

theorem val4 : (LocalRecordWords.recWordC C W π (recordTag C (i+1) 4) y).val=
    wordR₁ C.K₁ C.K₂ C.Q (2^C.Bbits) (codeCol (L:=C.L) (K₁:=C.K₁) (0:Fin (dim C i)))
      (colRecsQ C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime (permRowsQ π W)ᴴ y.1 y.2.1.1.1)
      (lgC 0) y.2.1.2.2.2 := by
  have e : (LocalRecordWords.recWordC C W π (recordTag C (i+1) 4) y).val=
      (colWord₁C C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime C.K₁ C.K₂ (2^C.Bbits)
        (permRowsQ π W)ᴴ y.1 y.2.1.1.1 (codeColC (L:=C.L) (K₁:=C.K₁) (0:Fin (dim C i))) (lgC 0)
        y.2.1.2.2.2).val := rfl
  rw [e]
  exact colWord₁C_val _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) _ _

theorem val5 : (LocalRecordWords.recWordC C W π (recordTag C (i+1) 5) y).val=
    wordR₂ C.K₁ C.K₂ C.Q (2^C.Bbits) (decCol (L:=C.L) (K₁:=C.K₁) (0:Fin (dim C i)))
      (colRecsQ C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime (permRowsQ π W)ᴴ y.1 y.2.1.1.1)
      y.2.1.2.2.1.1 := by
  have e : (LocalRecordWords.recWordC C W π (recordTag C (i+1) 5) y).val=
      (colWord₂C C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime C.K₁ C.K₂ (2^C.Bbits)
        (permRowsQ π W)ᴴ y.1 y.2.1.1.1 (decColC (L:=C.L) (K₁:=C.K₁) (0:Fin (dim C i)))
        y.2.1.2.2.1.1).val := rfl
  rw [e]
  exact colWord₂C_val _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) _
end Vals

/-!  ### The interface (kept and padded targets) -/

/-- Auxiliary specification `KeptSpec`. -/
def KeptSpec (C : Config) [NeZero C.Q] (es : ℕ→ℕ) (i : ℕ) (kb : ℕ → List Gt)
    (k0 k1 : ℕ → List ℕ) (kc : ℕ) : Prop :=
  ∀ (code : List Gt) (x : WiredChainOracle.State C (i+1)) (hx : RecordRoot.admissible C es (i+1) x),
    let n := width C es (i+1)
    let base := n+code.length
    let gs := kb base
    let mem := run (RecordRoot.state C es (i+1) x) n code
    let z : LocalRecordWords.Reg C i := Enum.equiv.symm ⟨x.2.2/card C i,FieldRead.regLt hx⟩
    letI : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
    WF base gs ∧ gs.length≤kc ∧ Below (base+gs.length) (k0 base) ∧
      Below (base+gs.length) (k1 base) ∧
      (k0 base).length=AssembledBit.K C ∧ (k1 base).length=AssembledBit.K C ∧
      ((∀ j, z.1≠.inl (.inr j)) → ∀ (V : Matrix (Split C i) (Split C i) QC)
        (π : Equiv.Perm (Split C i)),
        (k0 base).map (run mem base gs)=
          List.ofFn (LocalRecordWords.recWordC C V π (recordTag C (i+1) 0) z).val ∧
        (k0 base).map (run mem base gs)=
          List.ofFn (LocalRecordWords.recWordC C V π (recordTag C (i+1) 4) z).val ∧
        (k1 base).map (run mem base gs)=
          List.ofFn (LocalRecordWords.recWordC C V π (recordTag C (i+1) 1) z).val ∧
        (k1 base).map (run mem base gs)=
          List.ofFn (LocalRecordWords.recWordC C V π (recordTag C (i+1) 5) z).val)

/-! ### The block -/

section Block
variable (C : Config) (es : ℕ→ℕ) (i : ℕ) (π : Equiv.Perm (Split C i)) (ea va wa : ℕ)
  (a : ArrayPins (dim C (i+1))) (kb : ℕ → List Gt) (k0 k1 : ℕ → List ℕ)

/-- The type of the target index `z.1`. -/
abbrev TgtT := (Fin (dim C i) ⊕ Fin (C.drop (i+1))) ⊕ Fin C.L
/-- The register word, the constant-zero and constant-one pins of level `i+1`. -/
def cRegP : List ℕ := RecordRoot.word (@RecordRoot.reg (dim C (i+1)) (AssembledBit.W C) (es (i+1)))
def cZ : ℕ := RecordRoot.num (RecordRoot.z (dim C (i+1)) (AssembledBit.W C) (es (i+1)))
def cO : ℕ := RecordRoot.num (RecordRoot.o (dim C (i+1)) (AssembledBit.W C) (es (i+1)))
/-- Value exponent of the read words: every read value is below `2^selM`. -/
def selM : ℕ := (Enum.card (TgtT C i)+C.Q+2^C.K₁).size
/-- Divisor of the column-work label in the register number. -/
def lDiv : ℕ := FieldRead.Div.wct C i*C.Q*(2^C.K₂*2^C.K₁)

/-- 1. The phase array at record precision. -/
def phS (b : ℕ) : ZPhase.Source C := ZPhase.record C i b (cZ C es i) (AssembledBit.W C) (cRegP C es i)
def pos₁ (b : ℕ) : ℕ := b+(phS C es i b).full.length
/-- 2. The three field reads. -/
def rdT (b : ℕ) : List Gt :=
  FieldRead.gates (pos₁ C es i b) (AssembledBit.W C) (FieldRead.Div.target C i) (Enum.card (TgtT C i))
    (cRegP C es i)
def pinT (b : ℕ) : List ℕ :=
  FieldRead.pins (pos₁ C es i b) (AssembledBit.W C) (FieldRead.Div.target C i) (Enum.card (TgtT C i))
    (selM C i+2) (cRegP C es i)
def pos₂ (b : ℕ) : ℕ := pos₁ C es i b+(rdT C es i b).length
def rdO (b : ℕ) : List Gt :=
  FieldRead.gates (pos₂ C es i b) (AssembledBit.W C) (FieldRead.Div.wct C i) C.Q (cRegP C es i)
def pinO (b : ℕ) : List ℕ :=
  FieldRead.pins (pos₂ C es i b) (AssembledBit.W C) (FieldRead.Div.wct C i) C.Q (selM C i+2)
    (cRegP C es i)
def pos₃ (b : ℕ) : ℕ := pos₂ C es i b+(rdO C es i b).length
def rdL (b : ℕ) : List Gt :=
  FieldRead.gates (pos₃ C es i b) (AssembledBit.W C) (lDiv C i) (2^C.K₁) (cRegP C es i)
def pinL (b : ℕ) : List ℕ :=
  FieldRead.pins (pos₃ C es i b) (AssembledBit.W C) (lDiv C i) (2^C.K₁) (selM C i+2) (cRegP C es i)
def pos₄ (b : ℕ) : ℕ := pos₃ C es i b+(rdL C es i b).length
/-- 3. The clamp. -/
def clO : Op := clampOp (dim C i) (C.drop (i+1)) (selM C i) (selM C i+2)
def clG (b : ℕ) : List Gt := (clO C i).jobs (pos₄ C es i b) (fun _ _ => pinT C es i b) 1
def flagP (b : ℕ) : List ℕ := (clO C i).out (pos₄ C es i b) 1
def idxP (b : ℕ) : List ℕ := (clO C i).out (pos₄ C es i b) 2
def pos₅ (b : ℕ) : ℕ := pos₄ C es i b+(clG C es i b).length

/-- The shape of the internal-column blocks. -/
def shp : Shape :=
  ⟨C.drop (i+1),dim C i,Route.E ea C.zBits C.rowBits+Route.E ea C.zBits C.rowBits,C.rowBits⟩
/-- Route of the working matrix `permRowsQ π (pre A)`. -/
def rt₀ : Route (shp C i ea) (dim C (i+1)) :=
  ⟨fun j => finSumFinEquiv (π (.inr j)),fun j => finSumFinEquiv (.inr j),
    fun c => finSumFinEquiv (.inl c)⟩
/-- Route of the adjoint: rows `rr` of the adjoint are columns of the working matrix. -/
def rt₁ : Route (shp C i ea) (dim C (i+1)) :=
  ⟨fun j => finSumFinEquiv (.inr j),fun j => finSumFinEquiv (π (.inr j)),
    fun c => finSumFinEquiv (π (.inl c))⟩

/-- Auxiliary specification `pl₀`. -/
def pl₀ (b : ℕ) : Plan (shp C i ea) (dim C (i+1)) where
  R := rt₀ C i π ea
  n := (C.drop (i+1)).size
  L := C.L
  Q := C.Q
  ea := ea
  ez := C.zBits
  va := va
  vz := 1
  prec := C.prec
  bB := C.Bbits
  K₁ := C.K₁
  K₂ := C.K₂
  base := pos₅ C es i b
  zp := cZ C es i
  op := cO C es i
  a := a
  z := (phS C es i b).phase.refs
  reg := idxP C es i b
  T := pinO C es i b
  lb := pinL C es i b
def pos₆ (b : ℕ) : ℕ := pos₅ C es i b+(pl₀ C es i π ea va a b).code.length

/-- Auxiliary specification `pl₁`. -/
def pl₁ (b : ℕ) : Plan (shp C i ea) (dim C (i+1)) where
  R := rt₁ C i π ea
  n := (C.drop (i+1)).size
  L := C.L
  Q := C.Q
  ea := ea
  ez := C.zBits
  va := va
  vz := 1
  prec := C.prec
  bB := C.Bbits
  K₁ := C.K₁
  K₂ := C.K₂
  base := pos₆ C es i π ea va a b+(negL (pos₆ C es i π ea va a b) wa a).length
  zp := cZ C es i
  op := cO C es i
  a := adjPins (pos₆ C es i π ea va a b) wa a
  z := (phS C es i b).phase.refs
  reg := idxP C es i b
  T := pinO C es i b
  lb := pinL C es i b
def adjG (b : ℕ) : List Gt := negL (pos₆ C es i π ea va a b) wa a++(pl₁ C es i π ea va wa a b).code
def pos₇ (b : ℕ) : ℕ := pos₆ C es i π ea va a b+(adjG C es i π ea va wa a b).length
/-- 6. The kept/padded block at `pos₇`. -/
def pos₈ (b : ℕ) : ℕ := pos₇ C es i π ea va wa a b+(kb (pos₇ C es i π ea va wa a b)).length
/-- 7. The four multiplexers on the internal flag. -/
def ctl (b : ℕ) : ℕ := (flagP C es i b).getD 0 0
def muxG (b : ℕ) : List Gt :=
  let p := pos₇ C es i π ea va wa a b
  mux4 (pos₈ C es i π ea va wa a kb b) (ctl C es i b) (AssembledBit.K C)
    (pl₀ C es i π ea va a b).c₁.out (k0 p) (pl₀ C es i π ea va a b).c₂.out (k1 p)
    (pl₁ C es i π ea va wa a b).c₁.out (k0 p) (pl₁ C es i π ea va wa a b).c₂.out (k1 p)

/-- Output pins of kinds 0, 1, 4, 5. -/
def out₀ (b : ℕ) : List ℕ :=
  muxOut (pos₈ C es i π ea va wa a kb b) (pl₀ C es i π ea va a b).c₁.out
    (k0 (pos₇ C es i π ea va wa a b))
def out₁ (b : ℕ) : List ℕ :=
  muxOut (pos₈ C es i π ea va wa a kb b+3*AssembledBit.K C) (pl₀ C es i π ea va a b).c₂.out
    (k1 (pos₇ C es i π ea va wa a b))
def out₄ (b : ℕ) : List ℕ :=
  muxOut (pos₈ C es i π ea va wa a kb b+6*AssembledBit.K C) (pl₁ C es i π ea va wa a b).c₁.out
    (k0 (pos₇ C es i π ea va wa a b))
def out₅ (b : ℕ) : List ℕ :=
  muxOut (pos₈ C es i π ea va wa a kb b+9*AssembledBit.K C) (pl₁ C es i π ea va wa a b).c₂.out
    (k1 (pos₇ C es i π ea va wa a b))

/-- The whole block at `b`. -/
def colGates (b : ℕ) : List Gt :=
  (phS C es i b).full++(rdT C es i b++(rdO C es i b++(rdL C es i b++(clG C es i b++
    ((pl₀ C es i π ea va a b).code++(adjG C es i π ea va wa a b++
      (kb (pos₇ C es i π ea va wa a b)++muxG C es i π ea va wa a kb k0 k1 b)))))))

/-- Gate budget of the block (independent of the position, the permutation and the pins). -/
def colCost (kc : ℕ) : ℕ :=
  (phS C es i 0).cap+FieldRead.cost (AssembledBit.W C) (FieldRead.Div.target C i) (Enum.card (TgtT C i))+
    FieldRead.cost (AssembledBit.W C) (FieldRead.Div.wct C i) C.Q+
    FieldRead.cost (AssembledBit.W C) (lDiv C i) (2^C.K₁)+(clO C i).size+
    (pl₀ C es i (Equiv.refl _) ea va (fun _ _ _ => []) 0).size+
    (negCost (dim C (i+1)) wa+(pl₁ C es i (Equiv.refl _) ea va wa (fun _ _ _ => []) 0).size)+kc+
    12*AssembledBit.K C
end Block

/-- The gate budget of a plan depends only on its width fields. -/
theorem size_congr {P : Shape} {d : ℕ} (G G' : Plan P d) (h1 : G.n=G'.n) (h2 : G.L=G'.L)
    (h3 : G.Q=G'.Q) (h4 : G.ea=G'.ea) (h5 : G.ez=G'.ez) (h6 : G.va=G'.va) (h7 : G.vz=G'.vz)
    (h8 : G.prec=G'.prec) (h9 : G.bB=G'.bB) (h10 : G.K₁=G'.K₁) (h11 : G.K₂=G'.K₂) :
    G.size=G'.size := by
  simp only [Plan.size,Plan.flBound,Plan.w,Plan.w',Plan.e,Plan.D,Plan.aw,h1,h2,h3,h4,h5,h6,h7,h8,h9,
    h10,h11]

theorem size₀ (C : Config) (es : ℕ→ℕ) (i : ℕ) (π : Equiv.Perm (Split C i)) (ea va : ℕ)
    (a : ArrayPins (dim C (i+1))) (b : ℕ) :
    (pl₀ C es i π ea va a b).size=(pl₀ C es i (Equiv.refl _) ea va (fun _ _ _ => []) 0).size :=
  size_congr _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem size₁ (C : Config) (es : ℕ→ℕ) (i : ℕ) (π : Equiv.Perm (Split C i)) (ea va wa : ℕ)
    (a : ArrayPins (dim C (i+1))) (b : ℕ) :
    (pl₁ C es i π ea va wa a b).size=
      (pl₁ C es i (Equiv.refl _) ea va wa (fun _ _ _ => []) 0).size :=
  size_congr _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem cap_eq (C : Config) (es : ℕ→ℕ) (i b : ℕ) : (phS C es i b).cap=(phS C es i 0).cap := rfl

end LinearQuerySynthesis.RandomSubcubic.ColumnKinds
