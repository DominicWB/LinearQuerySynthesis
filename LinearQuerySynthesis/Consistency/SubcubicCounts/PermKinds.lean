import LinearQuerySynthesis.Consistency.SubcubicCounts.RowWords
import LinearQuerySynthesis.Consistency.SubcubicCounts.Kinds
import LinearQuerySynthesis.RandomSubcubic.RecordWordPermAddress
import LinearQuerySynthesis.RandomSubcubic.RecordRootSchedule
import LinearQuerySynthesis.RandomSubcubic.GateFactor

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.PermKinds` (`regPins`, `zeroPin`, `layout`, `base7`, `gates`, `pins6`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.PermKinds
open SLC Exec OracleRecords WiredProduct RecordDispatchStage RecordLevelBody FrontPermutation
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000

/-
 `Refined.instEnumPiFin` is in scope through `RecordRootSchedule`; the package's registers
use `Enum.instPi`, so the former is erased here (see `FieldRead`).
-/
attribute [-instance] Refined.instEnumPiFin

section
variable (C : Config) (es : ℕ→ℕ) (i : ℕ)

/-- The register word of the level-`i+1` state. -/
def regPins := RecordRoot.word (@RecordRoot.reg (dim C (i+1)) (AssembledBit.W C) (es (i+1)))
/-- The constant-zero pin of the level-`i+1` state. -/
def zeroPin := RecordRoot.num (RecordRoot.z (dim C (i+1)) (AssembledBit.W C) (es (i+1)))

/-- One permutation-word read at `base` (`inv = false`: kind 6, `inv = true`: kind 7). -/
def layout (base : ℕ) (inv : Bool) : RecordWordPermAddress.Layout C :=
  ⟨i,base,AssembledBit.W C,regPins C es i,zeroPin C es i,inv⟩

/-- Start of the kind-7 read. -/
def base7 (base : ℕ) := base+(layout C es i base false).gates.length
/-- The block at `base`: the kind-6 read, then the kind-7 read. -/
def gates (base : ℕ) :=
  (layout C es i base false).gates++(layout C es i (base7 C es i base) true).gates
/-- Output pins of kind 6. -/
def pins6 (base : ℕ) := (layout C es i base false).pins
/-- Output pins of kind 7. -/
def pins7 (base : ℕ) := (layout C es i (base7 C es i base) true).pins
/-- Gate budget of the block (independent of the position). -/
def cost := 2*(layout C es i 0 false).cost
end


/-- One read on a memory that agrees with the canonical level-`i+1` state below the state
width. -/
theorem one {C : Config} [NeZero C.Q] (es : ℕ→ℕ) (i : ℕ) (hi : i+1≤C.J)
    (x : WiredChainOracle.State C (i+1)) (hx : RecordRoot.admissible C es (i+1) x)
    (mem : ℕ → ZMod 2) (base : ℕ) (hb : width C es (i+1)≤base)
    (agree : ∀ j<width C es (i+1), mem j=RecordRoot.state C es (i+1) x j) (inv : Bool) :
    let L := layout C es i base inv
    let h := (Nat.div_lt_iff_lt_mul (AssembledBit.card_pos C i)).mpr hx.2
    WF base L.gates ∧ L.gates.length≤L.cost ∧ Below (base+L.gates.length) L.pins ∧
      L.pins.map (run mem base L.gates)=List.ofFn (permWordC C.K₁ C.K₂
        (frontPerm (dim C i) (C.drop (i+1))) inv
        (Enum.equiv.symm ⟨x.2.2/card C i,h⟩ : LocalRecordWords.Reg C i).1).val := by
  intro L h
  obtain ⟨zz,_,_,_,_,rv,rb,rr,_⟩ := RecordRoot.request C es (i+1) hi x hx
  have rb' : Below (width C es (i+1)) (regPins C es i) := rb
  have held : Holds mem (regPins C es i) (AssembledBit.W C) (x.2.2:ℤ) :=
    rv.congr (fun j hj => (agree j (rb' j hj)).symm)
  have zlt : zeroPin C es i<width C es (i+1) := (Enum.equiv _).isLt
  have wpos : 0<AssembledBit.W C := by unfold AssembledBit.W SignedDivision.width; omega
  exact RecordWordPermAddress.Layout.physical L mem x.2.2 h wpos rr held (rb'.mono hb)
    (zlt.trans_le hb) ((agree _ zlt).trans zz)

/-- The record word of kind 6 is the forward permutation word of the target index. -/
theorem word6 {C : Config} [NeZero C.Q] (i : ℕ) [NeZero (dim C i)]
    (W : Matrix (Split C i) (Split C i) QC) (π : Equiv.Perm (Split C i))
    (y : LocalRecordWords.Reg C i) :
    (LocalRecordWords.recWordC C W π (recordTag C (i+1) 6) y).val=
      (permWordC (L:=C.L) C.K₁ C.K₂ π false y.1).val := by
  simp only [LocalRecordWords.recWordC]
  rfl

/-- The record word of kind 7 is the inverse permutation word of the target index. -/
theorem word7 {C : Config} [NeZero C.Q] (i : ℕ) [NeZero (dim C i)]
    (W : Matrix (Split C i) (Split C i) QC) (π : Equiv.Perm (Split C i))
    (y : LocalRecordWords.Reg C i) :
    (LocalRecordWords.recWordC C W π (recordTag C (i+1) 7) y).val=
      (permWordC (L:=C.L) C.K₁ C.K₂ π true y.1).val := by
  simp only [LocalRecordWords.recWordC]
  rfl

/-- The budget of one read does not depend on its position or direction. -/
theorem cost_eq (C : Config) (es : ℕ→ℕ) (i base : ℕ) (inv : Bool) :
    (layout C es i base inv).cost=(layout C es i 0 false).cost := rfl

/--
 At any position of a level body, after arbitrary earlier gates `code`, the
block `gates` is well formed, within `cost`, and carries the record words of kinds 6 and 7 on
`pins6` and `pins7`, for a bank whose permutation at level `i` is the public front permutation.
-/
theorem kinds {C : Config} [NeZero C.Q] (b : Bank C) (E : Engine C) (es : ℕ→ℕ) (i : ℕ)
    (hi : i+1≤C.J) (hperm : b.perm i=GateFactor.front C i) (code : List Gt) :
    let base := width C es (i+1)+code.length
    let gs := gates C es i base
    WF base gs ∧ gs.length≤cost C es i ∧
      Below (base+gs.length) (pins6 C es i base) ∧ Below (base+gs.length) (pins7 C es i base) ∧
      (pins6 C es i base).length=AssembledBit.K C ∧ (pins7 C es i base).length=AssembledBit.K C ∧
      KindWords b E es i (code++gs) 6 (pins6 C es i base) ∧
      KindWords b E es i (code++gs) 7 (pins7 C es i base) := by
  intro base gs
  have hb : width C es (i+1)≤base := Nat.le_add_right _ _
  have hb7 : width C es (i+1)≤base7 C es i base := hb.trans (Nat.le_add_right _ _)
  have glen : gs.length=(layout C es i base false).gates.length+
      (layout C es i (base7 C es i base) true).gates.length := List.length_append
  have ag0 (x : WiredChainOracle.State C (i+1)) : ∀ j<width C es (i+1),
      run (RecordRoot.state C es (i+1) x) (width C es (i+1)) code j=RecordRoot.state C es (i+1) x j :=
    fun j hj => run_lt _ _ _ hj
  have ag1 (x : WiredChainOracle.State C (i+1)) : ∀ j<width C es (i+1),
      run (run (RecordRoot.state C es (i+1) x) (width C es (i+1)) code) base
        (layout C es i base false).gates j=RecordRoot.state C es (i+1) x j :=
    fun j hj => (run_lt _ _ _ (hj.trans_le hb)).trans (ag0 x j hj)
  have six (x : WiredChainOracle.State C (i+1)) (hx : RecordRoot.admissible C es (i+1) x) :=
    one es i hi x hx (run (RecordRoot.state C es (i+1) x) (width C es (i+1)) code) base hb (ag0 x) false
  have seven (x : WiredChainOracle.State C (i+1)) (hx : RecordRoot.admissible C es (i+1) x) :=
    one es i hi x hx (run (run (RecordRoot.state C es (i+1) x) (width C es (i+1)) code) base
      (layout C es i base false).gates) (base7 C es i base) hb7 (ag1 x) true
  have split (x : WiredChainOracle.State C (i+1)) :
      run (RecordRoot.state C es (i+1) x) (width C es (i+1)) (code++gs)=
        run (run (run (RecordRoot.state C es (i+1) x) (width C es (i+1)) code) base
          (layout C es i base false).gates) (base7 C es i base) (layout C es i (base7 C es i base) true).gates := by
    rw [run_append];exact run_append ..
  obtain ⟨w6,c6,b6,e6⟩ := six _ (RecordRowKinds.demo C es (i+1))
  obtain ⟨w7,c7,b7,e7⟩ := seven _ (RecordRowKinds.demo C es (i+1))
  have l6 := congrArg List.length e6
  have l7 := congrArg List.length e7
  rw [List.length_map,List.length_ofFn] at l6 l7
  rw [cost_eq] at c6 c7
  have end7 : base7 C es i base+(layout C es i (base7 C es i base) true).gates.length=base+gs.length := by
    rw [glen,←Nat.add_assoc];rfl
  refine ⟨WF_append w6 w7,?_,b6.mono ?_,?_,l6,l7,?_,?_⟩
  · rw [glen];unfold cost;omega
  · rw [glen];omega
  · change Below _ (layout C es i (base7 C es i base) true).pins
    rw [←end7];exact b7
  · intro x hx w A pk v h z
    obtain ⟨-,-,bx,ex⟩ := six x hx
    have keep : (pins6 C es i base).map v=(layout C es i base false).pins.map
        (run (run (RecordRoot.state C es (i+1) x) (width C es (i+1)) code) base
          (layout C es i base false).gates) := by
      refine List.map_congr_left (fun j hj => ?_)
      change run (RecordRoot.state C es (i+1) x) (width C es (i+1)) (code++gs) j=_
      rw [split];exact run_lt _ _ _ (bx j hj)
    refine keep.trans (ex.trans ?_)
    rw [hperm]
    have : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
    exact congrArg List.ofFn (word6 (C:=C) i _ _ z).symm
  · intro x hx w A pk v h z
    obtain ⟨-,-,-,ex⟩ := seven x hx
    have vv : v=_ := split x
    change (layout C es i (base7 C es i base) true).pins.map v=_
    rw [vv]
    refine ex.trans ?_
    rw [hperm]
    have : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
    exact congrArg List.ofFn (word7 (C:=C) i _ _ z).symm

/-- `kinds` at a block start `base` given by an equation. Use it where the start is written
differently (for example `H.base+H.front.length`): the equation is cheap to prove (`H.base` is
`width` by `rfl`), while unifying the two sums directly makes Lean evaluate `List.length`. -/
theorem kinds_at {C : Config} [NeZero C.Q] (b : Bank C) (E : Engine C) (es : ℕ→ℕ) (i : ℕ)
    (hi : i+1≤C.J) (hperm : b.perm i=GateFactor.front C i) (code : List Gt) (base : ℕ)
    (hbase : base=width C es (i+1)+code.length) :
    WF base (gates C es i base) ∧ (gates C es i base).length≤cost C es i ∧
      Below (base+(gates C es i base).length) (pins6 C es i base) ∧
      Below (base+(gates C es i base).length) (pins7 C es i base) ∧
      (pins6 C es i base).length=AssembledBit.K C ∧ (pins7 C es i base).length=AssembledBit.K C ∧
      KindWords b E es i (code++gates C es i base) 6 (pins6 C es i base) ∧
      KindWords b E es i (code++gates C es i base) 7 (pins7 C es i base) := by
  subst hbase
  exact kinds b E es i hi hperm code

/- The block's gate and pin lists are fully determined by the configuration, so a definitional
check that unfolds them makes Lean evaluate `final C₀ n p` (`PublicDepth.levels`, `Nat.find`)
and time out. They are irreducible from here on; use the lemmas above (or `unfold`). -/
attribute [irreducible] gates pins6 pins7

end LinearQuerySynthesis.RandomSubcubic.PermKinds
