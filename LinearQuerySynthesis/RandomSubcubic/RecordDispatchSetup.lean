import LinearQuerySynthesis.RandomSubcubic.RecordDispatchTagCost

/-! The canonical tag pins form one short interval; generating its wire
IDs never enumerates a matrix, full numbered address, or state table. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordDispatchEmit
open SLC Exec Gen OracleRecords WiredProduct RecordDispatchStage RecordDispatchTags
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 700000
theorem slot (C : Config) (es : ℕ→ℕ) (j : ℕ) :
    tagPins C es j=List.range' 2 (AssembledBit.W C) := by
  apply List.ext_getElem
  · simp [tagPins,RecordRoot.word,WiredScreen.wordPins]
  · intro i hi hj
    have hw : i<AssembledBit.W C := by simpa using hj
    simp only [tagPins,RecordRoot.word,WiredScreen.wordPins,List.getElem_map,List.getElem_range',
      Nat.one_mul,Nat.zero_add,RecordRoot.idx,dite_eq_left hw]
    rfl

theorem constants (C : Config) (i : ℕ) (hi : i<C.J) :
    record C i=2*(i+1) ∧ undo C i=8*(2*(i+1)+1) := by
  have lo : 2*(i+1)<2*C.J+1+1 := by omega
  have up : 2*(i+1)+1<2*C.J+1+1 := by omega
  constructor
  · exact Nat.mod_eq_of_lt lo
  · change 0+8*((2*(i+1)+1)%(2*C.J+1+1))=_
    rw [Nat.mod_eq_of_lt up,zero_add]

def publicTags (i W base : ℕ) : Cnt TagCode := do
  let l ← addN i 1
  let r ← mulN 2 l
  let a ← addN r 1
  let u ← mulN 8 a
  let pins ← rangeC 2 W
  tagsC base pins r u

theorem publicTags_spec (C : Config) (i base : ℕ) (es : ℕ→ℕ) (hi : i<C.J) {Z : ℕ}
    (fit : base+4*(AssembledBit.W C)+8*(2*(i+1)+1)+12<2^Z) :
    let w := AssembledBit.W C
    let ps := tagPins C es (i+1)
    let x := publicTags i w base
    x.val=⟨gates C i base ps,base+(gates C i base ps).length,recPin C i base ps,undoPin C i base ps⟩ ∧
    x.cost≤(24*w+15)*cB Z+8*w+6 := by
  obtain ⟨r,u⟩ := constants C i hi
  let W := AssembledBit.W C
  let a := 2*(i+1)
  have hz : 3<2^Z := by omega
  have cb := tags_cost (b:=base) (r:=a) (u:=8*(a+1)) (List.range' 2 W) hz
    (by dsimp [a];omega) (by dsimp [a];omega) (by rw [List.length_range'];change base+4*W+8*(2*(i+1)+1)+12<_ at fit;omega)
  have v := tags_value C i base (tagPins C es (i+1))
  rw [slot,r,u] at v
  have aa := cN_le_cB (by omega : i<2^Z) (by omega : 1<2^Z)
  have bb := cN_le_cB (by omega : 2<2^Z) (by omega : i+1<2^Z)
  have cc := cN_le_cB (by dsimp [a];omega : a<2^Z) (by omega : 1<2^Z)
  have dd := cN_le_cB (by omega : 8<2^Z) (by dsimp [a];omega : a+1<2^Z)
  have rr := rangeC_cost_le (show 2+W<2^Z by change base+4*W+8*(2*(i+1)+1)+12<_ at fit;omega)
  simp only [publicTags,val_bind,addN_val,mulN_val,rangeC_val,cost_bind,addN_cost,mulN_cost]
  constructor
  · rw [slot];exact v
  · change cN i 1+(cN 2 (i+1)+(cN a 1+(cN 8 (a+1)+((rangeC 2 W).cost+_))))≤_
    rw [List.length_range'] at cb
    dsimp only [W,a] at cb rr cc dd ⊢
    simp only [Nat.add_mul,Nat.mul_assoc] at cb ⊢
    omega
end LinearQuerySynthesis.RandomSubcubic.RecordDispatchEmit
