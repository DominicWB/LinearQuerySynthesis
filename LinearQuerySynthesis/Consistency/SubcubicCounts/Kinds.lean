import LinearQuerySynthesis.Consistency.SubcubicAssemble

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.Kinds` (`KindWords`, `payloadWords_iff`). -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordLevelBody
open SLC Exec WiredProduct WiredChain OracleRecords RecordDispatchStage
set_option synthInstance.maxSize 8192
variable {C : Config} [NeZero C.Q]

/-- After `code`, on every admissible state with a selected candidate, pin list `ps` carries
the record word of kind `knd`. -/
def KindWords (b : Bank C) (E : Engine C) (es : ℕ→ℕ) (i : ℕ) (code : List Gt) (knd : Fin 8)
    (ps : List ℕ) : Prop :=
  ∀ x (hx : RecordRoot.admissible C es (i+1) x) w A,
    RecordDispatchLocal.picked E i x=some (w,A) →
    let v := run (RecordRoot.state C es (i+1) x) (width C es (i+1)) code
    let h := (Nat.div_lt_iff_lt_mul (AssembledBit.card_pos C i)).mpr hx.2
    let z : LocalRecordWords.Reg C i := Enum.equiv.symm ⟨x.2.2/card C i,h⟩
    letI : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
    ps.map v=List.ofFn
      (LocalRecordWords.recWordC C (OracleRecords.pre (C:=C) (i:=i) A) (b.perm i)
        (recordTag C (i+1) knd) z).val

theorem payloadWords_iff (b : Bank C) (E : Engine C) (es : ℕ→ℕ) (i : ℕ) (code : List Gt)
    (pins : Fin 8 → List ℕ) :
    PayloadWords b E es i code pins ↔ ∀ knd, KindWords b E es i code knd (pins knd) :=
  ⟨fun h knd x hx w A pk => h x hx w A pk knd,fun h x hx w A pk knd => h knd x hx w A pk⟩

end LinearQuerySynthesis.RandomSubcubic.RecordLevelBody
