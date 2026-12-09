import LinearQuerySynthesis.Consistency.SubcubicCounts.Kinds

/-!
* `Part`: gates and output pins as functions of the first free wire, a gate budget and the
  record kinds the part serves.
* `Part.At … code base P`: `P` placed at `base`, right after the gates `code`, is well formed,
  within its budget, and for every kind it serves its pins lie below the end of the block, have
  length `K` and carry the record word (`RecordLevelBody.KindWords`).
* `kindWords_append`: words on pins below the first free wire persist when gates are appended.
* `seq_at`: two parts one after the other; the second may read anything the first wrote.
* `payload`: a part serving all eight kinds gives the four payload facts of
  `SubcubicFile.payload_spec`, ending in `RecordLevelBody.PayloadWords`.
All statements are generic in the configuration and take the start `base` with an equation
`base = width … + code.length`, so a caller never unifies two different sums (which would make
Lean evaluate `List.length` of a concrete gate list).
-/
namespace LinearQuerySynthesis.RandomSubcubic.RecordPayload
open SLC Exec WiredProduct WiredChain OracleRecords RecordDispatchStage RecordLevelBody
set_option synthInstance.maxSize 8192

/-- A payload part. -/
structure Part where
  /-- Gates of the part when its first gate writes wire `base`. -/
  gates : ℕ → List Gt
  /-- Output pins of each record kind when the part starts at `base`. -/
  pins : ℕ → Fin 8 → List ℕ
  /-- Gate budget, independent of the position. -/
  cost : ℕ
  /-- The record kinds the part serves. -/
  owns : Fin 8 → Bool

namespace Part

/-- Two parts one after the other. A kind served by the first part takes its pins. -/
def seq (A B : Part) : Part where
  gates base := A.gates base++B.gates (base+(A.gates base).length)
  pins base k := if A.owns k then A.pins base k else B.pins (base+(A.gates base).length) k
  cost := A.cost+B.cost
  owns k := A.owns k || B.owns k

variable {C : Config} [NeZero C.Q]

/-- Part `P` placed at `base` right after the gates `code` of a level-`i` body. -/
def At (b : Bank C) (E : Engine C) (es : ℕ→ℕ) (i : ℕ) (code : List Gt) (base : ℕ) (P : Part) :
    Prop :=
  WF base (P.gates base) ∧ (P.gates base).length≤P.cost ∧
    ∀ k, P.owns k=true → Below (base+(P.gates base).length) (P.pins base k) ∧
      (P.pins base k).length=AssembledBit.K C ∧
      KindWords b E es i (code++P.gates base) k (P.pins base k)

end Part

variable {C : Config} [NeZero C.Q]

/-- Record words on pins below the first free wire persist when more gates are appended. -/
theorem kindWords_append {b : Bank C} {E : Engine C} {es : ℕ→ℕ} {i : ℕ} {code : List Gt}
    {k : Fin 8} {ps : List ℕ} (h : KindWords b E es i code k ps)
    (hb : Below (width C es (i+1)+code.length) ps) (more : List Gt) :
    KindWords b E es i (code++more) k ps := by
  intro x hx w A pk
  refine Eq.trans ?_ (h x hx w A pk)
  refine List.map_congr_left fun j hj => ?_
  rw [run_append]
  exact run_lt _ _ _ (hb j hj)

/-- **Sequencing.** The first part at `base` after `code`, the second right after it. -/
theorem seq_at {b : Bank C} {E : Engine C} {es : ℕ→ℕ} {i : ℕ} {A B : Part} {code : List Gt}
    {base : ℕ} (hbase : base=width C es (i+1)+code.length) (hA : A.At b E es i code base)
    (hB : B.At b E es i (code++A.gates base) (base+(A.gates base).length)) :
    (A.seq B).At b E es i code base := by
  obtain ⟨wA,cA,kA⟩ := hA
  obtain ⟨wB,cB,kB⟩ := hB
  have len : ((A.seq B).gates base).length=
      (A.gates base).length+(B.gates (base+(A.gates base).length)).length := List.length_append
  have glue : (A.seq B).gates base=A.gates base++B.gates (base+(A.gates base).length) := rfl
  refine ⟨WF_append wA wB,?_,fun k hk => ?_⟩
  · rw [len]
    change _≤A.cost+B.cost
    omega
  · by_cases ha : A.owns k=true
    · have pk : (A.seq B).pins base k=A.pins base k := by simp [Part.seq,ha]
      obtain ⟨bk,lk,wk⟩ := kA k ha
      rw [pk,len,glue]
      refine ⟨bk.mono (by omega),lk,?_⟩
      have hb : Below (width C es (i+1)+(code++A.gates base).length) (A.pins base k) := by
        rw [List.length_append,←Nat.add_assoc,←hbase]
        exact bk
      have r := kindWords_append wk hb (B.gates (base+(A.gates base).length))
      rwa [List.append_assoc] at r
    · have hb : B.owns k=true := by
        have e : (A.seq B).owns k=(A.owns k || B.owns k) := rfl
        rw [e,Bool.eq_false_iff.mpr ha,Bool.false_or] at hk
        exact hk
      have pk : (A.seq B).pins base k=B.pins (base+(A.gates base).length) k := by simp [Part.seq,ha]
      obtain ⟨bk,lk,wk⟩ := kB k hb
      rw [pk,len,glue]
      refine ⟨?_,lk,?_⟩
      · rw [←Nat.add_assoc]
        exact bk
      · rw [←List.append_assoc]
        exact wk

/-- **Payload.** A part serving all eight kinds, placed right after `code`, gives the four
payload facts of a level body. -/
theorem payload {b : Bank C} {E : Engine C} {es : ℕ→ℕ} {i : ℕ} {P : Part} {code : List Gt}
    {base : ℕ} (hall : ∀ k, P.owns k=true) (h : P.At b E es i code base) :
    WF base (P.gates base) ∧ (∀ k, Below (base+(P.gates base).length) (P.pins base k)) ∧
      (∀ k, (P.pins base k).length=AssembledBit.K C) ∧
      PayloadWords b E es i (code++P.gates base) (P.pins base) := by
  obtain ⟨w,_,kk⟩ := h
  exact ⟨w,fun k => (kk k (hall k)).1,fun k => (kk k (hall k)).2.1,
    (payloadWords_iff b E es i _ _).mpr fun k => (kk k (hall k)).2.2⟩

end LinearQuerySynthesis.RandomSubcubic.RecordPayload
