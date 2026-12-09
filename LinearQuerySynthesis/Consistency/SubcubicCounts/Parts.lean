import LinearQuerySynthesis.Consistency.SubcubicCounts.Part
import LinearQuerySynthesis.Consistency.SubcubicCounts.PermKinds
import LinearQuerySynthesis.Consistency.SubcubicCounts.RowWords

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.Parts` (`p1`, `p2`, `owns_two`, `p1_at`, `p2_at`). -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordPayload
open SLC Exec WiredProduct WiredChain OracleRecords RecordDispatchStage RecordLevelBody
set_option synthInstance.maxSize 8192

/-- Permutation payload part `p1`: the two permutation words (record kinds 6 and 7). -/
def p1 (C : Config) (es : ℕ→ℕ) (i : ℕ) : Part where
  gates base := PermKinds.gates C es i base
  pins base k := if k=6 then PermKinds.pins6 C es i base else PermKinds.pins7 C es i base
  cost := PermKinds.cost C es i
  owns k := decide (k=6) || decide (k=7)

/-- Row payload part `p2`: the two row words (record kinds 2 and 3). -/
def p2 (C : Config) (es : ℕ→ℕ) (i qQ : ℕ) : Part where
  gates base := RecordRowKinds.block C es i qQ base
  pins base k := if k=2 then RecordRowKinds.pins2 C es i qQ base else RecordRowKinds.pins3 C es i qQ base
  cost := RecordRowKinds.blockCost C i qQ
  owns k := decide (k=2) || decide (k=3)

theorem owns_two {a b k : Fin 8} (h : (decide (k=a) || decide (k=b))=true) : k=a ∨ k=b := by
  simpa using h

variable {C : Config} [NeZero C.Q]

/-- Auxiliary specification `p1_at`. -/
theorem p1_at (b : Bank C) (E : Engine C) (es : ℕ→ℕ) (i : ℕ) (hi : i+1≤C.J)
    (hperm : b.perm i=GateFactor.front C i) (code : List Gt) (base : ℕ)
    (hbase : base=width C es (i+1)+code.length) : (p1 C es i).At b E es i code base := by
  obtain ⟨w,c,b6,b7,l6,l7,k6,k7⟩ := PermKinds.kinds_at b E es i hi hperm code base hbase
  refine ⟨w,c,fun k hk => ?_⟩
  rcases owns_two hk with rfl | rfl
  · exact ⟨b6,l6,k6⟩
  · exact ⟨b7,l7,k7⟩

/-- Auxiliary specification `p2_at`. -/
theorem p2_at (b : Bank C) (E : Engine C) (es : ℕ→ℕ) (i qQ : ℕ) (hi : i+1≤C.J)
    (H : RecordRowKinds.Pub C i qQ) (code : List Gt) (base : ℕ)
    (hbase : base=width C es (i+1)+code.length) : (p2 C es i qQ).At b E es i code base := by
  subst hbase
  obtain ⟨w,c,b2,b3,l2,l3,k2,k3⟩ := RecordRowKinds.kinds b E es i qQ hi H code
  refine ⟨w,c,fun k hk => ?_⟩
  rcases owns_two hk with rfl | rfl
  · exact ⟨b2,l2,k2⟩
  · exact ⟨b3,l3,k3⟩

end LinearQuerySynthesis.RandomSubcubic.RecordPayload
