import LinearQuerySynthesis.Consistency.SubcubicCounts.ColFrame
import LinearQuerySynthesis.Consistency.SubcubicCounts.ColKept

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.ColKinds` (`keptSpec`, `gates`, `pins`, `cost`, `kinds_strong`, `kinds`). -/
namespace LinearQuerySynthesis.RandomSubcubic.ColKinds
open SLC Exec WiredProduct WiredChain OracleRecords RecursiveSchedule RecordRoot RecordDispatchStage
open RecordLevelBody ComplexWireChain
set_option synthInstance.maxSize 8192
attribute [-instance] Refined.instEnumPiFin
/- The three field reads are used only through their specifications without unfolding at literal counts. -/
attribute [local irreducible] RecordRowKinds.reads

/- `instQ` (`NeZero (final C₀ n p).Q`) is declared in `SubcubicCounts/ColFrame.lean`. -/
attribute [local instance] instQ

/-- Auxiliary specification `keptSpec`. -/
theorem keptSpec {C : Config} [NeZero C.Q] (es : ℕ→ℕ) (i : ℕ) (hi : i+1≤C.J) :
    ColumnKinds.KeptSpec C es i (RecordColumnKept.block C es i) (RecordColumnKept.pins0 C es i)
      (RecordColumnKept.pins1 C es i) (RecordColumnKept.blockCost C i) := by
  intro code x hx
  dsimp only
  have : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
  obtain ⟨w,c,b0,b1,l0,l1,e0,e1⟩ := RecordColumnKept.one es i hi code x hx
  refine ⟨w,c,b0,b1,l0,l1,fun hy V π => ⟨?_,?_,?_,?_⟩⟩
  · exact e0.trans (congrArg List.ofFn (RecordColumnKept.word0 i V π _ hy).symm)
  · exact e0.trans (congrArg List.ofFn (RecordColumnKept.word4 i V π _ hy).symm)
  · exact e1.trans (congrArg List.ofFn (RecordColumnKept.word1 i V π _ hy).symm)
  · exact e1.trans (congrArg List.ofFn (RecordColumnKept.word5 i V π _ hy).symm)

variable {C₀ n p i : ℕ}

/-- Gates of the column part when its first gate writes wire `base`. -/
noncomputable def gates (H : ChildFrame C₀ n p i (final C₀ n p)) (base : ℕ) : List Gt :=
  gatesK H (RecordColumnKept.block H.C (exponent C₀ n p) i)
    (RecordColumnKept.pins0 H.C (exponent C₀ n p) i) (RecordColumnKept.pins1 H.C (exponent C₀ n p) i) base
/-- Output pins of kind `k` (meaningful for `k = 0, 1, 4, 5`). -/
noncomputable def pins (H : ChildFrame C₀ n p i (final C₀ n p)) (base : ℕ) (k : Fin 8) : List ℕ :=
  pinsK H (RecordColumnKept.block H.C (exponent C₀ n p) i)
    (RecordColumnKept.pins0 H.C (exponent C₀ n p) i) (RecordColumnKept.pins1 H.C (exponent C₀ n p) i)
    base k
/-- Gate budget of the column part. -/
noncomputable def cost (H : ChildFrame C₀ n p i (final C₀ n p)) : ℕ :=
  costK H (RecordColumnKept.blockCost H.C i)

/--
 Right after `H.front`, the column part is
well formed, within `cost`, and carries the record words of kinds 0, 1, 4 and 5.
-/
theorem kinds_strong (H : ChildFrame C₀ n p i (final C₀ n p)) (hi : i<H.C.J) (ct : Certified H.F.K)
    (idn : Bilinear.BaseIdentity H.recipe.formula) (rows : H.ds=H.F.bank.codes i) (base : ℕ)
    (hbase : base=H.base+H.front.length) :
    WF base (gates H base) ∧ (gates H base).length≤cost H ∧
      ∀ k : Fin 8, (k=0 ∨ k=1 ∨ k=4 ∨ k=5) →
        Below (base+(gates H base).length) (pins H base k) ∧
        (pins H base k).length=AssembledBit.K H.C ∧
        KindWords H.F.bank (eng H) (exponent C₀ n p) i (H.front++gates H base) k (pins H base k) :=
  kindsK H hi ct idn rows (keptSpec (exponent C₀ n p) i hi) base hbase

/-- Auxiliary specification `kinds`. -/
theorem kinds (H : ChildFrame C₀ n p i (final C₀ n p)) (hi : i<H.C.J) (ct : Certified H.F.K)
    (idn : Bilinear.BaseIdentity H.recipe.formula) (rows : H.ds=H.F.bank.codes i)
    (_perm : H.recipe.perm=GateFactor.front (final C₀ n p)) (base : ℕ)
    (hbase : base=H.base+H.front.length) :
    WF base (gates H base) ∧ (gates H base).length≤cost H ∧
      ∀ k : Fin 8, (k=0 ∨ k=1 ∨ k=4 ∨ k=5) →
        Below (base+(gates H base).length) (pins H base k) ∧
        (pins H base k).length=AssembledBit.K H.C ∧
        KindWords H.F.bank (eng H) (exponent C₀ n p) i (H.front++gates H base) k (pins H base k) :=
  kinds_strong H hi ct idn rows base hbase

end LinearQuerySynthesis.RandomSubcubic.ColKinds
