import LinearQuerySynthesis.Consistency.SubcubicCounts.Payload

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.Levels` (`bodies`, `level_body`, `levels`). -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

attribute [local instance] instQ

/-- The level bodies of the oracle circuit. -/
def bodies {C₀ n p : ℕ} (R : Recipe (final C₀ n p)) (i : ℕ) : Body :=
  levelBody (⟨R,R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p))
    (payGates (⟨R,R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)))
    (payPins (⟨R,R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)))

/-- One level: layout and words of `bodies R i` at the frame's bank and engine. -/
theorem level_body {C₀ n p i : ℕ} (R : Recipe (final C₀ n p)) (hi : i<(final C₀ n p).J)
    (ct : Certified (recipeLevel R i).K) (idn : Bilinear.BaseIdentity R.formula)
    (perm : R.perm=GateFactor.front (final C₀ n p)) :
    let H : ChildFrame C₀ n p i (final C₀ n p) := ⟨R,R.lists i⟩
    Body.Layout H.C (exponent C₀ n p) i (levelBody H (payGates H) (payPins H)) ∧
      Body.Words H.F.bank (eng H) (exponent C₀ n p) i (levelBody H (payGates H) (payPins H)) := by
  intro H
  obtain ⟨w,bl,pl,rec⟩ := payload_spec H hi ct idn rfl perm
  exact level H hi ct idn rfl (payGates H) (payPins H) w bl pl rec

/--
 **LEVELS.** Every level body has the layout and the words `generated` asks for.
`oracle_synthesis_10-12-26.tex:2735`: "a randomised classical compiler constructs a bounded-fan-in
Boolean circuit for one function f". Follows from `RecordLevelBody.level` and `payload_spec`.
-/
theorem levels {C₀ n p : ℕ} (R : Recipe (final C₀ n p))
    (ct : ∀ i<(final C₀ n p).J, Certified (recipeLevel R i).K)
    (idn : Bilinear.BaseIdentity R.formula) (perm : R.perm=GateFactor.front (final C₀ n p)) :
    let b := GateBank.bank (final C₀ n p) (walk C₀ n p) R.lists R.perm
    let E := engine b (ExactQArr.fastKernel R.formula R.hk)
    (∀ i<(final C₀ n p).J, Body.Layout (final C₀ n p) (exponent C₀ n p) i (bodies R i)) ∧
    (∀ i<(final C₀ n p).J, Body.Words b E (exponent C₀ n p) i (bodies R i)) := by
  intro b E
  exact ⟨fun i hi => (level_body R hi (ct i hi) idn perm).1,
    fun i hi => (level_body R hi (ct i hi) idn perm).2⟩

end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile
