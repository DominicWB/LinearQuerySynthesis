import LinearQuerySynthesis.Consistency.SubcubicCounts.Defs
import LinearQuerySynthesis.Consistency.SubcubicCounts.Parts
import LinearQuerySynthesis.Consistency.SubcubicCounts.ColKinds

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.Payload` (`rowQ`, `colPart`, `payWith`, `payPart`, `payGates`, `payPins`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent RecordPayload
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

attribute [local instance] instQ

/-- The row precision exponent of the scheduled configuration (`C.Q = 2^rowQ n p`). -/
abbrev rowQ (n p : ℕ) : ℕ := 2*RecordPrecision.bits (precision n p)

section
variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

/-- Column payload part `colPart` (record kinds 0, 1, 4, 5). -/
def colPart : Part :=
  ⟨ColKinds.gates H,ColKinds.pins H,ColKinds.cost H,fun k => decide (k=0 ∨ k=1 ∨ k=4 ∨ k=5)⟩

/-- A column part `Q`, then P2, then P1. -/
def payWith (Q : Part) : Part :=
  Q.seq ((p2 H.C (exponent C₀ n p) i (rowQ n p)).seq (p1 H.C (exponent C₀ n p) i))

/-- The payload part of a level: P7, then P2, then P1. -/
def payPart : Part := payWith H (colPart H)

/-- Units PAY-*: the payload gates of one level, appended after `H.front`. -/
def payGates : List Gt := (payPart H).gates (H.base+H.front.length)

/-- Units PAY-*: the eight payload pin lists of one level. -/
def payPins : Fin 8 → List ℕ := (payPart H).pins (H.base+H.front.length)

/-- Auxiliary specification `payCost`. -/
def payCost : ℕ :=
  ColKinds.cost H+(RecordRowKinds.blockCost H.C i (rowQ n p)+PermKinds.cost H.C (exponent C₀ n p) i)

/-- A column part serving kinds 0, 1, 4, 5 completes the eight kinds. -/
theorem payWith_owns (Q : Part) (hQ : ∀ k : Fin 8, (k=0 ∨ k=1 ∨ k=4 ∨ k=5) → Q.owns k=true)
    (k : Fin 8) : (payWith H Q).owns k=true := by
  have e : (payWith H Q).owns k=(Q.owns k || (decide (k=2) || decide (k=3) || (decide (k=6) || decide (k=7)))) := rfl
  rw [e]
  fin_cases k <;> simp [hQ]

theorem payPart_owns (k : Fin 8) : (payPart H).owns k=true :=
  payWith_owns H (colPart H) (fun _ hk => decide_eq_true hk) k
end

/-- Auxiliary specification `payWith_at`. -/
theorem payWith_at {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (hi : i<H.C.J)
    (perm : H.recipe.perm=GateFactor.front (final C₀ n p)) (Q : Part)
    (hQ : Q.At H.F.bank (eng H) (exponent C₀ n p) i H.front (H.base+H.front.length)) :
    (payWith H Q).At H.F.bank (eng H) (exponent C₀ n p) i H.front (H.base+H.front.length) := by
  have hb : H.base=width H.C (exponent C₀ n p) (i+1) := rfl
  have h0 : H.base+H.front.length=width H.C (exponent C₀ n p) (i+1)+H.front.length := by rw [hb]
  have hp : H.F.bank.perm i=GateFactor.front H.C i := congrFun perm i
  have h1 : H.base+H.front.length+(Q.gates (H.base+H.front.length)).length=
      width H.C (exponent C₀ n p) (i+1)+(H.front++Q.gates (H.base+H.front.length)).length := by
    rw [List.length_append,←Nat.add_assoc,←h0]
  have h2 := p2_at H.F.bank (eng H) (exponent C₀ n p) i (rowQ n p) hi (RecordRowKinds.pub_final C₀ n p i hi)
    _ _ h1
  have h3 : H.base+H.front.length+(Q.gates (H.base+H.front.length)).length+
      ((p2 H.C (exponent C₀ n p) i (rowQ n p)).gates
        (H.base+H.front.length+(Q.gates (H.base+H.front.length)).length)).length=
      width H.C (exponent C₀ n p) (i+1)+
        (H.front++Q.gates (H.base+H.front.length)++
          (p2 H.C (exponent C₀ n p) i (rowQ n p)).gates
            (H.base+H.front.length+(Q.gates (H.base+H.front.length)).length)).length := by
    rw [List.length_append,←Nat.add_assoc,←h1]
  have h4 := p1_at H.F.bank (eng H) (exponent C₀ n p) i hi hp _ _ h3
  exact seq_at h0 hQ (seq_at h1 h2 h4)

/-- The payload part placed right after `H.front`, from the three units. -/
theorem payPart_at {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (hi : i<H.C.J)
    (ct : Certified H.F.K) (idn : Bilinear.BaseIdentity H.recipe.formula)
    (rows : H.ds=H.F.bank.codes i) (perm : H.recipe.perm=GateFactor.front (final C₀ n p)) :
    (payPart H).At H.F.bank (eng H) (exponent C₀ n p) i H.front (H.base+H.front.length) := by
  refine payWith_at H hi perm (colPart H) ?_
  obtain ⟨w,c,kk⟩ := ColKinds.kinds H hi ct idn rows perm _ rfl
  exact ⟨w,c,fun k hk => kk k (of_decide_eq_true hk)⟩

/--
 **PAY.** The payload block is well formed and carries the eight record words.
Appendix J.3, “Full cost and coherent execution”: "one requested encoder column takes O(L) matrix-vector
products on d rows... Selecting the input column, calculating its interval masses, and looking
up the requested preparation data by a bounded scan each fit d^2 poly(n+p)".
Hypotheses: `hi` level range; `ct` is produced by `ComplexStageExponent.linked` for the fixed formula;
`idn` by `Bilinear.base_of_certificate`; `perm` and `rows` hold for `recipe` by `rfl`.
-/
theorem payload_spec {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (hi : i<H.C.J)
    (ct : Certified H.F.K) (idn : Bilinear.BaseIdentity H.recipe.formula)
    (rows : H.ds=H.F.bank.codes i) (perm : H.recipe.perm=GateFactor.front (final C₀ n p)) :
    WF (H.base+H.front.length) (payGates H) ∧
    (∀ j, Below (H.base+H.front.length+(payGates H).length) (payPins H j)) ∧
    (∀ j, (payPins H j).length=AssembledBit.K H.C) ∧
    PayloadWords H.F.bank (eng H) (exponent C₀ n p) i (H.front++payGates H) (payPins H) := by
  exact payload (payPart_owns H) (payPart_at H hi ct idn rows perm)

/-- **Explicit length bound (P8).** The payload block has at most `payCost H` gates. -/
theorem payGates_length {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (hi : i<H.C.J)
    (ct : Certified H.F.K) (idn : Bilinear.BaseIdentity H.recipe.formula)
    (rows : H.ds=H.F.bank.codes i) (perm : H.recipe.perm=GateFactor.front (final C₀ n p)) :
    (payGates H).length≤payCost H :=
  (payPart_at H hi ct idn rows perm).2.1

end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile
