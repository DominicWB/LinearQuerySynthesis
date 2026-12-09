import LinearQuerySynthesis.Consistency.SubcubicCounts.Levels
import LinearQuerySynthesis.Consistency.SubcubicCounts.Terminal
import LinearQuerySynthesis.Consistency.SubcubicCounts.FrontCount
import LinearQuerySynthesis.Consistency.SubcubicCounts.TermCountM
import LinearQuerySynthesis.Consistency.SubcubicCounts.PayloadCount
import LinearQuerySynthesis.RandomSubcubic.RecordCostLedger

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.MGateCount` (`sum_le`, `body_le`, `file`, `gates_le`). -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

attribute [local instance] instQ

namespace GateCount


/-- Eight-way read and step overhead per level, summed (pure arithmetic). -/
theorem sum_le (J K W : ℕ) (st bd fr py wd : ℕ → ℕ)
    (h₁ : ∀ i<J, st i ≤ bd i+4*W+2+(9+6*K)) (h₂ : ∀ i<J, bd i ≤ fr i+py i+21*K) :
    ∑ i ∈ Finset.range J, (st i+wd i+1+3*K) ≤
      ∑ i ∈ Finset.range J, (fr i+py i+wd i+(30*K+4*W+12)) :=
  Finset.sum_le_sum fun i hi => by
    have a := h₁ i (Finset.mem_range.mp hi)
    have b := h₂ i (Finset.mem_range.mp hi)
    omega

section
variable {x : ℝ} (f : Fixed x) (cf S C₀ n p : ℕ)
  (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix)

/-- One level body has at most front + payload + `21 K` gates (the eight-way read). -/
theorem body_le (i : ℕ) (hi : i<(final C₀ n p).J)
    (ct : Certified (frame f cf S C₀ n p X tape i).F.K) :
    (bodies (recipe f cf S C₀ n p X tape) i).code.length ≤
      (frame f cf S C₀ n p X tape i).front.length+(payGates (frame f cf S C₀ n p X tape i)).length+
        21*AssembledBit.K (final C₀ n p) := by
  let H := frame f cf S C₀ n p X tape i
  obtain ⟨wp,pb,pl,-⟩ := payload_spec H hi ct (PayCount.pc_idn f) rfl rfl
  obtain ⟨wf,-⟩ := H.parent hi ct _ (demo H)
  exact (read (C:=final C₀ n p) (exponent C₀ n p) i H.front (payGates H) H.active H.flag H.winner
    H.fullChild (payPins H) (QArr.ofMat 0,recordTag (final C₀ n p) (i+1) 0,0) wf wp pb pl).2.1

/-- **The randomised oracle file.** `RecordDispatchStage.published` for the bank, level bodies
and terminal of `recipe`: the gate list is well formed, its length is bounded by the level count,
each level step adds at most `4W+2+9+6K` gates to its body, and evaluating the written file at an
address returns `PhysicalBank.oracle` (the oracle of `JointOutputSchedule.event`) at the cost of
`EvaluateBit.correct_cost`. -/
theorem file (fits : StageWidths.Fits (exponent C₀ n p (final C₀ n p).J) 2 X.get)
    (ct : ∀ i<(final C₀ n p).J, Certified (frame f cf S C₀ n p X tape i).F.K) :
    let C := final C₀ n p
    let es := exponent C₀ n p
    let R := recipe f cf S C₀ n p X tape
    let gs := gateList C es X (bodies R) (terminal R)
    let g := gs.length
    let w := EvaluateBit.width (AssembledBit.K C+AssembledBit.A C) g
    WF (AssembledBit.K C+AssembledBit.A C) gs ∧
    g≤count (width C es) (AssembledBit.K C) (stages C es (bodies R)) (terminal R) C.J+width C es C.J+7+
      AssembledBit.W C+132*(AssembledBit.W C)^2+2*AssembledBit.K C+2 ∧
    (∀ i<C.J, (stages C es (bodies R) i).code.length≤
      (bodies R i).code.length+4*(AssembledBit.W C)+2+(9+6*(AssembledBit.K C))) ∧
    ∀ a, let ans := EvaluateBit.evaluate w g (encoded C es X (bodies R) (terminal R)).val (PublishedBit.cells a)
      ans.val=PhysicalBank.oracle C (walk C₀ n p) (ScheduledBank.seedBits C₀ n) X tape a ∧
      ans.cost≤(AssembledBit.K C+AssembledBit.A C+g+4)*cB w+g*(1024*(w+1)^3) := by
  intro C es R gs g w
  obtain ⟨hl,hw⟩ := levels R ct (PayCount.pc_idn f) rfl
  obtain ⟨ht,leaf⟩ := terminal_spec R
  obtain ⟨wf,cnt,-,-,-,ev⟩ := published (sch:=R.formula) (hk:=R.hk)
    (GateBank.bank C (walk C₀ n p) R.lists R.perm) es X fits (bodies R) (terminal R) ht hl leaf hw
  refine ⟨wf,cnt,fun i hi => ((bodies R i).assembled _ _ es i (hl i hi) (hw i hi)).2.1,fun a => ?_⟩
  obtain ⟨v,c⟩ := ev a
  exact ⟨v.trans (congrFun (PhysicalBank.fast_oracle R.formula (PayCount.pc_idn f) R.hk (walk C₀ n p)
    (ScheduledBank.seedBits C₀ n) X tape) a),c⟩

/-- **Gate count of the file, level by level** (natural numbers): terminal, then per level the
front, the payload, the state width and `30K+4W+12` gates of read, tag tests, step and link,
then the root port and the root/front overhead of `AssembledBit.emit`. -/
theorem gates_le (fits : StageWidths.Fits (exponent C₀ n p (final C₀ n p).J) 2 X.get)
    (ct : ∀ i<(final C₀ n p).J, Certified (frame f cf S C₀ n p X tape i).F.K) :
    (gateList (final C₀ n p) (exponent C₀ n p) X (bodies (recipe f cf S C₀ n p X tape))
        (terminal (recipe f cf S C₀ n p X tape))).length ≤
      (terminal (recipe f cf S C₀ n p X tape)).code.length+
      ∑ i ∈ Finset.range (final C₀ n p).J,
        ((frame f cf S C₀ n p X tape i).front.length+(payGates (frame f cf S C₀ n p X tape i)).length+
          width (final C₀ n p) (exponent C₀ n p) i+
          (30*AssembledBit.K (final C₀ n p)+4*AssembledBit.W (final C₀ n p)+12))+
      (width (final C₀ n p) (exponent C₀ n p) (final C₀ n p).J+
        (9+AssembledBit.W (final C₀ n p)+132*(AssembledBit.W (final C₀ n p))^2+2*AssembledBit.K (final C₀ n p))) := by
  obtain ⟨-,cnt,st,-⟩ := file f cf S C₀ n p X tape fits ct
  rw [RecordCostLedger.counts] at cnt
  have s := sum_le (final C₀ n p).J (AssembledBit.K (final C₀ n p)) (AssembledBit.W (final C₀ n p))
    (fun i => (stages (final C₀ n p) (exponent C₀ n p) (bodies (recipe f cf S C₀ n p X tape)) i).code.length)
    (fun i => (bodies (recipe f cf S C₀ n p X tape) i).code.length)
    (fun i => (frame f cf S C₀ n p X tape i).front.length)
    (fun i => (payGates (frame f cf S C₀ n p X tape i)).length)
    (fun i => width (final C₀ n p) (exponent C₀ n p) i) st
    (fun i hi => body_le f cf S C₀ n p X tape i hi (ct i hi))
  omega

end
end GateCount
end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile
