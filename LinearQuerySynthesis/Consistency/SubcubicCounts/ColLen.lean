import LinearQuerySynthesis.Consistency.SubcubicCounts.ColKinds
import LinearQuerySynthesis.Consistency.SubcubicCounts.ColCount
import LinearQuerySynthesis.Consistency.SubcubicCounts.Shape
import LinearQuerySynthesis.Consistency.SubcubicCounts.Decode

/-!
**The column part of a level body is within its budget, without the
certificate.**

`ColKinds.kindsK` bounds `|ColKinds.gates H base| ≤ ColKinds.cost H` only under
`Certified H.F.K`: the certificate is used for exactly one hypothesis of the block theorem
`ColumnKinds.one`, the live array pins `ArrayAtPins … H.chosen` at the block start, which come
from `ChildFrame.parent hi ct`. The gate count of the block does not depend on the array. Here the
hypothesis is supplied without the certificate: by `ColShape.chosen_shape` the pins `H.chosen` have
`outW ≥ 1` wires each, all below the block start, and by `ArrayDecode.exists_arrayAt` every memory
holds some array on such pins. `ColumnKinds.one` is then applied, unchanged, on the demo state.

* `gates_le_cost`: `|ColKinds.gates H (H.base+H.front.length)| ≤ ColKinds.cost H` for every frame
 of `final C₀ n p` and every level `i < J` (no certificate, formula identity or tape).
* `gates_le_explicit`: the same with the explicit budget `6·10^17 Sc^7 (2^n)^2`.
* `gates_quad`: `N^2 poly` with one constant pair for every frame (`ColCount`, stronger).
-/
namespace LinearQuerySynthesis.RandomSubcubic.ColKinds
open SLC Exec WiredProduct WiredChain OracleRecords RecursiveSchedule RecordRoot RecordDispatchStage
open RecordLevelBody ComplexWireChain ComplexFeedbackInput ColumnKinds
set_option synthInstance.maxSize 8192
attribute [-instance] Refined.instEnumPiFin
attribute [local instance] instQ

variable {C₀ n p i : ℕ}

/-- **The column part within its budget, without the certificate.** -/
theorem gates_le_cost (H : ChildFrame C₀ n p i (final C₀ n p)) (hi : i<H.C.J) :
    (gates H (H.base+H.front.length)).length≤cost H := by
  have hi' : i+1≤H.C.J := hi
  have good := ZPhase.zbits_good C₀ n p
  have vals := ZPhase.final_values C₀ n p
  have hp : 7≤H.C.prec := by
    show 7≤(final C₀ n p).prec
    rw [vals.prec]; unfold RecordPrecision.bits; omega
  have hbB : 1≤H.C.Bbits := by
    show 1≤(final C₀ n p).Bbits
    rw [vals.bbits]; unfold RecordPrecision.bits; omega
  have hs0 : 0<H.C.drop (i+1) :=
    (PublicDepth.stage (ScheduledBank.pad (config n p) C₀ n) n i hi).2.2.2.1
  have hb' : H.base+H.front.length=width H.C (exponent C₀ n p) (i+1)+H.front.length := rfl
  obtain ⟨A,hA⟩ := ArrayDecode.exists_arrayAt (base:=H.base+H.front.length) H.F.layout.b
    (ColShape.outW_pos H) H.chosen
    (run (RecordRoot.state H.C (exponent C₀ n p) (i+1)
      ((QArr.ofMat 0,recordTag H.C (i+1) 0,0) : WiredChainOracle.State H.C (i+1))) H.base H.front)
    (fun j l a => ColShape.chosen_shape H j l a)
  exact (one hi' good hp hbB hs0 (H.F.bank.perm i) H.F.layout.b H.F.layout.outW H.F.layout.outW
    H.chosen (keptSpec (exponent C₀ n p) i hi') _ (demo H) H.front _ hb' _ rfl A hA).2.1

/-- **Explicit form.** -/
theorem gates_le_explicit (H : ChildFrame C₀ n p i (final C₀ n p)) (hi : i<H.C.J) :
    (gates H (H.base+H.front.length)).length≤600000000000000000*(ColCount.Sc C₀ n p^7*(2^n)^2) :=
  (gates_le_cost H hi).trans (ColCount.cost_le H hi)

/--  **`N^2 poly` for every frame** (`ColCount` for every formula and tape, stronger). -/
theorem gates_quad (C₀ : ℕ) : ∃ (K : ℝ) (c : ℕ), ∀ (n p r i : ℕ)
    (H : ChildFrame C₀ n p i (final C₀ n p)), i<H.C.J →
    (((gates H (H.base+H.front.length)).length : ℕ) : ℝ) ≤ K*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^c := by
  obtain ⟨K,c,h⟩ := ColCount.cost_quad C₀
  exact ⟨K,c,fun n p r i H hi => (Nat.cast_le.mpr (gates_le_cost H hi)).trans (h n p r i H hi)⟩

end LinearQuerySynthesis.RandomSubcubic.ColKinds
