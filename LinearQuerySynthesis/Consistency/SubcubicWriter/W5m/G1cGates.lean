import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cDefs

set_option autoImplicit false

/-! Supporting definitions and lemmas (`powers_length'`, `plan_split'`, `layout_pins'`). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP SLC ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
  ComplexFeedbackFull

theorem powers_length' {d : ℕ} (K : Kernel) (base z o : ℕ) (H : d + d ≤ K.k ^ K.h)
    (A : Port (d + d) (d + d)) (u : ℕ) :
    (ComplexGram.powers K base z o H A u).gs.length = u * K.cost := by
  induction u with
  | zero => simp [ComplexGram.powers]
  | succ u ih =>
    simp only [ComplexGram.powers, List.length_append, ih, gate_length]
    ring

theorem plan_split' {d s : ℕ} (K : Kernel) (base z o e m : ℕ) (R : Ports d s)
    (H : side d s + side d s ≤ K.k ^ K.h) :
    (plan K base z o e m R H).gs =
        gate K base z (route R K.W e z o gSite) (route R K.W e z o pSite) ++
          (ComplexGram.powers K (base + K.cost) z o H (portOf K base H H) (m + 1)).gs ∧
      (plan K base z o e m R H).out = portOf K (base + (m + 1) * K.cost) H H := by
  refine ⟨?_, ?_⟩
  · simp only [plan, gate_length]
  · simp only [plan, gate_length, ComplexGram.powers, powers_length']
    congr 1
    ring

theorem layout_pins' {C : OracleRecords.Config} (L : ComplexFeedbackArrays.Layout C)
    (H : side L.d L.s + side L.d L.s ≤ L.kernel.k ^ L.kernel.h) (V : ℕ) :
    ComplexFeedbackNumerics.Layout.pins L H V =
      fun i j k => outWord L.kernel L.offZ L.z L.o L.e L.m L.b V L.ports H (decide (k ≠ 0)) i j := rfl

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
