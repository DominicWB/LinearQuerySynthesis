import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cChild

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace HornerTwin

open IBC IBC.LP SLC ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
  ComplexFeedbackFull

theorem childPins_twin_concrete : ∃ (T : LProg) (C : ℕ), ∀ (K : Kernel) (d s base z o e m grid V : ℕ)
    (R : Ports d s) (H : side d s + side d s ≤ K.k ^ K.h) (aK : ℕ),
    IsTwin T 13 (fun xs mm => xs = [(K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ), (K.cost : ℤ),
          ((K.p + K.gs.length : ℕ) : ℤ), (d : ℤ), (s : ℤ), (base : ℤ), (e : ℤ), (m : ℤ), (grid : ℤ),
          (V : ℤ), (z : ℤ), (aK : ℤ)] ∧ HeapAt mm aK (encPort K.W (kOut K)))
      (fun _ _ => encAP (fun i j k => outWord K base z o e m grid V R H (decide (k ≠ 0)) i j))
      (fun _ => C * (d * d * (K.W + V + 1) + 1))
      (fun _ => ((K.k ^ K.h + 1) * (K.k ^ K.h + 1) * (K.W + 1) + base + (m + 1) * K.cost + K.p +
        K.gs.length + (m + 1) * (e + e) + grid + V + d + s).size + C) := by
  refine ⟨childP, 62, fun K d s base z o e m grid V R H aK => TW5.weaken
    (childPins_twin_explicit K d s base z o e m grid V R H aK) (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => ?_) (fun _ _ _ _ => by unfold BnV; omega)⟩
  nlinarith [Nat.zero_le (d * d * K.W), Nat.zero_le (d * d * V)]


end HornerTwin
end RandomSubcubic
end LinearQuerySynthesis
