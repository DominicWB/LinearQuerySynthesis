import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cGates
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cAlignedTw
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cGather
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cRouteLoop

set_option autoImplicit false

/-! Supporting definitions and lemmas (`powers_length_concrete`, `plan_split_concrete`, `gridRound_twin_concrete`, `aligned_twin_concrete`, `gather_twin_concrete`, `routeG_twin_concrete`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace HornerTwin

open IBC IBC.LP SLC ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
  ComplexFeedbackFull

/-- The kernel powers have `u` kernel products. -/
theorem powers_length_concrete {d : ℕ} (K : Kernel) (base z o : ℕ) (H : d + d ≤ K.k ^ K.h)
    (A : Port (d + d) (d + d)) (u : ℕ) :
    (ComplexGram.powers K base z o H A u).gs.length = u * K.cost := by
  exact powers_length' K base z o H A u

/-- **The feedback plan** is one kernel product of the two routed factors followed by `m + 1` kernel
powers; its output port is the output of the last product. -/
theorem plan_split_concrete {d s : ℕ} (K : Kernel) (base z o e m : ℕ) (R : Ports d s)
    (H : side d s + side d s ≤ K.k ^ K.h) :
    (plan K base z o e m R H).gs =
        gate K base z (route R K.W e z o gSite) (route R K.W e z o pSite) ++
          (ComplexGram.powers K (base + K.cost) z o H (portOf K base H H) (m + 1)).gs ∧
      (plan K base z o e m R H).out = portOf K (base + (m + 1) * K.cost) H H := by
  exact plan_split' K base z o e m R H

/-- **The grid reset** `WiredGridRound.output E b V z ws` of a heap-held word. -/
theorem gridRound_twin_concrete : ∃ (T : LProg) (C : ℕ), ∀ (E b V z : ℕ) (ws : List ℕ) (a : ℕ),
    IsTwin T 6 (fun xs m => xs = [(E : ℤ), (b : ℤ), (V : ℤ), (z : ℤ), (a : ℤ), (ws.length : ℤ)] ∧
        HeapAt m a (encL ws))
      (fun _ _ => encL (WiredGridRound.output E b V z ws))
      (fun _ => C * (V + 1)) (fun _ => (E + b + V).size + C) := by
  refine ⟨gridP, 12, fun E b V z ws a => TW5.weaken (gridRound_twin_explicit E b V z ws a) (fun _ _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => by omega)⟩

/-- **The aligned input array** `ComplexFeedbackInput.aligned e f V z P` (each word of `P` has width
`w`). -/
theorem aligned_twin_concrete : ∃ (T : LProg) (C : ℕ), ∀ (e f V z d w : ℕ) (P : ArrayPins d) (a : ℕ),
    (∀ i j k, (P i j k).length = w) →
    IsTwin T 7 (fun xs m => xs = [(e : ℤ), (f : ℤ), (V : ℤ), (z : ℤ), (d : ℤ), (w : ℤ), (a : ℤ)] ∧
        HeapAt m a (encAP P))
      (fun _ _ => encAP (aligned e f V z P))
      (fun _ => C * (d * d * (V + 1) + 1)) (fun _ => (2 * d * d + e + f + V).size + C) := by
  refine ⟨alignedP, 24, fun e f V z d w P a hw => TW5.weaken (aligned_twin_explicit e f V z d w P a hw)
    (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_) (fun _ _ _ _ => by omega)⟩
  nlinarith [Nat.zero_le (d * d * V)]

/-- **A signed sub-block** `ComplexFeedbackInput.gather P rr cc` by public row and column tables. -/
theorem gather_twin_concrete : ∃ (T : LProg) (C : ℕ), ∀ (d a b W : ℕ) (P : Port (d + d) (d + d))
    (rr : Fin a → Fin d) (cc : Fin b → Fin d) (aP aR aC : ℕ),
    IsTwin T 7 (fun xs m => xs = [(d : ℤ), (a : ℤ), (b : ℤ), (W : ℤ), (aP : ℤ), (aR : ℤ), (aC : ℤ)] ∧
        HeapAt m aP (encPort W P) ∧ HeapAt m aR (encL (List.ofFn fun i => (rr i : ℕ))) ∧
        HeapAt m aC (encL (List.ofFn fun j => (cc j : ℕ))))
      (fun _ _ => encPort W (gather P rr cc))
      (fun _ => C * ((a + 1) * (b + 1) * (W + 1)))
      (fun _ => (4 * (d + 1) * (d + 1) * (W + 1) + a + b).size + C) := by
  refine ⟨gatherP, 60, fun d a b W P rr cc aP aR aC => TW5.weaken (gather_twin_explicit d a b W P rr cc aP aR aC)
    (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_) (fun _ _ _ _ => by omega)⟩
  nlinarith [Nat.zero_le (a * b * W), Nat.zero_le (a * b), Nat.zero_le (a * W), Nat.zero_le (b * W)]

/-- **The first factor** `route R W e z o gSite` of the feedback plan. -/
theorem routeG_twin_concrete : ∃ (T : LProg) (C : ℕ), ∀ (d s W e z o : ℕ) (R : Ports d s) (aA aB aC aD aZ : ℕ),
    IsTwin T 11 (fun xs m => xs = [(d : ℤ), (s : ℤ), (W : ℤ), (e : ℤ), (z : ℤ), (o : ℤ), (aA : ℤ),
          (aB : ℤ), (aC : ℤ), (aD : ℤ), (aZ : ℤ)] ∧ PortsAt m W R aA aB aC aD aZ)
      (fun _ _ => encPort W (route R W e z o gSite))
      (fun _ => C * ((d + s + 1) * (d + s + 1) * (W + 1)))
      (fun _ => (16 * (d + s + 1) * (d + s + 1) * (W + 1) + e).size + C) := by
  refine ⟨routeP siteG, 700, fun d s W e z o R aA aB aC aD aZ => TW5.weaken (routeG_twin_explicit d s W e z o R aA aB aC aD aZ)
    (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => route_work d s W _ (by omega)) (fun _ _ _ _ => by omega)⟩

/-- **The second factor** `route R W e z o pSite` of the feedback plan. -/
theorem routeP_twin_concrete : ∃ (T : LProg) (C : ℕ), ∀ (d s W e z o : ℕ) (R : Ports d s) (aA aB aC aD aZ : ℕ),
    IsTwin T 11 (fun xs m => xs = [(d : ℤ), (s : ℤ), (W : ℤ), (e : ℤ), (z : ℤ), (o : ℤ), (aA : ℤ),
          (aB : ℤ), (aC : ℤ), (aD : ℤ), (aZ : ℤ)] ∧ PortsAt m W R aA aB aC aD aZ)
      (fun _ _ => encPort W (route R W e z o pSite))
      (fun _ => C * ((d + s + 1) * (d + s + 1) * (W + 1)))
      (fun _ => (16 * (d + s + 1) * (d + s + 1) * (W + 1) + e).size + C) := by
  refine ⟨routeP siteP, 700, fun d s W e z o R aA aB aC aD aZ => TW5.weaken (routeP_twin_explicit d s W e z o R aA aB aC aD aZ)
    (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => route_work d s W _ (by omega)) (fun _ _ _ _ => by omega)⟩


end HornerTwin
end RandomSubcubic
end LinearQuerySynthesis
