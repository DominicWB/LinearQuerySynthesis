import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.G1dSub

set_option autoImplicit false

/-! Supporting definitions and lemmas (`decode_twin_S`, `front_twin_S`, `full_twin_S`, `port_twin_S`, `complete_twin_S`, `completeFlag_twin_S`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

/-- The interface statement `RowsTwin.decode_twin`. -/
def decode_twin_S : Prop := ∃ (T : LProg) (C : ℕ), ∀ (m g K : ℕ) (w : Fin K → ZMod 2) (a : ℕ),
    IsTwin T 4 (fun xs mm => xs = [(m : ℤ), (g : ℤ), (K : ℤ), (a : ℤ)] ∧ HeapAt mm a (encBits w))
      (fun _ _ => encGs (GateFields.decode m g w))
      (fun _ => C * (g + 1) * (K + 1)) (fun _ => (m + 1).size + C)

/-- The interface statement `RowsTwin.Candidate.front_twin`. -/
def front_twin_S : Prop := ∃ (T : LProg) (C : ℕ), ∀ (Cf : Config) (L : WiredRowsCandidate.Layout Cf)
    (m g w₀ : ℕ) (src : ℕ → List ℕ) (aU aP aR : ℕ), CandOK L m g w₀ src →
    IsTwin T 18 (fun xs mm => xs = candArgs L m g w₀ aU aP aR ∧ CandHeap L src aU aP aR mm)
      (fun _ _ => encGtL L.front)
      (fun _ => C * candWork L g) (fun _ => (candNums L w₀ + C * candWork L g).size + C)

/-- The interface statement `RowsTwin.Candidate.full_twin`. -/
def full_twin_S : Prop := ∃ (T : LProg) (C : ℕ), ∀ (Cf : Config) (L : WiredRowsCandidate.Layout Cf)
    (m g w₀ : ℕ) (src : ℕ → List ℕ) (aU aP aR V' : ℕ), CandOK L m g w₀ src →
    IsTwin T 19 (fun xs mm => xs = candArgs L m g w₀ aU aP aR ++ [(V' : ℤ)] ∧ CandHeap L src aU aP aR mm)
      (fun _ _ => encAP fun x y c => WiredScreen.resize (L.full x y c) V')
      (fun _ => C * (candWork L g + L.d * L.d * (V' + 1)))
      (fun _ => (candNums L w₀ + V' + C * (candWork L g + L.d * L.d * (V' + 1))).size + C)

/-- The interface statement `RowsTwin.Candidate.port_twin`. -/
def port_twin_S : Prop := ∃ (T : LProg) (C : ℕ), ∀ (Cf : Config) (L : WiredRowsCandidate.Layout Cf)
    (m g w₀ : ℕ) (src : ℕ → List ℕ) (aU aP aR : ℕ), CandOK L m g w₀ src →
    IsTwin T 18 (fun xs mm => xs = candArgs L m g w₀ aU aP aR ∧ CandHeap L src aU aP aR mm)
      (fun _ _ => encPort L.V L.P)
      (fun _ => C * candWork L g) (fun _ => (candNums L w₀ + C * candWork L g).size + C)

end RowsTwin

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

/-- Proposition `complete_twin_S` for the complete-screen gates twin (proved as `complete_twin'` in `W5ai/CompleteMain.lean`). -/
def complete_twin_S : Prop := ∃ (T : LProg) (C : ℕ), ∀ (K : Kernel) (d base z o u e v c : ℕ)
    (H : d + d ≤ K.k ^ K.h) (A : Port (d + d) (d + d)) (aA aG aT : ℕ),
    (∀ g ∈ K.gs, g.Reads (K.p + K.gs.length)) →
    IsTwin T 14 (fun xs m => xs = [(base : ℤ), (z : ℤ), (o : ℤ), (u : ℤ), (e : ℤ), (v : ℤ), (c : ℤ), (d : ℤ),
          (K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ), (K.gs.length : ℤ), (aA : ℤ), (aG : ℤ), (aT : ℤ)] ∧
        HeapAt m aA (encPort K.W A) ∧ HeapAt m aG (encGtL K.gs) ∧ HeapAt m aT (encPort K.W (kOut K)))
      (fun _ _ => encGtL (WiredScreen.complete K base z o H A u e v c).1)
      (fun _ => C * ((u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length) +
        (d + 1) * (WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) + 1) ^ 2))
      (fun _ => (base + (u + 1) * K.cost + C * (d + 1) *
        (WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) + 1) ^ 2).size +
        6 * u + WiredScreen.gramE e u + C)

/-- Proposition `completeFlag_twin_S` for the complete-screen flag twin (proved as `completeFlag_twin'` in `W5ai/CompleteMain.lean`). -/
def completeFlag_twin_S : Prop := ∃ (T : LProg) (C : ℕ), ∀ (K : Kernel) (d base z o u e v c : ℕ)
    (H : d + d ≤ K.k ^ K.h) (A : Port (d + d) (d + d)) (aA aG aT : ℕ),
    (∀ g ∈ K.gs, g.Reads (K.p + K.gs.length)) →
    IsTwin T 14 (fun xs m => xs = [(base : ℤ), (z : ℤ), (o : ℤ), (u : ℤ), (e : ℤ), (v : ℤ), (c : ℤ), (d : ℤ),
          (K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ), (K.gs.length : ℤ), (aA : ℤ), (aG : ℤ), (aT : ℤ)] ∧
        HeapAt m aA (encPort K.W A) ∧ HeapAt m aG (encGtL K.gs) ∧ HeapAt m aT (encPort K.W (kOut K)))
      (fun _ _ => [(((WiredScreen.complete K base z o H A u e v c).2 : ℕ) : ℤ)])
      (fun _ => C * ((u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length) +
        (d + 1) * (WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) + 1) ^ 3))
      (fun _ => (base + (u + 1) * K.cost + C * (d + 1) *
        (WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) + 1) ^ 3).size +
        6 * u + WiredScreen.gramE e u + C)

end ScreenTwin

namespace FrontTwin

noncomputable section

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

/-- Proposition `make_twin_S` for the candidate-gates twin (proved as `make_twin_explicit` / `make_twin_of` in `W5ac/BMain.lean`). -/
def make_twin_S : Prop := ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU aS : ℕ), FrontOK H →
    IsTwin T 41 (fun xs mm => ∃ (ys : List ℤ) (b j : ℕ), xs = ys ++ [(b : ℤ), (j : ℤ)] ∧
        BuildQ H aK aU aS ys mm ∧ j < H.ds.length)
      (fun xs _ => encGtL (H.F.layout.make (TW5.px xs 39) (H.ds.getD (TW5.px xs 40) 0)).gs)
      (fun _ => C * candW H)
      (fun xs => (frontNum H + TW5.px xs 39 + C * candW H).size + frontLit H + C)

/-- Proposition `lane_twin_S` for the candidate-lane twin (proved as `lane_twin_explicit` / `lane_twin_of` in `W5ac/BMain.lean`). -/
def lane_twin_S : Prop := ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU aS : ℕ), FrontOK H →
    IsTwin T 41 (fun xs mm => ∃ (ys : List ℤ) (b j : ℕ), xs = ys ++ [(b : ℤ), (j : ℤ)] ∧
        BuildQ H aK aU aS ys mm ∧ j < H.ds.length)
      (fun xs _ => encL (ScreenTwin.encLane ((H.F.layout.make (TW5.px xs 39)
        (H.ds.getD (TW5.px xs 40) 0)).lane (H.ds.getD (TW5.px xs 40) 0))))
      (fun _ => C * candW H)
      (fun xs => (frontNum H + TW5.px xs 39 + C * candW H).size + frontLit H + C)

end

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
