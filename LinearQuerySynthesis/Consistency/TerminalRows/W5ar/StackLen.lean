import LinearQuerySynthesis.Consistency.TerminalRows.W5an.G3eSub
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Leaf4
set_option autoImplicit false

/-! Supporting definitions and lemmas (`muxOut_length_min`, `emit_out_length`, `loc_length`, `row_length`, `K₂_le_width`, `circuit_out_length`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace E3

open SLC

/-- `muxOut` pairs the two words up to the shorter one. -/
theorem muxOut_length_min : ∀ (k : ℕ) (as bs : List ℕ),
    (SLC.muxOut k as bs).length = min as.length bs.length
  | k, _ :: as, _ :: bs => by
    simp only [SLC.muxOut, List.length_cons, muxOut_length_min (k + 3) as bs]; omega
  | _, [], bs => by simp [SLC.muxOut]
  | _, _ :: _, [] => by simp [SLC.muxOut]

/-- A lookup table whose rows all have width `w` outputs a word of width `w`. -/
theorem emit_out_length (w : ℕ) : ∀ (as : List ℕ) (b : ℕ) (row : ℕ → List ℕ),
    (∀ i, (row i).length = w) → (RecordTerminalTable.emit b row as).out.length = w
  | [], b, row, h => by simpa [RecordTerminalTable.emit] using h 0
  | z :: zs, b, row, h => by
    simp only [RecordTerminalTable.emit]
    rw [muxOut_length_min, emit_out_length w zs _ _ (fun i => h (2 * i + 1)),
      emit_out_length w zs _ _ (fun i => h (2 * i))]
    exact min_self w

/-- The payload word of one record job has the payload width. -/
theorem loc_length (a Q B base : ℕ) :
    (RecordTerminalBatch.loc a Q B base).length = RecordTerminalPayload.width a := by
  simp [RecordTerminalBatch.loc, RecordTerminalPayload.out, ConnTwin.wout_length]

/-- A record row has `K₁ + K₂` pins when `K₂` is at most the payload width. -/
theorem row_length (first : Bool) (a d Q B K₁ K₂ base z o k : ℕ) (hK : K₂ ≤ RecordTerminalPayload.width a) :
    (RecordTerminalWriter.row first a d Q B K₁ K₂ base z o k).length = K₁ + K₂ := by
  simp only [RecordTerminalWriter.row, List.length_append, List.length_take, loc_length]
  cases first <;> simp [RecordTerminalWriter.labelPins, Nat.min_eq_left hK]

/-- The terminal's field exponent dominates `K₂`, so `K₂` is at most the payload width. -/
theorem K₂_le_width (C : OracleRecords.Config) :
    C.K₂ ≤ RecordTerminalPayload.width (RecordTerminalLeaf.fexp C) := by
  simp only [RecordTerminalPayload.width, RecordTerminalLeaf.fexp]; omega

/-- **The output length of the terminal stack** for any field exponent `a` with `K₂ ≤ width a`. -/
theorem circuit_out_length (s : RecordTerminalFront.Params) (a K₁ K₂ base z o q₁ q₂ : ℕ)
    (ps : ℕ → List ℕ) (Ts Ns : List ℕ) (hK : K₂ ≤ RecordTerminalPayload.width a) :
    (RecordTerminalStack.circuit s a K₁ K₂ base z o q₁ q₂ ps Ts Ns).out.length = K₁ + K₂ := by
  simp only [RecordTerminalStack.circuit, RecordTerminalPort.connector, RecordTerminalRead.published,
    RecordTerminalWriter.circuit, RecordTerminalMux.write, SelectArray.select, SelectArray.extend]
  rw [muxOut_length_min, muxOut_length_min, emit_out_length (K₁ + K₂) _ _ _ (fun i => row_length _ _ _ _ _ _ _ _ _ _ _ hK),
    emit_out_length (K₁ + K₂) _ _ _ (fun i => row_length _ _ _ _ _ _ _ _ _ _ _ hK), List.length_replicate]
  simp

/--  **(e3) The stack has `K₁ + K₂` output wires**. -/
theorem stack_out_length (C : OracleRecords.Config) (es : ℕ → ℕ) (base z o q₁ q₂ : ℕ)
    (ps : ℕ → List ℕ) (Ts Ns : List ℕ) :
    (RecordTerminalStack.circuit (RecordTerminalLeaf.prm C es) (RecordTerminalLeaf.fexp C) C.K₁ C.K₂
      base z o q₁ q₂ ps Ts Ns).out.length = C.K₁ + C.K₂ :=
  circuit_out_length _ _ _ _ _ _ _ _ _ _ _ _ (K₂_le_width C)

 
/-! ### Word widths of the front -/

theorem frontF_len (s : RecordTerminalFront.Params) (base j : ℕ) : (s.F base j).length = s.wf := by
  simp [RecordTerminalFront.Params.F, RecordTerminalJobs.Op.out, RecordTerminalFront.Params.floorOp,
    RecordTerminalJobs.floors, WiredTerminalFloor.out, ConnTwin.wout_length]

theorem frontA_len (s : RecordTerminalFront.Params) (base k : ℕ) :
    (s.A base k).length = WiredTerminalPhase.width s.M s.prec s.b := by
  simp [RecordTerminalFront.Params.A, RecordTerminalJobs.Op.out, RecordTerminalFront.Params.phaseOp,
    RecordTerminalJobs.phases, WiredTerminalPhase.out, ConnTwin.wout_length]

end E3

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis

