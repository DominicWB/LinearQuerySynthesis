import LinearQuerySynthesis.Consistency.Candidates.TW5.Point2
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point2
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib
import LinearQuerySynthesis.Consistency.RowLayout.W5ag.Lib
import LinearQuerySynthesis.Consistency.TerminalRows.W5ag.Lib

set_option autoImplicit false

/-! # A small kit for twins at one argument list (`PT`) -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5ag

open Exec Gen TW5






section PT3

variable {L : List ℤ} {Q : Mem → Prop}







end PT3

/-! ### Sizes -/



theorem size_le_of_lt_pow {x t : ℕ} (h : x < 2 ^ t) : x.size ≤ t := Nat.size_le.mpr h

/-- `x ≤ A * 2^s` gives `x.size ≤ A.size + s`. -/
theorem size_le_mul_pow {x A s : ℕ} (h : x ≤ A * 2 ^ s) : x.size ≤ A.size + s := by
  apply Nat.size_le.mpr
  calc x ≤ A * 2 ^ s := h
    _ < 2 ^ A.size * 2 ^ s := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self A) (Nat.two_pow_pos s)
    _ = 2 ^ (A.size + s) := (pow_add 2 _ _).symm

theorem lt_two_pow_self' (x : ℕ) : x < 2 ^ x := Nat.lt_two_pow_self

end W5ag

end LP

end IBC

end LinearQuerySynthesis
