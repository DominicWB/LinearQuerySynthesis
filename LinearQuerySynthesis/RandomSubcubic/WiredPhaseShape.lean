import LinearQuerySynthesis.RandomSubcubic.WiredPhaseAddressIndex

/-! The public divisor and the coordinate bit count fit in the size of the
current register cardinality. A large register span costs its bit length. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredPhaseAddressIndex
open OracleRecords

theorem size_caps (C : Config) [NeZero C.Q] (i : ℕ) :
    (divisor C i).size≤(card C (i+1)).size ∧ C.K*(C.L+1)≤(card C (i+1)).size := by
  let top := Enum.card ((Fin (dim C i) ⊕ Fin (C.drop (i+1))) ⊕ Fin C.L)
  let B := C.K*(C.L+1)
  have topPos : 0<top := by
    let x : ((Fin (dim C i) ⊕ Fin (C.drop (i+1))) ⊕ Fin C.L) :=
      Sum.inl (Sum.inl ⟨0,dimR_pos C.drop C.positive i⟩)
    exact (Nat.zero_le _).trans_lt (Enum.equiv x).isLt
  have factor : card C (i+1) = top * 2^B * divisor C i := by
    change count C i * card C i=_
    have gc : Enum.card (Grid (2^C.K) C.L) = 2^B := by
      change (2^C.K)*(2^C.K)^C.L = _
      rw [show 2^B = ((2:ℕ)^C.K)^(C.L+1) by exact Nat.pow_mul ..,pow_succ];ring
    simp only [count,Reg,EncReg,divisor,low,Enum.card_prod,top] at *
    rw [←gc]
    ring
  have dp := positive C i
  have p : 0<2^B := Nat.two_pow_pos _
  constructor
  · apply Nat.size_le_size
    rw [factor]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos topPos p)
  · have le : 2^B ≤ card C (i+1) := by
      rw [factor]
      exact (Nat.le_mul_of_pos_left _ topPos).trans (Nat.le_mul_of_pos_right _ dp)
    have h := Nat.size_le_size le
    rw [Nat.size_pow] at h
    exact (Nat.le_succ _).trans h

end LinearQuerySynthesis.RandomSubcubic.WiredPhaseAddressIndex
