import LinearQuerySynthesis.RandomSubcubic.RecordRootWidth
import LinearQuerySynthesis.RandomSubcubic.WiredPhaseShape
/-! Costs of the ABI and both public address divisions. These bounds are
worst case and have no hidden table indexed by a register value. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordRoot
noncomputable section
open OracleRecords RecursiveSchedule WiredPhaseAddressIndex

theorem phase_work {C : Config} [NeZero C.Q] (src : WiredPhaseAddress.Source C) (hi : src.i<C.J)
    (hU : src.U≤AssembledBit.W C) : src.d≤AssembledBit.W C+1 := by
  have r := (card_mono C (i:=src.i+1) (j:=C.J) hi).trans (AssembledBit.caps C).2.2.2.1
  have le : (card C (src.i+1)).size≤AssembledBit.D C+1 := by
    apply Nat.size_le.mpr
    exact r.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have caps := size_caps C src.i
  have wd : AssembledBit.D C+1≤AssembledBit.W C := by unfold AssembledBit.W SignedDivision.width;omega
  exact Nat.succ_le_succ (max_le (max_le hU (caps.2.trans (le.trans wd))) (caps.1.trans (le.trans wd)))

theorem ports_bound {C₀ n p i : ℕ} (hi : i≤(final C₀ n p).J) :
    let C := final C₀ n p
    cap (dim C i) (AssembledBit.W C) (exponent C₀ n p i) ≤
      2+2*(11*(Acap C₀ n p+1)+1)+2*(2^n)*(2^n)*(ComplexStageSchedule.U n p+4) := by
  let C := final C₀ n p
  have d : dim C i≤2^n := (PublicDepth.dim_eq n i hi).trans_le (PublicDepth.bounded ..)
  have sh := (sched_address C₀ n p).2
  have g := grid_le (C₀:=C₀) (n:=n) (p:=p) hi
  dsimp only
  rw [length_formula]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 sh) 2)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 d) d) (Nat.add_le_add_right g 4))

end
end LinearQuerySynthesis.RandomSubcubic.RecordRoot
