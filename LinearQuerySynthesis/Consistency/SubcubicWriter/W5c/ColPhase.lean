import LinearQuerySynthesis.RandomSubcubic.RecordColumnLiveFloors
import LinearQuerySynthesis.RandomSubcubic.RecordColumnRead
import LinearQuerySynthesis.RandomSubcubic.RecordTerminalStack
import LinearQuerySynthesis.Consistency.SubcubicCounts.ColPhase

/-! Supporting definitions and lemmas (`angleIdx_zero`, `part_fraction`). -/
namespace LinearQuerySynthesis.RandomSubcubic.ColumnWords
open SLC Exec FbC TermS WiredProduct RecordTerminalJobs RecordColumnMass

/-! ### The phase residue of zero -/



/-- `angleIdx p b 0 = 0`: the phase residue of a zero amplitude is the record's zero phase. -/
theorem angleIdx_zero (prec b : ℕ) (hb : 1 ≤ b) : angleIdx prec b 0 = 0 := by
  rw [angleIdx,angleFloor_zero prec (b+1) (by omega)]
  have h1 := Nat.one_le_two_pow (n:=b+1)
  rw [Nat.sub_add_cancel h1,pow_succ,Nat.mul_div_cancel _ (by norm_num),Nat.mod_self]





/-! ### The column phases on live pins -/


section
variable (L k w prec bB base zp : ℕ) (r : ℕ → Fin k → ℕ → List ℕ)

end


private theorem part_fraction {s k : ℕ} (b : ℕ) (Z X : QArr s s) (C : QArr s k) (i : Fin s)
    (j : ℕ) (a : Fin k) (q : ℕ) : ((partZ b Z X C i j a q:ℤ):ℚ)/2^b =
    part q ((colRow b Z X C i (j+1)).get 0 a) := by
  apply div_eq_iff (by positivity : (2:ℚ)^b≠0) |>.mpr
  apply Exec.numQ_eq
  unfold colRow pathOut
  rw [QArr.get_ofMat]
  unfold rndM part rndC
  split <;> exact den_rndQ_dvd _ _






end LinearQuerySynthesis.RandomSubcubic.ColumnWords

