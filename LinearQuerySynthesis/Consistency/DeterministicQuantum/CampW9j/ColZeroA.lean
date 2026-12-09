import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.RangeA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.ValA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.ColBlkA
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW

/-! # The column stage is `0` off its sites -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace WireCAz

open Bin WireCA

/--  **The new column stage is `0` off its sites** (the interface, proved). -/
theorem col_zeroA_iface {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
    (hA : AddrP.AdmW n p Uin) (a : Fin (OW.width n p r) → ZMod 2)
    (h : ¬ (1 ≤ OW.depthW a ∧ OW.depthW a ≤ Prm.J n ∧ ((OW.kindW a : ℕ) = 0 ∨
      (OW.kindW a : ℕ) = 1 ∨ (OW.kindW a : ℕ) = 4 ∨ (OW.kindW a : ℕ) = 5))) :
    WireCA.GCA n p r Uin a (WireCA.outCA n p r) = 0 := by
  rw [GCA_finv a, GCA_valid_w a hA]
  by_cases hv : OW.depthW a ≤ Prm.J n
  · rw [ite_eq_left hv, one_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [GCA_selv_w a hA (Finset.mem_range.1 hi)]
    by_cases hj : (OW.depthW a : ℤ) = ((i + 1 : ℕ) : ℤ)
    · have hj' : OW.depthW a = i + 1 := by exact_mod_cast hj
      have hk : ¬ ((OW.kindW a : ℕ) = 0 ∨ (OW.kindW a : ℕ) = 1 ∨ (OW.kindW a : ℕ) = 4 ∨
          (OW.kindW a : ℕ) = 5) := fun hk => h ⟨by omega, hv, hk⟩
      rw [ite_eq_right (show ¬ (((OW.kindW a : ℕ) : ℤ) = 0) by omega),
        ite_eq_right (show ¬ (((OW.kindW a : ℕ) : ℤ) = 4) by omega),
        ite_eq_right (show ¬ (((OW.kindW a : ℕ) : ℤ) = 1) by omega),
        ite_eq_right (show ¬ (((OW.kindW a : ℕ) : ℤ) = 5) by omega)]
      ring
    · rw [ite_eq_right hj, zero_mul, zero_mul]
  · rw [ite_eq_right hv, zero_mul]

end WireCAz

end Refined

end LinearQuerySynthesis
