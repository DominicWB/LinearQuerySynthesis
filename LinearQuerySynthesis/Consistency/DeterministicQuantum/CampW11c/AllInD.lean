import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11c.OkD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.AllInDW

/-!
# The blocks of `LevD` fit the word length

* `DecC.DPar.LIn.LevD_allIn`: from `LIn.hW` (`XL² < 2^{W-1}`), `LIn.hEu` (`e_{u+1} ≤ e_*`), and the
  width lemma `DecC.DPar.LevD_allInW` imported from `CampW11z.AllInDW` (using gadget output-length bounds
  from `CampW11z.Gd`).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace YC

open SLC XC


end YC

namespace DecC

namespace DPar

open SLC XC YC

variable {D : DPar}


end DPar

end DecC

end Refined

end LinearQuerySynthesis

/-! ## Section definitions (`LevD_allIn`) -/

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

namespace DPar

open SLC YC

variable (D : DPar)

namespace LIn

variable {D} {n pg o : ℕ} {G : ℕ → ℤ} {z : BGrid D.L (fieldDeg n)}

/--
 **The blocks fit the word length**: every block reads bits below `W` and has fewer
than `W` outputs (all widths are at most `L + 1 + size s`, `< W` by `LIn.hW`).
-/
theorem LevD_allIn (S : D.LIn n pg o G z) : ∀ y ∈ D.LevD pg o, y.AllIn D.W G ∧ y.Pre G := by
  have hXL : D.XL = D.s * 2 ^ (D.L + 1) + 2 ^ D.es + D.L * D.m + D.L + D.m + 4 := rfl
  have hW' : D.XL * D.XL < 2 ^ (D.W - 1) := by exact_mod_cast S.hW
  have hX4 : 4 ≤ D.XL := by rw [hXL]; exact Nat.le_add_left _ _
  have hA : D.s * 2 ^ (D.L + 1) + D.L ≤ D.XL := by
    rw [hXL]; generalize D.s * 2 ^ (D.L + 1) = A; generalize 2 ^ D.es = B; omega
  have hB : 2 ^ D.es ≤ D.XL := by
    rw [hXL]; generalize D.s * 2 ^ (D.L + 1) = A; generalize 2 ^ D.es = B; omega
  have hX : D.XL < 2 ^ (D.W - 1) := lt_of_le_of_lt (Nat.le_mul_self _) hW'
  have h1 : 1 < D.W := by
    by_contra hc
    have e : D.W - 1 = 0 := by omega
    rw [e, pow_zero] at hX
    omega
  have hb : D.bS < D.W := by
    have := Nat.size_le.2 (lt_of_le_of_lt hA hX)
    show Nat.size (D.s * 2 ^ (D.L + 1) + D.L) < D.W
    omega
  have hes : D.es < D.W - 1 := by
    by_contra hc
    have := Nat.pow_le_pow_right (show 2 > 0 by norm_num) (not_lt.1 hc)
    exact lt_irrefl _ (lt_of_le_of_lt (this.trans hB) hX)
  exact LevD_allInW h1 hb (by omega) (fun u hu => lt_of_le_of_lt (S.hEu u hu) (by omega)) G

end LIn

end DPar

end DecC

end Refined

end LinearQuerySynthesis
