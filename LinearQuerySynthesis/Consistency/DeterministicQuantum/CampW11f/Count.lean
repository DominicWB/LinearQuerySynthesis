import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11f.CountLev
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements

/-! Supporting definitions and lemmas (`LevD_cost`). -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

namespace DPar

open SLC YC

variable (D : DPar)

/-!  ### The counts: Appendix H.5, “Decoding at the requested depth” -/


/--
 **The per-decoder count of Appendix H.5, “Decoding at the requested depth”** ("For the single
decoder the cost is $\mathcal{O}(N^2 L m^2+L m^3)$"): at most `K₁ (s+1)²(L+1)(m+1)² + K₂ (L+1)(m+1)³`
gates, for every word length `W` (no `W` in the count) and all label tables. The term `s² L m²` collects
the eliminations (`∑_j t_j³` field products, `t_j ≤ min(s, L/2^j)`, `∑_j t_j < 2L`), the normalised rows
and the locator values (`s ∑_j t_j² m²`); `L m³` the `∑_j (t_j + 1) ≤ 3L + 1` inversions (`ivBD_cost_sharp`, given `FMulCnt`);
the subtractions of the lower multiplicity bits cost `O(s m ∑_j t_j (j+1)) = O(s m L)` and the final
checks `O(s m ∑_u e_{u+1}) = O(s m L)` (`Refined.sum_eu_lt`, `Refined/BinaryGrid.lean:541`). Extra hypotheses: the register widths of the
binary grid (`heu`, `hes`, as `LIn.heu`, `LIn.hes`; for arbitrary widths the count is unbounded).
-/
theorem LevD_cost (W pg o : ℕ) (heu : ∀ u, D.eu u = Refined.eu D.L (u + 1)) (hes : D.es = estar D.L) :
    ylcost W (D.LevD pg o) ≤
      K1D * ((D.s + 1) ^ 2 * (D.L + 1) * (D.m + 1) ^ 2) + K2D * ((D.L + 1) * (D.m + 1) ^ 3) := by
  refine (D.LevD_cost_gen W pg o (D.sum_eu_of heu) (D.es_le_of hes)).trans ?_
  show _ ≤ 128 * _ + 16 * _
  omega

end DPar

end DecC

end Refined

end LinearQuerySynthesis
