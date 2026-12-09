import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2PayA

set_option autoImplicit false

/-!
`GateFactor.front C i = frontPerm (dim C i) (drop (i+1))` keeps the internal rows first: as a table
(`encPerm`), entry `t < k` is `s + t` and entry `k + t` is `t` (`k = dim C i`, `s = drop (i+1)`). The
body twin writes it with two of the progressions (`affine_twin`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open IBC IBC.LP SLC TwinRC GateTwin OracleRecords

/-- The table of `frontPerm k s`. -/
theorem encPerm_front_nat (k s : ℕ) :
    ((List.finRange (k + s)).map fun t =>
      (((finSumFinEquiv (frontPerm k s (finSumFinEquiv.symm t)) : Fin (k + s)) : ℕ) : ℤ)) =
    encL ((List.range k).map fun t => s + 1 * t) ++ encL ((List.range s).map fun t => 0 + 1 * t) := by
  apply List.ext_getElem
  · simp [encL]
  · intro t h1 h2
    simp only [List.length_map, List.length_finRange] at h1
    simp only [List.getElem_map, List.getElem_finRange]
    by_cases ht : t < k
    · rw [List.getElem_append_left (by simp [encL]; exact ht)]
      simp only [encL, List.getElem_map, List.getElem_range]
      show ((finSumFinEquiv (frontPerm k s (finSumFinEquiv.symm (Fin.castAdd s ⟨t, ht⟩))) : ℕ) : ℤ) = _
      rw [finSumFinEquiv_symm_apply_castAdd, frontPerm_kept k s ⟨t, ht⟩]
      push_cast; ring
    · have hk : k ≤ t := by omega
      rw [List.getElem_append_right (by simp [encL]; omega)]
      simp only [encL, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      have e : (⟨t, h1⟩ : Fin (k + s)) = Fin.natAdd k ⟨t - k, by omega⟩ := Fin.ext (by simp; omega)
      show ((finSumFinEquiv (frontPerm k s (finSumFinEquiv.symm (⟨t, h1⟩ : Fin (k + s)))) : ℕ) : ℤ) = _
      rw [e, finSumFinEquiv_symm_apply_natAdd, frontPerm_internal k s ⟨t - k, by omega⟩]
      push_cast; ring

theorem encPerm_front (C : Config) (i : ℕ) :
    encPerm (GateFactor.front C i) =
      encL ((List.range (dim C i)).map fun t => C.drop (i+1) + 1 * t) ++
        encL ((List.range (C.drop (i+1))).map fun t => 0 + 1 * t) :=
  encPerm_front_nat (dim C i) (C.drop (i+1))

end BodyTwin

end RandomSubcubic

end LinearQuerySynthesis
