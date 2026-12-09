import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPDefs

set_option autoImplicit false

/-!
`iter_inv`: a loop body that, under an invariant, appends `out i` to the output and fits, gives the
run, the invariant and the fit of the whole loop; `iterW_le`: the work of a loop is the sum of the
works of its iterations plus two each.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace G5Iter

theorem iter_inv (f : ℕ → Mem → Mem) (F : ℕ → Mem → Prop) (P : ℕ → Mem → Prop) (out : ℕ → List ℤ) (C : ℕ)
    (hstep : ∀ i m, i < C → P i m → (f i m).buf = m.buf ++ out i ∧ P (i + 1) (f i m) ∧ F i m) :
    ∀ k i m, i + k = C → P i m →
      (iterM f i k m).buf = m.buf ++ (List.range' i k).flatMap out ∧ P (i + k) (iterM f i k m) ∧
        iterF f F i k m
  | 0, i, m, _, hP => by simpa [iterM, iterF] using hP
  | k + 1, i, m, hk, hP => by
    obtain ⟨h1, h2, h3⟩ := hstep i m (by omega) hP
    obtain ⟨a1, a2, a3⟩ := iter_inv f F P out C hstep k (i + 1) (f i m) (by omega) h2
    refine ⟨?_, ?_, h3, a3⟩
    · rw [iterM, a1, h1, List.range'_succ, List.flatMap_cons, List.append_assoc]
    · rw [iterM, show i + (k + 1) = i + 1 + k by omega]; exact a2

theorem iterW_le (f : ℕ → Mem → Mem) (g : ℕ → Mem → ℕ) (w : ℕ → ℕ) (hg : ∀ i m, g i m ≤ w i) :
    ∀ k i m, iterW f g i k m ≤ ∑ j ∈ Finset.range k, (w (i + j) + 2)
  | 0, _, _ => by simp [iterW]
  | k + 1, i, m => by
    rw [iterW, Finset.sum_range_succ']
    have := iterW_le f g w hg k (i + 1) (f i m)
    have e : ∀ j, i + 1 + j = i + (j + 1) := fun j => by omega
    simp only [e] at this
    have := hg i m
    simp only [Nat.add_zero]
    omega

end G5Iter

end LP

end IBC

end LinearQuerySynthesis
