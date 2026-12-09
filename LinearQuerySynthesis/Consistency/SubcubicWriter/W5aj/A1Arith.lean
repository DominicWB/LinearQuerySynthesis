import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aj.A1Pure

set_option autoImplicit false

/-!
Generic facts used to check the work and fit hypotheses of `pre_pt` for the scheduled configuration:
polynomial monotonicity (`le_XE`), the quotient width (`dval_le`), the phase work (`phWork_le`), sizes
(`size_le_of_le`, `fit_of_le`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

namespace A1

open IBC IBC.LP

theorem le_XE (a k : ℕ) {X E : ℕ} (hX : 1 ≤ X) (hE : 1 ≤ E) (hk : k ≤ 8) : a * E ^ k ≤ a * X * E ^ 8 :=
  calc a * E ^ k ≤ a * E ^ 8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hE hk)
    _ ≤ a * X * E ^ 8 := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right a hX)

theorem dval_le {W K L m E : ℕ} (hE : 1 ≤ E) (hW : W ≤ E) (hK : K ≤ E) (hL : L + 1 ≤ E) (hm : m.size ≤ E) :
    dval W K L m + 1 ≤ 5 * E ^ 2 := by
  have h1 : K * (L + 1) ≤ E * E := Nat.mul_le_mul hK hL
  have h2 : E ≤ E * E := Nat.le_mul_of_pos_left E hE
  have h3 : dval W K L m ≤ W + K * (L + 1) + m.size + 1 := by unfold dval; omega
  rw [pow_two]
  omega

theorem phWork_le (A : WiredPhase.Layout) {E : ℕ} (hL : A.L + 1 ≤ E) (hK : A.K + 1 ≤ E) (he : A.e + 1 ≤ E) :
    FrontTwin.phWork A ≤ 27436 * (A.s + 1) ^ 2 * E ^ 4 := by
  have hsz : (A.L + 2).size ≤ A.L + 2 := Nat.size_le.2 Nat.lt_two_pow_self
  have hW : A.W + 1 ≤ 18 * E := by
    show (A.L + 2).size + 2 * A.K + 3 * A.e + 10 + 1 ≤ 18 * E
    omega
  have hW3 : (A.W + 1) ^ 3 ≤ (18 * E) ^ 3 := Nat.pow_le_pow_left hW 3
  have hLK : A.L + A.K + 2 ≤ 2 * E := by omega
  unfold FrontTwin.phWork
  calc (A.s + 1) ^ 2 * (A.L + A.K + 2) * (A.W + 1) ^ 3 ≤ (A.s + 1) ^ 2 * (2 * E) * (18 * E) ^ 3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hLK) hW3
    _ = 11664 * (A.s + 1) ^ 2 * E ^ 4 := by ring
    _ ≤ 27436 * (A.s + 1) ^ 2 * E ^ 4 := by gcongr; norm_num

theorem size_le_of_le {x A k : ℕ} (h : x ≤ (A + 1) * 2 ^ k) : x.size ≤ A.size + k + 1 := by
  rw [Nat.size_le]
  have hA : A + 1 ≤ 2 ^ A.size := Nat.lt_size_self A
  have h2 : 0 < 2 ^ (A.size + k) := Nat.two_pow_pos _
  calc x ≤ (A + 1) * 2 ^ k := h
    _ ≤ 2 ^ A.size * 2 ^ k := Nat.mul_le_mul_right _ hA
    _ = 2 ^ (A.size + k) := (pow_add 2 A.size k).symm
    _ < 2 ^ (A.size + k + 1) := by rw [pow_succ]; omega

theorem add_pow_le (A k : ℕ) : A + 2 ^ k ≤ (A + 1) * 2 ^ k := by
  have : A ≤ A * 2 ^ k := Nat.le_mul_of_pos_right A (Nat.two_pow_pos k)
  rw [Nat.add_mul, one_mul]; omega

/-- A fit width: if `x ≤ A + 2^k` and `k + 1 + C ≤ c E`, then `size x + C ≤ size A + c E`. -/
theorem fit_of_le {x A k C c E : ℕ} (h : x ≤ A + 2 ^ k) (hc : k + 1 + C ≤ c * E) :
    x.size + C ≤ A.size + c * E := by
  have := size_le_of_le (h.trans (add_pow_le A k))
  omega

/-- The value bound: below `2^Z` at every `Z` above the fit width. -/
theorem vbound {x A k c E : ℕ} (h : x ≤ A + 2 ^ k) (hc : k + 1 ≤ c * E) :
    ∀ Z, A.size + c * E ≤ Z → x < 2 ^ Z := by
  intro Z hZ
  have := size_le_of_le (h.trans (add_pow_le A k))
  exact Nat.size_le.1 (by omega)

end A1

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis
