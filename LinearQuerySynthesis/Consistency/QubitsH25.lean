/-
Eq. (H.25) in its own form, `W_tot = O((J + 1)((n + 1) L + b) + r)`,
for every coefficient precision `r = O(b)`: for `r ≤ k (n + p + 1)`,
`qubitsW n p r ≤ 2^25 (k + 1) ((J + 1)((n + 1) L + b) + r)`. The precision of Eq. (H.23) and the
precision `rCh n p ≤ 127 (n + p + 1)` of the channel theorems are of this kind. A corollary of
`qubitsW_lin`; to be placed after it in `Refined/LinW.lean`.
-/
import LinearQuerySynthesis.Refined.LinW

/-!
# Eq. (H.25): the qubit count with an additive coefficient precision

* `Refined.RS.qubitsW_H25`: for `r ≤ k (n+p+1)`, `qubitsW n p r ≤ 2^25 (k+1) ((J+1)((n+1) L + b) + r)`,
  the literal form of Eq. (H.25) for every `r = O(b)`; `qubitsW_H25_ch` is the instance `r = rCh n p`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

/-- Eq. (H.25) in its own form for every `r = O(b)`: for `r ≤ k (n + p + 1)`,
`W_tot ≤ 2^25 (k + 1) ((J + 1)((n + 1) L + b) + r)`. -/
theorem qubitsW_H25 (n p r k : ℕ) (hr : r ≤ k * (n + p + 1)) :
    qubitsW n p r ≤
      2 ^ 25 * (k + 1) * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) + r) := by
  have h := qubitsW_lin n p r
  rw [Y0_eq] at h
  refine h.trans ?_
  have h1 : (n + 1) * Prm.L n p + (n + p + 1) + r ≤
      (k + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) := by
    have : (k + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) =
        k * ((n + 1) * Prm.L n p) + k * (n + p + 1) + ((n + 1) * Prm.L n p + (n + p + 1)) := by
      ring
    have h0 : 0 ≤ k * ((n + 1) * Prm.L n p) := Nat.zero_le _
    omega
  calc 2 ^ 25 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r))
      ≤ 2 ^ 25 * ((Prm.J n + 1) * ((k + 1) * ((n + 1) * Prm.L n p + (n + p + 1)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
    _ = 2 ^ 25 * (k + 1) * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) := by ring
    _ ≤ 2 ^ 25 * (k + 1) * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) + r) :=
        Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-- At the precision of the channel theorems (`k = 127`). -/
theorem qubitsW_H25_ch (n p : ℕ) :
    qubitsW n p (rCh n p) ≤
      2 ^ 32 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) + rCh n p) := by
  have h := qubitsW_H25 n p (rCh n p) 127 (by have := rCh_le n p; omega)
  norm_num at h ⊢
  exact h

end RS

end Refined

end LinearQuerySynthesis
