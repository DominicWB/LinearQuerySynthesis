import Mathlib.Tactic

set_option autoImplicit false

/-!
# The arithmetic of the node shares `K · sz · (ob + 1) · c`

`arith_one` (one argument), `arith_app` (concatenation), `loop_cost` (a loop over `M ≤ V` iterations: the count,
the loop variable, the per-iteration charges and the bodies fit in the node's share), and the three
per-iteration body bounds `body_ofFn`, `body_loop`, `body_loopIf`.
-/

namespace LinearQuerySynthesis.IBC.F1bW1l.ATY

theorem arith_one {K KN ox oq sx sq : ℕ} (c : ℕ) (hK : 2 * KN + 82 ≤ K) :
    (ox + oq + 2 * KN * (sx + sq) + 82) * c ≤ K * (sx + sq + 1) * (ox + oq + 1 + 1) * c := by
  apply Nat.mul_le_mul_right
  have e : K * (sx + sq + 1) * (ox + oq + 1 + 1) =
      K * ((sx + sq) * (ox + oq)) + K * (2 * (sx + sq)) + K * (ox + oq) + 2 * K := by ring
  have h1 : 2 * KN * (sx + sq) ≤ K * (2 * (sx + sq)) := by
    have := Nat.mul_le_mul_right (2 * (sx + sq)) (show KN ≤ K by omega)
    calc 2 * KN * (sx + sq) = KN * (2 * (sx + sq)) := by ring
      _ ≤ _ := this
  have h2 : ox + oq ≤ K * (ox + oq) := Nat.le_mul_of_pos_left _ (by omega)
  rw [e]
  omega

theorem arith_app {K sa sc oa oc : ℕ} (c : ℕ) :
    K * sa * (oa + 1) * c + K * sc * (oc + 1) * c ≤ K * (sa + sc + 1) * (oa + oc + 1) * c := by
  apply le_of_eq_of_le (by ring : K * sa * (oa + 1) * c + K * sc * (oc + 1) * c = (K * c) * (sa * (oa + 1) + sc * (oc + 1)))
  apply le_of_le_of_eq _ (by ring : (K * c) * ((sa + sc + 1) * (oa + oc + 1)) = K * (sa + sc + 1) * (oa + oc + 1) * c)
  apply Nat.mul_le_mul_left
  nlinarith [Nat.zero_le (sa * oc), Nat.zero_le (sc * oa)]

/-- **The share of a loop node.** -/
theorem loop_cost {K KN kob sk Sb Ob V M B Cb S O : ℕ} (c : ℕ) (hK : 2 * KN + 18 ≤ K) (hSb : 1 ≤ Sb)
    (hMV : M ≤ V) (hB : 9 + B ≤ K * Sb * Ob) (hCb : Cb ≤ B * c) (hS : S = sk + Sb) (hO : O = kob + V * Ob + 1) :
    (kob + 2 * KN * sk + 18 + 9 * M) * c + M * Cb ≤ K * S * O * c := by
  subst hS hO
  have h1 : M * Cb ≤ M * (B * c) := Nat.mul_le_mul_left _ hCb
  have inner : kob + 2 * KN * sk + 18 + 9 * M + M * B ≤ K * (sk + Sb) * (kob + V * Ob + 1) := by
    have e1 : K * (sk + Sb) * (kob + V * Ob + 1) =
        K * sk * kob + K * sk * (V * Ob) + K * sk + K * Sb * kob + V * (K * Sb * Ob) + K * Sb := by ring
    have h2 : M * (9 + B) ≤ V * (K * Sb * Ob) := Nat.mul_le_mul hMV hB
    have h3 : 2 * KN * sk ≤ K * sk := Nat.mul_le_mul_right _ (by omega)
    have h4 : kob ≤ K * Sb * kob := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hSb)
    have h5 : 18 ≤ K * Sb := le_trans (by omega) (Nat.le_mul_of_pos_right K hSb)
    have e2 : M * (9 + B) = 9 * M + M * B := by ring
    rw [e1]
    omega
  have e3 : (kob + 2 * KN * sk + 18 + 9 * M) * c + M * (B * c) = (kob + 2 * KN * sk + 18 + 9 * M + M * B) * c := by
    ring
  calc (kob + 2 * KN * sk + 18 + 9 * M) * c + M * Cb ≤ (kob + 2 * KN * sk + 18 + 9 * M) * c + M * (B * c) := by
        omega
    _ = _ := e3
    _ ≤ _ := Nat.mul_le_mul_right _ inner

/-- The per-iteration bound of `ofFn` (one argument per iteration). -/
theorem body_ofFn {K KN ox oq sx sq : ℕ} (hK : 2 * KN + 91 ≤ K) :
    9 + (ox + oq + 2 * KN * (sx + sq) + 82) ≤ K * (sx + sq + 1) * (ox + oq + 1) := by
  have e : K * (sx + sq + 1) * (ox + oq + 1) = K * ((sx + sq) * (ox + oq)) + K * (sx + sq) + K * (ox + oq) + K := by
    ring
  have h1 : 2 * KN * (sx + sq) ≤ K * (sx + sq) := Nat.mul_le_mul_right _ (by omega)
  have h2 : ox + oq ≤ K * (ox + oq) := Nat.le_mul_of_pos_left _ (by omega)
  rw [e]
  omega

/-- The per-iteration bound of `loop` (the body's share). -/
theorem body_loop {K sa oa : ℕ} (hK : 9 ≤ K) : 9 + K * sa * (oa + 1) ≤ K * (sa + 1) * (oa + 1) := by
  have e : K * (sa + 1) * (oa + 1) = K * sa * (oa + 1) + K * oa + K := by ring
  rw [e]
  omega

/-- The per-iteration bound of `loopIf` (the condition and the body's share). -/
theorem body_loopIf {K KZ sc sa oc oa : ℕ} (hK : 2 * KZ + 27 ≤ K) :
    9 + (oc + 2 * KZ * sc + 18 + K * sa * (oa + 1)) ≤ K * (sc + sa + 1) * (oc + oa + 1 + 1) := by
  have e : K * (sc + sa + 1) * (oc + oa + 1 + 1) =
      K * sa * (oa + 1) + K * (sc * (oc + oa)) + K * (2 * sc) + K * (sa * (oc + 1)) + K * oc + K * oa + 2 * K := by
    ring
  have h1 : 2 * KZ * sc ≤ K * (2 * sc) := by
    have := Nat.mul_le_mul_right (2 * sc) (show KZ ≤ K by omega)
    calc 2 * KZ * sc = KZ * (2 * sc) := by ring
      _ ≤ _ := this
  have h2 : oc ≤ K * oc := Nat.le_mul_of_pos_left _ (by omega)
  rw [e]
  omega

end LinearQuerySynthesis.IBC.F1bW1l.ATY
