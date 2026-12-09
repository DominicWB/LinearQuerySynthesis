import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Tbl

set_option autoImplicit false

/-!
`pw2eP`: from `[e]`, a loop over `t ≤ e` writing `2^t` (doubling `t` times, `powG`). Work
`≤ 32 (e + 1)^2`, values below `2^(32 (e + 1))`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TN

open Exec Gen

def pw2eBody : LProg := powG 3 (.var 2) (.out (.var 3))

def pw2eP : LProg := letsP [(.add, .var 0, .lit 1)] (.loop (.var 1) pw2eBody)

theorem pw2eBody_twin (e t B : ℕ) (ht : t < B) (hB2 : 2 ≤ B) :
    IsTwin pw2eBody 3 (fun ys _ => ys = [(e : ℤ), ((e + 1 : ℕ) : ℤ), (t : ℤ)])
      (fun _ _ => [((2 ^ t : ℕ) : ℤ)]) (fun _ => 13 + 14 * t + 2) (fun _ => B) := by
  have h := powG_twin (c := .var 2) (T := .out (.var 3)) [(e : ℤ), ((e + 1 : ℕ) : ℤ), (t : ℤ)] rfl t
    rfl (show 2 < 3 by omega) rfl (outG_twin _ (show 3 < 5 by omega)) (13 + 14 * t + 2) B le_rfl
    (Nat.zero_le _) ht hB2
  exact TW5.weaken h (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)

theorem pw2e_fm : ∀ l : List ℕ, l.flatMap (fun t => [((2 ^ t : ℕ) : ℤ)]) = encL (l.map (fun t => 2 ^ t))
  | [] => rfl
  | t :: l => by rw [List.flatMap_cons, pw2e_fm l]; rfl

theorem pw2eP_twin (e : ℕ) :
    IsTwin pw2eP 1 (fun xs _ => xs = [(e : ℤ)])
      (fun _ _ => encL ((List.range (e + 1)).map (fun t => 2 ^ t)))
      (fun _ => 32 * (e + 1) ^ 2) (fun _ => 32 * (e + 1)) := by
  have hB2 : 2 ≤ 32 * (e + 1) := by omega
  have hl := loopG_twin (c := .var 1) (body := pw2eBody) [(e : ℤ), ((e + 1 : ℕ) : ℤ)] rfl (e + 1) rfl
    (show 1 < 2 by omega) rfl (fun t => [((2 ^ t : ℕ) : ℤ)]) (pw2eBody_twin e 0 _ (by omega) hB2).ws
    (fun t ht => TW5.weaken (pw2eBody_twin e t (32 * (e + 1)) (by omega) hB2) (fun _ _ _ hp => hp)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => show 13 + 14 * t + 2 ≤ 13 + 14 * e + 2 by omega)
      (fun _ _ _ _ => le_rfl))
    (2 + (e + 1) * ((13 + 14 * e + 2) + 2)) (32 * (e + 1)) le_rfl le_rfl
  have ht := tbl_twin [(.add, .var 0, .lit 1)] [e] rfl (by decide) ⟨show 0 < 1 by omega, trivial, trivial⟩
    hl (1 + (2 + (e + 1) * ((13 + 14 * e + 2) + 2))) (32 * (e + 1)) (by simp) le_rfl (by
      intro x hx
      have h1 : e + 1 < 2 ^ (32 * (e + 1)) := lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hx' : x = e ∨ x = e + 1 := by simpa [nLets, nOp, aN] using hx
      rcases hx' with rfl | rfl <;> omega)
  refine TW5.weaken ht (fun _ _ _ hp => hp) (fun _ _ _ _ => pw2e_fm _) (fun _ _ _ _ => ?_)
    (fun _ _ _ _ => le_rfl)
  nlinarith

end TN

end LP

end IBC

end LinearQuerySynthesis

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP

/-- **The powers of two `2^t`, `t ≤ e`, for any exponent `e`** (used by the binary-grid encoder twins). -/
theorem pw2e_twin : ∃ (T : LProg) (C j : ℕ), ∀ (e : ℕ),
    IsTwin T 1 (fun xs _ => xs = [(e : ℤ)]) (fun _ _ => encL ((List.range (e + 1)).map (2 ^ ·)))
      (fun _ => C * (e + 1) ^ j) (fun _ => C * (e + 1)) :=
  ⟨TN.pw2eP, 32, 2, TN.pw2eP_twin⟩

end GenA2

end RS

end Refined

end LinearQuerySynthesis

