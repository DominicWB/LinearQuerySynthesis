import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.PrmSem
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Gadgets
set_option autoImplicit false

/-!
`baseP T` computes, from `[n, p]`, the environment `baseV n p` of twelve values
`[n, p, 2^n, 0, 180 n, d₀, J, 0, size J, p + 10, p + 10 + size J, L]` (`size J = ⌈log₂(J + 1)⌉`), then
runs `T`. `base_twin`: work `43 + 6134 n` plus `T`'s; values below `2^B` for `B ≥ n + p + 9`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TN

open Exec Gen

theorem lt_two_pow_of {m s B : ℕ} (hm : m ≤ 256 * s) (hB : s + 8 ≤ B) : m < 2 ^ B := by
  have h1 : s < 2 ^ s := Nat.lt_two_pow_self
  have h2 : 2 ^ (s + 8) ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  have h3 : 2 ^ (s + 8) = 256 * 2 ^ s := by rw [pow_add]; ring
  omega

theorem L_eq : type_of% @_root_.LinearQuerySynthesis.Refined.RS.GenA2.TNC.L_eq' :=
  @_root_.LinearQuerySynthesis.Refined.RS.GenA2.TNC.L_eq'

theorem J_size_le (n : ℕ) : Nat.size (Prm.J n) ≤ Prm.J n :=
  TNA.size_le_of_lt Nat.lt_two_pow_self

/-- The base environment. -/
noncomputable def baseV (n p : ℕ) : List ℤ :=
  [(n : ℤ), (p : ℤ), ((2 ^ n : ℕ) : ℤ), 0, ((180 * n : ℕ) : ℤ), (Prm.d₀ n : ℤ), (Prm.J n : ℤ), 0,
    (Nat.size (Prm.J n) : ℤ), ((p + 10 : ℕ) : ℤ), ((p + 10 + Nat.size (Prm.J n) : ℕ) : ℤ),
    (Prm.L n p : ℤ)]


def baseL1 : List Stp := [(.mul, .lit 180, .var 0)]

def baseL3 : List Stp := [(.add, .var 1, .lit 10), (.add, .var 9, .var 8), (.div, .var 10, .lit 2)]

/-- **The base program.** -/
def baseP (T : LProg) : LProg :=
  powG 2 (.var 0) (letsP baseL1 (schedG 5 (.var 2) (.var 4) (sizeG 7 (.var 6) (.var 6) (letsP baseL3 T))))

/-- **The base is a twin**: it runs `T` on `baseV n p`. -/
theorem base_twin {T : LProg} (n p : ℕ) {O : List ℤ} {WT BT : ℕ}
    (hT : IsTwin T 12 (fun ys _ => ys = baseV n p) (fun _ _ => O) (fun _ => WT) (fun _ => BT))
    (W B : ℕ) (hW : 43 + 6134 * n + WT ≤ W) (hB : BT ≤ B) (hnB : n + p + 9 ≤ B) :
    IsTwin (baseP T) 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => O) (fun _ => W)
      (fun _ => B) := by
  have hJ := Prm.J_le n
  have hsJ := J_size_le n
  have hL : Prm.L n p ≤ p + 10 + Nat.size (Prm.J n) := by rw [L_eq]; omega
  -- the last lets
  have V4 : ([(n : ℤ), (p : ℤ), ((2 ^ n : ℕ) : ℤ), 0, ((180 * n : ℕ) : ℤ), (Prm.d₀ n : ℤ),
      (Prm.J n : ℤ), 0, (Nat.size (Prm.J n) : ℤ)] : List ℤ).length = 9 := rfl
  have h4 : IsTwin (letsP baseL3 T) 9 (fun xs _ => xs = [(n : ℤ), (p : ℤ), ((2 ^ n : ℕ) : ℤ), 0,
      ((180 * n : ℕ) : ℤ), (Prm.d₀ n : ℤ), (Prm.J n : ℤ), 0, (Nat.size (Prm.J n) : ℤ)])
      (fun _ _ => O) (fun _ => 3 + WT) (fun _ => B) := by
    have e : letsEnv baseL3 [(n : ℤ), (p : ℤ), ((2 ^ n : ℕ) : ℤ), 0, ((180 * n : ℕ) : ℤ),
        (Prm.d₀ n : ℤ), (Prm.J n : ℤ), 0, (Nat.size (Prm.J n) : ℤ)] = baseV n p := by
      simp only [baseL3, letsEnv, Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero,
        List.cons_append, List.nil_append, baseV, L_eq]
      push_cast
      try rfl
    refine lets_twin' baseL3 _ V4 (by rw [e]; exact hT)
      ⟨show 1 < 9 by omega, trivial, show 9 < 10 by omega, show 8 < 10 by omega, show 10 < 11 by omega, trivial,
        trivial⟩ _ B (by simp [baseL3]) hB ?_
    rw [e]
    intro v hv
    simp only [baseV, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact natAbs_lt_of (M := p + 10) (by positivity) le_rfl (lt_two_pow_of (s := n + p + 1) (by omega) (by omega))
    · exact natAbs_lt_of (M := p + 10 + Nat.size (Prm.J n)) (by positivity) le_rfl
        (lt_two_pow_of (s := n + p + 1) (by omega) (by omega))
    · exact natAbs_lt_of (M := Prm.L n p) (by positivity) le_rfl
        (lt_two_pow_of (s := n + p + 1) (by omega) (by omega))
  -- the size of `J`
  have h3 := sizeG_twin (x0 := .var 6) (c := .var 6) [(n : ℤ), (p : ℤ), ((2 ^ n : ℕ) : ℤ), 0,
      ((180 * n : ℕ) : ℤ), (Prm.d₀ n : ℤ), (Prm.J n : ℤ)] rfl (Prm.J n) (Prm.J n) rfl rfl
      Nat.lt_two_pow_self (show 6 < 7 by omega) rfl (show 6 < 7 by omega) rfl h4
      (13 + 16 * Prm.J n + (3 + WT)) B le_rfl le_rfl
      (lt_two_pow_of (s := n + p + 1) (by omega) (by omega)) (by omega)
  -- the schedule
  have h2 := schedG_twin (x0 := .var 2) (c := .var 4) [(n : ℤ), (p : ℤ), ((2 ^ n : ℕ) : ℤ), 0,
      ((180 * n : ℕ) : ℤ)] rfl n (180 * n) rfl rfl hJ (show 2 < 5 by omega) rfl
      (show 4 < 5 by omega) rfl h3
      (13 + 18 * (180 * n) + (13 + 16 * Prm.J n + (3 + WT))) B le_rfl le_rfl
      (Nat.pow_lt_pow_right (by norm_num) (by omega))
      (lt_two_pow_of (s := n + p + 1) (by omega) (by omega)) (by omega)
  -- `180 n`
  have h1 : IsTwin (letsP baseL1 (schedG 5 (.var 2) (.var 4) (sizeG 7 (.var 6) (.var 6)
      (letsP baseL3 T)))) 4 (fun xs _ => xs = [(n : ℤ), (p : ℤ), ((2 ^ n : ℕ) : ℤ), 0])
      (fun _ _ => O) (fun _ => 1 + (13 + 18 * (180 * n) + (13 + 16 * Prm.J n + (3 + WT))))
      (fun _ => B) := by
    have e : letsEnv baseL1 [(n : ℤ), (p : ℤ), ((2 ^ n : ℕ) : ℤ), 0] =
        [(n : ℤ), (p : ℤ), ((2 ^ n : ℕ) : ℤ), 0, ((180 * n : ℕ) : ℤ)] := by
      simp [baseL1, letsEnv, Atom.ev, Op.app]
    refine lets_twin' baseL1 [(n : ℤ), (p : ℤ), ((2 ^ n : ℕ) : ℤ), 0] rfl (by rw [e]; exact h2)
      ⟨trivial, show 0 < 4 by omega, trivial⟩
      (1 + (13 + 18 * (180 * n) + (13 + 16 * Prm.J n + (3 + WT)))) B (by simp [baseL1]) le_rfl ?_
    rw [e]
    intro v hv
    simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    subst hv
    exact natAbs_lt_of (M := 180 * n) (by positivity) le_rfl
      (lt_two_pow_of (s := n + p + 1) (by omega) (by omega))
  -- `2^n`
  refine powG_twin (c := .var 0) [(n : ℤ), (p : ℤ)] rfl n rfl (show 0 < 2 by omega) rfl h1 W B ?_ le_rfl
    (by omega) (by omega)
  omega

end TN

end LP

end IBC

end LinearQuerySynthesis

