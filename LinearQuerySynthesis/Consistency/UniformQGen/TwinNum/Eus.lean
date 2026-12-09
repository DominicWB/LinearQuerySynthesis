import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Base
import LinearQuerySynthesis.Consistency.GenA2U5aNum

set_option autoImplicit false

/-!
After the base, a loop over `u < L`: `x = ⌊L/(u+1)⌋`, `size x` by halving `L` times, write it
(`e_{u+1} = 1 + ⌊log₂ ⌊L/(u+1)⌋⌋ = size ⌊L/(u+1)⌋`). Work `≤ 2^20 (n + p + 1)^2`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TN

open Exec Gen

def eusL1 : List Stp := [(.add, .var 12, .lit 1), (.div, .var 11, .var 13)]

def eusBody : LProg := letsP eusL1 (sizeG 15 (.var 14) (.var 11) (.out (.var 16)))

/-- **The program of row T-eus.** -/
def eusP : LProg := baseP (.loop (.var 11) eusBody)

theorem flatMap_single {α : Type} (l : List α) (f : α → ℤ) : l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem eusBody_twin (n p u : ℕ) (hu : u < Prm.L n p) (B : ℕ) (hB : Prm.L n p < 2 ^ B) (hB2 : 2 ≤ B) :
    IsTwin eusBody 13 (fun ys _ => ys = baseV n p ++ [(u : ℤ)])
      (fun _ _ => [(Nat.size (Prm.L n p / (u + 1)) : ℤ)]) (fun _ => 2 + (13 + 16 * Prm.L n p + 2))
      (fun _ => B) := by
  set L := Prm.L n p with hLdef
  have e : letsEnv eusL1 (baseV n p ++ [(u : ℤ)]) =
      baseV n p ++ [(u : ℤ), ((u + 1 : ℕ) : ℤ), ((L / (u + 1) : ℕ) : ℤ)] := by
    simp only [eusL1, letsEnv, Atom.ev, Op.app, baseV, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
    push_cast
    rfl
  have hx : L / (u + 1) < 2 ^ L := lt_of_le_of_lt (Nat.div_le_self _ _) Nat.lt_two_pow_self
  have h3 := sizeG_twin (x0 := .var 14) (c := .var 11) (T := .out (.var 16))
    (baseV n p ++ [(u : ℤ), ((u + 1 : ℕ) : ℤ), ((L / (u + 1) : ℕ) : ℤ)]) rfl (L / (u + 1)) L
    (by simp [Atom.ev, baseV]) (by simp [Atom.ev, baseV, hLdef]) hx (show 14 < 15 by omega) rfl
    (show 11 < 15 by omega) rfl (outG_twin _ (show 16 < 17 by omega)) (13 + 16 * L + 2) B
    le_rfl (Nat.zero_le _) (lt_of_le_of_lt (Nat.div_le_self _ _) hB) hB2
  have h3' : IsTwin (sizeG 15 (.var 14) (.var 11) (.out (.var 16))) 15
      (fun xs _ => xs = baseV n p ++ [(u : ℤ), ((u + 1 : ℕ) : ℤ), ((L / (u + 1) : ℕ) : ℤ)])
      (fun _ _ => [(Nat.size (L / (u + 1)) : ℤ)]) (fun _ => 13 + 16 * L + 2) (fun _ => B) := by
    refine TW5.weaken h3 (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ => le_rfl)
    simp [baseV]
  refine lets_twin' eusL1 (baseV n p ++ [(u : ℤ)]) rfl (by rw [e]; exact h3')
    ⟨show 12 < 13 by omega, trivial, show 11 < 14 by omega, show 13 < 14 by omega, trivial⟩
    (2 + (13 + 16 * L + 2)) B (by simp [eusL1]) le_rfl ?_
  rw [e]
  intro v hv
  simp only [baseV, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact natAbs_lt_of (M := L) (by positivity) (by exact_mod_cast hu) hB
  · exact natAbs_lt_of (M := L) (by positivity) (by exact_mod_cast Nat.div_le_self _ _) hB

theorem L_ge (n p : ℕ) : 5 ≤ Prm.L n p := by rw [L_eq]; omega

theorem L_le (n p : ℕ) : Prm.L n p ≤ 190 * (n + p + 1) := by
  have := Prm.J_le n
  have := J_size_le n
  rw [L_eq]; omega

/-- **Row T-eus, uniform in `n p`.** -/
theorem eusP_twin (n p : ℕ) :
    IsTwin eusP 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => encL (Refined.RS.GenA2.eusL (Prm.L n p)))
      (fun _ => 2 ^ 20 * (n + p + 1) ^ 2) (fun _ => 2 ^ 20 * (n + p + 1)) := by
  set L := Prm.L n p with hLdef
  have hL5 : 5 ≤ L := L_ge n p
  have hLb : L ≤ 190 * (n + p + 1) := L_le n p
  have hBs : n + p + 1 + 8 ≤ 2 ^ 20 * (n + p + 1) := by omega
  have hB : L < 2 ^ (2 ^ 20 * (n + p + 1)) := lt_two_pow_of (s := n + p + 1) (by omega) hBs
  have hB2 : 2 ≤ 2 ^ 20 * (n + p + 1) := by omega
  have hloop := loopG_twin (c := .var 11) (body := eusBody) (baseV n p) rfl L
    (by simp [Atom.ev, baseV, hLdef]) (show 11 < 12 by omega) rfl
    (fun u => [(Nat.size (L / (u + 1)) : ℤ)])
    (eusBody_twin n p 0 (by omega) _ hB hB2).ws (fun u hu => eusBody_twin n p u hu _ hB hB2)
    (2 + L * ((2 + (13 + 16 * L + 2)) + 2)) (2 ^ 20 * (n + p + 1)) le_rfl le_rfl
  have hout : (List.range L).flatMap (fun u => [(Nat.size (L / (u + 1)) : ℤ)]) =
      encL (Refined.RS.GenA2.eusL L) := by
    rw [flatMap_single]
    simp only [encL, Refined.RS.GenA2.eusL, List.map_map]
    apply List.map_congr_left
    intro u hu
    rw [List.mem_range] at hu
    simp only [Function.comp_apply]
    rw [TNA.eu_eq_size (by omega) (by omega)]
  have hloop' := TW5.weaken hloop (fun _ _ _ hp => hp) (fun _ _ _ _ => hout) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  refine base_twin n p hloop' _ _ ?_ le_rfl (by omega)
  have hs : 1 ≤ n + p + 1 := by omega
  have h1 : L * (2 + (13 + 16 * L + 2) + 2) ≤ 190 * (n + p + 1) * (19 + 16 * (190 * (n + p + 1))) :=
    Nat.mul_le_mul hLb (by omega)
  nlinarith

end TN

end LP

end IBC

end LinearQuerySynthesis

