import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Eus

set_option autoImplicit false

/-!
After the base: `2L`, `estar L = size (2L)` (`⌈log₂(2L + 1)⌉`), then a loop over `t ≤ estar L` writing
`2^t` (doubling `t` times). Work `≤ 2^22 (n + p + 1)^2`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TN

open Exec Gen

theorem estar_eq (L : ℕ) : Refined.estar L = Nat.size (2 * L) := by
  rw [Refined.estar, TNA.clog_two_succ]

def pw2L1 : List Stp := [(.mul, .lit 2, .var 11)]

def pw2L2 : List Stp := [(.add, .var 14, .lit 1)]

def pw2Body : LProg := powG 17 (.var 16) (.out (.var 17))

/-- **The program of the powers of two.** -/
def pw2P : LProg :=
  baseP (letsP pw2L1 (sizeG 13 (.var 12) (.var 12) (letsP pw2L2 (.loop (.var 15) pw2Body))))

/-- The environment of the loop. -/
noncomputable def pw2V (n p : ℕ) : List ℤ :=
  baseV n p ++ [((2 * Prm.L n p : ℕ) : ℤ), 0, (Refined.estar (Prm.L n p) : ℤ),
    ((Refined.estar (Prm.L n p) + 1 : ℕ) : ℤ)]

theorem pw2Body_twin (n p t E B : ℕ) (ht : t ≤ E) (hB : E < B) (hB2 : 2 ≤ B) :
    IsTwin pw2Body 17 (fun ys _ => ys = pw2V n p ++ [(t : ℤ)]) (fun _ _ => [((2 ^ t : ℕ) : ℤ)])
      (fun _ => 13 + 14 * E + 2) (fun _ => B) := by
  have h := powG_twin (c := .var 16) (T := .out (.var 17)) (pw2V n p ++ [(t : ℤ)]) rfl t
    (by simp [Atom.ev, pw2V, baseV]) (show 16 < 17 by omega) rfl (outG_twin _ (show 17 < 19 by omega))
    (13 + 14 * E + 2) B (by omega) (Nat.zero_le _) (by omega) hB2
  refine TW5.weaken h (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  simp [pw2V, baseV]

/-- **The powers of two, uniform in `n p`.** -/
theorem pw2P_twin (n p : ℕ) :
    IsTwin pw2P 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => encL ((List.range (Refined.estar (Prm.L n p) + 1)).map (fun t => 2 ^ t)))
      (fun _ => 2 ^ 22 * (n + p + 1) ^ 2) (fun _ => 2 ^ 22 * (n + p + 1)) := by
  set L := Prm.L n p with hLdef
  set E := Refined.estar L with hEdef
  set B := 2 ^ 22 * (n + p + 1) with hBdef
  have hLb : L ≤ 190 * (n + p + 1) := L_le n p
  have hE : E = Nat.size (2 * L) := estar_eq L
  have hEL : E ≤ 2 * L := by rw [hE]; exact TNA.size_le_of_lt Nat.lt_two_pow_self
  have hBs : 2 * (n + p + 1) + 8 ≤ B := by omega
  have hB2 : 2 ≤ B := by omega
  -- the loop
  have hloop := loopG_twin (c := .var 15) (body := pw2Body) (pw2V n p) rfl (E + 1)
    (by simp [Atom.ev, pw2V, baseV, hEdef, hLdef]) (show 15 < 16 by omega) rfl
    (fun t => [((2 ^ t : ℕ) : ℤ)]) (pw2Body_twin n p 0 E B (Nat.zero_le _) (by omega) hB2).ws
    (fun t ht => pw2Body_twin n p t E B (by omega) (by omega) hB2)
    (2 + (E + 1) * ((13 + 14 * E + 2) + 2)) B le_rfl le_rfl
  -- `E + 1`
  have e2 : letsEnv pw2L2 (baseV n p ++ [((2 * L : ℕ) : ℤ), 0, (E : ℤ)]) = pw2V n p := by
    simp only [pw2L2, letsEnv, Atom.ev, Op.app, baseV, pw2V, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
    push_cast
    rfl
  have h2 := lets_twin' pw2L2 (baseV n p ++ [((2 * L : ℕ) : ℤ), 0, (E : ℤ)]) rfl
    (by rw [e2]; exact hloop) ⟨show 14 < 15 by omega, trivial, trivial⟩
    (1 + (2 + (E + 1) * ((13 + 14 * E + 2) + 2))) B (by simp [pw2L2]) le_rfl (by
      rw [e2]
      intro v hv
      simp only [pw2V, baseV, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
        List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hv
      subst hv
      exact natAbs_lt_of (M := E + 1) (by positivity) le_rfl
        (lt_two_pow_of (s := 2 * (n + p + 1)) (by omega) hBs))
  -- `E = size (2L)`
  have h3 := sizeG_twin (x0 := .var 12) (c := .var 12) (baseV n p ++ [((2 * L : ℕ) : ℤ)]) rfl (2 * L)
    (2 * L) (by simp [Atom.ev, baseV]) (by simp [Atom.ev, baseV]) Nat.lt_two_pow_self
    (show 12 < 13 by omega) rfl (show 12 < 13 by omega) rfl (by rw [← hE]; exact h2)
    (13 + 16 * (2 * L) + (1 + (2 + (E + 1) * ((13 + 14 * E + 2) + 2)))) B le_rfl le_rfl
    (lt_two_pow_of (s := 2 * (n + p + 1)) (by omega) hBs) hB2
  -- `2L`
  have e1 : letsEnv pw2L1 (baseV n p) = baseV n p ++ [((2 * L : ℕ) : ℤ)] := by
    simp only [pw2L1, letsEnv, Atom.ev, Op.app, baseV, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
    push_cast
    rfl
  have h4 := lets_twin' pw2L1 (baseV n p) rfl (by rw [e1]; exact h3)
    ⟨trivial, show 11 < 12 by omega, trivial⟩
    (1 + (13 + 16 * (2 * L) + (1 + (2 + (E + 1) * ((13 + 14 * E + 2) + 2))))) B (by simp [pw2L1])
    le_rfl (by
      rw [e1]
      intro v hv
      simp only [baseV, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
        List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hv
      subst hv
      exact natAbs_lt_of (M := 2 * L) (by positivity) le_rfl
        (lt_two_pow_of (s := 2 * (n + p + 1)) (by omega) hBs))
  have hout : (List.range (E + 1)).flatMap (fun t => [((2 ^ t : ℕ) : ℤ)]) =
      encL ((List.range (E + 1)).map (fun t => 2 ^ t)) := by
    rw [flatMap_single]
    simp [encL, List.map_map]
  have h4' := TW5.weaken h4 (fun _ _ _ hp => hp) (fun _ _ _ _ => hout) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  refine base_twin n p h4' _ _ ?_ le_rfl (by omega)
  have hs : 1 ≤ n + p + 1 := by omega
  have hE2 : E ≤ 380 * (n + p + 1) := by omega
  have h1 : (E + 1) * (13 + 14 * E + 2 + 2) ≤ (381 * (n + p + 1)) * (17 + 14 * (380 * (n + p + 1))) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

end TN

end LP

end IBC

end LinearQuerySynthesis

