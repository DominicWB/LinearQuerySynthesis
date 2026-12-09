import LinearQuerySynthesis.Consistency.TerminalRows.TwinNum.Gadgets
import LinearQuerySynthesis.Consistency.TerminalRows.TwinNum.Stage
import LinearQuerySynthesis.Consistency.TerminalRows.TwinNum.Lib
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinDefs
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinComb
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Arith
set_option autoImplicit false

/-!
* `powG`: `2^K` (doubling `K` times);
* `sizeG`: `Nat.size x` for `x < 2^K` (halving `K` times, counting the nonzero halvings);
* `schedG`: from `2^n`, `K ≥ J` schedule steps: `d₀` and `J`;
* `twin_forall`, `loopG`: a loop whose body is a twin at every value of the counter;
* `outG`: write one value.

Each gadget appends its two results to the environment and calls the rest.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TN

open Exec Gen






/-! ### The schedule -/

def schedL (k : ℕ) : List Stp :=
  [(.le, .lit 256, .var (k + 3)), (.div, .var (k + 3), .lit 128), (.mul, .var (k + 6), .var (k + 7)),
    (.sub, .var (k + 3), .var (k + 8)), (.add, .var (k + 5), .var (k + 6))]

/-- From `x0 = 2^n`, `K = c ≥ J` schedule steps: `d₀` and `J`. -/
def schedG (k : ℕ) (x0 c : Atom) (T : LProg) : LProg :=
  stageP k x0 (.lit 0) c (schedL k) (.var (k + 9)) (.var (k + 10)) T

theorem schedL_env {k : ℕ} {V : List ℤ} (hV : V.length = k) (i : ℕ) (h u v : ℤ) :
    letsEnv (schedL k) (stepEnv V i h u v) = V ++ [(i : ℤ), h, h - 2, u, h - 2 + 1, v,
      (if 256 ≤ u then 1 else 0), u / 128, (if 256 ≤ u then 1 else 0) * (u / 128),
      u - (if 256 ≤ u then 1 else 0) * (u / 128), v + (if 256 ≤ u then 1 else 0)] := by
  simp only [schedL, letsEnv, stepEnv, Atom.ev, Op.app, List.append_assoc, List.cons_append,
    List.nil_append, getD_app hV, List.getD_cons_succ, List.getD_cons_zero]

theorem sched_vals (n i : ℕ) :
    ((scheduleNext^[i] (2 ^ n) : ℕ) : ℤ) -
        (if (256 : ℤ) ≤ ((scheduleNext^[i] (2 ^ n) : ℕ) : ℤ) then 1 else 0) *
          (((scheduleNext^[i] (2 ^ n) : ℕ) : ℤ) / 128) = ((scheduleNext^[i + 1] (2 ^ n) : ℕ) : ℤ) ∧
      ((min i (Prm.J n) : ℕ) : ℤ) +
          (if (256 : ℤ) ≤ ((scheduleNext^[i] (2 ^ n) : ℕ) : ℤ) then 1 else 0) =
        ((min (i + 1) (Prm.J n) : ℕ) : ℤ) := by
  refine ⟨?_, ?_⟩
  · rw [Function.iterate_succ_apply', TNA.sched_int]
  · rw [TNA.sched_step n i]
    by_cases hp : 256 ≤ scheduleNext^[i] (2 ^ n)
    · have hp' : (256 : ℤ) ≤ ((scheduleNext^[i] (2 ^ n) : ℕ) : ℤ) := by exact_mod_cast hp
      simp only [hp, hp', ↓reduceIte]
      push_cast
      ring
    · have hp' : ¬ (256 : ℤ) ≤ ((scheduleNext^[i] (2 ^ n) : ℕ) : ℤ) := by exact_mod_cast hp
      simp only [hp, hp', ↓reduceIte]
      push_cast
      ring

theorem schedG_twin {k : ℕ} {x0 c : Atom} {T : LProg} (V : List ℤ) (hV : V.length = k) (n K : ℕ)
    (hxv : x0.ev V = ((2 ^ n : ℕ) : ℤ)) (hcv : c.ev V = K) (hJK : Prm.J n ≤ K) (hx0 : x0.WS k)
    (hx0l : x0.lmax = 0) (hc : c.WS k) (hcl : c.lmax = 0) {O : List ℤ} {WT BT : ℕ}
    (hT : IsTwin T (k + 2) (fun ys _ => ys = V ++ [(Prm.d₀ n : ℤ), (Prm.J n : ℤ)]) (fun _ _ => O)
      (fun _ => WT) (fun _ => BT))
    (W B : ℕ) (hW : 13 + 18 * K + WT ≤ W) (hB : BT ≤ B) (hnB : 2 ^ n < 2 ^ B) (hKB : K < 2 ^ B)
    (hB9 : 9 ≤ B) :
    IsTwin (schedG k x0 c T) k (fun xs _ => xs = V) (fun _ _ => O) (fun _ => W) (fun _ => B) := by
  have eK : ((((scheduleNext^[K] (2 ^ n) : ℕ) : ℤ), ((min K (Prm.J n) : ℕ) : ℤ)) : ℤ × ℤ) =
      ((Prm.d₀ n : ℤ), (Prm.J n : ℤ)) := by
    rw [TNA.sched_end n K hJK, min_eq_right hJK]
  refine stage_twin (x0 := x0) (y0 := .lit 0) (c := c) (L := schedL k) (fA := .var (k + 9))
    (gA := .var (k + 10)) V hV K
    (fun j => (((scheduleNext^[j] (2 ^ n) : ℕ) : ℤ), ((min j (Prm.J n) : ℕ) : ℤ))) B
    (by rw [eK]; exact hT) hx0 trivial hc hcl
    ⟨trivial, show k + 3 < k + 6 by omega, show k + 3 < k + 6 + 1 by omega, trivial,
      show k + 6 < k + 6 + 1 + 1 by omega, show k + 7 < k + 6 + 1 + 1 by omega,
      show k + 3 < k + 6 + 1 + 1 + 1 by omega, show k + 8 < k + 6 + 1 + 1 + 1 by omega,
      show k + 5 < k + 6 + 1 + 1 + 1 + 1 by omega, show k + 6 < k + 6 + 1 + 1 + 1 + 1 by omega, trivial⟩
    (show k + 9 < k + 6 + 5 by omega) (show k + 10 < k + 6 + 5 by omega)
    (by rw [hcv]; simp) (by rw [hxv]; simp [Atom.ev]) (fun i _ h => ?_) (fun i hi h w hw => ?_) ?_ W B
    (by simp only [schedL, List.length_cons, List.length_nil]; omega) ⟨le_rfl, hB⟩
  · obtain ⟨v1, v2⟩ := sched_vals n i
    rw [schedL_env hV]
    simp only [Atom.ev, getD_app hV, List.getD_cons_succ, List.getD_cons_zero, v1, v2]
  · obtain ⟨v1, v2⟩ := sched_vals n i
    rw [schedL_env hV, drop_app hV 6] at hw
    simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false, v1,
      v2] at hw
    have a1 := TNA.sched_le n i
    have a2 := TNA.sched_le n (i + 1)
    have a3 : min (i + 1) (Prm.J n) ≤ K := le_trans (min_le_right _ _) hJK
    have h2B : (1 : ℕ) < 2 ^ B := Nat.one_lt_two_pow (by omega)
    generalize scheduleNext^[i + 1] (2 ^ n) = b at a2 hw
    generalize scheduleNext^[i] (2 ^ n) = a at a1 hw
    generalize 2 ^ n = M at a1 a2 hnB
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · split_ifs
      · exact natAbs_lt_of (M := 1) (by norm_num) (by norm_num) h2B
      · exact natAbs_lt_of (M := 1) (by norm_num) (by norm_num) h2B
    · exact natAbs_lt_of (M := M) (by omega) (by omega) hnB
    · split_ifs
      · exact natAbs_lt_of (M := M) (by omega) (by omega) hnB
      · exact natAbs_lt_of (M := M) (by omega) (by omega) hnB
    · exact natAbs_lt_of (by positivity) (by exact_mod_cast a2) hnB
    · exact natAbs_lt_of (by positivity) (by exact_mod_cast a3) hKB
  · refine ⟨by simp [hx0l], by simp [Atom.lmax], ?_⟩
    have : (stepP k (schedL k) (.var (k + 9)) (.var (k + 10))).lmax = 256 := by
      simp [stepP, schedL, letsP, LProg.lmax, Atom.lmax]
    rw [this]
    have : 2 ^ 8 < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) (by omega)
    simpa using this

/-! ### Loops whose body is a twin at every counter value -/


/-- **Write one value** of a fixed environment. -/
theorem outG_twin {k j : ℕ} (V : List ℤ) (hj : j < k) :
    IsTwin (.out (.var j)) k (fun xs _ => xs = V) (fun _ _ => [V.getD j 0]) (fun _ => 2)
      (fun _ => 0) :=
  TW5.weaken (TW5.out (.var j) hj _) (fun _ _ _ hp => hp) (fun xs _ _ hp => by subst hp; rfl)
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

end TN

end LP

end IBC

end LinearQuerySynthesis

