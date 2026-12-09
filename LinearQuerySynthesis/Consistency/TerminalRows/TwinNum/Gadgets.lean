import LinearQuerySynthesis.Consistency.TerminalRows.TwinNum.Stage
import LinearQuerySynthesis.Consistency.TerminalRows.TwinNum.Arith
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


theorem drop_app {V l : List ℤ} {k : ℕ} (hV : V.length = k) (j : ℕ) :
    (V ++ l).drop (k + j) = l.drop j := by
  subst hV; simp [List.drop_append]

/-! ### Doubling -/

def powL (k : ℕ) : List Stp := [(.add, .var (k + 3), .var (k + 3))]

/-- `2^K` for `K = c` (the second state cell stays `0`). -/
def powG (k : ℕ) (c : Atom) (T : LProg) : LProg :=
  stageP k (.lit 1) (.lit 0) c (powL k) (.var (k + 6)) (.var (k + 5)) T

theorem powL_env {k : ℕ} {V : List ℤ} (hV : V.length = k) (i : ℕ) (h u v : ℤ) :
    letsEnv (powL k) (stepEnv V i h u v) = V ++ [(i : ℤ), h, h - 2, u, h - 2 + 1, v, u + u] := by
  simp only [powL, letsEnv, stepEnv, Atom.ev, Op.app, List.append_assoc, List.cons_append,
    List.nil_append, getD_app hV, List.getD_cons_succ, List.getD_cons_zero]

theorem powG_twin {k : ℕ} {c : Atom} {T : LProg} (V : List ℤ) (hV : V.length = k) (K : ℕ)
    (hcv : c.ev V = K) (hc : c.WS k) (hcl : c.lmax = 0) {O : List ℤ} {WT BT : ℕ}
    (hT : IsTwin T (k + 2) (fun ys _ => ys = V ++ [((2 ^ K : ℕ) : ℤ), 0]) (fun _ _ => O)
      (fun _ => WT) (fun _ => BT))
    (W B : ℕ) (hW : 13 + 14 * K + WT ≤ W) (hB : BT ≤ B) (hKB : K < B) (hB2 : 2 ≤ B) :
    IsTwin (powG k c T) k (fun xs _ => xs = V) (fun _ _ => O) (fun _ => W) (fun _ => B) := by
  refine stage_twin (x0 := .lit 1) (y0 := .lit 0) (c := c) (L := powL k) (fA := .var (k + 6))
    (gA := .var (k + 5)) V hV K (fun j => (((2 ^ j : ℕ) : ℤ), 0)) B hT trivial trivial hc hcl
    ⟨show k + 3 < k + 6 by omega, show k + 3 < k + 6 by omega, trivial⟩
    (show k + 6 < k + 6 + 1 by omega) (show k + 5 < k + 6 + 1 by omega)
    (by rw [hcv]; simp) (by simp [Atom.ev]) (fun i _ h => ?_) (fun i hi h w hw => ?_) ?_ W B
    (by simp only [powL, List.length_cons, List.length_nil]; omega) ⟨le_rfl, hB⟩
  · rw [powL_env hV]
    simp only [Atom.ev, getD_app hV, List.getD_cons_succ, List.getD_cons_zero, Prod.mk.injEq, and_true]
    push_cast
    ring
  · rw [powL_env hV, drop_app hV 6] at hw
    simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    have e2 : (((2 ^ i : ℕ) : ℤ) + ((2 ^ i : ℕ) : ℤ)).natAbs = 2 ^ (i + 1) := by
      rw [pow_succ]; omega
    rw [e2]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · refine ⟨by simp [Atom.lmax]; omega, by simp [Atom.lmax], ?_⟩
    have : (stepP k (powL k) (.var (k + 6)) (.var (k + 5))).lmax = 2 := by
      simp [stepP, powL, letsP, LProg.lmax, Atom.lmax]
    rw [this]
    have : 2 ^ 1 < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) (by omega)
    simpa using this


theorem natAbs_lt_of {w : ℤ} {M B : ℕ} (h0 : 0 ≤ w) (h1 : w ≤ (M : ℤ)) (hM : M < 2 ^ B) :
    w.natAbs < 2 ^ B := by
  have := Int.natAbs_of_nonneg h0
  have : w.natAbs ≤ M := by omega
  omega

/-! ### Size -/

def sizeL (k : ℕ) : List Stp :=
  [(.lt, .lit 0, .var (k + 3)), (.div, .var (k + 3), .lit 2), (.add, .var (k + 5), .var (k + 6))]

/-- `Nat.size x` for `x = x0 < 2^K`, `K = c` (the first state cell ends at `0`). -/
def sizeG (k : ℕ) (x0 c : Atom) (T : LProg) : LProg :=
  stageP k x0 (.lit 0) c (sizeL k) (.var (k + 7)) (.var (k + 8)) T

theorem sizeL_env {k : ℕ} {V : List ℤ} (hV : V.length = k) (i : ℕ) (h u v : ℤ) :
    letsEnv (sizeL k) (stepEnv V i h u v) = V ++ [(i : ℤ), h, h - 2, u, h - 2 + 1, v,
      (if 0 < u then 1 else 0), u / 2, v + (if 0 < u then 1 else 0)] := by
  simp only [sizeL, letsEnv, stepEnv, Atom.ev, Op.app, List.append_assoc, List.cons_append,
    List.nil_append, getD_app hV, List.getD_cons_succ, List.getD_cons_zero]

theorem size_vals (x i : ℕ) :
    ((x / 2 ^ i : ℕ) : ℤ) / 2 = ((x / 2 ^ (i + 1) : ℕ) : ℤ) ∧
      ((min i (Nat.size x) : ℕ) : ℤ) + (if (0 : ℤ) < ((x / 2 ^ i : ℕ) : ℤ) then 1 else 0) =
        ((min (i + 1) (Nat.size x) : ℕ) : ℤ) := by
  refine ⟨?_, ?_⟩
  · rw [pow_succ, ← Nat.div_div_eq_div_mul, Int.natCast_div]
    rfl
  · rw [TNA.size_step x i]
    by_cases hp : 0 < x / 2 ^ i
    · have hp' : (0 : ℤ) < ((x / 2 ^ i : ℕ) : ℤ) := by exact_mod_cast hp
      simp only [hp, hp', ↓reduceIte]
      push_cast
      ring
    · have hp' : ¬ (0 : ℤ) < ((x / 2 ^ i : ℕ) : ℤ) := by exact_mod_cast hp
      simp only [hp, hp', ↓reduceIte]
      push_cast
      ring

theorem sizeG_twin {k : ℕ} {x0 c : Atom} {T : LProg} (V : List ℤ) (hV : V.length = k) (x K : ℕ)
    (hxv : x0.ev V = x) (hcv : c.ev V = K) (hxK : x < 2 ^ K) (hx0 : x0.WS k) (hx0l : x0.lmax = 0)
    (hc : c.WS k) (hcl : c.lmax = 0) {O : List ℤ} {WT BT : ℕ}
    (hT : IsTwin T (k + 2) (fun ys _ => ys = V ++ [0, (Nat.size x : ℤ)]) (fun _ _ => O)
      (fun _ => WT) (fun _ => BT))
    (W B : ℕ) (hW : 13 + 16 * K + WT ≤ W) (hB : BT ≤ B) (hxB : x < 2 ^ B) (hB2 : 2 ≤ B) :
    IsTwin (sizeG k x0 c T) k (fun xs _ => xs = V) (fun _ _ => O) (fun _ => W) (fun _ => B) := by
  have hsK : Nat.size x ≤ K := TNA.size_le_of_lt hxK
  have hsx : Nat.size x ≤ x := TNA.size_le_of_lt Nat.lt_two_pow_self
  have eK : ((((x / 2 ^ K : ℕ) : ℤ), ((min K (Nat.size x) : ℕ) : ℤ)) : ℤ × ℤ) = (0, (Nat.size x : ℤ)) := by
    rw [Nat.div_eq_of_lt hxK, min_eq_right hsK]; rfl
  refine stage_twin (x0 := x0) (y0 := .lit 0) (c := c) (L := sizeL k) (fA := .var (k + 7))
    (gA := .var (k + 8)) V hV K (fun j => (((x / 2 ^ j : ℕ) : ℤ), ((min j (Nat.size x) : ℕ) : ℤ))) B
    (by rw [eK]; exact hT) hx0 trivial hc hcl
    ⟨trivial, show k + 3 < k + 6 by omega, show k + 3 < k + 6 + 1 by omega, trivial,
      show k + 5 < k + 6 + 1 + 1 by omega, show k + 6 < k + 6 + 1 + 1 by omega, trivial⟩
    (show k + 7 < k + 6 + 3 by omega) (show k + 8 < k + 6 + 3 by omega)
    (by rw [hcv]; simp) (by rw [hxv]; simp [Atom.ev]) (fun i _ h => ?_) (fun i hi h w hw => ?_) ?_ W B
    (by simp only [sizeL, List.length_cons, List.length_nil]; omega) ⟨le_rfl, hB⟩
  · obtain ⟨v1, v2⟩ := size_vals x i
    rw [sizeL_env hV]
    simp only [Atom.ev, getD_app hV, List.getD_cons_succ, List.getD_cons_zero, v1, v2]
  · obtain ⟨v1, v2⟩ := size_vals x i
    rw [sizeL_env hV, drop_app hV 6] at hw
    simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false, v1,
      v2] at hw
    have d1 : x / 2 ^ (i + 1) ≤ x := Nat.div_le_self _ _
    have d2 : min (i + 1) (Nat.size x) ≤ x := le_trans (min_le_right _ _) hsx
    have h2B : (1 : ℕ) < 2 ^ B := Nat.one_lt_two_pow (by omega)
    rcases hw with rfl | rfl | rfl
    · split_ifs
      · exact natAbs_lt_of (M := 1) (by norm_num) (by norm_num) h2B
      · exact natAbs_lt_of (M := 1) (by norm_num) (by norm_num) h2B
    · exact natAbs_lt_of (by positivity) (by exact_mod_cast d1) hxB
    · exact natAbs_lt_of (by positivity) (by exact_mod_cast d2) hxB
  · refine ⟨by simp [hx0l], by simp [Atom.lmax], ?_⟩
    have : (stepP k (sizeL k) (.var (k + 7)) (.var (k + 8))).lmax = 2 := by
      simp [stepP, sizeL, letsP, LProg.lmax, Atom.lmax]
    rw [this]
    have : 2 ^ 1 < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) (by omega)
    simpa using this



/-! ### Loops whose body is a twin at every counter value -/

theorem twin_forall {T : LProg} {k : ℕ} {E : ℕ → List ℤ} {O : ℕ → List ℤ} {W B : ℕ}
    (f : List ℤ → ℕ) (hf : ∀ u, f (E u) = u) (P : ℕ → Prop) (hws : T.WS k)
    (h : ∀ u, P u → IsTwin T k (fun ys _ => ys = E u) (fun _ _ => O u) (fun _ => W) (fun _ => B)) :
    IsTwin T k (fun ys _ => ∃ u, P u ∧ ys = E u) (fun ys _ => O (f ys)) (fun _ => W) (fun _ => B) where
  ws := hws
  run xs m hk hp := by
    obtain ⟨u, hu, rfl⟩ := hp
    rw [hf]
    exact (h u hu).run _ m hk rfl
  work xs m hk hp := by
    obtain ⟨u, hu, rfl⟩ := hp
    exact (h u hu).work _ m hk rfl
  fits Z xs m hk hp := by
    obtain ⟨u, hu, rfl⟩ := hp
    exact (h u hu).fits Z _ m hk rfl

/-- **A loop of `K = c` rounds on a fixed environment**, the body a twin at every counter value
below `K`. -/
theorem loopG_twin {k : ℕ} {c : Atom} {body : LProg} (V : List ℤ) (hV : V.length = k) (K : ℕ)
    (hcv : c.ev V = K) (hc : c.WS k) (hcl : c.lmax = 0) (g : ℕ → List ℤ) {WB BB : ℕ}
    (hws : body.WS (k + 1))
    (hb : ∀ u < K, IsTwin body (k + 1) (fun ys _ => ys = V ++ [(u : ℤ)]) (fun _ _ => g u)
      (fun _ => WB) (fun _ => BB))
    (W B : ℕ) (hW : 2 + K * (WB + 2) ≤ W) (hB : BB ≤ B) :
    IsTwin (.loop c body) k (fun xs _ => xs = V) (fun _ _ => (List.range K).flatMap g) (fun _ => W)
      (fun _ => B) := by
  have hf : ∀ u : ℕ, ((V ++ [(u : ℤ)]).getD k 0).toNat = u := fun u => by
    have := getD_app (l := [(u : ℤ)]) hV 0
    simp only [Nat.add_zero, List.getD_cons_zero] at this
    rw [this]; simp
  have hT := twin_forall (fun ys => (ys.getD k 0).toNat) hf (fun u => u < K) hws hb
  refine TW5.loop c hc hT (fun _ _ _ _ => True) (fun _ u => g u) (fun _ _ _ _ => trivial)
    (fun xs m i m' _ hp hi _ => ?_) (fun xs m _ hp => ?_) (fun xs m _ hp => ?_)
    (fun _ _ _ _ _ _ => hB) hcl
  · subst hp
    rw [hcv] at hi
    simp only [Int.toNat_natCast] at hi
    exact ⟨⟨i, hi, rfl⟩, by simp only [hf], trivial⟩
  · subst hp; rw [hcv]; simp
  · subst hp
    rw [hcv]
    simp only [Int.toNat_natCast, Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact hW


end TN

end LP

end IBC

end LinearQuerySynthesis

