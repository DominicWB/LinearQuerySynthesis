import LinearQuerySynthesis.Consistency.UniformQGen.TW7.CfGen

/-!
`isq_twin` (integer square root by bisection), `cheb_twin` (`53` Chebyshev steps), `bisTail_twin`,
`bis_twin` (the bisection for `cosPi106`), with the value bounds of their states.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace CfP

open Exec Gen Refined.RS.GenA2.CfT

theorem natAbs_of_abs {v X : ℤ} {B : ℕ} (h : |v| ≤ X) (hX : X < 2 ^ B) : v.natAbs < 2 ^ B :=
  bnd (abs_le.1 h).1 (abs_le.1 h).2 hX

/-! ### Integer square roots -/

/-- The state of `isqP` after `i` steps. -/
def isqS (y i : ℕ) : ℤ × ℤ := (isqStep (y : ℤ))^[i] (0, (y : ℤ) + 1)

/-- The midpoint of step `i`. -/
def isqM (y i : ℕ) : ℤ := ((isqS y i).1 + (isqS y i).2) / 2

/-- The flag of step `i`. -/
def isqF (y i : ℕ) : ℤ := if isqM y i * isqM y i ≤ (y : ℤ) then 1 else 0

theorem isq_range (y : ℕ) : ∀ i : ℕ,
    0 ≤ (isqS y i).1 ∧ (isqS y i).1 ≤ (isqS y i).2 ∧ (isqS y i).2 ≤ (y : ℤ) + 1
  | 0 => by simp [isqS]; omega
  | i + 1 => by
    obtain ⟨h0, h1, h2⟩ := isq_range y i
    simp only [isqS] at h0 h1 h2 ⊢
    rw [Function.iterate_succ_apply']
    generalize (isqStep (y : ℤ))^[i] (0, (y : ℤ) + 1) = s at h0 h1 h2
    obtain ⟨lo, hi⟩ := s
    simp only at h0 h1 h2
    unfold isqStep
    split_ifs <;> simp only <;> omega

theorem isq_succ (y i : ℕ) : isqS y (i + 1) =
    ((isqS y i).1 + isqF y i * (isqM y i - (isqS y i).1), isqM y i + isqF y i * ((isqS y i).2 - isqM y i)) := by
  rw [isqS, Function.iterate_succ_apply', ← isqS]
  unfold isqStep isqF isqM
  split_ifs <;> simp

theorem isq_bounds (y K B i : ℕ) (hy : y + 1 ≤ 2 ^ K) (hB : 2 * K + 2 ≤ B) :
    ((isqS y i).1 + (isqS y i).2).natAbs < 2 ^ B ∧ (isqM y i).natAbs < 2 ^ B ∧
    (isqM y i * isqM y i).natAbs < 2 ^ B ∧ (isqF y i).natAbs < 2 ^ B ∧
    (isqM y i - (isqS y i).1).natAbs < 2 ^ B ∧ (isqF y i * (isqM y i - (isqS y i).1)).natAbs < 2 ^ B ∧
    ((isqS y i).1 + isqF y i * (isqM y i - (isqS y i).1)).natAbs < 2 ^ B ∧
    ((isqS y i).2 - isqM y i).natAbs < 2 ^ B ∧ (isqF y i * ((isqS y i).2 - isqM y i)).natAbs < 2 ^ B ∧
    (isqM y i + isqF y i * ((isqS y i).2 - isqM y i)).natAbs < 2 ^ B := by
  obtain ⟨r0, r1, r2⟩ := isq_range y i
  have hm : isqM y i = ((isqS y i).1 + (isqS y i).2) / 2 := rfl
  have hf : isqF y i = 0 ∨ isqF y i = 1 := by unfold isqF; split_ifs <;> simp
  have hK : ((y : ℤ) + 1) ≤ 2 ^ K := by exact_mod_cast hy
  have hN : 2 * ((y : ℤ) + 1) * ((y : ℤ) + 1) < 2 ^ B := by
    have h4 : (4 : ℤ) * 2 ^ K * 2 ^ K ≤ 2 ^ B := by
      calc (4 : ℤ) * 2 ^ K * 2 ^ K = 2 ^ (2 * K + 2) := by ring
        _ ≤ 2 ^ B := pow_le_pow_right₀ (by norm_num) hB
    have : (0 : ℤ) ≤ (y : ℤ) + 1 := by positivity
    have : (0 : ℤ) < 2 ^ K := by positivity
    nlinarith
  generalize isqF y i = f at *
  generalize isqM y i = mid at *
  generalize (isqS y i).1 = lo at *
  generalize (isqS y i).2 = hi at *
  generalize hM : (y : ℤ) + 1 = M at *
  generalize hNN : 2 * M * M = N at hN
  have hM1 : 1 ≤ M := by omega
  have h2M : 2 * M ≤ N := by subst hNN; nlinarith
  have hmid : lo ≤ mid ∧ mid ≤ hi := by omega
  have hmm : mid * mid ≤ N := by subst hNN; nlinarith
  have hmm0 : 0 ≤ mid * mid := mul_self_nonneg mid
  rcases hf with rfl | rfl <;>
    exact ⟨bnd (N := N) (by linarith) (by linarith) hN, bnd (N := N) (by linarith) (by linarith) hN,
      bnd (N := N) (by linarith) (by linarith) hN, bnd (N := N) (by linarith) (by linarith) hN,
      bnd (N := N) (by linarith) (by linarith) hN, bnd (N := N) (by linarith) (by linarith) hN,
      bnd (N := N) (by linarith) (by linarith) hN, bnd (N := N) (by linarith) (by linarith) hN,
      bnd (N := N) (by linarith) (by linarith) hN, bnd (N := N) (by linarith) (by linarith) hN⟩

/-- The work of `isqP` at `K` steps. -/
def isqW (K : ℕ) : ℕ := 70 * K + 70

theorem isq_twin (y K B : ℕ) (hy : y + 1 ≤ 2 ^ K) (hB : 2 * K + 2 ≤ B) :
    IsTwin isqP 2 (fun ys _ => ys = [(y : ℤ), (K : ℤ)] ∧ True)
      (fun _ _ => [(isqS y K).1, (isqS y K).2]) (fun _ => isqW K) (fun _ => B) := by
  have hNB : ((y : ℤ) + 1).natAbs < 2 ^ B := by
    have : y + 1 < 2 ^ B := lt_of_le_of_lt hy (Nat.pow_lt_pow_right (by norm_num) (by omega))
    omega
  have h : IsTwin isqP 2 (fun ys _ => ys = [(y : ℤ), (K : ℤ)] ∧ True)
      (fun _ _ => [(isqS y K).1, (isqS y K).2]) _ (fun _ => B) :=
    foldE (s := fun i => [(isqS y i).1, (isqS y i).2]) 2 rfl (by simp [Atom.WS]) (by simp [Atom.ev])
      (by omega) (by simp [Atom.lmax]) (fun i _ => by simp) (by simp [isqStepP, LProg.WS, Atom.WS, outsP])
      (bindE (x := (y : ℤ) + 1) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp [Atom.ev, Op.app])
        (xB hNB) (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) (by simp [Atom.ev, isqS])))
      (fun i a hi => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := isq_bounds y K B i hy hB
        have e := isq_succ y i
        exact hgetE (x := (isqS y i).1) (P' := fun m => HeapAt m a [(isqS y i).1, (isqS y i).2])
          (by simp [Atom.WS]) (fun m hm => readE hm 0 (by simp) (by simp [Atom.ev]) (by simp) hm)
          (bindE (x := (a : ℤ) + 1) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
            (by simp [Atom.ev, Op.app]) (addr_two (by simp))
          (hgetE (x := (isqS y i).2) (P' := fun _ => True) (by simp [Atom.WS])
            (fun m hm => readE hm 1 (by simp) (by simp [Atom.ev]) (by simp) trivial)
          (bindE (x := (isqS y i).1 + (isqS y i).2) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
            (by simp [Atom.ev, Op.app]) (xB b1)
          (bindE (x := isqM y i) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
            (by simp [Atom.ev, Op.app, isqM]) (xB b2)
          (bindE (x := isqM y i * isqM y i) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
            (by simp [Atom.ev, Op.app]) (xB b3)
          (bindE (x := isqF y i) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
            (by simp [Atom.ev, Op.app, isqF]) (xB b4)
          (bindE (x := isqM y i - (isqS y i).1) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
            (by simp [Atom.ev, Op.app]) (xB b5)
          (bindE (x := isqF y i * (isqM y i - (isqS y i).1)) (by simp) (by simp [Atom.WS])
            (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]) (xB b6)
          (bindE (x := (isqS y i).1 + isqF y i * (isqM y i - (isqS y i).1)) (by simp) (by simp [Atom.WS])
            (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]) (xB b7)
          (bindE (x := (isqS y i).2 - isqM y i) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
            (by simp [Atom.ev, Op.app]) (xB b8)
          (bindE (x := isqF y i * ((isqS y i).2 - isqM y i)) (by simp) (by simp [Atom.WS])
            (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]) (xB b9)
          (bindE (x := isqM y i + isqF y i * ((isqS y i).2 - isqM y i)) (by simp) (by simp [Atom.WS])
            (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]) (xB b10)
          (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) (by simp [Atom.ev, e])))))))))))))))
  exact wmono h (by simp only [isqW, List.length_cons, List.length_nil]; ring_nf; omega) le_rfl

/-- **The square root by `isqP`**: the first cell is `Nat.sqrt y`. -/
theorem isqS_fst (y K : ℕ) (hy : y + 1 ≤ 2 ^ K) : (isqS y K).1 = (Nat.sqrt y : ℤ) := isq_iter y K hy

/-! ### Chebyshev numerators -/

/-- The state of `chebP` after `i` steps. -/
def chebS (M D2 : ℤ) (i : ℕ) : ℤ × ℤ := (chebStep M D2)^[i] (1, M)

theorem cheb_succ (M D2 : ℤ) (i : ℕ) :
    chebS M D2 (i + 1) = ((chebS M D2 i).2, 2 * (M * (chebS M D2 i).2) - D2 * (chebS M D2 i).1) := by
  rw [chebS, Function.iterate_succ_apply', ← chebS]
  simp only [chebStep]
  congr 1
  ring

theorem cheb_bound (M : ℤ) (D : ℕ) (hM0 : 0 ≤ M) (hMD : M ≤ D) : ∀ i : ℕ,
    |(chebS M ((D : ℤ) * (D : ℤ)) i).1| ≤ (3 * (D : ℤ)) ^ i ∧
      |(chebS M ((D : ℤ) * (D : ℤ)) i).2| ≤ (3 * (D : ℤ)) ^ (i + 1)
  | 0 => by
    simp only [chebS, Function.iterate_zero, id_eq, pow_zero, abs_one, le_refl, zero_add, pow_one,
      true_and]
    rw [abs_of_nonneg hM0]
    linarith
  | i + 1 => by
    obtain ⟨h1, h2⟩ := cheb_bound M D hM0 hMD i
    rw [cheb_succ]
    refine ⟨h2, ?_⟩
    generalize (chebS M ((D : ℤ) * (D : ℤ)) i).1 = s1 at h1
    generalize (chebS M ((D : ℤ) * (D : ℤ)) i).2 = s2 at h2
    have hU : (0 : ℤ) ≤ (3 * (D : ℤ)) ^ i := by positivity
    have e1 : (3 * (D : ℤ)) ^ (i + 1) = 3 * D * (3 * (D : ℤ)) ^ i := by ring
    have e2 : (3 * (D : ℤ)) ^ (i + 1 + 1) = 9 * D * D * (3 * (D : ℤ)) ^ i := by ring
    rw [e1] at h2
    rw [e2]
    generalize (3 * (D : ℤ)) ^ i = U at hU h1 h2
    have hD0 : (0 : ℤ) ≤ D := by positivity
    have a1 : |M * s2| ≤ D * (3 * D * U) := by
      rw [abs_mul, abs_of_nonneg hM0]
      exact mul_le_mul hMD h2 (abs_nonneg _) hD0
    have a2 : |(D : ℤ) * D * s1| ≤ D * D * U := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have a3 : |2 * (M * s2) - D * D * s1| ≤ 2 * |M * s2| + |(D : ℤ) * D * s1| := by
      calc |2 * (M * s2) - D * D * s1| ≤ |2 * (M * s2)| + |(D : ℤ) * D * s1| := abs_sub _ _
        _ = 2 * |M * s2| + |(D : ℤ) * D * s1| := by rw [abs_mul]; norm_num
    have : (0 : ℤ) ≤ D * D * U := by positivity
    nlinarith

/-- The work of `chebP`. -/
def chebW : ℕ := 3200

theorem cheb_twin (M : ℤ) (D B : ℕ) (hM0 : 0 ≤ M) (hMD : M ≤ D) (hD : 1 ≤ D) (hB : 54 ≤ B)
    (hU : (3 * (D : ℤ)) ^ 54 < 2 ^ B) :
    IsTwin chebP 2 (fun ys _ => ys = [M, (D : ℤ) * (D : ℤ)] ∧ True)
      (fun _ _ => [(chebS M ((D : ℤ) * (D : ℤ)) 53).1, (chebS M ((D : ℤ) * (D : ℤ)) 53).2])
      (fun _ => chebW) (fun _ => B) := by
  have h : IsTwin chebP 2 (fun ys _ => ys = [M, (D : ℤ) * (D : ℤ)] ∧ True)
      (fun _ _ => [(chebS M ((D : ℤ) * (D : ℤ)) 53).1, (chebS M ((D : ℤ) * (D : ℤ)) 53).2]) _
      (fun _ => B) :=
    foldE (s := fun i => [(chebS M ((D : ℤ) * (D : ℤ)) i).1, (chebS M ((D : ℤ) * (D : ℤ)) i).2]) 2 rfl
      (by simp [Atom.WS]) (by simp [Atom.ev]) (by omega) (by simp [Atom.lmax]; omega) (fun i _ => by simp)
      (by simp [chebStepP, LProg.WS, Atom.WS, outsP])
      (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]; omega) (by simp [Atom.ev, chebS]))
      (fun i a hi => by
        obtain ⟨c1, c2⟩ := cheb_bound M D hM0 hMD i
        obtain ⟨-, c4⟩ := cheb_bound M D hM0 hMD (i + 1)
        have e := cheb_succ M ((D : ℤ) * (D : ℤ)) i
        have hD1' : (1 : ℤ) ≤ D := by exact_mod_cast hD
        have hD1 : (1 : ℤ) ≤ 3 * D := by linarith
        have hle : (3 * (D : ℤ)) ^ (i + 2) ≤ (3 * (D : ℤ)) ^ 54 := pow_le_pow_right₀ hD1 (by omega)
        have hD0 : (0 : ℤ) ≤ D := by positivity
        have hU0 : (0 : ℤ) ≤ (3 * (D : ℤ)) ^ i := by positivity
        have e1 : (3 * (D : ℤ)) ^ (i + 1) = 3 * D * (3 * (D : ℤ)) ^ i := by ring
        have e2 : (3 * (D : ℤ)) ^ (i + 2) = 9 * D * D * (3 * (D : ℤ)) ^ i := by ring
        have a1 : |M * (chebS M ((D : ℤ) * (D : ℤ)) i).2| ≤ (3 * (D : ℤ)) ^ (i + 2) := by
          rw [abs_mul, abs_of_nonneg hM0, e2]
          rw [e1] at c2
          have := mul_le_mul hMD c2 (abs_nonneg _) hD0
          nlinarith
        have a2 : |2 * (M * (chebS M ((D : ℤ) * (D : ℤ)) i).2)| ≤ (3 * (D : ℤ)) ^ (i + 2) := by
          rw [abs_mul, e2, abs_mul, abs_of_nonneg hM0]
          rw [e1] at c2
          have := mul_le_mul hMD c2 (abs_nonneg _) hD0
          have : (0 : ℤ) ≤ D * D * (3 * (D : ℤ)) ^ i := by positivity
          norm_num
          nlinarith
        have a3 : |(D : ℤ) * D * (chebS M ((D : ℤ) * (D : ℤ)) i).1| ≤ (3 * (D : ℤ)) ^ (i + 2) := by
          rw [abs_mul, abs_of_nonneg (by positivity), e2]
          have := mul_le_mul_of_nonneg_left c1 (by positivity : (0 : ℤ) ≤ D * D)
          nlinarith
        have hX := lt_of_le_of_lt hle hU
        exact hgetE (x := (chebS M ((D : ℤ) * (D : ℤ)) i).1)
          (P' := fun m => HeapAt m a [(chebS M ((D : ℤ) * (D : ℤ)) i).1, (chebS M ((D : ℤ) * (D : ℤ)) i).2])
          (by simp [Atom.WS]) (fun m hm => readE hm 0 (by simp) (by simp [Atom.ev]) (by simp) hm)
          (bindE (x := (a : ℤ) + 1) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
            (by simp [Atom.ev, Op.app]) (addr_two (by simp))
          (hgetE (x := (chebS M ((D : ℤ) * (D : ℤ)) i).2) (P' := fun _ => True) (by simp [Atom.WS])
            (fun m hm => readE hm 1 (by simp) (by simp [Atom.ev]) (by simp) trivial)
          (bindE (x := M * (chebS M ((D : ℤ) * (D : ℤ)) i).2) (by simp) (by simp [Atom.WS])
            (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]) (xB (natAbs_of_abs a1 hX))
          (bindE (x := 2 * (M * (chebS M ((D : ℤ) * (D : ℤ)) i).2)) (by simp) (by simp [Atom.WS])
            (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]) (xB (natAbs_of_abs a2 hX))
          (bindE (x := (D : ℤ) * D * (chebS M ((D : ℤ) * (D : ℤ)) i).1) (by simp) (by simp [Atom.WS])
            (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]) (xB (natAbs_of_abs a3 hX))
          (bindE (x := (chebS M ((D : ℤ) * (D : ℤ)) (i + 1)).2) (by simp) (by simp [Atom.WS])
            (by simp [Atom.WS]) (by rw [e]; simp [Atom.ev, Op.app])
            (xB (natAbs_of_abs c4 (lt_of_le_of_lt (by rw [show i + 1 + 1 = i + 2 by ring]) hX)))
          (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) (by simp [Atom.ev, e])))))))))
  exact wmono h (by simp only [chebW, List.length_cons, List.length_nil]; norm_num) le_rfl

/-! ### The bisection -/

/-- The end of a bisection step on exact parameters. -/
theorem bisTail_twin (lo hi t : ℤ) (D B : ℕ) (h0 : 0 ≤ lo) (h1 : lo ≤ hi) (h2 : hi ≤ D)
    (hD1 : (1 : ℤ) ≤ D) (hD : (D : ℤ) < 2 ^ B) :
    IsTwin bisTailP 4 (fun ys _ => ys = [lo, hi, (lo + hi) / 2, t] ∧ True)
      (fun _ _ => [lo + (if t ≤ 0 then 1 else 0) * ((lo + hi) / 2 - lo),
        (lo + hi) / 2 + (if t ≤ 0 then 1 else 0) * (hi - (lo + hi) / 2)]) (fun _ => 11) (fun _ => B) := by
  have hf : (if t ≤ 0 then (1 : ℤ) else 0) = 0 ∨ (if t ≤ 0 then (1 : ℤ) else 0) = 1 := by
    split_ifs <;> simp
  have hm : lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 ≤ hi := by omega
  have hb : ∀ v : ℤ, -(D : ℤ) ≤ v → v ≤ D → v.natAbs < 2 ^ B := fun v a b => bnd a b hD
  have hD0 : (0 : ℤ) ≤ D := by positivity
  generalize hF : (if t ≤ 0 then (1 : ℤ) else 0) = f at hf ⊢
  generalize hM : (lo + hi) / 2 = mid at hm ⊢
  have f0 : -(D : ℤ) ≤ f ∧ f ≤ D := by rcases hf with rfl | rfl <;> constructor <;> linarith
  have f1 : -(D : ℤ) ≤ f * (mid - lo) ∧ f * (mid - lo) ≤ D := by rcases hf with rfl | rfl <;> constructor <;> linarith
  have f2 : -(D : ℤ) ≤ lo + f * (mid - lo) ∧ lo + f * (mid - lo) ≤ D := by rcases hf with rfl | rfl <;> constructor <;> linarith
  have f3 : -(D : ℤ) ≤ f * (hi - mid) ∧ f * (hi - mid) ≤ D := by rcases hf with rfl | rfl <;> constructor <;> linarith
  have f4 : -(D : ℤ) ≤ mid + f * (hi - mid) ∧ mid + f * (hi - mid) ≤ D := by rcases hf with rfl | rfl <;> constructor <;> linarith
  exact wmono
    (bindE (x := f) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rw [← hF]; simp [Atom.ev, Op.app])
      (xB (hb f f0.1 f0.2))
    (bindE (x := mid - lo) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp [Atom.ev, Op.app])
      (xB (hb _ (by omega) (by omega)))
    (bindE (x := f * (mid - lo)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp [Atom.ev, Op.app])
      (xB (hb _ f1.1 f1.2))
    (bindE (x := lo + f * (mid - lo)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp [Atom.ev, Op.app]) (xB (hb _ f2.1 f2.2))
    (bindE (x := hi - mid) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp [Atom.ev, Op.app])
      (xB (hb _ (by omega) (by omega)))
    (bindE (x := f * (hi - mid)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp [Atom.ev, Op.app])
      (xB (hb _ f3.1 f3.2))
    (bindE (x := mid + f * (hi - mid)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp [Atom.ev, Op.app]) (xB (hb _ f4.1 f4.2))
    (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) (by simp [Atom.ev])))))))))
    (by simp) le_rfl

/-- The state of `bisP` after `i` steps. -/
def bisS (D L0 i : ℕ) : ℤ × ℤ := (bisStep ((D : ℤ) * (D : ℤ)))^[i] ((L0 : ℤ), (D : ℤ))

theorem bis_range (D L0 : ℕ) (h : L0 ≤ D) : ∀ i : ℕ,
    (L0 : ℤ) ≤ (bisS D L0 i).1 ∧ (bisS D L0 i).1 ≤ (bisS D L0 i).2 ∧ (bisS D L0 i).2 ≤ D
  | 0 => by simp [bisS]; exact_mod_cast h
  | i + 1 => by
    obtain ⟨h0, h1, h2⟩ := bis_range D L0 h i
    simp only [bisS] at h0 h1 h2 ⊢
    rw [Function.iterate_succ_apply']
    generalize (bisStep ((D : ℤ) * (D : ℤ)))^[i] ((L0 : ℤ), (D : ℤ)) = s at h0 h1 h2
    obtain ⟨lo, hi⟩ := s
    simp only at h0 h1 h2
    unfold bisStep
    split_ifs <;> simp only <;> omega

theorem bis_succ (D L0 i : ℕ) : bisS D L0 (i + 1) =
    ((bisS D L0 i).1 + (if (chebS (((bisS D L0 i).1 + (bisS D L0 i).2) / 2) ((D : ℤ) * (D : ℤ)) 53).1 ≤ 0
        then 1 else 0) * (((bisS D L0 i).1 + (bisS D L0 i).2) / 2 - (bisS D L0 i).1),
      ((bisS D L0 i).1 + (bisS D L0 i).2) / 2 +
        (if (chebS (((bisS D L0 i).1 + (bisS D L0 i).2) / 2) ((D : ℤ) * (D : ℤ)) 53).1 ≤ 0 then 1 else 0) *
          ((bisS D L0 i).2 - ((bisS D L0 i).1 + (bisS D L0 i).2) / 2)) := by
  rw [bisS, Function.iterate_succ_apply', ← bisS]
  unfold bisStep chebS
  split_ifs <;> simp

/-- The work of `bisP` at `K` steps. -/
def bisW (K : ℕ) : ℕ := 3300 * K + 100

theorem bis_twin (D L0 K B : ℕ) (hD : 1 ≤ D) (hL : L0 ≤ D) (hB : 54 ≤ B)
    (hU : (3 * (D : ℤ)) ^ 54 < 2 ^ B) :
    IsTwin bisP 4 (fun ys _ => ys = [(D : ℤ) * (D : ℤ), (D : ℤ), (L0 : ℤ), (K : ℤ)] ∧ True)
      (fun _ _ => [(bisS D L0 K).1, (bisS D L0 K).2]) (fun _ => bisW K) (fun _ => B) := by
  have hD1' : (1 : ℤ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℤ) ≤ 3 * D := by linarith
  have h3 : 3 * (D : ℤ) ≤ (3 * (D : ℤ)) ^ 54 := le_self_pow₀ hD1 (by norm_num)
  have hDB : 2 * (D : ℤ) < 2 ^ B := by
    have : (0 : ℤ) ≤ D := by positivity
    linarith
  have hS : ∀ i a : ℕ, IsTwin bisStepP 7
      (fun ys m => ys = [(D : ℤ) * (D : ℤ), (D : ℤ), (L0 : ℤ), (K : ℤ)] ++
        [(i : ℤ), (a : ℤ), (([(bisS D L0 i).1, (bisS D L0 i).2] : List ℤ).length : ℤ)] ∧
        HeapAt m a [(bisS D L0 i).1, (bisS D L0 i).2])
      (fun _ _ => [(bisS D L0 (i + 1)).1, (bisS D L0 (i + 1)).2]) (fun _ => _) (fun _ => B) := fun i a => by
    obtain ⟨r0, r1, r2⟩ := bis_range D L0 hL i
    have hL0 : (0 : ℤ) ≤ L0 := by positivity
    have e := bis_succ D L0 i
    exact hgetE (x := (bisS D L0 i).1) (P' := fun m => HeapAt m a [(bisS D L0 i).1, (bisS D L0 i).2])
      (by simp [Atom.WS]) (fun m hm => readE hm 0 (by simp) (by simp [Atom.ev]) (by simp) hm)
      (bindE (x := (a : ℤ) + 1) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
        (by simp [Atom.ev, Op.app]) (addr_two (by simp))
      (hgetE (x := (bisS D L0 i).2) (P' := fun _ => True) (by simp [Atom.WS])
        (fun m hm => readE hm 1 (by simp) (by simp [Atom.ev]) (by simp) trivial)
      (bindE (x := (bisS D L0 i).1 + (bisS D L0 i).2) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
        (by simp [Atom.ev, Op.app]) (xB (bnd (N := 2 * D) (by linarith) (by linarith) hDB))
      (bindE (x := ((bisS D L0 i).1 + (bisS D L0 i).2) / 2) (by simp) (by simp [Atom.WS])
        (by simp [Atom.WS]) (by simp [Atom.ev, Op.app])
        (xB (bnd (N := 2 * D) (by omega) (by omega) hDB))
      (letE (by simp)
        (callE (cheb_twin (((bisS D L0 i).1 + (bisS D L0 i).2) / 2) D B (by omega) (by omega) hD hB hU)
          (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax]) (by simp [argVals, Atom.ev]))
        (args := [.var 7, .var 9, .var 11, .var 15]) (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax])
        (fun j₁ j₂ j₃ => by simp [argVals, Atom.ev])
        (omono (bisTail_twin (bisS D L0 i).1 (bisS D L0 i).2
            (chebS (((bisS D L0 i).1 + (bisS D L0 i).2) / 2) ((D : ℤ) * (D : ℤ)) 53).1 D B (by omega) r1 r2
            hD1' (by linarith))
          (by rw [e])))))))
  have h : IsTwin bisP 4 (fun ys _ => ys = [(D : ℤ) * (D : ℤ), (D : ℤ), (L0 : ℤ), (K : ℤ)] ∧ True)
      (fun _ _ => [(bisS D L0 K).1, (bisS D L0 K).2]) _ (fun _ => B) :=
    foldE (s := fun i => [(bisS D L0 i).1, (bisS D L0 i).2]) 2 rfl (by simp [Atom.WS]) (by simp [Atom.ev])
      (by omega) (by simp [Atom.lmax]) (fun i _ => by simp) (hS 0 0).ws
      (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) (by simp [Atom.ev, bisS]))
      (fun i a _ => wmono (W' := 3244) (hS i a) (by simp [chebW]) le_rfl)
  exact wmono h (by simp only [bisW, List.length_cons, List.length_nil]; ring_nf; omega) le_rfl

end CfP

end LP

end IBC

end LinearQuerySynthesis

