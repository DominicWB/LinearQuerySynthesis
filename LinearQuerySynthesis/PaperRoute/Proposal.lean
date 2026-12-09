/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Columns

/-!
# Appendix F.2: the proposal bound (F.27) derived from the interval estimates

`Columns.lean` proves the scalar steps behind Eq. (F.27) of Appendix F.2 ("Estimates for output
intervals") one at a time, and its `proposal_lower_bound` takes the net distortion `1/2 ≤ ρ` along
a root-to-leaf path as a hypothesis. This file composes the steps along a path of the binary tree
of prefixes and derives (F.27) from the interval estimates (F.24). 

## Model

* The depth is `ℓ = h₀ = log₂ k'`, so `k' = 2 ^ ℓ`. A leaf is a bit string `x : Fin ℓ → Bool`;
  bit `0` is the first split.
* `prefixInterval j x` is the interval `I` of the leaves that agree with `x` on the first `j`
  bits (the node of depth `j` above `x`); `intervalMass p I` is its mass `∑ y ∈ I, p y`.
* An estimate is a function `est` of the interval. `augmentedMass est I = est I + |I|/(16 k')`.
* `branchProb est i x` is the probability of stepping, at the split of depth `i`, to the child
  that contains `x`: its augmented estimate divided by the sum of the augmented estimates of the
  two children.
* `ρ I` is the rounded probability stored at the node `I` for its child with next bit `false`;
  the other child receives the complement `1 - ρ I` (`roundedBranchProb`). The proposal
  probability `roundedProposal ρ x` of the leaf `x` is the product of these along its path.

## Main statements

* `branch_ratio_le`, `branch_ratio_bounds`: the two-sided bound for one split,
  complementing `branch_ratio_ge`.
* `branch_estimate_sum_lt_two`: the two augmented estimates at a split sum to less than two.
* `rounded_branch_ge`: one split of the rounded proposal.
* `rounding_power_ge`: the rounding factor `31/32` along a path, including depth zero.
* `path_product_bounds`, `path_product_rounded_ge`: the products along an abstract path.
* `prod_branchProb_intervalMass`: with exact masses the path product is
  `(16/17) pᵢ + 1/(17k')`.
* `prod_branchProb_bounds`: without rounding the path product is within `[7/8, 8/7]` of that.
* `prod_ge_half_of_estimates`: any per-split values within the rounding error of the computed
  branch probabilities have product at least half the ideal augmented probability.
* `proposal_ge_of_estimates`: Eq. (F.27), `qᵢ ≥ (8/17) pᵢ + 1/(34k')`, with no hypothesis on the
  path product.
-/

namespace LinearQuerySynthesis

open Finset

/-! ### One split -/

/-- Appendix F.2, the upper side of "the ratio of a computed branch probability to its exact
augmented value lies between `(1-ζ)/(1+ζ)` and its reciprocal": if `0 ≤ m̂ₐ ≤ (1+ζ) mₐ` and
`(1-ζ) m_b ≤ m̂_b`, the estimated branch probability is at most `(1+ζ)/(1-ζ)` times the exact one.
This is the upper counterpart of `branch_ratio_ge` in `Columns.lean`. -/
theorem branch_ratio_le {ma mb ea eb ζ : ℝ} (ha : 0 < ma) (hb : 0 < mb) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hea0 : 0 ≤ ea) (hea : ea ≤ (1 + ζ) * ma) (heb : (1 - ζ) * mb ≤ eb) :
    ea / (ea + eb) ≤ (1 + ζ) / (1 - ζ) * (ma / (ma + mb)) := by
  have heb0 : 0 < eb := lt_of_lt_of_le (by nlinarith) heb
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by nlinarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hea) heb0.le, mul_nonneg hea0 (sub_nonneg.2 heb),
    mul_nonneg (mul_nonneg hζ0 hea0) ha.le]

/-- Appendix F.2: "At each split the numerator and denominator are both within a factor `1 ± ζ`
of their exact augmented values. Thus the ratio of a computed branch probability to its exact
augmented value lies between `(1-ζ)/(1+ζ)` and its reciprocal." Both sides at once, from
`branch_ratio_ge` (`Columns.lean`) and `branch_ratio_le`. -/
theorem branch_ratio_bounds {ma mb ea eb ζ : ℝ} (ha : 0 < ma) (hb : 0 < mb) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hea : (1 - ζ) * ma ≤ ea) (hea' : ea ≤ (1 + ζ) * ma)
    (heb : (1 - ζ) * mb ≤ eb) (heb' : eb ≤ (1 + ζ) * mb) :
    (1 - ζ) / (1 + ζ) * (ma / (ma + mb)) ≤ ea / (ea + eb) ∧
      ea / (ea + eb) ≤ (1 + ζ) / (1 - ζ) * (ma / (ma + mb)) :=
  ⟨branch_ratio_ge ha hb hζ0 hζ1 hea heb heb',
    branch_ratio_le ha hb hζ0 hζ1 (le_trans (by nlinarith) hea) hea' heb⟩

/-- Appendix F.2: "the sum for the two is less than two". The two augmented estimates at a split
are at most `1 + ζ` times exact augmented masses whose sum is at most the root mass `17/16`, and
`ζ ≤ 1/16`. This derives the hypothesis `a + b < 2` of `branch_prob_floor` in `Columns.lean`. -/
theorem branch_estimate_sum_lt_two {ma mb ea eb ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 1 / 16)
    (hea : ea ≤ (1 + ζ) * ma) (heb : eb ≤ (1 + ζ) * mb) (hm : ma + mb ≤ 17 / 16) :
    ea + eb < 2 := by
  nlinarith [mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℝ) ≤ 1 + ζ)]

/-- Appendix F.2, one split of the rounded proposal: a value `πr` within
`1/(1024 k' max(1,h₀))` of the computed branch probability is at least
`(1 - 1/(32 max(1,h₀))) (1-ζ)/(1+ζ)` times the exact augmented branch probability. This chains
`branch_ratio_ge`, `branch_prob_floor` and `branch_rounding_loss` of `Columns.lean`. -/
theorem rounded_branch_ge {ma mb ea eb ζ k' h πr : ℝ} (ha : 0 < ma) (hb : 0 < mb)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hk : 0 < k') (hh : 1 ≤ h)
    (hea : (1 - ζ) * ma ≤ ea) (heb : (1 - ζ) * mb ≤ eb) (heb' : eb ≤ (1 + ζ) * mb)
    (hfloor : 1 / (16 * k') ≤ ea) (hsum : ea + eb < 2)
    (hr : |πr - ea / (ea + eb)| ≤ 1 / (1024 * k' * h)) :
    (1 - 1 / (32 * h)) * ((1 - ζ) / (1 + ζ) * (ma / (ma + mb))) ≤ πr := by
  have heb0 : 0 ≤ eb := le_trans (mul_nonneg (by linarith) hb.le) heb
  have hratio := branch_ratio_ge ha hb hζ0 hζ1 hea heb heb'
  have hfl := branch_prob_floor hk hfloor heb0 hsum
  have hπ0 : 0 < ea / (ea + eb) := lt_of_lt_of_le (by positivity) hfl
  have hloss := branch_rounding_loss hk hh hfl hr
  rw [le_div_iff₀ hπ0] at hloss
  have hc : 0 ≤ 1 - 1 / (32 * h) := by
    have : 1 / (32 * h) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left hratio hc) hloss

/-! ### Products along an abstract path -/

/-- Appendix F.2: "If `ζ ≤ 1/[16 max(1,h₀)]`, the product of the lower bounds along a path is at
least `(1-2ζ)^{h₀} ≥ 1 - 2h₀ζ ≥ 7/8` and the upper product is at most `8/7`." For a path with
`ℓ` splits, on-path exact augmented masses `ma i`, sibling masses `mb i` and estimates within
`1 ± ζ`, the product of the computed branch probabilities is within `[7/8, 8/7]` of the product
of the exact ones. This composes `branch_ratio_bounds` with `distortion_bounds`
(`Columns.lean`). -/
theorem path_product_bounds {ℓ : ℕ} {ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ζ * (16 * max 1 (ℓ : ℝ)) ≤ 1) (ma mb ea eb : Fin ℓ → ℝ)
    (hma : ∀ i, 0 < ma i) (hmb : ∀ i, 0 < mb i)
    (hea : ∀ i, (1 - ζ) * ma i ≤ ea i) (hea' : ∀ i, ea i ≤ (1 + ζ) * ma i)
    (heb : ∀ i, (1 - ζ) * mb i ≤ eb i) (heb' : ∀ i, eb i ≤ (1 + ζ) * mb i) :
    7 / 8 * ∏ i, ma i / (ma i + mb i) ≤ ∏ i, ea i / (ea i + eb i) ∧
      ∏ i, ea i / (ea i + eb i) ≤ 8 / 7 * ∏ i, ma i / (ma i + mb i) := by
  have hm : (1 : ℝ) ≤ max 1 (ℓ : ℝ) := le_max_left _ _
  have hζ1 : ζ < 1 := by nlinarith
  obtain ⟨hlow, hupp⟩ := distortion_bounds hζ0 hζ
  have hR0 : ∀ i, 0 ≤ ma i / (ma i + mb i) := fun i =>
    div_nonneg (hma i).le (add_pos (hma i) (hmb i)).le
  have hP0 : 0 ≤ ∏ i, ma i / (ma i + mb i) := prod_nonneg fun i _ => hR0 i
  have hc0 : 0 ≤ (1 - ζ) / (1 + ζ) := div_nonneg (by linarith) (by linarith)
  have hb := fun i =>
    branch_ratio_bounds (hma i) (hmb i) hζ0 hζ1 (hea i) (hea' i) (heb i) (heb' i)
  constructor
  · calc 7 / 8 * ∏ i, ma i / (ma i + mb i)
        ≤ ((1 - ζ) / (1 + ζ)) ^ ℓ * ∏ i, ma i / (ma i + mb i) :=
          mul_le_mul_of_nonneg_right hlow hP0
      _ = ∏ i : Fin ℓ, (1 - ζ) / (1 + ζ) * (ma i / (ma i + mb i)) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      _ ≤ ∏ i, ea i / (ea i + eb i) :=
          Finset.prod_le_prod₀ (fun i _ => mul_nonneg hc0 (hR0 i)) fun i _ => (hb i).1
  · have he0 : ∀ i, 0 ≤ ea i / (ea i + eb i) := fun i =>
      le_trans (mul_nonneg hc0 (hR0 i)) (hb i).1
    calc ∏ i, ea i / (ea i + eb i)
        ≤ ∏ i : Fin ℓ, (1 + ζ) / (1 - ζ) * (ma i / (ma i + mb i)) :=
          Finset.prod_le_prod₀ (fun i _ => he0 i) fun i _ => (hb i).2
      _ = ((1 + ζ) / (1 - ζ)) ^ ℓ * ∏ i, ma i / (ma i + mb i) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      _ ≤ 8 / 7 * ∏ i, ma i / (ma i + mb i) := mul_le_mul_of_nonneg_right hupp hP0

/-- Appendix F.2: "The relative loss is at most `1/[32 max(1,h₀)]` per split, giving a factor of
at least `31/32` along the path. When `h₀ = 0` there is no split." The form with `max(1, ℓ)` of
`rounding_product_bound` (`Columns.lean`), which covers `ℓ = 0`. -/
theorem rounding_power_ge (ℓ : ℕ) :
    31 / 32 ≤ (1 - 1 / (32 * max 1 (ℓ : ℝ))) ^ ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | h
  · norm_num
  · rw [max_eq_right (by exact_mod_cast h)]
    exact (rounding_product_bound h).1

/-- Appendix F.2, the net distortion along a path, which `proposal_lower_bound` (`Columns.lean`)
assumes as `1/2 ≤ ρ`: for a path with `ℓ` splits, exact augmented masses `ma i` (on the path) and
`mb i` (sibling), estimates within `1 ± ζ` with `ζ ≤ 1/[16 max(1,ℓ)]`, each on-path estimate at
least `1/(16k')`, each pair of estimates summing to less than two, and values `πr i` within
`1/[1024 k' max(1,ℓ)]` of the computed branch probabilities, the product of the `πr i` is at
least `(7/8)(31/32) ≥ 1/2` times the product of the exact branch probabilities. -/
theorem path_product_rounded_ge {ℓ : ℕ} {ζ k' : ℝ} (hk : 0 < k') (hζ0 : 0 ≤ ζ)
    (hζ : ζ * (16 * max 1 (ℓ : ℝ)) ≤ 1) (ma mb ea eb πr : Fin ℓ → ℝ)
    (hma : ∀ i, 0 < ma i) (hmb : ∀ i, 0 < mb i)
    (hea : ∀ i, (1 - ζ) * ma i ≤ ea i)
    (heb : ∀ i, (1 - ζ) * mb i ≤ eb i) (heb' : ∀ i, eb i ≤ (1 + ζ) * mb i)
    (hfloor : ∀ i, 1 / (16 * k') ≤ ea i) (hsum : ∀ i, ea i + eb i < 2)
    (hr : ∀ i, |πr i - ea i / (ea i + eb i)| ≤ 1 / (1024 * k' * max 1 (ℓ : ℝ))) :
    1 / 2 * ∏ i, ma i / (ma i + mb i) ≤ ∏ i, πr i := by
  have hm : (1 : ℝ) ≤ max 1 (ℓ : ℝ) := le_max_left _ _
  have hζ1 : ζ < 1 := by nlinarith
  have hlow := (distortion_bounds hζ0 hζ).1
  have hround := rounding_power_ge ℓ
  have hR0 : ∀ i, 0 ≤ ma i / (ma i + mb i) := fun i =>
    div_nonneg (hma i).le (add_pos (hma i) (hmb i)).le
  have hP0 : 0 ≤ ∏ i, ma i / (ma i + mb i) := prod_nonneg fun i _ => hR0 i
  have hc0 : 0 ≤ (1 - ζ) / (1 + ζ) := div_nonneg (by linarith) (by linarith)
  have hd0 : 0 ≤ 1 - 1 / (32 * max 1 (ℓ : ℝ)) := by
    have : 1 / (32 * max 1 (ℓ : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hconst : (1 / 2 : ℝ) ≤
      (1 - 1 / (32 * max 1 (ℓ : ℝ))) ^ ℓ * ((1 - ζ) / (1 + ζ)) ^ ℓ := by
    calc (1 / 2 : ℝ) ≤ 31 / 32 * (7 / 8) := by norm_num
      _ ≤ _ := mul_le_mul hround hlow (by norm_num) (pow_nonneg hd0 ℓ)
  calc 1 / 2 * ∏ i, ma i / (ma i + mb i)
      ≤ (1 - 1 / (32 * max 1 (ℓ : ℝ))) ^ ℓ * ((1 - ζ) / (1 + ζ)) ^ ℓ *
          ∏ i, ma i / (ma i + mb i) := mul_le_mul_of_nonneg_right hconst hP0
    _ = ∏ i : Fin ℓ, (1 - 1 / (32 * max 1 (ℓ : ℝ))) *
          ((1 - ζ) / (1 + ζ) * (ma i / (ma i + mb i))) := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ,
          Fintype.card_fin, mul_assoc]
    _ ≤ ∏ i, πr i :=
        Finset.prod_le_prod₀ (fun i _ => mul_nonneg hd0 (mul_nonneg hc0 (hR0 i))) fun i _ =>
          rounded_branch_ge (hma i) (hmb i) hζ0 hζ1 hk hm (hea i) (heb i) (heb' i)
            (hfloor i) (hsum i) (hr i)

/-! ### The binary tree of prefixes -/

section Tree

variable {ℓ : ℕ}

/-- The interval of the leaves that share the first `j` bits of `x`: the node of depth `j` on
the path to the leaf `x` in the binary tree of prefixes (Appendix F.2). -/
def prefixInterval (j : ℕ) (x : Fin ℓ → Bool) : Finset (Fin ℓ → Bool) :=
  univ.filter fun y => ∀ i : Fin ℓ, (i : ℕ) < j → y i = x i

/-- The leaf `x` with bit `i` flipped. `prefixInterval (i + 1) (flipBit i x)` is the sibling of
`prefixInterval (i + 1) x`. -/
def flipBit (i : Fin ℓ) (x : Fin ℓ → Bool) : Fin ℓ → Bool :=
  Function.update x i (!x i)

/-- The mass of an interval: the total probability of its leaves (Appendix F.2). -/
def intervalMass (p : (Fin ℓ → Bool) → ℝ) (I : Finset (Fin ℓ → Bool)) : ℝ :=
  ∑ y ∈ I, p y

/-- Appendix F.2: "Add `|I|/(16k')` to the estimated mass of each interval", with `k' = 2 ^ ℓ`. -/
noncomputable def augmentedMass (m : Finset (Fin ℓ → Bool) → ℝ) (I : Finset (Fin ℓ → Bool)) : ℝ :=
  m I + (I.card : ℝ) / (16 * 2 ^ ℓ)

/-- Appendix F.2: "at each split choose a subinterval in proportion to its augmented estimate".
The probability, at the node of depth `i` above the leaf `x`, of the child that contains `x`:
its augmented mass over the sum of the augmented masses of the two children. -/
noncomputable def branchProb (m : Finset (Fin ℓ → Bool) → ℝ) (i : Fin ℓ)
    (x : Fin ℓ → Bool) : ℝ :=
  augmentedMass m (prefixInterval (i + 1) x) /
    (augmentedMass m (prefixInterval (i + 1) x) +
      augmentedMass m (prefixInterval (i + 1) (flipBit i x)))

/-- Appendix F.2, round one probability and "use its complement for the other": `ρ I` is the
rounded probability stored at the node `I` for its child with next bit `false`; the child with
next bit `true` receives `1 - ρ I`. -/
def roundedBranchProb (ρ : Finset (Fin ℓ → Bool) → ℝ) (i : Fin ℓ) (x : Fin ℓ → Bool) : ℝ :=
  if x i then 1 - ρ (prefixInterval i x) else ρ (prefixInterval i x)

/-- The proposal probability `qᵢ` of a leaf: the product of the stored binary branch
probabilities along its path (Appendix F.2). -/
def roundedProposal (ρ : Finset (Fin ℓ → Bool) → ℝ) (x : Fin ℓ → Bool) : ℝ :=
  ∏ i, roundedBranchProb ρ i x

/-- Appendix F.2, binary tree of prefixes: membership in the interval of the leaves with a given
prefix of length `j`. -/
@[simp] theorem mem_prefixInterval {j : ℕ} {x y : Fin ℓ → Bool} :
    y ∈ prefixInterval j x ↔ ∀ i : Fin ℓ, (i : ℕ) < j → y i = x i := by
  simp [prefixInterval]

/-- Appendix F.2, binary tree of prefixes: every node on the path to the leaf `x` contains `x`. -/
theorem self_mem_prefixInterval (j : ℕ) (x : Fin ℓ → Bool) : x ∈ prefixInterval j x := by
  simp

/-- Appendix F.2, binary tree of prefixes: the root (depth `0`) is the set of all leaves. -/
theorem prefixInterval_zero (x : Fin ℓ → Bool) : prefixInterval 0 x = univ := by
  ext y; simp

/-- Appendix F.2, binary tree of prefixes: the node of depth `ℓ = h₀` above `x` is the leaf `x`
alone. -/
theorem prefixInterval_depth (x : Fin ℓ → Bool) : prefixInterval ℓ x = {x} := by
  ext y
  simp only [mem_prefixInterval, mem_singleton]
  exact ⟨fun h => funext fun i => h i i.isLt, fun h i _ => by rw [h]⟩

/-- Appendix F.2, the sibling at a split: `flipBit i x` has the opposite bit `i`. -/
@[simp] theorem flipBit_apply_self (i : Fin ℓ) (x : Fin ℓ → Bool) : flipBit i x i = !x i := by
  simp [flipBit]

/-- Appendix F.2, the sibling at a split: `flipBit i x` agrees with `x` away from bit `i`. -/
theorem flipBit_apply_of_ne {i k : Fin ℓ} (h : k ≠ i) (x : Fin ℓ → Bool) :
    flipBit i x k = x k := by
  simp [flipBit, h]

/-- Appendix F.2, the sibling at a split: the sibling of the sibling is the node itself. -/
@[simp] theorem flipBit_flipBit (i : Fin ℓ) (x : Fin ℓ → Bool) : flipBit i (flipBit i x) = x := by
  ext k
  by_cases h : k = i
  · subst h; simp
  · rw [flipBit_apply_of_ne h, flipBit_apply_of_ne h]

/-- Appendix F.2, binary tree of prefixes: flipping bit `i` does not change the node of depth `i`,
so the two children of a split have the same parent. -/
theorem prefixInterval_flipBit (i : Fin ℓ) (x : Fin ℓ → Bool) :
    prefixInterval i (flipBit i x) = prefixInterval i x := by
  ext y
  simp only [mem_prefixInterval]
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  rw [flipBit_apply_of_ne (Fin.ne_of_val_ne hk.ne)]

/-- Appendix F.2, binary tree of prefixes: a node of depth `i < ℓ` is the union of its two
children. -/
theorem prefixInterval_eq_union (i : Fin ℓ) (x : Fin ℓ → Bool) :
    prefixInterval i x = prefixInterval (i + 1) x ∪ prefixInterval (i + 1) (flipBit i x) := by
  ext y
  simp only [mem_union, mem_prefixInterval]
  constructor
  · intro h
    by_cases hy : y i = x i
    · left
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
      · exact h k hk
      · rw [Fin.ext hk]; exact hy
    · right
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
      · rw [flipBit_apply_of_ne (Fin.ne_of_val_ne hk.ne)]; exact h k hk
      · rw [Fin.ext hk, flipBit_apply_self]
        cases hyi : y i <;> cases hxi : x i <;> simp_all
  · rintro (h | h) k hk
    · exact h k (Nat.lt_succ_of_lt hk)
    · rw [h k (Nat.lt_succ_of_lt hk), flipBit_apply_of_ne (Fin.ne_of_val_ne hk.ne)]

/-- Appendix F.2, binary tree of prefixes: the two children of a node are disjoint. -/
theorem prefixInterval_disjoint (i : Fin ℓ) (x : Fin ℓ → Bool) :
    Disjoint (prefixInterval (i + 1) x) (prefixInterval (i + 1) (flipBit i x)) := by
  rw [disjoint_left]
  intro y h1 h2
  have e1 := mem_prefixInterval.1 h1 i (Nat.lt_succ_self _)
  have e2 := mem_prefixInterval.1 h2 i (Nat.lt_succ_self _)
  rw [flipBit_apply_self, e1] at e2
  cases hxi : x i <;> simp [hxi] at e2

/-- The exact augmented mass of an interval is the sum of the augmented leaf masses
`pᵢ + 1/(16k')`: "The added mass is consistent down the tree" (Appendix F.2). -/
theorem augmentedMass_intervalMass (p : (Fin ℓ → Bool) → ℝ) (I : Finset (Fin ℓ → Bool)) :
    augmentedMass (intervalMass p) I = ∑ y ∈ I, (p y + 1 / (16 * 2 ^ ℓ)) := by
  rw [augmentedMass, intervalMass, sum_add_distrib, sum_const, nsmul_eq_mul]
  ring

/-- Appendix F.2, "The added mass is consistent down the tree": the exact augmented mass of a node
is the sum of those of its two children, so the denominator of an exact branch probability is
the augmented mass of the parent. -/
theorem augmentedMass_intervalMass_split (p : (Fin ℓ → Bool) → ℝ) (i : Fin ℓ)
    (x : Fin ℓ → Bool) :
    augmentedMass (intervalMass p) (prefixInterval (i + 1) x) +
        augmentedMass (intervalMass p) (prefixInterval (i + 1) (flipBit i x)) =
      augmentedMass (intervalMass p) (prefixInterval i x) := by
  rw [augmentedMass_intervalMass, augmentedMass_intervalMass, augmentedMass_intervalMass,
    prefixInterval_eq_union i x, sum_union (prefixInterval_disjoint i x)]

/-- The exact augmented mass of every node is positive: the added mass "keeps each denominator
away from zero" (Appendix F.2). -/
theorem augmentedMass_intervalMass_pos {p : (Fin ℓ → Bool) → ℝ} (hp0 : ∀ y, 0 ≤ p y) (j : ℕ)
    (x : Fin ℓ → Bool) : 0 < augmentedMass (intervalMass p) (prefixInterval j x) := by
  rw [augmentedMass_intervalMass]
  refine sum_pos (fun y _ => ?_) ⟨x, self_mem_prefixInterval j x⟩
  have := hp0 y
  positivity

/-- Appendix F.2: for leaf probabilities of total one, the exact augmented mass of an interval is
at most `17/16`, the augmented mass `1 + k'/(16k')` of the root. This is the bound on `mₐ + m_b`
that `branch_estimate_sum_lt_two` uses. -/
theorem augmentedMass_intervalMass_le {p : (Fin ℓ → Bool) → ℝ} (hp0 : ∀ y, 0 ≤ p y)
    (hp1 : ∑ y, p y = 1) (I : Finset (Fin ℓ → Bool)) :
    augmentedMass (intervalMass p) I ≤ 17 / 16 := by
  have hroot : augmentedMass (intervalMass p) (univ : Finset (Fin ℓ → Bool)) = 17 / 16 := by
    rw [augmentedMass, intervalMass, hp1, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    push_cast
    field_simp
    norm_num
  rw [← hroot, augmentedMass_intervalMass, augmentedMass_intervalMass]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ I) fun y _ _ => ?_
  have := hp0 y
  positivity

/-- Appendix F.2: "With exact masses this would give probability `(16/17)pᵢ + 1/(17k')` to leaf
`i` of true probability `pᵢ`." The exact augmented branch probabilities telescope along the path
to leaf mass over root mass, which `smoothed_leaf` (`Columns.lean`) evaluates. -/
theorem prod_branchProb_intervalMass {p : (Fin ℓ → Bool) → ℝ} (hp0 : ∀ y, 0 ≤ p y)
    (hp1 : ∑ y, p y = 1) (x : Fin ℓ → Bool) :
    ∏ i, branchProb (intervalMass p) i x = 16 / 17 * p x + 1 / (17 * 2 ^ ℓ) := by
  set A : ℕ → ℝ := fun j => augmentedMass (intervalMass p) (prefixInterval j x) with hA
  have hApos : ∀ j, 0 < A j := fun j => augmentedMass_intervalMass_pos hp0 j x
  have hstep : ∀ i : Fin ℓ, branchProb (intervalMass p) i x = A (i + 1) / A i := fun i => by
    rw [branchProb, augmentedMass_intervalMass_split]
  have htel : ∀ n : ℕ, ∏ j ∈ range n, A (j + 1) / A j = A n / A 0 := by
    intro n
    induction n with
    | zero => simp [(hApos 0).ne']
    | succ n ih =>
      rw [prod_range_succ, ih]
      field_simp [(hApos n).ne', (hApos 0).ne']
  rw [Fintype.prod_congr _ _ hstep, Fin.prod_univ_eq_prod_range (fun j => A (j + 1) / A j) ℓ,
    htel]
  have hleaf : A ℓ = p x + 1 / (16 * 2 ^ ℓ) := by
    simp only [hA, prefixInterval_depth, augmentedMass_intervalMass, sum_singleton]
  have hroot : A 0 = 1 + 2 ^ ℓ / (16 * 2 ^ ℓ) := by
    simp only [hA, prefixInterval_zero, augmentedMass, intervalMass, hp1, card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  rw [hleaf, hroot]
  exact smoothed_leaf (by positivity)

/-- Eq. (F.24) of Appendix F.2 passes to the augmented masses: if the estimate of an interval has
relative error at most `ζ`, so does its augmented estimate, since the added mass is exact. -/
theorem augmentedMass_estimate_bounds {p : (Fin ℓ → Bool) → ℝ} {est : Finset (Fin ℓ → Bool) → ℝ}
    {ζ : ℝ} (hζ0 : 0 ≤ ζ) {I : Finset (Fin ℓ → Bool)}
    (hest : |est I - intervalMass p I| ≤ ζ * intervalMass p I) :
    (1 - ζ) * augmentedMass (intervalMass p) I ≤ augmentedMass est I ∧
      augmentedMass est I ≤ (1 + ζ) * augmentedMass (intervalMass p) I := by
  have hc : 0 ≤ (I.card : ℝ) / (16 * 2 ^ ℓ) := by positivity
  have h := abs_le.1 hest
  have := mul_nonneg hζ0 hc
  simp only [augmentedMass]
  constructor <;> nlinarith [h.1, h.2]

/-- Appendix F.2: "Before rounding, either augmented subinterval has estimated mass at least
`1/(16k')`": an estimate with relative error `ζ ≤ 1` is nonnegative and the interval is
nonempty. This derives the hypothesis `1/(16k') ≤ a` of `branch_prob_floor` (`Columns.lean`). -/
theorem augmentedMass_estimate_floor {p : (Fin ℓ → Bool) → ℝ} {est : Finset (Fin ℓ → Bool) → ℝ}
    {ζ : ℝ} (hp0 : ∀ y, 0 ≤ p y) (hζ1 : ζ ≤ 1) (j : ℕ) (x : Fin ℓ → Bool)
    (hest : |est (prefixInterval j x) - intervalMass p (prefixInterval j x)| ≤
      ζ * intervalMass p (prefixInterval j x)) :
    1 / (16 * 2 ^ ℓ) ≤ augmentedMass est (prefixInterval j x) := by
  have hm : 0 ≤ intervalMass p (prefixInterval j x) := sum_nonneg fun y _ => hp0 y
  have he : 0 ≤ est (prefixInterval j x) := by nlinarith [(abs_le.1 hest).1]
  have hcard : (1 : ℝ) ≤ ((prefixInterval j x).card : ℝ) := by
    exact_mod_cast card_pos.2 ⟨x, self_mem_prefixInterval j x⟩
  have : (1 : ℝ) / (16 * 2 ^ ℓ) ≤ ((prefixInterval j x).card : ℝ) / (16 * 2 ^ ℓ) := by
    gcongr
  simp only [augmentedMass]
  linarith

/-- Appendix F.2: the path data of the tree model satisfy the hypotheses of the abstract path
theorems `path_product_bounds` and `path_product_rounded_ge`. At the split of depth `i` above the
leaf `x`, with on-path child `A` and sibling `B`, Eq. (F.24) with `ζ ≤ 1/16` gives that the
augmented estimates of `A` and of `B` are within `1 ± ζ` of the exact augmented masses, the
estimate of `A` is at least `1/(16k')`, and the two estimates sum to less than two. -/
theorem prefixInterval_split_bounds {p : (Fin ℓ → Bool) → ℝ}
    {est : Finset (Fin ℓ → Bool) → ℝ} {ζ : ℝ}
    (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 1 / 16)
    (hest : ∀ j x, |est (prefixInterval j x) - intervalMass p (prefixInterval j x)| ≤
      ζ * intervalMass p (prefixInterval j x)) (i : Fin ℓ) (x : Fin ℓ → Bool) :
    (1 - ζ) * augmentedMass (intervalMass p) (prefixInterval (i + 1) x) ≤
        augmentedMass est (prefixInterval (i + 1) x) ∧
      augmentedMass est (prefixInterval (i + 1) x) ≤
        (1 + ζ) * augmentedMass (intervalMass p) (prefixInterval (i + 1) x) ∧
      (1 - ζ) * augmentedMass (intervalMass p) (prefixInterval (i + 1) (flipBit i x)) ≤
        augmentedMass est (prefixInterval (i + 1) (flipBit i x)) ∧
      augmentedMass est (prefixInterval (i + 1) (flipBit i x)) ≤
        (1 + ζ) * augmentedMass (intervalMass p) (prefixInterval (i + 1) (flipBit i x)) ∧
      1 / (16 * 2 ^ ℓ) ≤ augmentedMass est (prefixInterval (i + 1) x) ∧
      augmentedMass est (prefixInterval (i + 1) x) +
        augmentedMass est (prefixInterval (i + 1) (flipBit i x)) < 2 := by
  obtain ⟨ha1, ha2⟩ := augmentedMass_estimate_bounds hζ0 (hest (i + 1) x)
  obtain ⟨hb1, hb2⟩ := augmentedMass_estimate_bounds hζ0 (hest (i + 1) (flipBit i x))
  refine ⟨ha1, ha2, hb1, hb2,
    augmentedMass_estimate_floor hp0 (by linarith) _ _ (hest (i + 1) x),
    branch_estimate_sum_lt_two hζ0 hζ ha2 hb2 ?_⟩
  rw [augmentedMass_intervalMass_split]
  exact augmentedMass_intervalMass_le hp0 hp1 _

/-- Appendix F.2 without rounding: under Eq. (F.24) with `ζ ≤ 1/[16 max(1,h₀)]`, the product
along the path to a leaf of the branch probabilities computed from the estimates lies between
`7/8` and `8/7` times the ideal augmented probability `(16/17)pᵢ + 1/(17k')`. The tree instance
of `path_product_bounds`. -/
theorem prod_branchProb_bounds {p : (Fin ℓ → Bool) → ℝ} {est : Finset (Fin ℓ → Bool) → ℝ}
    {ζ : ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) (hζ0 : 0 ≤ ζ)
    (hζ : ζ * (16 * max 1 (ℓ : ℝ)) ≤ 1)
    (hest : ∀ j x, |est (prefixInterval j x) - intervalMass p (prefixInterval j x)| ≤
      ζ * intervalMass p (prefixInterval j x)) (x : Fin ℓ → Bool) :
    7 / 8 * (16 / 17 * p x + 1 / (17 * 2 ^ ℓ)) ≤ ∏ i, branchProb est i x ∧
      ∏ i, branchProb est i x ≤ 8 / 7 * (16 / 17 * p x + 1 / (17 * 2 ^ ℓ)) := by
  have hm : (1 : ℝ) ≤ max 1 (ℓ : ℝ) := le_max_left _ _
  have hζ16 : ζ ≤ 1 / 16 := by nlinarith
  have hd := fun i => prefixInterval_split_bounds hp0 hp1 hζ0 hζ16 hest i x
  rw [← prod_branchProb_intervalMass hp0 hp1 x]
  exact path_product_bounds hζ0 hζ _ _ _ _
    (fun i => augmentedMass_intervalMass_pos hp0 _ x)
    (fun i => augmentedMass_intervalMass_pos hp0 _ (flipBit i x))
    (fun i => (hd i).1) (fun i => (hd i).2.1) (fun i => (hd i).2.2.1)
    (fun i => (hd i).2.2.2.1)

/-- Appendix F.2, "the resulting proposal probability `qᵢ` is at least half the ideal augmented
probability", for any per-split values: under Eq. (F.24) with `ζ ≤ 1/[16 max(1,h₀)]`, if `r i`
is within `1/[1024 k' max(1,h₀)]` of the computed branch probability at every split of the path
to the leaf `x`, then `∏ r i ≥ (1/2)((16/17)pᵢ + 1/(17k'))`. The tree instance of
`path_product_rounded_ge`; this is the bound `1/2 ≤ ρ` that `proposal_lower_bound`
(`Columns.lean`) assumes. -/
theorem prod_ge_half_of_estimates {p : (Fin ℓ → Bool) → ℝ} {est : Finset (Fin ℓ → Bool) → ℝ}
    {ζ : ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) (hζ0 : 0 ≤ ζ)
    (hζ : ζ * (16 * max 1 (ℓ : ℝ)) ≤ 1)
    (hest : ∀ j x, |est (prefixInterval j x) - intervalMass p (prefixInterval j x)| ≤
      ζ * intervalMass p (prefixInterval j x)) (x : Fin ℓ → Bool) (r : Fin ℓ → ℝ)
    (hr : ∀ i, |r i - branchProb est i x| ≤ 1 / (1024 * 2 ^ ℓ * max 1 (ℓ : ℝ))) :
    1 / 2 * (16 / 17 * p x + 1 / (17 * 2 ^ ℓ)) ≤ ∏ i, r i := by
  have hm : (1 : ℝ) ≤ max 1 (ℓ : ℝ) := le_max_left _ _
  have hζ16 : ζ ≤ 1 / 16 := by nlinarith
  have hd := fun i => prefixInterval_split_bounds hp0 hp1 hζ0 hζ16 hest i x
  rw [← prod_branchProb_intervalMass hp0 hp1 x]
  exact path_product_rounded_ge (by positivity) hζ0 hζ _ _ _ _ r
    (fun i => augmentedMass_intervalMass_pos hp0 _ x)
    (fun i => augmentedMass_intervalMass_pos hp0 _ (flipBit i x))
    (fun i => (hd i).1) (fun i => (hd i).2.2.1) (fun i => (hd i).2.2.2.1)
    (fun i => (hd i).2.2.2.2.1) (fun i => (hd i).2.2.2.2.2) hr

/-- Appendix F.2, "use its complement for the other": the branch probabilities of the two children
at a split sum to one. -/
theorem branchProb_flipBit {m : Finset (Fin ℓ → Bool) → ℝ} (i : Fin ℓ) (x : Fin ℓ → Bool)
    (h : augmentedMass m (prefixInterval (i + 1) x) +
      augmentedMass m (prefixInterval (i + 1) (flipBit i x)) ≠ 0) :
    branchProb m i (flipBit i x) = 1 - branchProb m i x := by
  rw [branchProb, branchProb, flipBit_flipBit, eq_sub_iff_add_eq,
    add_comm (augmentedMass m (prefixInterval (i + 1) (flipBit i x)))
      (augmentedMass m (prefixInterval (i + 1) x)), add_comm, ← add_div, div_self h]

/-- Appendix F.2: "Round one probability to absolute error at most `1/[1024k' max(1,h₀)]` and use
its complement for the other." If the stored value `ρ` is within the rounding error of the
computed probability of the `false` child at every node, then `roundedBranchProb ρ` is within
the same error of the computed branch probability for both children. -/
theorem roundedBranchProb_error {est ρ : Finset (Fin ℓ → Bool) → ℝ} {δ : ℝ} (i : Fin ℓ)
    (x : Fin ℓ → Bool)
    (h : augmentedMass est (prefixInterval (i + 1) x) +
      augmentedMass est (prefixInterval (i + 1) (flipBit i x)) ≠ 0)
    (hρ : ∀ y : Fin ℓ → Bool, y i = false →
      |ρ (prefixInterval i y) - branchProb est i y| ≤ δ) :
    |roundedBranchProb ρ i x - branchProb est i x| ≤ δ := by
  cases hx : x i with
  | false => simpa [roundedBranchProb, hx] using hρ x hx
  | true =>
    have hy := hρ (flipBit i x) (by simp [hx])
    rw [prefixInterval_flipBit, branchProb_flipBit i x h] at hy
    have e : roundedBranchProb ρ i x - branchProb est i x =
        -(ρ (prefixInterval i x) - (1 - branchProb est i x)) := by
      simp only [roundedBranchProb, hx, ite_true]; ring
    rw [e, abs_neg]
    exact hy

/-- **Eq. (F.27), Appendix F.2**: `qᵢ ≥ (8/17)pᵢ + 1/(34k')`, derived from the interval
estimates. For leaf probabilities `p` (nonnegative, total one) on the `k' = 2 ^ ℓ` leaves,
estimates of the tree intervals with relative error at most `ζ ≤ 1/[16 max(1,ℓ)]` (Eq. (F.24)),
and stored values `ρ` within `1/[1024 k' max(1,ℓ)]` of the computed probability of one child at
each split (the other child receiving the complement), the product `roundedProposal ρ x` of the
stored branch probabilities along the path to the leaf `x` is at least
`(8/17) p x + 1/(34 k')`. This removes the hypothesis `1/2 ≤ ρ` on the path product of
`proposal_lower_bound` (`Columns.lean`), which is used here as the last step. -/
theorem proposal_ge_of_estimates {p : (Fin ℓ → Bool) → ℝ}
    {est ρ : Finset (Fin ℓ → Bool) → ℝ} {ζ : ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hζ0 : 0 ≤ ζ) (hζ : ζ * (16 * max 1 (ℓ : ℝ)) ≤ 1)
    (hest : ∀ j x, |est (prefixInterval j x) - intervalMass p (prefixInterval j x)| ≤
      ζ * intervalMass p (prefixInterval j x))
    (hρ : ∀ (i : Fin ℓ) (x : Fin ℓ → Bool), x i = false →
      |ρ (prefixInterval i x) - branchProb est i x| ≤ 1 / (1024 * 2 ^ ℓ * max 1 (ℓ : ℝ)))
    (x : Fin ℓ → Bool) :
    8 / 17 * p x + 1 / (34 * 2 ^ ℓ) ≤ roundedProposal ρ x := by
  have hm : (1 : ℝ) ≤ max 1 (ℓ : ℝ) := le_max_left _ _
  have hζ16 : ζ ≤ 1 / 16 := by nlinarith
  have hk : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hideal : 0 < 16 / 17 * p x + 1 / (17 * 2 ^ ℓ) := by
    have := hp0 x
    positivity
  have hhalf : 1 / 2 * (16 / 17 * p x + 1 / (17 * 2 ^ ℓ)) ≤ roundedProposal ρ x :=
    prod_ge_half_of_estimates hp0 hp1 hζ0 hζ hest x (roundedBranchProb ρ · x) fun i => by
      have hd := prefixInterval_split_bounds hp0 hp1 hζ0 hζ16 hest i x
      have hfl : (0 : ℝ) < 1 / (16 * 2 ^ ℓ) := by positivity
      have hb1 : 0 ≤ augmentedMass est (prefixInterval (i + 1) (flipBit i x)) :=
        le_trans (mul_nonneg (by linarith)
          (augmentedMass_intervalMass_pos hp0 _ (flipBit i x)).le) hd.2.2.1
      exact roundedBranchProb_error i x (by linarith [hd.2.2.2.2.1]) (hρ i)
  refine proposal_lower_bound (ρ := roundedProposal ρ x / (16 / 17 * p x + 1 / (17 * 2 ^ ℓ)))
    hk (hp0 x) ?_ ?_
  · rwa [le_div_iff₀ hideal]
  · rw [div_mul_cancel₀ _ hideal.ne']

end Tree

end LinearQuerySynthesis
