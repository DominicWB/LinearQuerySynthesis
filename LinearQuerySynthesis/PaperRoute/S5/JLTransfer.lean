/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.Section6

/-!
# Appendix F.2, block I3: the Johnson–Lindenstrauss transfer for the interval estimates

This file derives the probability clause of `interval_columns` (the estimates (F.25) for every
node of the tree and every label `(λ, j)` at once, with probability at least `1 - δ`) from the
cited single-vector tail `RademacherJL` ([jl], Achlioptas 2003, Lemma 5.1), along the paper's
argument of the manuscript:

* "For each interval in the tree choose a matrix `G_I` with `t` rows of independent random signs": a `Sketch` carries one sign matrix `G_I : Fin t → I → Bool` for every node `I`; the
  marginal of the uniform `Sketch` on one node is uniform (`unifProb_eval`), and the members of
  `I` are relabelled along `I ≃ Fin |I|` (`jlBad_prob_le`);
* "applied to the real and imaginary parts of each fixed vector": the fixed vector is
  `P_I F(Z) e_j` (`intervalEst_eq`, `intervalMass_leafProb`), read on the members of `I`
  (`sketch_sum_eq`); its real and imaginary parts are normalised (the zero vector is the trivial
  case) and `RademacherJL` is applied to each (`jlBad_prob_le`, `sketch_norm_sq`,
  `sum_norm_sq_mem`);
* "There are fewer than `2^{b_λ+1}(k')²` complex interval vectors in the union bound, each giving
  two real tail events": the union bound over the labels, the tree nodes
  (`card_treeNodes_le`) and the two parts (`tree_prob_core`);
* "for `t` a sufficiently large multiple of `ζ^{-2}B_λ`": the constant `c₁ = 4 / c_J`
  (`union_count_le`, `jl_transfer`).

The union bound here is over `2^b · k · |tree|` complex interval vectors, each giving two real tail
events (`2^b · k · |tree| · 2` in all), with `|tree| ≤ (m+1) 2^m ≤ 4k²`; this is coarser than the
paper's count but only changes the constant `c₁`. The argument does not depend on the row padding
(`padRowsMSB`, MSB-first `msbCode`): the vector `P_I F(Z) e_j` is whatever the padded column is on
the members of `I`.

## Main results

* `JLTransfer.jl_transfer`: the probability clause of `interval_columns`, in the exact form used
  there (binders `k s b`, `V`, `z`, `δ ζ t`; nodes `I : treeNodes (Nat.clog 2 k)`), with the
  constant `c₁` chosen before `k s b`.
* `JLTransfer.jl_transfer_family`: the same for an arbitrary family of matrices `Z_λ`.
-/

open scoped Matrix
open Matrix Finset

namespace LinearQuerySynthesis

namespace Sec6

open LinearQuerySynthesis.Machine (LinProg LinOp)

open LinearQuerySynthesis.Gates

namespace JLTransfer

/-! ### Uniform probability -/

section Prob

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

/-- `unifProb` as a ratio of subtype cardinalities. -/
theorem unifProb_eq_card (E : Ω → Prop) [Fintype {ω // E ω}] :
    unifProb Ω E = (Fintype.card {ω // E ω} : ℝ) / Fintype.card Ω := by
  classical
  unfold unifProb
  rw [Fintype.card_subtype]

/-- `unifProb` as a ratio of filter cardinalities, for any decidability instance. -/
theorem unifProb_eq_filter (E : Ω → Prop) [DecidablePred E] :
    unifProb Ω E = ((univ.filter E).card : ℝ) / Fintype.card Ω := by
  rw [unifProb_eq_card, Fintype.card_subtype]

/-- Monotonicity of `unifProb` in the event. -/
theorem unifProb_mono {E E' : Ω → Prop} (h : ∀ ω, E ω → E' ω) :
    unifProb Ω E ≤ unifProb Ω E' := by
  classical
  rw [unifProb_eq_card, unifProb_eq_card]
  gcongr
  exact Fintype.card_subtype_mono _ _ h

/-- The empty event has probability zero. -/
theorem unifProb_false : unifProb Ω (fun _ => False) = 0 := by
  classical
  rw [unifProb_eq_card]
  simp

/-- Relabelling the sample space along an equivalence preserves the uniform probability. -/
theorem unifProb_congr_equiv (e : Ω ≃ Ω') (E : Ω' → Prop) :
    unifProb Ω (fun ω => E (e ω)) = unifProb Ω' E := by
  classical
  rw [unifProb_eq_card, unifProb_eq_card, Fintype.card_congr e,
    Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))]

/-- The first marginal of the uniform distribution on a product is uniform. -/
theorem unifProb_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (E : α → Prop) :
    unifProb (α × β) (fun p => E p.1) = unifProb α E := by
  classical
  rw [unifProb_eq_card, unifProb_eq_card, Fintype.card_congr Equiv.prodSubtypeFstEquivSubtypeProd,
    Fintype.card_prod, Fintype.card_prod]
  have : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp

/-- **Marginal of independent draws** (the `G_I` are drawn independently): the
coordinate `G i` of a uniform `G : (i : ι) → β i` is uniform on `β i`. The coordinates may have
different types, as the sign matrix `G_I` of a node `I` is indexed by the members of `I`. -/
theorem unifProb_eval {ι : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (i : ι) (E : β i → Prop) :
    unifProb ((j : ι) → β j) (fun G => E (G i)) = unifProb (β i) E := by
  rw [← unifProb_fst (β := (j : {j // j ≠ i}) → β j) E,
    ← unifProb_congr_equiv (Equiv.piSplitAt i β)]
  rfl

/-- The union bound. -/
theorem unifProb_exists_le {ι : Type*} (S : Finset ι) (E : ι → Ω → Prop) :
    unifProb Ω (fun ω => ∃ i ∈ S, E i ω) ≤ ∑ i ∈ S, unifProb Ω (E i) := by
  classical
  simp only [unifProb_eq_filter]
  rw [← Finset.sum_div]
  gcongr
  have hsub : (univ.filter fun ω => ∃ i ∈ S, E i ω) ⊆ S.biUnion fun i => univ.filter (E i) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    obtain ⟨i, hi, hE⟩ := hω
    exact mem_biUnion.2 ⟨i, hi, by simpa using hE⟩
  exact_mod_cast (card_le_card hsub).trans card_biUnion_le

/-- The complement rule. -/
theorem unifProb_not [Nonempty Ω] (E : Ω → Prop) :
    unifProb Ω (fun ω => ¬ E ω) = 1 - unifProb Ω E := by
  classical
  rw [unifProb_eq_card, unifProb_eq_card, Fintype.card_subtype_compl,
    Nat.cast_sub (Fintype.card_subtype_le _)]
  have h0 : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

end Prob

/-! ### The cited tail for one real vector on an arbitrary finite index set -/

/-- The tail inequality of `RademacherJL` at the constant `cJ` (the body of `RademacherJL`). -/
def JLTail (cJ : ℝ) : Prop :=
  ∀ (n t : ℕ) (x : Fin n → ℝ), ∑ i, x i ^ 2 = 1 → ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 →
    unifProb (Fin t → Fin n → Bool)
        (fun G => ζ < |(t : ℝ)⁻¹ * ∑ r, (∑ i, (if G r i then (-1 : ℝ) else 1) * x i) ^ 2 - 1|) ≤
      2 * Real.exp (-(cJ * ζ ^ 2 * t))

/-- `RademacherJL` unfolds to a positive constant with `JLTail` (a compile-time tie between the
two bodies). -/
theorem exists_jlTail (hJL : RademacherJL) : ∃ cJ : ℝ, 0 < cJ ∧ JLTail cJ := hJL

/-- The sign `±1` of a bit (`true ↦ -1`), as in `RademacherJL` and `sketchMat`. -/
def sgn (β : Bool) : ℝ := if β then -1 else 1

/-- The failure of (F.25) for one real vector `x` (unnormalised) and one `t`-row sign matrix `g`:
`ζ‖x‖² < |t⁻¹‖gx‖² - ‖x‖²|`. -/
def jlBad {α : Type*} [Fintype α] (t : ℕ) (ζ : ℝ) (x : α → ℝ) (g : Fin t → α → Bool) : Prop :=
  ζ * ∑ a, x a ^ 2 < |(t : ℝ)⁻¹ * ∑ r, (∑ a, sgn (g r a) * x a) ^ 2 - ∑ a, x a ^ 2|

/-- **`RademacherJL` for an unnormalised vector on any finite index set** ("applied to
the real and imaginary parts of each fixed vector"). The index set is relabelled along
`α ≃ Fin |α|`; the vector is normalised when nonzero, and the zero vector never fails. -/
theorem jlBad_prob_le {cJ : ℝ} (hJ : JLTail cJ) {α : Type*} [Fintype α] [DecidableEq α]
    (t : ℕ) (x : α → ℝ) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) :
    unifProb (Fin t → α → Bool) (jlBad t ζ x) ≤ 2 * Real.exp (-(cJ * ζ ^ 2 * t)) := by
  set S := ∑ a, x a ^ 2 with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg (x a)
  rcases hS0.eq_or_lt with hS | hS
  · -- the zero vector: the event is empty
    have hx : ∀ a, x a = 0 := fun a => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (x a))).1 hS.symm a
        (mem_univ a)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    calc unifProb (Fin t → α → Bool) (jlBad t ζ x)
        ≤ unifProb (Fin t → α → Bool) (fun _ => False) := by
          refine unifProb_mono fun g hg => ?_
          simp [jlBad, hx] at hg
      _ = 0 := unifProb_false
      _ ≤ 2 * Real.exp (-(cJ * ζ ^ 2 * t)) := by positivity
  · set q := Real.sqrt S with hq
    have hq0 : 0 < q := Real.sqrt_pos.2 hS
    have hqq : q ^ 2 = S := Real.sq_sqrt hS.le
    let e := Fintype.equivFin α
    set n := Fintype.card α
    let y : Fin n → ℝ := fun i => x (e.symm i) / q
    have hy : ∑ i, y i ^ 2 = 1 := by
      simp only [y, div_pow, hqq]
      rw [← Finset.sum_div, Equiv.sum_comp e.symm (fun a => x a ^ 2), ← hSdef,
        div_self hS.ne']
    let Φ : (Fin t → Fin n → Bool) ≃ (Fin t → α → Bool) :=
      { toFun := fun G r a => G r (e a)
        invFun := fun G r i => G r (e.symm i)
        left_inv := fun G => by funext r i; simp
        right_inv := fun G => by funext r a; simp }
    have hsum : ∀ (G : Fin t → Fin n → Bool) (r : Fin t),
        ∑ a, sgn (Φ G r a) * x a = q * ∑ i, (if G r i then (-1 : ℝ) else 1) * y i := by
      intro G r
      rw [Finset.mul_sum, ← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Φ, Equiv.coe_fn_mk, Equiv.apply_symm_apply, sgn, y]
      field_simp
    calc unifProb (Fin t → α → Bool) (jlBad t ζ x)
        = unifProb (Fin t → Fin n → Bool) (fun G => jlBad t ζ x (Φ G)) :=
          (unifProb_congr_equiv Φ _).symm
      _ ≤ unifProb (Fin t → Fin n → Bool)
            (fun G => ζ < |(t : ℝ)⁻¹ * ∑ r, (∑ i, (if G r i then (-1 : ℝ) else 1) * y i) ^ 2 - 1|) := by
          refine unifProb_mono fun G hG => ?_
          simp only [jlBad, hsum, mul_pow, hqq, ← hSdef] at hG
          rw [← Finset.mul_sum, show (t : ℝ)⁻¹ * (S * ∑ r, (∑ i, (if G r i then (-1 : ℝ) else 1) *
              y i) ^ 2) - S = S * ((t : ℝ)⁻¹ * ∑ r, (∑ i, (if G r i then (-1 : ℝ) else 1) *
              y i) ^ 2 - 1) by ring, abs_mul, abs_of_pos hS, mul_comm ζ] at hG
          exact lt_of_mul_lt_mul_left hG hS.le
      _ ≤ 2 * Real.exp (-(cJ * ζ ^ 2 * t)) := hJ n t y hy ζ hζ0 hζ1

/-! ### Real and imaginary parts of a sketched complex vector -/

/-- The real (`β = true`) or imaginary (`β = false`) part of a complex vector. -/
def partVec {α : Type*} (β : Bool) (v : α → ℂ) : α → ℝ :=
  fun a => if β then (v a).re else (v a).im

/-- `G_I P_I u` reads only the members of `I` ("Let `P_I` restrict a padded output
vector to `I`"): row `r` is `∑_{a ∈ I} (G_I)_{r a} u_a`. -/
theorem sketch_sum_eq {m t : ℕ} (G : Sketch m t) (I : treeNodes m)
    (u : (Fin m → Bool) → ℂ) (r : Fin t) :
    ∑ a, sketchMat G I r a * u a = ∑ a : {a // a ∈ I.1}, ((sgn (G I r a) : ℝ) : ℂ) * u a := by
  rw [← Finset.sum_subset (Finset.subset_univ I.1) (fun a _ ha => by simp [sketchMat, ha]),
    ← Finset.sum_coe_sort I.1 (fun a => sketchMat G I r a * u a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hg : G I r a <;> simp [sketchMat, sgn, a.2, hg]

/-- One row of `G_I P_I u`: its squared modulus is the sum of the squares of the sketched real and
imaginary parts of `u` on the members of `I`. -/
theorem sketch_norm_sq {m t : ℕ} (G : Sketch m t) (I : treeNodes m)
    (u : (Fin m → Bool) → ℂ) (r : Fin t) :
    ‖∑ a, sketchMat G I r a * u a‖ ^ 2 =
      (∑ a, sgn (G I r a) * partVec true (fun a : {a // a ∈ I.1} => u a) a) ^ 2 +
        (∑ a, sgn (G I r a) * partVec false (fun a : {a // a ∈ I.1} => u a) a) ^ 2 := by
  rw [sketch_sum_eq, Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, partVec, ↓reduceIte,
    Bool.false_eq_true]
  ring

/-- `‖P_I u‖² = ‖Re P_I u‖² + ‖Im P_I u‖²`, the parts read on the members of `I`. -/
theorem sum_norm_sq_mem {α : Type*} [DecidableEq α] (I : Finset α) (u : α → ℂ) :
    ∑ a ∈ I, ‖u a‖ ^ 2 =
      ∑ a, partVec true (fun a : {a // a ∈ I} => u a) a ^ 2 +
        ∑ a, partVec false (fun a : {a // a ∈ I} => u a) a ^ 2 := by
  rw [← Finset.sum_coe_sort I, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [partVec, ↓reduceIte, Bool.false_eq_true, Complex.sq_norm, Complex.normSq_apply]
  ring

/-! ### The union bound over labels, tree nodes and parts -/

/-- **The union bound of the construction** for an arbitrary finite family of complex vectors `u l`:
with probability at least `1 - |Λ| |tree| · 4 exp(-c_J ζ² t)` over the independent sign matrices
`G_I`, every `t⁻¹‖G_I P_I u_l‖²` is within relative error `ζ` of `‖P_I u_l‖²`, for every label
`l` and every node `I` of the tree. -/
theorem tree_prob_core {cJ : ℝ} (hJ : JLTail cJ) (m t : ℕ) {Λ : Type*} [Fintype Λ]
    (u : Λ → (Fin m → Bool) → ℂ) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) :
    1 - (Fintype.card Λ : ℝ) * (treeNodes m).card * (4 * Real.exp (-(cJ * ζ ^ 2 * t))) ≤
      unifProb (Sketch m t) fun G => ∀ l, ∀ I : treeNodes m,
        |(t : ℝ)⁻¹ * ∑ r, ‖∑ a, sketchMat G I r a * u l a‖ ^ 2 - ∑ a ∈ I.1, ‖u l a‖ ^ 2| ≤
          ζ * ∑ a ∈ I.1, ‖u l a‖ ^ 2 := by
  classical
  let S : Finset ((Λ × treeNodes m) × Bool) := univ
  let bad : (Λ × treeNodes m) × Bool → Sketch m t → Prop := fun p G =>
    jlBad t ζ (partVec p.2 (fun a : {a // a ∈ p.1.2.1} => u p.1.1 a)) (G p.1.2)
  have hbad : ∀ p, unifProb (Sketch m t) (bad p) ≤ 2 * Real.exp (-(cJ * ζ ^ 2 * t)) := by
    intro p
    have := unifProb_eval (β := fun I : treeNodes m => Fin t → {a // a ∈ I.1} → Bool) p.1.2
      (jlBad t ζ (partVec p.2 (fun a : {a // a ∈ p.1.2.1} => u p.1.1 a)))
    rw [show bad p = fun G => jlBad t ζ (partVec p.2 (fun a : {a // a ∈ p.1.2.1} => u p.1.1 a))
      (G p.1.2) from rfl, this]
    exact jlBad_prob_le hJ t _ hζ0 hζ1
  have hunion : unifProb (Sketch m t) (fun G => ∃ p ∈ S, bad p G) ≤
      (Fintype.card Λ : ℝ) * (treeNodes m).card * (4 * Real.exp (-(cJ * ζ ^ 2 * t))) := by
    refine (unifProb_exists_le S bad).trans ?_
    refine (Finset.sum_le_sum fun p _ => hbad p).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    simp only [S, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
    push_cast
    exact le_of_eq (by ring)
  have hgood : ∀ G : Sketch m t, ¬ (∃ p ∈ S, bad p G) → ∀ l, ∀ I : treeNodes m,
      |(t : ℝ)⁻¹ * ∑ r, ‖∑ a, sketchMat G I r a * u l a‖ ^ 2 - ∑ a ∈ I.1, ‖u l a‖ ^ 2| ≤
        ζ * ∑ a ∈ I.1, ‖u l a‖ ^ 2 := by
    intro G hG l I
    have hre : ¬ jlBad t ζ (partVec true (fun a : {a // a ∈ I.1} => u l a)) (G I) := fun h =>
      hG ⟨((l, I), true), mem_univ _, h⟩
    have him : ¬ jlBad t ζ (partVec false (fun a : {a // a ∈ I.1} => u l a)) (G I) := fun h =>
      hG ⟨((l, I), false), mem_univ _, h⟩
    simp only [jlBad, not_lt] at hre him
    simp only [sketch_norm_sq, sum_norm_sq_mem, Finset.sum_add_distrib, mul_add]
    calc |(t : ℝ)⁻¹ * ∑ r, (∑ a, sgn (G I r a) * partVec true (fun a : {a // a ∈ I.1} => u l a) a) ^ 2 +
            (t : ℝ)⁻¹ * ∑ r, (∑ a, sgn (G I r a) *
              partVec false (fun a : {a // a ∈ I.1} => u l a) a) ^ 2 -
            (∑ a, partVec true (fun a : {a // a ∈ I.1} => u l a) a ^ 2 +
              ∑ a, partVec false (fun a : {a // a ∈ I.1} => u l a) a ^ 2)|
        = |((t : ℝ)⁻¹ * ∑ r, (∑ a, sgn (G I r a) *
                partVec true (fun a : {a // a ∈ I.1} => u l a) a) ^ 2 -
              ∑ a, partVec true (fun a : {a // a ∈ I.1} => u l a) a ^ 2) +
            ((t : ℝ)⁻¹ * ∑ r, (∑ a, sgn (G I r a) *
                partVec false (fun a : {a // a ∈ I.1} => u l a) a) ^ 2 -
              ∑ a, partVec false (fun a : {a // a ∈ I.1} => u l a) a ^ 2)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add hre him
  calc 1 - (Fintype.card Λ : ℝ) * (treeNodes m).card * (4 * Real.exp (-(cJ * ζ ^ 2 * t)))
      ≤ 1 - unifProb (Sketch m t) (fun G => ∃ p ∈ S, bad p G) := by linarith
    _ = unifProb (Sketch m t) (fun G => ¬ ∃ p ∈ S, bad p G) := (unifProb_not _).symm
    _ ≤ _ := unifProb_mono hgood

/-! ### The vector `P_I F(Z) e_j` of (F.25) -/

variable {k s : ℕ}

/-- `F(Z) = A + B w` with `w = Z(I - DZ)⁻¹C` the internal vector (eq. (C.2)). -/
theorem feedback_eq_add_internalVec (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (Z : Matrix (Fin s) (Fin s) ℂ) :
    feedback V Z = blkA V + blkB V * internalVec V Z := by
  simp only [feedback, internalVec, Matrix.mul_assoc]

/-- **The left side of (F.25) is a sketch of `P_I F(Z) e_j`** ("Since the desired
interval vector is `P_I(A_{:,j} + Bw)`"): the estimate obtained from the two stored arrays is
`t⁻¹‖G_I P_I F(Z) e_j‖²`, for the MSB-first padded column. -/
theorem intervalEst_eq {m t : ℕ} (G : Sketch m t) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (Z : Matrix (Fin s) (Fin s) ℂ) (j : Fin k) (I : treeNodes m) :
    intervalEst G V Z j I =
      (t : ℝ)⁻¹ * ∑ r, ‖∑ a, sketchMat G I r a * (padRowsMSB m k * feedback V Z) a j‖ ^ 2 := by
  unfold intervalEst
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 2
  rw [← Matrix.add_apply, Matrix.mul_assoc (sketchMat G I * padRowsMSB m k), ← Matrix.mul_add,
    ← feedback_eq_add_internalVec, Matrix.mul_assoc, Matrix.mul_apply]

/-- The right side of (F.25) is `‖P_I F(Z) e_j‖²` (`p_i = |f_i|²`). -/
theorem intervalMass_leafProb (m : ℕ) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (Z : Matrix (Fin s) (Fin s) ℂ) (j : Fin k) (I : treeNodes m) :
    intervalMass (leafProb m V Z j) I = ∑ a ∈ I.1, ‖(padRowsMSB m k * feedback V Z) a j‖ ^ 2 :=
  rfl

/-! ### Counting -/

/-- The tree has at most `(m + 1) 2^m` nodes (crude count: one per depth and leaf). -/
theorem card_treeNodes_le (m : ℕ) : (treeNodes m).card ≤ (m + 1) * 2 ^ m := by
  classical
  unfold treeNodes
  refine (card_image_le).trans ?_
  simp

/-- `k' = 2^{⌈log₂ k⌉} ≤ 2k` for `k ≥ 1`. -/
theorem two_pow_clog_le (k : ℕ) (hk : 1 ≤ k) : 2 ^ Nat.clog 2 k ≤ 2 * k := by
  rcases hk.eq_or_lt with rfl | hk1
  · simp
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hk1
    have h2 : 1 ≤ Nat.clog 2 k := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) hk1)
    have h3 : Nat.clog 2 k = (Nat.clog 2 k).pred + 1 := (Nat.succ_pred_eq_of_pos h2).symm
    rw [h3, pow_succ]
    omega

/-- `ln y ≤ log₂ y` for `y ≥ 1` (since `ln 2 < 1`). -/
theorem logb_two_ge_log {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ Real.logb 2 y := by
  have hl0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num); linarith
  rw [Real.logb, le_div_iff₀ hl2]
  nlinarith

/-- `16 · 2^b (k+1)³ ≤ δ e^{4B_λ}`: the arithmetic behind the choice `c₁ = 4 / c_J`. -/
theorem exp_four_Blam_ge (b k : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    16 * 2 ^ b * ((k : ℝ) + 1) ^ 3 * (1 / δ) ≤ Real.exp (4 * Blam b k δ) := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hδ' : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hA : (16 : ℝ) ≤ Real.exp 4 := by
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := by gcongr
  have hB : (2 : ℝ) ^ b ≤ Real.exp (4 * b) := by
    calc (2 : ℝ) ^ b ≤ Real.exp 1 ^ b := by gcongr
      _ = Real.exp (b * 1) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (4 * b) := by
          rw [Real.exp_le_exp]; have : (0 : ℝ) ≤ b := Nat.cast_nonneg b; linarith
  have hC : ((k : ℝ) + 1) ^ 3 ≤ Real.exp (4 * Real.logb 2 ((k : ℝ) + 1)) := by
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hlog := logb_two_ge_log hk1
    have hl0 : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg hk1
    calc ((k : ℝ) + 1) ^ 3 = Real.exp (Real.log ((k : ℝ) + 1)) ^ 3 := by rw [Real.exp_log hpos]
      _ = Real.exp ((3 : ℕ) * Real.log ((k : ℝ) + 1)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (4 * Real.logb 2 ((k : ℝ) + 1)) := by
          rw [Real.exp_le_exp]; push_cast; linarith
  have hD : 1 / δ ≤ Real.exp (4 * Real.logb 2 (1 / δ)) := by
    have hpos : (0 : ℝ) < 1 / δ := by positivity
    have hlog := logb_two_ge_log hδ'
    have hl0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg hδ'
    calc 1 / δ = Real.exp (Real.log (1 / δ)) := by rw [Real.exp_log hpos]
      _ ≤ Real.exp (4 * Real.logb 2 (1 / δ)) := by rw [Real.exp_le_exp]; linarith
  have hsplit : Real.exp (4 * Blam b k δ) = Real.exp 4 * Real.exp (4 * b) *
      Real.exp (4 * Real.logb 2 ((k : ℝ) + 1)) * Real.exp (4 * Real.logb 2 (1 / δ)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    unfold Blam
    congr 1
    ring
  rw [hsplit]
  have h16 : (0 : ℝ) ≤ 16 := by norm_num
  have h2b : (0 : ℝ) ≤ 2 ^ b := by positivity
  have hk3 : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := by positivity
  have hd : (0 : ℝ) ≤ 1 / δ := by positivity
  gcongr

/-- **The union bound is at most `δ`** at `t ≥ c₁ B_λ / ζ²` with `c₁ = 4 / c_J`: the number of
real tail events, `2^b · k · |tree| · 2` (two for each complex interval vector), times the tail
`2 exp(-c_J ζ² t)`. -/
theorem union_count_le {cJ : ℝ} (hcJ : 0 < cJ) (k b : ℕ) (hk : 1 ≤ k) {δ ζ : ℝ} {t : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hζ0 : 0 < ζ) (ht : 4 / cJ * Blam b k δ / ζ ^ 2 ≤ t) :
    (Fintype.card ((Fin b → Bool) × Fin k) : ℝ) * (treeNodes (Nat.clog 2 k)).card *
        (4 * Real.exp (-(cJ * ζ ^ 2 * t))) ≤ δ := by
  set m := Nat.clog 2 k
  have hcard : (Fintype.card ((Fin b → Bool) × Fin k) : ℝ) = 2 ^ b * k := by
    simp [Fintype.card_prod]
  have hm : (m + 1) * 2 ^ m ≤ (2 * k) * (2 * k) := by
    have h1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    have h2 := two_pow_clog_le k hk
    calc (m + 1) * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ h1
      _ ≤ (2 * k) * (2 * k) := Nat.mul_le_mul h2 h2
  have htree : ((treeNodes m).card : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
    have := (card_treeNodes_le m).trans hm
    have : ((treeNodes m).card : ℝ) ≤ ((2 * k * (2 * k) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  -- the exponent (`B_λ ≥ 1` on `0 < δ ≤ 1`, `one_le_Blam` in `PaperRoute/Section6.lean`)
  have hB : 0 < Blam b k δ := lt_of_lt_of_le one_pos (one_le_Blam b hδ0 (by linarith))
  have hexp4 : 4 * Blam b k δ ≤ cJ * ζ ^ 2 * t := by
    have hz2 : 0 < ζ ^ 2 := by positivity
    rw [div_le_iff₀ hz2, div_mul_eq_mul_div, div_le_iff₀ hcJ] at ht
    linarith
  have hexp : Real.exp (-(cJ * ζ ^ 2 * t)) ≤ Real.exp (-(4 * Blam b k δ)) := by
    rw [Real.exp_le_exp]; linarith
  have hE := exp_four_Blam_ge b k hδ0 hδ1
  have hEpos : 0 < Real.exp (4 * Blam b k δ) := Real.exp_pos _
  have hkk : (k : ℝ) ^ 3 ≤ ((k : ℝ) + 1) ^ 3 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    gcongr; linarith
  rw [hcard]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hneg : Real.exp (-(4 * Blam b k δ)) = (Real.exp (4 * Blam b k δ))⁻¹ := Real.exp_neg _
  calc (2 : ℝ) ^ b * k * (treeNodes m).card * (4 * Real.exp (-(cJ * ζ ^ 2 * t)))
      ≤ 2 ^ b * k * (4 * (k : ℝ) ^ 2) * (4 * Real.exp (-(4 * Blam b k δ))) := by
        gcongr
    _ = 16 * 2 ^ b * (k : ℝ) ^ 3 * (Real.exp (4 * Blam b k δ))⁻¹ := by rw [hneg]; ring
    _ ≤ 16 * 2 ^ b * ((k : ℝ) + 1) ^ 3 * (Real.exp (4 * Blam b k δ))⁻¹ := by gcongr
    _ ≤ δ := by
        rw [← div_eq_mul_inv, div_le_iff₀ hEpos]
        have : 16 * 2 ^ b * ((k : ℝ) + 1) ^ 3 = δ * (16 * 2 ^ b * ((k : ℝ) + 1) ^ 3 * (1 / δ)) := by
          field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left hE hδ0.le

/-! ### The probability clause of `interval_columns` -/

/-- **The estimates (F.25) hold for all tree nodes and all labels simultaneously with probability
at least `1 - δ`**, for an arbitrary family of matrices `Z_λ`: relative to the
cited [jl] (`RademacherJL`) there is `c₁ > 0` (namely `4 / c_J`) such that for all sizes and every
`t ≥ c₁ B_λ / ζ²`, the uniform sign matrices `G_I` satisfy
`|t⁻¹‖(G_I P_I A)_{:,j} + (G_I P_I B)w‖² - ‖P_I F(Z_λ) e_j‖²| ≤ ζ ‖P_I F(Z_λ) e_j‖²` for every
`λ`, `j` and every node `I` of the tree. -/
theorem jl_transfer_family (hJL : RademacherJL) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (k s b : ℕ), 1 ≤ k →
      ∀ (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
        (Zf : (Fin b → Bool) → Matrix (Fin s) (Fin s) ℂ) (δ ζ : ℝ) (t : ℕ),
        0 < δ → δ < 1 / 2 → 0 < ζ → ζ ≤ 1 → c₁ * Blam b k δ / ζ ^ 2 ≤ t →
        1 - δ ≤ unifProb (Sketch (Nat.clog 2 k) t) fun G =>
          ∀ (l : Fin b → Bool) (j : Fin k) (I : treeNodes (Nat.clog 2 k)),
            |intervalEst G V (Zf l) j I - intervalMass (leafProb (Nat.clog 2 k) V (Zf l) j) I| ≤
              ζ * intervalMass (leafProb (Nat.clog 2 k) V (Zf l) j) I := by
  obtain ⟨cJ, hcJ, hJ⟩ := exists_jlTail hJL
  refine ⟨4 / cJ, by positivity, ?_⟩
  intro k s b hk V Zf δ ζ t hδ0 hδ1 hζ0 hζ1 ht
  set m := Nat.clog 2 k
  let u : (Fin b → Bool) × Fin k → (Fin m → Bool) → ℂ := fun g a =>
    (padRowsMSB m k * feedback V (Zf g.1)) a g.2
  have hcore := tree_prob_core hJ m t u hζ0 hζ1
  have hcount := union_count_le hcJ k b hk hδ0 hδ1 hζ0 ht
  refine le_trans (by linarith) (hcore.trans (unifProb_mono fun G hG l j I => ?_))
  have := hG (l, j) I
  rw [intervalEst_eq, intervalMass_leafProb]
  exact this

/-- **The probability clause of `interval_columns`**, in the form used there:
`Z_λ = diag(z λ)`, nodes `I : treeNodes (Nat.clog 2 k)`. The constant `c₁` is chosen before the
sizes `k, s, b` and does not depend on `V`, `r`, `z`, `δ`, `ζ` or `t`; no hypothesis on `V` or `z`
is needed for this clause. -/
theorem jl_transfer (hJL : RademacherJL) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (k s b : ℕ), 1 ≤ k →
      ∀ (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (z : (Fin b → Bool) → Fin s → ℂ)
        (δ ζ : ℝ) (t : ℕ), 0 < δ → δ < 1 / 2 → 0 < ζ → ζ ≤ 1 → c₁ * Blam b k δ / ζ ^ 2 ≤ t →
        1 - δ ≤ unifProb (Sketch (Nat.clog 2 k) t) fun G =>
          ∀ (l : Fin b → Bool) (j : Fin k) (I : treeNodes (Nat.clog 2 k)),
            |intervalEst G V (diagonal (z l)) j I -
                intervalMass (leafProb (Nat.clog 2 k) V (diagonal (z l)) j) I| ≤
              ζ * intervalMass (leafProb (Nat.clog 2 k) V (diagonal (z l)) j) I := by
  obtain ⟨c₁, hc₁, h⟩ := jl_transfer_family hJL
  exact ⟨c₁, hc₁, fun k s b hk V z => h k s b hk V fun l => diagonal (z l)⟩

end JLTransfer

end Sec6

end LinearQuerySynthesis
