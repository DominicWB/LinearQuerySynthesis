import LinearQuerySynthesis.Consistency.MixingKillMono
import LinearQuerySynthesis.Consistency.MixingU4

/-! # Theorem J.1: "a longer sequence is no worse" -/

/-!
`oracle_synthesis_10-12-26.tex:2891`: "A longer sequence is no worse: every further step composes the
channel difference with a mixture of unitary conjugations, which fixes the Haar twirl and cannot increase
the diamond norm." Proves `longer_walk` in this module from the one-step core
`Published.longer_step` (one-step walk monotonicity) and Haar absorption
`Published.haar_absorbs` (Haar right-invariance).

Pieces: the `G`-local site gate is unitary for every family of unitary two-qubit gates
(`pairGate_eq_ctrl`: `pairGate l r M` is `M` controlled by the other wires, up to a relabelling of the
basis); the twirl of the words of length `g + 1` is the twirl of the products (word of length `g`) ×
(letter), the letter acting first (`walkTwirl_walk_succ`).
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.Published
noncomputable section
open Matrix MeasureTheory Channels TwirlChannel TwirlTrace

local instance (d : ℕ) : MeasurableSpace (HaarMatrix.GroupM d) := borel _
local instance (d : ℕ) : BorelSpace (HaarMatrix.GroupM d) := ⟨rfl⟩

/-! ## The site gate is unitary -/

/-- The values of the wires other than `l` and `r`. -/
abbrev PairRest {a : ℕ} (l r : Fin a) := {k : Fin a // k ≠ l ∧ k ≠ r} → ZMod 2

/-- A basis state of `a` qubits as the other wires and the pair `(l, r)`. -/
def pairSplit {a : ℕ} {l r : Fin a} (hlr : l ≠ r) : Elem.St (Fin a) ≃ PairRest l r × Two where
  toFun x := (fun k => x k.1, ![x l, x r])
  invFun p k := if hl : k = l then p.2 0 else if hr : k = r then p.2 1 else p.1 ⟨k, hl, hr⟩
  left_inv x := by
    funext k
    by_cases hl : k = l
    · subst hl; simp
    · by_cases hr : k = r
      · subst hr; simp [hl]
      · simp [hl, hr]
  right_inv p := by
    obtain ⟨ρ, b⟩ := p
    refine Prod.ext (funext fun k => ?_) (funext fun i => ?_)
    · simp [k.2.1, k.2.2]
    · fin_cases i
      · simp
      · simp [Ne.symm hlr]

/-- `pairGate l r M` is `M` on the pair, controlled (trivially) by the other wires. -/
theorem pairGate_eq_ctrl {a : ℕ} {l r : Fin a} (hlr : l ≠ r) (M : Matrix Two Two ℂ) :
    pairGate l r M =
      (ctrl fun _ : PairRest l r => M).submatrix (pairSplit hlr) (pairSplit hlr) := by
  ext x y
  simp only [pairGate, Matrix.of_apply, submatrix_apply, ctrl_apply]
  change _ = if (fun k : {k : Fin a // k ≠ l ∧ k ≠ r} => x k.1) = (fun k => y k.1) then
    M ![x l, x r] ![y l, y r] else 0
  by_cases h : ∀ k, k ≠ l → k ≠ r → x k = y k
  · have he : (fun k : {k : Fin a // k ≠ l ∧ k ≠ r} => x k.1) = (fun k => y k.1) :=
      funext fun k => h k.1 k.2.1 k.2.2
    rw [ite_eq_left h, ite_eq_left he]
  · have he : ¬ (fun k : {k : Fin a // k ≠ l ∧ k ≠ r} => x k.1) = (fun k => y k.1) :=
      fun he => h fun k hl hr => congrFun he ⟨k, hl, hr⟩
    rw [ite_eq_right h, ite_eq_right he]

theorem pairGate_mem_unitaryGroup {a : ℕ} {l r : Fin a} (hlr : l ≠ r) {M : Matrix Two Two ℂ}
    (hM : M ∈ unitaryGroup Two ℂ) : pairGate l r M ∈ unitaryGroup (Elem.St (Fin a)) ℂ := by
  rw [pairGate_eq_ctrl hlr]
  exact WCirc.submatrix_equiv_mem_unitaryGroup (ctrl_mem_unitaryGroup fun _ => hM) _

/-- Every site gate of a family of unitary two-qubit gates is unitary. -/
theorem siteGate_mem_unitaryGroup {m : ℕ} [NeZero m] {G : Fin m → Matrix Two Two ℂ}
    (hG : ∀ i, G i ∈ unitaryGroup Two ℂ) (a j : ℕ) :
    siteGate G a j ∈ unitaryGroup (Fin (2 ^ a)) ℂ := by
  unfold siteGate
  split_ifs with h
  · refine WCirc.submatrix_equiv_mem_unitaryGroup (pairGate_mem_unitaryGroup ?_ (hG _)) _
    intro he
    rw [Fin.mk.injEq] at he
    omega
  · exact Submonoid.one_mem _

/-! ## One more letter -/

theorem sum_map_flatMap {α β M : Type} [AddCommMonoid M] (xs : List α) (f : α → List β)
    (h : β → M) : ((xs.flatMap f).map h).sum = (xs.map fun x => ((f x).map h).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

variable {τ : Type} [Fintype τ] [DecidableEq τ]

omit [DecidableEq τ] in
/-- The twirl of a list-indexed family is the normalised list sum. -/
theorem walkTwirl_list {α : Type} (F : α → Matrix τ τ ℂ) (L : List α) (t : ℕ) :
    walkTwirl (fun i : Fin L.length => F (L.get i)) t =
      (L.length : ℂ)⁻¹ • (L.map fun x => conjMap (tensor (F x) t)).sum := by
  unfold walkTwirl
  rw [Fintype.card_fin]
  congr 1
  exact Fin.sum_univ_fun_getElem L (fun x => conjMap (tensor (F x) t))

omit [DecidableEq τ] in
/-- The twirl of a family indexed by two lists. -/
theorem walkTwirl_prod_list {α β : Type} (F : α → β → Matrix τ τ ℂ) (L : List α) (xs : List β)
    (t : ℕ) :
    walkTwirl (fun p : Fin L.length × Fin xs.length => F (L.get p.1) (xs.get p.2)) t =
      ((L.length * xs.length : ℕ) : ℂ)⁻¹ •
        (xs.map fun x => (L.map fun w => conjMap (tensor (F w x) t)).sum).sum := by
  unfold walkTwirl
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun k _ =>
    Fin.sum_univ_fun_getElem L (fun w => conjMap (tensor (F w (xs.get k)) t))) ?_
  exact Fin.sum_univ_fun_getElem xs (fun x => (L.map fun w => conjMap (tensor (F w x) t)).sum)

/-- The walk of length `g + 1` has the twirl of the products `walk g · (site gate)`: the first letter
acts first. -/
theorem walkTwirl_walk_succ {m : ℕ} [NeZero m] (G : Fin m → Matrix Two Two ℂ) (a g t : ℕ) :
    walkTwirl (walk G a (g + 1)) t =
      walkTwirl (fun p : Fin (words m a g).length × Fin (List.range (m * (a - 1))).length =>
        walk G a g p.1 * siteGate G a ((List.range (m * (a - 1))).get p.2)) t := by
  have h1 := walkTwirl_list (WalkPhase.product (siteGate G a)) (words m a (g + 1)) t
  have h2 := walkTwirl_prod_list (fun w x => WalkPhase.product (siteGate G a) w * siteGate G a x)
    (words m a g) (List.range (m * (a - 1))) t
  refine h1.trans (Eq.trans ?_ h2.symm)
  have hlen : (words m a (g + 1)).length =
      (words m a g).length * (List.range (m * (a - 1))).length := by
    simp only [words, Walk.wordSeeds_size, pow_succ]
  have hw : words m a (g + 1) =
      (List.range (m * (a - 1))).flatMap fun x => (words m a g).map (x :: ·) := rfl
  rw [hlen]
  congr 1
  rw [hw, sum_map_flatMap]
  simp only [List.map_map]
  rfl

/-- "A longer sequence is no worse" for ANY family of unitary two-qubit gates (the determinant plays no
role): the form `longer_walk` is derived from. -/
theorem longer_walk_of_unitary {m : ℕ} [NeZero m] (G : Fin m → Matrix Two Two ℂ)
    (hU : ∀ i, G i ∈ unitaryGroup Two ℂ) {a : ℕ} (ha : 2 ≤ a) (t g g' : ℕ)
    (hg : g ≤ g') (μ : Measure (HaarMatrix.GroupM (2 ^ a))) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] {c : ℝ} (hc : 0 ≤ c)
    (h : DiamondNormLE (walkTwirl (walk G a g) t - haarTwirl (2 ^ a) t μ) c) :
    DiamondNormLE (walkTwirl (walk G a g') t - haarTwirl (2 ^ a) t μ) c := by
  have hS : ∀ k : Fin (List.range (m * (a - 1))).length,
      siteGate G a ((List.range (m * (a - 1))).get k) ∈ unitaryGroup (Fin (2 ^ a)) ℂ :=
    fun k => siteGate_mem_unitaryGroup hU a _
  have hne : Nonempty (Fin (List.range (m * (a - 1))).length) := by
    refine ⟨⟨0, ?_⟩⟩
    rw [List.length_range]
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have ha1 : 0 < a - 1 := by omega
    exact Nat.mul_pos hm ha1
  induction g', hg using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    rw [walkTwirl_walk_succ]
    exact longer_step (walk G a k) (fun k' => siteGate G a ((List.range (m * (a - 1))).get k'))
      hS t (haarTwirl (2 ^ a) t μ) (fun k' => haar_absorbs (2 ^ a) t μ _ (hS k')) hc ih

/-- **Walk-length monotonicity (`longer_walk`)**: for `2 ≤ a`, extending a random circuit walk
from length `g` to `g' ≥ g` does not increase the diamond-norm distance to the Haar twirl
(built from the one-step monotonicity lemma `Published.longer_step`). -/
theorem longer_walk {m : ℕ} [NeZero m] (G : Fin m → Matrix Two Two ℂ)
    (hG : ∀ i, G i ∈ Matrix.specialUnitaryGroup Two ℂ) {a : ℕ} (ha : 2 ≤ a) (t g g' : ℕ)
    (hg : g ≤ g') (μ : Measure (HaarMatrix.GroupM (2 ^ a))) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] {c : ℝ} (hc : 0 ≤ c)
    (h : DiamondNormLE (walkTwirl (walk G a g) t - haarTwirl (2 ^ a) t μ) c) :
    DiamondNormLE (walkTwirl (walk G a g') t - haarTwirl (2 ^ a) t μ) c := by
  exact longer_walk_of_unitary G (fun i => (hG i).1) ha t g g' hg μ hc h

end
end LinearQuerySynthesis.RandomSubcubic.Published
