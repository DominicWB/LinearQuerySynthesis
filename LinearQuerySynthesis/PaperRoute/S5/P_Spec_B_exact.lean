/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Build

/-!
# Appendix F, Theorem F.1, block B: the exact small stages

`Spec_B_exact` (`S5/Build.lean`): on the states `JL wd pw` (data depending only on the label),
the Hadamards, the zero-input reflection, `S_Π`, the sign gadget, the flag flip and the sign
scan act as `hadS`, `1 - 2ιιᴴ`, `1 - 2υυᴴ`, `-1`, `flipS` and `signS σ`.

Each stage is a local computation on the columns of `JL`, which are basis states
`|λ, j, a, f, wd, pw, 0⟩` (`basisCols`); the label data are untouched, so no injectivity of the
columns (no `k ≤ 2^m`) is used, and every small-space operator is read off column by column.

* `hadT`: a product of Hadamards on distinct wires, entrywise (`eval_map_H`), is
  `∏ᵢ H(xᵢ, aᵢ) = (H^{⊗m})_{x a}` (`matH_prod_eq_walshSigned`).
* `piT`, `negT`: `S S = Z` and `X S S X S S = -1` on the flag (`onWire_mul`).
* `flipT`: `X` on the flag permutes the columns as `flipS`.
* `refl0T`: `X` on the flag and the output index, `H` on the flag around the Toffoli ladder
  (which, with clean ancillas, XORs `∧ᵢ aᵢ` into the flag, `clRun_mcx`), is the controlled `Z`
  conjugated by `X` (`onWire_H_conj_mul_basisCols`): the sign `-1` exactly at `a = 0, f = 0`.
* `signT`: for each label `a₀`, the equality flag `[a = a₀]` (`clRun_eqFlag`), `Z = S S` on it
  when the memory bit of `a₀` is one, and the flag uncomputed; the scan lists every label once
  (`labels_nodup`), so the accumulated sign is `σ a`.

The Toffoli-ladder and equality-flag lemmas are proved here (the package has no shared copy).
-/

open scoped Matrix

namespace LinearQuerySynthesis

namespace Sec6

open LinearQuerySynthesis.Gates

namespace Col

open Matrix

namespace SpecBExact

/-! ### Basis columns on an abstract wire set -/

section Generic

variable {W : Type*} [Fintype W] [DecidableEq W] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq W] in
theorem basisCols_mul_perm (F : ι → W → Bool) (φ : ι → ι) :
    basisCols F * (Matrix.of fun p p' : ι => if p = φ p' then (1 : ℂ) else 0) =
      basisCols (F ∘ φ) := by
  ext x p'
  simp [basisCols, Matrix.mul_apply]

theorem diagonal_mul_basisCols (D : (W → Bool) → ℂ) (F : ι → W → Bool) :
    diagonal D * basisCols F = basisCols F * diagonal (D ∘ F) := by
  ext x p
  simp only [diagonal_mul, mul_diagonal, basisCols, Matrix.of_apply, Function.comp_apply]
  by_cases h : x = F p
  · subst h; simp
  · simp [h]

theorem onWire_diagonal (i : W) (d : Bool → ℂ) :
    Gate.onWire i (diagonal d) = diagonal fun y => d (y i) := by
  ext x y
  simp only [Gate.onWire, Matrix.of_apply, diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    by_cases hag : ∀ w, w ≠ i → x w = y w
    · rw [ite_eq_left hag, ite_eq_right]
      intro hi; apply hxy; funext w
      by_cases hw : w = i
      · subst hw; exact hi
      · exact hag w hw
    · rw [ite_eq_right hag]

/-- A one-qubit gate on wire `i` splits a basis column into its two values on wire `i`. -/
theorem onWire_mul_basisCols (i : W) (g : Matrix Bool Bool ℂ) (F : ι → W → Bool) :
    Gate.onWire i g * basisCols F =
      basisCols (fun p => Function.update (F p) i false) * diagonal (fun p => g false (F p i)) +
        basisCols (fun p => Function.update (F p) i true) * diagonal (fun p => g true (F p i)) := by
  ext x p
  rw [Matrix.add_apply, mul_diagonal, mul_diagonal]
  simp only [Matrix.mul_apply, basisCols, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Gate.onWire, ite_mul, one_mul, zero_mul]
  by_cases hag : ∀ w, w ≠ i → x w = F p w
  · rw [ite_eq_left hag]
    have hx := Gate.eq_update_of_agree hag
    have hne : ∀ b, x = Function.update (F p) i b → x i = b := fun b h => by
      rw [h, Function.update_self]
    cases hxi : x i
    · rw [hxi] at hx
      rw [ite_eq_left hx, ite_eq_right (fun h => by simpa [hxi] using hne true h), add_zero]
    · rw [hxi] at hx
      rw [ite_eq_left hx, ite_eq_right (fun h => by simpa [hxi] using hne false h), zero_add]
  · rw [ite_eq_right hag]
    have : ∀ b, x ≠ Function.update (F p) i b := fun b h => hag fun w hw => by
      rw [h, Function.update_of_ne hw]
    rw [ite_eq_right (this false), ite_eq_right (this true), add_zero]

/-- **A product of Hadamards on distinct wires**, entrywise. -/
theorem eval_map_H : ∀ (L : List W), L.Nodup → ∀ x y : W → Bool,
    Circ.eval (L.map Gate.H) x y =
      if ∀ v, v ∉ L → x v = y v then (L.map fun v => Gate.matH (x v) (y v)).prod else 0
  | [], _, x, y => by
    simp only [List.map_nil, Circ.eval, Matrix.one_apply, List.not_mem_nil, not_false_eq_true,
      forall_const, List.prod_nil]
    by_cases h : x = y
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (funext h'))]
  | v :: L, hL, x, y => by
    have hvL : v ∉ L := (List.nodup_cons.1 hL).1
    have ih := eval_map_H L (List.nodup_cons.1 hL).2
    rw [List.map_cons]
    change (Circ.eval (L.map Gate.H) * Gate.onWire v Gate.matH) x y = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update y v (x v))]
    · rw [ih]
      simp only [Gate.onWire, Matrix.of_apply, Function.update_self]
      rw [ite_eq_left (fun w hw => Function.update_of_ne hw _ _)]
      have hc : (∀ u, u ∉ L → x u = Function.update y v (x v) u) ↔
          (∀ u, u ∉ v :: L → x u = y u) := by
        constructor
        · intro h u hu
          rw [List.mem_cons, not_or] at hu
          rw [h u hu.2, Function.update_of_ne hu.1]
        · intro h u hu
          by_cases huv : u = v
          · subst huv; simp
          · rw [Function.update_of_ne huv]; exact h u (by simp [huv, hu])
      by_cases hcond : ∀ u, u ∉ v :: L → x u = y u
      · rw [ite_eq_left (hc.2 hcond), ite_eq_left hcond, List.map_cons, List.prod_cons, mul_comm]
        congr 1
        refine congrArg List.prod (List.map_congr_left fun u hu => ?_)
        have huv : u ≠ v := fun h => hvL (h ▸ hu)
        rw [Function.update_of_ne huv]
      · rw [ite_eq_right (fun h => hcond (hc.1 h)), ite_eq_right hcond, zero_mul]
    · intro z _ hz
      simp only [Gate.onWire, Matrix.of_apply]
      by_cases h2 : ∀ w, w ≠ v → z w = y w
      · rw [ite_eq_left h2, ih, ite_eq_right, zero_mul]
        intro h1
        apply hz
        rw [Gate.eq_update_of_agree h2, h1 v hvL]
      · rw [ite_eq_right h2, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] in
/-- `H X^c H = Z^c` entrywise. -/
theorem sum_matH_xor (b' c f : Bool) :
    ∑ b : Bool, Gate.matH b' (xor b c) * Gate.matH b f =
      if b' = f then (if (c && f) = true then -1 else 1) else 0 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  cases b' <;> cases c <;> cases f <;> simp [Gate.matH] <;>
    first | linear_combination 2 * h2 | linear_combination (-2) * h2

/-- **The controlled `Z`** `H_t M H_t`: if `M` XORs the bit `c p` into wire `t` of every column
whose wire `t` is fixed, then `H_t M H_t` multiplies column `p` by `(-1)^{c p ∧ F p t}`. -/
theorem onWire_H_conj_mul_basisCols (t : W) (M : Matrix (W → Bool) (W → Bool) ℂ)
    (F : ι → W → Bool) (c : ι → Bool)
    (hM : ∀ b : Bool, M * basisCols (fun p => Function.update (F p) t b) =
      basisCols (fun p => Function.update (F p) t (xor b (c p)))) :
    Gate.onWire t Gate.matH * (M * (Gate.onWire t Gate.matH * basisCols F)) =
      basisCols F * diagonal (fun p => if (c p && F p t) = true then (-1 : ℂ) else 1) := by
  rw [onWire_mul_basisCols t Gate.matH F, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hM, hM, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, onWire_mul_basisCols,
    onWire_mul_basisCols]
  simp only [Function.update_idem, Function.update_self]
  ext x p
  simp only [Matrix.add_apply, mul_diagonal, basisCols, Matrix.of_apply]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hFp : Function.update (F p) t (F p t) = F p := Function.update_eq_self t (F p)
  cases hf : F p t <;> rw [hf] at hFp <;> simp only [hFp] <;> cases c p <;>
    simp only [Gate.matH, Matrix.of_apply, Bool.xor_false, Bool.xor_true, Bool.not_false,
      Bool.not_true, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, ite_true, ite_false] <;>
    first
    | linear_combination (2 * (if x = F p then (1 : ℂ) else 0)) * h2
    | linear_combination (-2 * (if x = F p then (1 : ℂ) else 0)) * h2

end Generic

/-! ### Classical runs of the reversible blocks -/

section Classical

variable {W : Type*} [DecidableEq W]

/-- `X` on the wires of `reg` where `c` is zero XORs the fixed mask of those wires. -/
theorem clRun_filterMap_X {m : ℕ} (reg : Fin m → W) (hreg : Function.Injective reg)
    (c : Fin m → Bool) :
    ∀ (L : List (Fin m)), L.Nodup → ∀ y : W → Bool,
      clRun (L.filterMap fun i => if c i then none else some (Gate.X (reg i))) y =
        fun w => xor (y w) (decide (∃ i ∈ L, reg i = w ∧ c i = false))
  | [], _, y => by funext w; simp [clRun]
  | i :: L, hL, y => by
    have hiL : i ∉ L := (List.nodup_cons.1 hL).1
    have ih := clRun_filterMap_X reg hreg c L (List.nodup_cons.1 hL).2
    rw [List.filterMap_cons]
    cases hci : c i
    · simp only [Bool.false_eq_true, ite_false]
      change clRun _ (clFun (Gate.X (reg i)) y) = _
      rw [ih]
      funext w
      simp only [clFun]
      by_cases hw : w = reg i
      · subst hw
        have : ¬ ∃ j ∈ L, reg j = reg i ∧ c j = false := fun ⟨j, hj, hji, _⟩ =>
          hiL (hreg hji ▸ hj)
        simp [this, hci]
      · rw [Function.update_of_ne hw]
        congr 1
        refine decide_eq_decide.2 ⟨fun ⟨j, hj, h⟩ => ⟨j, List.mem_cons_of_mem _ hj, h⟩, ?_⟩
        rintro ⟨j, hj, hjw, hcj⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · exact absurd hjw.symm hw
        · exact ⟨j, hj, hjw, hcj⟩
    · simp only [ite_true]
      rw [ih]
      funext w
      congr 1
      refine decide_eq_decide.2 ⟨fun ⟨j, hj, h⟩ => ⟨j, List.mem_cons_of_mem _ hj, h⟩, ?_⟩
      rintro ⟨j, hj, hjw, hcj⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · rw [hci] at hcj; exact absurd hcj (by simp)
      · exact ⟨j, hj, hjw, hcj⟩

theorem clRun_xIfZero {m : ℕ} (reg : Fin m → W) (hreg : Function.Injective reg)
    (c : Fin m → Bool) (y : W → Bool) :
    clRun (xIfZero reg c) y = fun w => xor (y w) (decide (∃ i, reg i = w ∧ c i = false)) := by
  rw [xIfZero, clRun_filterMap_X reg hreg c _ (List.nodup_finRange m)]
  funext w
  simp

/-- **The Toffoli ladder on basis states**: with clean ancillas, `mcx cs t as` XORs the AND of
the controls into the target and restores the ancillas. -/
theorem clRun_mcx : ∀ (cs : List W) (t : W) (as : List W), cs.length ≤ as.length + 1 →
    t ∉ cs → t ∉ as → as.Nodup → (∀ a ∈ as, a ∉ cs) → ∀ y : W → Bool, (∀ a ∈ as, y a = false) →
    clRun (mcx cs t as) y = Function.update y t (xor (y t) (cs.all y))
  | [], t, _, _, _, _, _, _, y, _ => by
    simp [mcx, clRun, clFun]
  | [c], t, _, _, _, _, _, _, y, _ => by
    simp [mcx, clRun, clFun, Gate.cnotFun]
  | c₁ :: c₂ :: cs, t, a :: as, hlen, htc, hta, has, hdisj, y, hy => by
    have hya : y a = false := hy a List.mem_cons_self
    have hac : a ∉ c₁ :: c₂ :: cs := hdisj a List.mem_cons_self
    have hta' : t ≠ a := fun h => hta (h ▸ List.mem_cons_self)
    have hc₁a : c₁ ≠ a := fun h => hac (h ▸ List.mem_cons_self)
    have hc₂a : c₂ ≠ a := fun h => hac (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hc₁t : c₁ ≠ t := fun h => htc (h ▸ List.mem_cons_self)
    have hc₂t : c₂ ≠ t := fun h => htc (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hacs : a ∉ cs := fun h => hac (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    set y₁ := Gate.ccxFun c₁ c₂ a y with hy₁
    have ih := clRun_mcx (a :: cs) t as (by simp at hlen ⊢; omega)
      (by
        rw [List.mem_cons, not_or]
        exact ⟨hta', fun h => htc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))⟩)
      (fun h => hta (List.mem_cons_of_mem _ h)) (List.nodup_cons.1 has).2
      (fun a' ha' => by
        rw [List.mem_cons, not_or]
        refine ⟨fun h => (List.nodup_cons.1 has).1 (h ▸ ha'), fun h => ?_⟩
        exact hdisj a' (List.mem_cons_of_mem _ ha')
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      y₁ (fun a' ha' => by
        have : a' ≠ a := fun h => (List.nodup_cons.1 has).1 (h ▸ ha')
        rw [hy₁, Gate.ccxFun, Function.update_of_ne this]
        exact hy a' (List.mem_cons_of_mem _ ha'))
    rw [mcx]
    change clRun (mcx (a :: cs) t as ++ [Gate.CCX c₁ c₂ a]) y₁ = _
    rw [clRun_append, ih]
    have hall : cs.all y₁ = cs.all y := by
      refine Bool.eq_iff_iff.2 ?_
      simp only [List.all_eq_true]
      refine forall₂_congr fun u hu => ?_
      have : u ≠ a := fun h => hacs (h ▸ hu)
      rw [hy₁, Gate.ccxFun, Function.update_of_ne this]
    have hy₁a : y₁ a = (y c₁ && y c₂) := by
      rw [hy₁, Gate.ccxFun, Function.update_self, hya, Bool.false_xor]
    have hy₁t : y₁ t = y t := by rw [hy₁, Gate.ccxFun, Function.update_of_ne hta']
    have hy₁c₁ : y₁ c₁ = y c₁ := by rw [hy₁, Gate.ccxFun, Function.update_of_ne hc₁a]
    have hy₁c₂ : y₁ c₂ = y c₂ := by rw [hy₁, Gate.ccxFun, Function.update_of_ne hc₂a]
    simp only [clRun, clFun, Gate.ccxFun, List.all_cons, hall, hy₁a, hy₁t,
      Function.update_of_ne hc₁t, Function.update_of_ne hc₂t, hy₁c₁, hy₁c₂,
      Function.update_of_ne hta'.symm]
    funext u
    by_cases hua : u = a
    · subst hua
      simp [Function.update_of_ne hta'.symm, hya]
    · rw [Function.update_of_ne hua]
      by_cases hut : u = t
      · subst hut; simp [Bool.and_assoc]
      · rw [Function.update_of_ne hut, Function.update_of_ne hut, hy₁, Gate.ccxFun,
          Function.update_of_ne hua]
  | _ :: _ :: _, _, [], hlen, _, _, _, _, _, _ => by simp at hlen

/-- `X` on every wire of `reg`. -/
theorem clRun_map_X {m : ℕ} (reg : Fin m → W) (hreg : Function.Injective reg) (y : W → Bool) :
    clRun ((List.finRange m).map fun i => Gate.X (reg i)) y =
      fun w => xor (y w) (decide (∃ i, reg i = w)) := by
  have e : ((List.finRange m).map fun i => Gate.X (reg i)) = xIfZero reg (fun _ => false) := by
    rw [xIfZero]
    induction (List.finRange m) with
    | nil => rfl
    | cons i L ih => simp only [List.map_cons, List.filterMap_cons, ih]; rfl
  rw [e, clRun_xIfZero reg hreg]
  funext w
  simp

/-- **The equality flag on basis states**: with clean ladder ancillas, `eqFlag reg c e anc`
XORs `[reg = c]` into `e` and changes nothing else. -/
theorem clRun_eqFlag {m : ℕ} (reg : Fin m → W) (hreg : Function.Injective reg) (c : Fin m → Bool)
    (e : W) (anc : List W) (hlen : m ≤ anc.length + 1) (he : ∀ i, reg i ≠ e) (hea : e ∉ anc)
    (hanc : anc.Nodup) (hdisj : ∀ a ∈ anc, ∀ i, reg i ≠ a) (y : W → Bool)
    (hy : ∀ a ∈ anc, y a = false) :
    clRun (eqFlag reg c e anc) y =
      Function.update y e (xor (y e) (decide (∀ i, y (reg i) = c i))) := by
  set y₁ := clRun (xIfZero reg c) y with hy₁
  have hy₁w : ∀ w, y₁ w = xor (y w) (decide (∃ i, reg i = w ∧ c i = false)) := fun w => by
    rw [hy₁, clRun_xIfZero reg hreg]
  have hy₁r : ∀ i, y₁ (reg i) = xor (y (reg i)) (!c i) := fun i => by
    rw [hy₁w]
    congr 1
    cases hci : c i
    · simp only [Bool.not_false, decide_eq_true_eq]; exact ⟨i, rfl, hci⟩
    · simp only [Bool.not_true, decide_eq_false_iff_not, not_exists, not_and]
      intro j hj; rw [hreg hj, hci]; simp
  have hmask_e : ¬ ∃ i, reg i = e ∧ c i = false := fun ⟨i, hi, _⟩ => he i hi
  have hy₁e : y₁ e = y e := by rw [hy₁w]; simp [hmask_e]
  have hcl : ∀ a ∈ anc, y₁ a = false := fun a ha => by
    rw [hy₁w, hy a ha]
    have : ¬ ∃ i, reg i = a ∧ c i = false := fun ⟨i, hi, _⟩ => hdisj a ha i hi
    simp [this]
  have hall : (List.ofFn reg).all y₁ = decide (∀ i, y (reg i) = c i) := by
    refine Bool.eq_iff_iff.2 ?_
    simp only [List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
      decide_eq_true_eq, hy₁r]
    refine forall_congr' fun i => ?_
    cases y (reg i) <;> cases c i <;> simp
  rw [eqFlag, clRun_append, clRun_append, ← hy₁,
    clRun_mcx (List.ofFn reg) e anc (by simpa using hlen)
      (by simp only [List.mem_ofFn, not_exists]; exact he) hea hanc
      (fun a ha h => by
        obtain ⟨i, hi⟩ := List.mem_ofFn.1 h
        exact hdisj a ha i hi) y₁ hcl,
    clRun_xIfZero reg hreg, hall, hy₁e]
  funext w
  by_cases hw : w = e
  · subst hw; simp [hmask_e]
  · rw [Function.update_of_ne hw, Function.update_of_ne hw, hy₁w, Bool.xor_assoc, Bool.xor_self,
      Bool.xor_false]

end Classical

section IsClassical

variable {W : Type*}

theorem isCl_mcx : ∀ (cs : List W) (t : W) (as : List W), ∀ g ∈ mcx cs t as, IsCl g
  | [], t, _ => by simp [mcx, IsCl]
  | [c], t, _ => by simp [mcx, IsCl]
  | c₁ :: c₂ :: cs, t, a :: as => by
    intro g hg
    rw [mcx] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · trivial
    rcases List.mem_append.1 hg with hg | hg
    · exact isCl_mcx (a :: cs) t as g hg
    · rw [List.mem_singleton] at hg; subst hg; trivial
  | _ :: _ :: _, _, [] => by simp [mcx]

theorem isCl_xIfZero {m : ℕ} (reg : Fin m → W) (c : Fin m → Bool) :
    ∀ g ∈ xIfZero reg c, IsCl g := by
  intro g hg
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 hg
  by_cases hci : c i
  · simp [hci] at hi
  · simp only [hci, Bool.false_eq_true, ite_false, Option.some.injEq] at hi
    subst hi; trivial

theorem isCl_eqFlag {m : ℕ} (reg : Fin m → W) (c : Fin m → Bool) (e : W) (anc : List W) :
    ∀ g ∈ eqFlag reg c e anc, IsCl g := by
  intro g hg
  rw [eqFlag, List.mem_append, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact isCl_xIfZero reg c g hg
  · exact isCl_mcx _ _ _ g hg
  · exact isCl_xIfZero reg c g hg

end IsClassical

/-! ### The states of `JL` -/

section States

variable {b k s h m P t wM wR wP : ℕ}

/-- The basis states of `JL wd pw`: column `((λ, j), (a, f))` is `|λ, j, a, f, wd, pw, 0⟩`. -/
def st (wd : Lab b k → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Lab b k → Fin s → CWord (P + 2) → Bool) :
    Sm b k m → Wire b s h m P t wM wR wP → Bool :=
  fun p => mkState p.1.1 (binCode m p.1.2) p.2.1 p.2.2 (wd p.1) (pw p.1)

variable (wd : Lab b k → WordReg s h m t → CWord (wl P) → Bool)
  (pw : Lab b k → Fin s → CWord (P + 2) → Bool)

theorem JL_eq :
    (JL wd pw : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) = basisCols (st wd pw) :=
  rfl

theorem wA_injective : Function.Injective (wA : Fin m → Wire b s h m P t wM wR wP) :=
  fun i j hij => by simpa [wA] using hij

theorem wAnc_injective : Function.Injective (wAnc : Fin (m + 1) → Wire b s h m P t wM wR wP) :=
  fun i j hij => by simpa [wAnc, wk] using hij

theorem wA_ne_wFlag (i : Fin m) : (wA i : Wire b s h m P t wM wR wP) ≠ wFlag := by
  simp [wA, wFlag, wk]

theorem wA_ne_wAnc (i : Fin m) (j : Fin (m + 1)) : (wA i : Wire b s h m P t wM wR wP) ≠ wAnc j := by
  simp [wA, wAnc, wk]

theorem wFlag_ne_wAnc (j : Fin (m + 1)) : (wFlag : Wire b s h m P t wM wR wP) ≠ wAnc j := by
  simp [wFlag, wAnc, wk]

theorem mem_ancs (w : Wire b s h m P t wM wR wP) :
    w ∈ (ancs : List (Wire b s h m P t wM wR wP)) ↔ ∃ j : Fin m, wAnc j.succ = w := by
  simp [ancs]

theorem ancs_nodup : (ancs : List (Wire b s h m P t wM wR wP)).Nodup :=
  (List.nodup_finRange m).map fun _ _ hij => Fin.succ_injective _ (wAnc_injective hij)

theorem length_ancs : (ancs : List (Wire b s h m P t wM wR wP)).length = m := by
  simp [ancs]

theorem st_ancs (p : Sm b k m) :
    ∀ a ∈ (ancs : List (Wire b s h m P t wM wR wP)), st wd pw p a = false := by
  intro a ha
  obtain ⟨j, rfl⟩ := (mem_ancs a).1 ha
  rfl

theorem st_update_flag (p : Sm b k m) (v : Bool) :
    Function.update (st wd pw p : Wire b s h m P t wM wR wP → Bool) wFlag v =
      st wd pw (p.1, (p.2.1, v)) := by
  funext w
  rcases w with w | w | w | w | w <;> simp [st, mkState, wFlag, wk]

/-- The agreement of a basis state with a column of `JL` off the output index. -/
theorem eq_st_iff (p : Sm b k m) (x : Wire b s h m P t wM wR wP → Bool) :
    x = st wd pw (p.1, (fun i => x (wA i), p.2.2)) ↔ ∀ v, (∀ i, wA i ≠ v) → x v = st wd pw p v := by
  constructor
  · intro hx v hv
    rw [hx]
    rcases v with v | v | v | v
    · rfl
    · rfl
    · exact absurd rfl (hv v)
    · rfl
  · intro hx
    funext v
    rcases v with v | v | v | v
    · exact hx _ (by simp [wA])
    · exact hx _ (by simp [wA])
    · rfl
    · exact hx _ (by simp [wA])

end States

/-! ### The six stages -/

section Stages

variable {b k s h m P t wM wR wP : ℕ}
  (wd : Lab b k → WordReg s h m t → CWord (wl P) → Bool)
  (pw : Lab b k → Fin s → CWord (P + 2) → Bool)

theorem ups_mul_conjTranspose :
    (ups : Matrix (Sm b k m) (Lab b k × (Fin m → Bool)) ℂ) * upsᴴ =
      diagonal fun p : Sm b k m => if p.2.2 = true then (1 : ℂ) else 0 := by
  ext p p'
  simp only [ups, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, diagonal_apply]
  rw [Finset.sum_eq_single (p.1, p.2.1)]
  · by_cases hpp : p = p'
    · subst hpp; by_cases hf : p.2.2 = true <;> simp [hf]
    · rw [ite_eq_right hpp]
      by_cases hf : p.2.2 = true
      · rw [ite_eq_left ⟨rfl, rfl, hf⟩, one_mul, ite_eq_right, star_zero]
        rintro ⟨h1, h2, h3⟩
        exact hpp (Prod.ext h1.symm (Prod.ext h2.symm (hf.trans h3.symm)))
      · rw [ite_eq_right (fun h => hf h.2.2), zero_mul]
  · rintro ⟨l, a⟩ _ hne
    by_cases h1 : p.1 = l ∧ p.2.1 = a ∧ p.2.2 = true
    · exact absurd (Prod.ext h1.1.symm h1.2.1.symm) hne
    · rw [ite_eq_right h1, zero_mul]
  · simp

theorem iota0_mul_conjTranspose :
    (iota0 : Matrix (Sm b k m) (Lab b k) ℂ) * iota0ᴴ =
      diagonal fun p : Sm b k m => if p.2.1 = zeros (Fin m) ∧ p.2.2 = false then (1 : ℂ) else 0 := by
  ext p p'
  simp only [iota0, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, diagonal_apply]
  rw [Finset.sum_eq_single p.1]
  · by_cases hpp : p = p'
    · subst hpp
      by_cases hf : p.2.1 = zeros (Fin m) ∧ p.2.2 = false
      · simp [hf]
      · rw [ite_eq_right (fun h => hf h.2), zero_mul, ite_eq_right hf, ite_self]
    · rw [ite_eq_right hpp]
      by_cases hf : p.2.1 = zeros (Fin m) ∧ p.2.2 = false
      · rw [ite_eq_left ⟨rfl, hf.1, hf.2⟩, one_mul, ite_eq_right, star_zero]
        rintro ⟨h1, h2, h3⟩
        exact hpp (Prod.ext h1.symm (Prod.ext (hf.1.trans h2.symm) (hf.2.trans h3.symm)))
      · rw [ite_eq_right (fun h => hf h.2), zero_mul]
  · intro l _ hne
    by_cases h1 : p.1 = l ∧ p.2.1 = zeros (Fin m) ∧ p.2.2 = false
    · exact absurd h1.1.symm hne
    · rw [ite_eq_right h1, zero_mul]
  · simp

theorem one_sub_two_smul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → Prop)
    [DecidablePred c] :
    (1 : Matrix ι ι ℂ) - (2 : ℂ) • diagonal (fun p => if c p then 1 else 0) =
      diagonal fun p => if c p then -1 else 1 := by
  ext p p'
  by_cases hpp : p = p'
  · subst hpp
    by_cases hc : c p
    · simp [hc]; norm_num
    · simp [hc]
  · simp [hpp]

/-- `S_Π`: `S S = Z` on the flag. -/
theorem piT_spec :
    (piT : Circ (Wire b s h m P t wM wR wP)).eval * JL wd pw =
      JL wd pw * (1 - (2 : ℂ) • (ups (b := b) (k := k) (m := m) * (ups (b := b) (k := k) (m := m))ᴴ)) := by
  have hSS : Gate.matS * Gate.matS = diagonal fun a : Bool => if a = true then (-1 : ℂ) else 1 := by
    rw [Gate.matS, diagonal_mul_diagonal]
    congr 1; funext a; cases a <;> simp
  have hev : (piT : Circ (Wire b s h m P t wM wR wP)).eval =
      diagonal fun y => if y wFlag = true then (-1 : ℂ) else 1 := by
    simp only [piT, Circ.eval, Gate.mat, Matrix.one_mul, Gate.onWire_mul, hSS, onWire_diagonal]
  rw [hev, JL_eq, diagonal_mul_basisCols, ups_mul_conjTranspose,
    one_sub_two_smul_diagonal (fun p : Sm b k m => p.2.2 = true)]
  rfl

/-- The sign gadget: `(ZX)² = -I` on the flag. -/
theorem negT_spec :
    (negT : Circ (Wire b s h m P t wM wR wP)).eval * JL wd pw = -JL wd pw := by
  have h2 : Gate.matX * Gate.matS * Gate.matS * Gate.matX * Gate.matS * Gate.matS =
      diagonal fun _ : Bool => (-1 : ℂ) := by
    ext a c
    cases a <;> cases c <;>
      simp [Gate.matX, Gate.matS, Matrix.mul_apply, diagonal_apply]
  have hev : (negT : Circ (Wire b s h m P t wM wR wP)).eval = -1 := by
    simp only [negT, Circ.eval, Gate.mat, Matrix.one_mul, Gate.onWire_mul, h2, onWire_diagonal]
    rw [← diagonal_one, ← diagonal_neg]
  rw [hev, Matrix.neg_mul, Matrix.one_mul]

/-- The flag flip. -/
theorem flipT_spec :
    (flipT : Circ (Wire b s h m P t wM wR wP)).eval * JL wd pw = JL wd pw * flipS := by
  have hcl : ∀ g ∈ (flipT : Circ (Wire b s h m P t wM wR wP)), IsCl g := by
    intro g hg; rw [flipT, List.mem_singleton] at hg; subst hg; trivial
  rw [JL_eq, eval_mul_basisCols hcl]
  have hrun : (fun p => clRun (flipT : Circ (Wire b s h m P t wM wR wP)) (st wd pw p)) =
      st wd pw ∘ fun p : Sm b k m => (p.1, (p.2.1, !p.2.2)) := by
    funext p
    exact st_update_flag wd pw p _
  rw [hrun, ← basisCols_mul_perm]
  congr 1
  ext p p'
  simp only [flipS, Matrix.of_apply, Prod.ext_iff]

theorem sqrt_two_pow (m : ℕ) : Real.sqrt (2 ^ m) = Real.sqrt 2 ^ m := by
  rw [show (2 : ℝ) ^ m = (Real.sqrt 2 ^ m) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)],
    Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)]

/-- `H^{⊗m}` entrywise: the product of the one-qubit entries is the Walsh entry. -/
theorem matH_prod_eq_walshSigned (a a' : Fin m → Bool) :
    ((List.finRange m).map fun i => Gate.matH (a i) (a' i)).prod =
      walshSigned (fun _ => false) a a' := by
  rw [← Fin.prod_univ_def]
  simp only [Gate.matH, Matrix.of_apply, walshSigned, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ m = ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, sqrt_two_pow]
  have hpow : ((-1 : ℂ) ^ (Finset.univ.filter fun i => a i && a' i).card) =
      ∏ i, (if (a i && a' i) = true then (-1 : ℂ) else 1) := by
    rw [← Finset.prod_const, Finset.prod_filter]
  rw [hs, hpow]
  simp

/-- `H^{⊗m}` on the output index. -/
theorem hadT_spec :
    (hadT : Circ (Wire b s h m P t wM wR wP)).eval * JL wd pw = JL wd pw * hadS := by
  have hL : (hadT : Circ (Wire b s h m P t wM wR wP)) =
      ((List.finRange m).map (wA : Fin m → Wire b s h m P t wM wR wP)).map Gate.H := by
    rw [List.map_map]; rfl
  have hnd : ((List.finRange m).map (wA : Fin m → Wire b s h m P t wM wR wP)).Nodup :=
    (List.nodup_finRange m).map wA_injective
  rw [JL_eq]
  ext x p
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [basisCols, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ite_mul, one_mul, zero_mul]
  have hiff : (∀ v, v ∉ (List.finRange m).map (wA : Fin m → Wire b s h m P t wM wR wP) →
      x v = st wd pw p v) ↔ ∀ v, (∀ i, wA i ≠ v) → x v = st wd pw p v :=
    forall_congr' fun v => by simp
  rw [hL, eval_map_H _ hnd, Finset.sum_eq_single (p.1, (fun i => x (wA i), p.2.2))]
  · by_cases hag : ∀ v, (∀ i, wA i ≠ v) → x v = st wd pw p v
    · rw [ite_eq_left (hiff.2 hag), ite_eq_left ((eq_st_iff wd pw p x).2 hag)]
      simp only [hadS, Matrix.of_apply, and_self, ite_true]
      rw [List.map_map]
      exact matH_prod_eq_walshSigned _ _
    · rw [ite_eq_right (fun h => hag (hiff.1 h)),
        ite_eq_right (fun h => hag ((eq_st_iff wd pw p x).1 h))]
  · intro p' _ hp'
    by_cases hx : x = st wd pw p'
    · rw [ite_eq_left hx]
      simp only [hadS, Matrix.of_apply]
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      apply hp'
      have : p'.2.1 = fun i => x (wA i) := by funext i; rw [hx]; rfl
      exact Prod.ext h1 (Prod.ext this h2)
    · rw [ite_eq_right hx]
  · simp

theorem isCl_xAll : ∀ g ∈ (xAll : Circ (Wire b s h m P t wM wR wP)), IsCl g := by
  intro g hg
  rw [xAll, List.mem_cons] at hg
  rcases hg with rfl | hg
  · trivial
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hg; trivial

/-- `X` on the flag and the output index flips both. -/
theorem clRun_xAll_st (q : Sm b k m) :
    clRun (xAll : Circ (Wire b s h m P t wM wR wP)) (st wd pw q) =
      st wd pw (q.1, (fun i => !q.2.1 i, !q.2.2)) := by
  change clRun ((List.finRange m).map fun i => Gate.X (wA i)) (clFun (Gate.X wFlag) (st wd pw q)) = _
  rw [show clFun (Gate.X wFlag) (st wd pw q) = st wd pw (q.1, (q.2.1, !q.2.2)) from
    st_update_flag wd pw q _, clRun_map_X wA wA_injective]
  funext w
  rcases w with w | w | w | w <;> simp [wA, st, mkState]

/-- `S₀ = I - 2|0⟩⟨0|` on the output index and the flag. -/
theorem refl0T_spec :
    (refl0T : Circ (Wire b s h m P t wM wR wP)).eval * JL wd pw =
      JL wd pw * (1 - (2 : ℂ) • (iota0 (b := b) (k := k) (m := m) * (iota0 (b := b) (k := k) (m := m))ᴴ)) := by
  set τ : Sm b k m → Sm b k m := fun q => (q.1, (fun i => !q.2.1 i, !q.2.2)) with hτ
  set F : Sm b k m → Wire b s h m P t wM wR wP → Bool := fun q => st wd pw (τ q) with hF
  set c : Sm b k m → Bool := fun q => (List.ofFn (wA : Fin m → Wire b s h m P t wM wR wP)).all (F q)
    with hc
  have hev : (refl0T : Circ (Wire b s h m P t wM wR wP)).eval =
      (xAll : Circ (Wire b s h m P t wM wR wP)).eval * (Gate.onWire wFlag Gate.matH *
        ((mcx (List.ofFn wA) wFlag ancs : Circ (Wire b s h m P t wM wR wP)).eval *
          (Gate.onWire wFlag Gate.matH * (xAll : Circ (Wire b s h m P t wM wR wP)).eval))) := by
    simp only [refl0T, Circ.eval_append]
    simp only [Circ.eval, Gate.mat, Matrix.one_mul]
  have hx1 : (xAll : Circ (Wire b s h m P t wM wR wP)).eval * basisCols (st wd pw) = basisCols F := by
    rw [eval_mul_basisCols isCl_xAll]
    congr 1; funext q; exact clRun_xAll_st wd pw q
  have hM : ∀ bb : Bool, (mcx (List.ofFn wA) wFlag ancs : Circ (Wire b s h m P t wM wR wP)).eval *
      basisCols (fun q => Function.update (F q) wFlag bb) =
        basisCols (fun q => Function.update (F q) wFlag (xor bb (c q))) := by
    intro bb
    rw [eval_mul_basisCols (isCl_mcx _ _ _)]
    congr 1; funext q
    rw [clRun_mcx (List.ofFn wA) wFlag ancs (by simp [length_ancs])
      (by simp only [List.mem_ofFn, not_exists]; exact wA_ne_wFlag)
      (fun h => by obtain ⟨j, hj⟩ := (mem_ancs _).1 h; exact wFlag_ne_wAnc _ hj.symm)
      ancs_nodup
      (fun a ha h => by
        obtain ⟨j, rfl⟩ := (mem_ancs a).1 ha
        obtain ⟨i, hi⟩ := List.mem_ofFn.1 h
        exact wA_ne_wAnc _ _ hi)
      _ (fun a ha => by
        obtain ⟨j, rfl⟩ := (mem_ancs a).1 ha
        rw [Function.update_of_ne (wFlag_ne_wAnc _).symm]
        rfl),
      Function.update_idem, Function.update_self]
    congr 2
    refine Bool.eq_iff_iff.2 ?_
    simp only [hc, List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    exact forall_congr' fun i => by rw [Function.update_of_ne (wA_ne_wFlag i)]
  rw [hev, JL_eq]
  simp only [Matrix.mul_assoc]
  rw [hx1, onWire_H_conj_mul_basisCols wFlag _ F c hM, ← Matrix.mul_assoc, eval_mul_basisCols isCl_xAll,
    iota0_mul_conjTranspose, one_sub_two_smul_diagonal]
  have hFF : (fun q => clRun (xAll : Circ (Wire b s h m P t wM wR wP)) (F q)) = st wd pw := by
    funext q
    rw [hF]
    simp only
    rw [clRun_xAll_st]
    simp [hτ]
  rw [hFF]
  congr 2
  funext p
  refine if_congr ?_ rfl rfl
  simp only [hc, hF, hτ, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff]
  change (∀ i, (!p.2.1 i) = true) ∧ (!p.2.2) = true ↔ _
  simp [funext_iff, zeros]

theorem matS_mul_matS :
    Gate.matS * Gate.matS = diagonal fun a : Bool => if a = true then (-1 : ℂ) else 1 := by
  rw [Gate.matS, diagonal_mul_diagonal]
  congr 1; funext a; cases a <;> simp

/-- One label `a₀` of the sign scan: the equality flag, `Z = S S` on it when the memory bit of
`a₀` is one, the flag uncomputed. -/
def sgn1 (a₀ : Fin m → Bool) : TM b k s h m P t wM wR wP :=
  lift (eqF wA a₀) ++
    [MGate.ctl (Sum.inr a₀) (Gate.S (wAnc 0)), MGate.ctl (Sum.inr a₀) (Gate.S (wAnc 0))] ++
    lift (eqF wA a₀)

theorem signT_eq : (signT : TM b k s h m P t wM wR wP) = (labels m).flatMap sgn1 := rfl

theorem inst_flatMap {α W M : Type*} (L : List α) (F : α → MCirc W M) (mem : M → Bool) :
    MCirc.inst (L.flatMap F) mem = L.flatMap fun a => (F a).inst mem := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, inst_append', ih, List.flatMap_cons]

/-- The equality flag `[a = a₀]` into `anc 0` on basis states with clean ladder ancillas. -/
theorem clRun_eqF (a₀ : Fin m → Bool) (y : Wire b s h m P t wM wR wP → Bool)
    (hy : ∀ a ∈ (ancs : List (Wire b s h m P t wM wR wP)), y a = false) :
    clRun (eqF wA a₀ : Circ (Wire b s h m P t wM wR wP)) y =
      Function.update y (wAnc 0) (xor (y (wAnc 0)) (decide (∀ i, y (wA i) = a₀ i))) :=
  clRun_eqFlag wA wA_injective a₀ (wAnc 0) ancs (by rw [length_ancs]; omega)
    (fun i => wA_ne_wAnc i 0)
    (fun h => by
      obtain ⟨j, hj⟩ := (mem_ancs _).1 h
      exact Fin.succ_ne_zero j (wAnc_injective hj))
    ancs_nodup
    (fun a ha i hi => by
      obtain ⟨j, rfl⟩ := (mem_ancs a).1 ha
      exact wA_ne_wAnc i _ hi)
    y hy

theorem clRun_eqF_st (a₀ : Fin m → Bool) (q : Sm b k m) :
    clRun (eqF wA a₀ : Circ (Wire b s h m P t wM wR wP)) (st wd pw q) =
      Function.update (st wd pw q) (wAnc 0) (decide (∀ i, q.2.1 i = a₀ i)) := by
  rw [clRun_eqF a₀ _ (st_ancs wd pw q)]
  congr 1
  exact Bool.false_xor _

theorem clRun_eqF_eqF_st (a₀ : Fin m → Bool) (q : Sm b k m) :
    clRun (eqF wA a₀ : Circ (Wire b s h m P t wM wR wP))
      (clRun (eqF wA a₀ : Circ (Wire b s h m P t wM wR wP)) (st wd pw q)) = st wd pw q := by
  rw [clRun_eqF_st, clRun_eqF]
  · have hA : ∀ i, Function.update (st wd pw q : Wire b s h m P t wM wR wP → Bool) (wAnc 0)
        (decide (∀ i, q.2.1 i = a₀ i)) (wA i) = q.2.1 i :=
      fun i => Function.update_of_ne (wA_ne_wAnc i 0) _ _
    simp only [hA, Function.update_self, Function.update_idem, Bool.xor_self]
    exact Function.update_eq_self_iff.2 rfl
  · intro a ha
    obtain ⟨j, rfl⟩ := (mem_ancs a).1 ha
    rw [Function.update_of_ne (fun h => Fin.succ_ne_zero j (wAnc_injective h))]
    rfl

theorem sgn1_spec (σ : (Fin m → Bool) → Bool) (mem : ColMem k s h m P → Bool)
    (hmem : ∀ a, mem (Sum.inr a) = σ a) (a₀ : Fin m → Bool) :
    ((sgn1 a₀ : TM b k s h m P t wM wR wP).inst mem).eval * basisCols (st wd pw) =
      basisCols (st wd pw) *
        diagonal fun p => if (σ a₀ && decide (∀ i, p.2.1 i = a₀ i)) = true then (-1 : ℂ) else 1 := by
  have hS : Circ.eval (MCirc.inst ([MGate.ctl (Sum.inr a₀) (Gate.S (wAnc 0)),
      MGate.ctl (Sum.inr a₀) (Gate.S (wAnc 0))] : TM b k s h m P t wM wR wP) mem) =
      diagonal fun y => if (σ a₀ && y (wAnc 0)) = true then (-1 : ℂ) else 1 := by
    simp only [MCirc.inst, List.flatMap_cons, List.flatMap_nil, MGate.inst, hmem, List.append_nil]
    cases σ a₀
    · simp [Circ.eval]
    · simp only [ite_true, List.singleton_append, Circ.eval, Gate.mat, Matrix.one_mul,
        Gate.onWire_mul, matS_mul_matS, onWire_diagonal, Bool.true_and]
  have hcl : ∀ g ∈ (eqF wA a₀ : Circ (Wire b s h m P t wM wR wP)), IsCl g :=
    isCl_eqFlag _ _ _ _
  rw [sgn1, inst_append', inst_append', inst_lift, Circ.eval_append, Circ.eval_append, hS,
    Matrix.mul_assoc, Matrix.mul_assoc, eval_mul_basisCols hcl,
    diagonal_mul_basisCols, ← Matrix.mul_assoc, eval_mul_basisCols hcl]
  have h1 : (fun p => clRun (eqF wA a₀ : Circ (Wire b s h m P t wM wR wP))
      ((fun p => clRun (eqF wA a₀ : Circ (Wire b s h m P t wM wR wP)) (st wd pw p)) p)) =
        st wd pw := funext fun q => clRun_eqF_eqF_st wd pw a₀ q
  have h2 : ((fun y : Wire b s h m P t wM wR wP → Bool =>
      if (σ a₀ && y (wAnc 0)) = true then (-1 : ℂ) else 1) ∘
        fun p => clRun (eqF wA a₀ : Circ (Wire b s h m P t wM wR wP)) (st wd pw p)) =
      fun p => if (σ a₀ && decide (∀ i, p.2.1 i = a₀ i)) = true then (-1 : ℂ) else 1 := by
    funext q
    simp only [Function.comp, clRun_eqF_st, Function.update_self]
  rw [h1, h2]

theorem scan_spec (σ : (Fin m → Bool) → Bool) (mem : ColMem k s h m P → Bool)
    (hmem : ∀ a, mem (Sum.inr a) = σ a) (L : List (Fin m → Bool)) :
    (Circ.eval (L.flatMap fun a₀ => (sgn1 a₀ : TM b k s h m P t wM wR wP).inst mem)) *
        basisCols (st wd pw) =
      basisCols (st wd pw) * diagonal fun p =>
        (L.map fun a₀ => if (σ a₀ && decide (∀ i, p.2.1 i = a₀ i)) = true then (-1 : ℂ) else 1).prod := by
  induction L with
  | nil => simp [Circ.eval]
  | cons a₀ L ih =>
    rw [List.flatMap_cons, Circ.eval_append, Matrix.mul_assoc, sgn1_spec wd pw σ mem hmem,
      ← Matrix.mul_assoc, ih, Matrix.mul_assoc, diagonal_mul_diagonal]
    congr 2
    funext p
    rw [List.map_cons, List.prod_cons, mul_comm]

theorem labels_eq (m : ℕ) :
    labels m = (List.finRange (2 ^ m)).map fun v : Fin (2 ^ m) => binCode m v := by
  have h : ∀ l : List (Fin (2 ^ m)),
      List.flatMap (fun a : Fin (2 ^ m) => [(a : ℕ)]) l = l.map (fun a : Fin (2 ^ m) => (a : ℕ)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, ih]; rfl
  simp only [labels, bind, pure, h, List.map_map]
  rfl

theorem labels_nodup (m : ℕ) : (labels m).Nodup := by
  rw [labels_eq]
  exact (List.nodup_finRange _).map fun u v huv => Fin.ext (binCode_injective u.2 v.2 huv)

theorem labels_toFinset (m : ℕ) : (labels m).toFinset = Finset.univ :=
  Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup (labels_nodup m), length_labels]; simp)

/-- Every label appears once in the scan, so the accumulated sign is `σ a`. -/
theorem prod_labels (σ : (Fin m → Bool) → Bool) (a : Fin m → Bool) :
    ((labels m).map fun a₀ => if (σ a₀ && decide (∀ i, a i = a₀ i)) = true then (-1 : ℂ) else 1).prod =
      if σ a = true then -1 else 1 := by
  rw [← List.prod_toFinset _ (labels_nodup m), labels_toFinset, Finset.prod_eq_single a]
  · simp
  · intro a₀ _ hne
    have : ¬ ∀ i, a i = a₀ i := fun h => hne (funext h).symm
    simp [this]
  · simp

/-- The sign scan applies `S_σ`. -/
theorem signT_spec (σ : (Fin m → Bool) → Bool) (mem : ColMem k s h m P → Bool)
    (hmem : ∀ a, mem (Sum.inr a) = σ a) :
    ((signT : TM b k s h m P t wM wR wP).inst mem).eval * JL wd pw = JL wd pw * signS σ := by
  rw [JL_eq, signT_eq, inst_flatMap, scan_spec wd pw σ mem hmem, signS]
  congr 2
  funext p
  exact prod_labels σ p.2.1

end Stages

end SpecBExact

/-- **Block B (exact small stages)** of Theorem F.1: on the states `JL wd pw`
the Hadamards act as `hadS`, the zero-input reflection as `1 - 2ιιᴴ`, `S_Π` as `1 - 2υυᴴ`, the
sign gadget as `-1`, the flag flip as `flipS`, and the sign scan as `S_σ`. -/
theorem Spec_B_exact_holds : Spec_B_exact :=
  fun _ _ _ _ _ _ _ _ _ _ wd pw =>
    ⟨SpecBExact.hadT_spec wd pw, SpecBExact.refl0T_spec wd pw, SpecBExact.piT_spec wd pw,
      SpecBExact.negT_spec wd pw, SpecBExact.flipT_spec wd pw,
      fun σ mem hmem => SpecBExact.signT_spec wd pw σ mem hmem⟩

end Col

end Sec6

end LinearQuerySynthesis
