/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.Section6

/-!
# Appendix F, block F: the fast Walsh transform as a straight-line program

Theorem F.1 claims a preprocessing with
"`O(k(k+s)log(k+1))` additions and subtractions, apart from common normalisation and numerical
precision"; the proof says: "Pad the output to `k' = 2^{⌈log₂ k⌉}` rows with
zeros. [...] Precompute `Ā = WA` and `B̄ = WB` on the padded arrays with the fast Walsh
transform." This file builds that program and proves the preprocessing conjunct of
`labelled_columns`, the first conjunct after its constant `Kpre` (which the root chooses first,
before the hypotheses and `r`):

* `walshProg_eval`: the program computes `walshOut σ` (the unnormalised `√k' W A`, `√k' W B`);
* `walshProg_addCount_le`: it uses at most `m · 2^m · (k+s)` additions and subtractions;
* `walsh_linProg`: the program clause of the conjunct, for any constant `Kpre ≥ 4`;
* `walsh_preprocessing_of_le`: the whole conjunct, for any `Kpre ≥ 4`;
* `walsh_preprocessing`: the conjunct with its constant, `Kpre = 4`.

## Construction

The program is the standard radix-2 fast Walsh–Hadamard transform, applied column by column
(`k` columns of `A`, `s` columns of `B`), with two features forced by the model `LinProg`, which has
no constant operand:

* the padded zero rows are not operands: an entry is tracked as `Option` (`none` is a known zero),
  and a butterfly with a zero input emits no addition (`bfly`);
* the signs `σ` are applied at the leaves by negations, which are not counted (`leafOp`).

The transform splits the label on its first bit (`Fin.cons`), transforms both halves, and combines
them by `2^m` butterflies (`bflyAll`), each costing at most two counted instructions. The induction
on `m` (`fwht_spec`) gives the value `∑_c (-1)^{a·c} y_c` of every output and the count
`m · 2^m` per column.

All definitions here are auxiliary to the proof; nothing is a hypothesis. The row code is
`binCode`, with its injectivity `Sec6.binCode_injective`; the evaluation fold is the one of
`LinProg.results`, with its length and prefix facts `LinProg.foldl_snoc_length`,
`LinProg.foldl_snoc_prefix`.
-/

namespace LinearQuerySynthesis

namespace Sec6

open LinearQuerySynthesis.Machine (LinProg LinOp)

open LinearQuerySynthesis.Gates

namespace Walsh

open LinearQuerySynthesis.Machine.LinProg

/-! ### Straight-line programs as instruction lists -/

section Prog

variable {ι : Type*}

/-- The fold that computes the results of an instruction list from a given start. -/
def step (x : ι → ℂ) (r : List ℂ) (op : LinOp ι) : List ℂ := r ++ [LinOp.run x r op]

/-- The results of an instruction list (as in `LinProg.results`). -/
def res (S : List (LinOp ι)) (x : ι → ℂ) : List ℂ := S.foldl (step x) []

theorem results_eq {ο : Type*} (p : LinProg ι ο) (x : ι → ℂ) : p.results x = res p.ops x := rfl

theorem length_res (S : List (LinOp ι)) (x : ι → ℂ) : (res S x).length = S.length :=
  (LinProg.foldl_snoc_length (LinOp.run x) S []).trans (zero_add _)

theorem res_append_prefix (S T : List (LinOp ι)) (x : ι → ℂ) :
    ∃ R, res (S ++ T) x = res S x ++ R := by
  obtain ⟨R, hR⟩ := LinProg.foldl_snoc_prefix (LinOp.run x) T (res S x)
  refine ⟨R, ?_⟩
  rw [res, List.foldl_append]
  exact hR

theorem res_concat (S : List (LinOp ι)) (op : LinOp ι) (x : ι → ℂ) :
    res (S ++ [op]) x = res S x ++ [LinOp.run x (res S x) op] := by
  unfold res
  rw [List.foldl_append]
  rfl

/-- Every instruction reads only inputs and earlier results (first half of `LinProg.WF`). -/
def OpsWF (S : List (LinOp ι)) : Prop :=
  ∀ (n : ℕ) (hn : n < S.length), ∀ u ∈ LinOp.operands S[n], OperandLt n u

theorem OpsWF.nil : OpsWF ([] : List (LinOp ι)) := fun n hn => by simp at hn

theorem operandLt_mono {n n' : ℕ} {u : ι ⊕ ℕ} (h : OperandLt n u) (hn : n ≤ n') :
    OperandLt n' u := by
  cases u with
  | inl _ => trivial
  | inr r => exact lt_of_lt_of_le (show r < n from h) hn

theorem getD_append_left' {α : Type*} (l l' : List α) (d : α) {n : ℕ} (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_concat_length {α : Type*} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  simp [List.getD_eq_getElem?_getD]

theorem OpsWF.concat {S : List (LinOp ι)} (hS : OpsWF S) {op : LinOp ι}
    (hop : ∀ u ∈ LinOp.operands op, OperandLt S.length u) : OpsWF (S ++ [op]) := by
  intro n hn u hu
  simp only [List.length_append, List.length_singleton] at hn
  rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | h
  · rw [List.getElem_append_left h] at hu
    exact hS n h u hu
  · subst h
    rw [List.getElem_append_right (le_refl _)] at hu
    simpa using hop u (by simpa using hu)

/-- The number of additions and subtractions of an instruction list. -/
def cnt (S : List (LinOp ι)) : ℕ := (S.filter LinOp.isAddSub).length

theorem cnt_append (S T : List (LinOp ι)) : cnt (S ++ T) = cnt S + cnt T := by
  simp [cnt, List.filter_append]

theorem cnt_nil : cnt ([] : List (LinOp ι)) = 0 := rfl

/-- The operand `u` denotes the function `f` of the inputs after the instructions `S`. -/
def Den (S : List (LinOp ι)) (u : ι ⊕ ℕ) (f : (ι → ℂ) → ℂ) : Prop :=
  OperandLt S.length u ∧ ∀ x, read x (res S x) u = f x

theorem Den.mono {S : List (LinOp ι)} {u : ι ⊕ ℕ} {f : (ι → ℂ) → ℂ} (h : Den S u f)
    (T : List (LinOp ι)) : Den (S ++ T) u f := by
  refine ⟨operandLt_mono h.1 (by simp), fun x => ?_⟩
  rw [← h.2 x]
  cases u with
  | inl _ => rfl
  | inr r =>
    obtain ⟨R, hR⟩ := res_append_prefix S T x
    simp only [LinProg.read, hR]
    exact getD_append_left' _ _ _ (by rw [length_res]; exact h.1)

theorem den_inl (S : List (LinOp ι)) (i : ι) : Den S (Sum.inl i) (fun x => x i) :=
  ⟨trivial, fun _ => rfl⟩

/-- Emitting an instruction: its result denotes the instruction applied to the denotations. -/
theorem den_emit (S : List (LinOp ι)) (op : LinOp ι) :
    Den (S ++ [op]) (Sum.inr S.length) (fun x => LinOp.run x (res S x) op) := by
  refine ⟨by simp [OperandLt], fun x => ?_⟩
  simp only [LinProg.read, res_concat]
  have := getD_concat_length (res S x) (LinOp.run x (res S x) op) 0
  rwa [length_res] at this

theorem run_add {S : List (LinOp ι)} {u v : ι ⊕ ℕ} {f g : (ι → ℂ) → ℂ} (hu : Den S u f)
    (hv : Den S v g) (x : ι → ℂ) : LinOp.run x (res S x) (LinOp.add u v) = f x + g x := by
  simp [LinOp.run, hu.2 x, hv.2 x]

theorem run_sub {S : List (LinOp ι)} {u v : ι ⊕ ℕ} {f g : (ι → ℂ) → ℂ} (hu : Den S u f)
    (hv : Den S v g) (x : ι → ℂ) : LinOp.run x (res S x) (LinOp.sub u v) = f x - g x := by
  simp [LinOp.run, hu.2 x, hv.2 x]

theorem run_neg {S : List (LinOp ι)} {u : ι ⊕ ℕ} {f : (ι → ℂ) → ℂ} (hu : Den S u f)
    (x : ι → ℂ) : LinOp.run x (res S x) (LinOp.neg u) = -f x := by
  simp [LinOp.run, hu.2 x]

/-- An entry that is either a known zero (`none`) or an operand. -/
def DenO (S : List (LinOp ι)) : Option (ι ⊕ ℕ) → ((ι → ℂ) → ℂ) → Prop
  | none, f => ∀ x, f x = 0
  | some u, f => Den S u f

theorem DenO.mono {S : List (LinOp ι)} {o : Option (ι ⊕ ℕ)} {f : (ι → ℂ) → ℂ} (h : DenO S o f)
    (T : List (LinOp ι)) : DenO (S ++ T) o f := by
  cases o with
  | none => exact h
  | some u => exact Den.mono h T

/-- A signed leaf: a known zero, or `±` an operand (`true` meaning `-`). -/
def DenS (S : List (LinOp ι)) : Option (Bool × (ι ⊕ ℕ)) → ((ι → ℂ) → ℂ) → Prop
  | none, f => ∀ x, f x = 0
  | some (b, u), f => Den S u (fun x => if b then -f x else f x)

/-- The program `S'` extends `S` by instructions with at most `c` additions and subtractions,
keeping every instruction well formed. -/
def Ext (S S' : List (LinOp ι)) (c : ℕ) : Prop :=
  OpsWF S' ∧ ∃ T, S' = S ++ T ∧ cnt T ≤ c

theorem Ext.refl {S : List (LinOp ι)} (hS : OpsWF S) (c : ℕ) : Ext S S c :=
  ⟨hS, [], by simp, by simp [cnt_nil]⟩

theorem Ext.trans {S S' S'' : List (LinOp ι)} {c c' : ℕ} (h : Ext S S' c) (h' : Ext S' S'' c') :
    Ext S S'' (c + c') := by
  obtain ⟨-, T, rfl, hT⟩ := h
  obtain ⟨hW, T', rfl, hT'⟩ := h'
  exact ⟨hW, T ++ T', by simp, by rw [cnt_append]; omega⟩

theorem Ext.mono {S S' : List (LinOp ι)} {c c' : ℕ} (h : Ext S S' c) (hc : c ≤ c') :
    Ext S S' c' :=
  ⟨h.1, h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.trans hc⟩

theorem DenO.ext {S S' : List (LinOp ι)} {c : ℕ} (h : Ext S S' c) {o : Option (ι ⊕ ℕ)}
    {f : (ι → ℂ) → ℂ} (ho : DenO S o f) : DenO S' o f := by
  obtain ⟨-, T, rfl, -⟩ := h
  exact ho.mono T

theorem DenS.ext {S S' : List (LinOp ι)} {c : ℕ} (h : Ext S S' c)
    {o : Option (Bool × (ι ⊕ ℕ))} {f : (ι → ℂ) → ℂ} (ho : DenS S o f) : DenS S' o f := by
  obtain ⟨-, T, rfl, -⟩ := h
  cases o with
  | none => exact ho
  | some p => exact Den.mono ho T

end Prog

/-! ### Butterflies -/

section Butterfly

variable {ι : Type*}

/-- One butterfly `(u, v) ↦ (u + v, u - v)` on entries that may be known zeros: no instruction
when an input is zero, except one (uncounted) negation for `0 - v`. -/
def bfly (S : List (LinOp ι)) :
    Option (ι ⊕ ℕ) → Option (ι ⊕ ℕ) → List (LinOp ι) × Option (ι ⊕ ℕ) × Option (ι ⊕ ℕ)
  | none, none => (S, none, none)
  | some u, none => (S, some u, some u)
  | none, some v => (S ++ [LinOp.neg v], some v, some (Sum.inr S.length))
  | some u, some v => (S ++ [LinOp.add u v] ++ [LinOp.sub u v], some (Sum.inr S.length),
      some (Sum.inr (S.length + 1)))

theorem den_operandLt {S : List (LinOp ι)} {u : ι ⊕ ℕ} {f : (ι → ℂ) → ℂ} (h : Den S u f) :
    OperandLt S.length u := h.1

theorem bfly_spec {S : List (LinOp ι)} (hS : OpsWF S) {a b : Option (ι ⊕ ℕ)}
    {f g : (ι → ℂ) → ℂ} (ha : DenO S a f) (hb : DenO S b g) :
    Ext S (bfly S a b).1 2 ∧ DenO (bfly S a b).1 (bfly S a b).2.1 (fun x => f x + g x) ∧
      DenO (bfly S a b).1 (bfly S a b).2.2 (fun x => f x - g x) ∧
      (a.isSome ∨ b.isSome → ((bfly S a b).2.1.isSome ∧ (bfly S a b).2.2.isSome)) := by
  cases a with
  | none =>
    cases b with
    | none =>
      refine ⟨Ext.refl hS 2, fun x => ?_, fun x => ?_, by simp⟩ <;>
        simp [ha x, hb x]
    | some v =>
      have hv : Den S v g := hb
      have hW : OpsWF (S ++ [LinOp.neg v]) := hS.concat (by
        intro u hu
        simp [LinOp.operands] at hu
        subst hu
        exact hv.1)
      have he := den_emit S (LinOp.neg v)
      have hv' := hv.mono [LinOp.neg v]
      refine ⟨⟨hW, [LinOp.neg v], rfl, (List.length_filter_le _ _).trans (by simp)⟩, ?_, ?_,
        by simp [bfly]⟩
      · show Den (S ++ [LinOp.neg v]) v (fun x => f x + g x)
        exact ⟨hv'.1, fun x => by simp only [hv'.2 x, ha x, zero_add]⟩
      · show Den (S ++ [LinOp.neg v]) (Sum.inr S.length) (fun x => f x - g x)
        exact ⟨he.1, fun x => by simp only [he.2 x, run_neg hv, ha x, zero_sub]⟩
  | some u =>
    have hu : Den S u f := ha
    cases b with
    | none =>
      refine ⟨Ext.refl hS 2, ?_, ?_, by simp [bfly]⟩
      · show Den S u (fun x => f x + g x)
        exact ⟨hu.1, fun x => by simp only [hu.2 x, hb x, add_zero]⟩
      · show Den S u (fun x => f x - g x)
        exact ⟨hu.1, fun x => by simp only [hu.2 x, hb x, sub_zero]⟩
    | some v =>
      have hv : Den S v g := hb
      have hops : ∀ w ∈ LinOp.operands (LinOp.add u v), OperandLt S.length w := by
        intro w hw
        simp [LinOp.operands] at hw
        rcases hw with h | h
        · rw [h]; exact hu.1
        · rw [h]; exact hv.1
      have hW1 : OpsWF (S ++ [LinOp.add u v]) := hS.concat hops
      have hops2 : ∀ w ∈ LinOp.operands (LinOp.sub u v),
          OperandLt (S ++ [LinOp.add u v]).length w := by
        intro w hw
        simp [LinOp.operands] at hw
        rcases hw with h | h
        · rw [h]; exact (hu.mono [LinOp.add u v]).1
        · rw [h]; exact (hv.mono [LinOp.add u v]).1
      refine ⟨⟨hW1.concat hops2, [LinOp.add u v, LinOp.sub u v], by simp [bfly],
        (List.length_filter_le _ _).trans le_rfl⟩, ?_, ?_, by simp [bfly]⟩
      · show Den (S ++ [LinOp.add u v] ++ [LinOp.sub u v]) (Sum.inr S.length)
          (fun x => f x + g x)
        have h1 := (den_emit S (LinOp.add u v)).mono [LinOp.sub u v]
        exact ⟨h1.1, fun x => by simp only [h1.2 x, run_add hu hv]⟩
      · show Den (S ++ [LinOp.add u v] ++ [LinOp.sub u v]) (Sum.inr (S.length + 1))
          (fun x => f x - g x)
        have h2 := den_emit (S ++ [LinOp.add u v]) (LinOp.sub u v)
        simp only [List.length_append, List.length_singleton] at h2
        exact ⟨h2.1, fun x => by
          simp only [h2.2 x, run_sub (hu.mono [LinOp.add u v]) (hv.mono [LinOp.add u v])]⟩

/-- The `2^m` butterflies combining two transformed halves `a`, `b` pointwise. -/
def bflyAll : (m : ℕ) → ((Fin m → Bool) → Option (ι ⊕ ℕ)) → ((Fin m → Bool) → Option (ι ⊕ ℕ)) →
    List (LinOp ι) →
    List (LinOp ι) × ((Fin m → Bool) → Option (ι ⊕ ℕ)) × ((Fin m → Bool) → Option (ι ⊕ ℕ))
  | 0, a, b, S =>
    let r := bfly S (a Fin.elim0) (b Fin.elim0)
    (r.1, fun _ => r.2.1, fun _ => r.2.2)
  | m + 1, a, b, S =>
    let r0 := bflyAll m (fun c => a (Fin.cons false c)) (fun c => b (Fin.cons false c)) S
    let r1 := bflyAll m (fun c => a (Fin.cons true c)) (fun c => b (Fin.cons true c)) r0.1
    (r1.1, fun c => if c 0 then r1.2.1 (Fin.tail c) else r0.2.1 (Fin.tail c),
      fun c => if c 0 then r1.2.2 (Fin.tail c) else r0.2.2 (Fin.tail c))

theorem fin_zero_fun_eq (c : Fin 0 → Bool) : c = Fin.elim0 := funext fun i => i.elim0

theorem bflyAll_spec : ∀ (m : ℕ) {S : List (LinOp ι)} (_ : OpsWF S)
    (a b : (Fin m → Bool) → Option (ι ⊕ ℕ)) (f g : (Fin m → Bool) → (ι → ℂ) → ℂ),
    (∀ c, DenO S (a c) (f c)) → (∀ c, DenO S (b c) (g c)) →
    Ext S (bflyAll m a b S).1 (2 * 2 ^ m) ∧
      (∀ c, DenO (bflyAll m a b S).1 ((bflyAll m a b S).2.1 c) (fun x => f c x + g c x)) ∧
      (∀ c, DenO (bflyAll m a b S).1 ((bflyAll m a b S).2.2 c) (fun x => f c x - g c x)) ∧
      (∀ c, (a c).isSome ∨ (b c).isSome →
        ((bflyAll m a b S).2.1 c).isSome ∧ ((bflyAll m a b S).2.2 c).isSome)
  | 0, S, hS, a, b, f, g, ha, hb => by
    obtain ⟨h1, h2, h3, h4⟩ := bfly_spec hS (ha Fin.elim0) (hb Fin.elim0)
    refine ⟨h1, fun c => ?_, fun c => ?_, fun c hc => ?_⟩
    · rw [fin_zero_fun_eq c]; exact h2
    · rw [fin_zero_fun_eq c]; exact h3
    · rw [fin_zero_fun_eq c] at hc ⊢; exact h4 hc
  | m + 1, S, hS, a, b, f, g, ha, hb => by
    obtain ⟨e0, d0, d0', p0⟩ := bflyAll_spec m hS (fun c => a (Fin.cons false c))
      (fun c => b (Fin.cons false c)) (fun c => f (Fin.cons false c))
      (fun c => g (Fin.cons false c)) (fun c => ha _) (fun c => hb _)
    set S0 := (bflyAll m (fun c => a (Fin.cons false c)) (fun c => b (Fin.cons false c)) S).1
    obtain ⟨e1, d1, d1', p1⟩ := bflyAll_spec m e0.1 (fun c => a (Fin.cons true c))
      (fun c => b (Fin.cons true c)) (fun c => f (Fin.cons true c))
      (fun c => g (Fin.cons true c)) (fun c => (ha _).ext e0) (fun c => (hb _).ext e0)
    refine ⟨(e0.trans e1).mono (by rw [pow_succ]; omega), fun c => ?_, fun c => ?_,
      fun c hc => ?_⟩ <;> simp only [bflyAll] <;> split_ifs with h
    · have hc : (Fin.cons true (Fin.tail c) : Fin (m + 1) → Bool) = c := by
        rw [← h]; exact Fin.cons_self_tail c
      have := d1 (Fin.tail c)
      rwa [hc] at this
    · have hc : (Fin.cons false (Fin.tail c) : Fin (m + 1) → Bool) = c := by
        rw [← Bool.eq_false_iff.mpr h]; exact Fin.cons_self_tail c
      have := (d0 (Fin.tail c)).ext e1
      rwa [hc] at this
    · have hc : (Fin.cons true (Fin.tail c) : Fin (m + 1) → Bool) = c := by
        rw [← h]; exact Fin.cons_self_tail c
      have := d1' (Fin.tail c)
      rwa [hc] at this
    · have hc : (Fin.cons false (Fin.tail c) : Fin (m + 1) → Bool) = c := by
        rw [← Bool.eq_false_iff.mpr h]; exact Fin.cons_self_tail c
      have := (d0' (Fin.tail c)).ext e1
      rwa [hc] at this
    · have hc' : (Fin.cons true (Fin.tail c) : Fin (m + 1) → Bool) = c := by
        rw [← h]; exact Fin.cons_self_tail c
      apply p1
      rwa [hc']
    · have hc' : (Fin.cons false (Fin.tail c) : Fin (m + 1) → Bool) = c := by
        rw [← Bool.eq_false_iff.mpr h]; exact Fin.cons_self_tail c
      apply p0
      rwa [hc']

end Butterfly

/-! ### The Walsh sum and its recursion on the first bit -/

section Signs

/-- The Walsh sign `(-1)^{a·c}`, written as in `walshSigned`. -/
def sgnPar {m : ℕ} (a c : Fin m → Bool) : ℂ :=
  (-1) ^ (Finset.univ.filter fun i => a i && c i).card

/-- The sign `σ_c` of `S_σ` (`-1` when the bit is true), written as in `walshSigned`. -/
def sgnB (b : Bool) : ℂ := if b then -1 else 1

theorem sgnPar_zero (a c : Fin 0 → Bool) : sgnPar a c = 1 := by
  simp [sgnPar]

theorem sgnPar_succ {m : ℕ} (a c : Fin (m + 1) → Bool) :
    sgnPar a c = (if a 0 && c 0 then -1 else 1) * sgnPar (Fin.tail a) (Fin.tail c) := by
  unfold sgnPar
  rw [Fin.card_filter_univ_succ', pow_add]
  congr 1
  split_ifs <;> simp

/-- Splitting a sum over `m+1`-bit labels on the first bit. -/
theorem sum_cons_split {m : ℕ} (F : (Fin (m + 1) → Bool) → ℂ) :
    ∑ c, F c = ∑ c, F (Fin.cons false c) + ∑ c, F (Fin.cons true c) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    add_comm]
  rfl

variable {ι : Type*}

/-- The unnormalised Walsh transform `a ↦ ∑_c (-1)^{a·c} v_c` of a vector of functions of the
inputs. -/
def Wv {m : ℕ} (v : (Fin m → Bool) → (ι → ℂ) → ℂ) (a : Fin m → Bool) : (ι → ℂ) → ℂ :=
  fun x => ∑ c, sgnPar a c * v c x

theorem Wv_zero (v : (Fin 0 → Bool) → (ι → ℂ) → ℂ) (a : Fin 0 → Bool) (x : ι → ℂ) :
    Wv v a x = v Fin.elim0 x := by
  unfold Wv
  rw [Fintype.sum_unique, sgnPar_zero, one_mul]
  exact congrArg (fun c => v c x) (Subsingleton.elim _ _)

/-- The butterfly recursion of the fast Walsh transform. -/
theorem Wv_succ {m : ℕ} (v : (Fin (m + 1) → Bool) → (ι → ℂ) → ℂ) (a : Fin (m + 1) → Bool)
    (x : ι → ℂ) :
    Wv v a x = Wv (fun c => v (Fin.cons false c)) (Fin.tail a) x +
      (if a 0 then -1 else 1) * Wv (fun c => v (Fin.cons true c)) (Fin.tail a) x := by
  unfold Wv
  rw [sum_cons_split, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [sgnPar_succ]
    simp
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [sgnPar_succ]
    simp only [Fin.cons_zero, Bool.and_true, Fin.tail_cons]
    ring

end Signs

/-! ### The fast Walsh transform -/

section FWHT

variable {ι : Type*}

theorem DenO.congr {S : List (LinOp ι)} {o : Option (ι ⊕ ℕ)} {f g : (ι → ℂ) → ℂ}
    (h : DenO S o f) (hfg : ∀ x, f x = g x) : DenO S o g := by
  have : f = g := funext hfg
  rwa [← this]

/-- A leaf: a zero, an operand, or the negation of an operand (one uncounted negation). -/
def leafOp (S : List (LinOp ι)) : Option (Bool × (ι ⊕ ℕ)) → List (LinOp ι) × Option (ι ⊕ ℕ)
  | none => (S, none)
  | some (false, u) => (S, some u)
  | some (true, u) => (S ++ [LinOp.neg u], some (Sum.inr S.length))

theorem leafOp_spec {S : List (LinOp ι)} (hS : OpsWF S) {o : Option (Bool × (ι ⊕ ℕ))}
    {f : (ι → ℂ) → ℂ} (ho : DenS S o f) :
    Ext S (leafOp S o).1 0 ∧ DenO (leafOp S o).1 (leafOp S o).2 f ∧
      (o.isSome → (leafOp S o).2.isSome) := by
  rcases o with _ | ⟨_ | _, u⟩
  · exact ⟨Ext.refl hS 0, ho, by simp⟩
  · have hu : Den S u (fun x => f x) := ho
    exact ⟨Ext.refl hS 0, hu, by simp [leafOp]⟩
  · have hu : Den S u (fun x => -f x) := ho
    have he := den_emit S (LinOp.neg u)
    refine ⟨⟨hS.concat ?_, [LinOp.neg u], rfl, by simp [cnt, LinOp.isAddSub]⟩, ?_, by
      simp [leafOp]⟩
    · intro w hw
      simp [LinOp.operands] at hw
      rw [hw]; exact hu.1
    · show Den (S ++ [LinOp.neg u]) (Sum.inr S.length) f
      exact ⟨he.1, fun x => by simp only [he.2 x, run_neg hu, neg_neg]⟩

/-- **The fast Walsh transform** of a signed, zero-padded column on `m`-bit labels: transform the
two halves (first bit `0` and `1`), then combine them by `2^m` butterflies. -/
def fwht : (m : ℕ) → ((Fin m → Bool) → Option (Bool × (ι ⊕ ℕ))) → List (LinOp ι) →
    List (LinOp ι) × ((Fin m → Bool) → Option (ι ⊕ ℕ))
  | 0, y, S =>
    let r := leafOp S (y Fin.elim0)
    (r.1, fun _ => r.2)
  | m + 1, y, S =>
    let r0 := fwht m (fun c => y (Fin.cons false c)) S
    let r1 := fwht m (fun c => y (Fin.cons true c)) r0.1
    let r2 := bflyAll m r0.2 r1.2 r1.1
    (r2.1, fun c => if c 0 then r2.2.2 (Fin.tail c) else r2.2.1 (Fin.tail c))

/-- **Correctness and count of the fast Walsh transform**, by induction on `m`: every output `a`
denotes `∑_c (-1)^{a·c} v_c`, the program grows by at most `m · 2^m` additions and subtractions,
and every output is an operand as soon as one leaf is. -/
theorem fwht_spec : ∀ (m : ℕ) {S : List (LinOp ι)} (_ : OpsWF S)
    (y : (Fin m → Bool) → Option (Bool × (ι ⊕ ℕ))) (v : (Fin m → Bool) → (ι → ℂ) → ℂ),
    (∀ c, DenS S (y c) (v c)) →
    Ext S (fwht m y S).1 (m * 2 ^ m) ∧ (∀ a, DenO (fwht m y S).1 ((fwht m y S).2 a) (Wv v a)) ∧
      ((∃ c, (y c).isSome) → ∀ a, ((fwht m y S).2 a).isSome)
  | 0, S, hS, y, v, hy => by
    obtain ⟨h1, h2, h3⟩ := leafOp_spec hS (hy Fin.elim0)
    refine ⟨h1, fun a => h2.congr fun x => (Wv_zero v a x).symm, fun ⟨c, hc⟩ a => h3 ?_⟩
    rwa [fin_zero_fun_eq c] at hc
  | m + 1, S, hS, y, v, hy => by
    obtain ⟨e0, d0, p0⟩ := fwht_spec m hS (fun c => y (Fin.cons false c))
      (fun c => v (Fin.cons false c)) (fun c => hy _)
    obtain ⟨e1, d1, p1⟩ := fwht_spec m e0.1 (fun c => y (Fin.cons true c))
      (fun c => v (Fin.cons true c)) (fun c => (hy _).ext e0)
    obtain ⟨e2, d2, d2', p2⟩ := bflyAll_spec m e1.1 _ _ _ _ (fun c => (d0 c).ext e1) d1
    refine ⟨((e0.trans e1).trans e2).mono (le_of_eq (by rw [pow_succ]; ring)), fun a => ?_,
      fun hc a => ?_⟩
    · simp only [fwht]
      split_ifs with h
      · refine (d2' (Fin.tail a)).congr fun x => ?_
        rw [Wv_succ v a x, ite_eq_left h]
        ring
      · refine (d2 (Fin.tail a)).congr fun x => ?_
        rw [Wv_succ v a x, ite_eq_right h]
        ring
    · obtain ⟨c, hc⟩ := hc
      have hpres : ∀ c', (((fwht m (fun c => y (Fin.cons false c)) S).2 c').isSome ∨
          ((fwht m (fun c => y (Fin.cons true c))
            (fwht m (fun c => y (Fin.cons false c)) S).1).2 c').isSome) := by
        intro c'
        rw [← Fin.cons_self_tail c] at hc
        cases h0 : c 0
        · rw [h0] at hc
          exact Or.inl (p0 ⟨_, hc⟩ c')
        · rw [h0] at hc
          exact Or.inr (p1 ⟨_, hc⟩ c')
      simp only [fwht]
      split_ifs
      · exact (p2 _ (hpres _)).2
      · exact (p2 _ (hpres _)).1

end FWHT

/-! ### Running a step for every column -/

section Columns

variable {ι : Type*}

/-- Run a program-building step for every element of a list, threading the instructions and
recording each result. -/
def runCols {γ β : Type*} [DecidableEq γ] (stp : γ → List (LinOp ι) → List (LinOp ι) × β)
    (d : β) : List γ → List (LinOp ι) → List (LinOp ι) × (γ → β)
  | [], S => (S, fun _ => d)
  | g :: l, S =>
    let r := stp g S
    let r' := runCols stp d l r.1
    (r'.1, Function.update r'.2 g r.2)

theorem runCols_spec {γ β : Type*} [DecidableEq γ]
    (stp : γ → List (LinOp ι) → List (LinOp ι) × β) (d : β)
    (Good : List (LinOp ι) → γ → β → Prop)
    (hmono : ∀ S T g b, Good S g b → Good (S ++ T) g b) (c : ℕ)
    (hstp : ∀ g S, OpsWF S → Ext S (stp g S).1 c ∧ Good (stp g S).1 g (stp g S).2) :
    ∀ (l : List γ) (S : List (LinOp ι)), OpsWF S →
      Ext S (runCols stp d l S).1 (c * l.length) ∧
        ∀ g ∈ l, Good (runCols stp d l S).1 g ((runCols stp d l S).2 g)
  | [], S, hS => ⟨Ext.refl hS _, by simp⟩
  | g :: l, S, hS => by
    obtain ⟨e1, hg⟩ := hstp g S hS
    obtain ⟨e2, hl⟩ := runCols_spec stp d Good hmono c hstp l _ e1.1
    refine ⟨(e1.trans e2).mono (by simp [mul_add, add_comm]), fun g' hg' => ?_⟩
    simp only [runCols]
    by_cases hgg : g' = g
    · subst hgg
      rw [Function.update_self]
      obtain ⟨-, T, hT, -⟩ := e2
      rw [hT]
      exact hmono _ _ _ _ hg
    · rw [Function.update_of_ne hgg]
      exact hl g' ((List.mem_cons.mp hg').resolve_left hgg)

end Columns

/-! ### The preprocessing program of Theorem F.1 -/

section Program

variable {k s m : ℕ}

/-- The inputs: the entries of `A` (`k × k`) and of `B` (`k × s`). -/
abbrev In (k s : ℕ) := (Fin k × Fin k) ⊕ (Fin k × Fin s)

/-- The outputs: the entries of `√k' W A` and of `√k' W B`. -/
abbrev Out (k s m : ℕ) := ((Fin m → Bool) × Fin k) ⊕ ((Fin m → Bool) × Fin s)

/-- The entry in row `i` of a column (`Sum.inl j`: column `j` of `A`; `Sum.inr l`: column `l` of
`B`). -/
def ent : Fin k ⊕ Fin s → Fin k → In k s
  | Sum.inl j, i => Sum.inl (i, j)
  | Sum.inr l, i => Sum.inr (i, l)

/-- The column and output label of an output entry. -/
def outCol : Out k s m → (Fin k ⊕ Fin s) × (Fin m → Bool)
  | Sum.inl (a, j) => (Sum.inl j, a)
  | Sum.inr (a, l) => (Sum.inr l, a)

open Classical in
/-- The leaves of the transform of one column: the padded, signed column `S_σ (pad x)`,
with the padded rows as known zeros. -/
noncomputable def leafIn (m : ℕ) (σ : (Fin m → Bool) → Bool) (col : Fin k ⊕ Fin s)
    (c : Fin m → Bool) : Option (Bool × (In k s ⊕ ℕ)) :=
  if h : ∃ i : Fin k, binCode m i = c then some (σ c, Sum.inl (ent col h.choose)) else none

/-- The value of a leaf: `σ_c x_{i,col}` when `c` is the code of row `i`, and `0` on padded
rows. -/
noncomputable def leafVal (m : ℕ) (σ : (Fin m → Bool) → Bool) (col : Fin k ⊕ Fin s)
    (c : Fin m → Bool) : (In k s → ℂ) → ℂ :=
  fun x => ∑ i : Fin k, if binCode m i = c then sgnB (σ c) * x (ent col i) else 0

theorem leafIn_den (hk : k ≤ 2 ^ m) (σ : (Fin m → Bool) → Bool) (col : Fin k ⊕ Fin s)
    (S : List (LinOp (In k s))) (c : Fin m → Bool) :
    DenS S (leafIn m σ col c) (leafVal m σ col c) := by
  classical
  unfold leafIn
  split_ifs with h
  · show Den S _ _
    refine ⟨trivial, fun x => ?_⟩
    have hval : leafVal m σ col c x = sgnB (σ c) * x (ent col h.choose) := by
      unfold leafVal
      rw [Finset.sum_eq_single h.choose]
      · rw [ite_eq_left h.choose_spec]
      · intro i _ hi
        rw [ite_eq_right]
        intro hc
        exact hi (Fin.ext (binCode_injective (i.2.trans_le hk) (h.choose.2.trans_le hk)
          (hc.trans h.choose_spec.symm)))
      · simp
    show x (ent col h.choose) = if σ c = true then -leafVal m σ col c x else leafVal m σ col c x
    rw [hval]
    cases σ c <;> simp [sgnB]
  · intro x
    unfold leafVal
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right]
    exact fun hc => h ⟨i, hc⟩

theorem leafIn_isSome (hk : 1 ≤ k) (σ : (Fin m → Bool) → Bool) (col : Fin k ⊕ Fin s) :
    ∃ c, (leafIn m σ col c).isSome := by
  classical
  refine ⟨binCode m (⟨0, hk⟩ : Fin k), ?_⟩
  unfold leafIn
  rw [dite_eq_left ⟨⟨0, hk⟩, rfl⟩]
  rfl

/-- The result of running the transform on every column. -/
noncomputable def walshRun (k s m : ℕ) (σ : (Fin m → Bool) → Bool) :
    List (LinOp (In k s)) × (Fin k ⊕ Fin s → (Fin m → Bool) → Option (In k s ⊕ ℕ)) :=
  runCols (fun col S => fwht m (leafIn m σ col) S) (fun _ => none)
    (Finset.univ : Finset (Fin k ⊕ Fin s)).toList []

/-- **The preprocessing program** of the fast Walsh transform of every padded, signed
column of `A` and `B`. -/
noncomputable def walshProg (k s m : ℕ) (σ : (Fin m → Bool) → Bool) :
    LinProg (In k s) (Out k s m) where
  ops := (walshRun k s m σ).1
  out o := ((walshRun k s m σ).2 (outCol o).1 (outCol o).2).getD (Sum.inr 0)

theorem walshRun_spec (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ m) (σ : (Fin m → Bool) → Bool) :
    Ext [] (walshRun k s m σ).1 (m * 2 ^ m * (k + s)) ∧
      ∀ col a, DenO (walshRun k s m σ).1 ((walshRun k s m σ).2 col a)
          (Wv (leafVal m σ col) a) ∧ ((walshRun k s m σ).2 col a).isSome := by
  have := runCols_spec (fun col S => fwht m (leafIn m σ col) S) (fun _ => none)
    (fun S col F => ∀ a, DenO S (F a) (Wv (leafVal m σ col) a) ∧ (F a).isSome)
    (fun S T g F h a => ⟨(h a).1.mono T, (h a).2⟩) (m * 2 ^ m)
    (fun col S hS => by
      obtain ⟨e, d, p⟩ := fwht_spec m hS (leafIn m σ col) (leafVal m σ col)
        (leafIn_den hk σ col S)
      exact ⟨e, fun a => ⟨d a, p (leafIn_isSome hk1 σ col) a⟩⟩)
    (Finset.univ : Finset (Fin k ⊕ Fin s)).toList [] OpsWF.nil
  refine ⟨this.1.mono (le_of_eq ?_), fun col a => this.2 col (by simp) a⟩
  simp [Finset.length_toList]

/-- The entries of the transformed arrays as Walsh sums of the padded, signed columns. -/
theorem walshOut_eq_Wv (σ : (Fin m → Bool) → Bool) (x : In k s → ℂ) (o : Out k s m) :
    walshOut σ x o = Wv (leafVal m σ (outCol o).1) (outCol o).2 x := by
  have key : ∀ {n : ℕ} (M : Matrix (Fin k) (Fin n) ℂ) (a : Fin m → Bool) (j : Fin n),
      ((Real.sqrt (2 ^ m) : ℝ) : ℂ) * (walshSigned σ * padRows m k * M) a j =
        ∑ c, sgnPar a c * ∑ i : Fin k, if binCode m i = c then sgnB (σ c) * M i j else 0 := by
    intro n M a j
    have hsq : ((Real.sqrt (2 ^ m) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    simp only [Matrix.mul_apply, walshSigned, padRows, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : binCode m i = c
    · simp only [h, ite_true, sgnPar, sgnB]
      field_simp
    · simp [h]
  rcases o with ⟨a, j⟩ | ⟨a, l⟩
  · exact key _ a j
  · exact key _ a l

/-- **The program computes the transformed arrays** `√k' W A` and `√k' W B`. -/
theorem walshProg_eval (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ m) (σ : (Fin m → Bool) → Bool)
    (x : In k s → ℂ) : (walshProg k s m σ).eval x = walshOut σ x := by
  funext o
  obtain ⟨-, h⟩ := walshRun_spec (s := s) hk1 hk σ
  obtain ⟨hd, hs⟩ := h (outCol o).1 (outCol o).2
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
  rw [hu] at hd
  have hd' : Den _ u _ := hd
  simp only [LinProg.eval, walshProg, results_eq, hu, Option.getD_some]
  rw [hd'.2 x, walshOut_eq_Wv]

/-- **The program is well formed** (`LinProg.WF`): every instruction reads only inputs and earlier
results, and every output is an operand (the padded zeros never reach an output,
since row `0` is present when `1 ≤ k`). -/
theorem walshProg_WF (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ m) (σ : (Fin m → Bool) → Bool) :
    (walshProg k s m σ).WF := by
  obtain ⟨e, h⟩ := walshRun_spec (s := s) hk1 hk σ
  refine ⟨e.1, fun o => ?_⟩
  obtain ⟨hd, hs⟩ := h (outCol o).1 (outCol o).2
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
  rw [hu] at hd
  have hd' : Den _ u _ := hd
  simp only [walshProg, hu, Option.getD_some]
  exact hd'.1

/-- **The count** `m · k' · (k+s)` of additions and subtractions. -/
theorem walshProg_addCount_le (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ m) (σ : (Fin m → Bool) → Bool) :
    (walshProg k s m σ).addCount ≤ m * 2 ^ m * (k + s) := by
  obtain ⟨⟨-, T, hT, hc⟩, -⟩ := walshRun_spec (s := s) hk1 hk σ
  have : (walshProg k s m σ).addCount = cnt (walshRun k s m σ).1 := rfl
  rw [this, hT, List.nil_append]
  exact hc

end Program

/-! ### The bounds in the form of Theorem F.1 -/

section Bounds

theorem clog_le_log_add_one (k : ℕ) : Nat.clog 2 k ≤ Nat.log 2 k + 1 :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) k).le

/-- `k' = 2^{⌈log₂ k⌉} ≤ 2k` ("`O(k)` random signs"). -/
theorem two_pow_clog_le {k : ℕ} (hk : 1 ≤ k) : 2 ^ Nat.clog 2 k ≤ 2 * k := by
  rcases Nat.lt_or_ge 1 k with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have h2 := Nat.clog_pos (b := 2) (by norm_num) h
    have : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h2).symm
    omega
  · have : k = 1 := by omega
    subst this
    simp

/-- `⌈log₂ k⌉ ≤ 2 log₂(k+1)` for `k ≥ 1`. -/
theorem clog_le_two_logb {k : ℕ} (hk : 1 ≤ k) :
    (Nat.clog 2 k : ℝ) ≤ 2 * Real.logb 2 ((k : ℝ) + 1) := by
  have h1 : ((2 ^ Nat.clog 2 k : ℕ) : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
    have := two_pow_clog_le hk
    have h' : ((2 ^ Nat.clog 2 k : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast this
    nlinarith
  have h2 : Real.logb 2 (((2 ^ Nat.clog 2 k : ℕ) : ℝ)) ≤ Real.logb 2 (((k : ℝ) + 1) ^ 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
  rw [Nat.cast_pow, Real.logb_pow, Real.logb_pow, Nat.cast_ofNat,
    Real.logb_self_eq_one (by norm_num)] at h2
  linarith

/-- The count in the form `addCount ≤ 2k(k+s)(⌊log₂ k⌋ + 1)` of the count bound, for
`m = ⌈log₂ k⌉`. -/
theorem walshProg_addCount_le_log {k s : ℕ} (hk : 1 ≤ k)
    (σ : (Fin (Nat.clog 2 k) → Bool) → Bool) :
    (walshProg k s (Nat.clog 2 k) σ).addCount ≤ 2 * k * (k + s) * (Nat.log 2 k + 1) := by
  refine (walshProg_addCount_le hk (Nat.le_pow_clog (by norm_num) k) σ).trans ?_
  have h1 := clog_le_log_add_one k
  have h2 := two_pow_clog_le hk
  calc Nat.clog 2 k * 2 ^ Nat.clog 2 k * (k + s)
      ≤ (Nat.log 2 k + 1) * (2 * k) * (k + s) := by gcongr
    _ = 2 * k * (k + s) * (Nat.log 2 k + 1) := by ring

/-- The count, `O(k(k+s)log(k+1))`, in the real form of Theorem F.1 with the
constant `4`, for `m = ⌈log₂ k⌉`. -/
theorem walshProg_addCount_le_logb {k s : ℕ} (hk : 1 ≤ k)
    (σ : (Fin (Nat.clog 2 k) → Bool) → Bool) :
    ((walshProg k s (Nat.clog 2 k) σ).addCount : ℝ) ≤
      4 * k * (k + s) * Real.logb 2 (k + 1) := by
  have h0 := walshProg_addCount_le (s := s) hk (Nat.le_pow_clog (by norm_num) k) σ
  have h0' : ((walshProg k s (Nat.clog 2 k) σ).addCount : ℝ) ≤
      (Nat.clog 2 k : ℝ) * ((2 ^ Nat.clog 2 k : ℕ) : ℝ) * ((k : ℝ) + s) := by
    exact_mod_cast h0
  have h1 := clog_le_two_logb hk
  have h2 : ((2 ^ Nat.clog 2 k : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast two_pow_clog_le hk
  have hks : (0 : ℝ) ≤ (k : ℝ) + s := by positivity
  have hc : (0 : ℝ) ≤ (Nat.clog 2 k : ℝ) := by positivity
  have hp : (0 : ℝ) ≤ ((2 ^ Nat.clog 2 k : ℕ) : ℝ) := by positivity
  have hl : 0 ≤ Real.logb 2 ((k : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg k))
  calc ((walshProg k s (Nat.clog 2 k) σ).addCount : ℝ)
      ≤ (Nat.clog 2 k : ℝ) * ((2 ^ Nat.clog 2 k : ℕ) : ℝ) * ((k : ℝ) + s) := h0'
    _ ≤ (2 * Real.logb 2 ((k : ℝ) + 1)) * (2 * (k : ℝ)) * ((k : ℝ) + s) := by gcongr
    _ = 4 * k * (k + s) * Real.logb 2 (k + 1) := by ring

/-- **The program clause of the preprocessing conjunct** (Theorem F.1), in the
root's exact form for every constant `Kpre ≥ 4`: for every sign vector there is a well-formed
straight-line program with at most `Kpre k (k+s) log₂(k+1)` additions and subtractions computing
`√k' W A` and `√k' W B` from the entries of `A` and `B`. -/
theorem walsh_linProg {Kpre : ℝ} (hK : 4 ≤ Kpre) {k : ℕ} (s : ℕ) (hk : 1 ≤ k)
    (σ : (Fin (Nat.clog 2 k) → Bool) → Bool) :
    ∃ p : LinProg ((Fin k × Fin k) ⊕ (Fin k × Fin s))
        (((Fin (Nat.clog 2 k) → Bool) × Fin k) ⊕ ((Fin (Nat.clog 2 k) → Bool) × Fin s)),
      p.WF ∧ (p.addCount : ℝ) ≤ Kpre * k * (k + s) * Real.logb 2 (k + 1) ∧
        ∀ x, p.eval x = walshOut σ x := by
  have hm := Nat.le_pow_clog (b := 2) (by norm_num) k
  refine ⟨walshProg k s (Nat.clog 2 k) σ, walshProg_WF hk hm σ, ?_,
    walshProg_eval hk hm σ⟩
  have hl : 0 ≤ Real.logb 2 ((k : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hks : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + s) * Real.logb 2 ((k : ℝ) + 1) := by positivity
  calc ((walshProg k s (Nat.clog 2 k) σ).addCount : ℝ)
      ≤ 4 * k * (k + s) * Real.logb 2 (k + 1) := walshProg_addCount_le_logb hk σ
    _ = 4 * ((k : ℝ) * ((k : ℝ) + s) * Real.logb 2 ((k : ℝ) + 1)) := by ring
    _ ≤ Kpre * ((k : ℝ) * ((k : ℝ) + s) * Real.logb 2 ((k : ℝ) + 1)) := by gcongr
    _ = Kpre * k * (k + s) * Real.logb 2 (k + 1) := by ring

/-- **The preprocessing conjunct of `labelled_columns`** ("`O(k)` random signs and
`O(k(k+s)log(k+1))` additions and subtractions"; the fast Walsh transform), in the
root's exact form for every constant `Kpre ≥ 4`. -/
theorem walsh_preprocessing_of_le {Kpre : ℝ} (hK : 4 ≤ Kpre) :
    ∀ (k s : ℕ), 1 ≤ k →
      (2 ^ Nat.clog 2 k ≤ 2 * k) ∧
      ∀ σ : (Fin (Nat.clog 2 k) → Bool) → Bool,
        ∃ p : LinProg ((Fin k × Fin k) ⊕ (Fin k × Fin s))
            (((Fin (Nat.clog 2 k) → Bool) × Fin k) ⊕ ((Fin (Nat.clog 2 k) → Bool) × Fin s)),
          p.WF ∧ (p.addCount : ℝ) ≤ Kpre * k * (k + s) * Real.logb 2 (k + 1) ∧
            ∀ x, p.eval x = walshOut σ x :=
  fun _ s hk => ⟨two_pow_clog_le hk, fun σ => walsh_linProg hK s hk σ⟩

/-- The preprocessing conjunct of `labelled_columns` with its constant `Kpre = 4`, chosen first
and independent of every later binder of the root. -/
theorem walsh_preprocessing :
    ∃ Kpre : ℝ, ∀ (k s : ℕ), 1 ≤ k →
      (2 ^ Nat.clog 2 k ≤ 2 * k) ∧
      ∀ σ : (Fin (Nat.clog 2 k) → Bool) → Bool,
        ∃ p : LinProg ((Fin k × Fin k) ⊕ (Fin k × Fin s))
            (((Fin (Nat.clog 2 k) → Bool) × Fin k) ⊕ ((Fin (Nat.clog 2 k) → Bool) × Fin s)),
          p.WF ∧ (p.addCount : ℝ) ≤ Kpre * k * (k + s) * Real.logb 2 (k + 1) ∧
            ∀ x, p.eval x = walshOut σ x :=
  ⟨4, walsh_preprocessing_of_le le_rfl⟩

end Bounds

end Walsh

end Sec6

end LinearQuerySynthesis
