/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.LinX

/-!
# Let-programs in blocks

Let-programs built by concatenation, and *parallel blocks* `List.ofFn f` whose entries read only
variables below the block: their values, ranges, variable bounds and gates.

* `lletsEval_append`, `LLetsIn_append`, `LLetsOK_append`, `lletsCost_append`;
* **`lletsEval_ofFn`**: the variable `t + j` of a parallel block from `t` holds `(f j).eval v`, every
  other variable is unchanged;
* `LLetsIn_ofFn`, `LLetsOK_ofFn`, `lletsCost_ofFn`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace LX

open SLC

theorem WExp.varsLt_mono {t t' : ℕ} (htt : t ≤ t') : ∀ {e : WExp}, e.VarsLt t → e.VarsLt t'
  | .var _, h => by simp only [WExp.VarsLt] at h ⊢; omega
  | .cst _, _ => trivial
  | .add a b, h => ⟨WExp.varsLt_mono htt (e := a) h.1, WExp.varsLt_mono htt (e := b) h.2⟩
  | .sub a b, h => ⟨WExp.varsLt_mono htt (e := a) h.1, WExp.varsLt_mono htt (e := b) h.2⟩
  | .mul a b, h => ⟨WExp.varsLt_mono htt (e := a) h.1, WExp.varsLt_mono htt (e := b) h.2⟩
  | .sar a _, h => WExp.varsLt_mono htt (e := a) h

theorem LE.varsLt_mono {t t' : ℕ} (htt : t ≤ t') {x : LE} (h : x.VarsLt t) : x.VarsLt t' := by
  cases x with
  | e x => exact WExp.varsLt_mono htt (e := x) h
  | sel c i j => simp only [LE.VarsLt] at h ⊢; omega
  | shl i s => simp only [LE.VarsLt] at h ⊢; omega

theorem lletsEval_append : ∀ (xs ys : List LE) (v : ℕ → ℤ) (t : ℕ),
    lletsEval (xs ++ ys) v t = lletsEval ys (lletsEval xs v t) (t + xs.length)
  | [], ys, v, t => by simp [lletsEval]
  | x :: xs, ys, v, t => by
    rw [List.cons_append, lletsEval, lletsEval, lletsEval_append xs ys, List.length_cons,
      show t + 1 + xs.length = t + (xs.length + 1) by omega]

theorem LLetsIn_append (W : ℕ) : ∀ (xs ys : List LE) (v : ℕ → ℤ) (t : ℕ),
    LLetsIn W xs v t → LLetsIn W ys (lletsEval xs v t) (t + xs.length) →
      LLetsIn W (xs ++ ys) v t
  | [], ys, v, t, _, h2 => by simpa [lletsEval] using h2
  | x :: xs, ys, v, t, h1, h2 => by
    rw [List.cons_append]
    refine ⟨h1.1, LLetsIn_append W xs ys _ (t + 1) h1.2 ?_⟩
    rw [lletsEval, List.length_cons] at h2
    rwa [show t + 1 + xs.length = t + (xs.length + 1) by omega]

theorem LLetsOK_append {xs ys : List LE} {t : ℕ} (h1 : LLetsOK xs t)
    (h2 : LLetsOK ys (t + xs.length)) : LLetsOK (xs ++ ys) t := by
  intro j hj
  by_cases h : j < xs.length
  · rw [List.getElem_append_left h]
    exact h1 j h
  · rw [List.getElem_append_right (by omega)]
    have := h2 (j - xs.length) (by simp only [List.length_append] at hj; omega)
    rwa [show t + xs.length + (j - xs.length) = t + j by omega] at this

theorem lletsCost_append (W : ℕ) (xs ys : List LE) :
    lletsCost W (xs ++ ys) = lletsCost W xs + lletsCost W ys := by
  simp [lletsCost, List.map_append, List.sum_append]

/-- **A parallel block**: the variable `t + j` holds `(f j).eval v`, every other variable is
unchanged, when every entry reads only variables below `t`. -/
theorem lletsEval_ofFn : ∀ {n : ℕ} (f : Fin n → LE) (v : ℕ → ℤ) (t : ℕ),
    (∀ j, (f j).VarsLt t) → ∀ u, lletsEval (List.ofFn f) v t u =
      if h : t ≤ u ∧ u < t + n then (f ⟨u - t, by omega⟩).eval v else v u
  | 0, f, v, t, _, u => by
    simp only [List.ofFn_zero, lletsEval]
    rw [dite_eq_right (by omega)]
  | n + 1, f, v, t, hf, u => by
    rw [List.ofFn_succ, lletsEval]
    rw [lletsEval_ofFn (fun j => f j.succ) _ (t + 1)
      (fun j => LE.varsLt_mono (by omega) (hf j.succ)) u]
    by_cases h1 : t + 1 ≤ u ∧ u < t + 1 + n
    · rw [dite_eq_left h1, dite_eq_left (by omega)]
      have e : (⟨u - (t + 1), by omega⟩ : Fin n).succ = ⟨u - t, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [e]
      exact LE.eval_congr (hf _) fun w hw => Function.update_of_ne (by omega) _ _
    · rw [dite_eq_right h1]
      by_cases h2 : u = t
      · subst h2
        rw [Function.update_self, dite_eq_left (by omega)]
        congr 2
        ext
        simp
      · rw [Function.update_of_ne h2, dite_eq_right (by omega)]

theorem lletsEval_ofFn_at {n : ℕ} (f : Fin n → LE) (v : ℕ → ℤ) (t : ℕ)
    (hf : ∀ j, (f j).VarsLt t) (j : Fin n) :
    lletsEval (List.ofFn f) v t (t + j) = (f j).eval v := by
  rw [lletsEval_ofFn f v t hf, dite_eq_left (by omega)]
  congr 2
  ext
  simp

theorem lletsEval_ofFn_lt {n : ℕ} (f : Fin n → LE) (v : ℕ → ℤ) (t : ℕ) {u : ℕ} (hu : u < t) :
    lletsEval (List.ofFn f) v t u = v u :=
  lletsEval_lt _ _ _ hu

theorem LLetsIn_ofFn (W : ℕ) : ∀ {n : ℕ} (f : Fin n → LE) (v : ℕ → ℤ) (t : ℕ),
    (∀ j, (f j).VarsLt t) → (∀ j, (f j).AllIn W v) → LLetsIn W (List.ofFn f) v t
  | 0, _, _, _, _, _ => trivial
  | n + 1, f, v, t, hf, ha => by
    rw [List.ofFn_succ]
    refine ⟨ha 0, LLetsIn_ofFn W (fun j => f j.succ) _ (t + 1)
      (fun j => LE.varsLt_mono (by omega) (hf j.succ)) fun j => ?_⟩
    exact LE.allIn_congr (hf j.succ) (fun u hu => (Function.update_of_ne (by omega) _ _).symm)
      (ha j.succ)

theorem LLetsOK_ofFn {n : ℕ} (f : Fin n → LE) (t : ℕ) (hf : ∀ j, (f j).VarsLt t) :
    LLetsOK (List.ofFn f) t := by
  intro j hj
  rw [List.getElem_ofFn]
  exact LE.varsLt_mono (by omega) (hf _)

theorem lletsCost_ofFn (W : ℕ) {n : ℕ} (f : Fin n → LE) :
    lletsCost W (List.ofFn f) = ∑ j, (f j).cost W := by
  simp [lletsCost, List.map_ofFn, List.sum_ofFn]

theorem lletsCost_ofFn_const (W : ℕ) {n c : ℕ} (f : Fin n → LE) (hc : ∀ j, (f j).cost W = c) :
    lletsCost W (List.ofFn f) = n * c := by
  rw [lletsCost_ofFn]
  simp [hc]

end LX

end Refined

end LinearQuerySynthesis
