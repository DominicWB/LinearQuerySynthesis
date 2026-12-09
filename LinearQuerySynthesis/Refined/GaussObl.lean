/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.Gauss
import Mathlib.Algebra.CharP.Two

set_option autoImplicit false

/-!
# The column sweep in oblivious form

The decoder circuit performs the column step `Gauss.rstep` without branching. With
`r = |piv|` the next pivot row and `Cand x = [r ≤ x ∧ M x c ≠ 0]` the candidate rows:

* the first candidate `fst x`, the flag `fnd` that some row is a candidate;
* the pivot row `PR y = ∑_x [fst x] M x y`, the row `RR y = ∑_x [x = r] M x y`, the normalised pivot
  row `NR y = PR y · iv(PR c)`;
* the source rows `SRC x y = [fst x] RR y + [¬ fst x] M x y` and the eliminated rows
  `E x y = SRC x y + SRC x c · NR y`;
* **`new_eq`**: the new matrix is `fnd ? ([x = r] NR + [x ≠ r] E) : M` (characteristic `2`, `iv`
  inverting nonzero elements), and `piv_step`: the pivot list grows by `c` exactly when `fnd`.

`stc A c` is the state after the first `c` columns; `mem_rref_piv`: a column is a pivot column of
`rref A` exactly when its step finds a candidate.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GaussO

open Gauss Finset

variable {F : Type*} [Field F] [DecidableEq F] {p q : ℕ}

/-- `find?` on `finRange` returns the first element satisfying the predicate. -/
theorem find_finRange_some (P : Fin p → Bool) (i : Fin p) (hi : P i = true)
    (hb : ∀ x : Fin p, x < i → P x = false) : (List.finRange p).find? P = some i := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨hi, i.val, by simp, by rw [List.getElem_finRange]; rfl, fun j hj => ?_⟩
  have hjp : j < p := lt_trans hj i.2
  have := hb ⟨j, hjp⟩ (Fin.mk_lt_mk.2 hj)
  rw [List.getElem_finRange]
  simp only [Fin.cast_mk]
  rw [this]; rfl

section Step

variable (st : RState p q F) (c : Fin q)

/-- A candidate pivot row of column `c`. -/
def Cand (x : Fin p) : Prop := st.piv.length ≤ x.val ∧ st.M x c ≠ 0

instance (x : Fin p) : Decidable (Cand st c x) := by unfold Cand; infer_instance

/-- The first candidate. -/
def Fst (x : Fin p) : Prop := Cand st c x ∧ ∀ x' : Fin p, x' < x → ¬ Cand st c x'

instance (x : Fin p) : Decidable (Fst st c x) := by unfold Fst; infer_instance

/-- Some row is a candidate. -/
def Fnd : Prop := ∃ x : Fin p, Cand st c x

instance : Decidable (Fnd st c) := by unfold Fnd; infer_instance

theorem rstep_none (h : ¬ Fnd st c) : rstep st c = st := by
  unfold rstep
  rw [List.find?_eq_none.2]
  intro x _
  have : ¬ Cand st c x := fun hx => h ⟨x, hx⟩
  unfold Cand at this
  simpa using this

omit [DecidableEq F] in
theorem fst_unique {i x : Fin p} (hi : Fst st c i) (hx : Fst st c x) : x = i := by
  rcases lt_trichotomy x i with h | h | h
  · exact absurd hx.1 (hi.2 x h)
  · exact h
  · exact absurd hi.1 (hx.2 i h)

theorem exists_fst (h : Fnd st c) : ∃ i, Fst st c i := by
  classical
  obtain ⟨x, hx⟩ := h
  let S := (univ : Finset (Fin p)).filter (fun x => Cand st c x)
  have hS : S.Nonempty := ⟨x, by simp [S, hx]⟩
  refine ⟨S.min' hS, (mem_filter.1 (S.min'_mem hS)).2, fun x' hx' hc => ?_⟩
  have := S.min'_le x' (by simp [S, hc])
  exact absurd hx' (not_lt.2 this)

theorem rstep_some {i : Fin p} (hi : Fst st c i) :
    ∃ hr : st.piv.length < p, rstep st c =
      { M := (FArr.ofMat (pivotMat st.M ⟨st.piv.length, hr⟩ i c)).get, piv := st.piv ++ [c] } := by
  have hr : st.piv.length < p := lt_of_le_of_lt hi.1.1 i.2
  refine ⟨hr, ?_⟩
  unfold rstep
  rw [find_finRange_some _ i (by simpa [Cand] using hi.1) (fun x hx => by
    have := hi.2 x hx
    unfold Cand at this
    simpa using this)]
  simp only [hr, dite_true]

/-! #### The oblivious quantities -/

/-- The pivot row: the first candidate row (zero if none). -/
def PR (y : Fin q) : F := ∑ x : Fin p, if Fst st c x then st.M x y else 0

/-- The row `r = |piv|` (zero if `r = p`). -/
def RR (st : RState p q F) (y : Fin q) : F := ∑ x : Fin p, if x.val = st.piv.length then st.M x y else 0

variable (iv : F → F)

/-- The normalised pivot row. -/
def NR (y : Fin q) : F := PR st c y * iv (PR st c c)

/-- The source rows of the elimination. -/
def SRC (x : Fin p) (y : Fin q) : F := if Fst st c x then RR st y else st.M x y

/-- The eliminated rows. -/
def E (x : Fin p) (y : Fin q) : F := SRC st c x y + SRC st c x c * NR st c iv y

/-- The new matrix. -/
def New (x : Fin p) (y : Fin q) : F :=
  if Fnd st c then (if x.val = st.piv.length then NR st c iv y else E st c iv x y) else st.M x y

theorem PR_eq {i : Fin p} (hi : Fst st c i) (y : Fin q) : PR st c y = st.M i y := by
  unfold PR
  rw [Finset.sum_eq_single i (fun x _ hx => by
    rw [ite_eq_right]; intro h; exact hx (fst_unique st c hi h)) (by simp)]
  rw [ite_eq_left hi]

omit [DecidableEq F] in
theorem RR_eq (hr : st.piv.length < p) (y : Fin q) : RR st y = st.M ⟨st.piv.length, hr⟩ y := by
  unfold RR
  rw [Finset.sum_eq_single ⟨st.piv.length, hr⟩ (fun x _ hx => by
    rw [ite_eq_right]; intro h; exact hx (Fin.ext h)) (by simp)]
  simp

/-- **The new matrix of the column step.** -/
theorem new_eq [CharP F 2] (hiv : ∀ z : F, z ≠ 0 → iv z = z⁻¹) (x : Fin p) (y : Fin q) :
    (rstep st c).M x y = New st c iv x y := by
  by_cases hf : Fnd st c
  · obtain ⟨i, hi⟩ := exists_fst st c hf
    obtain ⟨hr, hst⟩ := rstep_some st c hi
    rw [hst]
    simp only [FArr.get_ofMat]
    unfold New pivotMat
    rw [ite_eq_left hf]
    have hpv : st.M i c ≠ 0 := hi.1.2
    have hNR : ∀ y, NR st c iv y = st.M i y * (st.M i c)⁻¹ := fun y => by
      unfold NR; rw [PR_eq st c hi, PR_eq st c hi, hiv _ hpv]
    by_cases hx : x = ⟨st.piv.length, hr⟩
    · rw [ite_eq_left hx, ite_eq_left (by rw [hx]), hNR]
    · have hxv : x.val ≠ st.piv.length := fun h => hx (Fin.ext h)
      rw [ite_eq_right hx, ite_eq_right hxv]
      unfold E
      have hS : ∀ y, SRC st c x y = st.M (Equiv.swap i ⟨st.piv.length, hr⟩ x) y := fun y => by
        unfold SRC
        rw [Equiv.swap_apply_def]
        by_cases hxi : x = i
        · rw [ite_eq_left (by rw [hxi]; exact hi), ite_eq_left hxi, RR_eq st hr]
        · rw [ite_eq_right (fun h => hxi (fst_unique st c hi h)), ite_eq_right hxi, ite_eq_right hx]
      rw [hS, hS, hNR, sub_eq_add_neg, CharTwo.neg_eq]
  · rw [rstep_none st c hf]
    unfold New
    rw [ite_eq_right hf]

/-- The pivot list grows by `c` exactly when a candidate exists. -/
theorem piv_step : (rstep st c).piv = if Fnd st c then st.piv ++ [c] else st.piv := by
  by_cases hf : Fnd st c
  · obtain ⟨i, hi⟩ := exists_fst st c hf
    obtain ⟨hr, hst⟩ := rstep_some st c hi
    rw [hst, ite_eq_left hf]
  · rw [rstep_none st c hf, ite_eq_right hf]

theorem len_step_le (hl : st.piv.length ≤ p) : (rstep st c).piv.length ≤ p := by
  rw [piv_step]
  split_ifs with hf
  · obtain ⟨i, hi⟩ := exists_fst st c hf
    simp only [List.length_append, List.length_singleton]
    have := hi.1.1; have := i.2; omega
  · exact hl

end Step

/-! ### The states after the first columns -/

section Prefix

variable (A : Fin p → Fin q → F)

/-- The state after the columns `0, …, c - 1`. -/
def stc (c : ℕ) : RState p q F := ((List.finRange q).take c).foldl rstep ⟨A, []⟩

theorem stc_zero : stc A 0 = ⟨A, []⟩ := rfl

theorem stc_succ {c : ℕ} (hc : c < q) : stc A (c + 1) = rstep (stc A c) ⟨c, hc⟩ := by
  unfold stc
  rw [List.take_add_one, List.foldl_append]
  have : (List.finRange q)[c]? = some ⟨c, hc⟩ := by simp [hc]
  rw [this]
  rfl

theorem stc_q : stc A q = rref A := by
  unfold stc rref
  rw [List.take_of_length_le (by simp)]

theorem stc_len : ∀ c, (stc A c).piv.length ≤ p
  | 0 => by simp [stc_zero]
  | c + 1 => by
    by_cases hc : c < q
    · rw [stc_succ A hc]; exact len_step_le _ _ (stc_len c)
    · unfold stc
      rw [List.take_of_length_le (by simp; omega)]
      have := stc_len q
      unfold stc at this
      rwa [List.take_of_length_le (by simp)] at this

theorem stc_ge {c : ℕ} (hc : q ≤ c) : stc A c = rref A := by
  unfold stc rref
  rw [List.take_of_length_le (by simp; omega)]

/-- The pivots found before column `c` are below `c`. -/
theorem piv_lt : ∀ c, ∀ x ∈ (stc A c).piv, x.val < c
  | 0 => by simp [stc_zero]
  | c + 1 => by
    intro x hx
    by_cases hc : c < q
    · rw [stc_succ A hc, piv_step] at hx
      split_ifs at hx
      · rcases List.mem_append.1 hx with h | h
        · have := piv_lt c x h; omega
        · rw [List.mem_singleton] at h; rw [h]; simp
      · have := piv_lt c x hx; omega
    · exact lt_of_lt_of_le x.2 (by omega)

/-- The pivots added after stage `c` are at least `c`. -/
theorem piv_new : ∀ c', ∀ x ∈ (stc A c').piv, ∀ c ≤ c', x ∉ (stc A c).piv → c ≤ x.val
  | 0 => by simp [stc_zero]
  | c' + 1 => by
    intro x hx c hcc hxc
    by_cases hc : c' < q
    · by_cases hce : c = c' + 1
      · subst hce; exact absurd hx hxc
      have hcc' : c ≤ c' := by omega
      rw [stc_succ A hc, piv_step] at hx
      split_ifs at hx
      · rcases List.mem_append.1 hx with h | h
        · exact piv_new c' x h c hcc' hxc
        · rw [List.mem_singleton] at h; rw [h]; exact hcc'
      · exact piv_new c' x hx c hcc' hxc
    · have e1 : stc A (c' + 1) = stc A c' := by rw [stc_ge A (by omega), stc_ge A (by omega)]
      rw [e1] at hx
      by_cases hce : c = c' + 1
      · subst hce
        rw [e1] at hxc; exact absurd hx hxc
      · exact piv_new c' x hx c (by omega) hxc

/-- **A column is a pivot column of `rref A` exactly when its step finds a candidate.** -/
theorem mem_rref_piv (c : Fin q) : c ∈ (rref A).piv ↔ Fnd (stc A c) c := by
  have hs := stc_succ A c.2
  have hc' : (⟨(c : ℕ), c.2⟩ : Fin q) = c := rfl
  rw [hc'] at hs
  constructor
  · intro hmem
    by_contra hf
    have e : (stc A ((c : ℕ) + 1)).piv = (stc A c).piv := by
      rw [hs, piv_step, ite_eq_right hf]
    have hn : c ∉ (stc A ((c : ℕ) + 1)).piv := by
      rw [e]; intro h; have := piv_lt A c c h; omega
    rw [← stc_q A] at hmem
    have := piv_new A q c hmem ((c : ℕ) + 1) (by omega) hn
    omega
  · intro hf
    have hmem : c ∈ (stc A ((c : ℕ) + 1)).piv := by
      rw [hs, piv_step, ite_eq_left hf]; simp
    -- the pivot list only grows
    have grow : ∀ c' : ℕ, (c : ℕ) + 1 ≤ c' → c ∈ (stc A c').piv := by
      intro c' hc'
      induction c' with
      | zero => omega
      | succ c' ih =>
        rcases Nat.lt_or_ge c' ((c : ℕ) + 1) with h | h
        · have : c' + 1 = (c : ℕ) + 1 := by omega
          rw [this]; exact hmem
        · have hm := ih h
          by_cases hq : c' < q
          · rw [stc_succ A hq, piv_step]
            split_ifs
            · exact List.mem_append_left _ hm
            · exact hm
          · rw [stc_ge A (by omega)]; rwa [stc_ge A (by omega)] at hm
    rw [← stc_q A]
    exact grow q (by omega)

end Prefix

end GaussO

end Refined

end LinearQuerySynthesis
