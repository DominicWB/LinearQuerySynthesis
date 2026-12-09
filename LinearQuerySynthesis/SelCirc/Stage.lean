/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.SelCirc.Step

/-!
# The stage program computes the evaluator's rows and permutation

Composing the `s` steps (`step`):

* `used_all`: before step `j ≤ s` the used bits are those of `selRows j`;
* **`chosen_rows`**: the index variables of the `s` steps, read as scan positions, list exactly
  the rows of `selRows s`, in order;
* **`dest_spec`**: the destination variable of every row `r` holds the position of `row r` in the
  stage order `permRows`: the unselected rows in scan order, then the selected rows in selection
  order (for the scan order `allRows k s` of `Fin k ⊕ Fin s` this is `Exec.permList`, the list of
  the evaluator's permutation `permOfList`).
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace SelC

open SLC SLC.WExp Exec Matrix

/-! ### Lists -/

/-- The rows in the order of the stage: the unselected rows in scan order, then the selected
rows. -/
def permRows {α : Type*} [DecidableEq α] (rows I : List α) : List α :=
  rows.filter (fun x => !(I.contains x)) ++ I

/-- The position of a row in a filtered list is the number of earlier rows that pass. -/
theorem filter_getD_count {α : Type*} (p : α → Bool) (d : α) : ∀ (l : List α) (r : ℕ),
    r < l.length → p (l.getD r d) = true →
    (∑ r' ∈ Finset.range r, (if p (l.getD r' d) = true then 1 else 0 : ℕ)) < (l.filter p).length ∧
      (l.filter p).getD (∑ r' ∈ Finset.range r, (if p (l.getD r' d) = true then 1 else 0 : ℕ)) d =
        l.getD r d
  | [], r, hr, _ => absurd hr (by simp)
  | x :: xs, 0, _, hp => by
    simp only [List.getD_cons_zero] at hp ⊢
    simp [hp]
  | x :: xs, r + 1, hr, hp => by
    simp only [List.getD_cons_succ] at hp ⊢
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    obtain ⟨ih1, ih2⟩ := filter_getD_count p d xs r (by simp at hr; omega) hp
    by_cases hx : p x = true
    · rw [List.filter_cons, ite_eq_left hx, ite_eq_left hx, List.length_cons,
        List.getD_cons_succ]
      exact ⟨by omega, ih2⟩
    · rw [List.filter_cons, ite_eq_right hx, ite_eq_right hx, add_zero]
      exact ⟨ih1, ih2⟩

theorem length_filter_notin {α : Type*} [DecidableEq α] {rows I : List α} (hr : rows.Nodup)
    (hI : I.Nodup) (hsub : ∀ i ∈ I, i ∈ rows) :
    (rows.filter (fun x => !(I.contains x))).length = rows.length - I.length := by
  have h := List.length_eq_length_filter_add (l := rows) (fun x => I.contains x)
  have h2 : (rows.filter (fun x => I.contains x)).length = I.length := by
    have e : (rows.filter (fun x => I.contains x)).toFinset = I.toFinset := by
      ext i
      simp only [List.mem_toFinset, List.mem_filter, List.contains_iff_mem]
      exact ⟨fun h => h.2, fun h => ⟨hsub i h, h⟩⟩
    have := congrArg Finset.card e
    rwa [List.toFinset_card_of_nodup (hr.filter _), List.toFinset_card_of_nodup hI] at this
  rw [h2] at h
  omega

namespace Par

variable {P : Par} {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {X : Matrix ρ (Fin P.s) QC}
  {rows : List ρ} {dflt : ρ} {x : ℕ → ℤ}

omit [DecidableEq ρ] in
theorem hK_of (hv : P.Valid X rows) : 1 ≤ P.K := by
  rw [hv.hK]; exact (selDbl_facts (by have := hv.h128; have := hv.hs1; omega)).1

/-- **The used bits before every step** are those of the evaluator's rows. -/
theorem used_all (hv : P.Valid X rows) (hx : P.FrameIn X rows dflt x) :
    ∀ j ≤ P.s, ∀ r < P.n, P.V x (P.uIn j r) =
      if rows.getD r dflt ∈ selRows X rows dflt P.n j then 1 else 0 := by
  intro j hj
  induction j with
  | zero =>
    intro r hr
    rw [P.V_u0 x (hK_of hv) hr]
    simp [selRows]
  | succ j ih =>
    obtain ⟨_, _, _, _, _, h, -⟩ := P.step hv hx (by omega) (ih (by omega))
    exact h

/-- The scan position written by step `j`. -/
def pos (P : Par) (x : ℕ → ℤ) (j : ℕ) : ℕ := (P.V x (P.idxI j)).toNat

/-- **Step `j` marks the position of the row it selects.** -/
theorem pos_spec (hv : P.Valid X rows) (hx : P.FrameIn X rows dflt x) {j : ℕ} (hj : j < P.s) :
    P.pos x j < P.n ∧ rows.getD (P.pos x j) dflt = selStep X rows dflt P.n (selRows X rows dflt P.n j) ∧
      P.V x (P.idxI j) = P.pos x j ∧ ∀ r < P.n, P.V x (P.hI j r) = if r = P.pos x j then 1 else 0 := by
  obtain ⟨r0, hr0, h1, h2, h3, -, -⟩ := P.step hv hx hj (used_all hv hx j hj.le)
  have hp : P.pos x j = r0 := by rw [pos, h2]; simp
  rw [hp]
  exact ⟨hr0, h1, h2, h3⟩

/-- **The circuit chooses the evaluator's rows, in order**: the scan positions written by the
`s` steps list `selRows s`. -/
theorem chosen_rows (hv : P.Valid X rows) (hx : P.FrameIn X rows dflt x) :
    (List.range P.s).map (fun j => rows.getD (P.pos x j) dflt) = selRows X rows dflt P.n P.s := by
  have : ∀ m ≤ P.s, (List.range m).map (fun j => rows.getD (P.pos x j) dflt) =
      selRows X rows dflt P.n m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, ih (by omega), List.map_singleton,
        (pos_spec hv hx (j := m) (by omega)).2.1]
      rfl
  exact this P.s le_rfl

/-- **The destinations**: the destination variable of row `r` holds the position of `row r` in
the stage order `permRows rows (selRows s)`. -/
theorem dest_spec (hv : P.Valid X rows) (hx : P.FrameIn X rows dflt x) {r : ℕ} (hr : r < P.n) :
    0 ≤ P.V x (P.dI r) ∧ (P.V x (P.dI r)).toNat < P.n ∧
      (permRows rows (selRows X rows dflt P.n P.s)).getD (P.V x (P.dI r)).toNat dflt =
        rows.getD r dflt := by
  have hK := hK_of hv
  have hu := used_all hv hx P.s le_rfl
  have hch := chosen_rows hv hx
  set I := selRows X rows dflt P.n P.s with hI
  have hspec := selRows_spec hv.hX hv.hs1 (by rw [hv.hcard]; exact hv.h128) hv.hall dflt P.s le_rfl
  rw [hv.hcard] at hspec
  obtain ⟨hInd, hIlen, -⟩ := hspec
  rw [← hI] at hInd hIlen
  have hsub : ∀ i ∈ I, i ∈ rows := fun i _ => hv.hall i
  have hflen := length_filter_notin hv.hnd hInd hsub
  rw [hv.hrl, hIlen] at hflen
  -- the value of the destination
  have hval : P.V x (P.dI r) = P.V x (P.uIn P.s r) * (((P.n - P.s : ℕ) : ℤ) +
      ∑ j ∈ Finset.range P.s, (j : ℤ) * P.V x (P.hI j r)) +
      (1 - P.V x (P.uIn P.s r)) * ∑ r' ∈ Finset.range r, (1 - P.V x (P.uIn P.s r')) := by
    rw [P.V_d x hK hr]
    simp only [dE, eval, eval_sumE, List.map_map, Function.comp_def]
    rw [listSum_range, listSum_range]
  by_cases hin : rows.getD r dflt ∈ I
  · -- a selected row: its selection rank
    obtain ⟨t, ht, hti⟩ := List.getElem_of_mem hin
    rw [hIlen] at ht
    have hgt : I.getD t dflt = rows.getD (P.pos x t) dflt := by
      rw [← hch, List.getD_eq_getElem _ _ (by simp; omega)]
      simp
    have hpt : P.pos x t = r := by
      have h1 := (pos_spec hv hx ht).1
      rw [← List.getD_eq_getElem _ dflt, hgt] at hti
      exact (getD_inj hv.hnd dflt (by rw [hv.hrl]; exact h1) (by rw [hv.hrl]; exact hr)).1 hti
    have hsum : ∑ j ∈ Finset.range P.s, (j : ℤ) * P.V x (P.hI j r) = t := by
      rw [Finset.sum_eq_single t]
      · rw [(pos_spec hv hx ht).2.2.2 r hr, ite_eq_left hpt.symm, mul_one]
      · intro j hj hjt
        have hj' := Finset.mem_range.1 hj
        rw [(pos_spec hv hx hj').2.2.2 r hr]
        have : r ≠ P.pos x j := by
          intro h
          apply hjt
          have e1 : I.getD j dflt = rows.getD (P.pos x j) dflt := by
            rw [← hch, List.getD_eq_getElem _ _ (by simp; omega)]
            simp
          have e2 : I.getD j dflt = I.getD t dflt := by rw [e1, hgt, hpt, ← h]
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e2
          exact (hInd.getElem_inj_iff).1 e2
        rw [ite_eq_right this, mul_zero]
      · intro h; exact absurd (Finset.mem_range.2 ht) h
    rw [hval, hu r hr, ite_eq_left hin, hsum]
    simp only [sub_self, zero_mul, add_zero, one_mul]
    refine ⟨by positivity, ?_, ?_⟩
    · have : ((P.n - P.s : ℕ) : ℤ) + t = ((P.n - P.s + t : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
      have := hv.h128
      omega
    · have : ((P.n - P.s : ℕ) : ℤ) + t = ((P.n - P.s + t : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast, permRows, List.getD_append_right _ _ _ _ (by omega), hflen,
        show P.n - P.s + t - (P.n - P.s) = t by omega, hgt, hpt]
  · -- an unselected row: its rank among the unselected rows
    have hcnt : ∑ r' ∈ Finset.range r, (1 - P.V x (P.uIn P.s r')) =
        ((∑ r' ∈ Finset.range r, (if (fun y => !(I.contains y)) (rows.getD r' dflt) = true
          then 1 else 0 : ℕ) : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun r' hr' => ?_
      rw [hu r' (by simp at hr'; omega)]
      by_cases h : rows.getD r' dflt ∈ I
      · have : I.contains (rows.getD r' dflt) = true := List.contains_iff_mem.2 h
        rw [ite_eq_left h, this]
        simp
      · have : I.contains (rows.getD r' dflt) = false := by
          cases hc : I.contains (rows.getD r' dflt)
          · rfl
          · exact absurd (List.contains_iff_mem.1 hc) h
        rw [ite_eq_right h, this]
        simp
    have hp : (fun y => !(I.contains y)) (rows.getD r dflt) = true := by
      have : I.contains (rows.getD r dflt) = false := by
        cases hc : I.contains (rows.getD r dflt)
        · rfl
        · exact absurd (List.contains_iff_mem.1 hc) hin
      show (!(I.contains (rows.getD r dflt))) = true
      rw [this]
      rfl
    obtain ⟨hc1, hc2⟩ := filter_getD_count (fun y => !(I.contains y)) dflt rows r
      (by rw [hv.hrl]; exact hr) hp
    rw [hval, hu r hr, ite_eq_right hin, hcnt]
    simp only [zero_mul, zero_add, sub_zero, one_mul]
    rw [Int.toNat_natCast]
    refine ⟨by positivity, by omega, ?_⟩
    rw [permRows, List.getD_append _ _ _ _ hc1]
    exact hc2

/-- **Every value of the stage program is at most `G + D_X`.** -/
theorem all_bounded (hv : P.Valid X rows) (hx : P.FrameIn X rows dflt x) :
    ∀ u < P.nIn + P.total, |P.V x u| ≤ (P.G + P.DX : ℕ) := by
  have hK := hK_of hv
  intro u hu
  by_cases hin : u < P.nIn
  · -- an input
    rw [P.V_in x hin]
    have hs : 0 < P.s := hv.hs1
    have hd := dec_lt (N := P.n) (s := P.s) (e := u) (by unfold Par.nIn at hin; exact hin)
    have he := mI_dec (s := P.s) (e := u) hs
    have := P.frame_bound hv.hX hx hd.1 ⟨u / 2 % P.s, hd.2.1⟩ hd.2.2
    simp only [Par.xI, he] at this
    refine this.trans ?_
    push_cast; linarith
  · obtain ⟨v, rfl⟩ : ∃ v, u = P.nIn + v := ⟨u - P.nIn, by omega⟩
    have hv' : v < P.total := by omega
    have hG1 : 1 ≤ P.G := by unfold Par.G; omega
    by_cases h1 : v < P.n
    · -- an initial used bit
      have := P.V_u0 x hK h1
      rw [show P.nIn + v = P.uIn 0 v by unfold Par.uIn; simp, this]
      simp only [abs_zero]
      positivity
    by_cases h2 : v < P.n + P.s * P.SZ
    · -- a step
      have hSZ := P.SZ_pos
      have hdm := Nat.div_add_mod (v - P.n) P.SZ
      set j := (v - P.n) / P.SZ with hjdef
      set o := (v - P.n) % P.SZ
      have hj : j < P.s := by rw [hjdef, Nat.div_lt_iff_lt_mul hSZ]; omega
      have ho : o < P.SZ := Nat.mod_lt _ hSZ
      have e : P.nIn + v = P.sb j + o := by
        have : P.SZ * j = j * P.SZ := by ring
        unfold Par.sb; omega
      obtain ⟨_, _, _, _, _, _, hb⟩ := P.step hv hx hj (used_all hv hx j hj.le)
      rw [e]
      refine (hb o ho).trans ?_
      push_cast; linarith
    · -- a destination
      have hr : v - (P.n + P.s * P.SZ) < P.n := by unfold Par.total at hv'; omega
      obtain ⟨h0, hlt, -⟩ := dest_spec hv hx hr
      rw [show P.nIn + v = P.dI (v - (P.n + P.s * P.SZ)) by unfold Par.dI; omega]
      rw [abs_of_nonneg h0]
      have : P.V x (P.dI (v - (P.n + P.s * P.SZ))) < P.n := by omega
      have hGn : P.n ≤ P.G := by unfold Par.G; omega
      push_cast; omega

end Par

end SelC

end LinearQuerySynthesis
