/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Executable row reduction over a field

The decoder of the binary grid finds the first column of a Hankel matrix that depends on the
earlier ones (Appendix H.3, Eq. (H.17)). This file gives an executable reduced row-echelon
reduction with the properties used there.

* `rstep`, `rref`: the column sweep. For each column (left to right) it looks for a nonzero entry
  among the rows not yet used as pivots, swaps it into the next pivot row, normalises it, and
  clears the column in every other row. Each new matrix is stored in an array (`FArr`), so every
  entry is computed once.
* `RInv`: the invariant. Row operations keep the kernel (`ker`); every pivot column has a single
  one, in row `prow piv c` (the number of earlier pivots); a column without a pivot vanishes from
  that row on.
* **`rref_dep`**: if `k` is the first column without a pivot, the columns `0, …, k-1` of `A` are
  independent and column `k` is the combination of them read off the reduced matrix.
-/

open Matrix

namespace LinearQuerySynthesis

namespace Refined

namespace Gauss

variable {F : Type*} [Field F] [DecidableEq F] {p q : ℕ}

/-- A matrix stored as an array of rows. -/
structure FArr (p q : ℕ) (F : Type*) where
  /-- The rows. -/
  data : Array (Array F)

/-- Store a matrix: every entry is evaluated once. -/
def FArr.ofMat (M : Fin p → Fin q → F) : FArr p q F :=
  ⟨Array.ofFn fun i => Array.ofFn fun j => M i j⟩

/-- Read a stored matrix (`0` outside the stored range). -/
def FArr.get (A : FArr p q F) : Fin p → Fin q → F :=
  fun i j => (A.data.getD i.1 #[]).getD j.1 0

omit [DecidableEq F] in
@[simp] theorem FArr.get_ofMat (M : Fin p → Fin q → F) : (FArr.ofMat M).get = M := by
  funext i j
  simp [FArr.get, FArr.ofMat, Array.getD, i.2, j.2]

/-- The state of the sweep: the current matrix and the pivot columns, in order. -/
structure RState (p q : ℕ) (F : Type*) where
  /-- The current matrix. -/
  M : Fin p → Fin q → F
  /-- The pivot columns found so far. -/
  piv : List (Fin q)

/-- The pivot step: swap row `i` into row `r`, normalise the entry in column `c`, and clear
column `c` in every other row. -/
def pivotMat (M : Fin p → Fin q → F) (r i : Fin p) (c : Fin q) : Fin p → Fin q → F :=
  let pv := M i c
  fun x y =>
    if x = r then M i y * pv⁻¹
    else M (Equiv.swap i r x) y - M (Equiv.swap i r x) c * (M i y * pv⁻¹)

/-- Process column `c`. -/
def rstep (st : RState p q F) (c : Fin q) : RState p q F :=
  match (List.finRange p).find? (fun i => decide (st.piv.length ≤ i.val) && decide (st.M i c ≠ 0))
    with
  | none => st
  | some i =>
    if hr : st.piv.length < p then
      { M := (FArr.ofMat (pivotMat st.M ⟨st.piv.length, hr⟩ i c)).get, piv := st.piv ++ [c] }
    else st

/-- The reduced row-echelon sweep over all columns. -/
def rref (A : Fin p → Fin q → F) : RState p q F :=
  (List.finRange q).foldl rstep ⟨A, []⟩

/-- The pivot row of a pivot column: the number of pivot columns before it. -/
def prow (piv : List (Fin q)) (c : Fin q) : ℕ := (piv.filter (fun c' => decide (c' < c))).length

/-- The invariant after sweeping the columns `cs`. -/
structure RInv (A : Fin p → Fin q → F) (cs : List (Fin q)) (st : RState p q F) : Prop where
  ker : ∀ v : Fin q → F, (A : Matrix (Fin p) (Fin q) F) *ᵥ v = 0 ↔
    (st.M : Matrix (Fin p) (Fin q) F) *ᵥ v = 0
  sub : st.piv.Sublist cs
  len : st.piv.length ≤ p
  pivot : ∀ c ∈ st.piv, ∀ i : Fin p, st.M i c = if i.val = prow st.piv c then 1 else 0
  zero : ∀ c ∈ cs, c ∉ st.piv → ∀ i : Fin p, prow st.piv c ≤ i.val → st.M i c = 0

omit [DecidableEq F] in
theorem rinv_nil (A : Fin p → Fin q → F) : RInv A [] (⟨A, []⟩ : RState p q F) where
  ker _ := Iff.rfl
  sub := List.Sublist.slnil
  len := Nat.zero_le _
  pivot c hc := by simp at hc
  zero c hc := by simp at hc

theorem prow_append_of_lt {piv : List (Fin q)} {c c' : Fin q} (h : c < c') :
    prow (piv ++ [c']) c = prow piv c := by
  simp [prow, List.filter_append, not_lt.2 h.le]

theorem prow_self_of_lt {piv : List (Fin q)} {c' : Fin q} (h : ∀ c ∈ piv, c < c') :
    prow (piv ++ [c']) c' = piv.length := by
  simp only [prow, List.filter_append, List.length_append]
  rw [List.filter_eq_self.2 (fun c hc => by simpa using h c hc)]
  simp

theorem prow_lt_length {piv : List (Fin q)} {c : Fin q} (hc : c ∈ piv) :
    prow piv c < piv.length := by
  unfold prow
  apply List.length_filter_lt_length_iff_exists.2
  exact ⟨c, hc, by simp⟩

omit [DecidableEq F] in
/-- The kernel is preserved by the pivot step. -/
theorem ker_pivotMat {M : Fin p → Fin q → F} {r i : Fin p} {c : Fin q} (hpv : M i c ≠ 0)
    (v : Fin q → F) :
    (M : Matrix (Fin p) (Fin q) F) *ᵥ v = 0 ↔
      (pivotMat M r i c : Matrix (Fin p) (Fin q) F) *ᵥ v = 0 := by
  -- the rows of the new product
  have hrow : ∀ x, ((pivotMat M r i c : Matrix (Fin p) (Fin q) F) *ᵥ v) x =
      if x = r then (M *ᵥ v) i * (M i c)⁻¹
      else (M *ᵥ v) (Equiv.swap i r x) - M (Equiv.swap i r x) c * ((M *ᵥ v) i * (M i c)⁻¹) := by
    intro x
    simp only [mulVec, dotProduct, pivotMat]
    split_ifs
    · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by ring
    · rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
  constructor
  · intro h
    funext x
    rw [hrow]
    simp [h]
  · intro h
    have hi : (M *ᵥ v) i = 0 := by
      have := congrFun h r
      rw [hrow, ite_eq_left rfl] at this
      exact (mul_eq_zero.1 this).resolve_right (inv_ne_zero hpv)
    funext y
    by_cases hy : y = i
    · rw [hy]; exact hi
    · have hx : Equiv.swap i r y ≠ r := by
        intro hc
        apply hy
        have := congrArg (Equiv.swap i r) hc
        simpa using this
      have := congrFun h (Equiv.swap i r y)
      rw [hrow, ite_eq_right hx, Equiv.swap_apply_self, hi, zero_mul, mul_zero, sub_zero] at this
      exact this

/-- One column step preserves the invariant. -/
theorem rinv_step {A : Fin p → Fin q → F} {cs : List (Fin q)} {st : RState p q F}
    (hI : RInv A cs st) {c' : Fin q} (hc' : ∀ c ∈ cs, c < c') :
    RInv A (cs ++ [c']) (rstep st c') := by
  have hpivlt : ∀ c ∈ st.piv, c < c' := fun c hc => hc' c (hI.sub.subset hc)
  unfold rstep
  split
  · -- no pivot in column `c'`
    rename_i hnone
    rw [List.find?_eq_none] at hnone
    refine ⟨hI.ker, hI.sub.trans (List.sublist_append_left _ _), hI.len, hI.pivot, ?_⟩
    intro c hc hcp i hi
    rcases List.mem_append.1 hc with hc | hc
    · exact hI.zero c hc hcp i hi
    · rw [List.mem_singleton] at hc
      subst hc
      have := hnone i (List.mem_finRange i)
      have hr : st.piv.length ≤ i.val := by
        have hle : prow st.piv c ≤ st.piv.length := by
          unfold prow; exact List.length_filter_le _ _
        have : prow st.piv c = st.piv.length := by
          unfold prow
          rw [List.filter_eq_self.2 (fun c'' hc'' => by simpa using hpivlt c'' hc'')]
        omega
      simpa [hr] using this
  · rename_i i hi
    have hsome := List.find?_some hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsome
    obtain ⟨hri, hpv⟩ := hsome
    split
    · rename_i hr
      set r : Fin p := ⟨st.piv.length, hr⟩ with hrdef
      have hMnew : ∀ x y, (FArr.ofMat (pivotMat st.M r i c')).get x y =
          if x = r then st.M i y * (st.M i c')⁻¹
          else st.M (Equiv.swap i r x) y - st.M (Equiv.swap i r x) c' *
            (st.M i y * (st.M i c')⁻¹) := by
        intro x y; rw [FArr.get_ofMat]; rfl
      -- rows at or beyond `r` are moved only among themselves by the swap
      have hswap_ge : ∀ x : Fin p, st.piv.length ≤ x.val →
          st.piv.length ≤ (Equiv.swap i r x).val := by
        intro x hx
        rcases eq_or_ne x i with h | h
        · subst h; rw [Equiv.swap_apply_left]
        · rcases eq_or_ne x r with h' | h'
          · subst h'; rw [Equiv.swap_apply_right]; exact hri
          · rw [Equiv.swap_apply_of_ne_of_ne h h']; exact hx
      have hswap_lt : ∀ x : Fin p, x.val < st.piv.length → Equiv.swap i r x = x := by
        intro x hx
        apply Equiv.swap_apply_of_ne_of_ne
        · rintro rfl; omega
        · rintro rfl; simp [hrdef] at hx
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro v
        rw [hI.ker v, FArr.get_ofMat]
        exact ker_pivotMat hpv v
      · exact hI.sub.append (List.Sublist.refl _)
      · simp only [List.length_append, List.length_singleton]; omega
      · intro c hc x
        dsimp only at hc ⊢
        rw [hMnew]
        rcases List.mem_append.1 hc with hc | hc
        · -- an old pivot column
          have hcc' := hpivlt c hc
          rw [prow_append_of_lt hcc']
          have hρ := prow_lt_length hc
          have hold := hI.pivot c hc
          have hic : st.M i c = 0 := by
            rw [hold]; rw [ite_eq_right]; omega
          split_ifs with hxr hxρ hxρ
          · exfalso; subst hxr; simp [hrdef] at hxρ; omega
          · rw [hic, zero_mul]
          · -- `x` is the pivot row of `c`
            have hx' : x.val < st.piv.length := by omega
            rw [hswap_lt x hx', hic, zero_mul, mul_zero, sub_zero, hold, ite_eq_left hxρ]
          · by_cases hxl : x.val < st.piv.length
            · rw [hswap_lt x hxl, hic, zero_mul, mul_zero, sub_zero, hold, ite_eq_right hxρ]
            · have hge := hswap_ge x (by omega)
              rw [hic, zero_mul, mul_zero, sub_zero, hold, ite_eq_right (by omega)]
        · -- the new pivot column
          rw [List.mem_singleton] at hc
          subst hc
          rw [prow_self_of_lt hpivlt]
          split_ifs with hxr hxρ hxρ
          · rw [mul_inv_cancel₀ hpv]
          · exfalso; apply hxρ; subst hxr; rfl
          · exfalso; apply hxr; ext; exact hxρ
          · rw [mul_inv_cancel₀ hpv, mul_one, sub_self]
      · intro c hc hcp x hx
        dsimp only at hcp hx ⊢
        rw [hMnew]
        rcases List.mem_append.1 hc with hc | hc
        · have hcc' := hc' c hc
          rw [prow_append_of_lt hcc'] at hx
          have hcp' : c ∉ st.piv := fun h => hcp (List.mem_append_left _ h)
          have hold := hI.zero c hc hcp'
          have hρle : prow st.piv c ≤ st.piv.length := by
            unfold prow; exact List.length_filter_le _ _
          have hic : st.M i c = 0 := hold i (by omega)
          split_ifs with hxr
          · rw [hic, zero_mul]
          · rw [hic, zero_mul, mul_zero, sub_zero]
            exact hold _ (by
              by_cases hxl : x.val < st.piv.length
              · rw [hswap_lt x hxl]; exact hx
              · have := hswap_ge x (by omega); omega)
        · rw [List.mem_singleton] at hc
          subst hc
          exact absurd (List.mem_append_right _ (List.mem_singleton_self _)) hcp
    · rename_i hr
      exfalso
      exact hr (lt_of_le_of_lt hri i.isLt)

/-- The invariant after a sweep over an increasing list of columns. -/
theorem rinv_foldl (A : Fin p → Fin q → F) :
    ∀ cs : List (Fin q), cs.Pairwise (· < ·) → RInv A cs (cs.foldl rstep ⟨A, []⟩) := by
  intro cs
  induction cs using List.reverseRecOn with
  | nil => intro _; exact rinv_nil A
  | append_singleton cs c ih =>
    intro hcs
    rw [List.pairwise_append] at hcs
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact rinv_step (ih hcs.1) (fun c'' hc'' => hcs.2.2 c'' hc'' c (List.mem_singleton_self _))

theorem rinv_rref (A : Fin p → Fin q → F) : RInv A (List.finRange q) (rref A) :=
  rinv_foldl A _ (List.pairwise_lt_finRange q)

/-- The pivot rows of an initial run of pivot columns: if all columns before `b` are pivot
columns, then `b`'s pivot row is `b`. -/
theorem prow_eq_of_forall_lt {piv : List (Fin q)} (hnd : piv.Nodup) {b : Fin q}
    (hb : ∀ c : Fin q, c < b → c ∈ piv) : prow piv b = b.val := by
  unfold prow
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ hnd)]
  have : (piv.filter (fun c' => decide (c' < b))).toFinset = Finset.Iio b := by
    ext c
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_Iio]
    exact ⟨fun h => h.2, fun h => ⟨hb c h, h⟩⟩
  rw [this, Fin.card_Iio]

/-- Read entry `(b, c)` of a matrix with a row index given as a natural number. -/
def getRow (M : Fin p → Fin q → F) (b : ℕ) (c : Fin q) : F := if h : b < p then M ⟨b, h⟩ c else 0

/-- **The first dependent column.** Let `k` be a column of the reduced matrix without a pivot,
such that every earlier column has one. Then the columns `0, …, k-1` of `A` are independent, and
column `k` of `A` equals `∑_{b<k} R_{b,k} · (column b of A)`. -/
theorem rref_dep (A : Fin p → Fin q → F) (k : Fin q) (hk : k ∉ (rref A).piv)
    (hb : ∀ b : Fin q, b < k → b ∈ (rref A).piv) :
    (∀ v : Fin q → F, (∀ b, k ≤ b → v b = 0) →
        (A : Matrix (Fin p) (Fin q) F) *ᵥ v = 0 → v = 0) ∧
      (A : Matrix (Fin p) (Fin q) F) *ᵥ
        (fun b => if b = k then 1 else if b < k then -getRow (rref A).M b k else 0) = 0 := by
  have hI := rinv_rref A
  have hnd : (rref A).piv.Nodup := hI.sub.nodup (List.nodup_finRange q)
  -- columns before `k` are unit vectors
  have hcol : ∀ b : Fin q, b < k → ∀ i : Fin p,
      (rref A).M i b = if i.val = b.val then 1 else 0 := by
    intro b hbk i
    rw [hI.pivot b (hb b hbk) i, prow_eq_of_forall_lt hnd (fun c hc => hb c (lt_trans hc hbk))]
  -- column `k` vanishes from row `k` on
  have hzk : ∀ i : Fin p, k.val ≤ i.val → (rref A).M i k = 0 := by
    intro i hi
    exact hI.zero k (List.mem_finRange k) hk i (by
      rw [prow_eq_of_forall_lt hnd hb]; exact hi)
  constructor
  · intro v hv hAv
    have hRv := (hI.ker v).1 hAv
    funext b
    by_cases hbk : k ≤ b
    · exact hv b hbk
    · push Not at hbk
      have hbp : b.val < p := by
        have hlen : prow (rref A).piv b < (rref A).piv.length := prow_lt_length (hb b hbk)
        rw [prow_eq_of_forall_lt hnd (fun c hc => hb c (lt_trans hc hbk))] at hlen
        exact lt_of_lt_of_le hlen hI.len
      have := congrFun hRv ⟨b.val, hbp⟩
      simp only [mulVec, dotProduct, Pi.zero_apply] at this
      rw [Finset.sum_eq_single b] at this
      · rw [hcol b hbk ⟨b.val, hbp⟩, ite_eq_left rfl, one_mul] at this
        exact this
      · intro c _ hcb
        by_cases hck : c < k
        · rw [hcol c hck ⟨b.val, hbp⟩, ite_eq_right (fun h => hcb (Fin.ext h.symm)), zero_mul]
        · rw [hv c (not_lt.1 hck), mul_zero]
      · simp
  · rw [hI.ker _]
    funext i
    simp only [mulVec, dotProduct, Pi.zero_apply]
    by_cases hik : i.val < k.val
    · have hiq : i.val < q := lt_trans hik k.isLt
      have hi'k : (⟨i.val, hiq⟩ : Fin q) < k := hik
      have hf : ∀ b : Fin q, (rref A).M i b *
          (if b = k then 1 else if b < k then -getRow (rref A).M b k else 0) =
          (if b = k then (rref A).M i k else 0) +
            (if b = ⟨i.val, hiq⟩ then -(rref A).M i k else 0) := by
        intro b
        by_cases hbk : b = k
        · subst hbk
          rw [ite_eq_left rfl, mul_one, ite_eq_left rfl,
            ite_eq_right (fun h => (ne_of_lt hi'k) h.symm), add_zero]
        · by_cases hblt : b < k
          · rw [ite_eq_right hbk, ite_eq_left hblt, hcol b hblt i, ite_eq_right hbk, zero_add]
            by_cases hbi : b = ⟨i.val, hiq⟩
            · subst hbi
              rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, getRow, dite_eq_left i.isLt]
            · rw [ite_eq_right (fun h => hbi (Fin.ext h.symm)), ite_eq_right hbi, zero_mul]
          · have hbi : b ≠ ⟨i.val, hiq⟩ := fun h => hblt (h ▸ hi'k)
            rw [ite_eq_right hbk, ite_eq_right hblt, mul_zero, ite_eq_right hbk, ite_eq_right hbi,
              add_zero]
      rw [Finset.sum_congr rfl fun b _ => hf b, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq']
      simp
    · have hf : ∀ b : Fin q, (rref A).M i b *
          (if b = k then 1 else if b < k then -getRow (rref A).M b k else 0) =
          if b = k then (rref A).M i k else 0 := by
        intro b
        by_cases hbk : b = k
        · subst hbk; rw [ite_eq_left rfl, mul_one, ite_eq_left rfl]
        · by_cases hblt : b < k
          · rw [ite_eq_right hbk, ite_eq_left hblt, hcol b hblt i,
              ite_eq_right (fun h => by rw [Fin.lt_def] at hblt; omega), zero_mul, ite_eq_right hbk]
          · rw [ite_eq_right hbk, ite_eq_right hblt, mul_zero, ite_eq_right hbk]
      rw [Finset.sum_congr rfl fun b _ => hf b, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      exact hzk i (by omega)

end Gauss

end Refined

end LinearQuerySynthesis
