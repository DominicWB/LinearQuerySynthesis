/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.SelRange

set_option autoImplicit false

/-!
# The positions of the scan are those of `permOfList`

* `acc_map`: the accepted rows of the scan, as indices, are the rows with acceptance bit `1`.
* `take_filter`: the first `s` accepted rows are the rows with selection bit `1`.
* `filter_count_getD`: in a filtered range, the row `u` sits at the number of earlier rows
  that pass.
* **`perm_sum`**: `Σ_u [pos(u) = p] x_u = x_{ix(π(p))}` for the permutation `π = permOfList I` of
  the first `s` accepted rows.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace SelC

open SLC XC Exec Exec.OnePass

/-! ### Lists of indices -/

section Lists

theorem filter_count_getD (Q : ℕ → Bool) {n u : ℕ} (hu : u < n) (hQ : Q u = true) :
    ((List.range u).filter Q).length < ((List.range n).filter Q).length ∧
      ((List.range n).filter Q).getD ((List.range u).filter Q).length 0 = u := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append]
    by_cases h : u = n
    · subst h
      rw [List.filter_singleton, hQ]
      simp only [Bool.cond_true, List.length_append, List.length_singleton]
      refine ⟨by omega, ?_⟩
      rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      rfl
    · obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨by simp only [List.length_append]; omega, ?_⟩
      rw [List.getD_append _ _ _ _ h1]
      exact h2

theorem take_filter (P : ℕ → Bool) (s n : ℕ) :
    ((List.range n).filter P).take s =
      (List.range n).filter (fun v => P v && decide (((List.range v).filter P).length < s)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.filter_append, List.take_append, ih]
    congr 1
    by_cases hP : P n = true
    · by_cases hc : ((List.range n).filter P).length < s
      · have : s - ((List.range n).filter P).length ≠ 0 := by omega
        rw [List.filter_singleton, List.filter_singleton, hP]
        simp only [Bool.true_and, decide_eq_true hc]
        rw [show s - ((List.range n).filter P).length = (s - ((List.range n).filter P).length - 1) + 1
          by omega]
        simp
      · rw [List.filter_singleton, List.filter_singleton, hP]
        simp only [Bool.true_and, decide_eq_false hc]
        rw [show s - ((List.range n).filter P).length = 0 by omega]
        simp
    · rw [List.filter_singleton, List.filter_singleton]
      simp [hP]

end Lists

/-! ### The counts as lengths of filtered ranges -/

section Counts

variable {k s e bs b : ℕ} {V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {vr vi : ℕ → ℕ → ℤ}

theorem CT_len (u : ℕ) : CT k s e bs b V' vr vi u =
    (((List.range u).filter (fun v => decide (accT k s e bs b V' vr vi v = 1))).length : ℤ) := by
  induction u with
  | zero => simp [CT]
  | succ u ih =>
    rw [CT, Finset.sum_range_succ, ← CT, ih, List.range_succ, List.filter_append,
      List.length_append, List.filter_singleton]
    have := accT_01 (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr)
      (vi := vi) u
    rcases (show accT k s e bs b V' vr vi u = 0 ∨ accT k s e bs b V' vr vi u = 1 by omega) with h | h
    · rw [h]; simp
    · rw [h]; simp

theorem ST_len (u : ℕ) : ST k s e bs b V' vr vi u =
    (((List.range u).filter (fun v => decide (selT k s e bs b V' vr vi v = 1))).length : ℤ) := by
  induction u with
  | zero => simp [ST]
  | succ u ih =>
    rw [ST, Finset.sum_range_succ, ← ST, ih, List.range_succ, List.filter_append,
      List.length_append, List.filter_singleton]
    have := selT_01 (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr)
      (vi := vi) u
    rcases (show selT k s e bs b V' vr vi u = 0 ∨ selT k s e bs b V' vr vi u = 1 by omega) with h | h
    · rw [h]; simp
    · rw [h]; simp

theorem selT_iff (u : ℕ) : selT k s e bs b V' vr vi u = 1 ↔
    accT k s e bs b V' vr vi u = 1 ∧ CT k s e bs b V' vr vi u < s := by
  have := accT_01 (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr) (vi := vi) u
  unfold selT ltT
  split_ifs with h
  · constructor
    · intro h1; exact ⟨by linarith, h⟩
    · intro h1; rw [h1.1]; norm_num
  · constructor
    · intro h1; simp at h1
    · intro h1; exact absurd h1.2 h

/-- The selected rows are the first `s` accepted rows. -/
theorem sel_filter (n : ℕ) :
    (List.range n).filter (fun v => decide (selT k s e bs b V' vr vi v = 1)) =
      ((List.range n).filter (fun v => decide (accT k s e bs b V' vr vi v = 1))).take s := by
  rw [take_filter]
  apply List.filter_congr
  intro v _
  have h := selT_iff (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr)
    (vi := vi) v
  rw [CT_len] at h
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  rw [h]
  exact and_congr Iff.rfl (by exact_mod_cast Iff.rfl)

end Counts

/-! ### The accepted and selected rows of the scan -/

section Rows

variable {k s e bs b : ℕ} {V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {vr vi : ℕ → ℕ → ℤ}

theorem ix_injective : Function.Injective (ChildC.ix (k := k) (s := s)) := by
  intro x y h
  cases x with
  | inl i =>
    cases y with
    | inl j => simp only [ChildC.ix, Sum.elim_inl] at h; rw [Fin.ext h]
    | inr j => simp only [ChildC.ix, Sum.elim_inl, Sum.elim_inr] at h; omega
  | inr i =>
    cases y with
    | inl j => simp only [ChildC.ix, Sum.elim_inl, Sum.elim_inr] at h; omega
    | inr j => simp only [ChildC.ix, Sum.elim_inr] at h; rw [Fin.ext (by omega : (i : ℕ) = j)]

/-- **The accepted rows of the scan**, as indices, are the rows with acceptance bit `1`. -/
theorem acc_map (hV : ChildC.VNum (k := k) e V' vr vi) {u : ℕ} (hu : u ≤ k + s) :
    (stAt k s bs b V' u).acc.map ChildC.ix =
      (List.range u).filter (fun v => decide (accT k s e bs b V' vr vi v = 1)) := by
  induction u with
  | zero => simp [stAt, opScan, opInit]
  | succ u ih =>
    have hu' : u < k + s := by omega
    have hiff := opW_le_iff (rnum_stAt (k := k) (s := s) (bs := bs) (b := b) (V' := V') u)
      (ynum_row (bs := bs) hV hu')
    rw [stAt_succ hu', List.range_succ, List.filter_append, ← ih (by omega), List.filter_singleton]
    simp only [opStep]
    by_cases hw : opW (stAt k s bs b V' u).R (qrow (selCopy k s bs V') (ChildC.toIx u hu')) ≤ 1 / 2
    · have hacc : accT k s e bs b V' vr vi u = 1 := by
        unfold accT; rw [ite_eq_left (hiff.1 hw)]
      rw [ite_eq_left hw, List.map_append, hacc]
      simp [ChildC.ix_toIx]
    · have hacc : accT k s e bs b V' vr vi u ≠ 1 := by
        unfold accT; rw [ite_eq_right (fun h => hw (hiff.2 h))]; norm_num
      rw [ite_eq_right hw]
      simp [hacc]

variable (k s bs b V')

/-- **The first `s` accepted rows of the scan.** -/
def selRowsI : List (Fin k ⊕ Fin s) := (stAt k s bs b V' (k + s)).acc.take s

variable {k s bs b V'}

theorem selRows_map (hV : ChildC.VNum (k := k) e V' vr vi) :
    (selRowsI k s bs b V').map ChildC.ix =
      (List.range (k + s)).filter (fun v => decide (selT k s e bs b V' vr vi v = 1)) := by
  rw [selRowsI, List.map_take, acc_map hV le_rfl, sel_filter]

theorem finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem allRows_map : (allRows k s).map ChildC.ix = List.range (k + s) := by
  rw [List.range_add, ← finRange_map_val k, ← finRange_map_val s, List.map_map]
  simp only [allRows, List.map_append, List.map_map]
  rfl

theorem contains_map {I : List (Fin k ⊕ Fin s)} (x : Fin k ⊕ Fin s) :
    I.contains x = (I.map ChildC.ix).contains (ChildC.ix x) := by
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, List.mem_map]
  constructor
  · intro h; exact ⟨x, h, rfl⟩
  · rintro ⟨y, hy, he⟩; rwa [ix_injective he] at hy

/-- **The stage order as indices**: the unselected rows in scan order, then the selected rows. -/
theorem permList_map (hV : ChildC.VNum (k := k) e V' vr vi) :
    (permList (selRowsI k s bs b V')).map ChildC.ix =
      (List.range (k + s)).filter (fun v => !decide (selT k s e bs b V' vr vi v = 1)) ++
        (List.range (k + s)).filter (fun v => decide (selT k s e bs b V' vr vi v = 1)) := by
  rw [permList, List.map_append, selRows_map hV]
  congr 1
  have e1 : (allRows k s).filter (fun x => !((selRowsI k s bs b V').contains x)) =
      (allRows k s).filter ((fun v => !(((selRowsI k s bs b V').map ChildC.ix).contains v)) ∘
        ChildC.ix) := by
    apply List.filter_congr
    intro x _
    simp only [Function.comp, ← contains_map]
  rw [e1, ← List.filter_map, allRows_map, selRows_map hV]
  apply List.filter_congr
  intro v hv
  have hv' := List.mem_range.1 hv
  congr 1
  rw [Bool.eq_iff_iff]
  simp [List.mem_filter, hv']

end Rows

/-! ### The positions and the permuted rows -/

section Positions

variable {k s e bs b : ℕ} {V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {vr vi : ℕ → ℕ → ℤ}

/-- The stage order as indices. -/
def Lp (k s e bs b : ℕ) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (vr vi : ℕ → ℕ → ℤ) :
    List ℕ :=
  (List.range (k + s)).filter (fun v => !decide (selT k s e bs b V' vr vi v = 1)) ++
    (List.range (k + s)).filter (fun v => decide (selT k s e bs b V' vr vi v = 1))

/-- **The position of every row**: row `u` sits at `pos(u)` of the stage order. -/
theorem pos_getD (hV : ChildC.VNum (k := k) e V' vr vi) (hlen : (selRowsI k s bs b V').length = s)
    {u : ℕ} (hu : u < k + s) :
    0 ≤ posT k s e bs b V' vr vi u ∧ (posT k s e bs b V' vr vi u).toNat < k + s ∧
      (Lp k s e bs b V' vr vi).getD (posT k s e bs b V' vr vi u).toNat 0 = u := by
  have hST := ST_len (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr)
    (vi := vi) u
  have hsel := selT_01 (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr)
    (vi := vi) u
  have hlenP : ((List.range (k + s)).filter
      (fun v => decide (selT k s e bs b V' vr vi v = 1))).length = s := by
    rw [← selRows_map hV, List.length_map, hlen]
  unfold Lp
  set P : ℕ → Bool := fun v => decide (selT k s e bs b V' vr vi v = 1) with hPdef
  set NP : ℕ → Bool := fun v => !decide (selT k s e bs b V' vr vi v = 1) with hNPdef
  have hNP : (fun x => !P x) = NP := rfl
  have hsplit := List.length_eq_length_filter_add (l := List.range (k + s)) P
  rw [List.length_range, hlenP, hNP] at hsplit
  have hsplit_u := List.length_eq_length_filter_add (l := List.range u) P
  rw [List.length_range, hNP] at hsplit_u
  have hk : ((List.range (k + s)).filter NP).length = k := by omega
  rcases (show selT k s e bs b V' vr vi u = 0 ∨ selT k s e bs b V' vr vi u = 1 by omega) with h | h
  · -- an unselected row
    have hQ : NP u = true := by simp [hNPdef, h]
    obtain ⟨h1, h2⟩ := filter_count_getD NP hu hQ
    have hpos : posT k s e bs b V' vr vi u = (((List.range u).filter NP).length : ℤ) := by
      rw [posT, h, hST]; push_cast; omega
    rw [hpos, Int.toNat_natCast]
    refine ⟨by positivity, by omega, ?_⟩
    rw [List.getD_append _ _ _ _ h1]
    exact h2
  · -- a selected row
    have hQ : P u = true := by simp [hPdef, h]
    obtain ⟨h1, h2⟩ := filter_count_getD P hu hQ
    have hpos : posT k s e bs b V' vr vi u = ((k + ((List.range u).filter P).length : ℕ) : ℤ) := by
      rw [posT, h, hST]; push_cast; ring
    rw [hpos, Int.toNat_natCast]
    refine ⟨by positivity, by omega, ?_⟩
    rw [List.getD_append_right _ _ _ _ (by omega), hk, Nat.add_sub_cancel_left]
    exact h2

theorem Lp_perm (hV : ChildC.VNum (k := k) e V' vr vi) (hInd : (selRowsI k s bs b V').Nodup) :
    (Lp k s e bs b V' vr vi).Nodup ∧ (Lp k s e bs b V' vr vi).length = k + s ∧
      ∀ v ∈ Lp k s e bs b V' vr vi, v < k + s := by
  have h := permList_props (k := k) hInd
  have he := permList_map (bs := bs) (b := b) (V' := V') hV
  unfold Lp
  rw [← he]
  refine ⟨h.1.map ix_injective, by rw [List.length_map, h.2.2], ?_⟩
  intro v hv
  rw [he] at hv
  simp only [List.mem_append, List.mem_filter, List.mem_range] at hv
  rcases hv with hv | hv <;> exact hv.1

/-- **The permuted rows**: `Σ_u [pos(u) = p] x_u` is the entry of the stage order at `p`. -/
theorem perm_sum (hV : ChildC.VNum (k := k) e V' vr vi) (hInd : (selRowsI k s bs b V').Nodup)
    (hlen : (selRowsI k s bs b V').length = s) {p : ℕ} (hp : p < k + s) (x : ℕ → ℤ) :
    ∑ u ∈ Finset.range (k + s), indV k s e bs b V' vr vi p u * x u =
      x ((Lp k s e bs b V' vr vi).getD p 0) := by
  obtain ⟨hnd, hL, hmem⟩ := Lp_perm (bs := bs) (b := b) hV hInd
  set u0 := (Lp k s e bs b V' vr vi).getD p 0 with hu0
  have hp' : p < (Lp k s e bs b V' vr vi).length := by rw [hL]; exact hp
  have hu0d : u0 < k + s := by
    apply hmem; rw [hu0, List.getD_eq_getElem _ _ hp']; exact List.getElem_mem _
  have key : ∀ u < k + s, (posT k s e bs b V' vr vi u = p ↔ u = u0) := by
    intro u hu
    obtain ⟨h0, h1, h2⟩ := pos_getD (bs := bs) (b := b) hV hlen hu
    have h1' : (posT k s e bs b V' vr vi u).toNat < (Lp k s e bs b V' vr vi).length := by
      rw [hL]; exact h1
    constructor
    · intro hpos
      rw [show (posT k s e bs b V' vr vi u).toNat = p by omega] at h2
      rw [hu0]; exact h2.symm
    · intro hu'
      have e1 : (Lp k s e bs b V' vr vi).getD (posT k s e bs b V' vr vi u).toNat 0 =
          (Lp k s e bs b V' vr vi).getD p 0 := by rw [h2, hu', hu0]
      rw [List.getD_eq_getElem _ _ h1', List.getD_eq_getElem _ _ hp'] at e1
      have := hnd.getElem_inj_iff.1 e1
      omega
  rw [Finset.sum_eq_single u0]
  · rw [indV, ite_eq_left ((key u0 hu0d).2 rfl), one_mul]
  · intro u hu hne
    rw [indV, ite_eq_right (fun h => hne ((key u (Finset.mem_range.1 hu)).1 h)), zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hu0d) h

theorem fs_toIx {p : ℕ} (hp : p < k + s) : ((finSumFinEquiv (ChildC.toIx p hp) : Fin (k + s)) : ℕ) = p := by
  unfold ChildC.toIx
  split_ifs with h
  · simp
  · simp; omega

/-- **The evaluator's permutation as indices**: `ix(π(p))` is entry `p` of the stage order. -/
theorem ix_perm (hV : ChildC.VNum (k := k) e V' vr vi) (hInd : (selRowsI k s bs b V').Nodup)
    {p : ℕ} (hp : p < k + s) :
    ChildC.ix (permOfList (selRowsI k s bs b V') (ChildC.toIx p hp)) =
      (Lp k s e bs b V' vr vi).getD p 0 := by
  have h := permList_props (k := k) hInd
  rw [Lp, ← permList_map (bs := bs) (b := b) (V' := V') hV]
  unfold permOfList
  rw [dite_eq_left h]
  simp only [Equiv.trans_apply, List.Nodup.getEquivOfForallMemList_apply, finCongr_apply]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, h.2.2]; exact hp), List.getElem_map]
  congr 2
  exact Fin.ext (fs_toIx hp)

end Positions

end SelC

end Refined

end LinearQuerySynthesis
