/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.OracleSize

/-!
# The terminal words along the path of an address

* `Prm.botM`: the matrix of level `0` along the path of the grid points decoded from the address.
* **`Prm.pathC_term`**: for a tag of level `0`, the counted path at the top level is the terminal
  word `termWordR` of the records of `botM` at the terminal register `r mod c_R(0)`.
* The terminal register: its column index, offset and label word are digits of `r mod c_R(0)`
  (`dec_treg`).
* The records of a column: with the cumulative floors `F_k = ⌊Q ∑_{i<k} m_i⌋` of the masses, the
  label `inl i` has the interval `[F_i, F_{i+1})` and the failure label `[F_d, Q)` (`lens_inl`,
  `lens_inr`, `ivLeft_cum`), and the first word's label is the one whose interval
  contains the offset (`ivLabel_eq`).
-/

open scoped Matrix

namespace LinearQuerySynthesis

namespace TermS

open Exec

/-! ### Interval lengths at a position of the scan -/

section Lens

variable {X : Type*} [DecidableEq X] (Q : ℕ) (m : X → ℚ)

theorem lensAux_getElem : ∀ (xs : List X), xs.Nodup → ∀ (acc : ℚ) (k : ℕ) (hk : k < xs.length),
    lensAux Q m xs acc xs[k] =
      ⌊(Q : ℚ) * (acc + ((xs.take k).map m).sum + m xs[k])⌋₊ -
        ⌊(Q : ℚ) * (acc + ((xs.take k).map m).sum)⌋₊
  | [], _, _, k, hk => absurd hk (by simp)
  | y :: ys, hnd, acc, 0, _ => by simp [lensAux]
  | y :: ys, hnd, acc, k + 1, hk => by
    rw [List.nodup_cons] at hnd
    have hk' : k < ys.length := by simpa using hk
    have hne : ys[k] ≠ y := fun h => hnd.1 (h ▸ List.getElem_mem hk')
    simp only [List.getElem_cons_succ, lensAux, hne, ite_false, List.take_succ_cons,
      List.map_cons, List.sum_cons]
    rw [lensAux_getElem ys hnd.2 (acc + m y) k hk']
    rw [show acc + m y + ((ys.take k).map m).sum = acc + (m y + ((ys.take k).map m).sum) by ring]

end Lens

/-! ### Cumulative masses and floors -/

section Cum

variable {d : ℕ}

/-- The masses extended by zero. -/
def msN (ms : Fin d → ℚ) (i : ℕ) : ℚ := if h : i < d then ms ⟨i, h⟩ else 0

/-- The mass of the first `k` labels. -/
def cumM (ms : Fin d → ℚ) (k : ℕ) : ℚ := ∑ i ∈ Finset.range k, msN ms i

/-- **The cumulative floors** `F_k = ⌊Q ∑_{i<k} m_i⌋`. -/
def cumF (Q : ℕ) (ms : Fin d → ℚ) (k : ℕ) : ℕ := ⌊(Q : ℚ) * cumM ms k⌋₊

theorem cumM_zero (ms : Fin d → ℚ) : cumM ms 0 = 0 := by simp [cumM]

theorem cumF_zero (Q : ℕ) (ms : Fin d → ℚ) : cumF Q ms 0 = 0 := by simp [cumF, cumM_zero]

theorem cumM_d (ms : Fin d → ℚ) : cumM ms d = ∑ i, ms i := by
  rw [cumM, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [msN, i.2]

theorem cumF_mono (Q : ℕ) {ms : Fin d → ℚ} (hm : ∀ i, 0 ≤ ms i) : Monotone (cumF Q ms) := by
  refine monotone_nat_of_le_succ fun k => ?_
  unfold cumF cumM
  apply Nat.floor_le_floor
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg Q)
  rw [Finset.sum_range_succ]
  have : 0 ≤ msN ms k := by unfold msN; split_ifs <;> simp [hm]
  linarith

theorem labels_term : Enum.labels (Fin d ⊕ Unit) = (List.finRange d).map Sum.inl ++ [Sum.inr ()] := by
  rw [labels_sum_unit, labels_fin]

theorem length_labels_term : (Enum.labels (Fin d ⊕ Unit)).length = d + 1 := by
  rw [labels_term]; simp

theorem take_sum (ms : Fin d → ℚ) (c : ℚ) :
    ∀ k ≤ d, (((Enum.labels (Fin d ⊕ Unit)).take k).map (Sum.elim ms fun _ => c)).sum = cumM ms k := by
  intro k
  induction k with
  | zero => intro _; simp [cumM_zero]
  | succ k ih =>
    intro hk
    have hk' : k < (Enum.labels (Fin d ⊕ Unit)).length := by rw [length_labels_term]; omega
    rw [List.take_succ_eq_append_getElem hk', List.map_append, List.sum_append, ih (by omega),
      show cumM ms (k + 1) = cumM ms k + msN ms k from Finset.sum_range_succ _ _]
    congr 1
    have e : (Enum.labels (Fin d ⊕ Unit))[k] = Sum.inl ⟨k, by omega⟩ := by
      simp only [labels_term]
      rw [List.getElem_append_left (by simp; omega)]
      simp
    rw [e]
    simp [msN, show k < d by omega]

theorem getElem_inl {i : ℕ} (hi : i < d) (h : i < (Enum.labels (Fin d ⊕ Unit)).length) :
    (Enum.labels (Fin d ⊕ Unit))[i] = Sum.inl ⟨i, hi⟩ := by
  simp only [labels_term]
  rw [List.getElem_append_left (by simp; omega)]
  simp

theorem getElem_inr (h : d < (Enum.labels (Fin d ⊕ Unit)).length) :
    (Enum.labels (Fin d ⊕ Unit))[d] = Sum.inr () := by
  simp only [labels_term]
  rw [List.getElem_append_right (by simp)]
  simp

/-- **The length of the label `inl i`**: `F_{i+1} - F_i`. -/
theorem lens_inl (Q : ℕ) (ms : Fin d → ℚ) (i : Fin d) :
    lensQ Q (Sum.elim ms fun _ => 1 - ∑ i, ms i) (Enum.labels (Fin d ⊕ Unit)) (Sum.inl i) =
      cumF Q ms (i + 1) - cumF Q ms i := by
  have hk : (i : ℕ) < (Enum.labels (Fin d ⊕ Unit)).length := by rw [length_labels_term]; omega
  have e := lensAux_getElem Q (Sum.elim ms fun _ => 1 - ∑ i, ms i) _ Enum.labels_nodup 0 i hk
  rw [getElem_inl i.2 hk] at e
  rw [lensQ, e, take_sum ms _ i (by omega), zero_add]
  simp only [Sum.elim_inl, cumF, cumM, Finset.sum_range_succ, msN, i.2, dite_eq_left, Fin.eta]

/-- **The length of the failure label**: `Q - F_d`. -/
theorem lens_inr (Q : ℕ) (ms : Fin d → ℚ) :
    lensQ Q (Sum.elim ms fun _ => 1 - ∑ i, ms i) (Enum.labels (Fin d ⊕ Unit)) (Sum.inr ()) =
      Q - cumF Q ms d := by
  have hk : d < (Enum.labels (Fin d ⊕ Unit)).length := by rw [length_labels_term]; omega
  have e := lensAux_getElem Q (Sum.elim ms fun _ => 1 - ∑ i, ms i) _ Enum.labels_nodup 0 d hk
  rw [getElem_inr hk] at e
  rw [lensQ, e, take_sum ms _ d le_rfl, zero_add, cumM_d]
  simp only [Sum.elim_inr, add_sub_cancel, mul_one, Nat.floor_natCast, cumF, cumM_d]

theorem equiv_inl (i : Fin d) :
    ((Enum.equiv (Sum.inl i : Fin d ⊕ Unit) : Fin (Enum.card (Fin d ⊕ Unit))) : ℕ) = i := rfl

theorem equiv_inr : ((Enum.equiv (Sum.inr () : Fin d ⊕ Unit) : Fin (Enum.card (Fin d ⊕ Unit))) : ℕ) = d :=
  rfl

theorem symm_inl {k : ℕ} (h : k < Enum.card (Fin d ⊕ Unit)) (hk : k < d) :
    (Enum.equiv.symm ⟨k, h⟩ : Fin d ⊕ Unit) = Sum.inl ⟨k, hk⟩ := by
  rw [Equiv.symm_apply_eq]; exact Fin.ext rfl

/-- **The left end of position `k ≤ d`** is `F_k`. -/
theorem ivLeft_cum (Q : ℕ) {ms : Fin d → ℚ} (hm : ∀ i, 0 ≤ ms i) {k : ℕ} (hk : k ≤ d)
    (hk' : k < Enum.card (Fin d ⊕ Unit)) :
    ivLeft Enum.equiv (lensQ Q (Sum.elim ms fun _ => 1 - ∑ i, ms i) (Enum.labels (Fin d ⊕ Unit)))
      ⟨k, hk'⟩ = cumF Q ms k := by
  unfold ivLeft
  calc _ = ∑ j : Fin k, (cumF Q ms ((j : ℕ) + 1) - cumF Q ms j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : (j : ℕ) < d := lt_of_lt_of_le j.2 hk
        simp only [Fin.castLE]
        rw [symm_inl _ hj, lens_inl]
    _ = ∑ j ∈ Finset.range k, (cumF Q ms (j + 1) - cumF Q ms j) :=
        Fin.sum_univ_eq_sum_range (fun j => cumF Q ms (j + 1) - cumF Q ms j) k
    _ = cumF Q ms k - cumF Q ms 0 := Finset.sum_range_tsub (cumF_mono Q hm) k
    _ = cumF Q ms k := by rw [cumF_zero, Nat.sub_zero]

/-- The record functions of a label: left end, length, phase residue, code value. -/
def leftOf (Q : ℕ) (ms : Fin d → ℚ) : Fin d ⊕ Unit → ℕ
  | Sum.inl i => cumF Q ms i
  | Sum.inr _ => cumF Q ms d

def lenOf (Q : ℕ) (ms : Fin d → ℚ) : Fin d ⊕ Unit → ℕ
  | Sum.inl i => cumF Q ms (i + 1) - cumF Q ms i
  | Sum.inr _ => Q - cumF Q ms d

def phOf (ph : Fin d → ℕ) : Fin d ⊕ Unit → ℕ
  | Sum.inl i => ph i
  | Sum.inr _ => 0

def codeOf : Fin d ⊕ Unit → ℕ
  | Sum.inl i => 2 * i
  | Sum.inr _ => 1

theorem ampRecs_len (Q : ℕ) (ms : Fin d → ℚ) (ph : Fin d → ℕ) (x : Fin d ⊕ Unit) :
    (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph).len x = lenOf Q ms x := by
  rcases x with i | u
  · exact lens_inl Q ms i
  · exact lens_inr Q ms

theorem ampRecs_ph (Q : ℕ) (ms : Fin d → ℚ) (ph : Fin d → ℕ) (x : Fin d ⊕ Unit) :
    (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph).ph x = phOf ph x := by
  rcases x with i | u <;> rfl

theorem ampRecs_left (Q : ℕ) {ms : Fin d → ℚ} (hm : ∀ i, 0 ≤ ms i) (ph : Fin d → ℕ)
    (x : Fin d ⊕ Unit) :
    ivLeft Enum.equiv (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph).len (Enum.equiv x) =
      leftOf Q ms x := by
  rcases x with i | u
  · exact ivLeft_cum Q hm (k := i) (by omega) _
  · exact ivLeft_cum Q hm (k := d) le_rfl _

theorem ampRecs_sum (Q : ℕ) {ms : Fin d → ℚ} (hm : ∀ i, 0 ≤ ms i) (ph : Fin d → ℕ)
    (hS : cumF Q ms d ≤ Q) : ∑ x, (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph).len x = Q := by
  rw [Fintype.sum_sum_type]
  simp only [ampRecs_len, lenOf, Finset.univ_unique, Finset.sum_singleton]
  rw [Fin.sum_univ_eq_sum_range (fun j => cumF Q ms (j + 1) - cumF Q ms j) d,
    Finset.sum_range_tsub (cumF_mono Q hm) d, cumF_zero, Nat.sub_zero]
  omega

theorem lenOf_le (Q : ℕ) {ms : Fin d → ℚ} (hm : ∀ i, 0 ≤ ms i) (hS : cumF Q ms d ≤ Q)
    (x : Fin d ⊕ Unit) : lenOf Q ms x ≤ Q := by
  rcases x with i | u
  · have := cumF_mono Q hm (show (i : ℕ) + 1 ≤ d by omega)
    show cumF Q ms (i + 1) - cumF Q ms i ≤ Q
    omega
  · show Q - cumF Q ms d ≤ Q
    omega

theorem leftOf_le (Q : ℕ) {ms : Fin d → ℚ} (hm : ∀ i, 0 ≤ ms i) (hS : cumF Q ms d ≤ Q)
    (x : Fin d ⊕ Unit) : leftOf Q ms x ≤ Q := by
  rcases x with i | u
  · exact (cumF_mono Q hm (show (i : ℕ) ≤ d by omega)).trans hS
  · exact hS

/-- **The label of an offset**: the label whose interval `[l_x, l_x + d_x)` contains `t`. -/
theorem ivLabel_eq {X : Type*} [Fintype X] [DecidableEq X] {N Q : ℕ} (e : X ≃ Fin N)
    (dl : X → ℕ) (hd : ∑ x, dl x = Q) (t : Fin Q) (x : X) (h1 : ivLeft e dl (e x) ≤ t)
    (h2 : (t : ℕ) < ivLeft e dl (e x) + dl x) : ivLabel e dl hd t = x := by
  have hlt : (t : ℕ) - ivLeft e dl (e x) < dl (e.symm (e x)) := by
    rw [Equiv.symm_apply_apply]; omega
  have hqt : ivEquiv e dl hd ⟨e x, ⟨(t : ℕ) - ivLeft e dl (e x), hlt⟩⟩ = t :=
    Fin.ext (by rw [ivEquiv_val]; dsimp only; omega)
  rw [← hqt, ivLabel_ivEquiv]
  simp

end Cum

/-! ### The words of the terminal records -/

section Words

variable {d K₁ K₂ Q B Kh b : ℕ}

theorem codeT_lgT [NeZero d] (x : Fin d ⊕ Unit) :
    codeT (d := d) (K₁ := K₁) (lgT x) = natBits K₁ (codeOf x) := by
  have h0 : enumCode (Fin d × Bool) K₁ ((0 : Fin d), false) = 0 := by
    rw [enumCode, show ((Enum.equiv ((0 : Fin d), false) : Fin (Enum.card (Fin d × Bool))) : ℕ) = 0
      from rfl, natBits_zero_word]
  rcases x with i | u
  · show enumCode (Fin d × Bool) K₁ (i, false) + enumCode (Fin d × Bool) K₁ ((0 : Fin d), false) = _
    rw [h0, add_zero, enumCode]
    congr 1
    show (0 : ℕ) + 2 * (i : ℕ) = 2 * i
    ring
  · show enumCode (Fin d × Bool) K₁ ((0 : Fin d), true) + enumCode (Fin d × Bool) K₁ ((0 : Fin d), false) = _
    rw [h0, add_zero, enumCode]
    rfl

theorem decT_eq [NeZero d] (w : Fin K₁ → ZMod 2) :
    decT (d := d) w = if h : bitsNat w < 2 * d ∧ bitsNat w % 2 = 0 then
      Sum.inl ⟨bitsNat w / 2, by omega⟩ else Sum.inr () := by
  have h0 : enumCode (Fin d × Bool) K₁ ((0 : Fin d), false) = 0 := by
    rw [enumCode, show ((Enum.equiv ((0 : Fin d), false) : Fin (Enum.card (Fin d × Bool))) : ℕ) = 0
      from rfl, natBits_zero_word]
  have hz : zdec (Fin d × Bool) K₁ ((0 : Fin d), false) w = edec (Fin d × Bool) K₁ w := by
    rw [zdec, h0, add_zero]
  unfold decT
  rw [hz]
  unfold edec
  by_cases hc : bitsNat w < Enum.card (Fin d × Bool)
  · rw [dite_eq_left hc]
    obtain ⟨e1, e2⟩ := Enum.equiv_symm_prod (α := Fin d) (β := Bool) hc
    set y : Fin d × Bool := Enum.equiv.symm ⟨bitsNat w, hc⟩ with hy
    have hc' : bitsNat w < 2 * d := by
      have : Enum.card (Fin d × Bool) = d * 2 := rfl
      omega
    rcases hb : y.2 with _ | _
    · -- even
      have hev : bitsNat w % 2 = 0 := by
        rw [hb] at e2; exact e2.symm
      rw [dite_eq_left ⟨hc', hev⟩]
      have hy2 : y = (y.1, false) := Prod.ext rfl hb
      rw [hy2]
      show (Sum.inl y.1 : Fin d ⊕ Unit) = _
      exact congrArg Sum.inl (Fin.ext e1)
    · have hod : bitsNat w % 2 = 1 := by
        rw [hb] at e2; exact e2.symm
      rw [dite_eq_right (by omega)]
      have hy2 : y = (y.1, true) := Prod.ext rfl hb
      rw [hy2]
  · rw [dite_eq_right hc]
    have : ¬ (bitsNat w < 2 * d) := by
      have : Enum.card (Fin d × Bool) = d * 2 := rfl
      omega
    rw [dite_eq_right (by tauto)]

/-- The index of a record: `k + B (l_d + (Q + 1) l)`. -/
def recIdx (Q B left len ph : ℕ) : ℕ := ph + B * (len + (Q + 1) * left)

theorem recCode_recOfR [NeZero B] {X : Type*} [Enum X] (r : Recs X) (x : X)
    (hl : ivLeft Enum.equiv r.len (Enum.equiv x) ≤ Q) (hd : r.len x ≤ Q) (hp : r.ph x < B) :
    recCode K₂ Q B (recOfR Q B r x) =
      natBits K₂ (recIdx Q B (ivLeft Enum.equiv r.len (Enum.equiv x)) (r.len x) (r.ph x)) := by
  rw [recCode, enumCode, index_recT]
  simp only [recOfR, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hl), Nat.mod_eq_of_lt (Nat.lt_succ_of_le hd),
    Nat.mod_eq_of_lt hp]
  rfl

theorem recIdx_lt [NeZero B] {left len ph : ℕ} (hl : left ≤ Q) (hd : len ≤ Q) (hp : ph < B)
    (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) : recIdx Q B left len ph < 2 ^ K₂ := by
  unfold recIdx
  have h1 : len + (Q + 1) * left ≤ Q + (Q + 1) * Q := by
    have := Nat.mul_le_mul_left (Q + 1) hl; omega
  have h2 : B * (len + (Q + 1) * left) ≤ B * (Q + (Q + 1) * Q) := Nat.mul_le_mul_left B h1
  have e : (Q + 1) * (Q + 1) * B = B * (Q + (Q + 1) * Q) + B := by ring
  omega

theorem dNum_recIdx [NeZero B] {left len ph : ℕ} (hl : left ≤ Q) (hd : len ≤ Q) (hp : ph < B)
    (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) :
    dNum K₂ Q B (natBits K₂ (recIdx Q B left len ph)) = len := by
  have hB : 0 < B := NeZero.pos B
  rw [dNum, bitsNat_natBits (recIdx_lt hl hd hp hrec), recIdx, Nat.add_mul_div_left _ _ hB,
    Nat.div_eq_of_lt hp, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hd)]

/-- **The complete word of a record word**. -/
theorem gWord_rec [NeZero B] (a : Fin K₁ → ZMod 2) {left len ph : ℕ} (hl : left ≤ Q) (hd : len ≤ Q)
    (hp : ph < B) (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) :
    gWord K₁ K₂ Q B Kh b (Fin.append a (natBits K₂ (recIdx Q B left len ph))) =
      Fin.append a (Fin.append (natBits K₂ (recIdx Q B left len ph))
        (Fin.append (natBits Kh (flagH len)) (natBits b (flagRes b len)))) := by
  rw [gWord_append, gRec, dNum_recIdx hl hd hp hrec]
  rfl

end Words

section Words2

variable {d K₁ K₂ Q B : ℕ} [NeZero d] [NeZero B]

/-- **The first terminal word** at an offset in the interval of the label `x`. -/
theorem wordR₁_term {ms : Fin d → ℚ} (hm : ∀ i, 0 ≤ ms i) {ph : Fin d → ℕ} (hph : ∀ i, ph i < B)
    (hS : cumF Q ms d ≤ Q) (t : Fin Q) (x : Fin d ⊕ Unit) (hx1 : leftOf Q ms x ≤ t)
    (hx2 : (t : ℕ) < leftOf Q ms x + lenOf Q ms x) :
    wordR₁ K₁ K₂ Q B codeT (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph) lgT t =
      Fin.append (natBits K₁ (codeOf x))
        (natBits K₂ (recIdx Q B (leftOf Q ms x) (lenOf Q ms x) (phOf ph x))) := by
  have hpx : phOf ph x < B := by
    rcases x with i | u
    · exact hph i
    · exact NeZero.pos B
  unfold wordR₁
  rw [dite_eq_left (ampRecs_sum Q hm ph hS)]
  have hl : ivLabel Enum.equiv (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph).len
      (ampRecs_sum Q hm ph hS) t = x :=
    ivLabel_eq _ _ _ t x (by rw [ampRecs_left Q hm]; exact hx1)
      (by rw [ampRecs_left Q hm, ampRecs_len]; exact hx2)
  rw [hl, codeT_lgT, recCode_recOfR _ _ (by rw [ampRecs_left Q hm]; exact leftOf_le Q hm hS x)
    (by rw [ampRecs_len]; exact lenOf_le Q hm hS x) (by rw [ampRecs_ph]; exact hpx),
    ampRecs_left Q hm, ampRecs_len, ampRecs_ph]

/-- **The second terminal word** at the label word `lb`. -/
theorem wordR₂_term {ms : Fin d → ℚ} (hm : ∀ i, 0 ≤ ms i) {ph : Fin d → ℕ} (hph : ∀ i, ph i < B)
    (hS : cumF Q ms d ≤ Q) (lb : Fin K₁ → ZMod 2) :
    wordR₂ K₁ K₂ Q B decT (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph) lb =
      Fin.append 0 (natBits K₂ (recIdx Q B (leftOf Q ms (decT lb)) (lenOf Q ms (decT lb))
        (phOf ph (decT lb)))) := by
  have hpx : phOf ph (decT (d := d) lb) < B := by
    rcases decT (d := d) lb with i | u
    · exact hph i
    · exact NeZero.pos B
  unfold wordR₂
  rw [recCode_recOfR _ _ (by rw [ampRecs_left Q hm]; exact leftOf_le Q hm hS _)
    (by rw [ampRecs_len]; exact lenOf_le Q hm hS _) (by rw [ampRecs_ph]; exact hpx),
    ampRecs_left Q hm, ampRecs_len, ampRecs_ph]

end Words2

/-! ### The terminal records of a matrix -/

section Col

variable {d L : ℕ}

/-- The masses of the terminal records of the column `c`. -/
def colMs (Uq : Matrix (Fin d) (Fin d) QC) : Fin d ⊕ Fin L → Fin d → ℚ
  | Sum.inl j => fun i => QC.normSq (Uq i j) / 4
  | Sum.inr _ => fun _ => 0

/-- The phase residues of the terminal records of the column `c`. -/
def colPh (prec bB : ℕ) (Uq : Matrix (Fin d) (Fin d) QC) : Fin d ⊕ Fin L → Fin d → ℕ
  | Sum.inl j => fun i => angleIdx prec bB (Uq i j)
  | Sum.inr _ => fun _ => 0

theorem termRecsQ_col (Q prec bB : ℕ) (Uq : Matrix (Fin d) (Fin d) QC) (c : Fin d ⊕ Fin L) :
    termRecsQ (L := L) Q prec bB Uq c =
      ampRecs Q (Enum.labels (Fin d ⊕ Unit)) (colMs Uq c) (colPh prec bB Uq c) := by
  rcases c with j | l
  · simp only [termRecsQ, Sum.elim_inl, colMs, colPh, termLabels_eq]
  · simp only [termRecsQ, Sum.elim_inr, colMs, colPh, termLabels_eq]

theorem colMs_nonneg (Uq : Matrix (Fin d) (Fin d) QC) (c : Fin d ⊕ Fin L) (i : Fin d) :
    0 ≤ colMs Uq c i := by
  rcases c with j | l
  · show 0 ≤ QC.normSq (Uq i j) / 4
    unfold QC.normSq
    have := mul_self_nonneg (Uq i j).re
    have := mul_self_nonneg (Uq i j).im
    positivity
  · exact le_rfl

theorem colPh_lt (prec bB : ℕ) (Uq : Matrix (Fin d) (Fin d) QC) (c : Fin d ⊕ Fin L) (i : Fin d) :
    colPh prec bB Uq c i < 2 ^ bB := by
  rcases c with j | l
  · exact Nat.mod_lt _ (by positivity)
  · exact Nat.two_pow_pos bB

end Col

/-! ### Decoding the terminal register -/

theorem dec_treg {d L K₁ K₂ Q : ℕ} {v : ℕ} (h : v < Enum.card (TReg d L K₁ K₂ Q)) :
    ((Enum.equiv (Enum.equiv.symm ⟨v, h⟩ : TReg d L K₁ K₂ Q).1 : Fin _) : ℕ) =
        v / Enum.card (TW d K₁ K₂ Q) ∧
      ((Enum.equiv.symm ⟨v, h⟩ : TReg d L K₁ K₂ Q).2.2.2 : ℕ) = v % Enum.card (Scr K₁ K₂ Q) % Q ∧
      bitsNat (Enum.equiv.symm ⟨v, h⟩ : TReg d L K₁ K₂ Q).2.2.1.1 =
        v % Enum.card (Scr K₁ K₂ Q) / Q / (2 ^ K₂ * 2 ^ K₁) := by
  set y : TReg d L K₁ K₂ Q := Enum.equiv.symm ⟨v, h⟩ with hy
  have e0 : ((Enum.equiv y : Fin _) : ℕ) = v := by rw [hy, Equiv.apply_symm_apply]
  obtain ⟨e1, e2⟩ := Enum.equiv_prod_of e0
  obtain ⟨-, e3⟩ := Enum.equiv_prod_of e2
  obtain ⟨e4, e5⟩ := Enum.equiv_prod_of e3
  obtain ⟨e6, -⟩ := Enum.equiv_prod_of e4
  have hdvd : Enum.card (Scr K₁ K₂ Q) ∣ Enum.card (TW d K₁ K₂ Q) :=
    Dvd.intro_left (Enum.card ((Fin d × Bool) × Bool)) rfl
  rw [Nat.mod_mod_of_dvd _ hdvd] at e3 e4 e5 e6
  refine ⟨e1, e5, ?_⟩
  rw [show bitsNat y.2.2.1.1 = ((Enum.equiv y.2.2.1.1 : Fin _) : ℕ) from rfl, e6]
  rfl

end TermS

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

/-- **The matrix of level `0` along the path** of the grid points decoded from the bits `b`. -/
def botM (b : ℕ → ℕ) : (i : ℕ) → Matrix (Fin (dimL n i)) (Fin (dimL n i)) QC →
    Matrix (Fin (dimL n 0)) (Fin (dimL n 0)) QC
  | 0, Uq => Uq
  | i + 1, Uq => botM b i (chM n p Uq (gridOf n p b i))

instance neZero_dimL (i : ℕ) : NeZero (dimL n i) :=
  ⟨Nat.one_le_iff_ne_zero.mp (dimR_pos (s n) (ok n 0).hd0 i)⟩

/-- The terminal register number of the address. -/
def vT (b : ℕ → ℕ) : ℕ := vN n p b % cRTop n p % cR n p 0

theorem vT_lt (b : ℕ → ℕ) : vT n p b < cR n p 0 := Nat.mod_lt _ (cR_pos n p 0)

/-- **The word of a tag of level `0`** is the terminal word of the records of the matrix of level
`0` along the path, at the terminal register of the address. -/
theorem pathC_term (b : ℕ → ℕ) {t : Fin (J n + 1) × Fin 8} (ht : (t.1 : ℕ) = 0) :
    ∀ i ≤ J n, ∀ (Uq : Matrix (Fin (dimL n i)) (Fin (dimL n i)) QC),
      (pathC n p i Uq t (vN n p b % cRTop n p % cR n p i)).val =
        termWordR (L := L n p) (K₁ := K₁ n p) (K₂ := K₂ n p) (Q := Q n p) (B n p)
          (termRecsQ (L := L n p) (Q n p) (prec n p) (bB n p) (botM n p b i Uq))
          ((0 : Fin (J n + 1)), (0 : Fin 8)) ((0 : Fin (J n + 1)), (1 : Fin 8)) t
          (Enum.equiv.symm ⟨vT n p b, vT_lt n p b⟩) := by
  intro i
  induction i with
  | zero =>
    intro _ Uq
    have : NeZero (dimR (d₀ n) (s n) 0) := ⟨by have := dimR_pos (s n) (ok n p).hd0 0; omega⟩
    rw [pathC]
    split_ifs with h
    · exact termWordC_val _ _ _ _ _ _ _ _ _ _ _
    · exact absurd (vT_lt n p b) h
  | succ i ih =>
    intro hi Uq
    have : NeZero (dimR (d₀ n) (s n) i) := ⟨by have := dimR_pos (s n) (ok n p).hd0 i; omega⟩
    have hπ : (Exec.permC (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv)
        (dfltRow n p i)).val).val = execPerm (stW n Uq) (dfltRow n p i) := by
      rw [Exec.permC, Cnt.val_mk, execRowsC_val]; rfl
    have hlt : qOf n p b i < cE n p i := Nat.mod_lt _ (cE_pos n p i)
    have hq := qOf_eq n p b i
    have hv : vN n p b % cRTop n p % cR n p (i + 1) / cR n p i < cE n p i := by rw [hq]; exact hlt
    have hti : t.1 ≠ Fin.ofNat (J n + 1) (i + 1) := by
      intro h
      have := congrArg Fin.val h
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), ht] at this
      omega
    rw [pathC]
    dsimp only
    rw [dite_eq_left hv, ite_eq_right hti, Cnt.val_mk,
      Nat.mod_mod_of_dvd _ (cR_dvd n p i), ih (by omega)]
    have hC : ∀ z : Grid (M n p) (L n p), (childQC (Uq.submatrix finSumFinEquiv finSumFinEquiv)
        (Exec.permC (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv)
          (dfltRow n p i)).val).val (KM n p) (P n p) (Dτ n p + 5 * (i + 1)) z).val.get =
          chM n p Uq z := fun z =>
      (congrArg QArr.get (childQC_val (Uq.submatrix finSumFinEquiv finSumFinEquiv)
        (Exec.permC (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv)
          (dfltRow n p i)).val).val (KM n p) (P n p) (Dτ n p + 5 * (i + 1)) z)).trans
        (congrArg (fun π : Equiv.Perm (Fin (dimL n i) ⊕ Fin (s n (i + 1))) =>
          (childQ (stW n Uq) π (KM n p) (P n p) (tLev n p i) z).get) hπ)
    rw [hC]
    have hyeq : (Enum.equiv.symm ⟨vN n p b % cRTop n p % cR n p (i + 1) / cR n p i, hv⟩ :
        ERg n p i) = Enum.equiv.symm ⟨qOf n p b i, hlt⟩ := by
      congr 1; exact Fin.ext hq
    rw [hyeq]
    rfl

end Prm

end LinearQuerySynthesis
