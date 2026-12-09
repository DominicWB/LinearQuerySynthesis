import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.TrmIface

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `gvNum K r o`: the numbering of the Givens wires `GvW K r` that keeps the index wires (`num w < K`) and
  shifts every other wire by `o - K`; **`νG_eq`**: the leaf's numbering `νT n p ∘ ιGv … (tpGvX …)` is
  `gvNum (K₁ n p) (rCh n p) (oG n p)`.
* The numbering tables consumed by the exchange (`lpermCan_twin`), Bennett-selection (`benT_ex`), and
  coefficient-round (`TwinRC.tblC`, `TwinRC.tblG`) twins, each a list of runs (`range'`):
  `tabT_eq`, `tabD_eq`, `tabP_eq`, `tabW_eq`, `tabO_eq`, `tabC_eq`, `tabG_eq`.
* **`gvC_enc`**: decomposes the numbered Givens rotation into exchange, Bennett half, round, Bennett half,
  and exchange in the encoded forms expected by those component twins.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW14

open IBC IBC.LP Elem Elem.GenQ NumL Explicit PrepG PrepGW CoefG NatW TwinRC TwinLX

/-! ### Labels (as TwinNum's `P_TW11Lab`) -/

section Lab

universe u v

variable {A : Type u} {B : Type v} [Enum A] [Enum B]

theorem labels_length (A : Type u) [Enum A] : (Enum.labels A).length = Enum.card A := by
  simp [Enum.labels]

theorem labels_getElem (k : ℕ) (hk : k < (Enum.labels A).length) :
    (Enum.labels A)[k] = Enum.equiv.symm ⟨k, by simpa [labels_length] using hk⟩ := by
  simp [Enum.labels]

theorem num_symm (k : ℕ) (hk : k < Enum.card A) : num (Enum.equiv.symm ⟨k, hk⟩ : A) = k := by
  simp [num]

theorem labels_sum :
    Enum.labels (A ⊕ B) = (Enum.labels A).map Sum.inl ++ (Enum.labels B).map Sum.inr := by
  apply List.ext_getElem
  · simp [labels_length, Enum.card_sum]
  · intro k h1 h2
    rw [labels_getElem]
    by_cases hk : k < Enum.card A
    · rw [List.getElem_append_left (by simpa [labels_length] using hk)]
      simp only [List.getElem_map, labels_getElem]
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      show k = num (Sum.inl (Enum.equiv.symm ⟨k, _⟩ : A) : A ⊕ B)
      rw [num_inl, num_symm]
    · rw [List.getElem_append_right (by simpa [labels_length] using hk)]
      simp only [List.getElem_map, labels_getElem, List.length_map, labels_length]
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      show k = num (Sum.inr (Enum.equiv.symm ⟨k - Enum.card A, _⟩ : B) : A ⊕ B)
      rw [num_inr, num_symm]
      omega

theorem labels_fin (m : ℕ) : Enum.labels (Fin m) = List.finRange m := by
  apply List.ext_getElem
  · simp [labels_length, Enum.card_fin]
  · intro k h1 h2
    rw [labels_getElem]
    simp only [List.getElem_finRange]
    rfl

/-- **The labels of `Fin 1 × Fin m`**: `(0, j)` in order. -/
theorem labels_one_prod (m : ℕ) :
    Enum.labels (Fin 1 × Fin m) = (List.finRange m).map fun j => ((0 : Fin 1), j) := by
  apply List.ext_getElem
  · simp [labels_length, Enum.card_prod, Enum.card_fin]
  · intro k h1 h2
    rw [labels_getElem]
    simp only [List.getElem_map, List.getElem_finRange]
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    show k = num (((0 : Fin 1), (Fin.cast (by simp) ⟨k, by simpa using h2⟩ : Fin m)) : Fin 1 × Fin m)
    simp

/-- A table over `Fin m` with entries `c + j` is a run. -/
theorem map_run {m : ℕ} (f : Fin m → ℕ) (c : ℕ) (hf : ∀ j : Fin m, f j = c + (j : ℕ)) :
    (List.finRange m).map f = List.range' c m := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp [hf, List.getElem_range']

theorem ofFn_run {m : ℕ} (f : Fin m → ℕ) (c : ℕ) (hf : ∀ j : Fin m, f j = c + (j : ℕ)) :
    List.ofFn f = List.range' c m := by
  rw [List.ofFn_eq_map]
  exact map_run f c hf

/-- A table over `Fin m`, `m = K + 1`, with entries `j` below `K` and `s` at `K`: a run, then `s`. -/
theorem map_split {m K : ℕ} (hm : m = K + 1) (f : Fin m → ℕ) (c s : ℕ)
    (hlo : ∀ j : Fin m, (j : ℕ) < K → f j = c + (j : ℕ)) (hhi : ∀ j : Fin m, (j : ℕ) = K → f j = s) :
    (List.finRange m).map f = List.range' c K ++ [s] := by
  apply List.ext_getElem
  · simp [hm]
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_finRange]
    have hk : k < K + 1 := by simpa [hm] using h1
    by_cases hkK : k < K
    · rw [List.getElem_append_left (by simpa using hkK), List.getElem_range']
      rw [hlo _ (by simpa using hkK)]
      simp
    · rw [List.getElem_append_right (by simpa using hkK)]
      rw [hhi _ (by simp; omega)]
      simp

end Lab

/-! ### The numbering -/

section Numbering

variable (K r o : ℕ)

/-- **The numbering of the Givens wires** at the start `o` of their pool: the index wires keep their
number, every other wire `w` gets `o + (num w - K)`. -/
def gvNum (w : GvW K r) : ℕ := if num w < K then num w else o + (num w - K)

theorem gvNum_inj (hK : K ≤ o) : Function.Injective (gvNum K r o) := by
  intro w w' h
  apply num_injective
  unfold gvNum at h
  split_ifs at h <;> omega

variable {K r o}

theorem gvNum_idx (j : Fin K) : gvNum K r o (.inl (.inl j)) = (j : ℕ) := by
  simp [gvNum, j.2]

theorem gvNum_sp (x : Fin (nW r) ⊕ Fin 1) : gvNum K r o (.inl (.inr x)) = o + num x := by
  have e : num (Sum.inl (Sum.inr x) : GvW K r) = K + num x := rfl
  unfold gvNum
  split_ifs with h <;> omega

theorem gvNum_pool (a : GvA K r) : gvNum K r o (.inr a) = o + (nW r + 1 + num a) := by
  have e : num (Sum.inr a : GvW K r) = K + (nW r + 1) + num a := rfl
  unfold gvNum
  split_ifs with h <;> omega

/-- The record width of the exchange's half of the pool. -/
abbrev cTh (K r : ℕ) : ℕ := 1 * (K + 1) + (1 * (K + 4 - (K + 1)) + gGv K r)

theorem gvNum_gw (j : Fin (nW r)) : gvNum K r o (gvGw j) = o + (j : ℕ) := by
  show gvNum K r o (.inl (.inr (.inl j))) = _
  rw [gvNum_sp]; rfl

theorem gvNum_tgt : gvNum K r o gvTgt = o + nW r := by
  show gvNum K r o (.inl (.inr (.inr 0))) = _
  rw [gvNum_sp]; rfl

theorem gvNum_tout (i : Fin (1 * (K + 1))) : gvNum K r o (gvTout i) = o + nW r + 1 + (i : ℕ) := by
  show gvNum K r o (.inr (.inl (.inl i))) = _
  rw [gvNum_pool]; simp only [num_inl, num_fin]; omega

theorem gvNum_tpad (p : Fin 1 × Fin (K + 4 - (K + 1))) :
    gvNum K r o (gvTpad p) = o + nW r + 1 + (K + 1) + (p.2 : ℕ) := by
  show gvNum K r o (.inr (.inl (.inr (.inl p)))) = _
  rw [gvNum_pool]
  obtain ⟨a, b⟩ := p
  rw [Fin.fin_one_eq_zero a]
  simp only [num_inl, num_inr, num_pair, num_fin, Enum.card_fin, Fin.val_zero]
  omega

theorem gvNum_twork (g : Fin (gGv K r)) : gvNum K r o (gvTwork g) = o + nW r + K + 5 + (g : ℕ) := by
  show gvNum K r o (.inr (.inl (.inr (.inr g)))) = _
  rw [gvNum_pool]
  simp only [num_inl, num_inr, num_fin, Enum.card_fin, Enum.card_prod]
  omega

theorem gvNum_sout (j : Fin (2 * r + 4)) :
    gvNum K r o (gvSout j) = o + nW r + K + 5 + gGv K r + (j : ℕ) := by
  show gvNum K r o (.inr (.inr (.inl j))) = _
  rw [gvNum_pool]
  simp only [num_inl, num_inr, num_fin, Enum.card_fin, Enum.card_prod, Enum.card_sum]
  omega

theorem gvNum_spad (p : Fin 1 × Fin (K + r + 4 - K)) :
    gvNum K r o (gvSpad p) = o + nW r + K + 5 + gGv K r + (2 * r + 4) + (p.2 : ℕ) := by
  show gvNum K r o (.inr (.inr (.inr (.inl p)))) = _
  rw [gvNum_pool]
  obtain ⟨a, b⟩ := p
  rw [Fin.fin_one_eq_zero a]
  simp only [num_inl, num_inr, num_pair, num_fin, Enum.card_fin, Enum.card_prod, Enum.card_sum,
    Fin.val_zero]
  omega

theorem gvNum_swork (g : Fin (gGv K r)) :
    gvNum K r o (gvSwork g) = o + nW r + K + 5 + gGv K r + (2 * r + 4) + (r + 4) + (g : ℕ) := by
  show gvNum K r o (.inr (.inr (.inr (.inr g)))) = _
  rw [gvNum_pool]
  simp only [num_inr, num_fin, Enum.card_fin, Enum.card_prod, Enum.card_sum]
  omega

theorem gvNum_sin (d : Fin (1 * K)) : gvNum K r o (gvSin d) = (d : ℕ) := by
  rw [gvSin_apply, gvNum_idx]

theorem gvNum_tin_lo (i : Fin (1 * (K + 1))) (hi : (i : ℕ) < K) : gvNum K r o (gvTin i) = (i : ℕ) := by
  rw [gvTin_lo i hi, gvNum_idx]

theorem gvNum_tin_hi (i : Fin (1 * (K + 1))) (hi : (i : ℕ) = K) : gvNum K r o (gvTin i) = o + nW r := by
  have : i = ⟨K, by omega⟩ := Fin.ext hi
  rw [this, gvTin_hi, gvNum_tgt]

end Numbering

/-! ### The tables, as runs -/

section Tables

variable (K r o : ℕ)

/-- The local wires of the exchange (TwinLX's canonical form `LocW`) among the Givens wires. -/
def φT : TwinLX.LocW (K + 4) (K + 1) 1 (gGv K r) → GvW K r :=
  Sum.elim gvTin (Sum.elim gvTout (Sum.elim gvTpad gvTwork))

theorem φT_inj : Function.Injective (φT K r) := by
  refine Function.Injective.sumElim gvTin.injective
    (Function.Injective.sumElim gvTout.injective
      (Function.Injective.sumElim (fun p p' e => by simpa [gvTpad] using e)
        (fun g g' e => by simpa [gvTwork] using e) (fun p g => by simp [gvTpad, gvTwork]))
      (fun i x => ?_)) (fun i x => ?_)
  · rcases x with p | g <;> simp [gvTout_apply, gvTpad, gvTwork]
  · obtain ⟨w, hw⟩ := gvTin_inl (r := r) i
    show gvTin i ≠ _
    rw [hw]
    rcases x with j | p | g <;> simp [gvTout_apply, gvTpad, gvTwork]

/-- The default wire of the exchange, as a local wire (the target `gvTin K`). -/
def dfltT : TwinLX.LocW (K + 4) (K + 1) 1 (gGv K r) := .inl ⟨K, by omega⟩

/-- **The exchange's table** (`lpermCan` form): the index, the target, the copies, the padding, the
work wires. -/
def gvTabT : List ℕ :=
  (List.range' 0 K ++ [o + nW r]) ++ (List.range' (o + nW r + 1) (1 * (K + 1)) ++
    (List.range' (o + nW r + 1 + (K + 1)) (K + 4 - (K + 1)) ++
      List.range' (o + nW r + K + 5) (gGv K r)))

theorem tabT_eq :
    (Enum.labels (TwinLX.LocW (K + 4) (K + 1) 1 (gGv K r))).map (gvNum K r o ∘ φT K r) = gvTabT K r o := by
  rw [labels_sum, labels_sum, labels_sum, labels_fin, labels_fin, labels_one_prod]
  simp only [List.map_append, List.map_map]
  have h1 : List.map ((gvNum K r o ∘ φT K r) ∘ Sum.inl) (List.finRange (1 * (K + 1))) =
      List.range' 0 K ++ [o + nW r] :=
    map_split (by omega) _ 0 _ (fun j hj => by simp [φT, gvNum_tin_lo j hj])
      (fun j hj => by simp [φT, gvNum_tin_hi j hj])
  have h2 : List.map ((gvNum K r o ∘ φT K r) ∘ Sum.inr ∘ Sum.inl) (List.finRange (1 * (K + 1))) =
      List.range' (o + nW r + 1) (1 * (K + 1)) :=
    map_run _ _ (fun j => by simp [φT, gvNum_tout])
  have h3 : List.map ((gvNum K r o ∘ φT K r) ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl ∘ fun j => ((0 : Fin 1), j))
      (List.finRange (K + 4 - (K + 1))) = List.range' (o + nW r + 1 + (K + 1)) (K + 4 - (K + 1)) :=
    map_run _ _ (fun j => by simp [φT, gvNum_tpad])
  have h4 : List.map ((gvNum K r o ∘ φT K r) ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) (List.finRange (gGv K r)) =
      List.range' (o + nW r + K + 5) (gGv K r) :=
    map_run _ _ (fun j => by simp [φT, gvNum_twork])
  rw [h1, h2, h3, h4]
  rfl

/-- The data wires of the selection. -/
theorem tabD_eq : List.ofFn (fun d : Fin (1 * K) => gvNum K r o (gvSin d)) = List.range' 0 (1 * K) :=
  ofFn_run _ 0 (fun d => by rw [gvNum_sin]; omega)

/-- The start of the selection's padding. -/
abbrev sP (K r o : ℕ) : ℕ := o + nW r + K + 5 + gGv K r + (2 * r + 4)

/-- The padding of the selection, row by row. -/
theorem tabP_eq :
    (List.finRange 1).flatMap (fun i => (List.finRange (K + r + 4 - K)).map fun j =>
      gvNum K r o (gvSpad (i, j))) = List.range' (sP K r o) (K + r + 4 - K) := by
  rw [show List.finRange 1 = [0] from rfl, List.flatMap_singleton]
  exact map_run _ _ (fun j => by rw [gvNum_spad])

/-- The work wires of the selection. -/
theorem tabW_eq : List.ofFn (fun g : Fin (gGv K r) => gvNum K r o (gvSwork g)) =
    List.range' (sP K r o + (r + 4)) (gGv K r) :=
  ofFn_run _ _ (fun g => by rw [gvNum_swork])

/-- The start of the coefficient wires. -/
abbrev sO (K r o : ℕ) : ℕ := o + nW r + K + 5 + gGv K r

/-- The coefficient wires (the outputs of the selection). -/
theorem tabO_eq : List.ofFn (fun j : Fin (2 * r + 4) => gvNum K r o (gvSout j)) =
    List.range' (sO K r o) (2 * r + 4) :=
  ofFn_run _ _ (fun j => by rw [gvNum_sout])

/-- The record wires of the round (`tblC`): the coefficient wires, then the target. -/
theorem tabC_eq :
    tblC (gcw (gvGw (K₁ := K) (r := r)) gvSout gvTgt gv_hout gv_ht gv_hot) (gvNum K r o ∘ PrepG.gψ gvGw) =
      encL (List.range' (sO K r o) (2 * r + 4) ++ [o + nW r]) := by
  unfold tblC
  congr 1
  rw [List.ofFn_eq_map]
  refine map_split (by omega) _ _ _ (fun j hj => ?_) (fun j hj => ?_)
  · show gvNum K r o (gcwF gvGw gvSout gvTgt gv_hout gv_ht j).1 = _
    rw [gcwF, dite_eq_left hj, gvNum_sout]
  · show gvNum K r o (gcwF gvGw gvSout gvTgt gv_hout gv_ht j).1 = _
    rw [gcwF, dite_eq_right (show ¬ ((j : ℕ) < 2 * r + 4) by omega), gvNum_tgt]

/-- The workspace of the round (`tblG`). -/
theorem tabG_eq : tblG (gvNum K r o ∘ PrepG.gψ (gvGw (K₁ := K) (r := r))) = encL (List.range' o (nW r)) := by
  unfold tblG
  congr 1
  exact ofFn_run _ _ (fun j => by
    show gvNum K r o (gvGw j) = _
    rw [gvNum_gw])

end Tables

/-! ### The leaf's numbering -/

section Leaf

variable (n p : ℕ)

/-- **The numbering of the Givens wires in the leaf**: `νT` through `ιGv`. -/
noncomputable abbrev νG : GvW (Prm.K₁ n p) (rCh n p) → ℕ :=
  νT n p ∘ ιGv (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (Prm.D n p + 3)
    (tpGvX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))

/-- The card of the Givens pool. -/
def cGv (K r : ℕ) : ℕ := 179 * K + 191 * r + 742

theorem card_GvP (K r : ℕ) : Enum.card (GvP K r) = cGv K r := by
  rw [show Enum.card (GvP K r) = (nW r + 1) + ((1 * (K + 1) + ((1 * (K + 4 - (K + 1))) + gGv K r)) +
    ((2 * r + 4) + ((1 * (K + r + 4 - K)) + gGv K r))) from rfl]
  unfold nW gGv cGv
  omega

theorem card_GvP_le (K q Kh r β : ℕ) : Enum.card (GvP K r) ≤ Enum.card (TPoolX K q Kh r β) := by
  simp only [TPoolX, Enum.card_sum]
  omega

theorem num_tpGv (K q Kh r β : ℕ) (a : GvP K r) :
    num (tpGvX K q Kh r β a) = Enum.card (TPoolX K q Kh r β) - Enum.card (GvP K r) + num a := by
  show num (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a)))) : TPoolX K q Kh r β) = _
  simp only [num_inr, TPoolX, Enum.card_sum]
  omega

/-- **The start of the Givens pool** in the numbering of the terminal: the terminal's wires, then its
pool up to the Givens pool (entries `12`, `13` of `prmV`, less `|GvP|`). -/
noncomputable def oG : ℕ :=
  Enum.card (WRE n p 0) +
    Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) -
      cGv (Prm.K₁ n p) (rCh n p)

theorem νG_sp (x : Fin (nW (rCh n p)) ⊕ Fin 1) : νG n p (.inl (.inr x)) = oG n p + num x := by
  have e : νG n p (.inl (.inr x)) =
      num (Sum.inr (Sum.inl (Sum.inl (tpGvX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
        (Prm.D n p + 3) (Sum.inl x)))) : WL n p 0) := rfl
  rw [e]
  simp only [num_inr, num_inl]
  rw [num_tpGv, num_inl]
  have h1 := card_GvP (Prm.K₁ n p) (rCh n p)
  have h2 := card_GvP_le (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
  unfold oG
  omega

theorem νG_pool (a : GvA (Prm.K₁ n p) (rCh n p)) :
    νG n p (.inr a) = oG n p + ((nW (rCh n p) + 1) + num a) := by
  have e : νG n p (.inr a) =
      num (Sum.inr (Sum.inl (Sum.inl (tpGvX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
        (Prm.D n p + 3) (Sum.inr a)))) : WL n p 0) := rfl
  rw [e]
  simp only [num_inr, num_inl]
  rw [num_tpGv]
  have e2 : num (Sum.inr a : GvP (Prm.K₁ n p) (rCh n p)) = (nW (rCh n p) + 1) + num a := rfl
  rw [e2]
  have h1 := card_GvP (Prm.K₁ n p) (rCh n p)
  have h2 := card_GvP_le (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
  unfold oG
  omega

/-- **The leaf's numbering is `gvNum` at `oG`.** -/
theorem νG_eq : νG n p = gvNum (Prm.K₁ n p) (rCh n p) (oG n p) := by
  funext w
  rcases w with ((j | x) | a)
  · rw [gvNum_idx]; rfl
  · rw [νG_sp, gvNum_sp]
  · rw [νG_pool, gvNum_pool]

theorem K₁_le_oG : Prm.K₁ n p ≤ oG n p := by
  have h0 : Enum.card (WRE n p 0) =
      Prm.K₁ n p + Enum.card (TWkX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) := rfl
  have h1 := card_GvP (Prm.K₁ n p) (rCh n p)
  have h2 := card_GvP_le (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
  unfold oG
  omega

/-- **The end of the Givens pool**: `oG + |GvP|` is the sum of the cards of the terminal's wires and of
its pool (entries `12`, `13` of `prmV`). -/
theorem oG_add : oG n p + cGv (Prm.K₁ n p) (rCh n p) =
    Enum.card (WRE n p 0) +
      Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) := by
  have h1 := card_GvP (Prm.K₁ n p) (rCh n p)
  have h2 := card_GvP_le (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
  unfold oG
  omega

end Leaf

/-! ### The numbered rotation, split -/

section Split

variable {K r : ℕ}

theorem encC_append (a b : List (EG ℕ)) : encC (a ++ b) = encC a ++ encC b := by
  simp [encC]

theorem encCz_zero (c : ECirc ℕ) : encCz 0 c = encC c := by
  simp [encCz, encC]

/-- **The exchange is TwinLX's canonical circuit, relabelled.** -/
theorem gvTC_eq (k : ℕ) : gvTC (K₁ := K) (r := r) k =
    ECirc.map (φT K r) (TwinLX.lpermCan (K + 4) (K + 1) 1 (gGv K r) (dfltT K r) (gvTProg K k) (gvTProg K k)
      (gvTO K) (gvTO K)) := by
  have h := lowerPerm_map (⟨φT K r, φT_inj K r⟩ : TwinLX.LocW (K + 4) (K + 1) 1 (gGv K r) ↪ GvW K r)
    (K + 4) (K + 1) ⟨Sum.inl, Sum.inl_injective⟩ ⟨fun j => Sum.inr (Sum.inl j), fun a b h => by simpa using h⟩
    (fun p => Sum.inr (Sum.inr (Sum.inl p))) (fun g => Sum.inr (Sum.inr (Sum.inr g))) (dfltT K r)
    (gvTProg K k) (gvTProg K k) (gvTO K) (gvTO K)
  unfold TwinLX.lpermCan
  refine Eq.trans ?_ h.symm
  unfold gvTC
  have e1 : (⟨Sum.inl, Sum.inl_injective⟩ : Fin (1 * (K + 1)) ↪ TwinLX.LocW (K + 4) (K + 1) 1 (gGv K r)).trans
      ⟨φT K r, φT_inj K r⟩ = gvTin := Function.Embedding.ext fun i => rfl
  have e2 : (⟨fun j => Sum.inr (Sum.inl j), fun a b h => by simpa using h⟩ :
      Fin (1 * (K + 1)) ↪ TwinLX.LocW (K + 4) (K + 1) 1 (gGv K r)).trans ⟨φT K r, φT_inj K r⟩ = gvTout :=
    Function.Embedding.ext fun i => rfl
  have e3 : (⟨φT K r, φT_inj K r⟩ : TwinLX.LocW (K + 4) (K + 1) 1 (gGv K r) ↪ GvW K r) (dfltT K r) = gvTgt := by
    show gvTin ⟨K, _⟩ = gvTgt
    rw [gvTin_hi]
  rw [e1, e2, e3]
  rfl

/-- **The numbered rotation**: the exchange, the Bennett half, the round, the Bennett half, the
exchange. -/
theorem gvC_enc (o k : ℕ) (A B : ℤ) :
    encC (ECirc.map (gvNum K r o) (gvC (K₁ := K) (r := r) k A B)) =
      encCz 0 (ECirc.map (gvNum K r o ∘ φT K r)
          (TwinLX.lpermCan (K + 4) (K + 1) 1 (gGv K r) (dfltT K r) (gvTProg K k) (gvTProg K k)
            (gvTO K) (gvTO K))) ++
        (encC (ECirc.map (gvNum K r o) (RCirc.lower (LX.lwordBenRC (K + r + 4) K gvSin gvSout gvSpad
            gvSwork gvTgt (gvSProg K k r A B) (gvSO r)))) ++
          (encC (ECirc.map (gvNum K r o ∘ PrepG.gψ gvGw)
              (roundW (gcw (gvGw (K₁ := K) (r := r)) gvSout gvTgt gv_hout gv_ht gv_hot) .y)) ++
            (encC (ECirc.map (gvNum K r o) (RCirc.lower (LX.lwordBenRC (K + r + 4) K gvSin gvSout gvSpad
                gvSwork gvTgt (gvSProg K k r A B) (gvSO r)))) ++
              encCz 0 (ECirc.map (gvNum K r o ∘ φT K r)
                (TwinLX.lpermCan (K + 4) (K + 1) 1 (gGv K r) (dfltT K r) (gvTProg K k) (gvTProg K k)
                  (gvTO K) (gvTO K)))))) := by
  simp only [gvC, gvGC, LX.lwordActC, gvTC_eq, map_append, encC_append, encCz_zero, GenQX.emap_map,
    List.append_assoc]

end Split

end TW14

end GenA2

end RS

end Refined

end LinearQuerySynthesis
