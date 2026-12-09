import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.FrVal

set_option autoImplicit false
set_option maxRecDepth 100000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
In the enumeration order of `PortW _ _` and `SwpW K₁`, at `num` of the stage wires `WL n p (i + 1)`:
* output port: the tested encoder wires (`frOutL`), then the port's pool wires from `oBase`;
* input port: the tested encoder wires (`K₁ + u`), the index `0, …, K₁ - 1`, then the pool from
  `iBase`;
* exchange: the output index (`2 K₁ + gW + u`), the child's index (`card EWX + u`), then the pool
  from `sBase`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TNC

open Elem Elem.GenQ NatW PrepGW Bin IBC.LP

theorem labels_map {X : Type*} [Enum X] (f : X → ℕ) (g : ℕ → ℕ) (h : ∀ x, f x = g (num x)) :
    (Enum.labels X).map f = (List.range (Enum.card X)).map g := by
  unfold Enum.labels
  rw [List.map_map, ← finRange_val, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, h]
  simp [num]

variable (n p i : ℕ)

/-- The card of the register wires of level `i + 1`. -/
abbrev wreS : ℕ := (i + 1) * ewxN n p + twrxN n p

/-- The first pool wire of the exchange with the child. -/
abbrev sBase : ℕ := wreS n p i + tpoolN n p + (dtF (estar (Prm.L n p)) (Prm.K₁ n p) +
  (prepF (Prm.qQ n p) (Prm.Kh n p) (rCh n p) + (mixF (Prm.K₁ n p) (Prm.K₁ n p) (Prm.K₁ n p)
    (Nat.clog 2 (Prm.L n p + 1)) + bsF (Prm.K₁ n p))))

/-- The first pool wire of the output-port test. -/
abbrev oBase : ℕ := sBase n p i + bsF (Prm.K₁ n p)

/-- The first pool wire of the input-port test. -/
abbrev iBase : ℕ := oBase n p i + ptF (nOutN n p) 0

/-- The numbers of the tested wires of the output port. -/
noncomputable def frOutL : List ℕ :=
  (Explicit.subList (fun w : EWXE n p => frOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) w = false)).map num

theorem num_pool (y : StPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
    (fieldDeg n) (Prm.K₁ n p)) :
    (num : WL n p (i + 1) → ℕ) (Sum.inr (Sum.inl (ιSE n p y))) = wreS n p i + tpoolN n p + num y := by
  rw [num_inr, num_inl]
  have e : ιSE n p y = Sum.inr y := rfl
  rw [e, num_inr, card_WRE, card_TPoolX]
  ring

theorem num_ll {A B C : Type*} [Enum A] [Enum B] [Enum C] (a : A) :
    num (Sum.inl (Sum.inl a : A ⊕ B) : (A ⊕ B) ⊕ C) = num a := by simp

theorem num_enc (e : EWXE n p) :
    (num : WL n p (i + 1) → ℕ) (poolInl (ιEnc0 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inl e))) =
      num e :=
  num_ll (B := WRE n p i) (C := WPE n p ⊕ QA (rCh n p) (Prm.L n p)) e

theorem num_rl {A B C : Type*} [Enum A] [Enum B] [Enum C] (b : B) :
    num (Sum.inr (Sum.inl b : B ⊕ C) : A ⊕ (B ⊕ C)) = Enum.card A + num b := by simp

theorem num_lr {A B C : Type*} [Enum A] [Enum B] [Enum C] (b : B) :
    num (Sum.inl (Sum.inr b : A ⊕ B) : (A ⊕ B) ⊕ C) = Enum.card A + num b := by simp

theorem num_poolW (w : WPE n p) :
    (num : WL n p (i + 1) → ℕ) (poolInl (ιEnc0 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inr w))) =
      wreS n p i + num w := by
  have h := num_rl (A := WRE n p (i + 1)) (C := QA (rCh n p) (Prm.L n p)) w
  rw [card_WRE] at h
  exact h

theorem num_stpool (y : StPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) :
    num (ιSE n p y) = tpoolN n p + num y := by
  have h : num (ιSE n p y) = num (Sum.inr y : TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) ⊕ _) := rfl
  rw [h, num_inr, card_TPoolX]

theorem getD_range_map (l : List ℕ) : (List.range l.length).map (fun t => l.getD t 0) = l :=
  List.ext_getElem (by simp) (fun j h1 h2 => by simp [List.getElem?_eq_getElem h2])

/-! ### The output port -/

/-- The numbering of the output-port test. -/
noncomputable abbrev fOut : PortW (nOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) 0 → ℕ :=
  (num : WL n p (i + 1) → ℕ) ∘ poolInl ∘
    ιEnc0 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) ∘
    gOut (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WPE n p) (ιSE n p)

theorem nOut_len : (frOutL n p).length = nOutN n p := by
  unfold frOutL
  rw [List.length_map, ← nOutX_eq_subList, card_nOut]

theorem gOut_ll (z : Fin (nOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Prm.L n p) (fieldDeg n) (Prm.K₁ n p))) :
    gOut (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WPE n p) (ιSE n p) (Sum.inl (Sum.inl z)) =
      Sum.inl ((Explicit.equivFinS (fun w : EWXE n p => frOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p)
        (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) w = false)).symm z : EWXE n p) := by
  simp only [gOut, portG, Sum.elim_inl, Explicit.ιTestX, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, Function.Embedding.coe_subtype, Function.Embedding.coeFn_mk]

theorem gOut_r (a : LX.LPtA (nOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) 0) :
    gOut (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WPE n p) (ιSE n p) (Sum.inr a) =
      Sum.inr (ιSE n p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))))) := by
  simp only [gOut, portG, Sum.elim_inr, ptEmbX, pxTo, Function.Embedding.coeFn_mk]
  rfl

theorem fOut_ll (z : Fin (nOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Prm.L n p) (fieldDeg n) (Prm.K₁ n p))) :
    fOut n p i (Sum.inl (Sum.inl z)) = (frOutL n p).getD z 0 := by
  show (num : WL n p (i + 1) → ℕ) (poolInl (ιEnc0 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)
    (gOut (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WPE n p) (ιSE n p) (Sum.inl (Sum.inl z))))) = _
  rw [gOut_ll, num_enc, Explicit.equivFinS_symm_apply, frOutL,
    List.getD_eq_getElem _ _ (by rw [List.length_map, ← nOutX_eq_subList]; exact z.2), List.getElem_map]
  rfl

theorem fOut_r (a : LX.LPtA (nOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) 0) :
    fOut n p i (Sum.inr a) = oBase n p i + num a := by
  show (num : WL n p (i + 1) → ℕ) (poolInl (ιEnc0 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)
    (gOut (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WPE n p) (ιSE n p) (Sum.inr a)))) = _
  rw [gOut_r, num_poolW, num_stpool]
  simp only [num_inr, num_inl, card_LDtA, card_PrepA, card_LPMixA, card_LPDecA, card_LBsA]
  simp only [oBase, sBase]
  ring

theorem card_portOut : Enum.card (PortW (nOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) 0) = nOutN n p + ptF (nOutN n p) 0 := by
  rw [Enum.card_sum, card_LPtA, Enum.card_sum, Enum.card_fin, Enum.card_fin, card_nOut, Nat.add_zero]

/-- **The numbering of the output-port test.** -/
theorem gOutT_eq : gOutT n p i =
    encL (frOutL n p ++ (List.range (ptF (nOutN n p) 0)).map (fun u => oBase n p i + u)) := by
  have key : (Enum.labels (PortW (nOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) 0)).map (fOut n p i) =
      (List.range (nOutN n p + ptF (nOutN n p) 0)).map
        (fun t => if t < nOutN n p then (frOutL n p).getD t 0 else oBase n p i + (t - nOutN n p)) := by
    rw [← card_portOut]
    apply labels_map
    have hc : nOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
        (fieldDeg n) (Prm.K₁ n p) = nOutN n p := card_nOut ..
    rintro ((z | b) | a)
    · rw [fOut_ll, num_inl, num_inl, num_fin]
      have hz : (z : ℕ) < nOutN n p := lt_of_lt_of_eq z.2 hc
      simp [hz]
    · exact b.elim0
    · rw [fOut_r]
      simp only [num_inr, Enum.card_sum, Enum.card_fin, hc, Nat.add_zero]
      simp
  unfold gOutT
  change encL ((Enum.labels _).map (fOut n p i)) = _
  rw [key, List.range_add, List.map_append, List.map_map]
  have h1 : (List.range (nOutN n p)).map
      (fun t => if t < nOutN n p then (frOutL n p).getD t 0 else oBase n p i + (t - nOutN n p)) =
      frOutL n p := by
    have hl := nOut_len n p
    calc (List.range (nOutN n p)).map
          (fun t => if t < nOutN n p then (frOutL n p).getD t 0 else oBase n p i + (t - nOutN n p))
        = (List.range (frOutL n p).length).map (fun t => (frOutL n p).getD t 0) := by
          rw [hl]
          exact List.map_congr_left (fun t ht => by rw [List.mem_range] at ht; simp only [ht, ↓reduceIte])
      _ = frOutL n p := getD_range_map _
  have h2 : (List.range (ptF (nOutN n p) 0)).map
      ((fun t => if t < nOutN n p then (frOutL n p).getD t 0 else oBase n p i + (t - nOutN n p)) ∘
        (fun u => nOutN n p + u)) = (List.range (ptF (nOutN n p) 0)).map (fun u => oBase n p i + u) :=
    List.map_congr_left (fun u _ => by
      simp only [Function.comp_apply, show ¬ (nOutN n p + u < nOutN n p) by omega, ↓reduceIte,
        Nat.add_sub_cancel_left])
  rw [h1, h2]

/-! ### The input port -/

/-- The numbering of the input-port test. -/
noncomputable abbrev fIn : PortW (nInX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) (Prm.K₁ n p) → ℕ :=
  (num : WL n p (i + 1) → ℕ) ∘ poolInl ∘
    ιEnc0 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) ∘
    gIn (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WPE n p) (ιSE n p)

/-- The numbers of the tested wires of the input port. -/
noncomputable def frInL : List ℕ :=
  (Explicit.subList (fun w : EWXE n p => frInX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) w = false)).map num

theorem frInL_eq : frInL n p = (List.range (nInN n p)).map (fun u => Prm.K₁ n p + u) := by
  unfold frInL
  rw [subList_map_num _ (fun t => t < 0 ∨ (Prm.K₁ n p ≤ t ∧ t < Prm.K₁ n p) ∨ Prm.K₁ n p ≤ t)
    (fun x => by rw [frIn_iff]; omega), card_EWXE]
  have h1 : Prm.K₁ n p ≤ ewxN n p := by simp only [ewxN, ewxF]; omega
  rw [range_filter3 0 (Prm.K₁ n p) (Prm.K₁ n p) (Prm.K₁ n p) _ (by omega) le_rfl le_rfl h1]
  simp only [List.range_zero, Nat.sub_self, List.map_nil, List.nil_append]
  rfl

theorem gIn_ll (z : Fin (nInX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Prm.L n p) (fieldDeg n) (Prm.K₁ n p))) :
    gIn (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WPE n p) (ιSE n p) (Sum.inl (Sum.inl z)) =
      Sum.inl ((Explicit.equivFinS (fun w : EWXE n p => frInX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p)
        (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) w = false)).symm z : EWXE n p) := by
  simp only [gIn, portG, Sum.elim_inl, Explicit.ιTestX, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, Function.Embedding.coe_subtype, Function.Embedding.coeFn_mk]

theorem gIn_lr (b : Fin (Prm.K₁ n p)) :
    gIn (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WPE n p) (ιSE n p) (Sum.inl (Sum.inr b)) = Sum.inl (Sum.inl b : EWXE n p) := by
  simp only [gIn, portG, Sum.elim_inl, Sum.elim_inr, ιIdxX]
  rfl

theorem gIn_r (a : LX.LPtA (nInX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) (Prm.K₁ n p)) :
    gIn (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WPE n p) (ιSE n p) (Sum.inr a) =
      Sum.inr (ιSE n p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))) := by
  simp only [gIn, portG, Sum.elim_inr, ptEmbX, pxTi, Function.Embedding.coeFn_mk]
  rfl

theorem nIn_len : (frInL n p).length = nInN n p := by
  rw [frInL_eq]; simp

theorem fIn_ll (z : Fin (nInX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Prm.L n p) (fieldDeg n) (Prm.K₁ n p))) :
    fIn n p i (Sum.inl (Sum.inl z)) = Prm.K₁ n p + z := by
  show (num : WL n p (i + 1) → ℕ) (poolInl (ιEnc0 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)
    (gIn (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WPE n p) (ιSE n p) (Sum.inl (Sum.inl z))))) = _
  have hz : (z : ℕ) < (frInL n p).length := by rw [nIn_len]; exact lt_of_lt_of_eq z.2 (card_nIn ..)
  rw [gIn_ll, num_enc, Explicit.equivFinS_symm_apply]
  have e1 : (frInL n p)[(z : ℕ)] = Prm.K₁ n p + z := by
    simp only [frInL_eq, List.getElem_map, List.getElem_range]
  rw [← e1]
  simp only [frInL, List.getElem_map]
  rfl

theorem fIn_lr (b : Fin (Prm.K₁ n p)) : fIn n p i (Sum.inl (Sum.inr b)) = b := by
  show (num : WL n p (i + 1) → ℕ) (poolInl (ιEnc0 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)
    (gIn (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WPE n p) (ιSE n p) (Sum.inl (Sum.inr b))))) = _
  rw [gIn_lr, num_enc, num_inl, num_fin]

theorem fIn_r (a : LX.LPtA (nInX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) (Prm.K₁ n p)) :
    fIn n p i (Sum.inr a) = iBase n p i + num a := by
  show (num : WL n p (i + 1) → ℕ) (poolInl (ιEnc0 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)
    (gIn (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WPE n p) (ιSE n p) (Sum.inr a)))) = _
  rw [gIn_r, num_poolW, num_stpool]
  simp only [num_inr, card_LDtA, card_PrepA, card_LPMixA, card_LPDecA, card_LBsA, card_LPtA,
    card_nOut]
  simp only [iBase, oBase, sBase]
  ring

theorem card_portIn : Enum.card (PortW (nInX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) (Prm.K₁ n p)) =
    nInN n p + (Prm.K₁ n p + ptF (nInN n p) (Prm.K₁ n p)) := by
  rw [Enum.card_sum, card_LPtA, Enum.card_sum, Enum.card_fin, Enum.card_fin, card_nIn, Nat.add_assoc]

/-- **The numbering of the input-port test.** -/
theorem gInT_eq : gInT n p i =
    encL ((List.range (nInN n p)).map (fun u => Prm.K₁ n p + u) ++ (List.range (Prm.K₁ n p) ++
      (List.range (ptF (nInN n p) (Prm.K₁ n p))).map (fun u => iBase n p i + u))) := by
  have hc : nInX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p) = nInN n p := card_nIn ..
  let g : ℕ → ℕ := fun t => if t < nInN n p then Prm.K₁ n p + t else
    if t < nInN n p + Prm.K₁ n p then t - nInN n p else iBase n p i + (t - nInN n p - Prm.K₁ n p)
  have key : (Enum.labels (PortW (nInX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) (Prm.K₁ n p))).map (fIn n p i) =
      (List.range (nInN n p + (Prm.K₁ n p + ptF (nInN n p) (Prm.K₁ n p)))).map g := by
    rw [← card_portIn]
    apply labels_map
    rintro ((z | b) | a)
    · rw [fIn_ll, num_inl, num_inl, num_fin]
      have hz : (z : ℕ) < nInN n p := lt_of_lt_of_eq z.2 hc
      simp only [g, hz, ↓reduceIte]
    · rw [fIn_lr, num_inl, num_inr, num_fin]
      simp only [Enum.card_fin, hc, g]
      have := b.2
      simp only [show ¬ (nInN n p + (b : ℕ) < nInN n p) by omega,
        show nInN n p + (b : ℕ) < nInN n p + Prm.K₁ n p by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    · rw [fIn_r, num_inr]
      simp only [Enum.card_sum, Enum.card_fin, hc, g]
      simp only [show ¬ (nInN n p + Prm.K₁ n p + num a < nInN n p) by omega,
        show ¬ (nInN n p + Prm.K₁ n p + num a < nInN n p + Prm.K₁ n p) by omega, ↓reduceIte]
      congr 1
      omega
  unfold gInT
  change encL ((Enum.labels _).map (fIn n p i)) = _
  rw [key]
  simp only [List.range_add, List.map_append, List.map_map, Function.comp_def]
  have h1 : (List.range (nInN n p)).map g = (List.range (nInN n p)).map (fun u => Prm.K₁ n p + u) :=
    List.map_congr_left (fun t ht => by rw [List.mem_range] at ht; simp only [g, ht, ↓reduceIte])
  have h2 : (List.range (Prm.K₁ n p)).map (fun x => g (nInN n p + x)) = List.range (Prm.K₁ n p) := by
    conv_rhs => rw [← List.map_id (List.range (Prm.K₁ n p))]
    exact List.map_congr_left (fun t ht => by
      rw [List.mem_range] at ht
      simp only [g, id, show ¬ (nInN n p + t < nInN n p) by omega,
        show nInN n p + t < nInN n p + Prm.K₁ n p by omega, ↓reduceIte, Nat.add_sub_cancel_left])
  have h3 : (List.range (ptF (nInN n p) (Prm.K₁ n p))).map (fun x => g (nInN n p + (Prm.K₁ n p + x))) =
      (List.range (ptF (nInN n p) (Prm.K₁ n p))).map (fun u => iBase n p i + u) :=
    List.map_congr_left (fun t _ => by
      simp only [g, show ¬ (nInN n p + (Prm.K₁ n p + t) < nInN n p) by omega,
        show ¬ (nInN n p + (Prm.K₁ n p + t) < nInN n p + Prm.K₁ n p) by omega, ↓reduceIte]
      congr 1
      omega)
  rw [h1, h2, h3]

/-! ### The exchange with the child -/

/-- The numbering of the exchange with the child. -/
noncomputable abbrev fSw (hi : i ≤ Prm.J n) : SwpW (Prm.K₁ n p) → ℕ :=
  (num : WL n p (i + 1) → ℕ) ∘ poolInl ∘
    gSw (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i) (WPE n p) (ιSE n p) (ciE n p i hi)

theorem fSw_ll (hi : i ≤ Prm.J n) (j : Fin (Prm.K₁ n p)) :
    fSw n p i hi (Sum.inl (Sum.inl j)) = 2 * Prm.K₁ n p + gWN n p + j := by
  have e : gSw (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i) (WPE n p) (ιSE n p) (ciE n p i hi)
      (Sum.inl (Sum.inl j)) = Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr j)))) : EWXE n p)) := rfl
  show (num : WL n p (i + 1) → ℕ) (poolInl (gSw (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i)
    (WPE n p) (ιSE n p) (ciE n p i hi) (Sum.inl (Sum.inl j)))) = _
  rw [e]
  have h := num_ll (B := WRE n p i) (C := WPE n p ⊕ QA (rCh n p) (Prm.L n p))
    (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr j)))) : EWXE n p)
  refine h.trans ?_
  simp only [num_inr, num_inl, Enum.card_sum, Enum.card_fin, card_sigma, num_fin, gWN]
  ring

theorem fSw_lr (hi : i ≤ Prm.J n) (j : Fin (Prm.K₁ n p)) :
    fSw n p i hi (Sum.inl (Sum.inr j)) = ewxN n p + j := by
  have e : gSw (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i) (WPE n p) (ιSE n p) (ciE n p i hi)
      (Sum.inl (Sum.inr j)) = Sum.inl (Sum.inr (ιChE n p i j)) := by
    show Sum.inl (Sum.inr ((ciE n p i hi).ι j)) = _
    rw [ciE_ι]
  show (num : WL n p (i + 1) → ℕ) (poolInl (gSw (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i)
    (WPE n p) (ιSE n p) (ciE n p i hi) (Sum.inl (Sum.inr j)))) = _
  rw [e]
  have h := num_lr (A := EWXE n p) (C := WPE n p ⊕ QA (rCh n p) (Prm.L n p)) (ιChE n p i j)
  rw [card_EWXE, num_ιChE] at h
  exact h

theorem fSw_r (hi : i ≤ Prm.J n) (a : LX.LBsA (Prm.K₁ n p)) :
    fSw n p i hi (Sum.inr a) = sBase n p i + num a := by
  have e : gSw (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i) (WPE n p) (ιSE n p) (ciE n p i hi)
      (Sum.inr a) = Sum.inr (ιSE n p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))) := rfl
  show (num : WL n p (i + 1) → ℕ) (poolInl (gSw (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i)
    (WPE n p) (ιSE n p) (ciE n p i hi) (Sum.inr a))) = _
  rw [e]
  have h := num_rl (A := WRE n p (i + 1)) (C := QA (rCh n p) (Prm.L n p))
    (ιSE n p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))))
  rw [card_WRE, num_stpool] at h
  refine h.trans ?_
  simp only [num_inr, num_inl, card_LDtA, card_PrepA, card_LPMixA, card_LPDecA]
  simp only [sBase, wreS]
  ring

theorem card_swp : Enum.card (SwpW (Prm.K₁ n p)) = Prm.K₁ n p + (Prm.K₁ n p + bsF (Prm.K₁ n p)) := by
  rw [Enum.card_sum, card_LBsA, Enum.card_sum, Enum.card_fin, Nat.add_assoc]

/-- **The numbering of the exchange with the child.** -/
theorem gSwT_eq (hi : i ≤ Prm.J n) : gSwT n p i hi =
    encL ((List.range (Prm.K₁ n p)).map (fun u => 2 * Prm.K₁ n p + gWN n p + u) ++
      ((List.range (Prm.K₁ n p)).map (fun u => ewxN n p + u) ++
        (List.range (bsF (Prm.K₁ n p))).map (fun u => sBase n p i + u))) := by
  let g : ℕ → ℕ := fun t => if t < Prm.K₁ n p then 2 * Prm.K₁ n p + gWN n p + t else
    if t < Prm.K₁ n p + Prm.K₁ n p then ewxN n p + (t - Prm.K₁ n p) else
      sBase n p i + (t - Prm.K₁ n p - Prm.K₁ n p)
  have key : (Enum.labels (SwpW (Prm.K₁ n p))).map (fSw n p i hi) =
      (List.range (Prm.K₁ n p + (Prm.K₁ n p + bsF (Prm.K₁ n p)))).map g := by
    rw [← card_swp]
    apply labels_map
    rintro ((j | j) | a)
    · rw [fSw_ll, num_inl, num_inl, num_fin]
      simp only [g, j.2, ↓reduceIte]
    · rw [fSw_lr, num_inl, num_inr, num_fin, Enum.card_fin]
      have := j.2
      simp only [g, show ¬ (Prm.K₁ n p + (j : ℕ) < Prm.K₁ n p) by omega,
        show Prm.K₁ n p + (j : ℕ) < Prm.K₁ n p + Prm.K₁ n p by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    · rw [fSw_r, num_inr, Enum.card_sum, Enum.card_fin]
      simp only [g, show ¬ (Prm.K₁ n p + Prm.K₁ n p + num a < Prm.K₁ n p) by omega,
        show ¬ (Prm.K₁ n p + Prm.K₁ n p + num a < Prm.K₁ n p + Prm.K₁ n p) by omega, ↓reduceIte]
      congr 1
      omega
  unfold gSwT
  change encL ((Enum.labels _).map (fSw n p i hi)) = _
  rw [key]
  simp only [List.range_add, List.map_append, List.map_map, Function.comp_def]
  have h1 : (List.range (Prm.K₁ n p)).map g =
      (List.range (Prm.K₁ n p)).map (fun u => 2 * Prm.K₁ n p + gWN n p + u) :=
    List.map_congr_left (fun t ht => by rw [List.mem_range] at ht; simp only [g, ht, ↓reduceIte])
  have h2 : (List.range (Prm.K₁ n p)).map (fun x => g (Prm.K₁ n p + x)) =
      (List.range (Prm.K₁ n p)).map (fun u => ewxN n p + u) :=
    List.map_congr_left (fun t ht => by
      rw [List.mem_range] at ht
      simp only [g, show ¬ (Prm.K₁ n p + t < Prm.K₁ n p) by omega,
        show Prm.K₁ n p + t < Prm.K₁ n p + Prm.K₁ n p by omega, ↓reduceIte, Nat.add_sub_cancel_left])
  have h3 : (List.range (bsF (Prm.K₁ n p))).map (fun x => g (Prm.K₁ n p + (Prm.K₁ n p + x))) =
      (List.range (bsF (Prm.K₁ n p))).map (fun u => sBase n p i + u) :=
    List.map_congr_left (fun t _ => by
      simp only [g, show ¬ (Prm.K₁ n p + (Prm.K₁ n p + t) < Prm.K₁ n p) by omega,
        show ¬ (Prm.K₁ n p + (Prm.K₁ n p + t) < Prm.K₁ n p + Prm.K₁ n p) by omega, ↓reduceIte]
      congr 1
      omega)
  rw [h1, h2, h3]

end TNC

end GenA2

end RS

end Refined

end LinearQuerySynthesis
