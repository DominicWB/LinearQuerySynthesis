import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.LvlT
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IDefs2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`pTgtT`: the lookup targets are the row scratch's label and record words, `offRS + j`. `gNT`: the
index `0, …, K₁ - 1`, the row scratch's words and offset from `offRS`, its flag, then the decoder
exchange's pool from `dBase`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TNC

open Elem Elem.GenQ NatW PrepGW Bin IBC.LP

variable (n p i : ℕ)

/-- The first wire of the row scratch among the encoder wires. -/
abbrev offRS : ℕ := 3 * Prm.K₁ n p + gWN n p + 1 +
  swxF (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)

/-- The first pool wire of the decoder exchange. -/
abbrev dBase : ℕ := sBase n p i - bsF (Prm.K₁ n p)

theorem num_rs (s : SWX (Prm.K₁ n p) (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
    (Prm.qQ n p) (rCh n p)) :
    num (Sum.inr (Sum.inr (Sum.inl s)) : EWXE n p) = offRS n p + num s := by
  simp only [num_inr, num_inl, Enum.card_sum, Enum.card_fin, card_sigma, offRS, gWN, swxF, kwF, card_KW]
  omega

theorem num_sll (e : EWXE n p) :
    (num : WL n p (i + 1) → ℕ) (poolInl (Sum.inl (Sum.inl e) :
      SWires (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) (WRE n p i) (WPE n p))) = num e :=
  num_ll (B := WRE n p i) (C := WPE n p ⊕ QA (rCh n p) (Prm.L n p)) e

/-- The numbering of the lookup targets. -/
noncomputable abbrev fTg (j : Fin ((ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)).K₁ +
    (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)).KW)) : ℕ :=
  (num : WL n p (i + 1) → ℕ) (poolInl
    (ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p)
      (Sum.inl (pTgtL (Fin (Prm.K₁ n p))
        (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) j))))

theorem fTg_eq (j : Fin ((ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)).K₁ +
    (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)).KW)) :
    fTg n p i j = offRS n p + j := by
  have hj : (j : ℕ) < Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) := j.2
  by_cases h : (j : ℕ) < Prm.K₁ n p
  · have e : ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inl (pTgtL (Fin (Prm.K₁ n p))
          (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) j)) =
        Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl ⟨j, h⟩)))))) := by
      simp only [ιRX, pTgtL, pTgtLF, Function.Embedding.coeFn_mk, ppW, h, ↓reduceDIte]
      rfl
    show (num : WL n p (i + 1) → ℕ) (poolInl (ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inl (pTgtL (Fin (Prm.K₁ n p))
        (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) j)))) = _
    rw [e, num_sll, num_rs, num_inl, num_inl, num_fin]
  · have e : ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inl (pTgtL (Fin (Prm.K₁ n p))
          (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) j)) =
        Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl
          ⟨j - Prm.K₁ n p, by omega⟩))))))) := by
      simp only [ιRX, pTgtL, pTgtLF, Function.Embedding.coeFn_mk, ppW, h, ↓reduceDIte]
      rfl
    show (num : WL n p (i + 1) → ℕ) (poolInl (ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inl (pTgtL (Fin (Prm.K₁ n p))
        (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) j)))) = _
    rw [e, num_sll, num_rs, num_inl, num_inr, num_inl, num_fin, Enum.card_fin, Fin.val_mk]
    omega

/-- **The lookup targets of the row permutation.** -/
theorem pTgtT_eq : pTgtT n p i = encL ((List.range (kmN n p)).map (fun u => offRS n p + u)) := by
  have hl : (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)).K₁ +
      (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)).KW = kmN n p := by
    rw [ppW_KW, card_KW]
  have hlist : List.ofFn (fTg n p i) = (List.range (kmN n p)).map (fun u => offRS n p + u) := by
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_map, List.length_range, hl])
      (fun j h1 h2 => ?_)
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range, fTg_eq]
  unfold pTgtT
  change encL (List.ofFn (fTg n p i)) = _
  rw [hlist]

/-! ### The label exchange -/

abbrev kwN : ℕ := kwF (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)

/-- The numbering of the label exchange. -/
noncomputable abbrev fN (w : PW (Fin (Prm.K₁ n p)) (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3)) ⊕ LX.LPDecA (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) : ℕ :=
  (num : WL n p (i + 1) → ℕ) (poolInl
    (ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inl (Sum.map id (pxDc (ιSE n p)) w))))

theorem num_spool (w : WPE n p) :
    (num : WL n p (i + 1) → ℕ) (poolInl (Sum.inr w :
      SWires (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) (WRE n p i) (WPE n p))) = wreS n p i + num w := by
  have h := num_rl (A := WRE n p (i + 1)) (C := QA (rCh n p) (Prm.L n p)) w
  rw [card_WRE] at h
  exact h

theorem fN_eq (w : PW (Fin (Prm.K₁ n p)) (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3)) ⊕ LX.LPDecA (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) :
    fN n p i w = (fun t => if t < Prm.K₁ n p then t else
      if t < 3 * Prm.K₁ n p + kwN n p + Prm.qQ n p then offRS n p + (t - Prm.K₁ n p) else
      if t = 3 * Prm.K₁ n p + kwN n p + Prm.qQ n p then
        offRS n p + (2 * Prm.K₁ n p + kwN n p + Prm.qQ n p) + rCh n p + 2 else
      dBase n p i + (t - (3 * Prm.K₁ n p + kwN n p + Prm.qQ n p + 1))) (num w) := by
  have hKW : CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) = kwN n p := card_KW ..
  rcases w with (((j | t) | (j | z)) | d)
  · have e : ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inl (Sum.map id (pxDc (ιSE n p)) (Sum.inl (Sum.inl (Sum.inl j))))) =
        (Sum.inl (Sum.inl (Sum.inl j)) : SWires (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)) := by
      simp only [ιRX, Function.Embedding.coeFn_mk, Sum.map_inl]
      rfl
    show (num : WL n p (i + 1) → ℕ) (poolInl (ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)
      (Sum.inl (Sum.map id (pxDc (ιSE n p)) (Sum.inl (Sum.inl (Sum.inl j))))))) = _
    rw [e, num_sll, num_inl, num_inl, num_inl, num_inl, num_fin]
    simp only [j.2, ↓reduceIte]
  · have e : ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inl (Sum.map id (pxDc (ιSE n p)) (Sum.inl (Sum.inl (Sum.inr t))))) =
        (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl t))))) : SWires (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)) := by
      simp only [ιRX, Function.Embedding.coeFn_mk, Sum.map_inl]
      rfl
    show (num : WL n p (i + 1) → ℕ) (poolInl (ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)
      (Sum.inl (Sum.map id (pxDc (ιSE n p)) (Sum.inl (Sum.inl (Sum.inr t))))))) = _
    rw [e, num_sll, num_rs, num_inl, num_inl, num_inl, num_inr, Enum.card_fin]
    have ht := num_lt t
    simp only [Enum.card_sum, Enum.card_fin, ppW, hKW] at ht
    simp only [show ¬ (Prm.K₁ n p + num t < Prm.K₁ n p) by omega,
      show Prm.K₁ n p + num t < 3 * Prm.K₁ n p + kwN n p + Prm.qQ n p by omega, ↓reduceIte]
    congr 1
    omega
  · have e : ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inl (Sum.map id (pxDc (ιSE n p)) (Sum.inl (Sum.inr (Sum.inl j))))) =
        (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl j)))))) : SWires (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)) := by
      simp only [ιRX, Function.Embedding.coeFn_mk, Sum.map_inl]
      rfl
    show (num : WL n p (i + 1) → ℕ) (poolInl (ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)
      (Sum.inl (Sum.map id (pxDc (ιSE n p)) (Sum.inl (Sum.inr (Sum.inl j))))))) = _
    rw [e, num_sll, num_rs]
    simp only [num_inl, num_inr, num_fin]
    have hj := j.2
    simp only [Enum.card_sum, Enum.card_fin, ppW, hKW] at hj ⊢
    simp only [show ¬ (Prm.K₁ n p + (Prm.K₁ n p + (kwN n p + Prm.K₁ n p)) + (j : ℕ) < Prm.K₁ n p) by omega,
      show Prm.K₁ n p + (Prm.K₁ n p + (kwN n p + Prm.K₁ n p)) + (j : ℕ) <
        3 * Prm.K₁ n p + kwN n p + Prm.qQ n p by omega, ↓reduceIte]
    congr 1
    omega
  · have e : ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inl (Sum.map id (pxDc (ιSE n p)) (Sum.inl (Sum.inr (Sum.inr z))))) =
        (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0)))))))) : SWires (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)) := by
      simp only [ιRX, Function.Embedding.coeFn_mk, Sum.map_inl]
      rfl
    show (num : WL n p (i + 1) → ℕ) (poolInl (ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)
      (Sum.inl (Sum.map id (pxDc (ιSE n p)) (Sum.inl (Sum.inr (Sum.inr z))))))) = _
    rw [e, num_sll, num_rs]
    have hz : z = 0 := Subsingleton.elim _ _
    subst hz
    simp only [num_inl, num_inr, num_fin, Fin.val_zero]
    simp only [Enum.card_sum, Enum.card_fin, ppW, hKW]
    split_ifs <;> omega
  · have e : ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inl (Sum.map id (pxDc (ιSE n p)) (Sum.inr d))) =
        (Sum.inr (ιSE n p (Sum.inr (Sum.inr (Sum.inr (Sum.inl d))))) : SWires (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)) := by
      simp only [ιRX, Function.Embedding.coeFn_mk, Sum.map_inr]
      rfl
    show (num : WL n p (i + 1) → ℕ) (poolInl (ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)
      (Sum.inl (Sum.map id (pxDc (ιSE n p)) (Sum.inr d))))) = _
    rw [e, num_spool, num_stpool, num_inr]
    simp only [num_inr, num_inl]
    simp only [card_LDtA, card_PrepA, card_LPMixA]
    simp only [Enum.card_sum, Enum.card_fin, ppW, hKW]
    simp only [show ¬ (Prm.K₁ n p + (Prm.K₁ n p + (kwN n p + Prm.K₁ n p)) + (Prm.qQ n p + 1) + num d <
        Prm.K₁ n p) by omega,
      show ¬ (Prm.K₁ n p + (Prm.K₁ n p + (kwN n p + Prm.K₁ n p)) + (Prm.qQ n p + 1) + num d <
        3 * Prm.K₁ n p + kwN n p + Prm.qQ n p) by omega,
      show ¬ (Prm.K₁ n p + (Prm.K₁ n p + (kwN n p + Prm.K₁ n p)) + (Prm.qQ n p + 1) + num d =
        3 * Prm.K₁ n p + kwN n p + Prm.qQ n p) by omega, ↓reduceIte]
    simp only [dBase, sBase]
    omega

theorem card_PWD : Enum.card (PW (Fin (Prm.K₁ n p)) (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3)) ⊕ LX.LPDecA (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) =
    Prm.K₁ n p + ((2 * Prm.K₁ n p + kwN n p + Prm.qQ n p) + (1 + bsF (Prm.K₁ n p))) := by
  have hKW : CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) = kwN n p := card_KW ..
  rw [Enum.card_sum, card_LPDecA]
  simp only [Enum.card_sum, Enum.card_fin, ppW, hKW]
  omega

/-- **The label exchange of the row permutation.** -/
theorem gNT_eq : gNT n p i = encL (List.range (Prm.K₁ n p) ++
    ((List.range (2 * Prm.K₁ n p + kwN n p + Prm.qQ n p)).map (fun u => offRS n p + u) ++
      ((offRS n p + (2 * Prm.K₁ n p + kwN n p + Prm.qQ n p) + rCh n p + 2) ::
        (List.range (bsF (Prm.K₁ n p))).map (fun u => dBase n p i + u)))) := by
  let g : ℕ → ℕ := fun t => if t < Prm.K₁ n p then t else
      if t < 3 * Prm.K₁ n p + kwN n p + Prm.qQ n p then offRS n p + (t - Prm.K₁ n p) else
      if t = 3 * Prm.K₁ n p + kwN n p + Prm.qQ n p then
        offRS n p + (2 * Prm.K₁ n p + kwN n p + Prm.qQ n p) + rCh n p + 2 else
      dBase n p i + (t - (3 * Prm.K₁ n p + kwN n p + Prm.qQ n p + 1))
  have key : (Enum.labels (PW (Fin (Prm.K₁ n p)) (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3)) ⊕ LX.LPDecA (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
        (Prm.D n p + 3)))).map (fN n p i) =
      (List.range (Prm.K₁ n p + ((2 * Prm.K₁ n p + kwN n p + Prm.qQ n p) + (1 + bsF (Prm.K₁ n p))))).map g := by
    rw [← card_PWD]
    exact labels_map _ _ (fN_eq n p i)
  unfold gNT
  change encL ((Enum.labels _).map (fN n p i)) = _
  rw [key]
  have hg3 : ∀ t, g t = if t < Prm.K₁ n p then t else
      if t < 3 * Prm.K₁ n p + kwN n p + Prm.qQ n p then offRS n p + (t - Prm.K₁ n p) else
      if t = 3 * Prm.K₁ n p + kwN n p + Prm.qQ n p then
        offRS n p + (2 * Prm.K₁ n p + kwN n p + Prm.qQ n p) + rCh n p + 2 else
      dBase n p i + (t - (3 * Prm.K₁ n p + kwN n p + Prm.qQ n p + 1)) := fun _ => rfl
  generalize hc : 2 * Prm.K₁ n p + kwN n p + Prm.qQ n p = c
  have h3K : 3 * Prm.K₁ n p + kwN n p + Prm.qQ n p = Prm.K₁ n p + c := by omega
  simp only [List.range_add, List.map_append, List.map_map, Function.comp_def, List.range_one,
    List.map_cons, List.cons_append, List.nil_append]
  have h1 : (List.range (Prm.K₁ n p)).map g = List.range (Prm.K₁ n p) := by
    conv_rhs => rw [← List.map_id (List.range (Prm.K₁ n p))]
    exact List.map_congr_left (fun t ht => by rw [List.mem_range] at ht; rw [hg3]; simp only [ht, ↓reduceIte, id])
  have h2 : (List.range c).map (fun x => g (Prm.K₁ n p + x)) = (List.range c).map (fun u => offRS n p + u) :=
    List.map_congr_left (fun t ht => by
      rw [List.mem_range] at ht
      rw [hg3, h3K]
      simp only [show ¬ (Prm.K₁ n p + t < Prm.K₁ n p) by omega,
        show Prm.K₁ n p + t < Prm.K₁ n p + c by omega, ↓reduceIte, Nat.add_sub_cancel_left])
  have h3 : g (Prm.K₁ n p + (c + 0)) = offRS n p + c + rCh n p + 2 := by
    rw [hg3, h3K, hc]
    split_ifs <;> omega
  have h4 : (List.range (bsF (Prm.K₁ n p))).map (fun x => g (Prm.K₁ n p + (c + (1 + x)))) =
      (List.range (bsF (Prm.K₁ n p))).map (fun u => dBase n p i + u) :=
    List.map_congr_left (fun t _ => by
      rw [hg3, h3K]
      split_ifs <;> omega)
  rw [h1, h2, h3, h4]

end TNC

end GenA2

end RS

end Refined

end LinearQuerySynthesis
