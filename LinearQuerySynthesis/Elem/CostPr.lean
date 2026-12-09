/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.StgTools
import LinearQuerySynthesis.SLLen

/-!
# Gate counts: the operations, the compiled programs, the preparations

* `length_lowerPerm_le`, `length_wordActC_le'`, `length_wordPhaseC_le'`: the circuits of
  let-programs, from `length_letsCirc_le` (no range conditions).
* `length_binSwapC_le`, `length_portC_le`: the binary exchange and the port test.
* the gates of the flagged preparation for general parameters: `length_pSubC_le`, …,
  `length_pUC_le`, `length_pPhC_le`, the exchanges `length_pDecC_le`, `length_pMixC_le`, and
  **`gates_pOps_le`**: `pOps` has at most `prepG pp Lw + |ex|` gates for rotation words of length
  at most `Lw`.
-/

set_option synthInstance.maxSize 4096

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### Circuits of let-programs -/

section Prog

variable {W : Type*} [DecidableEq W] [Fintype W]

theorem length_lowerPerm_le (Wd : ℕ) {n G : ℕ} (inW outW : Fin n ↪ W)
    (pad : Fin n × Fin (Wd - 1) → W) (work : Fin G → W) (dflt : W) (esF esI : List WExp)
    (oF oI : Fin n → ℕ × ℕ) {B : ℕ} (hF : 2 + 6 * Wd ^ 2 * letsSize esF ≤ B)
    (hI : 2 + 6 * Wd ^ 2 * letsSize esI ≤ B) :
    (RCirc.lower (wordPermRC Wd inW outW pad work dflt esF esI oF oI)).length ≤
      19 * (8 * B + 5 * n) := by
  have h1 := RCirc.length_lower_le (wordPermRC Wd inW outW pad work dflt esF esI oF oI)
  have h2 := length_wordPermRC_le Wd inW outW pad work dflt esF esI oF oI
  have h3 := (length_letsCirc_le Wd n esF).trans hF
  have h4 := (length_letsCirc_le Wd n esI).trans hI
  omega

theorem length_wordActC_le' (Wd : ℕ) {n m G : ℕ} (inW : Fin n ↪ W) (outW : Fin m ↪ W)
    (pad : Fin n × Fin (Wd - 1) → W) (work : Fin G → W) (dflt : W) (es : List WExp)
    (o : Fin m → ℕ × ℕ) (c : ECirc W) {B : ℕ} (hB : 2 + 6 * Wd ^ 2 * letsSize es ≤ B) :
    (wordActC Wd inW outW pad work dflt es o c).length ≤ 2 * (19 * (4 * B + m)) + c.length := by
  have h1 := length_wordActC_le Wd inW outW pad work dflt es o c
  have h2 := (length_letsCirc_le Wd n es).trans hB
  omega

theorem length_wordPhaseC_le' (Wd : ℕ) {n G : ℕ} (inW : Fin n ↪ W)
    (pad : Fin n × Fin (Wd - 1) → W) (work : Fin G → W) (dflt a : W) (es : List WExp)
    (o : ℕ × ℕ) {B : ℕ} (hB : 2 + 6 * Wd ^ 2 * letsSize es ≤ B) :
    (wordPhaseC Wd inW pad work dflt a es o).length ≤ 2 * (19 * (4 * B + 1)) + 4 := by
  have h1 := length_wordPhaseC_le Wd inW pad work dflt a es o
  have h2 := (length_letsCirc_le Wd n es).trans hB
  omega

theorem length_onWs_map {k : ℕ} {W' : Type*} (f : Fin k → W') (w : List OG) :
    ((onWs (fun _ : Fin k => w)).map f).length ≤ k * w.length := by
  rw [ECirc.length_map]
  exact length_onWs _ (fun _ => le_rfl)

/-- The binary exchange. -/
theorem length_binSwapC_le {K : ℕ} (D : ℕ) (ιa ιc : Fin K ↪ W) (hac : ∀ i j, ιa i ≠ ιc j)
    (pa : BsA K ↪ W) :
    (binSwapC D ιa ιc hac pa).length ≤ 19 * (8 * bsG K + 5 * (K + K)) :=
  length_lowerPerm_le _ _ _ _ _ _ _ _ _ _ (by rw [letsSize_decProg]; unfold bsG; exact le_rfl)
    (by rw [letsSize_decProg]; unfold bsG; exact le_rfl)

/-- The port test. -/
theorem length_portC_le {n K Wd : ℕ} (m D : ℕ) (ιz : Fin n ↪ W) (ιb : Fin K ↪ W)
    (hzb : ∀ i j, ιz i ≠ ιb j) (pa : PtA n K Wd ↪ W) (o : ℕ) :
    (portC m D ιz ιb hzb pa o).length ≤ 2 * (19 * (4 * ptG n K Wd + 1)) + 4 :=
  length_wordPhaseC_le' _ _ _ _ _ _ _ _ (by rw [letsSize_portProg]; unfold ptG; exact le_rfl)

end Prog

/-! ### The gates of the preparation -/

section Prep

variable (pp : PPar) (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P]
  [DecidableEq P]

theorem length_pSubC_le (pa : PSubA pp ↪ P) :
    (pSubC pp WT pa).length ≤ 19 * (8 * pSubG pp + 5 * (pp.K₂ + pp.q)) := by
  have hB : ∀ fwd, 2 + 6 * pSubWd pp ^ 2 * letsSize (subProg pp.K₂ pp.q
      ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn) ((pp.Qn + 1) * pp.Bn) (pl₀ pp) fwd) ≤ pSubG pp :=
    fun fwd => by
      have := letsSize_subProg pp.K₂ pp.q ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn)
        ((pp.Qn + 1) * pp.Bn) (pl₀ pp) fwd
      unfold pSubG
      gcongr
  exact length_lowerPerm_le _ _ _ _ _ _ _ _ _ _ (hB true) (hB false)

theorem length_pXorC_le (pa : PXorA pp ↪ P) :
    (pXorC pp WT pa).length ≤ 19 * (8 * pXG pp + 5 * (pp.Kh + pp.q)) :=
  length_lowerPerm_le _ _ _ _ _ _ _ _ _ _ (by rw [letsSize_xorEs]; unfold pXG; exact le_rfl)
    (by rw [letsSize_xorEs]; unfold pXG; exact le_rfl)

theorem length_pHhC_le (pa : PXorA pp ↪ P) :
    (pHhC pp WT pa).length ≤ 8 * pp.q + 19 * (8 * pXG pp + 5 * (pp.Kh + pp.q)) := by
  unfold pHhC
  have h1 := length_onWs_map (pOffW WT pp (P := P)) (owAdj vWord)
  have h2 := length_onWs_map (pOffW WT pp (P := P)) vWord
  have h3 := length_pXorC_le pp WT pa
  simp only [List.length_append]
  rw [length_owAdj] at h1
  have hv : vWord.length = 4 := rfl
  rw [hv] at h1 h2
  omega

variable {Lw : ℕ}

theorem length_pDgC_le (pa : PDgA pp ↪ P) {wd : ℝ → List OG} (hwL : ∀ β, (wd β).length ≤ Lw) :
    (pDgC pp WT pa wd).length ≤ 2 * (19 * (4 * pDG pp + pp.b)) + pp.b * (2 * Lw + 2) := by
  have hc := length_ctwsC_le wd hwL (pDgList pp WT pa)
  have hl : (pDgList pp WT pa).length = pp.b := by simp [pDgList]
  rw [hl] at hc
  have h := length_wordActC_le' (pDWd pp) (pDgIn pp WT) (pDgOut pp WT pa) (pDgPad pp WT pa)
    (pDgWork pp WT pa) (pDgWork pp WT pa ⟨0, by unfold pDG; omega⟩) (pDgP pp) (dgO pp.K₂ pp.b pp.q)
    (ctwsC wd (pDgList pp WT pa)) (B := pDG pp) (by
      have := letsSize_dgProg pp.K₂ pp.b pp.q ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn)
        ((pp.Qn + 1) * pp.Bn) pp.bB (pp.Qn + 1) (pd₀ pp)
      unfold pDG
      gcongr)
  unfold pDgC
  omega

theorem length_pCrC_le (pa : PDgA pp ↪ P) {wd : ℝ → List OG} (hwL : ∀ β, (wd β).length ≤ Lw) :
    (pCrC pp WT pa wd).length ≤ 6 + (2 * (19 * (4 * pDG pp + pp.b)) + pp.b * (2 * Lw + 2)) := by
  unfold pCrC
  have h1 := length_onWs_map (pFlagW WT pp (P := P)) (owAdj wWord)
  have h2 := length_onWs_map (pFlagW WT pp (P := P)) wWord
  have h3 := length_pDgC_le pp WT pa hwL
  simp only [List.length_append]
  rw [length_owAdj] at h1
  have hw : wWord.length = 3 := rfl
  rw [hw] at h1 h2
  omega

/-- The bound of the attenuated preparation `A`. -/
abbrev pAB (pp : PPar) (Lw : ℕ) : ℕ :=
  8 * pp.q + 19 * (8 * pXG pp + 5 * (pp.Kh + pp.q)) +
    (6 + (2 * (19 * (4 * pDG pp + pp.b)) + pp.b * (2 * Lw + 2)))

theorem length_pAC_le (pD : PDgA pp ↪ P) (pX : PXorA pp ↪ P) {wd : ℝ → List OG}
    (hwL : ∀ β, (wd β).length ≤ Lw) : (pAC pp WT pD pX wd).length ≤ pAB pp Lw := by
  unfold pAC
  have h1 := length_pHhC_le pp WT pX
  have h2 := length_pCrC_le pp WT pD hwL
  simp only [List.length_append]
  unfold pAB
  omega

theorem length_pNC_le (pa : PN0A pp ↪ P) :
    (pNC pp WT pa).length ≤ 2 * (19 * (4 * pNG pp + 1)) + 4 :=
  length_wordPhaseC_le' _ _ _ _ _ _ _ _ (by rw [letsSize_n0Prog]; unfold pNG; exact le_rfl)

/-- The bound of the interval unitary `U`. -/
abbrev pUB (pp : PPar) (Lw : ℕ) : ℕ :=
  3 * pAB pp Lw + 4 + (2 * (19 * (4 * pNG pp + 1)) + 4) + 6

theorem length_pUC_le (pD : PDgA pp ↪ P) (pX : PXorA pp ↪ P) (pN : PN0A pp ↪ P)
    {wd : ℝ → List OG} (hwL : ∀ β, (wd β).length ≤ Lw) :
    (pUC pp WT pD pX pN wd).length ≤ pUB pp Lw := by
  unfold pUC
  have h1 := length_pAC_le pp WT pD pX hwL
  have h2 := length_pNC_le pp WT pN
  simp only [List.length_append, ECirc.length_adj, length_zW, length_xW]
  unfold pUB
  omega

theorem length_pPhC_le (pa : PPhA pp ↪ P) {wd : ℝ → List OG} (hwL : ∀ β, (wd β).length ≤ Lw) :
    (pPhC pp WT pa wd).length ≤ 2 * (19 * (4 * pPhG pp + pp.bB)) + pp.bB * (2 * Lw + 2) := by
  have hc := length_ctwsC_le wd hwL (pPhList pp WT pa)
  have hl : (pPhList pp WT pa).length = pp.bB := by simp [pPhList]
  rw [hl] at hc
  have h := length_wordActC_le' (pPhWd pp) (pPhIn pp WT) (pPhOut pp WT pa) (pPhPad pp WT pa)
    (pPhWork pp WT pa) (pPhAnc pp WT pa)
    (phProg pp.K₂ ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn) (pk₀ pp)) (pPhO pp)
    (ctwsC wd (pPhList pp WT pa)) (B := pPhG pp)
    (by rw [letsSize_phProg]; unfold pPhG; exact le_rfl)
  unfold pPhC
  omega

/-- The exchange for binary targets. -/
theorem length_pDecC_le (D : ℕ) (pa : PDecA pp ↪ P) :
    (pDecC pp D pa).length ≤ 19 * (8 * pDecG pp + 5 * (pp.K₁ + pp.K₁)) :=
  length_lowerPerm_le _ _ _ _ _ _ _ _ _ _ (by rw [letsSize_decProg]; unfold pDecG; exact le_rfl)
    (by rw [letsSize_decProg]; unfold pDecG; exact le_rfl)

/-- The exchange for mixed targets. -/
theorem length_pMixC_le (mX mY cY D : ℕ) (pa : PMixA pp mX mY ↪ P) :
    (pMixC pp mX mY cY D pa).length ≤ 19 * (8 * pMixG pp mX mY + 5 * pMixN pp mX mY) :=
  length_lowerPerm_le _ _ _ _ _ _ _ _ _ _ (by rw [letsSize_mixProg]; unfold pMixG; exact le_rfl)
    (by rw [letsSize_mixProg]; unfold pMixG; exact le_rfl)

/-- **The gates of a preparation, apart from its exchange.** -/
abbrev prepG (pp : PPar) (Lw : ℕ) : ℕ :=
  pp.q + 19 * (8 * pSubG pp + 5 * (pp.K₂ + pp.q)) + pUB pp Lw +
    (2 * (19 * (4 * pPhG pp + pp.bB)) + pp.bB * (2 * Lw + 2))

/-- **The gate count of the elementary word circuit of a preparation.** -/
theorem gates_pOps_le {wd : ℝ → List OG} (hwL : ∀ β, (wd β).length ≤ Lw) (pc : PCore pp ↪ P)
    (ex : ECirc (PW WT pp ⊕ P)) {T : Type*} (t₁ t₂ : T) :
    EOps.gates (pOps pp WT wd pc ex t₁ t₂) ≤ prepG pp Lw + ex.length := by
  unfold pOps
  simp only [EOps.gates_append, EOps.gates_ofCirc, EOps.gates, ECirc.length_adj]
  have h0 := length_onWs_map (pOffW WT pp (P := P)) [OG.H]
  have h1 := length_pSubC_le pp WT (P := P)
    (⟨fun a => pc (Sum.inl a), fun a b h => by simpa using h⟩ : PSubA pp ↪ P)
  have h2 := length_pUC_le pp WT (P := P)
    (⟨fun a => pc (Sum.inr (Sum.inr (Sum.inl a))), fun a b h => by simpa using h⟩ : PDgA pp ↪ P)
    (⟨fun a => pc (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))), fun a b h => by simpa using h⟩ :
      PXorA pp ↪ P)
    (⟨fun a => pc (Sum.inr (Sum.inr (Sum.inr (Sum.inr a)))), fun a b h => by simpa using h⟩ :
      PN0A pp ↪ P) hwL
  have h3 := length_pPhC_le pp WT (P := P)
    (⟨fun a => pc (Sum.inr (Sum.inl a)), fun a b h => by simpa using h⟩ : PPhA pp ↪ P) hwL
  simp only [List.length_singleton, mul_one] at h0
  unfold prepG
  omega

end Prep

end Elem

end LinearQuerySynthesis
