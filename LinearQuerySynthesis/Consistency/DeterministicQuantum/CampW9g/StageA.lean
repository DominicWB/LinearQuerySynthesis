import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9g.PrepA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.OracleA

-- Single-stage quantum block bounds (`stageCX_boundRA`, `stageCL_boundRA`) over
-- amplitude-coefficient record words (`stageWordRXA`).

/-!
`StageX`/`StageLoc` re-threaded onto the words of the amplitude-record oracle: the stage words
`stageWordRXA` (`OracleA`'s `stageWordRA` on the register `SRegX`) read the record words
`cw ρ z` of the column records and their amplitudes, and of the row records at the amplitude `0`.

* `stageWordRXA_tg`, `stageWordRXA_child`: the words at the eight tags and at the child's tags.
* `colPrepX_clean_ampRA`, **`stageCX_boundRA`**, `stageCL_blockA`, **`stageCL_boundRA`**: the
  stage bounds of the package with the error `ε_U + ε_Φ + θ` for records whose residues are within
  `θ` of their amplitude phases (`CoefA.AmpOK`; the row records against the amplitude `0`).
* `stageWordRXA_site`: the word of a site of the stage is `OWA.stageWA` at the local fields.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix PrepX

section WordsA

variable {T : Type*} [DecidableEq T] {L nR s K₁ KW Q B : ℕ} [NeZero Q] [NeZero B]
  {F κ CW : Type*} [Fintype F] [DecidableEq F] [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ]
  (cw : RecT Q B → Exec.QC → Fin KW → ZMod 2)

/-- `stageWordRA` on the stage register `SRegX` of the circuit (flag register `F`): the column records `rcIn`, `rcOut` with their amplitudes
`amIn`, `amOut`; the row records with the amplitude `0` (residue `0`). -/
def stageWordRXA (tg : Fin 8 → T) (a₀ : κ)
    (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit))
    (amIn amOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → (Fin (L + 1) × κ) ⊕ Unit → Exec.QC)
    (rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ))
    (π : Equiv.Perm (κ ⊕ Fin s)) (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) (t : T)
    (y : SRegX L nR s K₁ KW Q F κ CW) : Fin (K₁ + KW) → ZMod 2 :=
  if t = tg 0 then wordA₁ cw (codeCol a₀) (rcIn y.1.1 y.1.2.1.1.1) (amIn y.1.1 y.1.2.1.1.1) (lgC a₀)
    y.1.2.1.2.2.2.1
  else if t = tg 1 then wordA₂ cw (decCol a₀) (rcIn y.1.1 y.1.2.1.1.1) (amIn y.1.1 y.1.2.1.1.1)
    y.1.2.1.2.2.1.1
  else if t = tg 2 then wordA₁ cw (codeRow a₀) (rr y.1.2.1.1) (fun _ => 0) id y.1.2.2.1.2.1
  else if t = tg 3 then wordA₂ cw (decRow a₀) (rr y.1.2.1.1) (fun _ => 0) y.1.2.2.1.1.1
  else if t = tg 4 then wordA₁ cw (codeCol a₀) (rcOut y.1.1 y.1.2.1.1.1) (amOut y.1.1 y.1.2.1.1.1)
    (lgC a₀) y.1.2.1.2.2.2.1
  else if t = tg 5 then wordA₂ cw (decCol a₀) (rcOut y.1.1 y.1.2.1.1.1) (amOut y.1.1 y.1.2.1.1.1)
    y.1.2.1.2.2.1.1
  else if t = tg 6 then Fin.append (codePerm (Equiv.sumCongr π (Equiv.refl (Fin L)) y.1.1)) 0
  else if t = tg 7 then
    Fin.append (codePerm ((Equiv.sumCongr π (Equiv.refl (Fin L))).symm y.1.1)) 0
  else Gch y.1.2.1.1.1 t y.2

variable {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (π : Equiv.Perm (κ ⊕ Fin s))
  (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2)
include htg

variable (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit))
  (amIn amOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → (Fin (L + 1) × κ) ⊕ Unit → Exec.QC)
  (rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ))

theorem stageWordRXA_tg (k : Fin 8) :
    stageWordRXA (F := F) cw tg a₀ rcIn rcOut amIn amOut rr π Gch (tg k) = fun y =>
      if k = 0 then wordA₁ cw (codeCol a₀) (rcIn y.1.1 y.1.2.1.1.1) (amIn y.1.1 y.1.2.1.1.1)
        (lgC a₀) y.1.2.1.2.2.2.1
      else if k = 1 then wordA₂ cw (decCol a₀) (rcIn y.1.1 y.1.2.1.1.1) (amIn y.1.1 y.1.2.1.1.1)
        y.1.2.1.2.2.1.1
      else if k = 2 then wordA₁ cw (codeRow a₀) (rr y.1.2.1.1) (fun _ => 0) id y.1.2.2.1.2.1
      else if k = 3 then wordA₂ cw (decRow a₀) (rr y.1.2.1.1) (fun _ => 0) y.1.2.2.1.1.1
      else if k = 4 then wordA₁ cw (codeCol a₀) (rcOut y.1.1 y.1.2.1.1.1)
        (amOut y.1.1 y.1.2.1.1.1) (lgC a₀)
        y.1.2.1.2.2.2.1
      else if k = 5 then wordA₂ cw (decCol a₀) (rcOut y.1.1 y.1.2.1.1.1)
        (amOut y.1.1 y.1.2.1.1.1) y.1.2.1.2.2.1.1
      else if k = 6 then Fin.append (codePerm (Equiv.sumCongr π (Equiv.refl (Fin L)) y.1.1)) 0
      else Fin.append (codePerm ((Equiv.sumCongr π (Equiv.refl (Fin L))).symm y.1.1)) 0 := by
  funext y
  simp only [stageWordRXA, htg.eq_iff]
  fin_cases k <;> simp

theorem stageWordRXA_child {t : T} (ht : t ∉ Set.range tg) :
    stageWordRXA (F := F) cw tg a₀ rcIn rcOut amIn amOut rr π Gch t = fun y => Gch y.1.2.1.1.1 t y.2 := by
  funext y
  have : ∀ k, t ≠ tg k := fun k h => ht ⟨k, h.symm⟩
  simp only [stageWordRXA, this, ite_false]

end WordsA

section BoundA

variable {T : Type*} [DecidableEq T] {L nR s K₁ KW Q : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
  {K : Code 𝔽 s nR} [NeZero Q] {F : Type*} [Fintype F] [DecidableEq F]
  {κ CW CWr : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ] [Fintype CW]
  [DecidableEq CW] {B : ℕ} [NeZero B] (P : CoefA.PrepFamXA KW Q B F)

/-- **`colPrepX_clean_ampR` with amplitude-coefficient words**: the clean entries are within
`ε_U + ε_Φ + θ` of the record amplitudes in square sum. -/
theorem colPrepX_clean_ampRA {hKC : Fintype.card (TgC L κ) ≤ 2 ^ K₁} (a₀ : κ)
    {r : Recs ((Fin (L + 1) × κ) ⊕ Unit)} (hr : r.Valid Q B) (am : (Fin (L + 1) × κ) ⊕ Unit → Exec.QC)
    {θ : ℝ} (hθ : CoefA.AmpOK B r am θ) (t₁ t₂ : T)
    (G : T → XReg (TgC L κ) K₁ KW Q F → Fin (K₁ + KW) → ZMod 2)
    (h₁ : ∀ t : Fin Q, G t₁ ((((0, a₀), false), (0, (0, 0))), (t, P.f₀)) =
      wordA₁ P.cw (codeCol a₀) r am (lgC a₀) t)
    (h₂ : ∀ l : (Fin (L + 1) × κ) ⊕ Unit,
      G t₂ ((((0, a₀), false), (codeCol a₀ (lgC a₀ l), (0, 0))), (0, P.f₀)) =
      wordA₂ P.cw (decCol a₀) r am (codeCol a₀ (lgC a₀ l))) :
    ∑ ma : Fin (L + 1) × κ, ‖(stdPrepS P.toX (codeCol a₀) t₁ t₂).evalW G
        (xClean P.f₀ (ma, false)) (xClean P.f₀ ((0, a₀), false)) - recAmp Q B r (Sum.inl ma)‖ ^ 2 ≤
      (P.εU + P.εΦ + θ) ^ 2 := by
  have hc := CoefA.stdPrepS_cleanRA P (codeCol a₀) (codeCol_injective a₀ hKC) (zcode_self _)
    t₁ t₂ hr am hθ (lgC_injective a₀) (decCol_codeCol a₀ hKC) G h₁ h₂
  set v : Matrix (XReg (TgC L κ) K₁ KW Q F) Unit ℂ :=
    (stdPrepS P.toX (codeCol a₀) t₁ t₂).evalW G * ket (xClean P.f₀ (((0 : Fin (L + 1)), a₀), false)) -
    ∑ l, recAmp Q B r l • ket (xClean P.f₀ (lgC a₀ l)) with hv
  have hsum := sum_col_normSq_le v
  have hinj : Function.Injective (fun ma : Fin (L + 1) × κ => xClean (K₁ := K₁) (K₂ := KW)
      (Q := Q) P.f₀ (lgC (L := L) a₀ (Sum.inl ma))) :=
    (xClean_injective P.f₀).comp ((lgC_injective a₀).comp Sum.inl_injective)
  have hent : ∀ ma : Fin (L + 1) × κ, v (xClean P.f₀ (ma, false)) () =
      (stdPrepS P.toX (codeCol a₀) t₁ t₂).evalW G (xClean P.f₀ (ma, false))
        (xClean P.f₀ (((0 : Fin (L + 1)), a₀), false)) - recAmp Q B r (Sum.inl ma) := by
    intro ma
    rw [hv, Matrix.sub_apply, mul_ket_apply']
    congr 1
    exact sum_smul_ket_apply (fun l => xClean P.f₀ (lgC a₀ l))
      ((xClean_injective P.f₀).comp (lgC_injective a₀)) _ (Sum.inl ma)
  have hsub : ∑ ma : Fin (L + 1) × κ, ‖v (xClean P.f₀ (ma, false)) ()‖ ^ 2 ≤
      ∑ p, ‖v p ()‖ ^ 2 := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
      (Finset.univ.map ⟨_, hinj⟩)) (fun p _ _ => sq_nonneg ‖v p ()‖)
    rw [Finset.sum_map] at this
    exact this
  simp only [hent] at hsub
  refine hsub.trans (hsum.trans ?_)
  have h0 : 0 ≤ ‖v‖ := norm_nonneg _
  exact pow_le_pow_left₀ h0 hc 2

set_option maxHeartbeats 1000000 in
/-- **`stageCX_boundR` with amplitude-coefficient words**: for records within `η/8` of the
ideal column and row states whose residues are within `θ` of the amplitude phases (the row
records against the amplitude `0`), and a child within `α'` of the feedback blocks, the stage is within
`α' + 16(4^{-L} + η + 8(ε_U + ε_Φ + θ))` of `π V` on its data port. The interval and phase errors of
the preparations add to `η/8` in every one of the four preparation budgets; the amplification
rounds (each using an encoder forward, reversed and forward) need no further estimate. -/
theorem stageCX_boundRA [CharP 𝔽 2] (hK : K.Valid)
    (hL1 : 1 ≤ L) {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ} (hη : 0 < η)
    (hKC : Fintype.card (TgC L κ) ≤ 2 ^ K₁) (hKR : Fintype.card (TgR L s κ) ≤ 2 ^ K₁)
    {rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit)}
    {amIn amOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → (Fin (L + 1) × κ) ⊕ Unit → Exec.QC}
    {rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ)}
    (hvIn : ∀ x z, (rcIn (Sum.inl x) z).Valid Q B) (hvOut : ∀ x z, (rcOut (Sum.inl x) z).Valid Q B)
    (hvR : ∀ t, (rr t).Valid Q B)
    (haIn : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp Q B (rcIn (Sum.inl x) z) (Sum.inl ma) - colVec K V x z (Sum.inl ma)‖ ^ 2 ≤ (η / 8) ^ 2)
    (haOut : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp Q B (rcOut (Sum.inl x) z) (Sum.inl ma) - colVec K Vᴴ x z (Sum.inl ma)‖ ^ 2 ≤
        (η / 8) ^ 2)
    (haR : ∀ t, ∑ y, ‖recAmp Q B (rr t) y - rowState (s := s) K t y‖ ^ 2 ≤ (η / 8) ^ 2)
    {θ : ℝ} (hθIn : ∀ x z, CoefA.AmpOK B (rcIn (Sum.inl x) z) (amIn (Sum.inl x) z) θ)
    (hθOut : ∀ x z, CoefA.AmpOK B (rcOut (Sum.inl x) z) (amOut (Sum.inl x) z) θ)
    (hθR : ∀ t, CoefA.AmpOK B (rr t) (fun _ => 0) θ)
    {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr)
    (cwr₀ : CWr) {child : WCirc T (K₁ + KW) CW} (hchU : child.IsUnitary)
    (hchT : child.TagsIn fun t => t ∉ Set.range tg)
    (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) {α' : ℝ} (hα' : 0 ≤ α')
    (hch : ∀ z, ‖(Matrix.of fun a a' => child.evalW (Gch z) (childPort idxEq cwr₀ a)
      (childPort idxEq cwr₀ a')) - feedback V (binPhase K.coord K.α z)‖ ≤ α')
    (π : Equiv.Perm (κ ⊕ Fin s)) :
    ‖(portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) P.f₀ a₀ idxEq cwr₀)ᴴ *
        (stageCX (nR := nR) (s := s) P.toX (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq cwr₀
          child).evalW (stageWordRXA P.cw tg a₀ rcIn rcOut amIn amOut rr π Gch) * portInX P.f₀ a₀ idxEq cwr₀ -
        permMat π * V‖ ≤ α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * (P.εU + P.εΦ + θ))) := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = stageWordRXA (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW)
      (Q := Q) (CW := CW) (F := F) P.cw tg a₀ rcIn rcOut amIn amOut rr π Gch := ⟨_, rfl⟩
  rw [← hGdef]
  set cw₀ := childPort idxEq cwr₀ a₀ with hcw₀
  set f₀ := P.f₀ with hf₀
  set ε := P.εU + P.εΦ + θ with hε
  have hε0 : 0 ≤ ε := add_nonneg (add_nonneg P.εU_nonneg P.εΦ_nonneg)
    (CoefA.AmpOK.nonneg (hvR (tgt₀ a₀)) (hθR (tgt₀ a₀)))
  set η' := η + 8 * ε with hη'
  have hη'0 : 0 ≤ η' := by positivity
  have hη'8 : η' / 8 = η / 8 + ε := by rw [hη']; ring
  -- the words of the preparations depend only on their own registers and the controls
  set DcIn : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
      Matrix (XReg (TgC L κ) K₁ KW Q F) (XReg (TgC L κ) K₁ KW Q F) ℂ := fun i z =>
    (stdPrepS P.toX (codeCol a₀) (tg 0) (tg 1)).evalW
      (fun t p => G t (eColX.symm ((i, (z, ((scr₀X f₀, false), cw₀))), p))) with hDcIn
  set DcOut : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
      Matrix (XReg (TgC L κ) K₁ KW Q F) (XReg (TgC L κ) K₁ KW Q F) ℂ := fun i z =>
    (stdPrepS P.toX (codeCol a₀) (tg 4) (tg 5)).evalW
      (fun t p => G t (eColX.symm ((i, (z, ((scr₀X f₀, false), cw₀))), p))) with hDcOut
  set Dr : BGrid L nR × (Fin (L + 1) × κ) →
      Matrix (XReg (TgR L s κ) K₁ KW Q F) (XReg (TgR L s κ) K₁ KW Q F) ℂ := fun t =>
    (stdPrepS P.toX (codeRow a₀) (tg 2) (tg 3)).evalW
      (fun t' p => G t' (eRowX.symm (((t, wc₀X f₀), (false, cw₀)), p))) with hDr
  have hDin : ∀ σ : ExtCX L nR s K₁ KW Q F κ CW, (stdPrepS P.toX (codeCol a₀) (tg 0) (tg 1)).evalW
      (fun t p => G t (eColX.symm (σ, p))) = DcIn σ.1 σ.2.1 := by
    intro σ
    refine WCirc.evalW_congr (stdPrepS_tagsIn _ _ _ _) fun t ht => ?_
    funext p
    rcases ht with rfl | rfl <;> simp only [hGdef, stageWordRXA_tg P.cw htg] <;> rfl
  have hDout : ∀ σ : ExtCX L nR s K₁ KW Q F κ CW, (stdPrepS P.toX (codeCol a₀) (tg 4) (tg 5)).evalW
      (fun t p => G t (eColX.symm (σ, p))) = DcOut σ.1 σ.2.1 := by
    intro σ
    refine WCirc.evalW_congr (stdPrepS_tagsIn _ _ _ _) fun t ht => ?_
    funext p
    rcases ht with rfl | rfl <;> simp only [hGdef, stageWordRXA_tg P.cw htg] <;> rfl
  have hDrσ : ∀ σ : ExtRX L nR K₁ KW Q F κ CW, (stdPrepS P.toX (codeRow a₀) (tg 2) (tg 3)).evalW
      (fun t p => G t (eRowX.symm (σ, p))) = Dr σ.1.1 := by
    intro σ
    refine WCirc.evalW_congr (stdPrepS_tagsIn _ _ _ _) fun t ht => ?_
    funext p
    rcases ht with rfl | rfl <;> simp only [hGdef, stageWordRXA_tg P.cw htg] <;> rfl
  -- the clean columns of the column preparations, within `ε` of the record amplitudes
  have hcolIn : ∀ (x : κ ⊕ Fin s) (z : BGrid L nR), ∑ ma : Fin (L + 1) × κ,
      ‖DcIn (Sum.inl x) z (xClean f₀ (ma, false)) (xClean f₀ ((0, a₀), false)) -
        recAmp Q B (rcIn (Sum.inl x) z) (Sum.inl ma)‖ ^ 2 ≤ ε ^ 2 := by
    intro x z
    refine colPrepX_clean_ampRA P (hKC := hKC) a₀ (hvIn x z) _ (hθIn x z) _ _ _ ?_ ?_
    · intro t; simp only [hGdef, stageWordRXA_tg P.cw htg]; rfl
    · intro l; simp only [hGdef, stageWordRXA_tg P.cw htg]; rfl
  have hcolOut : ∀ (x : κ ⊕ Fin s) (z : BGrid L nR), ∑ ma : Fin (L + 1) × κ,
      ‖DcOut (Sum.inl x) z (xClean f₀ (ma, false)) (xClean f₀ ((0, a₀), false)) -
        recAmp Q B (rcOut (Sum.inl x) z) (Sum.inl ma)‖ ^ 2 ≤ ε ^ 2 := by
    intro x z
    refine colPrepX_clean_ampRA P (hKC := hKC) a₀ (hvOut x z) _ (hθOut x z) _ _ _ ?_ ?_
    · intro t; simp only [hGdef, stageWordRXA_tg P.cw htg]; rfl
    · intro l; simp only [hGdef, stageWordRXA_tg P.cw htg]; rfl
  -- the clean columns of the row preparation
  have hrow : ∀ t : BGrid L nR × (Fin (L + 1) × κ), ∑ y : TgR L s κ,
      ‖Dr t (xClean f₀ y) (xClean f₀ (ix₀ a₀)) - recAmp Q B (rr t) y‖ ^ 2 ≤ ε ^ 2 := by
    intro t
    have hc := CoefA.stdPrepS_cleanRA P (codeRow a₀) (codeRow_injective a₀ hKR)
      (zcode_self _) (tg 2) (tg 3) (hvR t) (fun _ => 0) (hθR t) (lg := id) Function.injective_id
      (dec := decRow a₀) (fun x => decRow_codeRow a₀ hKR x)
      (fun t' p => G t' (eRowX.symm (((t, wc₀X f₀), (false, cw₀)), p))) ?_ ?_
    · set v := Dr t * ket (xClean f₀ (ix₀ a₀)) -
        ∑ l, recAmp Q B (rr t) l • ket (xClean f₀ (id l)) with hv
      have hcv : ‖v‖ ≤ ε := hc
      have hent : ∀ y : TgR L s κ, v (xClean f₀ y) () =
          Dr t (xClean f₀ y) (xClean f₀ (ix₀ a₀)) - recAmp Q B (rr t) y := by
        intro y
        rw [hv, Matrix.sub_apply, mul_ket_apply']
        congr 1
        exact sum_smul_ket_apply (fun l => xClean f₀ (id l)) (xClean_injective f₀) _ y
      have hsub : ∑ y : TgR L s κ, ‖v (xClean f₀ y) ()‖ ^ 2 ≤ ∑ p, ‖v p ()‖ ^ 2 := by
        have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
          (Finset.univ.map ⟨_, xClean_injective (K₁ := K₁) (K₂ := KW) (Q := Q) f₀⟩))
          (fun p _ _ => sq_nonneg ‖v p ()‖)
        rw [Finset.sum_map] at this
        exact this
      simp only [hent] at hsub
      exact hsub.trans ((sum_col_normSq_le v).trans (pow_le_pow_left₀ (norm_nonneg _) hcv 2))
    · intro t'; simp only [hGdef, stageWordRXA_tg P.cw htg]; rfl
    · intro l; simp only [hGdef, stageWordRXA_tg P.cw htg]; rfl
  -- the encoder budgets
  have hbound_col : ∀ (W : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ)
      (rc : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit))
      (D : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
        Matrix (XReg (TgC L κ) K₁ KW Q F) (XReg (TgC L κ) K₁ KW Q F) ℂ),
      (∀ x z, ∑ ma : Fin (L + 1) × κ, ‖recAmp Q B (rc (Sum.inl x) z) (Sum.inl ma) -
        colVec K W x z (Sum.inl ma)‖ ^ 2 ≤ (η / 8) ^ 2) →
      (∀ (x : κ ⊕ Fin s) (z : BGrid L nR), ∑ ma : Fin (L + 1) × κ,
        ‖D (Sum.inl x) z (xClean f₀ (ma, false)) (xClean f₀ ((0, a₀), false)) -
          recAmp Q B (rc (Sum.inl x) z) (Sum.inl ma)‖ ^ 2 ≤ ε ^ 2) →
      ∀ x, ∑ t, ‖(colDzX D (Sum.inl x) * fphX :
        Matrix ((BGrid L nR × (Fin (L + 1) × κ)) × WcTX K₁ KW Q F)
        ((BGrid L nR × (Fin (L + 1) × κ)) × WcTX K₁ KW Q F) ℂ) (t, wc₀X f₀) (tgt₀ a₀, wc₀X f₀) -
        prepCol (L := L) (nR := nR) K W x t‖ ^ 2 ≤ (η' / 8) ^ 2 := by
    intro W rc D hacc hcl x
    have e : ∀ t : BGrid L nR × (Fin (L + 1) × κ),
        (colDzX D (Sum.inl x) * fphX : Matrix ((BGrid L nR × (Fin (L + 1) × κ)) × WcTX K₁ KW Q F)
          ((BGrid L nR × (Fin (L + 1) × κ)) × WcTX K₁ KW Q F) ℂ) (t, wc₀X f₀) (tgt₀ a₀, wc₀X f₀) -
          prepCol K W x t =
          bgridNorm L nR * (D (Sum.inl x) t.1 (xClean f₀ (t.2, false))
            (xClean f₀ ((0, a₀), false)) - colVec K W x t.1 (Sum.inl t.2)) := by
      intro t
      rw [colDzX_fph_clean, mul_sub]
      rfl
    simp only [e]
    refine sum_gridNorm_sq_le (f := fun z ma => D (Sum.inl x) z (xClean f₀ (ma, false))
      (xClean f₀ ((0, a₀), false)) - colVec K W x z (Sum.inl ma)) fun z => ?_
    rw [hη'8, add_comm (η / 8)]
    exact sum_norm_sq_sub_le _ (fun ma => recAmp Q B (rc (Sum.inl x) z) (Sum.inl ma)) _ hε0
      (by positivity) (hcl x z) (hacc x z)
  have hbin := hbound_col V rcIn DcIn haIn hcolIn
  have hbout := hbound_col Vᴴ rcOut DcOut haOut hcolOut
  have hψ : ∀ t, ∑ y, ‖(fun t => (Dr t).submatrix assocRX assocRX) t (y, scr₀X f₀)
      (ix₀ a₀, scr₀X f₀) - rowAmp (s := s) K t.1 t.2.1 t.2.2 y‖ ^ 2 ≤ (η' / 8) ^ 2 := by
    intro t
    have e : ∀ y, (fun t => (Dr t).submatrix assocRX assocRX) t (y, scr₀X f₀) (ix₀ a₀, scr₀X f₀) =
        Dr t (xClean f₀ y) (xClean f₀ (ix₀ a₀)) := fun y => rfl
    simp only [e]
    rw [hη'8, add_comm (η / 8)]
    exact sum_norm_sq_sub_le _ (fun y => recAmp Q B (rr t) y) _ hε0 (by positivity) (hrow t)
      (haR t)
  have hR : ∀ t, (fun t => (Dr t).submatrix assocRX assocRX) t ∈ unitaryGroup _ ℂ := fun t =>
    WCirc.submatrix_equiv_mem_unitaryGroup
      (WCirc.evalW_mem_unitaryGroup _ (stdPrepS_isUnitary _ _ _ _)) assocRX
  have hin := encoder_registers (tgt₀ a₀) (wc₀X f₀) (scr₀X f₀) (ix₀ a₀)
    (fun i => colDzX DcIn i * fphX)
    (fun t => (Dr t).submatrix assocRX assocRX) hK hV hD hη'0 hR hbin hψ
  have hout := encoder_registers_out (tgt₀ a₀) (wc₀X f₀) (scr₀X f₀) (ix₀ a₀)
    (fun i => colDzX DcOut i * fphX)
    (fun t => (Dr t).submatrix assocRX assocRX) hK hV hD hη'0 hR hbout hψ
  rw [← liftR_compress (S := CW) _ _ _ cw₀] at hin hout
  -- the semantics of the circuit
  have hUin_eq := evalW_unampInCX P.toX G (codeCol a₀) (codeRow a₀) (tg 0) (tg 1) (tg 2) (tg 3) DcIn
    hDin Dr hDrσ
  have hUout_eq := evalW_unampOutCX P.toX G (codeCol a₀) (codeRow a₀) (tg 4) (tg 5) (tg 2) (tg 3)
    DcOut hDout Dr hDrσ
  have hUin := WCirc.evalW_mem_unitaryGroup G (isUnitary_unampInCX (CW := CW) P.toX (codeCol a₀)
    (codeRow a₀) (tg 0) (tg 1) (tg 2) (tg 3))
  have hUout := WCirc.evalW_mem_unitaryGroup G (isUnitary_unampOutCX (CW := CW) P.toX (codeCol a₀)
    (codeRow a₀) (tg 4) (tg 5) (tg 2) (tg 3))
  rw [hUin_eq] at hUin
  rw [hUout_eq] at hUout
  have hCu : (childCX (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) (F := F) idxEq
      child).IsUnitary :=
    ⟨permMat_mem_unitaryGroup _, WCirc.isUnitary_lift _ hchU, permMat_mem_unitaryGroup _⟩
  have hC := norm_le_one_of_mem_unitaryGroup (WCirc.evalW_mem_unitaryGroup G hCu)
  have hchild := childCX_block f₀ G idxEq cwr₀ a₀ child Gch fun e =>
    WCirc.evalW_congr hchT fun t ht => by
      funext y'; simp only [hGdef, stageWordRXA_child P.cw htg a₀ π Gch rcIn rcOut amIn amOut rr ht]
  have hmain := stage_bound_coherent K.coord K.α hV hD hL1 (portInX_isometry f₀ a₀ idxEq cwr₀)
    (portOutX_isometry f₀ a₀ idxEq cwr₀) hUin hUout hC hα' hin hout hchild hch
  have hinjP : Function.Injective (codePerm (L := L) (s := s) (κ := κ) (K₁ := K₁)) :=
    codePerm_injective hKR
  have hperm := permCX_data f₀ G codePerm hinjP (tg 6) (tg 7) π a₀ idxEq cwr₀
    (fun y => by simp only [hGdef, stageWordRXA_tg P.cw htg]; rfl)
    (fun y => by simp only [hGdef, stageWordRXA_tg P.cw htg]; rfl)
  have hsem : (stageCX (nR := nR) (s := s) P.toX (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq cwr₀
      child).evalW G = (permCX codePerm (tg 6) (tg 7)).evalW G *
        (oaaRound (liftR (gate₆ * (gate₅ * gate₄ *
          gate₃ (fun t => (Dr t).submatrix assocRX assocRX) *
          gate₂ * gate₁ fun i => colDzX DcOut i * fphX))) (portInX f₀ a₀ idxEq cwr₀)
            (portOutX f₀ a₀ idxEq cwr₀))ᴴ *
        (childCX idxEq child).evalW G *
        oaaRound (liftR (gate₅ * gate₄ * gate₃ (fun t => (Dr t).submatrix assocRX assocRX) *
          gate₂ * gate₁ fun i => colDzX DcIn i * fphX)) (portInX f₀ a₀ idxEq cwr₀)
            (portOutX f₀ a₀ idxEq cwr₀) := by
    simp only [stageCX, WCirc.evalW, WCirc.evalW_adj]
    rw [evalW_ampC, evalW_ampC, hUin_eq, hUout_eq]
  rw [hsem]
  have e : (portInX f₀ a₀ idxEq cwr₀)ᴴ * ((permCX codePerm (tg 6) (tg 7)).evalW G *
        (oaaRound (liftR (gate₆ * (gate₅ * gate₄ *
          gate₃ (fun t => (Dr t).submatrix assocRX assocRX) *
          gate₂ * gate₁ fun i => colDzX DcOut i * fphX))) (portInX f₀ a₀ idxEq cwr₀)
            (portOutX f₀ a₀ idxEq cwr₀))ᴴ *
        (childCX idxEq child).evalW G *
        oaaRound (liftR (gate₅ * gate₄ * gate₃ (fun t => (Dr t).submatrix assocRX assocRX) *
          gate₂ * gate₁ fun i => colDzX DcIn i * fphX)) (portInX f₀ a₀ idxEq cwr₀)
            (portOutX f₀ a₀ idxEq cwr₀)) * portInX f₀ a₀ idxEq cwr₀ - permMat π * V =
      permMat π * ((portInX f₀ a₀ idxEq cwr₀)ᴴ * ((oaaRound (liftR (gate₆ * (gate₅ * gate₄ *
          gate₃ (fun t => (Dr t).submatrix assocRX assocRX) * gate₂ *
            gate₁ fun i => colDzX DcOut i * fphX)))
          (portInX f₀ a₀ idxEq cwr₀) (portOutX f₀ a₀ idxEq cwr₀))ᴴ *
          (childCX idxEq child).evalW G *
        oaaRound (liftR (gate₅ * gate₄ * gate₃ (fun t => (Dr t).submatrix assocRX assocRX) *
          gate₂ * gate₁ fun i => colDzX DcIn i * fphX)) (portInX f₀ a₀ idxEq cwr₀)
            (portOutX f₀ a₀ idxEq cwr₀)) * portInX f₀ a₀ idxEq cwr₀ - V) := by
    rw [Matrix.mul_sub]
    simp only [← Matrix.mul_assoc]
    rw [hperm]
  rw [e]
  exact norm_mul_le_of_norm_le_one (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup π))
    hmain

set_option maxHeartbeats 1000000 in
/-- **The local reflections do not change the compressed block of the stage**: on the data port
(clean encoder registers and clean child register) the stage with local reflections has the same
block as `stageCX` (amplitude-coefficient words). The unamplified encoders are lifts `U ⊗ 1` (their words read the encoder
registers only), so on the clean-child slice the full and the local reflections act alike; the
row permutation commutes with the data port. -/
theorem stageCL_blockA (hKR : Fintype.card (TgR L s κ) ≤ 2 ^ K₁)
    (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit))
    (amIn amOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → (Fin (L + 1) × κ) ⊕ Unit → Exec.QC)
    (rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ))
    {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr)
    (cwr₀ : CWr) (child : WCirc T (K₁ + KW) CW)
    (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) (π : Equiv.Perm (κ ⊕ Fin s)) :
    (portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) P.f₀ a₀ idxEq cwr₀)ᴴ *
        (stageCL (nR := nR) (s := s) P.toX (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq
          child).evalW (stageWordRXA P.cw tg a₀ rcIn rcOut amIn amOut rr π Gch) * portInX P.f₀ a₀ idxEq cwr₀ =
      (portInX P.f₀ a₀ idxEq cwr₀)ᴴ *
        (stageCX (nR := nR) (s := s) P.toX (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq cwr₀
          child).evalW (stageWordRXA P.cw tg a₀ rcIn rcOut amIn amOut rr π Gch) * portInX P.f₀ a₀ idxEq cwr₀ := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = stageWordRXA (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW)
      (Q := Q) (CW := CW) (F := F) P.cw tg a₀ rcIn rcOut amIn amOut rr π Gch := ⟨_, rfl⟩
  rw [← hGdef]
  -- the unamplified encoders are lifts: their words read the encoder registers only
  set DcIn : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
      Matrix (XReg (TgC L κ) K₁ KW Q F) (XReg (TgC L κ) K₁ KW Q F) ℂ := fun i z =>
    (stdPrepS P.toX (codeCol a₀) (tg 0) (tg 1)).evalW
      (fun t p => G t (eColX.symm ((i, (z, ((scr₀X P.f₀, false), childPort idxEq cwr₀ a₀))),
        p))) with hDcIn
  set DcOut : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
      Matrix (XReg (TgC L κ) K₁ KW Q F) (XReg (TgC L κ) K₁ KW Q F) ℂ := fun i z =>
    (stdPrepS P.toX (codeCol a₀) (tg 4) (tg 5)).evalW
      (fun t p => G t (eColX.symm ((i, (z, ((scr₀X P.f₀, false), childPort idxEq cwr₀ a₀))),
        p))) with hDcOut
  set Dr : BGrid L nR × (Fin (L + 1) × κ) →
      Matrix (XReg (TgR L s κ) K₁ KW Q F) (XReg (TgR L s κ) K₁ KW Q F) ℂ := fun t =>
    (stdPrepS P.toX (codeRow a₀) (tg 2) (tg 3)).evalW
      (fun t' p => G t' (eRowX.symm (((t, wc₀X P.f₀), (false, childPort idxEq cwr₀ a₀)), p)))
      with hDr
  have hDin : ∀ σ : ExtCX L nR s K₁ KW Q F κ CW, (stdPrepS P.toX (codeCol a₀) (tg 0) (tg 1)).evalW
      (fun t p => G t (eColX.symm (σ, p))) = DcIn σ.1 σ.2.1 := by
    intro σ
    refine WCirc.evalW_congr (stdPrepS_tagsIn _ _ _ _) fun t ht => ?_
    funext p
    rcases ht with rfl | rfl <;> simp only [hGdef, stageWordRXA_tg P.cw htg] <;> rfl
  have hDout : ∀ σ : ExtCX L nR s K₁ KW Q F κ CW, (stdPrepS P.toX (codeCol a₀) (tg 4) (tg 5)).evalW
      (fun t p => G t (eColX.symm (σ, p))) = DcOut σ.1 σ.2.1 := by
    intro σ
    refine WCirc.evalW_congr (stdPrepS_tagsIn _ _ _ _) fun t ht => ?_
    funext p
    rcases ht with rfl | rfl <;> simp only [hGdef, stageWordRXA_tg P.cw htg] <;> rfl
  have hDrσ : ∀ σ : ExtRX L nR K₁ KW Q F κ CW, (stdPrepS P.toX (codeRow a₀) (tg 2) (tg 3)).evalW
      (fun t p => G t (eRowX.symm (σ, p))) = Dr σ.1.1 := by
    intro σ
    refine WCirc.evalW_congr (stdPrepS_tagsIn _ _ _ _) fun t ht => ?_
    funext p
    rcases ht with rfl | rfl <;> simp only [hGdef, stageWordRXA_tg P.cw htg] <;> rfl
  obtain ⟨Uin, hUin⟩ : ∃ U, (unampInCX (nR := nR) (s := s) (CW := CW) P.toX (codeCol a₀)
      (codeRow a₀) (tg 0) (tg 1) (tg 2) (tg 3)).evalW G = liftR U :=
    ⟨_, evalW_unampInCX P.toX G (codeCol a₀) (codeRow a₀) (tg 0) (tg 1) (tg 2) (tg 3) DcIn hDin Dr
      hDrσ⟩
  obtain ⟨Uout, hUout⟩ : ∃ U, (unampOutCX (nR := nR) (s := s) (CW := CW) P.toX (codeCol a₀)
      (codeRow a₀) (tg 4) (tg 5) (tg 2) (tg 3)).evalW G = liftR U :=
    ⟨_, evalW_unampOutCX P.toX G (codeCol a₀) (codeRow a₀) (tg 4) (tg 5) (tg 2) (tg 3) DcOut hDout
      Dr hDrσ⟩
  have hperm := permCX_data P.f₀ G codePerm (codePerm_injective hKR) (tg 6) (tg 7) π a₀ idxEq
    cwr₀ (fun y => by simp only [hGdef, stageWordRXA_tg P.cw htg]; rfl)
    (fun y => by simp only [hGdef, stageWordRXA_tg P.cw htg]; rfl)
  have hL : (stageCL (nR := nR) (s := s) P.toX (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq
      child).evalW G = (permCX codePerm (tg 6) (tg 7)).evalW G *
        (liftR (oaaRound Uout (basisEmb (pt₀ (s := s) (Wr := ScrX K₁ KW Q F)
          (tgt₀ (L := L) (nR := nR) a₀) (wc₀X P.f₀) (scr₀X P.f₀)))
          (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := WcTX K₁ KW Q F)
            (Wr := ScrX K₁ KW Q F) (s := s) (ix₀ a₀) (wc₀X P.f₀) (scr₀X P.f₀)))))ᴴ *
        (childCX idxEq child).evalW G *
        liftR (oaaRound Uin (basisEmb (pt₀ (s := s) (Wr := ScrX K₁ KW Q F)
          (tgt₀ (L := L) (nR := nR) a₀) (wc₀X P.f₀) (scr₀X P.f₀)))
          (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := WcTX K₁ KW Q F)
            (Wr := ScrX K₁ KW Q F) (s := s) (ix₀ a₀) (wc₀X P.f₀) (scr₀X P.f₀)))) := by
    simp only [stageCL, WCirc.evalW, WCirc.evalW_adj]
    rw [evalW_ampC_liftR hUin, evalW_ampC_liftR hUout]
  have hF : (stageCX (nR := nR) (s := s) P.toX (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq cwr₀
      child).evalW G = (permCX codePerm (tg 6) (tg 7)).evalW G *
        (oaaRound (liftR Uout) (portInX P.f₀ a₀ idxEq cwr₀) (portOutX P.f₀ a₀ idxEq cwr₀))ᴴ *
        (childCX idxEq child).evalW G *
        oaaRound (liftR Uin) (portInX P.f₀ a₀ idxEq cwr₀) (portOutX P.f₀ a₀ idxEq cwr₀) := by
    simp only [stageCX, WCirc.evalW, WCirc.evalW_adj]
    rw [evalW_ampC, evalW_ampC, hUin, hUout]
  have hslice : ∀ U : Matrix (EncReg L nR s κ (WcTX K₁ KW Q F) (ScrX K₁ KW Q F))
      (EncReg L nR s κ (WcTX K₁ KW Q F) (ScrX K₁ KW Q F)) ℂ,
      liftR (oaaRound U (basisEmb (pt₀ (s := s) (Wr := ScrX K₁ KW Q F)
          (tgt₀ (L := L) (nR := nR) a₀) (wc₀X P.f₀) (scr₀X P.f₀)))
          (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := WcTX K₁ KW Q F)
            (Wr := ScrX K₁ KW Q F) (s := s) (ix₀ a₀) (wc₀X P.f₀) (scr₀X P.f₀)))) *
        portInX P.f₀ a₀ idxEq cwr₀ =
      oaaRound (liftR U) (portInX P.f₀ a₀ idxEq cwr₀) (portOutX P.f₀ a₀ idxEq cwr₀) *
        portInX P.f₀ a₀ idxEq cwr₀ := by
    intro U
    simp only [portInX, portOutX]
    rw [oaa_withZero, liftR_mul_withZero]
  rw [hL, hF]
  exact block_congr _ _ _ hperm _ _ _ _ _ (hslice Uout) (hslice Uin)

/-- **The stage bound with local reflections and amplitude-coefficient words**: the bound of
`stageCX_boundRA`, for the stage
whose amplification rounds reflect on the encoder registers only. -/
theorem stageCL_boundRA [CharP 𝔽 2] (hK : K.Valid)
    (hL1 : 1 ≤ L) {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ} (hη : 0 < η)
    (hKC : Fintype.card (TgC L κ) ≤ 2 ^ K₁) (hKR : Fintype.card (TgR L s κ) ≤ 2 ^ K₁)
    {rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit)}
    {amIn amOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → (Fin (L + 1) × κ) ⊕ Unit → Exec.QC}
    {rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ)}
    (hvIn : ∀ x z, (rcIn (Sum.inl x) z).Valid Q B) (hvOut : ∀ x z, (rcOut (Sum.inl x) z).Valid Q B)
    (hvR : ∀ t, (rr t).Valid Q B)
    (haIn : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp Q B (rcIn (Sum.inl x) z) (Sum.inl ma) - colVec K V x z (Sum.inl ma)‖ ^ 2 ≤ (η / 8) ^ 2)
    (haOut : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp Q B (rcOut (Sum.inl x) z) (Sum.inl ma) - colVec K Vᴴ x z (Sum.inl ma)‖ ^ 2 ≤
        (η / 8) ^ 2)
    (haR : ∀ t, ∑ y, ‖recAmp Q B (rr t) y - rowState (s := s) K t y‖ ^ 2 ≤ (η / 8) ^ 2)
    {θ : ℝ} (hθIn : ∀ x z, CoefA.AmpOK B (rcIn (Sum.inl x) z) (amIn (Sum.inl x) z) θ)
    (hθOut : ∀ x z, CoefA.AmpOK B (rcOut (Sum.inl x) z) (amOut (Sum.inl x) z) θ)
    (hθR : ∀ t, CoefA.AmpOK B (rr t) (fun _ => 0) θ)
    {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr)
    (cwr₀ : CWr) {child : WCirc T (K₁ + KW) CW} (hchU : child.IsUnitary)
    (hchT : child.TagsIn fun t => t ∉ Set.range tg)
    (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) {α' : ℝ} (hα' : 0 ≤ α')
    (hch : ∀ z, ‖(Matrix.of fun a a' => child.evalW (Gch z) (childPort idxEq cwr₀ a)
      (childPort idxEq cwr₀ a')) - feedback V (binPhase K.coord K.α z)‖ ≤ α')
    (π : Equiv.Perm (κ ⊕ Fin s)) :
    ‖(portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) P.f₀ a₀ idxEq cwr₀)ᴴ *
        (stageCL (nR := nR) (s := s) P.toX (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq
          child).evalW (stageWordRXA P.cw tg a₀ rcIn rcOut amIn amOut rr π Gch) * portInX P.f₀ a₀ idxEq cwr₀ -
        permMat π * V‖ ≤ α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * (P.εU + P.εΦ + θ))) := by
  rw [stageCL_blockA P hKR rcIn rcOut amIn amOut rr htg a₀ idxEq cwr₀ child Gch π]
  exact stageCX_boundRA P hK hL1 hV hD hη hKC hKR hvIn hvOut hvR haIn haOut haR hθIn hθOut hθR
    htg a₀ idxEq
    cwr₀ hchU hchT Gch hα' hch π

end BoundA

section SiteA

variable {T : Type*} [DecidableEq T] {L nR s K₁ KW Q B : ℕ} [NeZero Q] [NeZero B] {F' : Type*}
  [Fintype F'] [DecidableEq F'] {d : ℕ} [NeZero d] {CW : Type*}
  (cw : RecT Q B → Exec.QC → Fin KW → ZMod 2)

/-- **The word of a site of the stage at the local fields** (amplitude-coefficient words): the word
that the stage reads at a lookup of kind `c` is `OWA.stageWA` at the phase register, the number of the
index, the degree and output index, and the offset and label word of the scratch the kind reads. -/
theorem stageWordRXA_site {tg : Fin 8 → T} (htg : Function.Injective tg)
    (o : StageOut L nR d s) (a : StageAmp L nR d s)
    (rr : BGrid L nR × (Fin (L + 1) × Fin d) → Recs (TgR L s (Fin d)))
    (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) (c : Fin 8)
    (y : SRegX L nR s K₁ KW Q F' (Fin d) CW) :
    stageWordRXA cw tg (0 : Fin d) o.colIn o.colOut a.colIn a.colOut rr o.perm Gch (tg c) y =
      OWA.stageWA cw L nR K₁ o a rr y.1.2.1.1.1 (Enum.equiv y.1.1) y.1.2.1.1.2.1 y.1.2.1.1.2.2
        (offS c y) (labS c y) c := by
  have hm : (y.1.2.1.1.2.1 : ℕ) < L + 1 := y.1.2.1.1.2.1.2
  have ha : (y.1.2.1.1.2.2 : ℕ) < d := y.1.2.1.1.2.2.2
  have hx := enum_idx_lt y.1.1
  have htg' : ∀ k k' : Fin 8, (tg k = tg k') ↔ k = k' := fun k k' => htg.eq_iff
  fin_cases c <;>
    simp [stageWordRXA, OWA.stageWA, stageWordRA, htg', offS, labS, OW.scrOf, hm, ha, hx,
      idxOf_enum]

end SiteA

end Bin

end Refined

end LinearQuerySynthesis
