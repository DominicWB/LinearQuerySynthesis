/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.StageCoef

/-!
# Local reflections in a stage (Appendix H.4)

The amplification rounds of `stageCX` reflect about the ports `portInX` and `portOutX`, which
also hold the whole child register at its clean value. Compiled literally, the reflections of
every level would test all of its descendants' wires. Here the reflections act on the encoder
registers of the stage only: `stageCL` never refers to the clean value of the child register.

The unamplified encoders act as the identity on the child register (`evalW_unampInCX`,
`evalW_unampOutCX`). On the clean-child slice `withZero X cw₀` the full and the local reflections
therefore give the same amplified encoder (`oaa_withZero`, `evalW_ampC_liftR`), and its adjoint
gives the same statement on the output side. The compressed block of the stage, which is all that
the stage bound and the parent stage use, is unchanged (`stageCL_block`). Equality on arbitrary
dirty child registers is not needed and not claimed.

* `reflInL`, `reflOutL`: the reflections about the clean input and output points of the encoder
  registers.
* **`stageCL`**: the stage with the local reflections `liftR reflOutL` and `-liftR reflInL`;
  `queries_stageCL` (`26` plus the child's), `isUnitary_stageCL`.
* **`stageCL_block`**: `portInXᴴ · stageCL · portInX = portInXᴴ · stageCX · portInX`.
* **`stageCL_boundR`**, **`stageCL_boundR_adj`**: the bounds of `stageCX_boundR` and
  `stageCX_boundR_adj` for the stage with local reflections.
* **`stageCoefL_bound`**, **`stageCoefL_bound_adj`**, `stageCoefL_queries`: the same for the
  coefficient-gadget preparations `IvC.famX` (error `256·2^{-r}` from the gadgets).
* **`negFourier_eq`**, **`gate₆_mul_gate₅`**: the output encoder ends with the grid Fourier
  transform followed by the negation `z ↦ -z`; their product is the inverse transform, so the
  adjoint of a grid Fourier circuit implements both together.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix PrepX

section Slice

variable {I S A A' Z : Type*} [Fintype I] [Fintype S] [Fintype A] [Fintype A'] [Fintype Z]
  [DecidableEq I] [DecidableEq S] [DecidableEq A] [DecidableEq A'] [DecidableEq Z]

theorem withZero_sub' (X Y : Matrix I Z ℂ) (p₀ : S) :
    withZero (X - Y) p₀ = withZero X p₀ - withZero Y p₀ := by
  ext p a
  simp only [withZero, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem withZero_smul' (c : ℂ) (X : Matrix I Z ℂ) (p₀ : S) :
    withZero (c • X) p₀ = c • withZero X p₀ := by
  ext p a
  simp only [withZero, Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

theorem withZero_neg' (X : Matrix I Z ℂ) (p₀ : S) :
    withZero (-X) p₀ = -withZero X p₀ := by
  ext p a
  simp only [withZero, Matrix.of_apply, Matrix.neg_apply]
  split_ifs <;> simp

/-- **The reflection about `J ⊗ |p₀⟩` on the slice `X ⊗ |p₀⟩`** is the reflection about `J`. -/
theorem refl_withZero_mul (J : Matrix I A ℂ) (X : Matrix I Z ℂ) (p₀ : S) :
    (1 - (2 : ℂ) • (withZero J p₀ * (withZero J p₀)ᴴ)) * withZero X p₀ =
      withZero ((1 - (2 : ℂ) • (J * Jᴴ)) * X) p₀ := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
    withZero_conjTranspose_mul, withZero_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_assoc, withZero_sub', withZero_smul']

/-- **One amplification round with the full reflections, on the clean-child slice**: for an
encoder `U ⊗ 1` and ports `J ⊗ |p₀⟩`, `K ⊗ |p₀⟩`, the round maps `X ⊗ |p₀⟩` to
`(oaaRound U J K X) ⊗ |p₀⟩`. -/
theorem oaa_withZero (U : Matrix I I ℂ) (J : Matrix I A ℂ) (K : Matrix I A' ℂ) (X : Matrix I Z ℂ)
    (p₀ : S) :
    oaaRound (liftR U : Matrix (I × S) (I × S) ℂ) (withZero J p₀) (withZero K p₀) *
        withZero X p₀ = withZero (oaaRound U J K * X) p₀ := by
  simp only [oaaRound, Matrix.neg_mul, Matrix.mul_assoc, liftR_mul_withZero, refl_withZero_mul,
    liftR_conjTranspose, withZero_neg']

/-- **One amplification round with the local reflections** is `oaaRound U J K ⊗ 1`. -/
theorem oaa_liftR (U : Matrix I I ℂ) (J : Matrix I A ℂ) (K : Matrix I A' ℂ) :
    (liftR U : Matrix (I × S) (I × S) ℂ) * (-liftR (1 - (2 : ℂ) • (J * Jᴴ))) * (liftR U)ᴴ *
        liftR (1 - (2 : ℂ) • (K * Kᴴ)) * liftR U = liftR (oaaRound U J K) := by
  have hn : ∀ M : Matrix I I ℂ, -(liftR M : Matrix (I × S) (I × S) ℂ) = liftR (-M) := by
    intro M
    ext p q
    simp only [liftR, Matrix.of_apply, Matrix.neg_apply]
    split_ifs <;> simp
  rw [hn, liftR_conjTranspose, liftR_mul, liftR_mul, liftR_mul, liftR_mul, oaaRound]
  congr 1
  simp only [Matrix.mul_neg, Matrix.neg_mul]

end Slice

section Circuits

variable {T : Type*} {L nR s K₁ KW Q B : ℕ} [NeZero Q] {F κ CW CWr : Type*} [Fintype F]
  [DecidableEq F] [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW]

/-- The reflection about the clean input point of the encoder registers. -/
noncomputable def reflInL (f₀ : F) (a₀ : κ) :
    Matrix (EncReg L nR s κ (WcTX K₁ KW Q F) (ScrX K₁ KW Q F))
      (EncReg L nR s κ (WcTX K₁ KW Q F) (ScrX K₁ KW Q F)) ℂ :=
  1 - (2 : ℂ) • (basisEmb (pt₀ (s := s) (Wr := ScrX K₁ KW Q F) (tgt₀ (L := L) (nR := nR) a₀)
      (wc₀X f₀) (scr₀X f₀)) *
    (basisEmb (pt₀ (s := s) (Wr := ScrX K₁ KW Q F) (tgt₀ (L := L) (nR := nR) a₀)
      (wc₀X f₀) (scr₀X f₀)))ᴴ)

/-- The reflection about the clean output point of the encoder registers. -/
noncomputable def reflOutL (f₀ : F) (a₀ : κ) :
    Matrix (EncReg L nR s κ (WcTX K₁ KW Q F) (ScrX K₁ KW Q F))
      (EncReg L nR s κ (WcTX K₁ KW Q F) (ScrX K₁ KW Q F)) ℂ :=
  1 - (2 : ℂ) • (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := WcTX K₁ KW Q F)
      (Wr := ScrX K₁ KW Q F) (s := s) (ix₀ a₀) (wc₀X f₀) (scr₀X f₀)) *
    (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := WcTX K₁ KW Q F)
      (Wr := ScrX K₁ KW Q F) (s := s) (ix₀ a₀) (wc₀X f₀) (scr₀X f₀)))ᴴ)

/-- **One stage with local reflections**: `stageCX` with the reflections of the amplification
rounds acting on the encoder registers only (the identity on the child register). -/
noncomputable def stageCL (P : PrepFamX KW Q B F) (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2) (tg : Fin 8 → T) (a₀ : κ)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (child : WCirc T (K₁ + KW) CW) :
    WCirc T (K₁ + KW) (SRegX L nR s K₁ KW Q F κ CW) :=
  .seq (ampC (unampInCX P codeC codeR (tg 0) (tg 1) (tg 2) (tg 3))
      (liftR (reflOutL P.f₀ a₀)) (-liftR (reflInL P.f₀ a₀)))
    (.seq (childCX idxEq child)
      (.seq (ampC (unampOutCX P codeC codeR (tg 4) (tg 5) (tg 2) (tg 3))
          (liftR (reflOutL P.f₀ a₀)) (-liftR (reflInL P.f₀ a₀))).adj
        (permCX codeP (tg 6) (tg 7))))

/-- **The query count of a stage with local reflections**: `26` plus the child's. -/
theorem queries_stageCL (P : PrepFamX KW Q B F) (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2) (tg : Fin 8 → T) (a₀ : κ)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (child : WCirc T (K₁ + KW) CW) :
    (stageCL (nR := nR) (s := s) P codeC codeR codeP tg a₀ idxEq child).queries =
      child.queries + 26 := by
  simp [stageCL, queries_ampC, unampInCX, unampOutCX, encGX, colPrepCX, rowPrepCX,
    stdPrepS_queries, childCX, permCX]
  ring

theorem queries_stageCL_adj (P : PrepFamX KW Q B F) (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2) (tg : Fin 8 → T) (a₀ : κ)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (child : WCirc T (K₁ + KW) CW) :
    (stageCL (nR := nR) (s := s) P codeC codeR codeP tg a₀ idxEq child).adj.queries =
      child.queries + 26 := by
  rw [WCirc.queries_adj, queries_stageCL]

theorem reflInL_mem (f₀ : F) (a₀ : κ) :
    reflInL (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) f₀ a₀ ∈
      unitaryGroup _ ℂ :=
  reflection_mem_unitaryGroup (basisEmb_isometry (pt₀_injective _ _ _))

theorem reflOutL_mem (f₀ : F) (a₀ : κ) :
    reflOutL (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) f₀ a₀ ∈
      unitaryGroup _ ℂ :=
  reflection_mem_unitaryGroup (basisEmb_isometry (pt₄_injective _ _ _))

theorem isUnitary_ampCL {u : WCirc T (K₁ + KW) (SRegX L nR s K₁ KW Q F κ CW)} (hu : u.IsUnitary)
    (f₀ : F) (a₀ : κ) :
    (ampC u (liftR (reflOutL (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) f₀ a₀))
      (-liftR (reflInL (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) f₀ a₀))
        : WCirc T (K₁ + KW) (SRegX L nR s K₁ KW Q F κ CW)).IsUnitary := by
  have hneg : -(liftR (reflInL (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) f₀ a₀)
      : Matrix (SRegX L nR s K₁ KW Q F κ CW) (SRegX L nR s K₁ KW Q F κ CW) ℂ) ∈
        unitaryGroup _ ℂ := by
    have h := liftR_mem_unitaryGroup (R := CW) (reflInL_mem (L := L) (nR := nR) (s := s)
      (K₁ := K₁) (KW := KW) (Q := Q) f₀ a₀)
    rw [mem_unitaryGroup_iff] at h ⊢
    rw [star_neg, neg_mul_neg]; exact h
  exact ⟨hu, liftR_mem_unitaryGroup (reflOutL_mem f₀ a₀), WCirc.isUnitary_adj hu, hneg, hu⟩

theorem isUnitary_stageCL (P : PrepFamX KW Q B F) (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2) (tg : Fin 8 → T) (a₀ : κ)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) {child : WCirc T (K₁ + KW) CW} (hch : child.IsUnitary) :
    (stageCL (nR := nR) (s := s) P codeC codeR codeP tg a₀ idxEq child).IsUnitary := by
  refine ⟨isUnitary_ampCL (isUnitary_unampInCX P _ _ _ _ _ _) _ _,
    ⟨permMat_mem_unitaryGroup _, WCirc.isUnitary_lift _ hch, permMat_mem_unitaryGroup _⟩,
    WCirc.isUnitary_adj (isUnitary_ampCL (isUnitary_unampOutCX P _ _ _ _ _ _) _ _),
    trivial, WCirc.submatrix_equiv_mem_unitaryGroup (ctrl_mem_unitaryGroup fun _ =>
      decGatex_mem_unitaryGroup _) _, trivial⟩

/-- **An amplified encoder with local reflections** is the lift of the round on the encoder
registers. -/
theorem evalW_ampC_liftR {G : T → SRegX L nR s K₁ KW Q F κ CW → Fin (K₁ + KW) → ZMod 2}
    {u : WCirc T (K₁ + KW) (SRegX L nR s K₁ KW Q F κ CW)}
    {U : Matrix (EncReg L nR s κ (WcTX K₁ KW Q F) (ScrX K₁ KW Q F))
      (EncReg L nR s κ (WcTX K₁ KW Q F) (ScrX K₁ KW Q F)) ℂ}
    (hU : u.evalW G = liftR U) (f₀ : F) (a₀ : κ) :
    (ampC u (liftR (reflOutL (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) f₀ a₀))
      (-liftR (reflInL (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) f₀ a₀))).evalW
        G =
      liftR (oaaRound U (basisEmb (pt₀ (s := s) (Wr := ScrX K₁ KW Q F)
        (tgt₀ (L := L) (nR := nR) a₀) (wc₀X f₀) (scr₀X f₀)))
        (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := WcTX K₁ KW Q F)
          (Wr := ScrX K₁ KW Q F) (s := s) (ix₀ a₀) (wc₀X f₀) (scr₀X f₀)))) := by
  simp only [ampC, WCirc.evalW, WCirc.evalW_adj, hU]
  rw [← oaa_liftR]
  rfl

end Circuits

section Bound

/-- **Compression through a port commuting with a permutation**: if `ιᴴ Pm = Π ιᴴ` and the outer
factors agree on the range of `ι`, the compressed blocks agree. -/
theorem block_congr {Y X : Type*} [Fintype Y] [Fintype X] [DecidableEq Y] [DecidableEq X]
    (Pm : Matrix Y Y ℂ) (Pq : Matrix X X ℂ) (ι : Matrix Y X ℂ) (hP : ιᴴ * Pm = Pq * ιᴴ)
    (A A' B B' C : Matrix Y Y ℂ) (hA : A * ι = A' * ι) (hB : B * ι = B' * ι) :
    ιᴴ * (Pm * Aᴴ * C * B) * ι = ιᴴ * (Pm * A'ᴴ * C * B') * ι := by
  have key : ∀ A B : Matrix Y Y ℂ, ιᴴ * (Pm * Aᴴ * C * B) * ι = Pq * (A * ι)ᴴ * C * (B * ι) := by
    intro A B
    rw [conjTranspose_mul]
    simp only [← Matrix.mul_assoc]
    rw [hP]
  rw [key, key, hA, hB]

variable {T : Type*} [DecidableEq T] {L nR s K₁ KW Q : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
  {K : Code 𝔽 s nR} [NeZero Q] {F : Type*} [Fintype F] [DecidableEq F]
  {κ CW CWr : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ] [Fintype CW]
  [DecidableEq CW] {B : ℕ} [NeZero B] (P : PrepFamX KW Q B F)

/-- **The local reflections do not change the compressed block of the stage**: on the data port
(clean encoder registers and clean child register) the stage with local reflections has the same
block as `stageCX`. The unamplified encoders are lifts `U ⊗ 1` (their words read the encoder
registers only), so on the clean-child slice the full and the local reflections act alike; the
row permutation commutes with the data port. -/
theorem stageCL_block (hKR : Fintype.card (TgR L s κ) ≤ 2 ^ K₁)
    (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit))
    (rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ))
    {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr)
    (cwr₀ : CWr) (child : WCirc T (K₁ + KW) CW)
    (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) (π : Equiv.Perm (κ ⊕ Fin s)) :
    (portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) P.f₀ a₀ idxEq cwr₀)ᴴ *
        (stageCL (nR := nR) (s := s) P (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq
          child).evalW (stageWordRX P tg a₀ rcIn rcOut rr π Gch) * portInX P.f₀ a₀ idxEq cwr₀ =
      (portInX P.f₀ a₀ idxEq cwr₀)ᴴ *
        (stageCX (nR := nR) (s := s) P (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq cwr₀
          child).evalW (stageWordRX P tg a₀ rcIn rcOut rr π Gch) * portInX P.f₀ a₀ idxEq cwr₀ := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = stageWordRX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW)
      (Q := Q) (CW := CW) P tg a₀ rcIn rcOut rr π Gch := ⟨_, rfl⟩
  rw [← hGdef]
  -- the unamplified encoders are lifts: their words read the encoder registers only
  set DcIn : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
      Matrix (XReg (TgC L κ) K₁ KW Q F) (XReg (TgC L κ) K₁ KW Q F) ℂ := fun i z =>
    (stdPrepS P (codeCol a₀) (tg 0) (tg 1)).evalW
      (fun t p => G t (eColX.symm ((i, (z, ((scr₀X P.f₀, false), childPort idxEq cwr₀ a₀))),
        p))) with hDcIn
  set DcOut : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
      Matrix (XReg (TgC L κ) K₁ KW Q F) (XReg (TgC L κ) K₁ KW Q F) ℂ := fun i z =>
    (stdPrepS P (codeCol a₀) (tg 4) (tg 5)).evalW
      (fun t p => G t (eColX.symm ((i, (z, ((scr₀X P.f₀, false), childPort idxEq cwr₀ a₀))),
        p))) with hDcOut
  set Dr : BGrid L nR × (Fin (L + 1) × κ) →
      Matrix (XReg (TgR L s κ) K₁ KW Q F) (XReg (TgR L s κ) K₁ KW Q F) ℂ := fun t =>
    (stdPrepS P (codeRow a₀) (tg 2) (tg 3)).evalW
      (fun t' p => G t' (eRowX.symm (((t, wc₀X P.f₀), (false, childPort idxEq cwr₀ a₀)), p)))
      with hDr
  have hDin : ∀ σ : ExtCX L nR s K₁ KW Q F κ CW, (stdPrepS P (codeCol a₀) (tg 0) (tg 1)).evalW
      (fun t p => G t (eColX.symm (σ, p))) = DcIn σ.1 σ.2.1 := by
    intro σ
    refine WCirc.evalW_congr (stdPrepS_tagsIn _ _ _ _) fun t ht => ?_
    funext p
    rcases ht with rfl | rfl <;> simp only [hGdef, stageWordRX_tg P htg] <;> rfl
  have hDout : ∀ σ : ExtCX L nR s K₁ KW Q F κ CW, (stdPrepS P (codeCol a₀) (tg 4) (tg 5)).evalW
      (fun t p => G t (eColX.symm (σ, p))) = DcOut σ.1 σ.2.1 := by
    intro σ
    refine WCirc.evalW_congr (stdPrepS_tagsIn _ _ _ _) fun t ht => ?_
    funext p
    rcases ht with rfl | rfl <;> simp only [hGdef, stageWordRX_tg P htg] <;> rfl
  have hDrσ : ∀ σ : ExtRX L nR K₁ KW Q F κ CW, (stdPrepS P (codeRow a₀) (tg 2) (tg 3)).evalW
      (fun t p => G t (eRowX.symm (σ, p))) = Dr σ.1.1 := by
    intro σ
    refine WCirc.evalW_congr (stdPrepS_tagsIn _ _ _ _) fun t ht => ?_
    funext p
    rcases ht with rfl | rfl <;> simp only [hGdef, stageWordRX_tg P htg] <;> rfl
  obtain ⟨Uin, hUin⟩ : ∃ U, (unampInCX (nR := nR) (s := s) (CW := CW) P (codeCol a₀)
      (codeRow a₀) (tg 0) (tg 1) (tg 2) (tg 3)).evalW G = liftR U :=
    ⟨_, evalW_unampInCX P G (codeCol a₀) (codeRow a₀) (tg 0) (tg 1) (tg 2) (tg 3) DcIn hDin Dr
      hDrσ⟩
  obtain ⟨Uout, hUout⟩ : ∃ U, (unampOutCX (nR := nR) (s := s) (CW := CW) P (codeCol a₀)
      (codeRow a₀) (tg 4) (tg 5) (tg 2) (tg 3)).evalW G = liftR U :=
    ⟨_, evalW_unampOutCX P G (codeCol a₀) (codeRow a₀) (tg 4) (tg 5) (tg 2) (tg 3) DcOut hDout
      Dr hDrσ⟩
  have hperm := permCX_data P.f₀ G codePerm (codePerm_injective hKR) (tg 6) (tg 7) π a₀ idxEq
    cwr₀ (fun y => by simp only [hGdef, stageWordRX_tg P htg]; rfl)
    (fun y => by simp only [hGdef, stageWordRX_tg P htg]; rfl)
  have hL : (stageCL (nR := nR) (s := s) P (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq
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
  have hF : (stageCX (nR := nR) (s := s) P (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq cwr₀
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

/-- The reversed stages have the same compressed block too. -/
theorem stageCL_block_adj (hKR : Fintype.card (TgR L s κ) ≤ 2 ^ K₁)
    (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit))
    (rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ))
    {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr)
    (cwr₀ : CWr) (child : WCirc T (K₁ + KW) CW)
    (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) (π : Equiv.Perm (κ ⊕ Fin s)) :
    (portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) P.f₀ a₀ idxEq cwr₀)ᴴ *
        (stageCL (nR := nR) (s := s) P (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq
          child).adj.evalW (stageWordRX P tg a₀ rcIn rcOut rr π Gch) *
        portInX P.f₀ a₀ idxEq cwr₀ =
      (portInX P.f₀ a₀ idxEq cwr₀)ᴴ *
        (stageCX (nR := nR) (s := s) P (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq cwr₀
          child).adj.evalW (stageWordRX P tg a₀ rcIn rcOut rr π Gch) *
        portInX P.f₀ a₀ idxEq cwr₀ := by
  have e : ∀ (A : Matrix (SRegX L nR s K₁ KW Q F κ CW) (κ ⊕ Fin s) ℂ)
      (M : Matrix (SRegX L nR s K₁ KW Q F κ CW) (SRegX L nR s K₁ KW Q F κ CW) ℂ),
      Aᴴ * Mᴴ * A = (Aᴴ * M * A)ᴴ := by
    intro A M
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [WCirc.evalW_adj, WCirc.evalW_adj, e, e,
    stageCL_block P hKR rcIn rcOut rr htg a₀ idxEq cwr₀ child Gch π]

/-- **The stage bound with local reflections**: the bound of `stageCX_boundR`, for the stage
whose amplification rounds reflect on the encoder registers only. -/
theorem stageCL_boundR [CharP 𝔽 2] (hK : K.Valid)
    (hL1 : 1 ≤ L) {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ} (hη : 0 < η)
    (hKC : Fintype.card (TgC L κ) ≤ 2 ^ K₁) (hKR : Fintype.card (TgR L s κ) ≤ 2 ^ K₁)
    {rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit)}
    {rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ)}
    (hvIn : ∀ x z, (rcIn (Sum.inl x) z).Valid Q B) (hvOut : ∀ x z, (rcOut (Sum.inl x) z).Valid Q B)
    (hvR : ∀ t, (rr t).Valid Q B)
    (haIn : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp Q B (rcIn (Sum.inl x) z) (Sum.inl ma) - colVec K V x z (Sum.inl ma)‖ ^ 2 ≤ (η / 8) ^ 2)
    (haOut : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp Q B (rcOut (Sum.inl x) z) (Sum.inl ma) - colVec K Vᴴ x z (Sum.inl ma)‖ ^ 2 ≤
        (η / 8) ^ 2)
    (haR : ∀ t, ∑ y, ‖recAmp Q B (rr t) y - rowState (s := s) K t y‖ ^ 2 ≤ (η / 8) ^ 2)
    {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr)
    (cwr₀ : CWr) {child : WCirc T (K₁ + KW) CW} (hchU : child.IsUnitary)
    (hchT : child.TagsIn fun t => t ∉ Set.range tg)
    (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) {α' : ℝ} (hα' : 0 ≤ α')
    (hch : ∀ z, ‖(Matrix.of fun a a' => child.evalW (Gch z) (childPort idxEq cwr₀ a)
      (childPort idxEq cwr₀ a')) - feedback V (binPhase K.coord K.α z)‖ ≤ α')
    (π : Equiv.Perm (κ ⊕ Fin s)) :
    ‖(portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) P.f₀ a₀ idxEq cwr₀)ᴴ *
        (stageCL (nR := nR) (s := s) P (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq
          child).evalW (stageWordRX P tg a₀ rcIn rcOut rr π Gch) * portInX P.f₀ a₀ idxEq cwr₀ -
        permMat π * V‖ ≤ α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * (P.εU + P.εΦ))) := by
  rw [stageCL_block P hKR rcIn rcOut rr htg a₀ idxEq cwr₀ child Gch π]
  exact stageCX_boundR P hK hL1 hV hD hη hKC hKR hvIn hvOut hvR haIn haOut haR htg a₀ idxEq
    cwr₀ hchU hchT Gch hα' hch π

/-- **The reversed stage with local reflections** has the same bound against `(π V)†`. -/
theorem stageCL_boundR_adj [CharP 𝔽 2] (hK : K.Valid)
    (hL1 : 1 ≤ L) {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ} (hη : 0 < η)
    (hKC : Fintype.card (TgC L κ) ≤ 2 ^ K₁) (hKR : Fintype.card (TgR L s κ) ≤ 2 ^ K₁)
    {rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit)}
    {rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ)}
    (hvIn : ∀ x z, (rcIn (Sum.inl x) z).Valid Q B) (hvOut : ∀ x z, (rcOut (Sum.inl x) z).Valid Q B)
    (hvR : ∀ t, (rr t).Valid Q B)
    (haIn : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp Q B (rcIn (Sum.inl x) z) (Sum.inl ma) - colVec K V x z (Sum.inl ma)‖ ^ 2 ≤ (η / 8) ^ 2)
    (haOut : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp Q B (rcOut (Sum.inl x) z) (Sum.inl ma) - colVec K Vᴴ x z (Sum.inl ma)‖ ^ 2 ≤
        (η / 8) ^ 2)
    (haR : ∀ t, ∑ y, ‖recAmp Q B (rr t) y - rowState (s := s) K t y‖ ^ 2 ≤ (η / 8) ^ 2)
    {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr)
    (cwr₀ : CWr) {child : WCirc T (K₁ + KW) CW} (hchU : child.IsUnitary)
    (hchT : child.TagsIn fun t => t ∉ Set.range tg)
    (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) {α' : ℝ} (hα' : 0 ≤ α')
    (hch : ∀ z, ‖(Matrix.of fun a a' => child.evalW (Gch z) (childPort idxEq cwr₀ a)
      (childPort idxEq cwr₀ a')) - feedback V (binPhase K.coord K.α z)‖ ≤ α')
    (π : Equiv.Perm (κ ⊕ Fin s)) :
    ‖(portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) P.f₀ a₀ idxEq cwr₀)ᴴ *
        (stageCL (nR := nR) (s := s) P (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq
          child).adj.evalW (stageWordRX P tg a₀ rcIn rcOut rr π Gch) *
        portInX P.f₀ a₀ idxEq cwr₀ -
        (permMat π * V)ᴴ‖ ≤ α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * (P.εU + P.εΦ))) := by
  rw [stageCL_block_adj P hKR rcIn rcOut rr htg a₀ idxEq cwr₀ child Gch π]
  exact stageCX_boundR_adj P hK hL1 hV hD hη hKC hKR hvIn hvOut hvR haIn haOut haR htg a₀
    idxEq cwr₀ hchU hchT Gch hα' hch π

end Bound

section Shortcut

variable {L nR s : ℕ} {κ Wc Wr : Type*} [Fintype κ] [DecidableEq κ] [Fintype Wc] [DecidableEq Wc]
  [Fintype Wr] [DecidableEq Wr]

/-- **The negation after the grid Fourier transform is the inverse transform.** -/
theorem negFourier_eq :
    permMat (Equiv.neg (BGrid L nR)) * fourierMat (L := L) (nR := nR) =
      (fourierMat (L := L) (nR := nR))ᴴ := by
  ext z w
  rw [Matrix.mul_apply, Finset.sum_eq_single (-z)]
  · simp only [permMat, Matrix.of_apply, Equiv.neg_apply, neg_neg, ite_true, one_mul, fourierMat,
      conjTranspose_apply, star_mul', star_gridNorm, chiB_neg_right, chiB_comm]
  · intro y _ hy
    have : z ≠ -y := by
      intro h; apply hy; rw [h, neg_neg]
    simp [permMat, this]
  · simp

/-- **The output encoder's last two gates are one inverse transform**: `gate₆ · gate₅ = gate₂`. -/
theorem gate₆_mul_gate₅ :
    (gate₆ : Matrix (EncReg L nR s κ Wc Wr) (EncReg L nR s κ Wc Wr) ℂ) * gate₅ = gate₂ := by
  rw [gate₆, gate₅, gate₂, regGate_mul_same]
  simp only [negFourier_eq]

end Shortcut

section CoefLocal

open CoefS

variable {T : Type*} [DecidableEq T] {L nR s K₁ : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
  {K : Code 𝔽 s nR} {κ CW CWr : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ]
  [Fintype CW] [DecidableEq CW] {q K₂ Kh r β : ℕ}
  (hrec : (2 ^ q + 1) * (2 ^ q + 1) * 2 ^ β ≤ 2 ^ K₂) (hKh : flagH (2 ^ q) < 2 ^ Kh)

/-- **One amplified stage with coefficient rotations and local reflections**: the bound of
`CoefS.stageCoef_bound` for the stage whose reflections test the encoder registers only. -/
theorem stageCoefL_bound [CharP 𝔽 2] (hK : K.Valid)
    (hL1 : 1 ≤ L) {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ} (hη : 0 < η)
    (hKC : Fintype.card (TgC L κ) ≤ 2 ^ K₁) (hKR : Fintype.card (TgR L s κ) ≤ 2 ^ K₁)
    {rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit)}
    {rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ)}
    (hvIn : ∀ x z, (rcIn (Sum.inl x) z).Valid (2 ^ q) (2 ^ β))
    (hvOut : ∀ x z, (rcOut (Sum.inl x) z).Valid (2 ^ q) (2 ^ β))
    (hvR : ∀ t, (rr t).Valid (2 ^ q) (2 ^ β))
    (haIn : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp (2 ^ q) (2 ^ β) (rcIn (Sum.inl x) z) (Sum.inl ma) - colVec K V x z (Sum.inl ma)‖ ^ 2 ≤
        (η / 8) ^ 2)
    (haOut : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp (2 ^ q) (2 ^ β) (rcOut (Sum.inl x) z) (Sum.inl ma) - colVec K Vᴴ x z (Sum.inl ma)‖ ^ 2 ≤
        (η / 8) ^ 2)
    (haR : ∀ t, ∑ y, ‖recAmp (2 ^ q) (2 ^ β) (rr t) y - rowState (s := s) K t y‖ ^ 2 ≤ (η / 8) ^ 2)
    {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr)
    (cwr₀ : CWr) {child : WCirc T (K₁ + (K₂ + CoefR.KC Kh r)) CW} (hchU : child.IsUnitary)
    (hchT : child.TagsIn fun t => t ∉ Set.range tg)
    (Gch : BGrid L nR → T → CW → Fin (K₁ + (K₂ + CoefR.KC Kh r)) → ZMod 2) {α' : ℝ} (hα' : 0 ≤ α')
    (hch : ∀ z, ‖(Matrix.of fun a a' => child.evalW (Gch z) (childPort idxEq cwr₀ a)
      (childPort idxEq cwr₀ a')) - feedback V (binPhase K.coord K.α z)‖ ≤ α')
    (π : Equiv.Perm (κ ⊕ Fin s)) :
    ‖(portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := K₂ + CoefR.KC Kh r) (Q := 2 ^ q)
        (IvC.fw₀ r) a₀ idxEq cwr₀)ᴴ *
        (stageCL (nR := nR) (s := s) (IvC.famX q K₂ Kh r β hrec hKh) (codeCol a₀) (codeRow a₀)
          codePerm tg a₀ idxEq child).evalW
          (stageWordRX (IvC.famX q K₂ Kh r β hrec hKh) tg a₀ rcIn rcOut rr π Gch) *
        portInX (IvC.fw₀ r) a₀ idxEq cwr₀ - permMat π * V‖ ≤
      α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 256 * (1 / 2 ^ r))) := by
  have h := stageCL_block (IvC.famX q K₂ Kh r β hrec hKh) hKR rcIn rcOut rr htg a₀ idxEq cwr₀
    child Gch π
  have h' : (portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := K₂ + CoefR.KC Kh r)
      (Q := 2 ^ q) (IvC.fw₀ r) a₀ idxEq cwr₀)ᴴ *
        (stageCL (nR := nR) (s := s) (IvC.famX q K₂ Kh r β hrec hKh) (codeCol a₀) (codeRow a₀)
          codePerm tg a₀ idxEq child).evalW
          (stageWordRX (IvC.famX q K₂ Kh r β hrec hKh) tg a₀ rcIn rcOut rr π Gch) *
        portInX (IvC.fw₀ r) a₀ idxEq cwr₀ =
      (portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := K₂ + CoefR.KC Kh r)
      (Q := 2 ^ q) (IvC.fw₀ r) a₀ idxEq cwr₀)ᴴ *
        (stageCX (nR := nR) (s := s) (IvC.famX q K₂ Kh r β hrec hKh) (codeCol a₀) (codeRow a₀)
          codePerm tg a₀ idxEq cwr₀ child).evalW
          (stageWordRX (IvC.famX q K₂ Kh r β hrec hKh) tg a₀ rcIn rcOut rr π Gch) *
        portInX (IvC.fw₀ r) a₀ idxEq cwr₀ := h
  rw [h']
  exact stageCoef_bound hrec hKh hK hL1 hV hD hη hKC hKR hvIn hvOut hvR haIn haOut haR htg a₀
    idxEq cwr₀ hchU hchT Gch hα' hch π

/-- **The reversed stage with coefficient rotations and local reflections**. -/
theorem stageCoefL_bound_adj [CharP 𝔽 2] (hK : K.Valid)
    (hL1 : 1 ≤ L) {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ} (hη : 0 < η)
    (hKC : Fintype.card (TgC L κ) ≤ 2 ^ K₁) (hKR : Fintype.card (TgR L s κ) ≤ 2 ^ K₁)
    {rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit)}
    {rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ)}
    (hvIn : ∀ x z, (rcIn (Sum.inl x) z).Valid (2 ^ q) (2 ^ β))
    (hvOut : ∀ x z, (rcOut (Sum.inl x) z).Valid (2 ^ q) (2 ^ β))
    (hvR : ∀ t, (rr t).Valid (2 ^ q) (2 ^ β))
    (haIn : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp (2 ^ q) (2 ^ β) (rcIn (Sum.inl x) z) (Sum.inl ma) - colVec K V x z (Sum.inl ma)‖ ^ 2 ≤
        (η / 8) ^ 2)
    (haOut : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp (2 ^ q) (2 ^ β) (rcOut (Sum.inl x) z) (Sum.inl ma) - colVec K Vᴴ x z (Sum.inl ma)‖ ^ 2 ≤
        (η / 8) ^ 2)
    (haR : ∀ t, ∑ y, ‖recAmp (2 ^ q) (2 ^ β) (rr t) y - rowState (s := s) K t y‖ ^ 2 ≤ (η / 8) ^ 2)
    {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr)
    (cwr₀ : CWr) {child : WCirc T (K₁ + (K₂ + CoefR.KC Kh r)) CW} (hchU : child.IsUnitary)
    (hchT : child.TagsIn fun t => t ∉ Set.range tg)
    (Gch : BGrid L nR → T → CW → Fin (K₁ + (K₂ + CoefR.KC Kh r)) → ZMod 2) {α' : ℝ} (hα' : 0 ≤ α')
    (hch : ∀ z, ‖(Matrix.of fun a a' => child.evalW (Gch z) (childPort idxEq cwr₀ a)
      (childPort idxEq cwr₀ a')) - feedback V (binPhase K.coord K.α z)‖ ≤ α')
    (π : Equiv.Perm (κ ⊕ Fin s)) :
    ‖(portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := K₂ + CoefR.KC Kh r) (Q := 2 ^ q)
        (IvC.fw₀ r) a₀ idxEq cwr₀)ᴴ *
        (stageCL (nR := nR) (s := s) (IvC.famX q K₂ Kh r β hrec hKh) (codeCol a₀) (codeRow a₀)
          codePerm tg a₀ idxEq child).adj.evalW
          (stageWordRX (IvC.famX q K₂ Kh r β hrec hKh) tg a₀ rcIn rcOut rr π Gch) *
        portInX (IvC.fw₀ r) a₀ idxEq cwr₀ - (permMat π * V)ᴴ‖ ≤
      α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 256 * (1 / 2 ^ r))) := by
  have h := stageCL_block_adj (IvC.famX q K₂ Kh r β hrec hKh) hKR rcIn rcOut rr htg a₀ idxEq cwr₀
    child Gch π
  have h' : (portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := K₂ + CoefR.KC Kh r)
      (Q := 2 ^ q) (IvC.fw₀ r) a₀ idxEq cwr₀)ᴴ *
        (stageCL (nR := nR) (s := s) (IvC.famX q K₂ Kh r β hrec hKh) (codeCol a₀) (codeRow a₀)
          codePerm tg a₀ idxEq child).adj.evalW
          (stageWordRX (IvC.famX q K₂ Kh r β hrec hKh) tg a₀ rcIn rcOut rr π Gch) *
        portInX (IvC.fw₀ r) a₀ idxEq cwr₀ =
      (portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := K₂ + CoefR.KC Kh r)
      (Q := 2 ^ q) (IvC.fw₀ r) a₀ idxEq cwr₀)ᴴ *
        (stageCX (nR := nR) (s := s) (IvC.famX q K₂ Kh r β hrec hKh) (codeCol a₀) (codeRow a₀)
          codePerm tg a₀ idxEq cwr₀ child).adj.evalW
          (stageWordRX (IvC.famX q K₂ Kh r β hrec hKh) tg a₀ rcIn rcOut rr π Gch) *
        portInX (IvC.fw₀ r) a₀ idxEq cwr₀ := h
  rw [h']
  exact stageCoef_bound_adj hrec hKh hK hL1 hV hD hη hKC hKR hvIn hvOut hvR haIn haOut haR htg a₀
    idxEq cwr₀ hchU hchT Gch hα' hch π

/-- **`26` Boolean parity queries plus the child's**, in either direction. -/
theorem stageCoefL_queries (tg : Fin 8 → T) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr)
    (child : WCirc T (K₁ + (K₂ + CoefR.KC Kh r)) CW) :
    (stageCL (nR := nR) (s := s) (IvC.famX q K₂ Kh r β hrec hKh) (codeCol a₀) (codeRow a₀)
        codePerm tg a₀ idxEq child).queries = child.queries + 26 ∧
      (stageCL (nR := nR) (s := s) (IvC.famX q K₂ Kh r β hrec hKh) (codeCol a₀) (codeRow a₀)
        codePerm tg a₀ idxEq child).adj.queries = child.queries + 26 :=
  ⟨queries_stageCL _ _ _ _ _ _ _ _, queries_stageCL_adj _ _ _ _ _ _ _ _⟩

end CoefLocal

end Bin

end Refined

end LinearQuerySynthesis
