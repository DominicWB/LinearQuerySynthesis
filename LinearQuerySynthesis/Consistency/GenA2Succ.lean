import LinearQuerySynthesis.Consistency.GenA2Spec

/-! # Theorem A.2, explicit chain: one stage -/


open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

section Succ

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

/-- **One stage of Appendix H.4 in elementary gates, explicitly** (`levelSpecXEI_succ` for given
witnesses): from level `i` with circuits `eCh`, `eo`, the stage register with the explicit stage
circuits `Explicit.stOpsX … ab tg ci eCh` and `Explicit.stOpsXO … tg ci eo` satisfies the level
specification `i + 1` with the package's errors and counts. -/
theorem levelSpecXW_succ (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh)
    (hcw : (IvB.famXW q Kh r β hKh).cw = F.cw)
    {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] [CharP 𝔽 2]
    {i : ℕ} [NeZero (dimR d₀ s i)] {α η ε : ℝ}
    {good : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) ℂ → Bin.EvalTree L nR d₀ s i → Prop}
    {wR wP gC gO : ℕ} {ab : Fin (estar L) → ℤ × ℤ} (hab : RefP.CoefOK r (estar L) ab)
    {R RW WR WP : Type} [Fintype R] [DecidableEq R] [Fintype WR] [DecidableEq WR] [Fintype WP]
    [DecidableEq WP] {idxEq : R ≃ (Fin (dimR d₀ s i) ⊕ Fin L) × RW} {rw₀ : RW} {E : Enc R WR}
    {hw : ℕ → GridQ.GW L nR → WR} {lw : Fin (J + 1) × Fin 8 → Fin (4 * K₁ + q) → Option WR}
    {eCh eo : List (EOp (Fin (J + 1) × Fin 8) (K₁ + CoefW.KW q Kh r β) (WR ⊕ (WP ⊕ QA r L)))}
    (h : LevelSpecXW J L nR K₁ q Kh r β F d₀ hd0 s RR i (dimR d₀ s i) α good ε wR wP gC gO ab R RW
      WR WP idxEq rw₀ E hw lw eCh eo)
    (ci : ChildIdxE E idxEq K₁) (ιS : StPoolX K₁ q Kh r β L nR K₁ ↪ WP)
    (hi : i + 1 ≤ J)
    {K : Code 𝔽 (s (i + 1)) nR} (hK : K.Valid) (hL1 : 1 ≤ L) (hη : 0 < η)
    (hKC : 2 * (L + 1) * dimR d₀ s i ≤ 2 ^ K₁) (hKR : dimR d₀ s i + s (i + 1) + L ≤ 2 ^ K₁)
    (hα : 0 ≤ α) (hvR : ∀ t, (RR (s (i + 1)) (dimR d₀ s i) t).Valid (2 ^ q) (2 ^ β))
    (haR : ∀ t, ∑ y, ‖recAmp (2 ^ q) (2 ^ β) (RR (s (i + 1)) (dimR d₀ s i) t) y -
      Bin.rowState (s := s (i + 1)) K t y‖ ^ 2 ≤ (η / 8) ^ 2)
    (hst : StOK (ppW K₁ q Kh r β) L (s (i + 1)) K₁ (Fin (dimR d₀ s i))) :
    LevelSpecXW J L nR K₁ q Kh r β F d₀ hd0 s RR (i + 1) (dimR d₀ s (i + 1))
      (α + 16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * ((IvB.famXW q Kh r β hKh).εU +
        (IvB.famXW q Kh r β hKh).εΦ))))
      (fun U o => Bin.StageGood (2 ^ q) (2 ^ β) η K U o.1 ∧
        ∀ z, good (feedback (stageMat U o.1.perm) (binPhase K.coord K.α z)) (o.2 z))
      (24 * (2 * (estar L * (8 * (1 / 2 ^ r)))) + ε)
      (Fintype.card (EWX K₁ q Kh r β L nR K₁) + wR) wP (stGX K₁ q Kh r β L nR K₁ + gC)
      (stGOX K₁ q Kh r β L nR K₁ + gO) ab
      (SRX K₁ q Kh r β L nR (s (i + 1)) (Fin (dimR d₀ s i)) R)
      ((((BGrid L nR × (Fin (L + 1) × Fin (dimR d₀ s i))) × WcTX K₁ (CoefW.KW q Kh r β) (2 ^ q)
        (IvC.FW r)) × (ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r) × Bool)) × R)
      (EWX K₁ q Kh r β L nR K₁ ⊕ WR) WP
      (idxS L nR (s (i + 1)) K₁ q Kh r β (dimR d₀ s i) R)
      ((((Bin.tgt₀ (L := L) (nR := nR) (0 : Fin (dimR d₀ s i)), wc₀X (IvB.famXW q Kh r β hKh).f₀),
        (scr₀X (IvB.famXW q Kh r β hKh).f₀, false)), childPort idxEq rw₀ (0 : Fin (dimR d₀ s i))))
      (encPr (encXE (nR := nR) hst) E)
      (fun l g => if l = i + 1 then .inl (.inr (.inl (.inl (.inl g)))) else .inr (hw l g))
      (fun t u => if (t.1 : ℕ) = i + 1 then stLW t.2 u else (lw t u).map Sum.inr)
      (Explicit.stOpsX K₁ q Kh r β L nR K₁ (s (i + 1)) (Fin (dimR d₀ s i)) WR WP ιS ab (tgAt J i)
        ci eCh)
      (Explicit.stOpsXO K₁ q Kh r β L nR K₁ (s (i + 1)) (Fin (dimR d₀ s i)) WR WP ιS (tgAt J i) ci
        eo) := by
  obtain ⟨c, wd, hist, loc, hcU, hcT, hcq, hrg, hW, hcb, hhw, hlw, ⟨ε', hε', hce⟩, hwR, hwP, hgC,
    hRO, hgO, hz, hinj⟩ := h
  set P := IvB.famXW q Kh r β hKh with hP
  set a₀ : Fin (dimR d₀ s i) := 0 with ha₀
  have ha₀0 : (Enum.equiv a₀ : ℕ) = 0 := rfl
  set tg : Fin 8 → Fin (J + 1) × Fin 8 := tgAt J i with htgdef
  have htg : Function.Injective tg := tgAt_injective J i
  have htg1 : ∀ k, ((tg k).1 : ℕ) = i + 1 := fun k => tgAt_fst hi k
  refine ⟨stageCL (nR := nR) (s := s (i + 1)) P (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq c,
    fun o => stageWordRX P tg a₀ o.1.colIn o.1.colOut (RR (s (i + 1)) (dimR d₀ s i)) o.1.perm
      (fun z => wd (o.2 z)),
    fun y l => if l = i + 1 then y.1.2.1.1.1 else hist y.2 l,
    fun t y => if (t.1 : ℕ) = i + 1 then
      ((Enum.equiv y.1.1 : ℕ), (y.1.2.1.1.2.1 : ℕ), (y.1.2.1.1.2.2 : ℕ), offS t.2 y, labS t.2 y)
      else loc t y.2,
    isUnitary_stageCL P _ _ _ tg a₀ idxEq hcU, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stageCL_tagsIn P _ _ _ a₀ idxEq (fun k => le_of_eq (htg1 k))
      (WCirc.tagsIn_mono (fun t ht => by omega) hcT)
  · rw [queries_stageCL, hcq]; ring
  · intro t y ht
    beta_reduce
    by_cases hti : (t.1 : ℕ) = i + 1
    · simp only [hti, ite_true]
      have hx : (Enum.equiv y.1.1 : ℕ) < dimR d₀ s i + s (i + 1) + L := (Enum.equiv y.1.1).2
      have hm : (y.1.2.1.1.2.1 : ℕ) < L + 1 := y.1.2.1.1.2.1.2
      have ha : (y.1.2.1.1.2.2 : ℕ) < dimR d₀ s i := y.1.2.1.1.2.2.2
      refine ⟨by omega, by omega, by omega⟩
    · simp only [hti, ite_false]
      exact hrg t y.2 (by omega)
  · intro o t y ht
    beta_reduce
    rcases Nat.lt_or_ge (t.1 : ℕ) (i + 1) with hlt | hge
    · have hne : ∀ k, t ≠ tg k := fun k hk => by
        have := htg1 k; rw [← hk] at this; omega
      have hti : ¬ ((t.1 : ℕ) = i + 1) := by omega
      have hL : stageWordRX P tg a₀ o.1.colIn o.1.colOut (RR (s (i + 1)) (dimR d₀ s i)) o.1.perm
          (fun z => wd (o.2 z)) t y = wd (o.2 y.1.2.1.1.1) t y.2 := by
        simp only [stageWordRX, hne, ite_false]
      rw [hL, hW (o.2 y.1.2.1.1.1) t y.2 (by omega)]
      simp only [hti, ite_false]
      have hji : t.1.val ≠ i + 1 := hti
      simp only [OW.wordW, hji, ite_false]
      refine OW.wordW_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun l h1 h2 h3 => ?_
      have hl : l ≠ i + 1 := by omega
      simp only [hl, ite_false]
    · have hti : (t.1 : ℕ) = i + 1 := by omega
      have htt : t = tg t.2 := by
        refine Prod.ext (Fin.ext ?_) rfl
        rw [htg1, hti]
      rw [htt]
      have e1 := stageWordRX_site P F hcw htg o.1 (RR (s (i + 1)) (dimR d₀ s i))
        (fun z => wd (o.2 z)) t.2 y
      rw [e1]
      have e2 : ((tg t.2).1 : ℕ) = i + 1 := htg1 t.2
      simp only [e2, ite_true]
      simp only [OW.wordW, ite_true]
      rfl
  · intro U hU o ho
    obtain ⟨⟨hD, hIn, hOut⟩, hch⟩ := ho
    have hVs : stageMat U o.1.perm ∈
        unitaryGroup (Fin (dimR d₀ s i) ⊕ Fin (s (i + 1))) ℂ :=
      Submonoid.mul_mem _ (permMat_mem_unitaryGroup _)
        (WCirc.submatrix_equiv_mem_unitaryGroup hU _)
    have hKC' : Fintype.card (TgC L (Fin (dimR d₀ s i))) ≤ 2 ^ K₁ := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      calc (L + 1) * dimR d₀ s i * 2 = 2 * (L + 1) * dimR d₀ s i := by ring
        _ ≤ 2 ^ K₁ := hKC
    have hKR' : Fintype.card (TgR L (s (i + 1)) (Fin (dimR d₀ s i))) ≤ 2 ^ K₁ := by
      simp only [Fintype.card_sum, Fintype.card_fin]; exact hKR
    have hchT : c.TagsIn fun t => t ∉ Set.range tg := WCirc.tagsIn_mono (fun t ht => by
      rintro ⟨k, rfl⟩
      have := htg1 k
      omega) hcT
    have hchild : ∀ z : BGrid L nR, ‖(Matrix.of fun a a' =>
        c.evalW (wd (o.2 z)) (childPort idxEq rw₀ a) (childPort idxEq rw₀ a')) -
          feedback (stageMat U o.1.perm) (binPhase K.coord K.α z)‖ ≤ α := fun z =>
      hcb (feedback (stageMat U o.1.perm) (binPhase K.coord K.α z))
        (feedback_mem_unitaryGroup hVs (binPhase_mem_unitaryGroup K z) hD (by norm_num)) (o.2 z)
        (hch z)
    have hb := stageCL_boundR P hK hL1 hVs hD hη hKC' hKR' (fun x z => (hIn x z).1)
      (fun x z => (hOut x z).1) hvR (fun x z => (hIn x z).2) (fun x z => (hOut x z).2) haR htg
      a₀ idxEq rw₀ hcU hchT (fun z => wd (o.2 z)) hα hchild o.1.perm
    set e : Fin (dimR d₀ s i) ⊕ Fin (s (i + 1)) ≃ Fin (dimR d₀ s (i + 1)) := finSumFinEquiv
      with he
    have hπU : permMat o.1.perm * stageMat U o.1.perm = U.submatrix e e := by
      show permMat o.1.perm * (permMat o.1.perm⁻¹ * U.submatrix e e) = U.submatrix e e
      rw [← Matrix.mul_assoc, permMat_mul, mul_inv_cancel, permMat_one, Matrix.one_mul]
    rw [hπU] at hb
    refine le_trans (le_of_eq ?_) ((norm_submatrix_le _ e.symm.injective
      e.symm.injective).trans hb)
    congr 1
    rw [portInX, withZero_basisEmb, basisEmb_compress]
    ext a a'
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rfl
  · intro y l g h1 h2
    beta_reduce
    by_cases hl : l = i + 1
    · simp only [hl, ite_true]
      rfl
    · simp only [hl, ite_false]
      exact hhw y.2 l g h1 (by omega)
  · intro t y u ht
    beta_reduce
    by_cases hti : (t.1 : ℕ) = i + 1
    · simp only [hti, ite_true]
      exact stLW_spec hst E t.2 y u
    · simp only [hti, ite_false]
      rw [option_elim_map_inr', hlw t y.2 u (by omega)]
      rfl
  · refine ⟨⟨stErrX (2 * (estar L * (8 * (1 / 2 ^ r)))) ε', ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [stErrX_eq]; linarith
    · have : Nonempty R := ⟨idxEq.symm (Sum.inl a₀, rw₀)⟩
      rw [codeCol_eq ha₀0, codeRow_eq ha₀0]
      exact Explicit.xst_wimpl hst E hKh hq hab tg ci a₀ ha₀0 hce ιS
    · rw [Fintype.card_sum]; omega
    · exact hwP
    · exact (Explicit.gates_stOpsX_le K₁ q Kh r β L nR K₁ (s (i + 1)) (Fin (dimR d₀ s i)) WR WP ιS hL1
        ab tg ci eCh).trans (Nat.add_le_add_left hgC _)
    · exact Explicit.xst_refRel ιS ab tg ci hRO
    · exact (Explicit.gates_stOpsXO_le K₁ q Kh r β L nR K₁ (s (i + 1)) (Fin (dimR d₀ s i)) WR WP ιS hL1
        tg ci eo).trans (Nat.add_le_add_left hgO _)
    · -- the clean code of the data port `0` is zero
      intro a ha
      have hix : (Enum.equiv ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin L))).symm
          (Sum.inl a : Fin (dimR d₀ s i + s (i + 1)) ⊕ Fin L)) : ℕ) = 0 := by
        have h1 := idxS_enum ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin L))).symm
          (Sum.inl a : Fin (dimR d₀ s i + s (i + 1)) ⊕ Fin L))
        rw [Equiv.apply_symm_apply] at h1
        rw [← h1]
        exact ha
      funext w
      rcases w with ((j | (((g | (t | t)) | (c | c)) | (rs | b))) | w)
      · show natBits K₁ (Enum.equiv ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin L))).symm
          (Sum.inl a : Fin (dimR d₀ s i + s (i + 1)) ⊕ Fin L))) j = 0
        rw [hix, natBits_zero_word]; rfl
      · show (GridQ.bgEnc L nR).enc 0 g = 0
        rcases g with j | ⟨u, hh, j⟩
        · show natBits (estar L) (0 : ZMod (2 ^ estar L)).val j = 0
          rw [ZMod.val_zero, natBits_zero_word]; rfl
        · show natBits (eu L (u + 1)) (0 : ZMod (2 ^ eu L (u + 1))).val j = 0
          rw [ZMod.val_zero, natBits_zero_word]; rfl
      · show natBits K₁ (Enum.equiv (0 : Fin (L + 1))) t = 0
        rw [show (Enum.equiv (0 : Fin (L + 1)) : ℕ) = 0 from rfl, natBits_zero_word]; rfl
      · show natBits K₁ (Enum.equiv a₀) t = 0
        rw [ha₀0, natBits_zero_word]; rfl
      · exact boolLeaf_false c
      · show (scrE K₁ (CoefW.KW q Kh r β) q r).enc (scr₀X (IvC.fw₀ r)) c = 0
        rw [scrE_zero]; rfl
      · show (scrE K₁ (CoefW.KW q Kh r β) q r).enc (scr₀X (IvC.fw₀ r)) rs = 0
        rw [scrE_zero]; rfl
      · exact boolLeaf_false b
      · show E.enc (childPort idxEq rw₀ a₀) w = 0
        rw [childPort, hz a₀ rfl]; rfl
    · -- the history wires stay distinct
      intro l l' g g' h1 h2 h1' h2' hh
      beta_reduce at hh
      by_cases hl : l = i + 1
      · by_cases hl' : l' = i + 1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hl), ite_eq_left_of_eq_true _ _ (eq_true hl')] at hh
          refine ⟨by omega, ?_⟩
          exact Sum.inl_injective (Sum.inl_injective (Sum.inl_injective
            (Sum.inr_injective (Sum.inl_injective hh))))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hl), ite_eq_right_of_eq_false _ _ (eq_false hl')] at hh
          exact absurd hh Sum.inl_ne_inr
      · by_cases hl' : l' = i + 1
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hl), ite_eq_left_of_eq_true _ _ (eq_true hl')] at hh
          exact absurd hh Sum.inr_ne_inl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hl), ite_eq_right_of_eq_false _ _ (eq_false hl')] at hh
          exact hinj l l' g g' h1 (by omega) h1' (by omega) (Sum.inr_injective hh)

end Succ

end GenA2

end RS

end Refined

end LinearQuerySynthesis
