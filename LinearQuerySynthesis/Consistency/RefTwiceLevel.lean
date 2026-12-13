/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.RefTwiceLevel` (`LevelSpecXEV`, `levelSpecXEV_zero`, `levelSpecXEV_succ`, `LevelSpecXEV.mono`, `levelSpecXEV_chain`, `levelSpecXEV_top`, ...). -/
import LinearQuerySynthesis.Consistency.RefTwiceStage
import LinearQuerySynthesis.Consistency.AddressWires

/-! ## Appendix H.2: the level chain on the ideal reference -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

/-! ### The level specification on the ideal reference -/

section Spec

variable (J L nR K₁ q Kh r β : ℕ) (F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)) (d₀ : ℕ)
  (hd0 : 1 ≤ d₀) (s : ℕ → ℕ)
  (RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))

/-- **The level specification in elementary gates, on the ideal reference**: `LevelSpecXEI`
(`LevelSpecXE` with distinct history wires) and: the circuit `eo` with the cores of the grid
transforms implements the word circuit on the ideal reference (`RefTwice.VImpl`, the ideal
preparation `RefTwice.idealV` on the reference wires) within `53 d₀·8·2^{-r}`, the error of the
terminal level alone: no grid transform adds to it. -/
def LevelSpecXEV (i d : ℕ) (α : ℝ) (good : Matrix (Fin d) (Fin d) ℂ → Bin.EvalTree L nR d₀ s i → Prop)
    (ε : ℝ) (wR wP gC gO : ℕ) : Prop :=
  ∃ (R RW WR WP : Type) (_ : Fintype R) (_ : DecidableEq R) (_ : Fintype RW) (_ : DecidableEq RW)
    (_ : Fintype WR) (_ : DecidableEq WR) (_ : Fintype WP) (_ : DecidableEq WP)
    (idxEq : R ≃ (Fin d ⊕ Fin L) × RW) (rw₀ : RW)
    (c : WCirc (Fin (J + 1) × Fin 8) (K₁ + CoefW.KW q Kh r β) R)
    (wd : Bin.EvalTree L nR d₀ s i → Fin (J + 1) × Fin 8 → R → Fin (K₁ + CoefW.KW q Kh r β) → ZMod 2)
    (hist : R → ℕ → BGrid L nR) (loc : Fin (J + 1) × Fin 8 → R → LocX K₁ (2 ^ q))
    (E : Enc R WR) (_ : ChildIdxE E idxEq K₁) (hw : ℕ → GridQ.GW L nR → WR)
    (lw : Fin (J + 1) × Fin 8 → Fin (4 * K₁ + q) → Option WR)
    (e : List (EOp (Fin (J + 1) × Fin 8) (K₁ + CoefW.KW q Kh r β) (WR ⊕ (WP ⊕ QA r L))))
    (_ : StPoolX K₁ q Kh r β L nR K₁ ↪ WP),
    c.IsUnitary ∧ c.TagsIn (fun t => t.1.val ≤ i) ∧ c.queries = 26 * i + 106 ∧
    (∀ t y, (t.1 : ℕ) ≤ i → (loc t y).1 < 2 ^ K₁ ∧ (loc t y).2.1 < 2 ^ K₁ ∧
      (loc t y).2.2.1 < 2 ^ K₁) ∧
    (∀ o t y, (t.1 : ℕ) ≤ i → wd o t y = OW.wordW F L nR K₁ d₀ hd0 s RR (hist y) (loc t y).1
      (loc t y).2.1 (loc t y).2.2.1 (loc t y).2.2.2.1 (loc t y).2.2.2.2 t.2 t.1 i o) ∧
    (∀ U ∈ unitaryGroup (Fin d) ℂ, ∀ o, good U o →
      ‖(Matrix.of fun a a' => c.evalW (wd o) (idxEq.symm (Sum.inl a, rw₀))
        (idxEq.symm (Sum.inl a', rw₀))) - U‖ ≤ α) ∧
    (∀ y l g, 1 ≤ l → l ≤ i → E.enc y (hw l g) = (GridQ.bgEnc L nR).enc (hist y l) g) ∧
    (∀ t y u, (t.1 : ℕ) ≤ i → locBit K₁ q (loc t y) u = (lw t u).elim 0 (E.enc y)) ∧
    (∃ ε', ε' ≤ ε ∧ WImpl (encPool E (WP ⊕ QA r L)) e c ε') ∧
    Fintype.card WR ≤ wR ∧ Fintype.card (WP ⊕ QA r L) ≤ wP ∧ EOps.gates e ≤ gC ∧
    (∃ eo, RefC.RefRel (prefX r L (RefP.abR r (estar L)) WR WP) e eo ∧ EOps.gates eo ≤ gO ∧
      ∃ εV : ℝ, εV ≤ 53 * (d₀ * (8 * (1 / 2 ^ r))) ∧
        RefTwice.VImpl (RefTwice.qaS WR WP (QA r L)) (RefTwice.idealV r L WR WP)
          (encPool E (WP ⊕ QA r L)) eo c εV) ∧
    (∀ a : Fin d, (a : ℕ) = 0 → E.enc (idxEq.symm (Sum.inl a, rw₀)) = 0) ∧
    (∀ l l' g g', 1 ≤ l → l ≤ i → 1 ≤ l' → l' ≤ i → hw l g = hw l' g' → l = l' ∧ g = g')

end Spec

section Zero

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

/-- **The terminal level in elementary gates**: `termCX` with `26` rounds and the words of the
terminal records, error `L_{26} (ν + ε_U + ε_Φ)` for records within `ν`, implemented within
`53 d₀·8·2^{-r}` by `trmOpsX`. -/
theorem levelSpecXEV_zero (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh)
    (hcw : (IvB.famXW q Kh r β hKh).cw = F.cw) (hd1 : 1 ≤ d₀) (hd : d₀ < 256) {ν : ℝ}
    (hν : 0 ≤ ν) (hKT : 2 * d₀ ≤ 2 ^ K₁) (hdL : d₀ + L ≤ 2 ^ K₁) :
    LevelSpecXEV J L nR K₁ q Kh r β F d₀ hd0 s RR 0 d₀
      (ampLip 26 * (ν + ((IvB.famXW q Kh r β hKh).εU + (IvB.famXW q Kh r β hKh).εΦ)))
      (TermGood (L := L) (2 ^ q) (2 ^ β) ν d₀) (53 * (d₀ * (8 * (1 / 2 ^ r))))
      (Fintype.card (TWrX K₁ q Kh r β))
      (Fintype.card (TPoolX K₁ q Kh r β) + Fintype.card (StPoolX K₁ q Kh r β L nR K₁) +
        Fintype.card (QA r L))
      (53 * tUnGX K₁ q Kh r β d₀ + 26 * trPB K₁ q Kh r β)
      (53 * tUnGX K₁ q Kh r β d₀ + 26 * trPB K₁ q Kh r β) := by
  have : NeZero d₀ := ⟨by omega⟩
  have hT : TOK (ppW K₁ q Kh r β) d₀ L := ⟨hKT, hdL⟩
  set P := IvB.famXW q Kh r β hKh with hP
  have ht : ((0 : Fin (J + 1)), (0 : Fin 8)) ≠ ((0 : Fin (J + 1)), (1 : Fin 8)) := by
    simp [Prod.ext_iff]
  refine ⟨TRX K₁ q Kh r β d₀ L, TWX d₀ K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r),
    TWrX K₁ q Kh r β, TPoolX K₁ q Kh r β ⊕ StPoolX K₁ q Kh r β L nR K₁, inferInstance,
    inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Equiv.refl _, tw₀X (IvC.fw₀ r),
    termCX P ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)) 26,
    fun rt => termWordRX P rt ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)),
    fun _ _ => 0, fun _ y => ((Enum.equiv y.1 : ℕ), 0, 0, y.2.2.2.1, y.2.2.1.1),
    tXE hT, trmIdxX hT, fun _ _ => .inr (.inl (.inr 0)), fun _ u => trmLW K₁ q Kh r β u,
    ((trmOpsX K₁ q Kh r β d₀ ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8))
      26).map (EOp.map poolInl)).map (EOp.map poolInl), ⟨Sum.inr, Sum.inr_injective⟩,
    isUnitary_termCX P _ _ 26, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl,
    le_of_eq (by rw [Fintype.card_sum, Fintype.card_sum]), ?_,
    ⟨_, refRel_liftQ _ (fun w hw => wiresC_prefX hw) _, ?_, ?_⟩, ?_, ?_⟩
  · exact WCirc.tagsIn_mono (fun t ht => by rcases ht with rfl | rfl <;> simp)
      (termCX_tagsIn P _ _ 26)
  · rw [queries_termCX]
  · intro t y _
    beta_reduce
    have hx : (Enum.equiv y.1 : ℕ) < d₀ + L := (Enum.equiv y.1).2
    exact ⟨by omega, by positivity, by positivity⟩
  · intro rt t y ht0
    obtain ⟨j, k⟩ := t
    have hj : j = 0 := Fin.ext (by simpa using ht0)
    subst hj
    simp only [OW.wordW, Fin.val_zero, ite_true]
    exact termWordRX_site P F hcw hd0 rt k y
  · intro U hU rt hrt
    have h := termCX_boundR (L := L) P hd1 hd hU hKT (fun j => (hrt j).1) hν (fun j => (hrt j).2) ht
    rw [tPortMX, basisEmb_compress] at h
    exact h
  · intro y l g hl1 hl0
    omega
  · intro t y u _
    exact trmLW_spec hT y u
  · refine ⟨tErrX (tUnErrX r d₀) 26, le_of_eq ?_,
      WImpl.extPool ((Sum.inl 0, tw₀X (IvC.fw₀ r)) : TRX K₁ q Kh r β d₀ L)
        (WImpl.extPool ((Sum.inl 0, tw₀X (IvC.fw₀ r)) : TRX K₁ q Kh r β d₀ L)
          (xtrm_wimpl hT hKh hq (le_pow_tLX (by omega) (by omega)) _ _ 26))⟩
    rw [tErrX_eq, tUnErrX_eq r d₀ hd1]
    norm_num
  · rw [EOps.gates_map, EOps.gates_map]
    exact (gates_trmOpsX_le d₀ _ _ 26).trans (le_of_eq (by ring))
  · rw [EOps.gates_map, EOps.gates_map]
    exact (gates_trmOpsX_le d₀ _ _ 26).trans (le_of_eq (by ring))
  · refine ⟨tErrX (tUnErrX r d₀) 26, le_of_eq ?_,
      RefTwice.VImpl.of_wimpl (RefTwice.idealV_mem r L _ _) (RefTwice.idealV_localOn r L _ _)
        (WImpl.extPool ((Sum.inl 0, tw₀X (IvC.fw₀ r)) : TRX K₁ q Kh r β d₀ L)
          (WImpl.extPool ((Sum.inl 0, tw₀X (IvC.fw₀ r)) : TRX K₁ q Kh r β d₀ L)
            (xtrm_wimpl hT hKh hq (le_pow_tLX (by omega) (by omega)) _ _ 26)))
        (RefTwice.opOff_liftQ _)⟩
    rw [tErrX_eq, tUnErrX_eq r d₀ hd1]
    norm_num
  · -- the clean code of the data port `0` is zero
    intro a ha
    funext w
    rcases w with j | w
    · show natBits K₁ (Enum.equiv (Sum.inl a : Fin d₀ ⊕ Fin L)) j = 0
      rw [show (Enum.equiv (Sum.inl a : Fin d₀ ⊕ Fin L) : ℕ) = 0 from ha, natBits_zero_word]; rfl
    · show (twXE hT).enc (tw₀X (IvC.fw₀ r)) w = 0
      rw [twXE_zero]; rfl
  · intro l l' g g' h1 h2
    omega

end Zero

section Succ

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

/-- **One stage of Appendix H.2 in elementary gates**: from a level-`i` specification with error
`α` and implementation error `ε`, the stage with local reflections gives level `i + 1` with the
error of `levelSpecX_succ` and implementation error `24 εg + ε`, `εg = 2·e_*·8·2^{-r}` (the
grid transforms); the degree register on `K₁` wires. -/
theorem levelSpecXEV_succ (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh)
    (hcw : (IvB.famXW q Kh r β hKh).cw = F.cw)
    {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] [CharP 𝔽 2]
    {i : ℕ} {α η ε : ℝ}
    {good : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) ℂ → Bin.EvalTree L nR d₀ s i → Prop}
    {wR wP gC gO : ℕ}
    (h : LevelSpecXEV J L nR K₁ q Kh r β F d₀ hd0 s RR i (dimR d₀ s i) α good ε wR wP gC gO)
    (hi : i + 1 ≤ J)
    {K : Code 𝔽 (s (i + 1)) nR} (hK : K.Valid) (hL1 : 1 ≤ L) (hη : 0 < η)
    (hKC : 2 * (L + 1) * dimR d₀ s i ≤ 2 ^ K₁) (hKR : dimR d₀ s i + s (i + 1) + L ≤ 2 ^ K₁)
    (hα : 0 ≤ α) (hvR : ∀ t, (RR (s (i + 1)) (dimR d₀ s i) t).Valid (2 ^ q) (2 ^ β))
    (haR : ∀ t, ∑ y, ‖recAmp (2 ^ q) (2 ^ β) (RR (s (i + 1)) (dimR d₀ s i) t) y -
      Bin.rowState (s := s (i + 1)) K t y‖ ^ 2 ≤ (η / 8) ^ 2)
    (hLK : L + 1 ≤ 2 ^ K₁) :
    LevelSpecXEV J L nR K₁ q Kh r β F d₀ hd0 s RR (i + 1) (dimR d₀ s (i + 1))
      (α + 16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * ((IvB.famXW q Kh r β hKh).εU +
        (IvB.famXW q Kh r β hKh).εΦ))))
      (fun U o => Bin.StageGood (2 ^ q) (2 ^ β) η K U o.1 ∧
        ∀ z, good (feedback (stageMat U o.1.perm) (binPhase K.coord K.α z)) (o.2 z))
      (24 * (2 * (estar L * (8 * (1 / 2 ^ r)))) + ε)
      (Fintype.card (EWX K₁ q Kh r β L nR K₁) + wR) wP (stGX K₁ q Kh r β L nR K₁ + gC)
      (stGOX K₁ q Kh r β L nR K₁ + gO) := by
  obtain ⟨R, RW, WR, WP, iR, jR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀, c, wd, hist, loc, E, ci,
    hw, lw, eCh, ιS, hcU, hcT, hcq, hrg, hW, hcb, hhw, hlw, ⟨ε', hε', hce⟩, hwR, hwP, hgC,
    ⟨eo, hRO, hgO, εV, hεV, hVI⟩, hz, hinj⟩ := h
  set P := IvB.famXW q Kh r β hKh with hP
  have hd1 : 1 ≤ dimR d₀ s i := dimR_pos s hd0 i
  have : NeZero (dimR d₀ s i) := ⟨by omega⟩
  set a₀ : Fin (dimR d₀ s i) := 0 with ha₀
  have ha₀0 : (Enum.equiv a₀ : ℕ) = 0 := rfl
  set tg : Fin 8 → Fin (J + 1) × Fin 8 := tgAt J i with htgdef
  have htg : Function.Injective tg := tgAt_injective J i
  have htg1 : ∀ k, ((tg k).1 : ℕ) = i + 1 := fun k => tgAt_fst hi k
  have hst : StOK (ppW K₁ q Kh r β) L (s (i + 1)) K₁ (Fin (dimR d₀ s i)) :=
    ⟨hLK, le_rfl, by show dimR d₀ s i + s (i + 1) + L ≤ _; exact hKR,
      by show (L + 1) * dimR d₀ s i * 2 ≤ _; nlinarith, by show 0 < dimR d₀ s i; omega⟩
  set rwS : (((BGrid L nR × (Fin (L + 1) × Fin (dimR d₀ s i))) × WcTX K₁ (CoefW.KW q Kh r β)
      (2 ^ q) (IvC.FW r)) × (ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r) × Bool)) × R :=
    (((Bin.tgt₀ a₀, wc₀X P.f₀), (scr₀X P.f₀, false)), childPort idxEq rw₀ a₀) with hrwS
  refine ⟨SRX K₁ q Kh r β L nR (s (i + 1)) (Fin (dimR d₀ s i)) R,
    (((BGrid L nR × (Fin (L + 1) × Fin (dimR d₀ s i))) × WcTX K₁ (CoefW.KW q Kh r β) (2 ^ q)
      (IvC.FW r)) × (ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r) × Bool)) × R,
    EWX K₁ q Kh r β L nR K₁ ⊕ WR, WP,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    idxS L nR (s (i + 1)) K₁ q Kh r β (dimR d₀ s i) R, rwS,
    stageCL (nR := nR) (s := s (i + 1)) P (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq c,
    fun o => stageWordRX P tg a₀ o.1.colIn o.1.colOut (RR (s (i + 1)) (dimR d₀ s i)) o.1.perm
      (fun z => wd (o.2 z)),
    fun y l => if l = i + 1 then y.1.2.1.1.1 else hist y.2 l,
    fun t y => if (t.1 : ℕ) = i + 1 then
      ((Enum.equiv y.1.1 : ℕ), (y.1.2.1.1.2.1 : ℕ), (y.1.2.1.1.2.2 : ℕ), offS t.2 y, labS t.2 y)
      else loc t y.2,
    encPr (encXE (nR := nR) hst) E, stIdxE hst E,
    fun l g => if l = i + 1 then .inl (.inr (.inl (.inl (.inl g)))) else .inr (hw l g),
    fun t u => if (t.1 : ℕ) = i + 1 then stLW t.2 u else (lw t u).map Sum.inr,
    stOpsX K₁ q Kh r β L nR K₁ (s (i + 1)) (Fin (dimR d₀ s i)) WR WP ιS (RefP.abR r (estar L)) tg
      ci eCh, ιS,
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
  · refine ⟨⟨stErrX (2 * (estar L * (8 * (1 / 2 ^ r)))) ε', ?_, ?_⟩, ?_, ?_, ?_,
      ⟨stOpsXO K₁ q Kh r β L nR K₁ (s (i + 1)) (Fin (dimR d₀ s i)) WR WP ιS tg ci eo, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [stErrX_eq]; linarith
    · have : Nonempty R := ⟨idxEq.symm (Sum.inl a₀, rw₀)⟩
      rw [codeCol_eq ha₀0, codeRow_eq ha₀0]
      exact xst_wimpl hst E hKh hq (RefP.abR_ok r (estar L)) tg ci a₀ ha₀0 hce ιS
    · rw [Fintype.card_sum]; omega
    · exact hwP
    · exact (gates_stOpsX_le K₁ q Kh r β L nR K₁ (s (i + 1)) (Fin (dimR d₀ s i)) WR WP ιS hL1
        (RefP.abR r (estar L)) tg ci eCh).trans (Nat.add_le_add_left hgC _)
    · exact xst_refRel ιS (RefP.abR r (estar L)) tg ci hRO
    · exact (gates_stOpsXO_le K₁ q Kh r β L nR K₁ (s (i + 1)) (Fin (dimR d₀ s i)) WR WP ιS hL1
        tg ci eo).trans (Nat.add_le_add_left hgO _)
    · have : Nonempty R := ⟨idxEq.symm (Sum.inl a₀, rw₀)⟩
      refine ⟨stErrX 0 εV, by rw [stErrX_eq]; linarith, ?_⟩
      rw [codeCol_eq ha₀0, codeRow_eq ha₀0]
      exact xst_vimpl hst E hKh hq tg ci a₀ ha₀0 hVI ιS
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

section Chain

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

/-- **Weakening the errors and the counts** of an elementary level specification. -/
theorem LevelSpecXEV.mono {i d : ℕ} {α α' ε ε' : ℝ} {wR wR' wP wP' gC gC' gO gO' : ℕ}
    {good : Matrix (Fin d) (Fin d) ℂ → Bin.EvalTree L nR d₀ s i → Prop}
    (h : LevelSpecXEV J L nR K₁ q Kh r β F d₀ hd0 s RR i d α good ε wR wP gC gO) (hα : α ≤ α')
    (hε : ε ≤ ε') (hwR : wR ≤ wR') (hwP : wP ≤ wP') (hgC : gC ≤ gC') (hgO : gO ≤ gO') :
    LevelSpecXEV J L nR K₁ q Kh r β F d₀ hd0 s RR i d α' good ε' wR' wP' gC' gO' := by
  obtain ⟨R, RW, WR, WP, iR, jR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀, c, wd, hist, loc, E, ci,
    hw, lw, e, ιS, h1, h2, h3, h0, h4, h5, h6, h7, ⟨ε₀, hε₀, he⟩, h8, h9, h10, ⟨eo, hR, hO, hV⟩,
    h11, h12⟩ := h
  exact ⟨R, RW, WR, WP, iR, jR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀, c, wd, hist, loc, E, ci,
    hw, lw, e, ιS, h1, h2, h3, h0, h4, fun U hU o ho => (h5 U hU o ho).trans hα, h6, h7,
    ⟨ε₀, hε₀.trans hε, he⟩, h8.trans hwR, h9.trans hwP, h10.trans hgC, ⟨eo, hR, hO.trans hgO, hV⟩,
    h11, h12⟩

/-- **The induction over the stages in elementary gates**: along dimensions
`d_{i+1} = d_i + s_{i+1}` with `1 ≤ d_0 < 256`, every level `i ≤ J` satisfies `LevelSpecXEV` with
the logical error of `levelSpecX_chain` and the implementation error
`53 d₀·8·2^{-r} + i·24·2 e_*·8·2^{-r}`, for the coefficients `RefP.abR` of the grid
transforms. -/
theorem levelSpecXEV_chain (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh)
    (hcw : (IvB.famXW q Kh r β hKh).cw = F.cw)
    {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] [CharP 𝔽 2]
    (hd0' : d₀ < 256) {Nmax : ℕ} (hDmax : ∀ i ≤ J, dimR d₀ s i ≤ Nmax)
    (Kf : (s : ℕ) → Code 𝔽 s nR) (hKf : ∀ i, i + 1 ≤ J → (Kf (s (i + 1))).Valid) (hL1 : 1 ≤ L)
    {η ν : ℝ} (hη : 0 < η) (hν : 0 ≤ ν) (hK : 2 * (L + 1) * Nmax ≤ 2 ^ K₁)
    (hK' : Nmax + L ≤ 2 ^ K₁)
    (hRR : ∀ i, i + 1 ≤ J → ∀ t, (RR (s (i + 1)) (dimR d₀ s i) t).Valid (2 ^ q) (2 ^ β) ∧
      ∑ y, ‖recAmp (2 ^ q) (2 ^ β) (RR (s (i + 1)) (dimR d₀ s i) t) y -
        Bin.rowState (s := s (i + 1)) (Kf (s (i + 1))) t y‖ ^ 2 ≤ (η / 8) ^ 2) :
    ∀ i ≤ J, LevelSpecXEV J L nR K₁ q Kh r β F d₀ hd0 s RR i (dimR d₀ s i)
      (ampLip 26 * (ν + ((IvB.famXW q Kh r β hKh).εU + (IvB.famXW q Kh r β hKh).εΦ)) +
        i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * ((IvB.famXW q Kh r β hKh).εU +
          (IvB.famXW q Kh r β hKh).εΦ)))))
      (Bin.Good (2 ^ q) (2 ^ β) η ν Kf d₀ s i)
      (53 * (d₀ * (8 * (1 / 2 ^ r))) + i * (24 * (2 * (estar L * (8 * (1 / 2 ^ r))))))
      (wRX K₁ q Kh r β L nR i) (wPX K₁ q Kh r β L nR i) (gCX K₁ q Kh r β L nR d₀ i)
      (gOX K₁ q Kh r β L nR d₀ i) := by
  have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
  have hε : 0 ≤ (IvB.famXW q Kh r β hKh).εU + (IvB.famXW q Kh r β hKh).εΦ :=
    add_nonneg (IvB.famXW q Kh r β hKh).εU_nonneg (IvB.famXW q Kh r β hKh).εΦ_nonneg
  intro i
  induction i with
  | zero =>
    intro _
    have h0 := hDmax 0 (Nat.zero_le _)
    simp only [dimR] at h0
    have hKT : 2 * d₀ ≤ 2 ^ K₁ :=
      calc 2 * d₀ ≤ 2 * (L + 1) * Nmax := by nlinarith
        _ ≤ 2 ^ K₁ := hK
    exact (levelSpecXEV_zero (J := J) (L := L) (nR := nR) (F := F) (d₀ := d₀) (hd0 := hd0)
      (s := s) (RR := RR) hKh hq hcw hd0 hd0' hν hKT (le_trans (by omega) hK')).mono
      (by simp) (by simp) (by simp [wRX]) (by simp [wPX]) (by simp [gCX]) (by simp [gOX])
  | succ i ih =>
    intro hi
    have hDi := hDmax i (by omega)
    have hDi1 := hDmax (i + 1) hi
    simp only [dimR] at hDi1
    have hNmax : 1 ≤ Nmax := le_trans (dimR_pos s hd0 i) hDi
    have hα : 0 ≤ ampLip 26 * (ν + ((IvB.famXW q Kh r β hKh).εU + (IvB.famXW q Kh r β hKh).εΦ)) +
        i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * ((IvB.famXW q Kh r β hKh).εU +
          (IvB.famXW q Kh r β hKh).εΦ)))) := by positivity
    have h := levelSpecXEV_succ (F := F) hKh hq hcw (ih (by omega)) hi (hKf i hi) hL1 hη
      (by calc 2 * (L + 1) * dimR d₀ s i ≤ 2 * (L + 1) * Nmax := Nat.mul_le_mul_left _ hDi
              _ ≤ 2 ^ K₁ := hK)
      (by omega) hα (fun t => (hRR i hi t).1) (fun t => (hRR i hi t).2)
      (by calc L + 1 ≤ 2 * (L + 1) * Nmax := by nlinarith
            _ ≤ 2 ^ K₁ := hK)
    refine h.mono (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_)
      (le_of_eq ?_)
    · push_cast
      ring
    · push_cast
      ring
    · unfold wRX
      ring
    · unfold wPX
      ring
    · unfold gCX
      ring
    · unfold gOX
      ring

end Chain

section Top

variable (n p r : ℕ)

/-- **The circuit of Appendix H.2 at the parameters of Theorem A.1 in elementary gates**: at the
top level `J`, the logical error of `levelSpecX_top`, the implementation error
`53 d₀·8·2^{-r} + J·24·2 e_*·8·2^{-r}` and the counts `wRX`, `wPX`, `gCX` of level `J`. -/
theorem levelSpecXEV_top :
    LevelSpecXEV (Prm.J n) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r
      (Prm.D n p + 3) (OW.famW n p r) (Prm.d₀ n) (Prm.ok n p).hd0 (Prm.s n) (PrmB.RR n p)
      (Prm.J n) (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))
      (ampLip 26 * (Prm.ν n p + 32 * (1 / 2 ^ r)) +
        Prm.J n * (16 * ((1 / 2 : ℝ) ^ (2 * Prm.L n p) + (Prm.η n p + 8 * (32 * (1 / 2 ^ r))))))
      (Bin.Good (Prm.Q n p) (Prm.B n p) (Prm.η n p) (Prm.ν n p) (PrmB.Kf n) (Prm.d₀ n) (Prm.s n)
        (Prm.J n))
      (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
        Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r))))))
      (wRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.J n))
      (wPX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.J n))
      (gCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.d₀ n) (Prm.J n))
      (gOX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.d₀ n) (Prm.J n)) := by
  have h := Prm.ok n p
  have hqK : Prm.qQ n p < 2 ^ Prm.Kh n p := by
    unfold Prm.Kh
    have := Nat.le_pow_clog (show 1 < 2 by norm_num) (Prm.qQ n p + 1)
    omega
  have hν : 0 ≤ Prm.ν n p := by
    show 0 ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith [h.hδ, h.hτ₀]
  have hc := levelSpecXEV_chain (J := Prm.J n) (L := Prm.L n p) (nR := fieldDeg n)
    (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := r) (β := Prm.D n p + 3)
    (F := OW.famW n p r) (d₀ := Prm.d₀ n) (hd0 := h.hd0) (s := Prm.s n) (RR := PrmB.RR n p)
    (Prm.hKh n p) hqK (famXP_cw n p r) (𝔽 := Fld n) h.hd0' (Nmax := 2 ^ n) h.hDmax
    (PrmB.Kf n) (fun i hi => PrmB.Kf_valid n hi) h.hL1 h.hη hν h.hK h.hK'
    (fun i hi t => PrmB.RR_good n p hi t) (Prm.J n) le_rfl
  have he : (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.hKh n p)).εU +
      (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.hKh n p)).εΦ =
        32 * (1 / 2 ^ r) := famXP_err n p r
  rw [he] at hc
  exact hc

end Top

section Old

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

/-- **The specification with distinct history wires follows** from the specification on the ideal
reference. -/
theorem LevelSpecXEV.toI {i d : ℕ} {α ε : ℝ} {wR wP gC gO : ℕ}
    {good : Matrix (Fin d) (Fin d) ℂ → Bin.EvalTree L nR d₀ s i → Prop}
    (h : LevelSpecXEV J L nR K₁ q Kh r β F d₀ hd0 s RR i d α good ε wR wP gC gO) :
    LevelSpecXEI J L nR K₁ q Kh r β F d₀ hd0 s RR i d α good ε wR wP gC gO := by
  obtain ⟨R, RW, WR, WP, iR, jR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀, c, wd, hist, loc, E, ci,
    hw, lw, e, ιS, h1, h2, h3, h0, h4, h5, h6, h7, h7', h8, h9, h10, ⟨eo, hR, hO, -⟩,
    h11, h12⟩ := h
  exact ⟨R, RW, WR, WP, iR, jR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀, c, wd, hist, loc, E, ci,
    hw, lw, e, ιS, h1, h2, h3, h0, h4, h5, h6, h7, h7', h8, h9, h10, ⟨eo, hR, hO⟩, h11, h12⟩

end Old

end RS

end Refined

end LinearQuerySynthesis
