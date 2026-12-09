/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.LevelE
import LinearQuerySynthesis.Elem.MNum
import LinearQuerySynthesis.Evaluator

/-!
# The elementary levels for any evaluator

`LevelSpecE` bounds the flagged level circuits for the words of exact arithmetic on a supplied
matrix. The executable oracle computes its words from a **rounded** evaluator output, which may
choose other rows; the records only meet the tolerances `Good` of `Evaluator.lean`. Here the
elementary recursion is generalised to **every evaluator output meeting the tolerances**, as
`LevelSpecG` does for the matrix-level circuits, and the words of the flagged circuits are tied
to the words of the executable oracle.

* **`LevelSpecEG`**: one flagged level circuit `c` (the same for every output) with words `wd o`
  built from an evaluator output `o`, whose compressed block is within `α` of `U` for every unitary
  `U` and every output good for `U`; an encoding `NE` of its register on wires `WR` with the index
  on known wires and the clean port encoded as zeros; an elementary word circuit on `WR ⊕ WP`
  implementing `c` within `ε` (for every word assignment); and **the word invariant**: the word of
  `c` at a register value `y` is the complete word `gWord` of the matrix-level word `W o t r` at
  the number `r = ∑_w c_w (NE.enc y)_w`, a linear function of the wires, with `r < c_R`.
* `fgT_words`, `fgS_words`: the flagged words of the exact-angle family are the complete words of
  the matrix-level words at the register without flags and gate fields (`wordF₁_prepFamE`,
  `wordF₂_prepFamE`, `gRec_zero`).
* `ChildIdx.reindex`, `enum_sumCongr_finSum`: the index of a stage as `Fin (d + s)`.
* **`levelSpecEG_zero`**: the terminal (`termCF_boundR`), error `L_{26} ν` for terminal records
  within `ν`, with the words `termWordN` of the oracle.
* **`levelSpecEG_succ`**: one stage (`stageCF_boundR` with the executable row records
  `Exec.rowRecsQ`), adding `16(4^{-L} + η)`, with the words `stageWordN` of the oracle.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-- **The statement for one elementary level with any evaluator.** -/
def LevelSpecEG (J L : ℕ) (pp : PPar) (i d : ℕ) (α : ℝ) (Tr : Type)
    (good : Matrix (Fin d) (Fin d) ℂ → Tr → Prop) (cR : ℕ)
    (WM : Tr → Fin (J + 1) × Fin 8 → ℕ → Fin (pp.K₁ + pp.K₂) → ZMod 2) (ε : ℝ)
    (nR nP g : ℕ) : Prop :=
  ∃ (R RW WR WP : Type) (_ : Fintype R) (_ : DecidableEq R) (_ : Nonempty R) (_ : Fintype RW)
    (_ : DecidableEq RW) (_ : Fintype WR) (_ : DecidableEq WR) (_ : Fintype WP)
    (_ : DecidableEq WP) (idxEq : R ≃ (Fin d ⊕ Fin L) × RW) (rw₀ : RW) (a₀ : Fin d)
    (c : WCirc (Fin (J + 1) × Fin 8) (pp.K₁ + pp.KW) R)
    (wd : Tr → Fin (J + 1) × Fin 8 → R → Fin (pp.K₁ + pp.KW) → ZMod 2)
    (NE : NumEnc R WR) (_ : ChildIdx NE idxEq pp.K₁) (cX : WR → ℕ)
    (e : List (EOp (Fin (J + 1) × Fin 8) (pp.K₁ + pp.KW) (WR ⊕ WP))),
    c.IsUnitary ∧ c.TagsIn (fun t => t.1.val ≤ i) ∧ c.queries = 26 * i + 106 ∧
      (∀ y, wNum cX (NE.E.enc y) < cR) ∧
      (∀ o t y, wd o t y =
        gWord pp.K₁ pp.K₂ pp.Qn pp.Bn pp.Kh pp.b (WM o t (wNum cX (NE.E.enc y)))) ∧
      (∀ U ∈ unitaryGroup (Fin d) ℂ, ∀ o : Tr, good U o →
        ‖(Matrix.of fun a a' => c.evalW (wd o) (idxEq.symm (Sum.inl a, rw₀))
          (idxEq.symm (Sum.inl a', rw₀))) - U‖ ≤ α) ∧
      (a₀ : ℕ) = 0 ∧ NE.E.enc (childPort idxEq rw₀ a₀) = 0 ∧
      WImpl (NE.addClean WP).E e c ε ∧
      Fintype.card WR ≤ nR ∧ Fintype.card WP ≤ nP ∧ EOps.gates e ≤ g

theorem LevelSpecEG.mono {J L : ℕ} {pp : PPar} {i d : ℕ} {α α' : ℝ} {Tr : Type}
    {good : Matrix (Fin d) (Fin d) ℂ → Tr → Prop} {cR : ℕ}
    {WM : Tr → Fin (J + 1) × Fin 8 → ℕ → Fin (pp.K₁ + pp.K₂) → ZMod 2} {ε : ℝ}
    {nR nP g nR' nP' g' : ℕ} (h : LevelSpecEG J L pp i d α Tr good cR WM ε nR nP g)
    (hα : α ≤ α') (hR : nR ≤ nR') (hP : nP ≤ nP') (hg : g ≤ g') :
    LevelSpecEG J L pp i d α' Tr good cR WM ε nR' nP' g' := by
  obtain ⟨R, RW, WR, WP, iR, jR, nR, iRW, jRW, iWR, jWR, iWP, jWP, idxEq, rw₀, a₀, c, wd, NE, ci,
    cX, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨R, RW, WR, WP, iR, jR, nR, iRW, jRW, iWR, jWR, iWP, jWP, idxEq, rw₀, a₀, c, wd, NE, ci,
    cX, e, h1, h2, h3, h4, h5, fun U hU o ho => (h6 U hU o ho).trans hα, h7, h8, h9,
    h10.trans hR, h11.trans hP, h12.trans hg⟩

/-! ### The flagged words are the complete matrix-level words -/

section Words

variable {pp : PPar} (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
  {T : Type*} [DecidableEq T]

/-- **The terminal words**: the flagged words at `y` are the complete words of `termWordR` at the
register without flags and gate fields. -/
theorem fgT_words {d L : ℕ} [NeZero d] (rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)) (t₁ t₂ t : T)
    (y : TRg pp d L) :
    termWordRF (pp.famE hp hKh hb) rt t₁ t₂ t y =
      gWord pp.K₁ pp.K₂ pp.Qn pp.Bn pp.Kh pp.b (termWordR pp.Bn rt t₁ t₂ t (fgT y)) := by
  unfold termWordRF termWordR
  split_ifs
  · exact wordF₁_prepFamE pp.q pp.K₂ pp.Kh pp.b pp.Bn hp.hrec hKh hb _ _ _ _
  · exact wordF₂_prepFamE pp.q pp.K₂ pp.Kh pp.b pp.Bn hp.hrec hKh hb _ _ _
  · exact gWord_zero.symm

theorem gWord_perm (a : Fin pp.K₁ → ZMod 2) :
    (Fin.append a 0 : Fin (pp.K₁ + pp.KW) → ZMod 2) =
      gWord pp.K₁ pp.K₂ pp.Qn pp.Bn pp.Kh pp.b (Fin.append a 0) := by
  rw [gWord_append, gRec_zero]

/-- **The stage words**: the flagged words at `y` are the complete words of `stageWordR` at the
encoder registers without flags and gate fields, when the child's words are. -/
theorem fgS_words {k L s : ℕ} {κ CW : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ]
    (tg : Fin 8 → T) (a₀ : κ)
    (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → Grid (2 ^ k) L → Recs ((Fin (L + 1) × κ) ⊕ Unit))
    (rr : Grid (2 ^ k) L × (Fin (L + 1) × κ) → Recs (TgR L s κ)) (π : Equiv.Perm (κ ⊕ Fin s))
    (GchF : Grid (2 ^ k) L → T → CW → Fin (pp.K₁ + pp.KW) → ZMod 2)
    (GchM : Grid (2 ^ k) L → T → Unit → Fin (pp.K₁ + pp.K₂) → ZMod 2)
    (y : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn κ CW)
    (hch : ∀ z t, GchF z t y.2 = gWord pp.K₁ pp.K₂ pp.Qn pp.Bn pp.Kh pp.b (GchM z t ()))
    (t : T) :
    stageWordRF (pp.famE hp hKh hb) tg a₀ rcIn rcOut rr π GchF t y =
      gWord pp.K₁ pp.K₂ pp.Qn pp.Bn pp.Kh pp.b
        (stageWordR (Q := pp.Qn) pp.Bn tg a₀ rcIn rcOut rr π GchM t (fgE y.1, ())) := by
  unfold stageWordRF stageWordR
  split_ifs
  · exact wordF₁_prepFamE pp.q pp.K₂ pp.Kh pp.b pp.Bn hp.hrec hKh hb _ _ _ _
  · exact wordF₂_prepFamE pp.q pp.K₂ pp.Kh pp.b pp.Bn hp.hrec hKh hb _ _ _
  · exact wordF₁_prepFamE pp.q pp.K₂ pp.Kh pp.b pp.Bn hp.hrec hKh hb _ _ _ _
  · exact wordF₂_prepFamE pp.q pp.K₂ pp.Kh pp.b pp.Bn hp.hrec hKh hb _ _ _
  · exact wordF₁_prepFamE pp.q pp.K₂ pp.Kh pp.b pp.Bn hp.hrec hKh hb _ _ _ _
  · exact wordF₂_prepFamE pp.q pp.K₂ pp.Kh pp.b pp.Bn hp.hrec hKh hb _ _ _
  · exact gWord_perm _
  · exact gWord_perm _
  · exact hch _ _

end Words

/-! ### The index of a stage as `Fin (d + s)` -/

section Reindex

/-- **Reindexing a child's index** along an equivalence that preserves the enumeration. -/
def ChildIdx.reindex {CW Wch : Type*} [Fintype Wch] {NCh : NumEnc CW Wch} {κ κ' CWr : Type*}
    [Enum κ] [Enum κ'] {L : ℕ} {idxEq : CW ≃ (κ ⊕ Fin L) × CWr} {K : ℕ}
    (ci : ChildIdx NCh idxEq K) (σ : κ ≃ κ')
    (hσ : ∀ x : κ ⊕ Fin L, (Enum.equiv (Equiv.sumCongr σ (Equiv.refl (Fin L)) x) : ℕ) =
      (Enum.equiv x : ℕ)) :
    ChildIdx NCh (idxEq.trans (Equiv.prodCongr (Equiv.sumCongr σ (Equiv.refl (Fin L)))
      (Equiv.refl CWr))) K where
  ι := ci.ι
  idx c j := by
    rw [ci.idx c j]
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map]
    rw [hσ]
  rest c c' h w hw := ci.rest c c' (by simpa using h) w hw

theorem enum_sumCongr_finSum {d s L : ℕ} (x : (Fin d ⊕ Fin s) ⊕ Fin L) :
    (Enum.equiv (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin L)) x) : ℕ) =
      (Enum.equiv x : ℕ) := by
  rcases x with (a | b) | l <;> rfl

end Reindex

/-! ### The terminal level -/

section Zero

variable {J L : ℕ}

/-- **The terminal level in elementary gates for any evaluator**: the terminal of
`levelSpecE_zero` with the words of the terminal records; error `L_{26} ν` for records within `ν`;
its words are the complete words of `termWordN`. -/
theorem levelSpecEG_zero (pp : PPar) (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    (hK : 0 < pp.K₁) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) {d : ℕ} (hd1 : 1 ≤ d) (hd : d < 256) {ν : ℝ} (hν : 0 ≤ ν)
    (hKT : 2 * d ≤ 2 ^ pp.K₁) (hdL : d + L ≤ 2 ^ pp.K₁) :
    LevelSpecEG J L pp 0 d (ampLip 26 * ν) (TermOut L d) (TermGood (L := L) pp.Qn pp.Bn ν d)
      (Enum.card (TReg d L pp.K₁ pp.K₂ pp.Qn))
      (haveI : NeZero d := ⟨by omega⟩
       termWordN d L pp.K₁ pp.K₂ pp.Qn pp.Bn ((0 : Fin (J + 1)), (0 : Fin 8))
        ((0 : Fin (J + 1)), (1 : Fin 8)))
      (tErr (tUnErr pp d η) 26) (Fintype.card (TWr pp)) (Fintype.card (TPool pp))
      (trmB pp d Lw 26) := by
  have : NeZero d := ⟨by omega⟩
  have h : TOK pp d L := ⟨hKT, hdL⟩
  have ht : ((0 : Fin (J + 1)), (0 : Fin 8)) ≠ ((0 : Fin (J + 1)), (1 : Fin 8)) := by
    simp [Prod.ext_iff]
  obtain ⟨cX, hcX⟩ := trm_linNum h
  refine ⟨TRg pp d L, TWF d pp.K₁ pp.KW pp.Qn, TWr pp, TPool pp, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Equiv.refl _, tw₀F, 0,
    termCF (pp.famE hp hKh hb) ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)) 26,
    fun rt => termWordRF (pp.famE hp hKh hb) rt ((0 : Fin (J + 1)), (0 : Fin 8))
      ((0 : Fin (J + 1)), (1 : Fin 8)), tNE h, trmIdx h, cX,
    trmOps pp d L wd hK ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)) 26,
    isUnitary_termCF _ _ _ 26, ?_, ?_, fun y => ?_, fun rt t y => ?_, ?_, rfl, trm_port_zero h,
    trm_wimpl h hK hp hKh hb hwd _ _ 26, le_rfl, le_rfl, gates_trmOps_le pp d L hK hwL _ _ 26⟩
  · exact WCirc.tagsIn_mono (fun t ht => by rcases ht with rfl | rfl <;> simp)
      (termCF_tagsIn _ _ _ 26)
  · rw [queries_termCF]
  · rw [← hcX y]; exact (Enum.equiv (fgT y)).2
  · beta_reduce
    rw [← hcX y, fgT_words hp hKh hb]
    unfold termWordN
    rw [dite_eq_left (Enum.equiv (fgT y)).2]
    simp only [Fin.eta, Equiv.symm_apply_apply]
  · intro U hU rt hrt
    have hb' := termCF_boundR (L := L) (pp.famE hp hKh hb) hd1 hd hU hKT (fun j => (hrt j).1) hν
      (fun j => (hrt j).2) ht
    rw [tPortMF, basisEmb_compress] at hb'
    exact hb'

end Zero

/-! ### One stage -/

section Succ

variable {J L : ℕ}

/-- **One stage in elementary gates for any evaluator** (Appendices D and E): the stage of
`levelSpecE_succ` with the words of a stage output and the executable row records; error
`α + 16(4^{-L} + η)` for every output meeting the stage tolerances whose children are good; its
words are the complete words of `stageWordN`. -/
theorem levelSpecEG_succ (pp : PPar) (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    {wd : ℝ → List OG} {ηr : ℝ} (hwd : WordsOK wd ηr) {Lw : ℕ} (hwL : ∀ β, (wd β).length ≤ Lw)
    {P k mb : ℕ} {i d s : ℕ} {α η : ℝ} {Tr : Type} {good : Matrix (Fin d) (Fin d) ℂ → Tr → Prop}
    {cR : ℕ} {WM : Tr → Fin (J + 1) × Fin 8 → ℕ → Fin (pp.K₁ + pp.K₂) → ZMod 2} {ε : ℝ}
    {nR nP g : ℕ} (h : LevelSpecEG J L pp i d α Tr good cR WM ε nR nP g) (hi : i + 1 ≤ J)
    (hd1 : 1 ≤ d) (hP : P.Prime) (hsP : s < P) (hLP : L < P) (hM : L * (P - 1) < 2 ^ k)
    (hL1 : 1 ≤ L) (hLM : 2 * L < 2 ^ k) (hη : 0 < η) (hKC : 2 * (L + 1) * d ≤ 2 ^ pp.K₁)
    (hKR : d + s + L ≤ 2 ^ pp.K₁) (hmb : L + 1 ≤ 2 ^ mb) (hmbK : mb ≤ pp.K₁) (hα : 0 ≤ α)
    {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ η / 8) (hQ : 8 * (2 ^ pp.K₁ : ℝ) / δ ^ 2 ≤ pp.Qn) :
    LevelSpecEG J L pp (i + 1) (d + s) (α + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η))
      (StageOut (2 ^ k) L d s × (Grid (2 ^ k) L → Tr))
      (fun U o => StageGood P pp.Qn pp.Bn η U o.1 ∧
        ∀ z, good (feedback (stageMat U o.1.perm) (gridPhase P z)) (o.2 z))
      (Enum.card (EncReg (2 ^ k) L s (Fin d) (WcT pp.K₁ pp.K₂ pp.Qn) (Scr pp.K₁ pp.K₂ pp.Qn)) * cR)
      (haveI : NeZero d := ⟨by omega⟩
       stageWordN P (2 ^ k) L s pp.K₁ pp.K₂ pp.Qn pp.Bn (d := d) (tgAt J i) WM cR)
      (stErr ((L + 1) * qftErr ηr k) (pErrS pp ηr) ε) (cEW pp k L mb + nR)
      (poolB pp k L mb nR + nP) (stGB pp k L mb Lw nR + g) := by
  obtain ⟨R, RW, WR, WP, iR, jR, nRR, iRW, jRW, iWR, jWR, iWP, jWP, idxEq, rw₀, a₀, c, wd', NE, ci,
    cX, e, hcU, hcT, hcq, hnum, hW, hcb, ha₀, hz, hce, hnR, hnP, hg⟩ := h
  have : NeZero d := ⟨by omega⟩
  have ha0 : a₀ = 0 := Fin.ext ha₀
  subst ha0
  have hcR0 : 0 < cR := lt_of_le_of_lt (Nat.zero_le _) (hnum (Classical.arbitrary R))
  have hst : StOK pp L s mb (Fin d) :=
    ⟨hmb, hmbK, by show d + s + L ≤ _; exact hKR,
      by show (L + 1) * d * 2 ≤ _; nlinarith, by show 0 < d; omega⟩
  set tg : Fin 8 → Fin (J + 1) × Fin 8 := tgAt J i with htgdef
  have htg : Function.Injective tg := tgAt_injective J i
  set ef : Fin d ⊕ Fin s ≃ Fin (d + s) := finSumFinEquiv with hef
  set idxS : SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn (Fin d) R ≃ (Fin (d + s) ⊕ Fin L) ×
      ((((Grid (2 ^ k) L × (Fin (L + 1) × Fin d)) × WcTF pp.K₁ pp.KW pp.Qn) ×
        (ScrF pp.K₁ pp.KW pp.Qn × Bool)) × R) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.sumCongr ef (Equiv.refl _))
      (Equiv.refl _)) with hidxS
  set rwS : (((Grid (2 ^ k) L × (Fin (L + 1) × Fin d)) × WcTF pp.K₁ pp.KW pp.Qn) ×
      (ScrF pp.K₁ pp.KW pp.Qn × Bool)) × R :=
    (((tgt₀ (0 : Fin d), wc₀F), (scr₀F, false)), childPort idxEq rw₀ 0) with hrwS
  obtain ⟨cS, hcS⟩ := st_linNum (k := k) hst NE cX cR
  have hS0 : (Enum.equiv (0 : Fin d) : ℕ) = 0 := rfl
  refine ⟨SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn (Fin d) R,
    (((Grid (2 ^ k) L × (Fin (L + 1) × Fin d)) × WcTF pp.K₁ pp.KW pp.Qn) ×
      (ScrF pp.K₁ pp.KW pp.Qn × Bool)) × R, StEW pp k L mb ⊕ WR, StPoolW pp k L mb WR WP,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, idxS, rwS, ef (Sum.inl 0),
    stageCF (M := 2 ^ k) (s := s) (pp.famE hp hKh hb) (codeCol (0 : Fin d)) (codeRow (0 : Fin d)) codePerm tg 0
      idxEq rw₀ c,
    fun o => stageWordRF (pp.famE hp hKh hb) tg (0 : Fin d) o.1.colIn o.1.colOut
      (fun t => Exec.rowRecsQ (s := s) P pp.Qn t) o.1.perm (fun z => wd' (o.2 z)),
    stNE k hst NE, (stIdx hst NE).reindex ef
      (fun x => by rw [hef]; exact enum_sumCongr_finSum x), cS,
    stOps pp k L s mb (Fin d) WR WP wd tg ci e,
    isUnitary_stageCF (pp.famE hp hKh hb) _ _ _ tg 0 idxEq rw₀ hcU, ?_, ?_, fun y => ?_, fun o t y => ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact stageCF_tagsIn (pp.famE hp hKh hb) _ _ _ 0 idxEq rw₀ (fun k => le_of_eq (tgAt_fst hi k))
      (WCirc.tagsIn_mono (fun t ht => by omega) hcT)
  · rw [queries_stageCF, hcq]; ring
  · -- the number is below the count
    rw [← hcS y]
    have h1 := hnum y.2
    have h2 := (Enum.equiv (fgE y.1)).2
    calc wNum cX (NE.E.enc y.2) + cR * (Enum.equiv (fgE y.1) : ℕ)
        < cR + cR * (Enum.equiv (fgE y.1) : ℕ) := by omega
      _ = cR * ((Enum.equiv (fgE y.1) : ℕ) + 1) := by ring
      _ ≤ cR * Enum.card (EncReg (2 ^ k) L s (Fin d) (WcT pp.K₁ pp.K₂ pp.Qn)
            (Scr pp.K₁ pp.K₂ pp.Qn)) := Nat.mul_le_mul_left _ h2
      _ = _ := Nat.mul_comm _ _
  · -- the word invariant
    beta_reduce
    rw [← hcS y]
    have hlt := hnum y.2
    have hdiv : (wNum cX (NE.E.enc y.2) + cR * (Enum.equiv (fgE y.1) : ℕ)) / cR =
        (Enum.equiv (fgE y.1) : ℕ) := by
      rw [Nat.add_mul_div_left _ _ hcR0, Nat.div_eq_of_lt hlt, zero_add]
    have hmod : (wNum cX (NE.E.enc y.2) + cR * (Enum.equiv (fgE y.1) : ℕ)) % cR =
        wNum cX (NE.E.enc y.2) := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [fgS_words hp hKh hb tg (0 : Fin d) _ _ _ _ _
      (fun z t _ => WM (o.2 z) t (wNum cX (NE.E.enc y.2))) y (fun z t => hW _ _ _) t]
    unfold stageWordN
    rw [dite_eq_left (by rw [hdiv]; exact (Enum.equiv (fgE y.1)).2)]
    have e1 : Enum.equiv.symm ⟨(wNum cX (NE.E.enc y.2) + cR * (Enum.equiv (fgE y.1) : ℕ)) / cR,
        by rw [hdiv]; exact (Enum.equiv (fgE y.1)).2⟩ = fgE y.1 := by
      apply Enum.equiv.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext hdiv
    rw [e1, hmod]
  · -- the accuracy
    intro U hU o ho
    obtain ⟨⟨hD, hIn, hOut⟩, hch⟩ := ho
    set π := o.1.perm with hπ
    set Ur : Matrix (Fin d ⊕ Fin s) (Fin d ⊕ Fin s) ℂ := U.submatrix ef ef with hUr
    have hUr' : Ur ∈ unitaryGroup (Fin d ⊕ Fin s) ℂ := WCirc.submatrix_equiv_mem_unitaryGroup hU ef
    have hVs : permMat π⁻¹ * Ur ∈ unitaryGroup (Fin d ⊕ Fin s) ℂ :=
      Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hUr'
    have hKC' : Fintype.card (TgC L (Fin d)) ≤ 2 ^ pp.K₁ := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      calc (L + 1) * d * 2 = 2 * (L + 1) * d := by ring
        _ ≤ 2 ^ pp.K₁ := hKC
    have hKR' : Fintype.card (TgR L s (Fin d)) ≤ 2 ^ pp.K₁ := by
      simp only [Fintype.card_sum, Fintype.card_fin]; exact hKR
    have hchT : c.TagsIn fun t => t ∉ Set.range tg := WCirc.tagsIn_mono (fun t ht => by
      rintro ⟨k, rfl⟩
      simp only [htgdef] at ht
      rw [tgAt_fst hi k] at ht
      omega) hcT
    have hchild : ∀ z : Grid (2 ^ k) L, ‖(Matrix.of fun a a' =>
        c.evalW (wd' (o.2 z)) (childPort idxEq rw₀ a) (childPort idxEq rw₀ a')) -
          feedback (permMat π⁻¹ * Ur) (gridPhase P z)‖ ≤ α := fun z =>
      hcb _ (feedback_mem_unitaryGroup hVs (gridPhase_mem_unitaryGroup P z) hD (by norm_num)) _
        (hch z)
    have hRows := Exec.rowRecsQ_good (P := P) (M := 2 ^ k) (L := L) (s := s) (κ := Fin d)
      (Q := pp.Qn) (B := pp.Bn) hP hsP hLP hM (NeZero.pos _) hδ hδ8 (q_bound hδ hKR' hQ)
    have hb' := stageCF_boundR (P := P) (M := 2 ^ k) (Q := pp.Qn) (B := pp.Bn) (pp.famE hp hKh hb)
      hP hsP hLP hM
      hL1 hLM hVs hD hη hKC' hKR' (fun x z => (hIn x z).1) (fun x z => (hOut x z).1)
      (fun t => (hRows t).1) (fun x z => (hIn x z).2) (fun x z => (hOut x z).2)
      (fun t => (hRows t).2) htg 0 idxEq rw₀ hcU hchT (fun z => wd' (o.2 z)) hα hchild π
    have hπU : permMat π * (permMat π⁻¹ * Ur) = Ur := by
      rw [← Matrix.mul_assoc, permMat_mul, mul_inv_cancel, permMat_one, Matrix.one_mul]
    rw [hπU] at hb'
    refine le_trans (le_of_eq ?_)
      ((norm_submatrix_le _ ef.symm.injective ef.symm.injective).trans hb')
    congr 1
    rw [portInF, withZero_basisEmb, basisEmb_compress]
    ext a a'
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.submatrix_apply, hUr,
      Equiv.apply_symm_apply]
    rfl
  · rfl
  · -- the clean port
    have e1 : childPort idxS rwS (ef (Sum.inl 0)) =
        childPort (Equiv.prodAssoc _ _ _) rwS (Sum.inl (0 : Fin d) : Fin d ⊕ Fin s) := by
      simp [childPort, hidxS]
    rw [e1]
    exact st_port_zero hst NE (0 : Fin d) rw₀ hS0 hz
  · rw [codeCol_eq hS0, codeRow_eq hS0]
    exact st_wimpl hst NE hp hKh hb hwd tg ci 0 rw₀ hS0 hz hce
  · rw [Fintype.card_sum]
    exact Nat.add_le_add_left hnR _
  · rw [Fintype.card_sum]
    exact Nat.add_le_add (card_StPool_le pp k L mb hnR) hnP
  · exact (gates_stOps_le' pp k L s mb (Fin d) WR WP hwL hnR tg ci e).trans
      (Nat.add_le_add_left hg _)

end Succ

end Elem

end LinearQuerySynthesis
