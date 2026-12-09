import LinearQuerySynthesis.Consistency.FlaggedBoundF
import LinearQuerySynthesis.Consistency.FlaggedTermFElem
import LinearQuerySynthesis.Elem.LevelEG

/-! # Theorem J.1 in elementary gates: level induction of the flagged recursion -/


open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF
noncomputable section
open Matrix OracleRecords Elem
attribute [local instance] RecursiveCircuit.nzDim RecursiveCircuit.nzD0

/-! ### One-level specification (`LevelSpecRE`) and buffer-wrapping interface (`WrapImpl`) -/

section Spec

variable {C : Config} {Kh bF : ℕ}

/-- **One level of the flagged randomised recursion in elementary gates.** -/
def LevelSpecRE {i : ℕ} (n : NodeF C Kh bF i) (ε : ℝ) (nR nP g : ℕ) : Prop :=
  ∃ (WR WP : Type) (_ : Fintype WR) (_ : DecidableEq WR) (_ : Fintype WP) (_ : DecidableEq WP)
    (NE : NumEnc n.R WR) (_ : ChildIdx NE n.idx C.K₁) (cX : WR → ℕ)
    (e : List (EOp (Tag C) (C.K₁ + (C.K₂ + (Kh + bF))) (WR ⊕ WP))),
    (∀ y, wNum cX (NE.E.enc y) = (n.read y : ℕ)) ∧
      NE.E.enc (childPort n.idx n.z 0) = 0 ∧
      WImpl (NE.addClean WP).E e n.prog ε ∧
      Fintype.card WR ≤ nR ∧ Fintype.card WP ≤ nP ∧ EOps.gates e ≤ g

theorem LevelSpecRE.mono {i : ℕ} {n : NodeF C Kh bF i} {ε : ℝ} {nR nP g nR' nP' g' : ℕ}
    (h : LevelSpecRE n ε nR nP g) (hR : nR ≤ nR') (hP : nP ≤ nP') (hg : g ≤ g') :
    LevelSpecRE n ε nR' nP' g' := by
  obtain ⟨WR, WP, i1, i2, i3, i4, NE, ci, cX, e, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨WR, WP, i1, i2, i3, i4, NE, ci, cX, e, h1, h2, h3, h4.trans hR, h5.trans hP, h6.trans hg⟩

/-- Auxiliary specification `WrapImpl`. -/
def WrapImpl [NeZero C.Q] (F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2 ^ C.Bbits)) (length : ℕ → ℕ)
    (i : ℕ) (nRw nA gA : ℕ) (εA : ℝ) : Prop :=
  ∀ (n : NodeF C Kh bF i) (WS : Type) [Fintype WS] [DecidableEq WS] (NS : NumEnc (SRF n) WS),
    ChildIdx NS (splitStageF n) C.K₁ →
    NS.E.enc (childPort (splitStageF n) (stageZeroF n) 0) = 0 →
    Fintype.card WS ≤ nRw →
    ∀ (PS : Type) [Fintype PS] [DecidableEq PS]
      (eS : List (EOp (Tag C) (C.K₁ + (C.K₂ + (Kh + bF))) (WS ⊕ PS))) (εS : ℝ),
      WImpl (NS.addClean PS).E eS (ordinaryF F n) εS →
      ∃ (PA : Type) (_ : Fintype PA) (_ : DecidableEq PA)
        (eW : List (EOp (Tag C) (C.K₁ + (C.K₂ + (Kh + bF)))
          ((Fin (C.K₁ + (C.K₂ + (Kh + bF))) ⊕ WS) ⊕ (PS ⊕ PA)))),
        Fintype.card PA ≤ nA ∧ EOps.gates eW ≤ EOps.gates eS + gA ∧
        WImpl ((NumEnc.prod (wordLeaf (C.K₁ + (C.K₂ + (Kh + bF)))) NS).addClean (PS ⊕ PA)).E
          eW (nextF F length n).prog (εS + εA)

end Spec

/-! ### Encodings with a word buffer -/

section Buffer

variable {Y WY : Type*} [Fintype WY] {N : NumEnc Y WY} {κ CWr : Type*} [Enum κ] {L K : ℕ}
  {idxEq : Y ≃ (κ ⊕ Fin L) × CWr}

/-- **The index of a register with a word buffer in front** (the order of `nextF`'s `idx`). -/
def childIdx_wordFront (ci : ChildIdx N idxEq K) (Kw : ℕ) :
    ChildIdx (NumEnc.prod (wordLeaf Kw) N)
      ((Equiv.prodComm _ _).trans
        ((Equiv.prodCongr idxEq (Equiv.refl (Fin Kw → ZMod 2))).trans (Equiv.prodAssoc _ _ _)))
      K where
  ι := ci.ι.trans ⟨Sum.inr, Sum.inr_injective⟩
  idx c j := ci.idx c.2 j
  rest c c' h w hw := by
    have h' : (idxEq c.2).2 = (idxEq c'.2).2 ∧ c.1 = c'.1 := by
      simpa [Equiv.prodAssoc, Equiv.prodCongr, Equiv.prodComm] using h
    rcases w with j | x
    · show (wordLeaf Kw).E.enc c.1 j = (wordLeaf Kw).E.enc c'.1 j
      rw [h'.2]
    · exact ci.rest c.2 c'.2 h'.1 x fun j e => hw j (by simp [e])

omit [Fintype WY] in
theorem wNum_sumElim_zero {A B : Type*} [Fintype A] [Fintype B] (c : B → ℕ) (a : St A)
    (b : St B) : wNum (Sum.elim (fun _ => 0) c) (Sum.elim a b : St (A ⊕ B)) = wNum c b := by
  simp [wNum, Fintype.sum_sum_type]

end Buffer

/-! ### The configuration at the gate-level widths -/

/-- **The configuration `C` with the gate-level widths of `pp`**: label bits `pp.K₁`, record bits
`pp.K₂`, `pp.Qn = 2^q` offsets and `pp.bB` phase bits; the shape (`J`, `d₀`, `drop`, `L`, `K`, the
prime and the record fields) is `C`'s. For a configuration whose four widths are those of `pp`
(at the public schedule, `pp = ⟨K₁, 2 bits a, K₂, Kh, bF, bits a⟩`) it is `C` itself. -/
def cfgP (C : Config) (pp : PPar) : Config :=
  { C with K₁ := pp.K₁, K₂ := pp.K₂, Q := pp.Qn, Bbits := pp.bB }

instance instNeZeroCfgP (C : Config) (pp : PPar) : NeZero (cfgP C pp).Q :=
  ⟨(Nat.two_pow_pos pp.q).ne'⟩

/-- The elementary preparation family `pp.famE` as a family of `cfgP C pp`. -/
abbrev famP (C : Config) (pp : PPar) (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b) :
    PrepFam ((cfgP C pp).K₂ + (pp.Kh + pp.b)) (cfgP C pp).Q (2 ^ (cfgP C pp).Bbits) :=
  pp.famE hp hKh hb

/-! ### The terminal -/

section Core

variable {C : Config} {pp : PPar}

/-- **The terminal level in elementary gates**: the fixed terminal circuit at `q = rounds cut` rounds, error
`tErr (tUnErr pp d₀ η) q`, the terminal wires `TWr`, pool `TPool` and gate count `trmB`. -/
theorem levelSpecRE_base (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    (hK : 0 < pp.K₁) {wd : ℝ → List OG} {ηr : ℝ} (hwd : WordsOK wd ηr) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) (hT : TOK pp (cfgP C pp).d₀ (cfgP C pp).L) (cut : ℕ) :
    LevelSpecRE (baseF (C := cfgP C pp) (Kh := pp.Kh) (bF := pp.b) (famP C pp hp hKh hb) cut)
      (tErr (tUnErr pp (cfgP C pp).d₀ ηr) (FixedTerminal.rounds cut)) (Fintype.card (TWr pp))
      (Fintype.card (TPool pp)) (trmB pp (cfgP C pp).d₀ Lw (FixedTerminal.rounds cut)) := by
  obtain ⟨cX, hcX⟩ := trm_linNum hT
  exact ⟨TWr pp, TPool pp, inferInstance, inferInstance, inferInstance, inferInstance,
    tNE hT, trmIdx hT, cX,
    FreeTerminalF.trmOps pp (cfgP C pp).d₀ (cfgP C pp).L wd hK
      (FixedTerminal.atten (cfgP C pp).d₀ (FixedTerminal.rounds cut))
      (recordTag (cfgP C pp) 0 0) (recordTag (cfgP C pp) 0 1) (FixedTerminal.rounds cut),
    fun y => (hcX y).symm, trm_port_zero hT,
    FreeTerminalF.trm_wimpl hT hK _ hp hKh hb hwd _ _ _, le_rfl, le_rfl,
    FreeTerminalF.gates_trmOps_le pp (cfgP C pp).d₀ (cfgP C pp).L hK _ hwL _ _ _⟩

/-! ### One level -/

/-- **One level in elementary gates**: the flagged stage by `Elem.st_wimpl` (error `stErr`), the
word buffer and the undo gate by the wrap interface `WrapImpl`; `K₁ + K_W` undo-word wires and the
encoder wires `cEW` of the stage are added to the register, the stage pool and `nA` wires to the
pool. -/
theorem levelSpecRE_next (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    {wd : ℝ → List OG} {ηr : ℝ} (hwd : WordsOK wd ηr) {Lw : ℕ} (hwL : ∀ β, (wd β).length ≤ Lw)
    {i mb : ℕ} (hst : StOK pp (cfgP C pp).L ((cfgP C pp).drop (i + 1)) mb (Fin (dim (cfgP C pp) i)))
    (length : ℕ → ℕ) {nRw nA gA : ℕ} {εA : ℝ}
    (hW : WrapImpl (C := cfgP C pp) (Kh := pp.Kh) (bF := pp.b) (famP C pp hp hKh hb) length i nRw
      nA gA εA)
    {n : NodeF (cfgP C pp) pp.Kh pp.b i} {ε : ℝ} {nR nP g : ℕ} (h : LevelSpecRE n ε nR nP g)
    (hnR : cEW pp (cfgP C pp).K (cfgP C pp).L mb + nR ≤ nRw) :
    LevelSpecRE (nextF (C := cfgP C pp) (Kh := pp.Kh) (bF := pp.b) (famP C pp hp hKh hb) length n)
      (stErr (((cfgP C pp).L + 1) * qftErr ηr (cfgP C pp).K) (pErrS pp ηr) ε + εA)
      (pp.K₁ + pp.KW + (cEW pp (cfgP C pp).K (cfgP C pp).L mb + nR))
      (poolB pp (cfgP C pp).K (cfgP C pp).L mb nR + nP + nA)
      (stGB pp (cfgP C pp).K (cfgP C pp).L mb Lw nR + g + gA) := by
  obtain ⟨WR, WP, iWR, jWR, iWP, jWP, NE, ci, cX, e, hnum, hz, hce, hnR', hnP, hg⟩ := h
  have : Nonempty n.R := ⟨n.idx.symm (Sum.inl 0, n.z)⟩
  have hS0 : (Enum.equiv (0 : Fin (dim (cfgP C pp) i)) : ℕ) = 0 := rfl
  -- the flagged stage
  have hstage : WImpl (stE (cfgP C pp).K hst NE (StPoolW pp (cfgP C pp).K (cfgP C pp).L mb WR WP))
      (stOps pp (cfgP C pp).K (cfgP C pp).L ((cfgP C pp).drop (i + 1)) mb
        (Fin (dim (cfgP C pp) i)) WR WP wd (recordTag (cfgP C pp) (i + 1)) ci e)
      (ordinaryF (C := cfgP C pp) (Kh := pp.Kh) (bF := pp.b) (famP C pp hp hKh hb) n)
      (stErr (((cfgP C pp).L + 1) * qftErr ηr (cfgP C pp).K) (pErrS pp ηr) ε) := by
    unfold ordinaryF
    rw [codeCol_eq hS0, codeRow_eq hS0]
    exact st_wimpl hst NE hp hKh hb hwd (recordTag (cfgP C pp) (i + 1)) ci 0 n.z hS0 hz hce
  -- the index of the stage on known wires
  have ciS := (stIdx (k := (cfgP C pp).K) hst NE).reindex finSumFinEquiv
    (fun x => enum_sumCongr_finSum x)
  -- the clean port of the stage
  have e0 : (0 : Fin (dim (cfgP C pp) (i + 1))) = finSumFinEquiv
      (Sum.inl (0 : Fin (dim (cfgP C pp) i)) : Fin (dim (cfgP C pp) i) ⊕
        Fin ((cfgP C pp).drop (i + 1))) := Fin.ext rfl
  have hzS : (stNE (cfgP C pp).K hst NE).E.enc
      (childPort (splitStageF n) (stageZeroF n) 0) = 0 := by
    have e2 : childPort (splitStageF n) (stageZeroF n) (0 : Fin (dim (cfgP C pp) (i + 1))) =
        childPort (Equiv.prodAssoc _ _ _) (stageZeroF n)
          (Sum.inl (0 : Fin (dim (cfgP C pp) i)) : Fin (dim (cfgP C pp) i) ⊕
            Fin ((cfgP C pp).drop (i + 1))) := by
      unfold childPort
      apply (Equiv.symm_apply_eq _).2
      rw [e0]
      rfl
    exact (congrArg (stNE (cfgP C pp).K hst NE).E.enc e2).trans
      (st_port_zero (k := (cfgP C pp).K) hst NE (0 : Fin (dim (cfgP C pp) i)) n.z hS0 hz)
  have hcS' : Fintype.card (StEW pp (cfgP C pp).K (cfgP C pp).L mb ⊕ WR) ≤ nRw := by
    rw [Fintype.card_sum]
    exact (Nat.add_le_add_left hnR' _).trans hnR
  -- the word buffer and the undo gate
  obtain ⟨PA, iPA, jPA, eW, hPA, hgW, hWI⟩ :=
    hW n _ (stNE (cfgP C pp).K hst NE) ciS hzS hcS' _ _ _ hstage
  -- the register number
  obtain ⟨cS, hcS⟩ := st_linNum (k := (cfgP C pp).K) hst NE cX (card (cfgP C pp) i)
  refine ⟨Fin (pp.K₁ + pp.KW) ⊕ (StEW pp (cfgP C pp).K (cfgP C pp).L mb ⊕ WR),
    StPoolW pp (cfgP C pp).K (cfgP C pp).L mb WR WP ⊕ PA,
    inferInstance, inferInstance, inferInstance, inferInstance,
    NumEnc.prod (wordLeaf (pp.K₁ + pp.KW)) (stNE (cfgP C pp).K hst NE),
    childIdx_wordFront ciS (pp.K₁ + pp.KW),
    Sum.elim (fun _ => 0) cS, eW, fun y => ?_, ?_, hWI, ?_, ?_, ?_⟩
  · -- the number
    refine (wNum_sumElim_zero cS _ _).trans ((hcS y.2).symm.trans ?_)
    show wNum cX (NE.E.enc y.2.2) + card (cfgP C pp) i * (Enum.equiv (fgE y.2.1) : ℕ) = _
    rw [hnum]
    rfl
  · -- the clean port
    have e1 : childPort (nextF (famP C pp hp hKh hb) length n).idx
        (nextF (famP C pp hp hKh hb) length n).z (0 : Fin (dim (cfgP C pp) (i + 1))) =
        ((0 : Fin (pp.K₁ + pp.KW) → ZMod 2), childPort (splitStageF n) (stageZeroF n) 0) := rfl
    rw [e1]
    funext w
    rcases w with j | x
    · show (wordLeaf (pp.K₁ + pp.KW)).E.enc 0 j = 0
      rw [wordLeaf_enc]; rfl
    · exact congrFun hzS x
  · calc Fintype.card (Fin (pp.K₁ + pp.KW) ⊕ (StEW pp (cfgP C pp).K (cfgP C pp).L mb ⊕ WR))
        = Fintype.card (Fin (pp.K₁ + pp.KW)) +
            Fintype.card (StEW pp (cfgP C pp).K (cfgP C pp).L mb ⊕ WR) := Fintype.card_sum
      _ = (pp.K₁ + pp.KW) + (cEW pp (cfgP C pp).K (cfgP C pp).L mb + Fintype.card WR) := by
          rw [Fintype.card_fin, Fintype.card_sum (α := StEW pp (cfgP C pp).K (cfgP C pp).L mb)
            (β := WR)]
      _ ≤ _ := by omega
  · calc Fintype.card (StPoolW pp (cfgP C pp).K (cfgP C pp).L mb WR WP ⊕ PA)
        = Fintype.card (StPoolW pp (cfgP C pp).K (cfgP C pp).L mb WR WP) + Fintype.card PA :=
          Fintype.card_sum
      _ = Fintype.card (StPool pp (cfgP C pp).K (cfgP C pp).L mb WR) + Fintype.card WP +
            Fintype.card PA := by
          rw [Fintype.card_sum (α := StPool pp (cfgP C pp).K (cfgP C pp).L mb WR) (β := WP)]
      _ ≤ _ := by
          have := card_StPool_le pp (cfgP C pp).K (cfgP C pp).L mb hnR'
          omega
  · have := gates_stOps_le' pp (cfgP C pp).K (cfgP C pp).L ((cfgP C pp).drop (i + 1)) mb
      (Fin (dim (cfgP C pp) i)) WR WP hwL hnR' (recordTag (cfgP C pp) (i + 1)) ci e
    exact hgW.trans (Nat.add_le_add_right (this.trans (Nat.add_le_add_left hg _)) gA)

/-! ### The induction over the levels -/

/-- The register wires at the top level. -/
noncomputable abbrev nRmaxR (C : Config) (pp : PPar) (mb : ℕ) : ℕ :=
  Fintype.card (TWr pp) + C.J * (pp.K₁ + pp.KW + cEW pp C.K C.L mb)

/-- **The level induction of the flagged randomised recursion in elementary gates** (for
`cfgP C pp` and the elementary family `pp.famE`): at every level `i ≤ J`, `buildF … i` is
implemented within `tErr (tUnErr pp d₀ η) q + i (18 (L+1) qftErr(η, K) + 12 ε_P + εA)`
(`q = rounds cut`) on `|TWr| + i (K₁ + K_W + cEW)` register wires and `|TPool| + i (poolB + nA)`
pool wires, with at most `trmB + i (stGB + gA)` gates, given the wrap interface `WrapImpl` at every
level `< J`. -/
theorem levelSpecRE_chain (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    (hK : 0 < pp.K₁) {wd : ℝ → List OG} {ηr : ℝ} (hwd : WordsOK wd ηr) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) {mb : ℕ} (hmb : (cfgP C pp).L + 1 ≤ 2 ^ mb)
    (hmbK : mb ≤ pp.K₁) {Nmax : ℕ} (hDmax : ∀ i ≤ (cfgP C pp).J, dim (cfgP C pp) i ≤ Nmax)
    (hK₁ : 2 * ((cfgP C pp).L + 1) * Nmax ≤ 2 ^ pp.K₁) (hK' : Nmax + (cfgP C pp).L ≤ 2 ^ pp.K₁)
    (cut : ℕ) (length : ℕ → ℕ) {nA gA : ℕ} {εA : ℝ}
    (hW : ∀ i < (cfgP C pp).J, WrapImpl (C := cfgP C pp) (Kh := pp.Kh) (bF := pp.b)
      (famP C pp hp hKh hb) length i (nRmaxR (cfgP C pp) pp mb) nA gA εA) :
    ∀ i ≤ (cfgP C pp).J,
      LevelSpecRE (buildF (Kh := pp.Kh) (bF := pp.b) (cfgP C pp) (famP C pp hp hKh hb) cut length i)
        (tErr (tUnErr pp (cfgP C pp).d₀ ηr) (FixedTerminal.rounds cut) +
          i * (18 * (((cfgP C pp).L + 1) * qftErr ηr (cfgP C pp).K) + 12 * pErrS pp ηr + εA))
        (Fintype.card (TWr pp) + i * (pp.K₁ + pp.KW + cEW pp (cfgP C pp).K (cfgP C pp).L mb))
        (Fintype.card (TPool pp) +
          i * (poolB pp (cfgP C pp).K (cfgP C pp).L mb (nRmaxR (cfgP C pp) pp mb) + nA))
        (trmB pp (cfgP C pp).d₀ Lw (FixedTerminal.rounds cut) +
          i * (stGB pp (cfgP C pp).K (cfgP C pp).L mb Lw (nRmaxR (cfgP C pp) pp mb) + gA)) := by
  have hdpos : ∀ i, 1 ≤ dim (cfgP C pp) i :=
    fun i => dimR_pos (cfgP C pp).drop (cfgP C pp).positive i
  intro i
  induction i with
  | zero =>
    intro _
    have hd0 : (cfgP C pp).d₀ ≤ Nmax := hDmax 0 (Nat.zero_le _)
    have hT : TOK pp (cfgP C pp).d₀ (cfgP C pp).L :=
      ⟨by calc 2 * (cfgP C pp).d₀ ≤ 2 * ((cfgP C pp).L + 1) * Nmax := by nlinarith
            _ ≤ 2 ^ pp.K₁ := hK₁,
        le_trans (by omega) hK'⟩
    have h := levelSpecRE_base (C := C) hp hKh hb hK hwd hwL hT cut
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact h
  | succ i ih =>
    intro hi
    have hDi := hDmax i (by omega)
    have hDi1 := hDmax (i + 1) hi
    have hdim : dim (cfgP C pp) (i + 1) = dim (cfgP C pp) i + (cfgP C pp).drop (i + 1) := rfl
    have hst : StOK pp (cfgP C pp).L ((cfgP C pp).drop (i + 1)) mb (Fin (dim (cfgP C pp) i)) :=
      ⟨hmb, hmbK, by
          show dim (cfgP C pp) i + (cfgP C pp).drop (i + 1) + (cfgP C pp).L ≤ _
          omega,
        by
          show ((cfgP C pp).L + 1) * dim (cfgP C pp) i * 2 ≤ _
          calc ((cfgP C pp).L + 1) * dim (cfgP C pp) i * 2 =
                2 * ((cfgP C pp).L + 1) * dim (cfgP C pp) i := by ring
            _ ≤ 2 * ((cfgP C pp).L + 1) * Nmax := Nat.mul_le_mul_left _ hDi
            _ ≤ _ := hK₁,
        by show 0 < dim (cfgP C pp) i; exact hdpos i⟩
    have hRi : Fintype.card (TWr pp) + i * (pp.K₁ + pp.KW + cEW pp (cfgP C pp).K (cfgP C pp).L mb)
        ≤ nRmaxR (cfgP C pp) pp mb := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    have hRi1 : cEW pp (cfgP C pp).K (cfgP C pp).L mb +
        (Fintype.card (TWr pp) + i * (pp.K₁ + pp.KW + cEW pp (cfgP C pp).K (cfgP C pp).L mb))
        ≤ nRmaxR (cfgP C pp) pp mb := by
      have h1 : (i + 1) * (pp.K₁ + pp.KW + cEW pp (cfgP C pp).K (cfgP C pp).L mb) ≤
          (cfgP C pp).J * (pp.K₁ + pp.KW + cEW pp (cfgP C pp).K (cfgP C pp).L mb) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at h1
      unfold nRmaxR
      generalize i * (pp.K₁ + pp.KW + cEW pp (cfgP C pp).K (cfgP C pp).L mb) = a at h1 ⊢
      generalize (cfgP C pp).J * (pp.K₁ + pp.KW + cEW pp (cfgP C pp).K (cfgP C pp).L mb) = b
        at h1 ⊢
      omega
    have h := levelSpecRE_next hp hKh hb hwd hwL hst length (hW i (by omega)) (ih (by omega)) hRi1
    have h' := h.mono
      (nR' := Fintype.card (TWr pp) +
        (i + 1) * (pp.K₁ + pp.KW + cEW pp (cfgP C pp).K (cfgP C pp).L mb))
      (le_of_eq (by
        generalize cEW pp (cfgP C pp).K (cfgP C pp).L mb = a
        generalize Fintype.card (TWr pp) = c
        ring))
      (nP' := Fintype.card (TPool pp) +
        (i + 1) * (poolB pp (cfgP C pp).K (cfgP C pp).L mb (nRmaxR (cfgP C pp) pp mb) + nA))
      (by
        have h1 := poolB_mono pp (cfgP C pp).K (cfgP C pp).L mb hRi
        generalize poolB pp (cfgP C pp).K (cfgP C pp).L mb (Fintype.card (TWr pp) +
          i * (pp.K₁ + pp.KW + cEW pp (cfgP C pp).K (cfgP C pp).L mb)) = a at h1 ⊢
        generalize poolB pp (cfgP C pp).K (cfgP C pp).L mb (nRmaxR (cfgP C pp) pp mb) = b
          at h1 ⊢
        generalize Fintype.card (TPool pp) = c
        rw [Nat.succ_mul]
        nlinarith)
      (g' := trmB pp (cfgP C pp).d₀ Lw (FixedTerminal.rounds cut) +
        (i + 1) * (stGB pp (cfgP C pp).K (cfgP C pp).L mb Lw (nRmaxR (cfgP C pp) pp mb) + gA))
      (by
        have h1 := stGB_mono pp (cfgP C pp).K (cfgP C pp).L mb Lw hRi
        generalize stGB pp (cfgP C pp).K (cfgP C pp).L mb Lw (Fintype.card (TWr pp) +
          i * (pp.K₁ + pp.KW + cEW pp (cfgP C pp).K (cfgP C pp).L mb)) = a at h1 ⊢
        generalize stGB pp (cfgP C pp).K (cfgP C pp).L mb Lw (nRmaxR (cfgP C pp) pp mb) = b
          at h1 ⊢
        generalize trmB pp (cfgP C pp).d₀ Lw (FixedTerminal.rounds cut) = c
        rw [Nat.succ_mul]
        nlinarith)
    have eε : stErr (((cfgP C pp).L + 1) * qftErr ηr (cfgP C pp).K) (pErrS pp ηr)
        (tErr (tUnErr pp (cfgP C pp).d₀ ηr) (FixedTerminal.rounds cut) +
          (i : ℝ) * (18 * (((cfgP C pp).L + 1) * qftErr ηr (cfgP C pp).K) + 12 * pErrS pp ηr +
            εA)) + εA =
        tErr (tUnErr pp (cfgP C pp).d₀ ηr) (FixedTerminal.rounds cut) +
          ((i + 1 : ℕ) : ℝ) * (18 * (((cfgP C pp).L + 1) * qftErr ηr (cfgP C pp).K) +
            12 * pErrS pp ηr + εA) := by
      rw [stErr_eq]; push_cast; ring
    rw [eε] at h'
    exact h'

end Core

/-! ### Any configuration with the widths of `pp` -/

/-- Auxiliary specification `levelSpecRE_chain_of`. -/
theorem levelSpecRE_chain_of (C : Config) [NeZero C.Q] (pp : PPar) (hK₁C : C.K₁ = pp.K₁)
    (hK₂C : C.K₂ = pp.K₂) (hQC : C.Q = pp.Qn) (hBC : C.Bbits = pp.bB)
    (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    (F : PrepFam (C.K₂ + (pp.Kh + pp.b)) C.Q (2 ^ C.Bbits)) (hF : HEq F (pp.famE hp hKh hb))
    (hK : 0 < pp.K₁) {wd : ℝ → List OG} {ηr : ℝ} (hwd : WordsOK wd ηr) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) {mb : ℕ} (hmb : C.L + 1 ≤ 2 ^ mb) (hmbK : mb ≤ pp.K₁)
    {Nmax : ℕ} (hDmax : ∀ i ≤ C.J, dim C i ≤ Nmax) (hK₁ : 2 * (C.L + 1) * Nmax ≤ 2 ^ pp.K₁)
    (hK' : Nmax + C.L ≤ 2 ^ pp.K₁) (cut : ℕ) (length : ℕ → ℕ) {nA gA : ℕ} {εA : ℝ}
    (hW : ∀ i < C.J, WrapImpl F length i (nRmaxR C pp mb) nA gA εA) :
    ∀ i ≤ C.J,
      LevelSpecRE (buildF C F cut length i)
        (tErr (tUnErr pp C.d₀ ηr) (FixedTerminal.rounds cut) +
          i * (18 * ((C.L + 1) * qftErr ηr C.K) + 12 * pErrS pp ηr + εA))
        (Fintype.card (TWr pp) + i * (pp.K₁ + pp.KW + cEW pp C.K C.L mb))
        (Fintype.card (TPool pp) + i * (poolB pp C.K C.L mb (nRmaxR C pp mb) + nA))
        (trmB pp C.d₀ Lw (FixedTerminal.rounds cut) +
          i * (stGB pp C.K C.L mb Lw (nRmaxR C pp mb) + gA)) := by
  obtain ⟨J, d₀, pos, drop, L, K, K₁, K₂, Q, Bbits, prime, prec, rowBits, zBits, mixBits,
    testBits, tol⟩ := C
  dsimp only at hK₁C hK₂C hQC hBC
  subst hK₁C hK₂C hQC hBC
  obtain rfl := eq_of_heq hF
  exact levelSpecRE_chain (C := ⟨J, d₀, pos, drop, L, K, pp.K₁, pp.K₂, pp.Qn, pp.bB, prime, prec,
    rowBits, zBits, mixBits, testBits, tol⟩) hp hKh hb hK hwd hwL hmb hmbK hDmax hK₁ hK' cut
    length hW

end
end LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF
