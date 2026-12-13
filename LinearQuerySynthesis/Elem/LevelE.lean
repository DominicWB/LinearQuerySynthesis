/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.WidthE
import LinearQuerySynthesis.MainF

/-!
# The levels of the equal-register construction in elementary gates

* **`LevelSpecE`**: `LevelSpecF` together with an encoding of the level register on register wires
  `WR` (the index on the first `K₁` wires, the clean data port at the clean index of number `0`
  encoded as zeros) and an elementary word circuit on `WR ⊕ WP` (with a pool `WP` of clean wires)
  implementing the level circuit within `ε`, with at most `nR` register wires, `nP` pool wires and
  `g` elementary gates.
* `st_port_zero`, `stIdx`: the clean data port of a stage is encoded as zeros; its index is on the
  first `K₁` wires. A stage's register wires are its encoder wires and the child's register wires;
  its pool is its own pool and the child's pool (`StPoolW`).
* **`levelSpecE_zero`**: the terminal (`trm_wimpl`), within `tErr (tUnErr pp d η) 26`, with the
  terminal's wires and `trmB pp d Lw 26` gates for rotation words of length at most `Lw`.
* **`levelSpecE_succ`**: one stage (`st_wimpl`), adding `stErr` to the child's error, `cEW`
  register wires, `poolB` pool wires and `stGB` gates (`card_StPool_le`, `gates_stOps_le'`).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-- **The statement for one level in elementary gates**: the statement `LevelSpecF` of the level
circuit `c`, an encoding `NE` of the level register on register wires `WR` with the index on known
wires (`ChildIdx`) and the clean data port at the clean index `a₀` (of number `0`) encoded as
zeros, and an elementary word circuit `e` on `WR ⊕ WP` implementing `c` through `NE` with the pool
`WP` of clean wires within `ε`, with at most `nR` register wires, `nP` pool wires and `g` gates. -/
def LevelSpecE (J L K₁ KW i d : ℕ) (α : ℝ) (w : ℕ) (τ ε : ℝ) (nR nP g : ℕ) : Prop :=
  ∃ (V R RW WR WP : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V) (_ : Enum V)
    (_ : Fintype R) (_ : DecidableEq R) (_ : Nonempty R) (_ : Fintype RW) (_ : DecidableEq RW)
    (_ : Fintype WR) (_ : DecidableEq WR) (_ : Fintype WP) (_ : DecidableEq WP)
    (idxEq : R ≃ (V ⊕ Fin L) × RW) (rw₀ : RW) (a₀ : V)
    (c : WCirc (Fin (J + 1) × Fin 8) (K₁ + KW) R)
    (wd : Matrix V V ℂ → Fin (J + 1) × Fin 8 → R → Fin (K₁ + KW) → ZMod 2)
    (NE : NumEnc R WR) (_ : ChildIdx NE idxEq K₁)
    (e : List (EOp (Fin (J + 1) × Fin 8) (K₁ + KW) (WR ⊕ WP))),
    Fintype.card V = d ∧ Fintype.card R ≤ 2 ^ w ∧ c.IsUnitary ∧ c.TagsIn (fun t => t.1.val ≤ i) ∧
      c.queries = 26 * i + 106 ∧
      (∀ U ∈ unitaryGroup V ℂ, ∀ U' : Matrix V V ℂ, ‖U' - U‖ ≤ τ →
        ‖(Matrix.of fun a a' => c.evalW (wd U') (idxEq.symm (Sum.inl a, rw₀))
          (idxEq.symm (Sum.inl a', rw₀))) - U‖ ≤ α) ∧
      (Enum.equiv a₀ : ℕ) = 0 ∧ NE.E.enc (childPort idxEq rw₀ a₀) = 0 ∧ WImpl (NE.addClean WP).E e c ε ∧
      Fintype.card WR ≤ nR ∧ Fintype.card WP ≤ nP ∧ EOps.gates e ≤ g

/-! ### The terminal level -/

section Zero

variable {J L : ℕ}

/-- **The terminal level in elementary gates**. -/
theorem levelSpecE_zero (pp : PPar) (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    (hK : 0 < pp.K₁) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) {d : ℕ} (hd1 : 1 ≤ d) (hd : d < 256) {δ τ : ℝ} (hδ : 0 < δ) (hτ1 : τ ≤ 1) (hKT : 2 * d ≤ 2 ^ pp.K₁)
    (hdL : d + L ≤ 2 ^ pp.K₁) (h2Q : 2 * pp.Qn ≤ 2 ^ pp.KW)
    (hQ : 8 * (2 ^ pp.K₁ : ℝ) / δ ^ 2 ≤ pp.Qn) (hBB : 2 * Real.pi / δ ≤ pp.Bn) :
    LevelSpecE J L pp.K₁ pp.KW 0 d (ampLip 26 * (δ + τ / 2)) (4 * pp.K₁ + 2 * pp.KW + 1) τ
      (tErr (tUnErr pp d η) 26) (Fintype.card (TWr pp)) (Fintype.card (TPool pp))
      (trmB pp d Lw 26) := by
  have : NeZero d := ⟨by omega⟩
  have h : TOK pp d L := ⟨hKT, hdL⟩
  have ht : ((0 : Fin (J + 1)), (0 : Fin 8)) ≠ ((0 : Fin (J + 1)), (1 : Fin 8)) := by
    simp [Prod.ext_iff]
  refine ⟨Fin d, TRg pp d L, TWF d pp.K₁ pp.KW pp.Qn, TWr pp, TPool pp, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Equiv.refl _, tw₀F, 0,
    termCF (pp.famE hp hKh hb) ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)) 26,
    fun U => termWordF (pp.famE hp hKh hb) U ((0 : Fin (J + 1)), (0 : Fin 8))
      ((0 : Fin (J + 1)), (1 : Fin 8)), tNE h, trmIdx h,
    trmOps pp d L wd hK ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)) 26,
    Fintype.card_fin d, ?_, isUnitary_termCF _ _ _ 26, ?_, ?_, ?_, rfl, trm_port_zero h,
    trm_wimpl h hK hp hKh hb hwd _ _ 26, le_rfl, le_rfl, gates_trmOps_le pp d L hK hwL _ _ 26⟩
  · exact card_tregF_le hdL hKT h2Q
  · exact WCirc.tagsIn_mono (fun t ht => by rcases ht with rfl | rfl <;> simp)
      (termCF_tagsIn _ _ _ 26)
  · rw [queries_termCF]
  · intro U hU U' hUe
    have h := termCF_bound (L := L) (pp.famE hp hKh hb) hd1 hd hU ((norm_nonneg _).trans hUe)
      hτ1 hUe hδ hKT hQ hBB ht
    rw [tPortMF, basisEmb_compress] at h
    refine h.trans ?_
    have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
    gcongr

end Zero

/-! ### What a stage gives its parent -/

section StagePort

variable {pp : PPar} {k L s mb : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [Nonempty κ] {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Nonempty CW] [Fintype Wch]
  [DecidableEq Wch] (h : StOK pp L s mb κ) (NCh : NumEnc CW Wch) {CWr : Type*}
  {idxEq : CW ≃ (κ ⊕ Fin L) × CWr}

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype CW] [DecidableEq CW] [Nonempty CW] [DecidableEq Wch] in
/-- **The clean data port of a stage at its clean index is encoded as zeros.** -/
theorem st_port_zero (a₀ : κ) (cwr₀ : CWr) (ha₀ : (Enum.equiv a₀ : ℕ) = 0)
    (hz : NCh.E.enc (childPort idxEq cwr₀ a₀) = 0) :
    (stNE k h NCh).E.enc
      (childPort (Equiv.prodAssoc _ _ _)
        ((((tgt₀ (M := 2 ^ k) (L := L) a₀, wc₀F), (scr₀F, false)), childPort idxEq cwr₀ a₀) :
          (((Grid (2 ^ k) L × (Fin (L + 1) × κ)) × WcTF pp.K₁ pp.KW pp.Qn) ×
            (ScrF pp.K₁ pp.KW pp.Qn × Bool)) × CW) (Sum.inl a₀ : κ ⊕ Fin s)) = 0 := by
  funext w
  rcases w with ((i | (((g | (t | t)) | (c | cs)) | (r | b))) | ch)
  · show natBits pp.K₁ (Enum.equiv (Sum.inl (Sum.inl a₀) : TgR L s κ)) i = 0
    rw [show ((Enum.equiv (Sum.inl (Sum.inl a₀) : TgR L s κ) : Fin _) : ℕ) = Enum.equiv a₀ from rfl,
      ha₀, natBits_zero_apply]
  · show (gridEnc k L).E.enc 0 g = 0
    rw [gridEnc_zero]; rfl
  · show natBits mb (Enum.equiv (0 : Fin (L + 1))) t = 0
    exact natBits_zero_apply _ _
  · show natBits pp.K₁ (Enum.equiv a₀) t = 0
    rw [ha₀, natBits_zero_apply]
  · show boolLeaf.E.enc false c = 0
    exact boolLeaf_false c
  · show (scrNE pp).E.enc scr₀F cs = 0
    rw [scrNE_zero]; rfl
  · show (scrNE pp).E.enc scr₀F r = 0
    rw [scrNE_zero]; rfl
  · show boolLeaf.E.enc false b = 0
    exact boolLeaf_false b
  · show NCh.E.enc (childPort idxEq cwr₀ a₀) ch = 0
    rw [hz]; rfl

/-- **The index of a stage on the first `K₁` register wires.** -/
noncomputable def stIdx :
    ChildIdx (stNE k h NCh)
      (Equiv.prodAssoc (TgR L s κ) (((Grid (2 ^ k) L × (Fin (L + 1) × κ)) ×
        WcTF pp.K₁ pp.KW pp.Qn) × (ScrF pp.K₁ pp.KW pp.Qn × Bool)) CW) pp.K₁ where
  ι := ⟨fun j => Sum.inl (Sum.inl j), fun a b e => by simpa using e⟩
  idx _ _ := rfl
  rest y y' hy w hw := by
    have hy' : y.1.2 = y'.1.2 ∧ y.2 = y'.2 := by
      simpa [Equiv.prodAssoc] using hy
    obtain ⟨h1, h2⟩ := hy'
    rcases w with (i | w) | ch
    · exact absurd rfl (hw i)
    · show (stEncNE k h).E.enc y.1 (Sum.inr w) = (stEncNE k h).E.enc y'.1 (Sum.inr w)
      have e : y.1 = (y.1.1, y'.1.2) := Prod.ext rfl h1
      rw [e]
      rfl
    · show NCh.E.enc y.2 ch = NCh.E.enc y'.2 ch
      rw [h2]

end StagePort

/-! ### One stage -/

section Succ

variable {J L : ℕ}

theorem enum_card_eq {V : Type*} [Fintype V] [Enum V] : Enum.card V = Fintype.card V := by
  rw [Fintype.card_congr (Enum.equiv : V ≃ Fin _), Fintype.card_fin]

/-- **One stage in elementary gates** (Appendices D and E): the flagged stage of `levelSpecF_succ`
with `M = 2^k`, implemented by `stOps` within `stErr` of the encoder gates, the preparations and the
child's error. -/
theorem levelSpecE_succ (pp : PPar) (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    {wd : ℝ → List OG} {ηr : ℝ} (hwd : WordsOK wd ηr) {Lw : ℕ} (hwL : ∀ β, (wd β).length ≤ Lw)
    {P k mb : ℕ} {i d s : ℕ} {α η δ τ τc ε : ℝ} {w nR nP g : ℕ}
    (h : LevelSpecE J L pp.K₁ pp.KW i d α w τc ε nR nP g) (hi : i + 1 ≤ J) (hd : 256 ≤ d + s)
    (hs : s = (d + s) / 128) (hP : P.Prime) (hsP : s < P) (hLP : L < P)
    (hM : L * (P - 1) < 2 ^ k) (hL1 : 1 ≤ L) (hLM : 2 * L < 2 ^ k) (hη : 0 < η)
    (hKC : 2 * (L + 1) * d ≤ 2 ^ pp.K₁) (hKR : d + s + L ≤ 2 ^ pp.K₁)
    (h2Q : 2 * pp.Qn ≤ 2 ^ pp.KW) (hmb : L + 1 ≤ 2 ^ mb) (hmbK : mb ≤ pp.K₁)
    (hδ : 0 < δ) (hQ : 8 * (2 ^ pp.K₁ : ℝ) / δ ^ 2 ≤ pp.Qn) (hBB : 2 * Real.pi / δ ≤ pp.Bn)
    (hα : 0 ≤ α) (hτ1 : τ ≤ 1 / 16) (hτc : 16 * τ ≤ τc)
    (hτ3 : 2 * ((L : ℝ) + 1) ^ 2 * τ ≤ 1 / 3) (hδτ : δ + 2 * ((L : ℝ) + 1) ^ 2 * τ ≤ η / 8) :
    LevelSpecE J L pp.K₁ pp.KW (i + 1) (d + s) (α + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η))
      (w + (6 * pp.K₁ + 4 * pp.KW + 1 + k * (L + 1))) τ
      (stErr ((L + 1) * qftErr ηr k) (pErrS pp ηr) ε) (cEW pp k L mb + nR)
      (poolB pp k L mb nR + nP) (stGB pp k L mb Lw nR + g) := by
  obtain ⟨V, R, RW, WR, WP, iV, jV, nV, eV, iR, jR, nR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀,
    a₀, c, wd', NE, ci, e, hcard, hcR, hcU, hcT, hcq, hcb, ha₀, hz, hce, hnR, hnP, hg⟩ := h
  set F := pp.famE hp hKh hb with hF
  have hcardE : Enum.card V = d := by rw [enum_card_eq, hcard]
  have hd0 : 0 < d := by rw [← hcard]; exact Fintype.card_pos
  have hst : StOK pp L s mb V :=
    ⟨hmb, hmbK, by show Enum.card V + s + L ≤ _; omega,
      by show (L + 1) * Enum.card V * 2 ≤ _; rw [hcardE]; nlinarith, by omega⟩
  set tg : Fin 8 → Fin (J + 1) × Fin 8 := fun k => (⟨i + 1, by omega⟩, k) with htgdef
  have htg : Function.Injective tg := fun k k' hk => by
    simpa [htgdef] using congrArg Prod.snd hk
  refine ⟨V ⊕ Fin s, SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn V R,
    (((Grid (2 ^ k) L × (Fin (L + 1) × V)) × WcTF pp.K₁ pp.KW pp.Qn) ×
      (ScrF pp.K₁ pp.KW pp.Qn × Bool)) × R, StEW pp k L mb ⊕ WR, StPoolW pp k L mb WR WP,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    Equiv.prodAssoc _ _ _, (((tgt₀ a₀, wc₀F), (scr₀F, false)), childPort idxEq rw₀ a₀), Sum.inl a₀,
    stageCF (M := 2 ^ k) (s := s) F (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq rw₀ c,
    fun U' => stageWordF P F tg a₀ (permMat (robustPerm U')⁻¹ * U') (robustPerm U')
      (fun z => wd' (feedback (permMat (robustPerm U')⁻¹ * U') (gridPhase P z))),
    stNE k hst NE, stIdx hst NE,
    stOps pp k L s mb V WR WP wd tg ci e, ?_, ?_, ?_, ?_, ?_, ?_, ha₀,
    st_port_zero hst NE a₀ rw₀ ha₀ hz, ?_, ?_, ?_, ?_⟩
  · simp [hcard]
  · have hE := card_encRegF_le (M := 2 ^ k) (L := L) (s := s) (K₁ := pp.K₁) (KW := pp.KW)
      (Q := pp.Qn) (κ := V) (KM := k) hcard hKC hKR h2Q le_rfl
    rw [show Fintype.card (SRegF (2 ^ k) L s pp.K₁ pp.KW pp.Qn V R) =
        Fintype.card (EncReg (2 ^ k) L s V (WcTF pp.K₁ pp.KW pp.Qn) (ScrF pp.K₁ pp.KW pp.Qn)) *
          Fintype.card R from Fintype.card_prod _ _, pow_add, mul_comm (2 ^ w)]
    exact Nat.mul_le_mul hE hcR
  · exact isUnitary_stageCF F _ _ _ tg a₀ idxEq rw₀ hcU
  · exact stageCF_tagsIn F _ _ _ a₀ idxEq rw₀ (fun k => le_refl _)
      (WCirc.tagsIn_mono (fun t ht => by omega) hcT)
  · rw [queries_stageCF, hcq]; ring
  · intro U hU U' hUe
    obtain ⟨π, hπ⟩ : ∃ π, π = robustPerm U' := ⟨_, rfl⟩
    beta_reduce
    rw [← hπ]
    have he0 : 0 ≤ τ := (norm_nonneg _).trans hUe
    have hVs : permMat π⁻¹ * U ∈ unitaryGroup (V ⊕ Fin s) ℂ :=
      Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hU
    have hD : ‖blkD (permMat π⁻¹ * U)‖ ≤ 1 / 2 := by
      rw [hπ]
      exact robustPerm_spec (norm_le_one_of_mem_unitaryGroup hU) hUe hτ1 (by rw [hcard]; exact hd)
        (by rw [hcard]; exact hs)
    have hVe : ‖permMat π⁻¹ * U' - permMat π⁻¹ * U‖ ≤ τ := by
      rw [← Matrix.mul_sub]
      exact norm_mul_le_of_norm_le_one
        (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup _)) hUe
    have hKC' : Fintype.card (TgC L V) ≤ 2 ^ pp.K₁ := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hcard]
      calc (L + 1) * d * 2 = 2 * (L + 1) * d := by ring
        _ ≤ 2 ^ pp.K₁ := hKC
    have hKR' : Fintype.card (TgR L s V) ≤ 2 ^ pp.K₁ := by
      simp only [Fintype.card_sum, Fintype.card_fin, hcard]; exact hKR
    have hchT : c.TagsIn fun t => t ∉ Set.range tg := WCirc.tagsIn_mono (fun t ht => by
      rintro ⟨k, rfl⟩
      simp only [htgdef] at ht
      omega) hcT
    have hchild : ∀ z : Grid (2 ^ k) L, ‖(Matrix.of fun a a' =>
        c.evalW (wd' (feedback (permMat π⁻¹ * U') (gridPhase P z))) (childPort idxEq rw₀ a)
          (childPort idxEq rw₀ a')) - feedback (permMat π⁻¹ * U) (gridPhase P z)‖ ≤ α := fun z =>
      hcb _ (feedback_mem_unitaryGroup hVs (gridPhase_mem_unitaryGroup P z) hD (by norm_num)) _
        ((feedback_perturbation hVs hD (gridPhase_mem_unitaryGroup P z) hVe hτ1).trans hτc)
    have hb := stageCF_bound (P := P) (M := 2 ^ k) (Q := pp.Qn) (B := pp.Bn) F hP hsP hLP hM hL1
      hLM hVs hD hη hKC' hKR' hδ hQ hBB he0 hVe hτ3 hδτ htg a₀ idxEq rw₀ hcU hchT
      (fun z => wd' (feedback (permMat π⁻¹ * U') (gridPhase P z))) hα hchild π
    have hπU : permMat π * (permMat π⁻¹ * U) = U := by
      rw [← Matrix.mul_assoc, permMat_mul, mul_inv_cancel, permMat_one, Matrix.one_mul]
    rw [hπU] at hb
    refine le_of_eq_of_le ?_ hb
    congr 2
    rw [portInF, withZero_basisEmb, basisEmb_compress]
    rfl
  · rw [codeCol_eq ha₀, codeRow_eq ha₀]
    exact st_wimpl hst NE hp hKh hb hwd tg ci a₀ rw₀ ha₀ hz hce
  · rw [Fintype.card_sum]
    exact Nat.add_le_add_left hnR _
  · rw [Fintype.card_sum]
    exact Nat.add_le_add (card_StPool_le pp k L mb hnR) hnP
  · exact (gates_stOps_le' pp k L s mb V WR WP hwL hnR tg ci e).trans (Nat.add_le_add_left hg _)

end Succ

end Elem

end LinearQuerySynthesis
