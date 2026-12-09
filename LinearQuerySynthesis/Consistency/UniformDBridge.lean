import LinearQuerySynthesis.Consistency.UniformQGen.D3.D3Final
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9h.SpecA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9h.EndsA
import LinearQuerySynthesis.Consistency.OptionRA1Endpoint
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CertifiedInput

/-!
# Uniform polynomial-time quantum circuit generation wired to `WireD.oracleCircD`

This module re-threads the explicit circuit chain (`GenA2.osE`, `GenA2.selE`, `GenA2.dWE`,
`GenA2.awE`, `GenA2.eRE`, and its numbered output `GenA2.oE`) onto the amplitude-word oracle
`Bin.OWA.oracleBitWireA` and the deterministic Boolean circuit `WireD.oracleCircD` across all
`n, p : ℕ` (including `n = 0`).

Because the explicit chain uses the exact same registers, encodings, address wires, elementary
circuits, and reference preparations (`Explicit.trmOpsX`, `Explicit.stOpsX`, `Explicit.stOpsXO`,
`Explicit.convA`, `abE`, `amp3OpsP`) as `GenA2.osE`, the already-constructed uniform
polynomial-time quantum circuit generator `GenA2.genA2_machine_final` emits the exact same
output `oE n p` satisfying simultaneously:

* **Theorem A.2 (`refined_wire_gen_D`)**: uniform polynomial-time `IBC.Prog` generation of the
  numbered one-call and three-call elementary circuits (`UniformQGen (GoodA2D ...)`), sharp
  elementary-gate and qubit bounds (`2^50 B + 5484 R`, `2^32 B`, `2^52 B + 16452 R`, `2^34 B`),
  address buffer disjoint from the response wire, and classical `IBC.Prog` generation + indexed
  bit evaluation of `WireD.oracleCircD` of size `O(SA2)` under the operator-norm promise
  `Prm.tolW n p`, the coordinate-wise `τ/(2N)` promise, and certified dense inputs.
* **Theorem A.1 (`thm_main_gen_D`, `thm_main_gen_D_fixed_p_tolW`, and `thm_main_gen_D_fixed_p`)**:
  uniform polynomial-time `IBC.Prog` generation of the same numbered quantum circuit
  (`UniformQGen (GoodA1D ...)`), `O((n+p+1)^3)` elementary gates, `O(qA1 n p)` qubits and address
  width, `O(N^4 (n+p+1)^5)` indexed classical circuit generation (and `O_p(N^3 (n+1)^4)` at fixed
  `p` directly under `Prm.tolW n p` and under the `τ/(2N)` coordinate promise), `O(N^4 (n+p+1)^4)`
  single-bit evaluation (and `O_p(N^3 (n+1)^4)` at fixed `p`), and full channel/isometry accuracy
  for every `n, p : ℕ`. At fixed `p`, `thm_main_gen_D_eval_fixed_p` sharpens the evaluation of one
  address of the written `WireD.oracleCircD` gate list to `O_p(N^3 (n+1)^3)`; writing the complete
  list stays `O_p(N^3 (n+1)^4)`.

Every declaration depends only on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Exec CoefA RandomSubcubic Elem.GenQ Gen

/-! ## Section 1: Explicit-witness amplitude-word level specification (`LevelSpecXWA`) -/

section SpecA

variable (J L nR K₁ q Kh r β : ℕ)
  (cw : RecT (2 ^ q) (2 ^ β) → QC → Fin (CoefW.KW q Kh r β) → ZMod 2)
  (d₀ : ℕ) (hd0 : 1 ≤ d₀) (s : ℕ → ℕ)
  (RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))

/-- Explicit-witness version of `LevelSpecXEIA` (amplitude words `OWA.wordWA cw`, explicit
register/wire/encoding/circuit parameters and reference coefficients `ab`). -/
def LevelSpecXWA (i d : ℕ) (α : ℝ)
    (good : Matrix (Fin d) (Fin d) ℂ → Bin.EvalTree L nR d₀ s i → Bin.AmpTree L nR d₀ s i → Prop)
    (ε : ℝ) (wR wP gC gO : ℕ) (ab : Fin (estar L) → ℤ × ℤ) (R RW WR WP : Type) [Fintype R]
    [DecidableEq R] [Fintype WR] [DecidableEq WR] [Fintype WP] [DecidableEq WP]
    (idxEq : R ≃ (Fin d ⊕ Fin L) × RW) (rw₀ : RW) (E : Enc R WR) (hw : ℕ → GridQ.GW L nR → WR)
    (lw : Fin (J + 1) × Fin 8 → Fin (4 * K₁ + q) → Option WR)
    (e eo : List (EOp (Fin (J + 1) × Fin 8) (K₁ + CoefW.KW q Kh r β) (WR ⊕ (WP ⊕ QA r L)))) :
    Prop :=
  ∃ (c : WCirc (Fin (J + 1) × Fin 8) (K₁ + CoefW.KW q Kh r β) R)
    (wd : Bin.EvalTree L nR d₀ s i → Bin.AmpTree L nR d₀ s i → Fin (J + 1) × Fin 8 → R →
      Fin (K₁ + CoefW.KW q Kh r β) → ZMod 2)
    (hist : R → ℕ → BGrid L nR) (loc : Fin (J + 1) × Fin 8 → R → LocX K₁ (2 ^ q)),
    c.IsUnitary ∧ c.TagsIn (fun t => t.1.val ≤ i) ∧ c.queries = 26 * i + 106 ∧
    (∀ t y, (t.1 : ℕ) ≤ i → (loc t y).1 < 2 ^ K₁ ∧ (loc t y).2.1 < 2 ^ K₁ ∧
      (loc t y).2.2.1 < 2 ^ K₁) ∧
    (∀ o am t y, (t.1 : ℕ) ≤ i → wd o am t y = OWA.wordWA cw L nR K₁ d₀ hd0 s RR (hist y)
      (loc t y).1 (loc t y).2.1 (loc t y).2.2.1 (loc t y).2.2.2.1 (loc t y).2.2.2.2 t.2 t.1 i o am) ∧
    (∀ U ∈ unitaryGroup (Fin d) ℂ, ∀ o am, good U o am →
      ‖(Matrix.of fun a a' => c.evalW (wd o am) (idxEq.symm (Sum.inl a, rw₀))
        (idxEq.symm (Sum.inl a', rw₀))) - U‖ ≤ α) ∧
    (∀ y l g, 1 ≤ l → l ≤ i → E.enc y (hw l g) = (GridQ.bgEnc L nR).enc (hist y l) g) ∧
    (∀ t y u, (t.1 : ℕ) ≤ i → locBit K₁ q (loc t y) u = (lw t u).elim 0 (E.enc y)) ∧
    (∃ ε', ε' ≤ ε ∧ WImpl (encPool E (WP ⊕ QA r L)) e c ε') ∧
    Fintype.card WR ≤ wR ∧ Fintype.card (WP ⊕ QA r L) ≤ wP ∧ EOps.gates e ≤ gC ∧
    RefC.RefRel (prefX r L ab WR WP) e eo ∧ EOps.gates eo ≤ gO ∧
    (∀ a : Fin d, (a : ℕ) = 0 → E.enc (idxEq.symm (Sum.inl a, rw₀)) = 0) ∧
    (∀ l l' g g', 1 ≤ l → l ≤ i → 1 ≤ l' → l' ≤ i → hw l g = hw l' g' → l = l' ∧ g = g')

end SpecA

section MonoA

variable {J L nR K₁ q Kh r β : ℕ}
  {cw : RecT (2 ^ q) (2 ^ β) → QC → Fin (CoefW.KW q Kh r β) → ZMod 2}
  {d₀ : ℕ} {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

/-- Weakening the errors, counts, and strengthening the goodness predicate of `LevelSpecXWA`. -/
theorem LevelSpecXWA.mono {i d : ℕ} {α α' ε ε' : ℝ} {wR wR' wP wP' gC gC' gO gO' : ℕ}
    {good good' : Matrix (Fin d) (Fin d) ℂ → Bin.EvalTree L nR d₀ s i → Bin.AmpTree L nR d₀ s i →
      Prop}
    {ab : Fin (estar L) → ℤ × ℤ} {R RW WR WP : Type} [Fintype R] [DecidableEq R] [Fintype WR]
    [DecidableEq WR] [Fintype WP] [DecidableEq WP] {idxEq : R ≃ (Fin d ⊕ Fin L) × RW} {rw₀ : RW}
    {E : Enc R WR} {hw : ℕ → GridQ.GW L nR → WR}
    {lw : Fin (J + 1) × Fin 8 → Fin (4 * K₁ + q) → Option WR}
    {e eo : List (EOp (Fin (J + 1) × Fin 8) (K₁ + CoefW.KW q Kh r β) (WR ⊕ (WP ⊕ QA r L)))}
    (h : LevelSpecXWA J L nR K₁ q Kh r β cw d₀ hd0 s RR i d α good ε wR wP gC gO ab R RW WR WP
      idxEq rw₀ E hw lw e eo)
    (hg : ∀ U o am, good' U o am → good U o am) (hα : α ≤ α')
    (hε : ε ≤ ε') (hwR : wR ≤ wR') (hwP : wP ≤ wP') (hgC : gC ≤ gC') (hgO : gO ≤ gO') :
    LevelSpecXWA J L nR K₁ q Kh r β cw d₀ hd0 s RR i d α' good' ε' wR' wP' gC' gO' ab R RW WR WP
      idxEq rw₀ E hw lw e eo := by
  obtain ⟨c, wd, hist, loc, h1, h2, h3, h0, h4, h5, h6, h7, ⟨ε₀, hε₀, he⟩, h8, h9, h10, hR, hO,
    h11, h12⟩ := h
  exact ⟨c, wd, hist, loc, h1, h2, h3, h0, h4, fun U hU o am ho =>
    (h5 U hU o am (hg U o am ho)).trans hα, h6, h7, ⟨ε₀, hε₀.trans hε, he⟩, h8.trans hwR,
    h9.trans hwP, h10.trans hgC, hR, hO.trans hgO, h11, h12⟩

end MonoA

/-! ## Section 2: Terminal and stage steps on the explicit chain -/

section ZeroA

variable {J L nR K₁ q Kh r β : ℕ}
  {cw : RecT (2 ^ q) (2 ^ β) → QC → Fin (CoefW.KW q Kh r β) → ZMod 2}
  {d₀ : ℕ} {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

/-- Explicit terminal level for `LevelSpecXWA` with `Explicit.trmOpsX`. -/
theorem levelSpecXWA_zero [NeZero d₀] (ab : Fin (estar L) → ℤ × ℤ)
    (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh) (hcw : CoefA.cwA q Kh r β = cw)
    (hd1 : 1 ≤ d₀) (hd : d₀ < 256) {ν θ : ℝ} (hν : 0 ≤ ν)
    (hKT : 2 * d₀ ≤ 2 ^ K₁) (hdL : d₀ + L ≤ 2 ^ K₁) :
    LevelSpecXWA J L nR K₁ q Kh r β cw d₀ hd0 s RR 0 d₀
      (ampLip 26 * (ν + ((IvB.famXW q Kh r β hKh).εU + (IvB.famXW q Kh r β hKh).εΦ + θ)))
      (fun U rt ta => TermGood (L := L) (2 ^ q) (2 ^ β) ν d₀ U rt ∧ AmpGoodT (2 ^ β) θ 0 rt ta)
      (53 * (d₀ * (8 * (1 / 2 ^ r))))
      (Fintype.card (TWrX K₁ q Kh r β))
      (Fintype.card (TPoolX K₁ q Kh r β) + Fintype.card (StPoolX K₁ q Kh r β L nR K₁) +
        Fintype.card (QA r L))
      (53 * tUnGX K₁ q Kh r β d₀ + 26 * trPB K₁ q Kh r β)
      (53 * tUnGX K₁ q Kh r β d₀ + 26 * trPB K₁ q Kh r β) ab
      (TRX K₁ q Kh r β d₀ L) (TWX d₀ K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r)) (TWrX K₁ q Kh r β)
      (TPoolX K₁ q Kh r β ⊕ StPoolX K₁ q Kh r β L nR K₁) (Equiv.refl _) (tw₀X (IvC.fw₀ r))
      (tXE (⟨hKT, hdL⟩ : TOK (ppW K₁ q Kh r β) d₀ L))
      (fun _ _ => .inr (.inl (.inr 0))) (fun _ u => trmLW K₁ q Kh r β u)
      (((Explicit.trmOpsX K₁ q Kh r β d₀ ((0 : Fin (J + 1)), (0 : Fin 8))
        ((0 : Fin (J + 1)), (1 : Fin 8)) 26).map (EOp.map poolInl)).map (EOp.map poolInl))
      (((Explicit.trmOpsX K₁ q Kh r β d₀ ((0 : Fin (J + 1)), (0 : Fin 8))
        ((0 : Fin (J + 1)), (1 : Fin 8)) 26).map (EOp.map poolInl)).map (EOp.map poolInl)) := by
  subst hcw
  have hT : TOK (ppW K₁ q Kh r β) d₀ L := ⟨hKT, hdL⟩
  set P := IvB.famXW q Kh r β hKh with hP
  have ht : ((0 : Fin (J + 1)), (0 : Fin 8)) ≠ ((0 : Fin (J + 1)), (1 : Fin 8)) := by
    simp [Prod.ext_iff]
  refine ⟨termCX P ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)) 26,
    fun rt ta => Bin.termWordRXA (CoefA.cwA q Kh r β) rt ta ((0 : Fin (J + 1)), (0 : Fin 8))
      ((0 : Fin (J + 1)), (1 : Fin 8)),
    fun _ _ => 0, fun _ y => ((Enum.equiv y.1 : ℕ), 0, 0, y.2.2.2.1, y.2.2.1.1),
    isUnitary_termCX P _ _ 26, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl,
    le_of_eq (by rw [Fintype.card_sum, Fintype.card_sum]), ?_,
    refRel_liftQ _ (fun w hw => wiresC_prefX hw) _, ?_, ?_, ?_⟩
  · exact WCirc.tagsIn_mono (fun t ht => by rcases ht with rfl | rfl <;> simp)
      (termCX_tagsIn P _ _ 26)
  · rw [queries_termCX]
  · intro t y _
    beta_reduce
    have hx : (Enum.equiv y.1 : ℕ) < d₀ + L := (Enum.equiv y.1).2
    exact ⟨by omega, by positivity, by positivity⟩
  · intro rt ta t y ht0
    obtain ⟨j, k⟩ := t
    have hj : j = 0 := Fin.ext (by simpa using ht0)
    subst hj
    simp only [OWA.wordWA, Fin.val_zero, ite_true]
    exact Bin.termWordRXA_site _ hd0 rt ta k y
  · intro U hU rt ta hrt
    have h := Bin.termCX_boundRA_W (L := L) (r := r) hKh hd1 hd hU hKT (fun j => (hrt.1 j).1) hν
      (fun j => (hrt.1 j).2) (fun j => hrt.2 (Sum.inl j)) ht
    rw [tPortMX, basisEmb_compress] at h
    exact h
  · intro y l g hl1 hl0
    omega
  · intro t y u _
    exact trmLW_spec hT y u
  · refine ⟨tErrX (tUnErrX r d₀) 26, le_of_eq ?_,
      WImpl.extPool ((Sum.inl 0, tw₀X (IvC.fw₀ r)) : TRX K₁ q Kh r β d₀ L)
        (WImpl.extPool ((Sum.inl 0, tw₀X (IvC.fw₀ r)) : TRX K₁ q Kh r β d₀ L)
          (Explicit.xtrm_wimpl hT hKh hq (le_pow_tLX (by omega) (by omega)) hd _ _ 26))⟩
    rw [tErrX_eq, tUnErrX_eq r d₀ hd1]
    norm_num
  · rw [EOps.gates_map, EOps.gates_map]
    exact (Explicit.gates_trmOpsX_le d₀ _ _ 26).trans (le_of_eq (by ring))
  · rw [EOps.gates_map, EOps.gates_map]
    exact (Explicit.gates_trmOpsX_le d₀ _ _ 26).trans (le_of_eq (by ring))
  · intro a ha
    funext w
    rcases w with j | w
    · show natBits K₁ (Enum.equiv (Sum.inl a : Fin d₀ ⊕ Fin L)) j = 0
      rw [show (Enum.equiv (Sum.inl a : Fin d₀ ⊕ Fin L) : ℕ) = 0 from ha, natBits_zero_word]; rfl
    · show (twXE hT).enc (tw₀X (IvC.fw₀ r)) w = 0
      rw [twXE_zero]; rfl
  · intro l l' g g' h1 h2
    omega

end ZeroA

section SuccA

variable {J L nR K₁ q Kh r β : ℕ}
  {cw : RecT (2 ^ q) (2 ^ β) → QC → Fin (CoefW.KW q Kh r β) → ZMod 2}
  {d₀ : ℕ} {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

/-- Explicit stage step for `LevelSpecXWA` with `Explicit.stOpsX` and `Explicit.stOpsXO`. -/
theorem levelSpecXWA_succ (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh)
    (hcw : CoefA.cwA q Kh r β = cw) {θ : ℝ}
    {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] [CharP 𝔽 2]
    {i : ℕ} [NeZero (dimR d₀ s i)] {α η ε : ℝ}
    {good : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) ℂ → Bin.EvalTree L nR d₀ s i →
      Bin.AmpTree L nR d₀ s i → Prop}
    {wR wP gC gO : ℕ} {ab : Fin (estar L) → ℤ × ℤ} (hab : RefP.CoefOK r (estar L) ab)
    {R RW WR WP : Type} [Fintype R] [DecidableEq R] [Fintype WR] [DecidableEq WR] [Fintype WP]
    [DecidableEq WP] {idxEq : R ≃ (Fin (dimR d₀ s i) ⊕ Fin L) × RW} {rw₀ : RW} {E : Enc R WR}
    {hw : ℕ → GridQ.GW L nR → WR} {lw : Fin (J + 1) × Fin 8 → Fin (4 * K₁ + q) → Option WR}
    {eCh eo : List (EOp (Fin (J + 1) × Fin 8) (K₁ + CoefW.KW q Kh r β) (WR ⊕ (WP ⊕ QA r L)))}
    (h : LevelSpecXWA J L nR K₁ q Kh r β cw d₀ hd0 s RR i (dimR d₀ s i) α good ε wR wP gC gO ab R
      RW WR WP idxEq rw₀ E hw lw eCh eo)
    (ci : ChildIdxE E idxEq K₁) (ιS : StPoolX K₁ q Kh r β L nR K₁ ↪ WP)
    (hi : i + 1 ≤ J)
    {K : Code 𝔽 (s (i + 1)) nR} (hK : K.Valid) (hL1 : 1 ≤ L) (hη : 0 < η)
    (hKC : 2 * (L + 1) * dimR d₀ s i ≤ 2 ^ K₁) (hKR : dimR d₀ s i + s (i + 1) + L ≤ 2 ^ K₁)
    (hα : 0 ≤ α) (hvR : ∀ t, (RR (s (i + 1)) (dimR d₀ s i) t).Valid (2 ^ q) (2 ^ β))
    (haR : ∀ t, ∑ y, ‖recAmp (2 ^ q) (2 ^ β) (RR (s (i + 1)) (dimR d₀ s i) t) y -
      Bin.rowState (s := s (i + 1)) K t y‖ ^ 2 ≤ (η / 8) ^ 2)
    (hpR : ∀ t, AmpOK (2 ^ β) (RR (s (i + 1)) (dimR d₀ s i) t) (fun _ => 0) θ)
    (hst : StOK (ppW K₁ q Kh r β) L (s (i + 1)) K₁ (Fin (dimR d₀ s i))) :
    LevelSpecXWA J L nR K₁ q Kh r β cw d₀ hd0 s RR (i + 1) (dimR d₀ s (i + 1))
      (α + 16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * ((IvB.famXW q Kh r β hKh).εU +
        (IvB.famXW q Kh r β hKh).εΦ + θ))))
      (fun U o am => (Bin.StageGood (2 ^ q) (2 ^ β) η K U o.1 ∧
        ∀ x z, AmpOK (2 ^ β) (o.1.colIn x z) (am.1.colIn x z) θ ∧
          AmpOK (2 ^ β) (o.1.colOut x z) (am.1.colOut x z) θ) ∧
        ∀ z, good (feedback (stageMat U o.1.perm) (binPhase K.coord K.α z)) (o.2 z) (am.2 z))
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
  subst hcw
  set P := IvB.famXW q Kh r β hKh with hP
  set a₀ : Fin (dimR d₀ s i) := 0 with ha₀
  have ha₀0 : (Enum.equiv a₀ : ℕ) = 0 := rfl
  set tg : Fin 8 → Fin (J + 1) × Fin 8 := tgAt J i with htgdef
  have htg : Function.Injective tg := tgAt_injective J i
  have htg1 : ∀ k, ((tg k).1 : ℕ) = i + 1 := fun k => tgAt_fst hi k
  refine ⟨stageCL (nR := nR) (s := s (i + 1)) P (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq c,
    fun o am => Bin.stageWordRXA (CoefA.cwA q Kh r β) tg a₀ o.1.colIn o.1.colOut am.1.colIn
      am.1.colOut (RR (s (i + 1)) (dimR d₀ s i)) o.1.perm (fun z => wd (o.2 z) (am.2 z)),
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
  · intro o am t y ht
    beta_reduce
    rcases Nat.lt_or_ge (t.1 : ℕ) (i + 1) with hlt | hge
    · have hne : ∀ k, t ≠ tg k := fun k hk => by
        have := htg1 k; rw [← hk] at this; omega
      have hti : ¬ ((t.1 : ℕ) = i + 1) := by omega
      have hL : Bin.stageWordRXA (CoefA.cwA q Kh r β) tg a₀ o.1.colIn o.1.colOut am.1.colIn
          am.1.colOut (RR (s (i + 1)) (dimR d₀ s i)) o.1.perm
          (fun z => wd (o.2 z) (am.2 z)) t y = wd (o.2 y.1.2.1.1.1) (am.2 y.1.2.1.1.1) t y.2 := by
        simp only [Bin.stageWordRXA, hne, ite_false]
      rw [hL, hW (o.2 y.1.2.1.1.1) (am.2 y.1.2.1.1.1) t y.2 (by omega)]
      simp only [hti, ite_false]
      have hji : t.1.val ≠ i + 1 := hti
      simp only [OWA.wordWA, hji, ite_false]
      refine OWA.wordWA_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun l h1 h2 h3 => ?_
      have hl : l ≠ i + 1 := by omega
      simp only [hl, ite_false]
    · have hti : (t.1 : ℕ) = i + 1 := by omega
      have htt : t = tg t.2 := by
        refine Prod.ext (Fin.ext ?_) rfl
        rw [htg1, hti]
      rw [htt]
      have e1 := Bin.stageWordRXA_site (CoefA.cwA q Kh r β) htg o.1 am.1
        (RR (s (i + 1)) (dimR d₀ s i)) (fun z => wd (o.2 z) (am.2 z)) t.2 y
      rw [e1]
      have e2 : ((tg t.2).1 : ℕ) = i + 1 := htg1 t.2
      simp only [e2, ite_true]
      simp only [OWA.wordWA, ite_true]
      rfl
  · intro U hU o am ho
    obtain ⟨⟨⟨hD, hIn, hOut⟩, hp⟩, hch⟩ := ho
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
        c.evalW (wd (o.2 z) (am.2 z)) (childPort idxEq rw₀ a) (childPort idxEq rw₀ a')) -
          feedback (stageMat U o.1.perm) (binPhase K.coord K.α z)‖ ≤ α := fun z =>
      hcb (feedback (stageMat U o.1.perm) (binPhase K.coord K.α z))
        (feedback_mem_unitaryGroup hVs (binPhase_mem_unitaryGroup K z) hD (by norm_num)) (o.2 z)
        (am.2 z) (hch z)
    have hb := Bin.stageCL_boundRA_W hKh hK hL1 hVs hD hη hKC' hKR' (fun x z => (hIn x z).1)
      (fun x z => (hOut x z).1) hvR (fun x z => (hIn x z).2) (fun x z => (hOut x z).2) haR
      (fun x z => (hp (Sum.inl x) z).1) (fun x z => (hp (Sum.inl x) z).2) hpR htg
      a₀ idxEq rw₀ hcU hchT (fun z => wd (o.2 z) (am.2 z)) hα hchild o.1.perm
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
    · exact (Explicit.gates_stOpsX_le K₁ q Kh r β L nR K₁ (s (i + 1)) (Fin (dimR d₀ s i)) WR WP ιS
        hL1 ab tg ci eCh).trans (Nat.add_le_add_left hgC _)
    · exact Explicit.xst_refRel ιS ab tg ci hRO
    · exact (Explicit.gates_stOpsXO_le K₁ q Kh r β L nR K₁ (s (i + 1)) (Fin (dimR d₀ s i)) WR WP ιS
        hL1 tg ci eo).trans (Nat.add_le_add_left hgO _)
    · intro a ha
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
    · intro l l' g g' h1 h2 h1' h2' hh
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

end SuccA

/-! ## Section 3: Chain induction and compiled top-level block bound for `osE` -/

section ChainTopA

variable (n p : ℕ)

/-- Every level `i ≤ J` of the explicit chain satisfies `LevelSpecXWA` for the amplitude-word
oracle `OWA.cwP n p (rCh n p)`. -/
theorem levelE_chain_wA : ∀ (i : ℕ) (hi : i ≤ Prm.J n),
    LevelSpecXWA (Prm.J n) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p)
      (rCh n p) (Prm.D n p + 3) (OWA.cwP n p (rCh n p)) (Prm.d₀ n) (Prm.ok n p).hd0 (Prm.s n)
      (PrmB.RR n p) i (dimR (Prm.d₀ n) (Prm.s n) i)
      (ampLip 26 * (Prm.ν n p +
          ((IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εU +
            (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εΦ +
            PrmB.thetaB n p)) +
        i * (16 * ((1 / 2 : ℝ) ^ (2 * Prm.L n p) + (Prm.η n p + 8 *
          ((IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εU +
            (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εΦ +
            PrmB.thetaB n p)))))
      (fun U o am => Bin.Good (2 ^ Prm.qQ n p) (2 ^ (Prm.D n p + 3)) (Prm.η n p) (Prm.ν n p)
          (PrmB.Kf n) (Prm.d₀ n) (Prm.s n) i U o ∧
        AmpGoodT (2 ^ (Prm.D n p + 3)) (PrmB.thetaB n p) i o am)
      (53 * (Prm.d₀ n * (8 * (1 / 2 ^ rCh n p))) +
        i * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ rCh n p))))))
      (wRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
        (fieldDeg n) i)
      (wPX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
        (fieldDeg n) i)
      (gCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
        (fieldDeg n) (Prm.d₀ n) i)
      (gOX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
        (fieldDeg n) (Prm.d₀ n) i)
      (abE (rCh n p) (estar (Prm.L n p)))
      (RE n p i) (RWE n p i) (WRE n p i) (WPE n p) (idxEqE n p i) (rw0E n p i) (EE n p i hi)
      (hwE n p i) (lwE n p i) (eE n p i hi) (eoE n p i hi) := by
  have h := Prm.ok n p
  have hqK : Prm.qQ n p < 2 ^ Prm.Kh n p := by
    unfold Prm.Kh
    have := Nat.le_pow_clog (show 1 < 2 by norm_num) (Prm.qQ n p + 1)
    omega
  have hν : 0 ≤ Prm.ν n p := by
    show 0 ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith [h.hδ, h.hτ₀]
  have hη : 0 < Prm.η n p := h.hη
  have hθ : 0 ≤ PrmB.thetaB n p := PrmB.thetaB_nonneg n p
  have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
  have hε : 0 ≤ (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εU +
      (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εΦ +
      PrmB.thetaB n p :=
    add_nonneg (add_nonneg
      (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εU_nonneg
      (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εΦ_nonneg)
      hθ
  intro i
  induction i with
  | zero =>
    intro _
    exact (levelSpecXWA_zero (J := Prm.J n) (L := Prm.L n p) (nR := fieldDeg n)
      (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := rCh n p) (β := Prm.D n p + 3)
      (cw := OWA.cwP n p (rCh n p)) (hd0 := h.hd0) (s := Prm.s n) (RR := PrmB.RR n p)
      (abE (rCh n p) (estar (Prm.L n p))) (Prm.hKh n p) hqK rfl h.hd0 h.hd0'
      hν (hTE n p).hT (hTE n p).hI).mono
      (fun U o am ho => ho) (by simp) (by simp) (by simp [wRX]) (by simp [wPX]) (by simp [gCX])
      (by simp [gOX])
  | succ i ih =>
    intro hi
    have hDi := h.hDmax i (by omega)
    have hDi1 := h.hDmax (i + 1) hi
    simp only [dimR] at hDi1
    have hα : 0 ≤ ampLip 26 * (Prm.ν n p +
          ((IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εU +
            (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εΦ +
            PrmB.thetaB n p)) +
        i * (16 * ((1 / 2 : ℝ) ^ (2 * Prm.L n p) + (Prm.η n p + 8 *
          ((IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εU +
            (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εΦ +
            PrmB.thetaB n p)))) := by
      positivity
    have hs := levelSpecXWA_succ (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p)
      (r := rCh n p) (β := Prm.D n p + 3) (cw := OWA.cwP n p (rCh n p)) (Prm.hKh n p) hqK rfl
      (abE_ok (rCh n p) (estar (Prm.L n p))) (ih (by omega))
      (ciE n p i (by omega)) (ιSE n p) hi (PrmB.Kf_valid n hi) h.hL1 hη
      (by calc 2 * (Prm.L n p + 1) * dimR (Prm.d₀ n) (Prm.s n) i ≤ 2 * (Prm.L n p + 1) * 2 ^ n :=
              Nat.mul_le_mul_left _ hDi
            _ ≤ 2 ^ Prm.K₁ n p := h.hK)
      (by have := h.hK'; omega) hα (fun t => (PrmB.RR_good n p hi t).1)
      (fun t => (PrmB.RR_good n p hi t).2)
      (fun t => PrmB.RR_ampOK n p _ _ t hθ) (hstE n p i hi)
    refine hs.mono (fun U o am ho => by
        obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := ho
        exact ⟨⟨h1, h3⟩, fun z => ⟨h2 z, h4 z⟩⟩)
      (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_)
    · push_cast; ring
    · push_cast; ring
    · unfold wRX; ring
    · unfold wPX; ring
    · unfold gCX; ring
    · unfold gOX; ring

/-- Compiled top-level guarantees for given explicit witnesses on the amplitude-word oracle
`Bin.OWA.oracleBitWireA` under the operator-norm promise `Prm.tolW n p`. -/
theorem compiled_of_spec_wA (r : ℕ) {R RW WR WP : Type} [Fintype R] [DecidableEq R] [Fintype WR]
    [DecidableEq WR] [Fintype WP] [DecidableEq WP]
    {idxEq : R ≃ (Fin (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n)) ⊕ Fin (Prm.L n p)) × RW} {rw₀ : RW}
    {E : Enc R WR} (ci : ChildIdxE E idxEq (Prm.K₁ n p))
    {hw : ℕ → GridQ.GW (Prm.L n p) (fieldDeg n) → WR}
    {lw : Fin (Prm.J n + 1) × Fin 8 → Fin (4 * Prm.K₁ n p + Prm.qQ n p) → Option WR}
    {e eo : List (EOp (Fin (Prm.J n + 1) × Fin 8)
      (Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3))
      (WR ⊕ (WP ⊕ QA r (Prm.L n p))))} {ab : Fin (estar (Prm.L n p)) → ℤ × ℤ}
    (dW : Fin n ↪ CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p))
    (hdWa : ∀ j, dW j = Sum.inl (Sum.inl (ci.ι (Fin.castLE (hnKE n p) j))))
    (h : LevelSpecXWA (Prm.J n) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r
      (Prm.D n p + 3) (OWA.cwP n p r) (Prm.d₀ n) (Prm.ok n p).hd0 (Prm.s n) (PrmB.RR n p)
      (Prm.J n) (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))
      (ampLip 26 * (Prm.ν n p + (32 * (1 / 2 ^ r) + PrmB.thetaB n p)) +
        Prm.J n * (16 * ((1 / 2 : ℝ) ^ (2 * Prm.L n p) +
          (Prm.η n p + 8 * (32 * (1 / 2 ^ r) + PrmB.thetaB n p)))))
      (fun U o am => Bin.Good (Prm.Q n p) (Prm.B n p) (Prm.η n p) (Prm.ν n p) (PrmB.Kf n)
          (Prm.d₀ n) (Prm.s n) (Prm.J n) U o ∧
        AmpGoodT (Prm.B n p) (PrmB.thetaB n p) (Prm.J n) o am)
      (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
        Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r))))))
      (wRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.J n))
      (wPX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.J n))
      (gCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.d₀ n) (Prm.J n))
      (gOX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.d₀ n) (Prm.J n)) ab R RW WR WP idxEq rw₀ E hw lw e eo) :
    EOps.looks (ecompile (Explicit.convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw)
        (EOps.ofCirc (prefX r (Prm.L n p) ab WR WP) ++
          (eo ++ EOps.ofCirc (ECirc.adj (prefX r (Prm.L n p) ab WR WP))))) = 26 * Prm.J n + 106 ∧
    EOps.gates (ecompile (Explicit.convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw)
        (EOps.ofCirc (prefX r (Prm.L n p) ab WR WP) ++
          (eo ++ EOps.ofCirc (ECirc.adj (prefX r (Prm.L n p) ab WR WP))))) ≤ gatesWR n p r ∧
    Fintype.card (CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p)) ≤ qubitsW n p r ∧
    ∃ inp : Fin (2 ^ n) → St (WR ⊕ (WP ⊕ QA r (Prm.L n p))), Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p)),
        (cleanSt (inp a) : St (CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p))) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolW n p) →
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => Bin.OWA.oracleBitWireA n p r Uin (selA r hw z))
            (ecompile (Explicit.convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw)
              (EOps.ofCirc (prefX r (Prm.L n p) ab WR WP) ++
                (eo ++ EOps.ofCirc (ECirc.adj (prefX r (Prm.L n p) ab WR WP)))))
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (ampLip 26 + 128 * Prm.J n) * Bin.PrmB.thetaB n p +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨c, wd, hist, loc, hcU, hcT, hcq, hrg, hW, hcb, hhw, hlw, ⟨ε', hε', hce⟩, hwR, hwP, -,
    hRO, hgO, hz, hinj⟩ := h
  set Pc : ECirc (WR ⊕ (WP ⊕ QA r (Prm.L n p))) :=
    prefX r (Prm.L n p) ab WR WP with hPc
  have hl : ∀ (t : Fin (Prm.J n + 1) × Fin 8) (y : R), (loc t y).1 < 2 ^ Prm.K₁ n p ∧
      (loc t y).2.1 < 2 ^ Prm.K₁ n p ∧ (loc t y).2.2.1 < 2 ^ Prm.K₁ n p :=
    fun t y => hrg t y (Nat.lt_succ_iff.1 t.1.2)
  have hlw' : ∀ t y u, locBit (Prm.K₁ n p) (Prm.qQ n p) (loc t y) u = (lw t u).elim 0 (E.enc y) :=
    fun t y u => hlw t y u (Nat.lt_succ_iff.1 t.1.2)
  let eT := Prm.topEquiv n
  let idxEq' := idxEq.trans (Equiv.prodCongr (Equiv.sumCongr eT (Equiv.refl _)) (Equiv.refl _))
  let ι : Fin (2 ^ n) → R := fun a => idxEq'.symm (Sum.inl a, rw₀)
  have hι : Function.Injective ι := by
    intro a a' h
    have := congrArg (fun y => (idxEq' y).1) h
    simpa [ι] using this
  have hcode : ∀ (a : Fin (2 ^ n)) (x : CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p)),
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)) :
        St (CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p))) x =
        if h : ∃ j, dW j = x then natBits n a h.choose else 0 :=
    cleanSt_top_data n p r ci dW hdWa hz
  refine ⟨?_, ?_, ?_, fun a => (encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a),
    fun a a' h => hι ((encPool E (WP ⊕ QA r (Prm.L n p))).enc_injective h), hcode,
    fun U Uin hU' => ?_⟩
  · rw [looks_ecompile, EOps.looks_append, EOps.looks_append, EOps.looks_ofCirc,
      EOps.looks_ofCirc, ← hRO.looks_eq, hce.looks_eq, hcq]
    omega
  · have h := gates_ecompile_le (c := OW.jW n + 3 + OW.locW n p)
      (fun t => Explicit.length_convA_le (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw t)
      (EOps.ofCirc Pc ++ (eo ++ EOps.ofCirc (ECirc.adj Pc)))
    rw [EOps.looks_append, EOps.looks_append, EOps.looks_ofCirc, EOps.looks_ofCirc,
      ← hRO.looks_eq, hce.looks_eq, hcq, EOps.gates_append, EOps.gates_append, EOps.gates_ofCirc,
      EOps.gates_ofCirc, ECirc.length_adj] at h
    have hP : Pc.length ≤ estar (Prm.L n p) * (2742 * r + 4587) :=
      length_prefX_le (r := r) (L := Prm.L n p) ab WR WP
    simp only [Nat.zero_add, Nat.add_zero] at h
    unfold gatesWR
    omega
  · simp only [CW, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    simp only [Fintype.card_sum, Fintype.card_fin] at hwP
    unfold qubitsW
    omega
  have hg := PrmB.qEval_goodTop_w n p U (Prm.inQC n p Uin) hU'
  have ha := PrmB.qAmp_ok n p (Prm.inQC n p Uin)
  have hwd : wordsOfA n p r Uin hist loc =
      wd (PrmB.qEval n p (Prm.inQC n p Uin)) (PrmB.qAmp n p (Prm.inQC n p Uin)) := by
    funext t y
    rw [wordsOfA_eq Uin hist loc t y (hl t y), hW _ _ t y (Nat.lt_succ_iff.1 t.1.2)]
    rfl
  set g : St (AW n p) × St (WR ⊕ (WP ⊕ QA r (Prm.L n p))) → Fin (OW.KM n p r) → ZMod 2 :=
    fun z j => Bin.OWA.oracleBitWireA n p r Uin (selA r hw (Pi.single j 1, z)) with hgdef
  have hG : ∀ t y, g (alphaA (WP := WP ⊕ QA r (Prm.L n p)) lw t
        ((encPool E (WP ⊕ QA r (Prm.L n p))).enc y),
        (encPool E (WP ⊕ QA r (Prm.L n p))).enc y) =
      wordsOfA n p r Uin hist loc t y := by
    intro t y
    funext j
    show Bin.OWA.oracleBitWireA n p r Uin (selA r hw (Pi.single j 1, _)) = _
    rw [selA_eq hist loc hw lw hhw hlw' t y]
    rfl
  have hq : wordFn g = fun z => Bin.OWA.oracleBitWireA n p r Uin (selA r hw z) := by
    funext z
    obtain ⟨m, a, x⟩ := z
    show dot (g (a, x)) m =
      Bin.OWA.oracleBitWireA n p r Uin (Fin.append m (Fin.append a (histW hw x)))
    rw [oracleBitWireA_append]
    rfl
  have hI := ecompile_impl_ref (K := OW.KM n p r) (A := AW n p) hce hcU hRO
    (fun t => Explicit.convA_spec (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw t) g
    (wordsOfA n p r Uin hist loc) hG
    (fun t x x' hxx => by
      have hreg : ∀ w : WR, x (.inl w) = x' (.inl w) := fun w => hxx _ fun hw => by
        obtain ⟨a, ha⟩ := wiresC_prefX hw
        exact Sum.inl_ne_inr ha
      have h1 : alphaA (WP := WP ⊕ QA r (Prm.L n p)) lw t x =
          alphaA (WP := WP ⊕ QA r (Prm.L n p)) lw t x' := by
        funext i
        unfold alphaA srcA
        split_ifs
        · rfl
        · rfl
        · rcases lw t _ with _ | w
          · rfl
          · exact hreg w
      have h2 : histW hw x = histW hw x' := by
        funext v
        exact hreg _
      simp only [hgdef, selA, h1, h2])
  rw [hq] at hI
  have hblk := Impl.block_le hI ι hι
  have hU : Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈
      unitaryGroup (Fin (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))) ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 eT
  have hb := hcb _ hU _ _ ⟨hg, ha⟩
  have hlog : ‖(Matrix.of fun a a' => c.evalW (wordsOfA n p r Uin hist loc) (ι a) (ι a')) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
        (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
          (ampLip 26 + 128 * Prm.J n) * Bin.PrmB.thetaB n p := by
    rw [hwd]
    refine le_trans (le_trans (le_of_eq ?_) ((norm_submatrix_le _ eT.symm.injective
      eT.symm.injective).trans hb)) (top_err_leA n p r)
    congr 1
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (Matrix.of fun a a' => EOps.eval (qWord fun z => Bin.OWA.oracleBitWireA n p r Uin (selA r hw z))
      (ecompile (Explicit.convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw)
        (EOps.ofCirc Pc ++ (eo ++ EOps.ofCirc (ECirc.adj Pc))))
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)))
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a'))))
    (Matrix.of fun a a' => c.evalW (wordsOfA n p r Uin hist loc) (ι a) (ι a'))
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  have hblk' : ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => Bin.OWA.oracleBitWireA n p r Uin
      (selA r hw z)) (ecompile (Explicit.convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw)
        (EOps.ofCirc Pc ++ (eo ++ EOps.ofCirc (ECirc.adj Pc))))
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)))
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a')))) -
      Matrix.of fun a a' => c.evalW (wordsOfA n p r Uin hist loc) (ι a) (ι a')‖ ≤ ε' := hblk
  linarith

/-- The exact explicit circuit `osE n p` (already emitted by `genA2_machine_final`) satisfies the
compiled block bound on the amplitude-word oracle `Bin.OWA.oracleBitWireA` under `Prm.tolW n p`,
for every `n, p : ℕ` (including `n = 0`). -/
theorem osE_compiled_wA :
    EOps.looks (osE n p) = 26 * Prm.J n + 106 ∧ EOps.gates (osE n p) ≤ gatesWR n p (rCh n p) ∧
    Fintype.card (CW (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)))
      (OW.KM n p (rCh n p)) (AW n p)) ≤ qubitsW n p (rCh n p) ∧
    ∃ inp : Fin (2 ^ n) → St (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p))),
      Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)))
          (OW.KM n p (rCh n p)) (AW n p)),
        (cleanSt (inp a) : St (CW (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)))
          (OW.KM n p (rCh n p)) (AW n p))) x =
          if h : ∃ j, dWE n p j = x then natBits n a h.choose else 0) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolW n p) →
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => Bin.OWA.oracleBitWireA n p (rCh n p) Uin (selE n p z)) (osE n p)
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ rCh n p) +
            (ampLip 26 + 128 * Prm.J n) * Bin.PrmB.thetaB n p +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ rCh n p))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ rCh n p)))))) := by
  have he : (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εU +
      (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εΦ =
        32 * (1 / 2 ^ rCh n p) := famXP_err n p (rCh n p)
  exact compiled_of_spec_wA n p (rCh n p) (ciE n p (Prm.J n) le_rfl) (dWE n p) (fun _ => rfl)
    ((levelE_chain_wA n p (Prm.J n) le_rfl).mono (fun _ _ _ h => h)
      (le_of_eq (by rw [he])) le_rfl le_rfl le_rfl le_rfl le_rfl)

end ChainTopA

/-! ## Section 4: `WireD.oracleCircD` clauses and uniform endpoints (`GoodA2D`, `GoodA1D`) -/

section UniformEndpointsD

/-- Full Theorem A.2 clauses wired to `WireD.oracleCircD`, classical `IBC.Writes` generation
machine `P_C`, single-bit evaluation `BitEval.evalA2`, and sharp elementary-gate and qubit bounds
directly under the operator-norm promise `Prm.tolW n p` for a given circuit `(os, sel, dW, aw, eR)`
at all `n, p : ℕ` (coordinate-wise `τ/(2N)` and certified dense inputs follow via
`goodA2D_coord_and_dense`). -/
def ClausesA2D (P_C : IBC.Prog) (Cgen Ksz Keval : ℕ) (n p : ℕ) (W A : Type) [Fintype W]
    [DecidableEq W] [Fintype A] [DecidableEq A]
    (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
    (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
      Fin (OW.width n p (rCh n p)) → ZMod 2)
    (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
    (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A)
    (eR : RIn dW ≃ Fin (rk dW)) : Prop :=
  EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
  EOps.gates os ≤ 2 ^ 50 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
    5484 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ∧
  Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
    2 ^ 32 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ∧
  EOps.looks (amp3OpsP dW eR os) = 78 * Prm.J n + 318 ∧
  EOps.looks (amp3OpsP dW eR os) ≤ 3 * (4680 * n + 106) ∧
  EOps.gates (amp3OpsP dW eR os) ≤
    2 ^ 52 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
      16452 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ∧
  Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤
    2 ^ 34 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ∧
  (∀ o ∈ amp3OpsP dW eR os, (∃ e, o = EOp.g e) ∨
    ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
  (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
    sel (addrOf x) u = x (aw u)) ∧
  (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
  (∀ o ∈ os, (∃ e, o = EOp.g e) ∨
    o = EOp.look () (respEmb W (OW.KM n p (rCh n p)) A)) ∧
  ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
    (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p) →
    let D := WireD.oracleCircD n p (rCh n p) Uin
      (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
    IBC.Writes P_C (IBC.inU n p Uin)
      (IBC.serial (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length) D.gates)
      (Cgen * (IBC.SA2 n p * IBC.vA2 n p ^ 2)) ∧
    (∀ a, BitEval.evalBits (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length)
      D.gates.length (List.ofFn a) (P_C.run (IBC.St.init (IBC.inU n p Uin))).val.out =
        BitEval.evalA2 D a) ∧
    (∀ a, (BitEval.evalA2 D a).val = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a ∧
      (BitEval.evalA2 D a).cost ≤ Keval * (IBC.SA2 n p * IBC.vA2 n p)) ∧
    (∀ a, D.eval a = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a) ∧
    D.gates.length ≤ Ksz * IBC.SA2 n p ∧
    (fun z => D.eval (sel z)) =
      (fun z => Bin.OWA.oracleBitWireA n p (rCh n p) Uin (sel z)) ∧
    Channels.HasDiscardedWorkspaceError
      (cleanV dW (EOps.eval (qWord fun z => D.eval (sel z)) os))
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
    ‖cleanV (dWA dW) (EOps.eval
          (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
          (amp3OpsP dW eR os)) -
        cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
    Channels.DiamondNormLE
      (Channels.conjMap (cleanV (dWA dW) (EOps.eval
          (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
          (amp3OpsP dW eR os))) -
        Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
      ((1 / 2 : ℝ) ^ p)

/-- The explicit circuit `osE n p` satisfies `ClausesA2D` for every clean-test wire order `eR`
and every `n, p : ℕ` (including `n = 0`). -/
theorem osE_clausesD_all {P_C : IBC.Prog} {Cgen Ksz Keval : ℕ}
    (hGen : ∀ (n p : ℕ) (Uin : IBC.UM n p), AddrP.AdmW n p Uin →
      let D := WireD.oracleCircD n p (rCh n p) Uin
        (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
      IBC.Writes P_C (IBC.inU n p Uin)
        (IBC.serial (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length) D.gates)
        (Cgen * (IBC.SA2 n p * IBC.vA2 n p ^ 2)))
    (hEv : ∀ (n p : ℕ) (Uin : IBC.UM n p), AddrP.AdmW n p Uin →
      let D := WireD.oracleCircD n p (rCh n p) Uin
        (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
      D.gates.length ≤ Ksz * IBC.SA2 n p ∧
      ∀ a, (BitEval.evalA2 D a).val = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a ∧
        (BitEval.evalA2 D a).cost ≤ Keval * (IBC.SA2 n p * IBC.vA2 n p))
    (n p : ℕ) (eR : RIn (dWE n p) ≃ Fin (rk (dWE n p))) :
    ClausesA2D P_C Cgen Ksz Keval n p
      (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p))) (AW n p)
      (osE n p) (selE n p) (dWE n p) (awE n p) eR := by
  obtain ⟨hlk, hg, hq, inp, -, hcode, hU⟩ := osE_compiled_wA n p
  have hsel := selA_wire (WP := WPE n p ⊕ QA (rCh n p) (Prm.L n p)) (rCh n p) (hwE n p (Prm.J n))
  have hresp := awA_ne_resp (WP := WPE n p ⊕ QA (rCh n p) (Prm.L n p)) (rCh n p)
    (hwE n p (Prm.J n))
  have hlook : ∀ o ∈ osE n p, (∃ e, o = EOp.g e) ∨
      o = EOp.look () (respEmb (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)))
        (OW.KM n p (rCh n p)) (AW n p)) :=
    fun o ho => mem_ecompile_look _ _ o ho
  have hgW := gatesWR_lin n p (rCh n p)
  have hqW := qubitsW_lin n p (rCh n p)
  have hY := Y0_ch_le n p
  have hJ := Prm.J_le n
  have hlk3 := looks_amp3OpsP (dWE n p) eR (osE n p)
  have hg3 := gates_amp3OpsP (dWE n p) eR (osE n p)
  have hw3 := card_ampW (dWE n p)
  obtain ⟨B, hB⟩ : ∃ B, (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) = B := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, rCh n p * Nat.clog 2 (Prm.L n p + 1) = R := ⟨_, rfl⟩
  have hYB : (Prm.J n + 1) * Y0 n p (rCh n p) ≤ 128 * B := by
    rw [← hB]
    calc (Prm.J n + 1) * Y0 n p (rCh n p)
        ≤ (Prm.J n + 1) * (128 * ((n + 1) * Prm.L n p + (n + p + 1))) :=
          Nat.mul_le_mul_left _ hY
      _ = 128 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) := by ring
  rw [hR] at hgW
  have hg1 : EOps.gates (osE n p) ≤ 2 ^ 50 * B + 5484 * R := by
    have e : 2 ^ 50 * B = 2 ^ 43 * (128 * B) := by ring
    rw [e]
    calc EOps.gates (osE n p) ≤ 2 ^ 43 * ((Prm.J n + 1) * Y0 n p (rCh n p)) + 5484 * R :=
          hg.trans hgW
      _ ≤ 2 ^ 43 * (128 * B) + 5484 * R := by gcongr
  have hq1 : Fintype.card (CW (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)))
      (OW.KM n p (rCh n p)) (AW n p)) ≤ 2 ^ 32 * B := by
    have e : 2 ^ 32 * B = 2 ^ 25 * (128 * B) := by ring
    rw [e]
    calc Fintype.card (CW (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)))
          (OW.KM n p (rCh n p)) (AW n p))
        ≤ 2 ^ 25 * ((Prm.J n + 1) * Y0 n p (rCh n p)) := hq.trans hqW
      _ ≤ 2 ^ 25 * (128 * B) := by gcongr
  have hB1 : 1 ≤ B := by
    rw [← hB]
    exact Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hg1' := hg1
  have hq1' := hq1
  rw [← hB, ← hR] at hg1'
  rw [← hB] at hq1'
  have hg3_le : EOps.gates (amp3OpsP (dWE n p) eR (osE n p)) ≤ 2 ^ 52 * B + 16452 * R := by
    have e1 : (2 : ℕ) ^ 52 = 4503599627370496 := by norm_num
    have e2 : (2 : ℕ) ^ 50 = 1125899906842624 := by norm_num
    have e3 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
    rw [e1]; rw [e2] at hg1; rw [e3] at hq1; omega
  have hq3_le : Fintype.card (CW (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)))
      (OW.KM n p (rCh n p)) (AW n p) ⊕ Sc (dWE n p)) ≤ 2 ^ 34 * B := by
    have e1 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
    have e3 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
    rw [e1]; rw [e3] at hq1; omega
  rw [← hB, ← hR] at hg3_le
  rw [← hB] at hq3_le
  unfold ClausesA2D
  refine ⟨hlk, by rw [hlk]; omega, hg1', hq1',
    by rw [hlk3, hlk]; ring, by rw [hlk3, hlk]; omega, hg3_le, hq3_le,
    mem_amp3OpsP (dWE n p) eR (osE n p), hsel, hresp, hlook, fun U Uin hU' => ?_⟩
  have hA : AddrP.AdmW n p Uin := ⟨U, hU'⟩
  have hW := hGen n p Uin hA
  obtain ⟨hlen, hev⟩ := hEv n p Uin hA
  have hval : ∀ a, (WireD.oracleCircD n p (rCh n p) Uin (WireBA.termSlotA n p (rCh n p))
      (WireBA.colSlotA n p (rCh n p))).eval a = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a :=
    fun a => WireD.circuitD_answer hA a
  have hF : (fun z => (WireD.oracleCircD n p (rCh n p) Uin (WireBA.termSlotA n p (rCh n p))
      (WireBA.colSlotA n p (rCh n p))).eval (selE n p z)) =
      (fun z => Bin.OWA.oracleBitWireA n p (rCh n p) Uin (selE n p z)) :=
    funext fun z => hval (selE n p z)
  refine ⟨hW, fun a => congrArg (BitEval.evalBits _ _ (List.ofFn a)) hW.1, hev, hval, hlen, hF, ?_⟩
  rw [hF]
  set G := qWord (W := WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)))
    (K := OW.KM n p (rCh n p)) (A := AW n p)
    (fun z => Bin.OWA.oracleBitWireA n p (rCh n p) Uin (selE n p z)) with hG
  have hcs : ∀ a, (dataSplit (dWE n p)).symm (a, 0) =
      (cleanSt (inp a) : St (CW (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)))
        (OW.KM n p (rCh n p)) (AW n p))) :=
    fun a => funext fun x => by rw [dataSplit_symm_zero, hcode]
  have hblk : (cleanJ (dWE n p))ᴴ * cleanV (dWE n p) (EOps.eval G (osE n p)) =
      Matrix.of fun a a' => EOps.eval G (osE n p) (cleanSt (inp a)) (cleanSt (inp a')) := by
    rw [cleanJ_mul_cleanV]
    ext a a'
    simp only [Matrix.of_apply, hcs]
  have hB8 : ‖(cleanJ (dWE n p))ᴴ * cleanV (dWE n p) (EOps.eval G (osE n p)) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
    rw [hblk]
    exact (hU U Uin hU').trans (err_le_chA n p (rCh n p) le_rfl)
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  have hVi : (cleanV (dWE n p) (EOps.eval G (osE n p)))ᴴ *
      cleanV (dWE n p) (EOps.eval G (osE n p)) = 1 :=
    cleanV_isometry (dWE n p) (EOps.eval_mem_unitaryGroup G (osE n p))
  have hD := channel_error_le_four_mul (cleanV (dWE n p) (EOps.eval G (osE n p))) hVi 0 U
    (α := (1 / 2 : ℝ) ^ p / 4) (by rw [workspaceKraus_cleanV]; exact hB8.trans (by linarith))
  have e4 : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e4] at hD
  refine ⟨hD, ?_⟩
  have hcl0 := amp3P_clean (dWE n p) eR G (osE n p) U.2 hB8
  have hs2 : Real.sqrt 2 ≤ 2 := sqrt_two_le_two
  have hcl : ‖cleanV (dWA (dWE n p)) (EOps.eval (fun t y => G t (y ∘ Sum.inl))
        (amp3OpsP (dWE n p) eR (osE n p))) -
      cleanJ (dWA (dWE n p)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 := by
    refine hcl0.trans ?_
    calc 2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ p / 8) ≤ 2 * 2 * ((1 / 2 : ℝ) ^ p / 8) := by gcongr
      _ = (1 / 2 : ℝ) ^ p / 2 := by ring
  refine ⟨hcl, ?_⟩
  have hV := cleanV_isometry (dWA (dWE n p)) (EOps.eval_mem_unitaryGroup
    (fun t y => G t (y ∘ Sum.inl)) (amp3OpsP (dWE n p) eR (osE n p)))
  have hJU : (cleanJ (dWA (dWE n p)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))ᴴ *
      (cleanJ (dWA (dWE n p)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) = 1 := by
    have hUU : (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ *
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using U.2.1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cleanJ (dWA (dWE n p)))ᴴ,
      cleanJ_isometry (dWA (dWE n p)), Matrix.one_mul, hUU]
  have h := isometric_channel_error (norm_le_one_of_isometry hV) (norm_le_one_of_isometry hJU) hcl
  have e3 : 2 * ((1 / 2 : ℝ) ^ p / 2) = (1 / 2 : ℝ) ^ p := by ring
  rw [e3] at h
  exact h

/-- Numbered output predicate `GoodA2D`: `o` is a numbered quantum circuit satisfying every
sharp Theorem A.2 clause wired directly to `WireD.oracleCircD` and the classical generator `P_C`
under `Prm.tolW n p`. -/
def GoodA2D (P_C : IBC.Prog) (Cgen Ksz Keval : ℕ) (n p : ℕ) (o : QOut) : Prop :=
  ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
    (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
    (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
      Fin (OW.width n p (rCh n p)) → ZMod 2)
    (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
    (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A)
    (eR : RIn dW ≃ Fin (rk dW)) (ν : CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW → ℕ),
    Function.Injective ν ∧ (∀ x, ν x < o.width3) ∧ (∀ x, ν (Sum.inl x) < o.width) ∧
    o.width = Fintype.card (CW W (OW.KM n p (rCh n p)) A) ∧
    o.width3 = Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ∧
    o.ops = os.map (EOp.num (ν ∘ Sum.inl)) ∧ o.ops3 = (amp3OpsP dW eR os).map (EOp.num ν) ∧
    o.data = List.ofFn (fun j => ν (Sum.inl (dW j))) ∧
    o.addrIn = List.ofFn (fun u => ν (Sum.inl (aw u))) ∧
    o.resp = ν (Sum.inl (respW W (OW.KM n p (rCh n p)) A)) ∧
    ClausesA2D P_C Cgen Ksz Keval n p W A os sel dW aw eR

/-- Numbered output predicate `GoodA1D`: `o` is a numbered quantum circuit satisfying every
Theorem A.1 clause (`O((n+p+1)^3)` elementary gates, `O(qA1 n p)` qubits and address width,
`O(N^4 (n+p+1)^5)` classical generation time, `O(N^4 (n+p+1)^4)` single-bit evaluation time,
`O(N^4 (n+p+1)^3)` Boolean gate count, directly under the operator-norm promise `Prm.tolW n p`;
coordinate-wise `τ/(2N)` and certified dense inputs transfer from `GoodA2D` via
`goodA2D_coord_and_dense` and `goodA2D_goodA1D`) wired to `WireD.oracleCircD` and `P_C`. -/
def GoodA1D (P_C : IBC.Prog) (Cgen Ksz Keval : ℕ) (n p : ℕ) (o : QOut) : Prop :=
  ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
    (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
    (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
      Fin (OW.width n p (rCh n p)) → ZMod 2)
    (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
    (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A)
    (eR : RIn dW ≃ Fin (rk dW)) (ν : CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW → ℕ),
    Function.Injective ν ∧ (∀ x, ν x < o.width3) ∧ (∀ x, ν (Sum.inl x) < o.width) ∧
    o.width = Fintype.card (CW W (OW.KM n p (rCh n p)) A) ∧
    o.width3 = Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ∧
    o.ops = os.map (EOp.num (ν ∘ Sum.inl)) ∧ o.ops3 = (amp3OpsP dW eR os).map (EOp.num ν) ∧
    o.data = List.ofFn (fun j => ν (Sum.inl (dW j))) ∧
    o.addrIn = List.ofFn (fun u => ν (Sum.inl (aw u))) ∧
    o.resp = ν (Sum.inl (respW W (OW.KM n p (rCh n p)) A)) ∧
    EOps.looks os = 26 * Prm.J n + 106 ∧
    EOps.looks os ≤ 4680 * n + 106 ∧
    EOps.looks (amp3OpsP dW eR os) = 3 * EOps.looks os ∧
    EOps.gates os ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
    EOps.gates (amp3OpsP dW eR os) ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
    Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 45 * qA1 n p ∧
    Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 47 * qA1 n p ∧
    OW.width n p (rCh n p) ≤ 2 ^ 45 * qA1 n p ∧
    (∀ o ∈ amp3OpsP dW eR os, (∃ e, o = EOp.g e) ∨
      ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
    (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
      sel (addrOf x) u = x (aw u)) ∧
    (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
    (∀ o ∈ os, (∃ e, o = EOp.g e) ∨
      o = EOp.look () (respEmb W (OW.KM n p (rCh n p)) A)) ∧
    ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
      (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
        Prm.tolW n p) →
      let D := WireD.oracleCircD n p (rCh n p) Uin
        (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
      IBC.Writes P_C (IBC.inU n p Uin)
        (IBC.serial (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length) D.gates)
        (Cgen * (IBC.SA2 n p * IBC.vA2 n p ^ 2)) ∧
      (P_C.run (IBC.St.init (IBC.inU n p Uin))).cost ≤
        (16 * Cgen) * ((2 ^ n) ^ 4 * (n + p + 1) ^ 5) ∧
      (∀ a, BitEval.evalBits (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length)
        D.gates.length (List.ofFn a) (P_C.run (IBC.St.init (IBC.inU n p Uin))).val.out =
          BitEval.evalA2 D a) ∧
      (∀ a, (BitEval.evalA2 D a).val = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a ∧
        (BitEval.evalA2 D a).cost ≤ Keval * (IBC.SA2 n p * IBC.vA2 n p) ∧
        (BitEval.evalA2 D a).cost ≤ (4 * Keval) * ((2 ^ n) ^ 4 * (n + p + 1) ^ 4)) ∧
      D.gates.length ≤ Ksz * IBC.SA2 n p ∧
      D.gates.length ≤ Ksz * ((2 ^ n) ^ 4 * (n + p + 1) ^ 3) ∧
      (∀ a, D.eval a = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a) ∧
      Channels.HasDiscardedWorkspaceError
        (cleanV dW (EOps.eval (qWord fun z => D.eval (sel z)) os))
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
      ‖cleanV (dWA dW) (EOps.eval
            (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
            (amp3OpsP dW eR os)) -
          cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
      Channels.DiamondNormLE
        (Channels.conjMap (cleanV (dWA dW) (EOps.eval
            (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
            (amp3OpsP dW eR os))) -
          Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
        ((1 / 2 : ℝ) ^ p)

/-- The canonical numbered output `oE n p` satisfies `GoodA2D`. -/
theorem goodA2D_oE {P_C : IBC.Prog} {Cgen Ksz Keval : ℕ}
    (hGen : ∀ (n p : ℕ) (Uin : IBC.UM n p), AddrP.AdmW n p Uin →
      let D := WireD.oracleCircD n p (rCh n p) Uin
        (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
      IBC.Writes P_C (IBC.inU n p Uin)
        (IBC.serial (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length) D.gates)
        (Cgen * (IBC.SA2 n p * IBC.vA2 n p ^ 2)))
    (hEv : ∀ (n p : ℕ) (Uin : IBC.UM n p), AddrP.AdmW n p Uin →
      let D := WireD.oracleCircD n p (rCh n p) Uin
        (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
      D.gates.length ≤ Ksz * IBC.SA2 n p ∧
      ∀ a, (BitEval.evalA2 D a).val = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a ∧
        (BitEval.evalA2 D a).cost ≤ Keval * (IBC.SA2 n p * IBC.vA2 n p))
    (n p : ℕ) : GoodA2D P_C Cgen Ksz Keval n p (oE n p) := by
  unfold GoodA2D
  refine ⟨WL n p (Prm.J n), AW n p, inferInstance, inferInstance, inferInstance, inferInstance,
    osE n p, selE n p, dWE n p, awE n p, eRE n p, num, num_injective, ?_, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, osE_clausesD_all hGen hEv n p (eRE n p)⟩
  · intro x
    show num x < Fintype.card (XTop n p)
    rw [Enum.card_eq]
    exact num_lt x
  · intro x
    show num x < Fintype.card (CTop n p)
    rw [Enum.card_eq]
    exact num_lt x

/-- `GoodA2D` implies `GoodA1D` for every `n, p : ℕ` and every output `o : QOut`. -/
theorem goodA2D_goodA1D {P_C : IBC.Prog} {Cgen Ksz Keval : ℕ} (n p : ℕ) (o : QOut)
    (h : GoodA2D P_C Cgen Ksz Keval n p o) : GoodA1D P_C Cgen Ksz Keval n p o := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, eR, ν,
    hν, hlt3, hlt, hw0, hw3, hops, hops3, hdata, haddr, hrespW,
    hlk0, hlk, hg, hq, hlk30, -, hg3, hq3, hmem3, hsel, hresp, hlook, hU⟩ := h
  have hw := refined_width_le_qA1 n p
  have haw : OW.width n p (rCh n p) ≤ Fintype.card (CW W (OW.KM n p (rCh n p)) A) := by
    simpa using Fintype.card_le_of_embedding aw
  obtain ⟨-, -, -, hB, hR⟩ := params_le n p
  obtain ⟨m, hm⟩ : ∃ m, n + p + 1 = m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hm23 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm1 (by norm_num)
  obtain ⟨B, hBe⟩ : ∃ B, (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) = B := ⟨_, rfl⟩
  obtain ⟨R, hRe⟩ : ∃ R, rCh n p * Nat.clog 2 (Prm.L n p + 1) = R := ⟨_, rfl⟩
  obtain ⟨Q, hQe⟩ : ∃ Q, qA1 n p = Q := ⟨_, rfl⟩
  rw [hBe] at hB hg hq hg3 hq3 hw
  rw [hRe] at hR hg hg3
  rw [hm] at hB hR
  rw [hQe] at hw
  obtain ⟨M2, hM2⟩ : ∃ M2, m ^ 2 = M2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M3, m ^ 3 = M3 := ⟨_, rfl⟩
  rw [hM2] at hR hm23
  rw [hM3] at hB hm23
  have e32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have e34 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
  have e45 : (2 : ℕ) ^ 45 = 35184372088832 := by norm_num
  have e47 : (2 : ℕ) ^ 47 = 140737488355328 := by norm_num
  have e50 : (2 : ℕ) ^ 50 = 1125899906842624 := by norm_num
  have e52 : (2 : ℕ) ^ 52 = 4503599627370496 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  rw [e32] at hq hw
  rw [e34] at hq3
  rw [e45] at hw
  rw [e50] at hg
  rw [e52] at hg3
  have hG : EOps.gates os ≤ 2 ^ 64 * (n + p + 1) ^ 3 := by rw [hm, hM3, e64]; omega
  have hG3 : EOps.gates (amp3OpsP dW eR os) ≤ 2 ^ 64 * (n + p + 1) ^ 3 := by
    rw [hm, hM3, e64]; omega
  have hC : Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 45 * qA1 n p := by
    rw [hQe, e45]; omega
  have hC3 : Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 47 * qA1 n p := by
    rw [hQe, e47]; omega
  have hWd : OW.width n p (rCh n p) ≤ 2 ^ 45 * qA1 n p := by rw [hQe, e45]; omega
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, eR, ν,
    hν, hlt3, hlt, hw0, hw3, hops, hops3, hdata, haddr, hrespW,
    hlk0, hlk, by omega, hG, hG3, hC, hC3, hWd, hmem3, hsel, hresp, hlook, fun U Uin hU' => ?_⟩
  obtain ⟨hW, hbits, hev, hval, hlen, -, hdisc, hclean, hjoint⟩ := hU U Uin hU'
  refine ⟨hW, ?_, hbits, fun a => ⟨(hev a).1, (hev a).2, ?_⟩, hlen, ?_, hval, hdisc, hclean, hjoint⟩
  · calc (P_C.run (IBC.St.init (IBC.inU n p Uin))).cost
        ≤ Cgen * (IBC.SA2 n p * IBC.vA2 n p ^ 2) := hW.2
      _ ≤ Cgen * (16 * ((2 ^ n) ^ 4 * (n + p + 1) ^ 5)) :=
        Nat.mul_le_mul_left Cgen (IBC.SA2_mul_vA2_sq_le_A1 n p)
      _ = (16 * Cgen) * ((2 ^ n) ^ 4 * (n + p + 1) ^ 5) := by ring
  · calc (BitEval.evalA2 _ a).cost
        ≤ Keval * (IBC.SA2 n p * IBC.vA2 n p) := (hev a).2
      _ ≤ Keval * (4 * ((2 ^ n) ^ 4 * (n + p + 1) ^ 4)) :=
        Nat.mul_le_mul_left Keval (IBC.SA2_mul_vA2_le_A1 n p)
      _ = (4 * Keval) * ((2 ^ n) ^ 4 * (n + p + 1) ^ 4) := by ring
  · exact hlen.trans (Nat.mul_le_mul_left Ksz (IBC.SA2_le_A1 n p))

/-- **Unified Theorem A.2 endpoint**: one fixed classical `IBC.Prog` `P_C` for `WireD.oracleCircD`
AND one fixed uniform polynomial-time quantum-circuit generator `UniformQGen (GoodA2D P_C ...)`
whose proof witnesses the same numbered quantum circuit `oE n p` (the exported `UniformQGen`
type existentially quantifies the emitted circuit), for every `n, p : ℕ` (including
`n = 0`) under `Prm.tolW n p`. -/
theorem refined_wire_gen_D :
    ∃ (P_C : IBC.Prog) (Cgen Ksz Keval : ℕ), UniformQGen (GoodA2D P_C Cgen Ksz Keval) := by
  obtain ⟨P_C, Cgen, hGen⟩ := IBC.D11G.genA2_time_oracleCircD_all_n
  obtain ⟨Ksz, Keval, hEv⟩ := BitEval.evalA2_bound_oracleCircD_all_n
  obtain ⟨P_Q, Cq, kq, hPQ⟩ := genA2_machine_final
  refine ⟨P_C, Cgen, Ksz, Keval, P_Q, Cq, kq, fun n p => ?_⟩
  refine ⟨(genA2 cmD1 n p).val, ?_, genA2_code_lt cmD1 n p, hPQ n p⟩
  rw [genA2, genA2G_val]
  exact goodA2D_oE hGen hEv n p

/-- **Unified Theorem A.1 endpoint**: one fixed classical `IBC.Prog` `P_C` for `WireD.oracleCircD`
AND one fixed uniform polynomial-time quantum-circuit generator `UniformQGen (GoodA1D P_C ...)`
whose proof witnesses the same numbered quantum circuit `oE n p` (the exported `UniformQGen`
type existentially quantifies the emitted circuit), for every `n, p : ℕ` (including
`n = 0`) under `Prm.tolW n p`. -/
theorem thm_main_gen_D :
    ∃ (P_C : IBC.Prog) (Cgen Ksz Keval : ℕ), UniformQGen (GoodA1D P_C Cgen Ksz Keval) := by
  obtain ⟨P_C, Cgen, Ksz, Keval, hA2⟩ := refined_wire_gen_D
  exact ⟨P_C, Cgen, Ksz, Keval, hA2.mono (goodA2D_goodA1D (P_C := P_C) (Cgen := Cgen)
    (Ksz := Ksz) (Keval := Keval))⟩

/-- **Coordinate-wise `τ / (2N)` and certified-dense-input wrapper** on `GoodA2D`: extracts the
circuit-layout witnesses (`os, sel, dW, aw, eR, ν`) and proves that every input meeting the
`τ / (2N)` coordinate promise or the `2^{-inExp}` entrywise grid promise (in particular
`Prm.roundedInput n p U`) satisfies the input-dependent classical writing (`IBC.Writes`),
indexed evaluation (`BitEval.evalBits`), and one-call/three-call quantum accuracy clauses of `GoodA2D`. -/
theorem goodA2D_coord_and_dense {P_C : IBC.Prog} {Cgen Ksz Keval n p : ℕ} {o : QOut}
    (h : GoodA2D P_C Cgen Ksz Keval n p o) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A)
      (eR : RIn dW ≃ Fin (rk dW)) (ν : CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW → ℕ),
      o.ops = os.map (EOp.num (ν ∘ Sum.inl)) ∧ o.ops3 = (amp3OpsP dW eR os).map (EOp.num ν) ∧
      o.data = List.ofFn (fun j => ν (Sum.inl (dW j))) ∧
      o.addrIn = List.ofFn (fun u => ν (Sum.inl (aw u))) ∧
      o.resp = ν (Sum.inl (respW W (OW.KM n p (rCh n p)) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ),
        let Report (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) : Prop :=
          let D := WireD.oracleCircD n p (rCh n p) Uin
            (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
          IBC.Writes P_C (IBC.inU n p Uin)
            (IBC.serial (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length) D.gates)
            (Cgen * (IBC.SA2 n p * IBC.vA2 n p ^ 2)) ∧
          (∀ a, BitEval.evalBits (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length)
            D.gates.length (List.ofFn a) (P_C.run (IBC.St.init (IBC.inU n p Uin))).val.out =
              BitEval.evalA2 D a) ∧
          (∀ a, (BitEval.evalA2 D a).val = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a ∧
            (BitEval.evalA2 D a).cost ≤ Keval * (IBC.SA2 n p * IBC.vA2 n p)) ∧
          (∀ a, D.eval a = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a) ∧
          D.gates.length ≤ Ksz * IBC.SA2 n p ∧
          Channels.HasDiscardedWorkspaceError
            (cleanV dW (EOps.eval (qWord fun z => D.eval (sel z)) os))
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
          ‖cleanV (dWA dW) (EOps.eval
                (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
                (amp3OpsP dW eR os)) -
              cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
          Channels.DiamondNormLE
            (Channels.conjMap (cleanV (dWA dW) (EOps.eval
                (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
                (amp3OpsP dW eR os))) -
              Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
            ((1 / 2 : ℝ) ^ p)
        (∀ (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
          (∀ i j,
            |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
              Prm.tauMs n p / (2 * 2 ^ n) ∧
            |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
              Prm.tauMs n p / (2 * 2 ^ n)) → Report Uin) ∧
        (∀ (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
          (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
            (1 / 2 : ℝ) ^ (Prm.inExp n p)) →
          Prm.CertifiedDenseInput n p U Uin ∧ Report Uin) ∧
        Prm.CertifiedDenseInput n p U (Prm.roundedInput n p U) ∧
          Report (Prm.roundedInput n p U) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, eR, ν,
    -, -, -, -, -, hops, hops3, hdata, haddr, hrespW,
    -, -, -, -, -, -, -, -, -, -, -, -, hU⟩ := h
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, eR, ν, hops, hops3, hdata, haddr, hrespW, fun U => ?_⟩
  have hOp : ∀ (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
      let D := WireD.oracleCircD n p (rCh n p) Uin
        (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
      IBC.Writes P_C (IBC.inU n p Uin)
        (IBC.serial (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length) D.gates)
        (Cgen * (IBC.SA2 n p * IBC.vA2 n p ^ 2)) ∧
      (∀ a, BitEval.evalBits (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length)
        D.gates.length (List.ofFn a) (P_C.run (IBC.St.init (IBC.inU n p Uin))).val.out =
          BitEval.evalA2 D a) ∧
      (∀ a, (BitEval.evalA2 D a).val = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a ∧
        (BitEval.evalA2 D a).cost ≤ Keval * (IBC.SA2 n p * IBC.vA2 n p)) ∧
      (∀ a, D.eval a = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a) ∧
      D.gates.length ≤ Ksz * IBC.SA2 n p ∧
      Channels.HasDiscardedWorkspaceError
        (cleanV dW (EOps.eval (qWord fun z => D.eval (sel z)) os))
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
      ‖cleanV (dWA dW) (EOps.eval
            (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
            (amp3OpsP dW eR os)) -
          cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
      Channels.DiamondNormLE
        (Channels.conjMap (cleanV (dWA dW) (EOps.eval
            (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
            (amp3OpsP dW eR os))) -
          Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
        ((1 / 2 : ℝ) ^ p) := by
    intro Uin hU'
    obtain ⟨h1, h2, h3, h4, h5, -, h6, h7, h8⟩ := hU U Uin hU'
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨fun Uin hc => hOp Uin
      ((Prm.coordinate_paper_operator (U := U) (X := Uin) hc).1.trans (Prm.tauMs_le_tolW n p)),
    fun Y grid => ?_, ?_⟩
  · have cert := Prm.certify_dense_input grid
    exact ⟨cert, hOp Y (cert.paper_operator.trans (Prm.tauMs_le_tolW n p))⟩
  · have cert := Prm.roundedInput_certified n p U
    exact ⟨cert, hOp (Prm.roundedInput n p U) (cert.paper_operator.trans (Prm.tauMs_le_tolW n p))⟩

/-- **Fixed-accuracy uniform Theorem A.1 endpoint under the general operator-norm promise
`Prm.tolW n p` (`O_p(N^3 (n + 1)^4)`, all `n : ℕ`)**: one fixed quantum-circuit generator `P_Q`
(writing `o` in time `Cq * (n + p + 1)^kq` independently of `U`) and one fixed classical
oracle-circuit generator `P_C` such that for every fixed `p : ℕ` and every `n : ℕ`, whenever
`‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolW n p`, `P_C` writes `WireD.oracleCircD` in
`O_p(N^3 (n + 1)^4)` indexed bit operations, single-bit evaluation costs `O_p(N^3 (n + 1)^4)`,
and Boolean circuit size is `O_p(N^3 (n + 1)^2)`, together with all Theorem A.1 quantum bounds. -/
theorem thm_main_gen_D_fixed_p_tolW :
    ∃ (P_Q P_C : IBC.Prog) (Cq kq : ℕ), ∀ p : ℕ, ∃ Cgen_p Ksz_p Keval_p : ℕ, ∀ n : ℕ,
    ∃ (o : QOut),
      (∀ x ∈ o.code, x < 2 ^ wQ n p) ∧
      IBC.Writes P_Q (IBC.Input.ofLists [(n : ℤ), (p : ℤ)] []) (IBC.serN (wQ n p) o.code)
        (Cq * (n + p + 1) ^ kq) ∧
      ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
        (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
        (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
          Fin (OW.width n p (rCh n p)) → ZMod 2)
        (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
        (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A)
        (eR : RIn dW ≃ Fin (rk dW)) (ν : CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW → ℕ),
        Function.Injective ν ∧ (∀ x, ν x < o.width3) ∧ (∀ x, ν (Sum.inl x) < o.width) ∧
        o.width = Fintype.card (CW W (OW.KM n p (rCh n p)) A) ∧
        o.width3 = Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ∧
        o.ops = os.map (EOp.num (ν ∘ Sum.inl)) ∧ o.ops3 = (amp3OpsP dW eR os).map (EOp.num ν) ∧
        o.data = List.ofFn (fun j => ν (Sum.inl (dW j))) ∧
        o.addrIn = List.ofFn (fun u => ν (Sum.inl (aw u))) ∧
        o.resp = ν (Sum.inl (respW W (OW.KM n p (rCh n p)) A)) ∧
        EOps.looks os = 26 * Prm.J n + 106 ∧
        EOps.looks os ≤ 4680 * n + 106 ∧
        EOps.looks (amp3OpsP dW eR os) = 3 * EOps.looks os ∧
        EOps.gates os ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
        EOps.gates (amp3OpsP dW eR os) ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
        Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 45 * qA1 n p ∧
        Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 47 * qA1 n p ∧
        OW.width n p (rCh n p) ≤ 2 ^ 45 * qA1 n p ∧
        (∀ o ∈ amp3OpsP dW eR os, (∃ e, o = EOp.g e) ∨
          ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
        (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
          sel (addrOf x) u = x (aw u)) ∧
        (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
        (∀ o ∈ os, (∃ e, o = EOp.g e) ∨
          o = EOp.look () (respEmb W (OW.KM n p (rCh n p)) A)) ∧
        ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
          (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
          ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
            Prm.tolW n p →
          let D := WireD.oracleCircD n p (rCh n p) Uin
            (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
          IBC.Writes P_C (IBC.inU n p Uin)
            (IBC.serial (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length) D.gates)
            (Cgen_p * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) ∧
          (∀ a, BitEval.evalBits (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length)
            D.gates.length (List.ofFn a) (P_C.run (IBC.St.init (IBC.inU n p Uin))).val.out =
              BitEval.evalA2 D a) ∧
          (∀ a, (BitEval.evalA2 D a).val = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a ∧
            (BitEval.evalA2 D a).cost ≤ Keval_p * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) ∧
          (∀ a, D.eval a = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a) ∧
          D.gates.length ≤ Ksz_p * ((2 ^ n) ^ 3 * (n + 1) ^ 2) ∧
          Channels.HasDiscardedWorkspaceError
            (cleanV dW (EOps.eval (qWord fun z => D.eval (sel z)) os))
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
          ‖cleanV (dWA dW) (EOps.eval
                (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
                (amp3OpsP dW eR os)) -
              cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
          Channels.DiamondNormLE
            (Channels.conjMap (cleanV (dWA dW) (EOps.eval
                (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
                (amp3OpsP dW eR os))) -
              Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
            ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨P_C, Cgen, Ksz, Keval, P_Q, Cq, kq, hQ⟩ := thm_main_gen_D
  refine ⟨P_Q, P_C, Cq, kq, fun p => ?_⟩
  refine ⟨Cgen * (16 * (p + 1) ^ 5),
    Ksz * ((p + 1) ^ 3),
    Keval * (4 * (p + 1) ^ 4), fun n => ?_⟩
  obtain ⟨o, hA1, hcode, hPQ⟩ := hQ n p
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, eR, ν,
    hν, hlt3, hlt, hw0, hw3, hops, hops3, hdata, haddr, hrespW,
    hlkEq, hlk, hlk3, hG, hG3, hC, hC3, hWd, hamp, hsel, hresp, hlook, hU⟩ := hA1
  refine ⟨o, hcode, hPQ, W, A, iW, jW, iA, jA, os, sel, dW, aw, eR, ν,
    hν, hlt3, hlt, hw0, hw3, hops, hops3, hdata, haddr, hrespW,
    hlkEq, hlk, hlk3, hG, hG3, hC, hC3, hWd, hamp, hsel, hresp, hlook, fun U Uin hOp => ?_⟩
  obtain ⟨hW, -, hbits, hev, hlen, -, hval, hdisc, hclean, hjoint⟩ := hU U Uin hOp
  refine ⟨⟨hW.1, ?_⟩, hbits, fun a => ⟨(hev a).1, ?_⟩, hval, ?_, hdisc, hclean, hjoint⟩
  · calc (P_C.run (IBC.St.init (IBC.inU n p Uin))).cost
        ≤ Cgen * (IBC.SA2 n p * IBC.vA2 n p ^ 2) := hW.2
      _ ≤ Cgen * (16 * (p + 1) ^ 5 * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) :=
        Nat.mul_le_mul_left Cgen (IBC.SA2_mul_vA2_sq_le_fixed_p n p)
      _ = Cgen * (16 * (p + 1) ^ 5) * ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by ring
  · calc (BitEval.evalA2 _ a).cost
        ≤ Keval * (IBC.SA2 n p * IBC.vA2 n p) := (hev a).2.1
      _ ≤ Keval * (4 * (p + 1) ^ 4 * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) :=
        Nat.mul_le_mul_left Keval (IBC.SA2_mul_vA2_le_fixed_p n p)
      _ = Keval * (4 * (p + 1) ^ 4) * ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by ring
  · calc (WireD.oracleCircD n p (rCh n p) Uin (WireBA.termSlotA n p (rCh n p))
          (WireBA.colSlotA n p (rCh n p))).gates.length
        ≤ Ksz * IBC.SA2 n p := hlen
      _ ≤ Ksz * ((p + 1) ^ 3 * ((2 ^ n) ^ 3 * (n + 1) ^ 2)) :=
        Nat.mul_le_mul_left Ksz (IBC.SA2_le_fixed_p n p)
      _ = Ksz * ((p + 1) ^ 3) * ((2 ^ n) ^ 3 * (n + 1) ^ 2) := by ring

/-- **Fixed-accuracy uniform Theorem A.1 endpoint (`O_p(N^3 (n + 1)^4)`, all `n : ℕ`)**:
one fixed quantum-circuit generator `P_Q` (writing `o` in time `Cq * (n + p + 1)^kq` independently
of `U`) and one fixed classical oracle-circuit generator `P_C` such that for every fixed `p : ℕ`
and every `n : ℕ`, at the `τ / (2N)` coordinate promise, `P_C` writes `WireD.oracleCircD` in
`O_p(N^3 (n + 1)^4)` indexed bit operations, single-bit evaluation costs `O_p(N^3 (n + 1)^4)`,
and Boolean circuit size is `O_p(N^3 (n + 1)^2)`, together with all Theorem A.1 quantum bounds. -/
theorem thm_main_gen_D_fixed_p :
    ∃ (P_Q P_C : IBC.Prog) (Cq kq : ℕ), ∀ p : ℕ, ∃ Cgen_p Ksz_p Keval_p : ℕ, ∀ n : ℕ,
    ∃ (o : QOut),
      (∀ x ∈ o.code, x < 2 ^ wQ n p) ∧
      IBC.Writes P_Q (IBC.Input.ofLists [(n : ℤ), (p : ℤ)] []) (IBC.serN (wQ n p) o.code)
        (Cq * (n + p + 1) ^ kq) ∧
      ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
        (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
        (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
          Fin (OW.width n p (rCh n p)) → ZMod 2)
        (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
        (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A)
        (eR : RIn dW ≃ Fin (rk dW)) (ν : CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW → ℕ),
        Function.Injective ν ∧ (∀ x, ν x < o.width3) ∧ (∀ x, ν (Sum.inl x) < o.width) ∧
        o.width = Fintype.card (CW W (OW.KM n p (rCh n p)) A) ∧
        o.width3 = Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ∧
        o.ops = os.map (EOp.num (ν ∘ Sum.inl)) ∧ o.ops3 = (amp3OpsP dW eR os).map (EOp.num ν) ∧
        o.data = List.ofFn (fun j => ν (Sum.inl (dW j))) ∧
        o.addrIn = List.ofFn (fun u => ν (Sum.inl (aw u))) ∧
        o.resp = ν (Sum.inl (respW W (OW.KM n p (rCh n p)) A)) ∧
        EOps.looks os = 26 * Prm.J n + 106 ∧
        EOps.looks os ≤ 4680 * n + 106 ∧
        EOps.looks (amp3OpsP dW eR os) = 3 * EOps.looks os ∧
        EOps.gates os ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
        EOps.gates (amp3OpsP dW eR os) ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
        Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 45 * qA1 n p ∧
        Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 47 * qA1 n p ∧
        OW.width n p (rCh n p) ≤ 2 ^ 45 * qA1 n p ∧
        (∀ o ∈ amp3OpsP dW eR os, (∃ e, o = EOp.g e) ∨
          ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
        (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
          sel (addrOf x) u = x (aw u)) ∧
        (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
        (∀ o ∈ os, (∃ e, o = EOp.g e) ∨
          o = EOp.look () (respEmb W (OW.KM n p (rCh n p)) A)) ∧
        ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
          (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
          (∀ i j,
            |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
              Prm.tauMs n p / (2 * 2 ^ n) ∧
            |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
              Prm.tauMs n p / (2 * 2 ^ n)) →
          let D := WireD.oracleCircD n p (rCh n p) Uin
            (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
          IBC.Writes P_C (IBC.inU n p Uin)
            (IBC.serial (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length) D.gates)
            (Cgen_p * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) ∧
          (∀ a, BitEval.evalBits (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length)
            D.gates.length (List.ofFn a) (P_C.run (IBC.St.init (IBC.inU n p Uin))).val.out =
              BitEval.evalA2 D a) ∧
          (∀ a, (BitEval.evalA2 D a).val = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a ∧
            (BitEval.evalA2 D a).cost ≤ Keval_p * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) ∧
          (∀ a, D.eval a = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a) ∧
          D.gates.length ≤ Ksz_p * ((2 ^ n) ^ 3 * (n + 1) ^ 2) ∧
          Channels.HasDiscardedWorkspaceError
            (cleanV dW (EOps.eval (qWord fun z => D.eval (sel z)) os))
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
          ‖cleanV (dWA dW) (EOps.eval
                (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
                (amp3OpsP dW eR os)) -
              cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
          Channels.DiamondNormLE
            (Channels.conjMap (cleanV (dWA dW) (EOps.eval
                (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
                (amp3OpsP dW eR os))) -
              Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
            ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨P_Q, P_C, Cq, kq, hP⟩ := thm_main_gen_D_fixed_p_tolW
  refine ⟨P_Q, P_C, Cq, kq, fun p => ?_⟩
  obtain ⟨Cgen_p, Ksz_p, Keval_p, hN⟩ := hP p
  refine ⟨Cgen_p, Ksz_p, Keval_p, fun n => ?_⟩
  obtain ⟨o, hcode, hPQ, W, A, iW, jW, iA, jA, os, sel, dW, aw, eR, ν,
    hν, hlt3, hlt, hw0, hw3, hops, hops3, hdata, haddr, hrespW,
    hlkEq, hlk, hlk3, hG, hG3, hC, hC3, hWd, hamp, hsel, hresp, hlook, hU⟩ := hN n
  exact ⟨o, hcode, hPQ, W, A, iW, jW, iA, jA, os, sel, dW, aw, eR, ν,
    hν, hlt3, hlt, hw0, hw3, hops, hops3, hdata, haddr, hrespW,
    hlkEq, hlk, hlk3, hG, hG3, hC, hC3, hWd, hamp, hsel, hresp, hlook, fun U Uin hcoord =>
      hU U Uin ((Prm.coordinate_paper_operator (U := U) (X := Uin) hcoord).1.trans
        (Prm.tauMs_le_tolW n p))⟩

/-- **Fixed-accuracy evaluation of the deterministic oracle at one address
(`O_p(N^3 (n + 1)^3)`, all `n : ℕ`)**: there is a classical program `P_C` such that for every
fixed `p : ℕ` there is a constant `C_p` such that for every `n : ℕ`, every input `Uin` satisfying
the operator-norm promise `AddrP.AdmW n p Uin` and every oracle address `a`, with
`D = WireD.oracleCircD n p (rCh n p) Uin ...`, evaluating at `a` the bit list output by `P_C`
gives `BitEval.evalA2 D a` (the counted evaluation at `a` of the serialized gate list of `D`),
which returns the oracle bit `Bin.OWA.oracleBitWireA n p (rCh n p) Uin a` at cost at most
`C_p * (2 ^ n) ^ 3 * (n + 1) ^ 3`. The statement has no writing clause. For one compiler `P_C`
that writes the complete gate list in `O_p(N^3 (n + 1)^4)` (the bound of
`thm_main_gen_D_fixed_p_tolW`) and has this evaluation bound, see
`thm_main_gen_D_fixed_p_joint`. -/
theorem thm_main_gen_D_eval_fixed_p :
    ∃ P_C : IBC.Prog, ∀ p : ℕ, ∃ C_p : ℕ, ∀ (n : ℕ)
      (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      AddrP.AdmW n p Uin →
      let D := WireD.oracleCircD n p (rCh n p) Uin
        (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
      ∀ a, BitEval.evalBits (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length)
          D.gates.length (List.ofFn a) (P_C.run (IBC.St.init (IBC.inU n p Uin))).val.out =
            BitEval.evalA2 D a ∧
        (BitEval.evalA2 D a).val = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a ∧
        (BitEval.evalA2 D a).cost ≤ C_p * (2 ^ n) ^ 3 * (n + 1) ^ 3 := by
  obtain ⟨P_C, Cgen, Ksz, Keval, P_Q, Cq, kq, hQ⟩ := thm_main_gen_D
  refine ⟨P_C, fun p => ⟨Keval * (4 * (p + 1) ^ 4), fun n Uin hA => ?_⟩⟩
  obtain ⟨U, hOp⟩ := hA
  obtain ⟨o, hA1, -, -⟩ := hQ n p
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, eR, ν,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hU⟩ := hA1
  obtain ⟨-, -, hbits, hev, -⟩ := hU U Uin hOp
  refine fun a => ⟨hbits a, (hev a).1, ?_⟩
  calc (BitEval.evalA2 _ a).cost
      ≤ Keval * (IBC.SA2 n p * IBC.vA2 n p) := (hev a).2.1
    _ ≤ Keval * (4 * (p + 1) ^ 4 * ((2 ^ n) ^ 3 * (n + 1) ^ 3)) :=
        Nat.mul_le_mul_left Keval (IBC.SA2_mul_vA2_le_fixed_p_sharp n p)
    _ = Keval * (4 * (p + 1) ^ 4) * (2 ^ n) ^ 3 * (n + 1) ^ 3 := by ring

end UniformEndpointsD

end GenA2

end RS

end Refined

end LinearQuerySynthesis
