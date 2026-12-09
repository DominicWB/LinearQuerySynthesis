/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.FlaggedTermF` (`unampTF`, `termCF`, `queries_unampTF`, `queries_termCF`, `isUnitary_unampTF`, `isUnitary_termCF`, ...). -/
import LinearQuerySynthesis.TerminalCircuitF
import LinearQuerySynthesis.RandomSubcubic.FixedTerminal

/-! # Theorem J.1: the flagged terminal with a free attenuation and round count -/

/-!

`LinearQuerySynthesis.termCF` fixes the attenuation `termAtt d` (while accepting an arbitrary round
count `q`), and its original error bound `termCF_boundR` specializes to `26` rounds and `d < 256`.
Here the attenuation is also a parameter `a : ℝ`:

* `FreeTerminalF.unampTF F a`, **`FreeTerminalF.termCF F a t₁ t₂ q`**, `queries_termCF`,
  `isUnitary_termCF`, `evalW_termCF`, `termCF_tagsIn`, `unampTF_blockR`;
* **`termCF_boundR`**, `termCF_bound`: the block bounds for every round count `q` with
  `π √d / 2 ≤ q`, at the attenuation `FixedTerminal.atten d q`;
* **`termCF_cutoff`**: every `d ≤ cut` at the public round count `FixedTerminal.rounds cut`
  (the flagged form of `FixedTerminal.cutoff`);
* `termCF_eq`: the package's `termCF` is the instance `a = termAtt d`; `termCF_boundR_26`,
  `termCF_bound_26`: the package's `termCF_boundR`, `termCF_bound` as corollaries.

The registers, the data port, the word functions (`termWordRF`, `termWordF`), the column lemma
(`colTF_ketR`) and the swap are the package's own: they do not mention the attenuation.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis.FreeTerminalF

open Matrix RandomSubcubic

section Circuit

variable {T : Type*} {d L K₁ KW Q B : ℕ} [NeZero d] [NeZero Q] (F : PrepFam KW Q B) (a : ℝ)

/-- The unamplified terminal circuit with the flagged preparation and the explicit gates. -/
noncomputable def unampTF (t₁ t₂ : T) : WCirc T (K₁ + KW) (TRegF d L K₁ KW Q) :=
  .seq (.lift eTF (stdPrepF F codeT t₁ t₂))
    (.seq (.gate (liftR (uRowGateE d L)ᴴ))
      (.seq (.gate ((ctrl fun _ : ExtAF d L K₁ KW Q => attGateE a).submatrix eAF eAF))
        (.gate (permMat tSwapF))))

/-- **The flagged terminal circuit**: `q` rounds of amplification of `unampTF`. -/
noncomputable def termCF (t₁ t₂ : T) : ℕ → WCirc T (K₁ + KW) (TRegF d L K₁ KW Q)
  | 0 => unampTF F a t₁ t₂
  | q + 1 => .seq (termCF t₁ t₂ q) (.seq (.gate (1 - (2 : ℂ) • (tPortMF * tPortMFᴴ)))
      (.seq (unampTF F a t₁ t₂).adj (.seq (.gate (-(1 - (2 : ℂ) • (tPortMF * tPortMFᴴ))))
        (unampTF F a t₁ t₂))))

theorem queries_unampTF (t₁ t₂ : T) :
    (unampTF (d := d) (L := L) (K₁ := K₁) F a t₁ t₂).queries = 2 := by
  simp [unampTF, stdPrepF_queries]

/-- **The terminal query count**: `2(2q+1)`, i.e. `106` at `q = 26`. -/
theorem queries_termCF (t₁ t₂ : T) (q : ℕ) :
    (termCF (d := d) (L := L) (K₁ := K₁) F a t₁ t₂ q).queries = 2 * (2 * q + 1) := by
  induction q with
  | zero => exact queries_unampTF F a t₁ t₂
  | succ q ih => simp [termCF, ih, queries_unampTF]; ring

theorem isUnitary_unampTF (t₁ t₂ : T) :
    (unampTF (d := d) (L := L) (K₁ := K₁) F a t₁ t₂).IsUnitary := by
  refine ⟨WCirc.isUnitary_lift _ (stdPrepF_isUnitary _ _ _ _), liftR_mem_unitaryGroup ?_,
    WCirc.submatrix_equiv_mem_unitaryGroup (ctrl_mem_unitaryGroup fun _ => attGateE_mem _) _,
    permMat_mem_unitaryGroup _⟩
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem (uRowGateE_mem d L)

theorem isUnitary_termCF (t₁ t₂ : T) (q : ℕ) :
    (termCF (d := d) (L := L) (K₁ := K₁) F a t₁ t₂ q).IsUnitary := by
  have hneg : -(1 - (2 : ℂ) • (tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) *
      tPortMFᴴ)) ∈ unitaryGroup _ ℂ := by
    have h := reflection_mem_unitaryGroup (tPortMF_isometry (d := d) (L := L) (K₁ := K₁)
      (KW := KW) (Q := Q))
    rw [mem_unitaryGroup_iff] at h ⊢
    rw [star_neg, neg_mul_neg]; exact h
  induction q with
  | zero => exact isUnitary_unampTF F a t₁ t₂
  | succ q ih =>
    exact ⟨ih, reflection_mem_unitaryGroup tPortMF_isometry, WCirc.isUnitary_adj
      (isUnitary_unampTF F a t₁ t₂), hneg, isUnitary_unampTF F a t₁ t₂⟩

/-- The amplified terminal is `(-G)^q W`. -/
theorem evalW_termCF (G : T → TRegF d L K₁ KW Q → Fin (K₁ + KW) → ZMod 2) (t₁ t₂ : T) (q : ℕ) :
    (termCF F a t₁ t₂ q).evalW G =
      (-groverIterate ((unampTF F a t₁ t₂).evalW G) tPortMF tPortMF) ^ q *
        (unampTF F a t₁ t₂).evalW G := by
  have hU := WCirc.evalW_mem_unitaryGroup G (isUnitary_unampTF (d := d) (L := L) (K₁ := K₁)
    F a t₁ t₂)
  have hUU : (unampTF F a t₁ t₂).evalW G * ((unampTF F a t₁ t₂).evalW G)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using hU.2
  have hround : (unampTF F a t₁ t₂).evalW G * (-(1 - (2 : ℂ) • (tPortMF * tPortMFᴴ))) *
      ((unampTF F a t₁ t₂).evalW G)ᴴ * (1 - (2 : ℂ) • (tPortMF * tPortMFᴴ)) =
      -groverIterate ((unampTF F a t₁ t₂).evalW G) (tPortMF (d := d) (L := L) (K₁ := K₁)
        (KW := KW) (Q := Q)) tPortMF := by
    rw [groverIterate, conjTranspose_mul]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((unampTF F a t₁ t₂).evalW G) (((unampTF F a t₁ t₂).evalW G)ᴴ), hUU,
      Matrix.one_mul]
    module
  induction q with
  | zero => simp [termCF]
  | succ q ih =>
    rw [termCF, WCirc.evalW, WCirc.evalW, WCirc.evalW, WCirc.evalW, WCirc.evalW_adj, ih, pow_succ',
      ← hround]
    simp only [WCirc.evalW, Matrix.mul_assoc]

theorem unampTF_tagsIn (t₁ t₂ : T) :
    (unampTF (d := d) (L := L) (K₁ := K₁) F a t₁ t₂).TagsIn fun t => t = t₁ ∨ t = t₂ :=
  ⟨WCirc.tagsIn_lift _ (stdPrepF_tagsIn _ _ _ _), trivial, trivial, trivial⟩

theorem termCF_tagsIn (t₁ t₂ : T) (q : ℕ) :
    (termCF (d := d) (L := L) (K₁ := K₁) F a t₁ t₂ q).TagsIn fun t => t = t₁ ∨ t = t₂ := by
  induction q with
  | zero => exact unampTF_tagsIn F a t₁ t₂
  | succ q ih =>
    exact ⟨ih, trivial, WCirc.tagsIn_adj (unampTF_tagsIn F a t₁ t₂), trivial, unampTF_tagsIn F a t₁ t₂⟩


end Circuit

section Bound

variable {T : Type*} [DecidableEq T] {d L K₁ KW Q : ℕ} [NeZero d] [NeZero Q] {B : ℕ} [NeZero B]
  (F : PrepFam KW Q B) (a : ℝ)

omit [DecidableEq T] [NeZero B] in
/-- The row functional of the fixed gates after the column preparation. -/
theorem tRowF_apply (i : Fin d) (r : TRegF d L K₁ KW Q) :
    (permMat tSwapF *
        (ctrl fun _ : ExtAF d L K₁ KW Q => attGateE a).submatrix eAF eAF *
        liftR (uRowGateE d L)ᴴ : Matrix (TRegF d L K₁ KW Q) (TRegF d L K₁ KW Q) ℂ) (tPortF i) r =
      if r.2.1.1 = (i, false) ∧ r.2.2 = scr₀F then
        attGateE a false r.2.1.2 * (uRowGateE d L)ᴴ (Sum.inl 0) r.1 else 0 := by
  rw [Matrix.mul_assoc, permMat_mul_apply, tSwapF_inv, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single (Sum.inl 0)]
  · rw [Finset.sum_eq_single r.2]
    · obtain ⟨r1, ⟨⟨o, at'⟩, sc⟩⟩ := r
      simp only [liftR, Matrix.of_apply, Matrix.submatrix_apply, ctrl_apply, eAF, Equiv.coe_fn_mk,
        ite_true, Prod.mk.injEq, true_and]
      by_cases h : o = (i, false) ∧ sc = scr₀F
      · obtain ⟨rfl, rfl⟩ := h; simp
      · rw [ite_eq_right h, ite_eq_right]
        · simp
        · rintro ⟨h1, h2⟩; exact h ⟨h1.symm, h2.symm⟩
    · intro m2 _ hm2; simp [liftR, hm2]
    · simp
  · intro m1 _ hm1
    refine Finset.sum_eq_zero fun m2 _ => ?_
    simp only [liftR, Matrix.of_apply, Matrix.submatrix_apply, ctrl_apply, eAF, Equiv.coe_fn_mk,
      Prod.mk.injEq]
    rw [ite_eq_right, zero_mul]
    rintro ⟨h1, -⟩; exact hm1 h1.symm
  · simp

/-- **The flagged terminal unamplified block**, from valid records. -/
theorem unampTF_blockR (G : T → TRegF d L K₁ KW Q → Fin (K₁ + KW) → ZMod 2) (t₁ t₂ : T)
    (hKT : 2 * d ≤ 2 ^ K₁) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {rt : Fin d → Recs (Fin d ⊕ Unit)} (hv : ∀ j, (rt j).Valid Q B)
    (h₁ : ∀ (j : Fin d) (t : Fin Q), G t₁ (Sum.inl j, (((0, false), false),
      ((0, (0, 0)), (t, false)))) = wordF₁ F codeT (rt j) lgT t)
    (h₂ : ∀ (j : Fin d) (x : Fin d ⊕ Unit), G t₂ (Sum.inl j, (((0, false), false),
      ((codeT (d := d) (K₁ := K₁) (lgT x), (0, 0)), (0, false)))) =
      wordF₂ F decT (rt j) (codeT (d := d) (K₁ := K₁) (lgT x))) :
    (tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))ᴴ * (unampTF F a t₁ t₂).evalW G *
        tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) =
      ((a : ℝ) : ℂ) • (rowCtrl (fun (_ : Fin d) (_ : Fin d) => ((Real.sqrt d : ℝ) : ℂ)⁻¹) *
        colCtrl (fun j i => recAmp Q B (rt j) (Sum.inl i))) := by
  rw [tPortMF, basisEmb_compress, rowCtrl_mul_colCtrl]
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hW : (unampTF (d := d) (L := L) (K₁ := K₁) F a t₁ t₂).evalW G =
      (permMat tSwapF *
        (ctrl fun _ : ExtAF d L K₁ KW Q => attGateE a).submatrix eAF eAF *
        liftR (uRowGateE d L)ᴴ : Matrix (TRegF d L K₁ KW Q) (TRegF d L K₁ KW Q) ℂ) *
        (WCirc.lift eTF (stdPrepF F codeT t₁ t₂)).evalW G := by
    simp only [unampTF, WCirc.evalW]
  rw [hW]
  refine (mul_ket_apply' _ (tPortF i) (tPortF j)).symm.trans ?_
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [colTF_ketR F G t₁ t₂ hKT j (hv j) (h₁ j) (h₂ j), tRowF_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single (Sum.inl i)]
  · simp only [lgT, and_self, ite_true, attGateE_ff ha0 ha1, uRowGateE_adj_apply]
    ring
  · intro x _ hx
    rw [ite_eq_right, zero_mul]
    rintro ⟨h, -⟩
    apply hx
    rcases x with i' | u
    · simp only [lgT, Prod.mk.injEq, and_true] at h; rw [h]
    · simp [lgT] at h
  · simp


/-- **The flagged terminal bound from records, every round count**: as
`LinearQuerySynthesis.termCF_boundR`, with `q` rounds and the attenuation `atten d q`, for every
`d` with `π √d / 2 ≤ q`. -/
theorem termCF_boundR (hd1 : 1 ≤ d) (q : ℕ) (hq : Real.pi * Real.sqrt d / 2 ≤ q)
    {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) (hKT : 2 * d ≤ 2 ^ K₁)
    {rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)}
    (hv : ∀ j, (rt (Sum.inl j)).Valid Q B) {ν : ℝ} (hν : 0 ≤ ν)
    (hacc : ∀ j, ∑ i, ‖recAmp Q B (rt (Sum.inl j)) (Sum.inl i) - U i j / 2‖ ^ 2 ≤ ν ^ 2)
    {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))ᴴ *
        (termCF F (FixedTerminal.atten d q) t₁ t₂ q).evalW (termWordRF F rt t₁ t₂) *
        tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) - U‖ ≤ ampLip q * ν := by
  obtain ⟨-, -, ha0, ha1⟩ := terminal_amplitude hd1 hq
  have hW := WCirc.evalW_mem_unitaryGroup
    (termWordRF (L := L) (K₁ := K₁) (KW := KW) (Q := Q) F rt t₁ t₂)
    (isUnitary_unampTF (d := d) (L := L) (K₁ := K₁) F (FixedTerminal.atten d q) t₁ t₂)
  have hB := unampTF_blockR F (FixedTerminal.atten d q)
    (termWordRF (L := L) (K₁ := K₁) (KW := KW) (Q := Q) F rt t₁ t₂)
    t₁ t₂ hKT ha0.le ha1 (rt := fun j => rt (Sum.inl j)) hv
    (fun j t => by simp only [termWordRF, ite_true])
    (fun j x => by simp only [termWordRF, ite_eq_right ht.symm, ite_true])
  rw [evalW_termCF, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (tPortMF (d := d) (L := L)
    (K₁ := K₁) (KW := KW) (Q := Q)), Matrix.mul_assoc (tPortMF (d := d) (L := L) (K₁ := K₁)
    (KW := KW) (Q := Q))ᴴ]
  have h := terminal_circuit_error (q := q) hd1 hU hq hW tPortMF_isometry tPortMF_isometry
    (b := fun j i => recAmp Q B (rt (Sum.inl j)) (Sum.inl i)) (ν₁ := ν) (ν₂ := 0) (ν₃ := 0)
    (r := fun (_ : Fin d) (_ : Fin d) => ((Real.sqrt d : ℝ) : ℂ)⁻¹)
    (a' := ((FixedTerminal.atten d q : ℝ) : ℂ))
    (fun j => (sum_inl_le' (fun x => ‖recAmp Q B (rt (Sum.inl j)) x‖ ^ 2)
      fun _ => by positivity).trans (sum_norm_sq_recAmp (hv j)).le) hν hacc
    (fun i => by
      have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have e : ‖(((Real.sqrt d : ℝ) : ℂ))⁻¹‖ ^ 2 = (d : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          inv_pow, Real.sq_sqrt hd'.le]
      simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_inv_cancel₀ hd'.ne'])
    le_rfl (fun i => by simp) (by rw [FixedTerminal.atten, sub_self, norm_zero]) hB
  simpa using h

/-- **The flagged terminal bound, every round count** (with the input precision of Appendix
E.6): as `LinearQuerySynthesis.termCF_bound`. -/
theorem termCF_bound (hd1 : 1 ≤ d) (q : ℕ) (hq : Real.pi * Real.sqrt d / 2 ≤ q)
    {U U' : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hUe : ‖U' - U‖ ≤ e)
    {δ : ℝ} (hδ : 0 < δ) (hKT : 2 * d ≤ 2 ^ K₁) (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q)
    (hBB : 2 * Real.pi / δ ≤ B) {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))ᴴ *
        (termCF F (FixedTerminal.atten d q) t₁ t₂ q).evalW (termWordF F U' t₁ t₂) *
        tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) - U‖ ≤
      ampLip q * (δ + e / 2) := by
  have hX : Fintype.card (Fin d ⊕ Unit) ≤ 2 ^ K₁ := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
  have g := discRecs_tVec_good (Q := Q) (B := B) hU he he1 hUe hδ (q_bound hδ hX hQ) hBB
  unfold termWordF
  exact termCF_boundR F (rt := fun i => discRecs Q B (tVecI U' i)) hd1 q hq hU hKT
    (fun j => (g j).1) (by positivity) (fun j => (g j).2) ht

/-- **The flagged terminal at a public cutoff**: all terminal dimensions `d ≤ cut` share the round
count `FixedTerminal.rounds cut = 2 (√cut + 1)` and the query count; the block error is the
record-column error times `ampLip`. The flagged form of `FixedTerminal.cutoff`. -/
theorem termCF_cutoff (cut : ℕ) (hd : d ≤ cut) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) (hKT : 2 * d ≤ 2 ^ K₁)
    {rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)}
    (hv : ∀ j, (rt (Sum.inl j)).Valid Q B) {ν : ℝ} (hν : 0 ≤ ν)
    (hacc : ∀ j, ∑ i, ‖recAmp Q B (rt (Sum.inl j)) (Sum.inl i) - U i j / 2‖ ^ 2 ≤ ν ^ 2)
    {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    let q := FixedTerminal.rounds cut
    let c := termCF (d := d) (L := L) (K₁ := K₁) F (FixedTerminal.atten d q) t₁ t₂ q
    c.IsUnitary ∧ c.queries = 2 * (2 * q + 1) ∧
      (c.TagsIn fun t => t = t₁ ∨ t = t₂) ∧
      ‖(tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))ᴴ *
          c.evalW (termWordRF F rt t₁ t₂) *
          tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) - U‖ ≤ ampLip q * ν :=
  ⟨isUnitary_termCF _ _ _ _ _, queries_termCF _ _ _ _ _, termCF_tagsIn _ _ _ _ _,
    termCF_boundR F (NeZero.pos d) _ (FixedTerminal.rounds_valid cut hd) hU hKT hv hν hacc ht⟩

end Bound

/-! ### The package's terminal as the instance `a = termAtt d` -/

section Package

variable {T : Type*} {d L K₁ KW Q B : ℕ} [NeZero d] [NeZero Q] (F : PrepFam KW Q B)

theorem unampTF_eq (t₁ t₂ : T) :
    LinearQuerySynthesis.unampTF (d := d) (L := L) (K₁ := K₁) F t₁ t₂ =
      unampTF F (termAtt d) t₁ t₂ := rfl

/-- The package's flagged terminal is the free one at the attenuation `termAtt d`. -/
theorem termCF_eq (t₁ t₂ : T) (q : ℕ) :
    LinearQuerySynthesis.termCF (d := d) (L := L) (K₁ := K₁) F t₁ t₂ q =
      termCF F (termAtt d) t₁ t₂ q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [LinearQuerySynthesis.termCF, termCF, ih]; rfl

theorem termAtt_eq (d : ℕ) : termAtt d = FixedTerminal.atten d 26 := rfl

variable [DecidableEq T] [NeZero B]

/-- The package's `termCF_boundR` (26 rounds, `d < 256`) as a corollary of `termCF_boundR`. -/
theorem termCF_boundR_26 (hd1 : 1 ≤ d) (hd : d < 256) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) (hKT : 2 * d ≤ 2 ^ K₁)
    {rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)}
    (hv : ∀ j, (rt (Sum.inl j)).Valid Q B) {ν : ℝ} (hν : 0 ≤ ν)
    (hacc : ∀ j, ∑ i, ‖recAmp Q B (rt (Sum.inl j)) (Sum.inl i) - U i j / 2‖ ^ 2 ≤ ν ^ 2)
    {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))ᴴ *
        (LinearQuerySynthesis.termCF F t₁ t₂ 26).evalW (termWordRF F rt t₁ t₂) *
        tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) - U‖ ≤ ampLip 26 * ν := by
  rw [termCF_eq, termAtt_eq]
  exact termCF_boundR F hd1 26 (terminal_q26 hd1 hd).1 hU hKT hv hν hacc ht

/-- The package's `termCF_bound` as a corollary of `termCF_bound`. -/
theorem termCF_bound_26 (hd1 : 1 ≤ d) (hd : d < 256) {U U' : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hUe : ‖U' - U‖ ≤ e)
    {δ : ℝ} (hδ : 0 < δ) (hKT : 2 * d ≤ 2 ^ K₁) (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q)
    (hBB : 2 * Real.pi / δ ≤ B) {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))ᴴ *
        (LinearQuerySynthesis.termCF F t₁ t₂ 26).evalW (termWordF F U' t₁ t₂) *
        tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) - U‖ ≤
      ampLip 26 * (δ + e / 2) := by
  rw [termCF_eq, termAtt_eq]
  exact termCF_bound F hd1 26 (terminal_q26 hd1 hd).1 hU he he1 hUe hδ hKT hQ hBB ht

end Package

end LinearQuerySynthesis.FreeTerminalF
