/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.RandomSubcubic.OracleRecords
import LinearQuerySynthesis.RandomSubcubic.QuantumAssembly

/-! # A terminal compiler for any fixed cutoff

The main library fixes its terminal attenuation at 26 rounds. For the
randomised walk the cutoff is a (potentially very large) fixed constant.
Here only the attenuation gate changes; the same registers, column-record
reader, uniform row, and swap are used. The error proof is the general
terminal robustness theorem of the main library, applied to this gate list.
The gate count below counts Boolean oracle queries, not elementary gates.
-/
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
namespace LinearQuerySynthesis.RandomSubcubic.FixedTerminal
open Matrix

noncomputable def atten (d q : ℕ) : ℝ := 2 * Real.sqrt d * Real.sin (Real.pi / (4 * q + 2))

section Circuit
variable {T : Type*} {d L K₁ K₂ Q : ℕ} [NeZero d] [NeZero Q] (B : ℕ) [NeZero B]
variable {att : ℝ}

noncomputable def unamp (att : ℝ) (t₁ t₂ : T) : WCirc T (K₁ + K₂) (TReg d L K₁ K₂ Q) :=
  .seq (.lift eT (stdPrep K₁ K₂ Q B codeT t₁ t₂))
    (.seq (.gate (liftR (uRowGate d L)ᴴ))
      (.seq (.gate ((ctrl fun _ : ExtA d L K₁ K₂ Q => attGate att).submatrix eA eA))
        (.gate (permMat (eTs.trans ((Equiv.prodCongr (Equiv.refl _)
          (decEquiv ⟨Sum.inl, Sum.inl_injective⟩)).trans eTs.symm))))))
noncomputable def amplify (att : ℝ) (t₁ t₂ : T) : ℕ → WCirc T (K₁ + K₂) (TReg d L K₁ K₂ Q)
  | 0 => unamp (att := att) B t₁ t₂
  | q + 1 => .seq (amplify (att := att) t₁ t₂ q) (.seq (.gate (1 - (2 : ℂ) • (tPortM * tPortMᴴ)))
      (.seq (unamp (att := att) B t₁ t₂).adj (.seq (.gate (-(1 - (2 : ℂ) • (tPortM * tPortMᴴ))))
        (unamp (att := att) B t₁ t₂))))

theorem unamp_queries (t₁ t₂ : T) :
    (unamp (att := att) (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B t₁ t₂).queries = 2 := by
  simp [unamp, stdPrep_queries]

/-- **The terminal query count**: `2(2q+1)`, i.e. `106` at `q = 26`. -/
theorem amp_queries (t₁ t₂ : T) (q : ℕ) :
    (amplify (att := att) (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B t₁ t₂ q).queries = 2 * (2 * q + 1) := by
  induction q with
  | zero => exact unamp_queries (att := att) B t₁ t₂
  | succ q ih => simp [amplify, ih, unamp_queries]; ring

theorem unamp_unitary (t₁ t₂ : T) :
    (unamp (att := att) (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B t₁ t₂).IsUnitary := by
  refine ⟨WCirc.isUnitary_lift _ (stdPrep_isUnitary _ _ _), liftR_mem_unitaryGroup ?_,
    WCirc.submatrix_equiv_mem_unitaryGroup (ctrl_mem_unitaryGroup fun _ => attGate_mem _) _,
    permMat_mem_unitaryGroup _⟩
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem uRowGate_mem

theorem amp_unitary (t₁ t₂ : T) (q : ℕ) :
    (amplify (att := att) (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B t₁ t₂ q).IsUnitary := by
  have hneg : -(1 - (2 : ℂ) • (tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) *
      tPortMᴴ)) ∈ unitaryGroup _ ℂ := by
    have h := reflection_mem_unitaryGroup (tPortM_isometry (d := d) (L := L) (K₁ := K₁) (K₂ := K₂)
      (Q := Q))
    rw [mem_unitaryGroup_iff] at h ⊢
    rw [star_neg, neg_mul_neg]; exact h
  induction q with
  | zero => exact unamp_unitary (att := att) B t₁ t₂
  | succ q ih =>
    exact ⟨ih, reflection_mem_unitaryGroup tPortM_isometry, WCirc.isUnitary_adj
      (unamp_unitary (att := att) B t₁ t₂), hneg, unamp_unitary (att := att) B t₁ t₂⟩

/-- The amplified terminal is `(-G)^q W` (as `TermGates.eval_circ`). -/
theorem amp_eval (G : T → TReg d L K₁ K₂ Q → Fin (K₁ + K₂) → ZMod 2) (t₁ t₂ : T) (q : ℕ) :
    (amplify (att := att) B t₁ t₂ q).evalW G = (-groverIterate ((unamp (att := att) B t₁ t₂).evalW G) tPortM tPortM) ^ q *
      (unamp (att := att) B t₁ t₂).evalW G := by
  have hU := WCirc.evalW_mem_unitaryGroup G (unamp_unitary (att := att) (d := d) (L := L) (K₁ := K₁)
    (K₂ := K₂) (Q := Q) B t₁ t₂)
  have hUU : (unamp (att := att) B t₁ t₂).evalW G * ((unamp (att := att) B t₁ t₂).evalW G)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using hU.2
  have hround : (unamp (att := att) B t₁ t₂).evalW G * (-(1 - (2 : ℂ) • (tPortM * tPortMᴴ))) *
      ((unamp (att := att) B t₁ t₂).evalW G)ᴴ * (1 - (2 : ℂ) • (tPortM * tPortMᴴ)) =
      -groverIterate ((unamp (att := att) B t₁ t₂).evalW G) (tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂)
        (Q := Q)) tPortM := by
    rw [groverIterate, conjTranspose_mul]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((unamp (att := att) B t₁ t₂).evalW G) (((unamp (att := att) B t₁ t₂).evalW G)ᴴ), hUU,
      Matrix.one_mul]
    module
  induction q with
  | zero => simp [amplify]
  | succ q ih =>
    rw [amplify, WCirc.evalW, WCirc.evalW, WCirc.evalW, WCirc.evalW, WCirc.evalW_adj, ih, pow_succ',
      ← hround]
    simp only [WCirc.evalW, Matrix.mul_assoc]

end Circuit
section Estimate
variable {T : Type*} [DecidableEq T] {d L K₁ K₂ Q : ℕ} [NeZero d] [NeZero Q] {B : ℕ} [NeZero B]
variable {att : ℝ}

theorem row_apply (att : ℝ) (i : Fin d) (r : TReg d L K₁ K₂ Q) :
    (permMat (eTs.trans ((Equiv.prodCongr (Equiv.refl _)
          (decEquiv ⟨Sum.inl, Sum.inl_injective⟩)).trans eTs.symm)) *
        (ctrl fun _ : ExtA d L K₁ K₂ Q => attGate att).submatrix eA eA *
        liftR (uRowGate d L)ᴴ : Matrix (TReg d L K₁ K₂ Q) (TReg d L K₁ K₂ Q) ℂ) (tPort i) r =
      if r.2.1.1 = (i, false) ∧ r.2.2 = scr₀ then
        attGate att false r.2.1.2 * (uRowGate d L)ᴴ (Sum.inl 0) r.1 else 0 := by
  rw [Matrix.mul_assoc, permMat_mul_apply, tSwap_inv, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single (Sum.inl 0)]
  · rw [Finset.sum_eq_single r.2]
    · obtain ⟨r1, ⟨⟨o, at'⟩, sc⟩⟩ := r
      simp only [liftR, Matrix.of_apply, Matrix.submatrix_apply, ctrl_apply, eA, Equiv.coe_fn_mk,
        ite_true, Prod.mk.injEq, true_and]
      by_cases h : o = (i, false) ∧ sc = scr₀
      · obtain ⟨rfl, rfl⟩ := h; simp
      · rw [ite_eq_right h, ite_eq_right]
        · simp
        · rintro ⟨h1, h2⟩; exact h ⟨h1.symm, h2.symm⟩
    · intro m2 _ hm2; simp [liftR, hm2]
    · simp
  · intro m1 _ hm1
    refine Finset.sum_eq_zero fun m2 _ => ?_
    simp only [liftR, Matrix.of_apply, Matrix.submatrix_apply, ctrl_apply, eA, Equiv.coe_fn_mk,
      Prod.mk.injEq]
    rw [ite_eq_right, zero_mul]
    rintro ⟨h1, -⟩; exact hm1 h1.symm
  · simp
theorem unamp_block (att : ℝ) (G : T → TReg d L K₁ K₂ Q → Fin (K₁ + K₂) → ZMod 2) (t₁ t₂ : T)
    (hKT : 2 * d ≤ 2 ^ K₁) (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂)
    (ha0 : 0 ≤ att) (ha1 : att ≤ 1)
    {rt : Fin d → Recs (Fin d ⊕ Unit)} (hv : ∀ j, (rt j).Valid Q B)
    (h₁ : ∀ (j : Fin d) (t : Fin Q), G t₁ (Sum.inl j, (((0, false), false), ((0, (0, 0)), t))) =
      wordR₁ K₁ K₂ Q B codeT (rt j) lgT t)
    (h₂ : ∀ (j : Fin d) (x : Fin d ⊕ Unit), G t₂ (Sum.inl j, (((0, false), false),
      ((codeT (d := d) (K₁ := K₁) (lgT x), (0, 0)), 0))) =
      wordR₂ K₁ K₂ Q B decT (rt j) (codeT (d := d) (K₁ := K₁) (lgT x))) :
    (tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q))ᴴ * (unamp (att := att) B t₁ t₂).evalW G *
        tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) =
      ((att : ℝ) : ℂ) • (rowCtrl (fun (_ : Fin d) (_ : Fin d) => ((Real.sqrt d : ℝ) : ℂ)⁻¹) *
        colCtrl (fun j i => recAmp Q B (rt j) (Sum.inl i))) := by
  rw [tPortM, basisEmb_compress, rowCtrl_mul_colCtrl]
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hW : (unamp (att := att) (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B t₁ t₂).evalW G =
      (permMat (eTs.trans ((Equiv.prodCongr (Equiv.refl _)
          (decEquiv ⟨Sum.inl, Sum.inl_injective⟩)).trans eTs.symm)) *
        (ctrl fun _ : ExtA d L K₁ K₂ Q => attGate att).submatrix eA eA *
        liftR (uRowGate d L)ᴴ : Matrix (TReg d L K₁ K₂ Q) (TReg d L K₁ K₂ Q) ℂ) *
        (WCirc.lift eT (stdPrep K₁ K₂ Q B codeT t₁ t₂)).evalW G := by
    simp only [unamp, WCirc.evalW]
  rw [hW]
  refine (mul_ket_apply' _ (tPort i) (tPort j)).symm.trans ?_
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [colT_ketR G t₁ t₂ hKT hrec j (hv j) (h₁ j) (h₂ j), row_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single (Sum.inl i)]
  · simp only [lgT, and_self, ite_true, attGate_ff ha0 ha1, uRowGate_adj_apply]
    ring
  · intro x _ hx
    rw [ite_eq_right, zero_mul]
    rintro ⟨h, -⟩
    apply hx
    rcases x with i' | u
    · simp only [lgT, Prod.mk.injEq, and_true] at h; rw [h]
    · simp [lgT] at h
  · simp
theorem record_error (hd1 : 1 ≤ d) (q : ℕ) (hq : Real.pi * Real.sqrt d / 2 ≤ q) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) (hKT : 2 * d ≤ 2 ^ K₁)
    (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) {rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)}
    (hv : ∀ j, (rt (Sum.inl j)).Valid Q B) {ν : ℝ} (hν : 0 ≤ ν)
    (hacc : ∀ j, ∑ i, ‖recAmp Q B (rt (Sum.inl j)) (Sum.inl i) - U i j / 2‖ ^ 2 ≤ ν ^ 2)
    {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q))ᴴ *
        (amplify (att := atten d q) B t₁ t₂ q).evalW (termWordR B rt t₁ t₂) *
        tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) - U‖ ≤ ampLip q * ν := by
  obtain ⟨-, -, ha0, ha1⟩ := terminal_amplitude hd1 hq
  have hW := WCirc.evalW_mem_unitaryGroup
    (termWordR (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B rt t₁ t₂)
    (unamp_unitary (att := atten d q) (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B t₁ t₂)
  have hB := unamp_block (att := atten d q) (termWordR (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B rt t₁ t₂) t₁ t₂
    hKT hrec ha0.le ha1 (rt := fun j => rt (Sum.inl j)) hv
    (fun j t => by simp only [termWordR, ite_true])
    (fun j x => by simp only [termWordR, ite_eq_right ht.symm, ite_true])
  rw [amp_eval, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (tPortM (d := d) (L := L) (K₁ := K₁)
    (K₂ := K₂) (Q := Q)), Matrix.mul_assoc (tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂)
    (Q := Q))ᴴ]
  have h := terminal_circuit_error (q := q) hd1 hU hq hW tPortM_isometry tPortM_isometry
    (b := fun j i => recAmp Q B (rt (Sum.inl j)) (Sum.inl i)) (ν₁ := ν) (ν₂ := 0) (ν₃ := 0)
    (r := fun (_ : Fin d) (_ : Fin d) => ((Real.sqrt d : ℝ) : ℂ)⁻¹) (a' := ((atten d q : ℝ) : ℂ))
    (fun j => (sum_inl_le' (fun x => ‖recAmp Q B (rt (Sum.inl j)) x‖ ^ 2)
      fun _ => by positivity).trans (sum_norm_sq_recAmp (hv j)).le) hν hacc
    (fun i => by
      have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have e : ‖(((Real.sqrt d : ℝ) : ℂ))⁻¹‖ ^ 2 = (d : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          inv_pow, Real.sq_sqrt hd'.le]
      simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_inv_cancel₀ hd'.ne'])
    le_rfl (fun i => by simp) (by rw [atten, sub_self, norm_zero]) hB
  simpa using h

/-- Public and executable; depends only on the threshold, not on the
target, precision, random seed or active dimension. -/
def rounds (cut : ℕ) : ℕ := 2 * (cut.sqrt + 1)

omit [NeZero d] in
theorem rounds_valid (cut : ℕ) (hd : d ≤ cut) :
    Real.pi * Real.sqrt d / 2 ≤ rounds cut := by
  have hs : d ≤ (cut.sqrt+1)^2 := hd.trans (Nat.lt_succ_sqrt' cut).le
  have hr : Real.sqrt d ≤ (cut.sqrt : ℝ) + 1 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by exact_mod_cast hs⟩
  have hp := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Real.sqrt_nonneg (d : ℝ))
  unfold rounds
  push_cast
  linarith

/-- All terminal dimensions through the public fixed cutoff share the same
query budget; the error is the record-column error times its fixed
amplification Lipschitz constant. -/
theorem cutoff (cut : ℕ) (hd : d ≤ cut) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup _ ℂ) (hKT : 2*d ≤ 2^K₁)
    (hrec : (Q+1)*(Q+1)*B ≤ 2^K₂) {rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)}
    (hv : ∀ j, (rt (.inl j)).Valid Q B) {ν : ℝ} (hν : 0 ≤ ν)
    (hacc : ∀ j, ∑ i, ‖recAmp Q B (rt (.inl j)) (.inl i) - U i j / 2‖^2 ≤ ν^2)
    {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    let q := rounds cut
    let c := amplify (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B (atten d q) t₁ t₂ q
    c.IsUnitary ∧ c.queries = 2*(2*q+1) ∧
      ‖tPortMᴴ * c.evalW (termWordR B rt t₁ t₂) * tPortM - U‖ ≤ ampLip q * ν := by
  refine ⟨amp_unitary _ _ _ _, amp_queries _ _ _ _, ?_⟩
  exact record_error (NeZero.pos d) _ (rounds_valid cut hd) hU hKT hrec hv hν hacc ht

end Estimate

section Computed
open OracleRecords Exec
variable {C : Config} [NeZero C.Q] [NeZero C.d₀]

abbrev Register (C : Config) := TReg C.d₀ C.L C.K₁ C.K₂ C.Q

def values (b : Bank C) (X : ArrayAt C 0) (t : Tag C) (y : Register C) : Code C :=
  word b 0 X t (Enum.equiv y)

theorem base_words (b : Bank C) (X : ArrayAt C 0) (hf : fits X = true) :
    values b X = termWordR (d := C.d₀) (L := C.L) (K₁ := C.K₁) (K₂ := C.K₂)
      (Q := C.Q) (2^C.Bbits) (termRecsQ C.Q C.prec C.Bbits X.get)
      (recordTag C 0 0) (recordTag C 0 1) := by
  funext t y
  simp only [values, word, readWord, hf, ite_true, termWordN, dite_eq_left (Enum.equiv y).2,
    Fin.eta, Equiv.symm_apply_apply]

/-- Base of the recursion on a fitted dyadic matrix. The record validity,
column errors, and absence of an overflow are *derived*, not input
assumptions. The remaining hypotheses are numerical precision budgets on
the public registers and an incoming matrix error. -/
theorem reader_cutoff (b : Bank C) (X : ArrayAt C 0) (cut : ℕ) (hd : C.d₀ ≤ cut)
    {U : Matrix (Fin C.d₀) (Fin C.d₀) ℂ} (hU : U ∈ unitaryGroup _ ℂ)
    (hKT : 2*C.d₀ ≤ 2^C.K₁) (hK : (C.Q+1)*(C.Q+1)*2^C.Bbits ≤ 2^C.K₂)
    {e ν : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) (hX : ‖(cm X.get : Matrix (Fin C.d₀) (Fin C.d₀) ℂ) - U‖ ≤ e)
    (hprec : 7 ≤ C.prec) (hB : 1 ≤ C.Bbits)
    (hphase : (C.Bbits-1 : ℕ)*(Real.pi*(28*(1/2:ℝ)^C.prec)) ≤ Real.pi/8)
    (hcoarse : 28*(1/2:ℝ)^C.prec ≤ 1/2) (hν : 0 ≤ ν)
    (hacc : Real.pi/2^C.Bbits + 2*(C.Bbits-1 : ℕ)*(Real.pi*(28*(1/2:ℝ)^C.prec)) +
      Real.sqrt (2*Fintype.card (Fin C.d₀ ⊕ Unit)/C.Q) + e/2 ≤ ν) :
    let q := rounds cut
    let c := amplify (d := C.d₀) (L := C.L) (K₁ := C.K₁) (K₂ := C.K₂) (Q := C.Q)
      (2^C.Bbits) (atten C.d₀ q) (recordTag C 0 0) (recordTag C 0 1) q
    let P : Matrix (CReg (Tag C) (C.K₁+C.K₂) (Register C)) (Fin C.d₀) ℂ := cleanEmb (Y := Register C) (T := Tag C) (K := C.K₁+C.K₂) * tPortM (d := C.d₀) (L := C.L) (K₁ := C.K₁) (K₂ := C.K₂) (Q := C.Q)
    c.IsUnitary ∧ (compile c).queries = 2*(2*q+1) ∧
      ‖tPortMᴴ * c.evalW (values b X) * tPortM - U‖ ≤ ampLip q * ν ∧
      ‖Pᴴ * (compile c).eval (tagOracle (values b X)) * P - U‖ ≤ ampLip q * ν := by
  have hfit := fits_near_unitary X hU (hX.trans he₁)
  have hr := termRecsQ_good (L := C.L) hU he he₁ hX hprec hB hphase hcoarse hacc
  have htt : recordTag C 0 0 ≠ recordTag C 0 1 := by
    intro h
    have hh := congrArg Prod.snd h
    exact (by decide : (0 : Fin 8) ≠ 1) hh
  dsimp only
  rw [QuantumAssembly.compile_block, base_words b X hfit, queries_compile]
  obtain ⟨h1, h2, h3⟩ := cutoff cut hd hU hKT hK (fun j => (hr j).1) hν (fun j => (hr j).2) htt
  exact ⟨h1, h2, h3, h3⟩

end Computed
end LinearQuerySynthesis.RandomSubcubic.FixedTerminal
