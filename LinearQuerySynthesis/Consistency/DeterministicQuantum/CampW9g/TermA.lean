import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9g.PrepA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9d.OracleARead
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.OracleA

-- Terminal-level quantum block bounds (`colTX_errA`, `termCX_boundRA`) over
-- amplitude-coefficient record words (`termWordRXA`).

/-!
`TermX` re-threaded onto the words of the amplitude-record oracle.

* `termWordRXA`: `OracleA`'s `termWordRA` on the register `TRegX`.
* `colTX_errA`, **`termCX_boundRA`**: the terminal bounds of the package with the error
  `ε_U + ε_Φ + θ` for records whose residues are within `θ` of their amplitude phases.
* `termWordRXA_site`: the terminal words are `OWA.termWA` at the local fields.
* `OWA.wordWA_gt`, `OWA.wordWA_congr`: the words of a level read only the history down to it.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix PrepX

section TermWordsA

variable {T : Type*} [DecidableEq T] {d L K₁ KW Q B : ℕ} [NeZero d] [NeZero Q] [NeZero B]
  {F : Type*} (cw : RecT Q B → Exec.QC → Fin KW → ZMod 2)

/-- `termWordRA` on the terminal register `TRegX` of the circuit (flag register `F`): the column records `rt` and amplitudes `at` at the tags `t₁, t₂`. -/
def termWordRXA (rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)) (ta : Fin d ⊕ Fin L → Fin d ⊕ Unit → Exec.QC)
    (t₁ t₂ : T) (t : T) (y : TRegX d L K₁ KW Q F) : Fin (K₁ + KW) → ZMod 2 :=
  if t = t₁ then wordA₁ cw codeT (rt y.1) (ta y.1) lgT y.2.2.2.1
  else if t = t₂ then wordA₂ cw decT (rt y.1) (ta y.1) y.2.2.1.1
  else 0

end TermWordsA

section BoundA

variable {T : Type*} [DecidableEq T] {d L K₁ KW Q : ℕ} [NeZero d] [NeZero Q] {B : ℕ} [NeZero B]
  {F : Type*} [Fintype F] [DecidableEq F] (P : CoefA.PrepFamXA KW Q B F)

/-- **`colTX_err` with amplitude-coefficient words**: with the words of valid records whose
residues are within `θ` of the amplitude phases, the lifted
preparation maps the data port to within `ε_U + ε_Φ + θ` of the ideal clean columns, in operator norm
(the columns of different inputs keep their index, so they are orthogonal). -/
theorem colTX_errA {rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)}
    {ta : Fin d ⊕ Fin L → Fin d ⊕ Unit → Exec.QC} (hKT : 2 * d ≤ 2 ^ K₁)
    (hv : ∀ j, (rt (Sum.inl j)).Valid Q B) {θ : ℝ}
    (hθ : ∀ j, CoefA.AmpOK B (rt (Sum.inl j)) (ta (Sum.inl j)) θ) {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(WCirc.lift eTX (stdPrepS P.toX codeT t₁ t₂)).evalW (termWordRXA (F := F) P.cw rt ta t₁ t₂) *
        tPortMX (d := d) (L := L) (K₁ := K₁) P.toX - colIdX (L := L) (K₁ := K₁) P.toX (fun j => rt (Sum.inl j))‖ ≤
      P.εU + P.εΦ + θ := by
  set G := termWordRXA (d := d) (L := L) (K₁ := K₁) (F := F) P.cw rt ta t₁ t₂ with hG
  -- the preparation at the control of the input `j`
  set S : Fin d → Matrix (XReg (Fin d × Bool) K₁ KW Q F) (XReg (Fin d × Bool) K₁ KW Q F) ℂ :=
    fun j => (stdPrepS P.toX codeT t₁ t₂).evalW
      (fun t y' => G t (eTX.symm (((Sum.inl j, false) : ExtT d L), y'))) with hS
  set D : Fin d → Matrix (XReg (Fin d × Bool) K₁ KW Q F) Unit ℂ := fun j =>
    S j * ket (xClean (K₁ := K₁) (K₂ := KW) (Q := Q) P.f₀ ((0 : Fin d), false)) -
      ∑ x, recAmp Q B (rt (Sum.inl j)) x • ket (xClean (K₁ := K₁) (K₂ := KW) (Q := Q) P.f₀ (lgT x))
    with hD
  have hDn : ∀ j, ‖D j‖ ≤ P.εU + P.εΦ + θ := fun j =>
    CoefA.stdPrepS_cleanRA P (codeT (d := d) (K₁ := K₁)) (codeT_injective hKT) (zcode_self _) t₁ t₂
      (hv j) (ta (Sum.inl j)) (hθ j) lgT_injective (decT_codeT hKT) _ (fun t => by simp only [hG, termWordRXA, ite_true]; rfl)
      (fun x => by simp only [hG, termWordRXA, ite_eq_right ht.symm, ite_true]; rfl)
  -- the entries of the difference
  have hE : ∀ p j, ((WCirc.lift eTX (stdPrepS P.toX codeT t₁ t₂)).evalW G *
      tPortMX (d := d) (L := L) (K₁ := K₁) P.toX - colIdX (L := L) (K₁ := K₁) P.toX (fun j => rt (Sum.inl j))) p j =
      ketC ((Sum.inl j, false) : ExtT d L) (D j) (eTX p) () := by
    intro p j
    rw [Matrix.sub_apply, tPortMX, Matrix.mul_apply]
    have e1 : ∑ q, (WCirc.lift eTX (stdPrepS P.toX codeT t₁ t₂)).evalW G p q *
        basisEmb (tPortX P.f₀) q j = ((WCirc.lift eTX (stdPrepS P.toX codeT t₁ t₂)).evalW G *
          (ket (tPortX (L := L) (K₁ := K₁) (KW := KW) P.f₀ j) :
            Matrix (TRegX d L K₁ KW Q F) Unit ℂ)) p () := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [basisEmb, ket, Matrix.of_apply]
    rw [e1, WCirc.evalW_lift, submatrix_equiv_mul_ket]
    have he : eTX (tPortX (L := L) (K₁ := K₁) (KW := KW) P.f₀ j) =
        (((Sum.inl j, false) : ExtT d L),
          xClean (K₁ := K₁) (K₂ := KW) (Q := Q) P.f₀ ((0 : Fin d), false)) := rfl
    rw [he, ket_pair, ctrl_mul_ketC, colIdX, Matrix.of_apply]
    simp only [ketC, Matrix.of_apply, hD, hS, Matrix.sub_apply]
    split_ifs <;> simp
  refine norm_le_of_orthogonal_cols (fun j j' hjj' => ?_) (by linarith [P.εU_nonneg, P.εΦ_nonneg, CoefA.AmpOK.nonneg (hv 0) (hθ 0)])
    (fun j => ?_)
  · refine Finset.sum_eq_zero fun p _ => ?_
    rw [hE, hE]
    simp only [ketC, Matrix.of_apply]
    by_cases h1 : (eTX p).1 = ((Sum.inl j, false) : ExtT d L)
    · have h2 : ¬ (eTX p).1 = ((Sum.inl j', false) : ExtT d L) := by
        rw [h1]; intro h; apply hjj'; simpa using h
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, star_zero, zero_mul]
  · simp only [hE]
    have e2 : ∑ p : TRegX d L K₁ KW Q F, ‖ketC ((Sum.inl j, false) : ExtT d L) (D j) (eTX p) ()‖ ^ 2 =
        ∑ q : ExtT d L × XReg (Fin d × Bool) K₁ KW Q F, ‖ketC ((Sum.inl j, false) : ExtT d L) (D j) q ()‖ ^ 2 :=
      Equiv.sum_comp eTX (fun q => ‖ketC ((Sum.inl j, false) : ExtT d L) (D j) q ()‖ ^ 2)
    rw [e2, Fintype.sum_prod_type]
    simp only [ketC, Matrix.of_apply]
    have e3 : ∀ a : ExtT d L, ∑ y : XReg (Fin d × Bool) K₁ KW Q F,
        ‖(if a = ((Sum.inl j, false) : ExtT d L) then D j y () else 0)‖ ^ 2 =
        if a = ((Sum.inl j, false) : ExtT d L) then ∑ y, ‖D j y ()‖ ^ 2 else 0 := by
      intro a; split_ifs <;> simp
    simp only [e3, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine (sum_col_normSq_le (D j)).trans ?_
    have := hDn j
    have h0 : 0 ≤ ‖D j‖ := norm_nonneg _
    nlinarith

/-- **`termCX_boundR` with amplitude-coefficient words**: for terminal records within `ν` of the
columns of `U/2` whose residues are within `θ` of the amplitude phases, the compressed block of `termCX P.toX t₁ t₂ 26` is within `L_{26} (ν + ε_U + ε_Φ + θ)`
of `U`. -/
theorem termCX_boundRA (hd1 : 1 ≤ d) (hd : d < 256) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) (hKT : 2 * d ≤ 2 ^ K₁)
    {rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)} {ta : Fin d ⊕ Fin L → Fin d ⊕ Unit → Exec.QC}
    (hv : ∀ j, (rt (Sum.inl j)).Valid Q B) {ν : ℝ} (hν : 0 ≤ ν)
    (hacc : ∀ j, ∑ i, ‖recAmp Q B (rt (Sum.inl j)) (Sum.inl i) - U i j / 2‖ ^ 2 ≤ ν ^ 2)
    {θ : ℝ} (hθ : ∀ j, CoefA.AmpOK B (rt (Sum.inl j)) (ta (Sum.inl j)) θ) {t₁ t₂ : T}
    (ht : t₁ ≠ t₂) :
    ‖(tPortMX (d := d) (L := L) (K₁ := K₁) P.toX)ᴴ *
        (termCX P.toX t₁ t₂ 26).evalW (termWordRXA (F := F) P.cw rt ta t₁ t₂) *
        tPortMX (d := d) (L := L) (K₁ := K₁) P.toX - U‖ ≤ ampLip 26 * (ν + (P.εU + P.εΦ + θ)) := by
  obtain ⟨hq, ha0, ha1, -⟩ := terminal_q26 hd1 hd
  set G := termWordRXA (d := d) (L := L) (K₁ := K₁) (F := F) P.cw rt ta t₁ t₂ with hG
  set ι := tPortMX (d := d) (L := L) (K₁ := K₁) P.toX with hι
  have hιι : ιᴴ * ι = 1 := tPortMX_isometry P.toX
  have hW := WCirc.evalW_mem_unitaryGroup G (isUnitary_unampTX (d := d) (L := L) (K₁ := K₁)
    P.toX t₁ t₂)
  have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU.1
  rw [evalW_termCX, Matrix.mul_assoc, Matrix.mul_assoc]
  refine terminal_robust hW hιι hιι hUU 26 ?_
  set θ₂₆ : ℝ := Real.pi / (4 * ((26 : ℕ) : ℝ) + 2) with hθ₂₆
  set Pc := (WCirc.lift eTX (stdPrepS P.toX codeT t₁ t₂)).evalW G with hPc
  set Ψ := colIdX (L := L) (K₁ := K₁) P.toX (fun j => rt (Sum.inl j)) with hΨ
  have hsplit : ιᴴ * (unampTX P.toX t₁ t₂).evalW G * ι - (Real.sin θ₂₆ : ℂ) • U =
      ιᴴ * tFixX * (Pc * ι - Ψ) + (ιᴴ * (tFixX * Ψ) - (Real.sin θ₂₆ : ℂ) • U) := by
    rw [evalW_unampTX]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖ιᴴ * tFixX * (Pc * ι - Ψ)‖ ≤ P.εU + P.εΦ + θ := by
    have hA : ‖ιᴴ * (tFixX : Matrix (TRegX d L K₁ KW Q F) (TRegX d L K₁ KW Q F) ℂ)‖ ≤ 1 := by
      rw [norm_mul_unitary tFixX_mem, norm_conjTranspose']
      exact norm_le_one_of_isometry hιι
    exact norm_mul_le_of_norm_le_one hA (colTX_errA P hKT hv hθ ht)
  have h2 : ‖ιᴴ * (tFixX * Ψ) - (Real.sin θ₂₆ : ℂ) • U‖ ≤ ν := by
    rw [hι, hΨ, blockIdX P.toX (fun j => rt (Sum.inl j)) ha0.le ha1]
    have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have h := terminal_block_error (θ := θ₂₆) hd1 (norm_le_one_of_mem_unitaryGroup hU) ha0.le ha1
      (b := fun j i => recAmp Q B (rt (Sum.inl j)) (Sum.inl i))
      (fun j => (sum_inl_le' (fun x => ‖recAmp Q B (rt (Sum.inl j)) x‖ ^ 2)
        fun _ => by positivity).trans (sum_norm_sq_recAmp (hv j)).le) hν hacc
      (r := fun (_ : Fin d) (_ : Fin d) => ((Real.sqrt d : ℝ) : ℂ)⁻¹)
      (fun i => by
        have e : ‖(((Real.sqrt d : ℝ) : ℂ))⁻¹‖ ^ 2 = (d : ℝ)⁻¹ := by
          rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            inv_pow, Real.sq_sqrt hd'.le]
        simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_inv_cancel₀ hd'.ne'])
      le_rfl (fun i => by simp) (a' := ((termAtt d : ℝ) : ℂ)) (ν₃ := 0)
      (by rw [termAtt, sub_self, norm_zero])
    simpa using h
  linarith

end BoundA

/-- **The terminal words at the local fields** (amplitude-coefficient words): the words of the terminal at a lookup of kind `c`
are `OWA.termWA` at the number of the index, the offset and the label word of the scratch. -/
theorem termWordRXA_site {J d₀ L K₁ KW Q B : ℕ} [NeZero d₀] [NeZero Q] [NeZero B] {F' : Type*}
    [Fintype F'] [DecidableEq F'] (cw : RecT Q B → Exec.QC → Fin KW → ZMod 2)
    (hd0 : 1 ≤ d₀) (rt : TermOut L d₀) (ta : Fin d₀ ⊕ Fin L → Fin d₀ ⊕ Unit → Exec.QC)
    (c : Fin 8)
    (y : TRegX d₀ L K₁ KW Q F') :
    termWordRXA (F := F') cw rt ta ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8))
        ((0 : Fin (J + 1)), c) y =
      OWA.termWA cw L K₁ d₀ hd0 rt ta (Enum.equiv y.1) y.2.2.2.1 y.2.2.1.1 c := by
  have hx : (Enum.equiv y.1 : ℕ) < d₀ + L := (Enum.equiv y.1).2
  simp only [termWordRXA, OWA.termWA, termWordRA, dite_eq_left hx, colOf_enum, OW.scrOf,
    Prod.mk.injEq, true_and]


end Bin

end Refined

end LinearQuerySynthesis
