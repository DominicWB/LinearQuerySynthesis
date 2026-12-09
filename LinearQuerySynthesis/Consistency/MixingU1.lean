import LinearQuerySynthesis.Consistency.MixingPublished

/-! # Theorem J.1: the eleven slots are special unitary, inverse-closed, with algebraic entries -/

/-!
* `g11_special`: every slot lies in `SU(4)` ("each `g_i ∈ SU(d²)`");
* `g11_inverses`: the set contains inverses (slot `SampledCodes.inverseSlot j` is the inverse of
  slot `j`);
* `g11_algebraic`: every entry is algebraic over `ℚ`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis.RandomSubcubic.Published
noncomputable section
open Matrix Elem

/-! ### The elementary gate of each slot -/

/-- The elementary gate of slot `j` on the two wires `0, 1` (`none` for the idle slot 8). -/
def slotEG : Fin 11 → Option (EG (Fin 2)) :=
  ![some (.H 0), some (.H 1), some (.T 0), some (.T 1), some (.Tdg 0), some (.Tdg 1),
    some (.CNOT 0 1), some (.CNOT 1 0), none, some (.CNOT 0 1), some (.CNOT 1 0)]

theorem localGate_slot (j : Fin 11) :
    GateFields.localGate 2 (SampledCodes.slot j) = slotEG j := by
  fin_cases j <;> rfl

theorem slotMat_eq (j : Fin 11) :
    slotMat j = match slotEG j with
      | some e => e.mat
      | none => 1 := by
  unfold slotMat
  rw [localGate_slot]
  rfl

theorem card_two : Fintype.card Two = 4 := by
  simp [Two, Elem.St, ZMod.card]

/-! ### Unitarity -/

theorem smul_mem_unitaryGroup {τ : Type} [Fintype τ] [DecidableEq τ] {c : ℂ}
    (hc : c * star c = 1) {A : Matrix τ τ ℂ} (hA : A ∈ unitaryGroup τ ℂ) :
    c • A ∈ unitaryGroup τ ℂ := by
  rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, hc, one_smul]
  exact mem_unitaryGroup_iff.1 hA

theorem slotMat_mem_unitaryGroup (j : Fin 11) : slotMat j ∈ unitaryGroup Two ℂ := by
  rw [slotMat_eq]
  split
  · exact EG.mat_mem_unitaryGroup _
  · exact Submonoid.one_mem _

theorem g11_mem_unitaryGroup (j : Fin 11) : G11 j ∈ unitaryGroup Two ℂ :=
  smul_mem_unitaryGroup (SlotTwirl.phaseSlot_unit j) (slotMat_mem_unitaryGroup j)

/-! ### Determinants -/

/-- A one-qubit matrix on one of two wires has the square of its determinant. -/
theorem det_onWire (i : Fin 2) (g : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (onWire i g : Matrix Two Two ℂ).det = g.det ^ 2 := by
  have hk : ctrl (fun _ : Rest i => g) = (1 : Matrix (Rest i) (Rest i) ℂ) ⊗ₖ g := by
    ext p q
    simp only [ctrl_apply, kroneckerMap_apply, one_apply]
    split_ifs <;> simp
  have hc : Fintype.card (Rest i) = 2 := by
    fin_cases i <;> decide
  rw [onWire, ctrlW, det_submatrix_equiv_self, hk, det_kronecker, det_one, one_pow, one_mul, hc]

theorem det_matH_sq : matH.det ^ 2 = 1 := by
  rw [sq, ← det_mul, matH_mul_matH, det_one]

theorem det_matT : matT.det = ω := by
  rw [matT, det_diagonal]
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hu, Finset.prod_insert (by decide), Finset.prod_singleton, tph, tph,
    show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl, pow_zero, pow_one,
    one_mul]

theorem det_matTdg : matTdg.det = star ω := by
  rw [matTdg_eq, det_conjTranspose, det_matT]

/-- The permutation matrix of the package is the transpose of Mathlib's. -/
theorem permMat_eq_transpose {S : Type} [Fintype S] [DecidableEq S] (σ : Equiv.Perm S) :
    permMat σ = (σ.permMatrix ℂ)ᵀ := by
  ext p q
  simp only [permMat, Matrix.of_apply, transpose_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  simp only [eq_comm]

theorem det_permMat {S : Type} [Fintype S] [DecidableEq S] (σ : Equiv.Perm S) :
    (permMat σ).det = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  rw [permMat_eq_transpose, det_transpose, det_permutation]

theorem cnotPerm_01 : (cnotPerm (0 : Fin 2) 1 : Equiv.Perm Two) = Equiv.swap ![1, 0] ![1, 1] := by
  ext x : 1
  revert x
  decide

theorem cnotPerm_10 : (cnotPerm (1 : Fin 2) 0 : Equiv.Perm Two) = Equiv.swap ![0, 1] ![1, 1] := by
  ext x : 1
  revert x
  decide

theorem det_cnot {c t : Fin 2} (h : c ≠ t) : (EG.mat (W := Fin 2) (.CNOT c t)).det = -1 := by
  show (permMat (cnotPerm c t)).det = -1
  rw [det_permMat]
  fin_cases c <;> fin_cases t
  · exact absurd rfl h
  · show (((Equiv.Perm.sign (cnotPerm (0 : Fin 2) 1 : Equiv.Perm Two)) : ℤ) : ℂ) = -1
    rw [cnotPerm_01, Equiv.Perm.sign_swap (by decide)]
    simp
  · show (((Equiv.Perm.sign (cnotPerm (1 : Fin 2) 0 : Equiv.Perm Two)) : ℤ) : ℂ) = -1
    rw [cnotPerm_10, Equiv.Perm.sign_swap (by decide)]
    simp
  · exact absurd rfl h

theorem g11_det_eq (j : Fin 11) :
    (G11 j).det = SlotTwirl.phaseSlot j ^ 4 * (slotMat j).det := by
  rw [G11, det_smul, card_two]

theorem eta4_omega2 : CnotLifts.eta ^ 4 * ω ^ 2 = 1 := by
  rw [show CnotLifts.eta ^ 4 * ω ^ 2 = (CnotLifts.eta ^ 2 * ω) ^ 2 by ring, CnotLifts.eta_sq,
    one_pow]

theorem g11_det (j : Fin 11) : (G11 j).det = 1 := by
  rw [g11_det_eq]
  have hH (i : Fin 2) : (1 : ℂ) ^ 4 * (EG.mat (W := Fin 2) (.H i)).det = 1 := by
    rw [one_pow, one_mul]
    show (onWire i matH : Matrix Two Two ℂ).det = 1
    rw [det_onWire, det_matH_sq]
  have hT (i : Fin 2) : CnotLifts.eta ^ 4 * (EG.mat (W := Fin 2) (.T i)).det = 1 := by
    show CnotLifts.eta ^ 4 * (onWire i matT : Matrix Two Two ℂ).det = 1
    rw [det_onWire, det_matT, eta4_omega2]
  have hTd (i : Fin 2) : star CnotLifts.eta ^ 4 * (EG.mat (W := Fin 2) (.Tdg i)).det = 1 := by
    show star CnotLifts.eta ^ 4 * (onWire i matTdg : Matrix Two Two ℂ).det = 1
    rw [det_onWire, det_matTdg, ← star_pow, ← star_pow, ← star_mul', eta4_omega2, star_one]
  have hC {c t : Fin 2} (h : c ≠ t) : ω ^ 4 * (EG.mat (W := Fin 2) (.CNOT c t)).det = 1 := by
    rw [det_cnot h, ω_pow_four]; norm_num
  have hCs {c t : Fin 2} (h : c ≠ t) :
      star ω ^ 4 * (EG.mat (W := Fin 2) (.CNOT c t)).det = 1 := by
    rw [det_cnot h, ← star_pow, ω_pow_four]; norm_num
  have hI : (1 : ℂ) ^ 4 * (1 : Matrix Two Two ℂ).det = 1 := by simp
  fin_cases j
  · exact hH 0
  · exact hH 1
  · exact hT 0
  · exact hT 1
  · exact hTd 0
  · exact hTd 1
  · exact hC (by decide)
  · exact hC (by decide)
  · exact hI
  · exact hCs (by decide)
  · exact hCs (by decide)

/-- **Special unitarity (`g_i ∈ SU(4)`).** Every slot is a determinant-one unitary. -/
theorem g11_special (j : Fin 11) : G11 j ∈ Matrix.specialUnitaryGroup Two ℂ :=
  mem_specialUnitaryGroup_iff.2 ⟨g11_mem_unitaryGroup j, g11_det j⟩

/-! ### Inverses -/

theorem slotEG_inverse (j : Fin 11) :
    slotEG (SampledCodes.inverseSlot j) = (slotEG j).map EG.adj := by
  fin_cases j <;> rfl

theorem slotMat_inverse (j : Fin 11) :
    slotMat (SampledCodes.inverseSlot j) = (slotMat j)ᴴ := by
  rw [slotMat_eq, slotMat_eq, slotEG_inverse]
  rcases slotEG j with _ | e
  · simp
  · exact EG.mat_adj e

theorem g11_inverse (j : Fin 11) : G11 (SampledCodes.inverseSlot j) = (G11 j)ᴴ := by
  rw [G11, G11, SlotTwirl.phaseSlot_inverse, slotMat_inverse, conjTranspose_smul]

/-- **Inverse closure.** The inverse `(G11 i)⁻¹ = (G11 i)ᴴ` of every slot is a slot. -/
theorem g11_inverses (i : Fin 11) : ∃ j, G11 j = (G11 i)ᴴ :=
  ⟨SampledCodes.inverseSlot i, g11_inverse i⟩

/-! ### Algebraic entries -/

theorem isIntegral_of_pow_eq_one {x : ℂ} {n : ℕ} (hn : 0 < n) (h : x ^ n = 1) :
    IsIntegral ℚ x :=
  IsIntegral.of_pow hn (by rw [h]; exact isIntegral_one)

theorem isIntegral_ω : IsIntegral ℚ ω := isIntegral_of_pow_eq_one (n := 8) (by norm_num) ω_pow_eight

theorem isIntegral_star_ω : IsIntegral ℚ (star ω) :=
  isIntegral_of_pow_eq_one (n := 8) (by norm_num) (by rw [← star_pow, ω_pow_eight, star_one])

theorem eta_pow_sixteen : CnotLifts.eta ^ 16 = 1 := by
  calc CnotLifts.eta ^ 16 = CnotLifts.eta ^ 16 * ω ^ 8 := by rw [ω_pow_eight, mul_one]
    _ = (CnotLifts.eta ^ 2 * ω) ^ 8 := by ring
    _ = 1 := by rw [CnotLifts.eta_sq, one_pow]

theorem isIntegral_eta : IsIntegral ℚ CnotLifts.eta :=
  isIntegral_of_pow_eq_one (n := 16) (by norm_num) eta_pow_sixteen

theorem isIntegral_star_eta : IsIntegral ℚ (star CnotLifts.eta) :=
  isIntegral_of_pow_eq_one (n := 16) (by norm_num) (by rw [← star_pow, eta_pow_sixteen, star_one])

theorem isIntegral_inv_sqrt_two : IsIntegral ℚ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
  rw [sq, sqrt_two_inv_sq]
  have h : ((1 : ℂ) / 2) = algebraMap ℚ ℂ (1 / 2) := by simp
  rw [h]
  exact isIntegral_algebraMap

theorem isIntegral_sgn (a : ZMod 2) : IsIntegral ℚ (sgn a) := by
  unfold sgn
  split_ifs
  · exact isIntegral_one
  · exact isIntegral_one.neg

theorem isIntegral_onWire (i : Fin 2) {g : Matrix (ZMod 2) (ZMod 2) ℂ}
    (hg : ∀ a b, IsIntegral ℚ (g a b)) (x y : Two) : IsIntegral ℚ (onWire i g x y) := by
  simp only [onWire, ctrlW, submatrix_apply, ctrl_apply]
  split_ifs
  · exact hg _ _
  · exact isIntegral_zero

theorem isIntegral_mat (e : EG (Fin 2)) (x y : Two) : IsIntegral ℚ (e.mat x y) := by
  cases e with
  | H i =>
    refine isIntegral_onWire i (fun a b => ?_) x y
    simp only [matH, Matrix.of_apply]
    exact isIntegral_inv_sqrt_two.mul (isIntegral_sgn _)
  | T i =>
    refine isIntegral_onWire i (fun a b => ?_) x y
    simp only [matT, diagonal_apply]
    split_ifs
    · exact isIntegral_ω.pow _
    · exact isIntegral_zero
  | Tdg i =>
    refine isIntegral_onWire i (fun a b => ?_) x y
    simp only [matTdg, diagonal_apply]
    split_ifs
    · rw [tph, star_pow]; exact isIntegral_star_ω.pow _
    · exact isIntegral_zero
  | CNOT c t =>
    show IsIntegral ℚ (permMat (cnotPerm c t) x y)
    simp only [permMat, Matrix.of_apply]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero

theorem isIntegral_slotMat (j : Fin 11) (x y : Two) : IsIntegral ℚ (slotMat j x y) := by
  rw [slotMat_eq]
  split
  · exact isIntegral_mat _ x y
  · rw [one_apply]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero

theorem isIntegral_phaseSlot (j : Fin 11) : IsIntegral ℚ (SlotTwirl.phaseSlot j) := by
  fin_cases j
  · exact isIntegral_one
  · exact isIntegral_one
  · exact isIntegral_eta
  · exact isIntegral_eta
  · exact isIntegral_star_eta
  · exact isIntegral_star_eta
  · exact isIntegral_ω
  · exact isIntegral_ω
  · exact isIntegral_one
  · exact isIntegral_star_ω
  · exact isIntegral_star_ω

/-- **Algebraic entries.** Every entry of every slot is algebraic over `ℚ`. -/
theorem g11_algebraic (i : Fin 11) (x y : Two) : IsAlgebraic ℚ (G11 i x y) := by
  rw [G11, Matrix.smul_apply, smul_eq_mul]
  exact ((isIntegral_phaseSlot i).mul (isIntegral_slotMat i x y)).isAlgebraic

end
end LinearQuerySynthesis.RandomSubcubic.Published
