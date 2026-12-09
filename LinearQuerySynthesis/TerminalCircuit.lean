/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.StageCircuit

/-!
# The terminal as a word-lookup circuit

At the terminal dimension `d < 256` the registers are the index register `Fin d ⊕ Fin L` (the
parent's selected index, as for every child), the output index `Fin d`, the failure and
attenuation flags and the scratch of one interval preparation.

The unamplified terminal circuit: the column preparation of `U_{:,j}/2` (two lookups, the only
target-dependent step), the uniform row on `[0, d)` erased by a fixed gate, the fixed attenuation
`2√d sin θ`, and the exchange of the output index into the index register. It is amplified with
`q = 26` rounds (`termC`), which make `2(2q+1) = 106` lookups (`queries_termC`).

* `unampT_block`: the unamplified block is `a' (rowCtrl r · colCtrl b)` with the uniform row
  `r = 1/√d`, the exact attenuation `a'` and the discretised columns `b`.
* **`termC_bound`**: with the terminal words of a computed matrix `U'` with `‖U' - U‖ ≤ e ≤ 1`
  (the column states `U'_{:,j}/2` with their failure amplitudes), the compressed block of
  `termC 26` is within `L_{26} (δ + e/2)` of the unitary `U`, where `δ` is the interval budget.
  `termC_bound_exact` is the case `U' = U`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

open Matrix

section Registers

/-- The terminal work: output index, failure flag, attenuation flag, scratch. -/
abbrev TW (d K₁ K₂ Q : ℕ) := ((Fin d × Bool) × Bool) × Scr K₁ K₂ Q

/-- The terminal registers: the index register, then the work. -/
abbrev TReg (d L K₁ K₂ Q : ℕ) := (Fin d ⊕ Fin L) × TW d K₁ K₂ Q

abbrev ExtT (d L : ℕ) := (Fin d ⊕ Fin L) × Bool

abbrev ExtA (d L K₁ K₂ Q : ℕ) := (Fin d ⊕ Fin L) × ((Fin d × Bool) × Scr K₁ K₂ Q)

abbrev ExtW (K₁ K₂ Q : ℕ) := (Bool × Bool) × Scr K₁ K₂ Q

variable {d L K₁ K₂ Q : ℕ}

/-- The column preparation's sub-register: output index and failure flag, with the scratch. -/
def eT : TReg d L K₁ K₂ Q ≃ ExtT d L × PReg (Fin d × Bool) K₁ K₂ Q where
  toFun y := ((y.1, y.2.1.2), ((y.2.1.1, y.2.2.1), y.2.2.2))
  invFun p := (p.1.1, ((p.2.1.1, p.1.2), (p.2.1.2, p.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The attenuation flag. -/
def eA : TReg d L K₁ K₂ Q ≃ ExtA d L K₁ K₂ Q × Bool where
  toFun y := ((y.1, (y.2.1.1, y.2.2)), y.2.1.2)
  invFun p := (p.1.1, ((p.1.2.1, p.2), p.1.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The output index and the index register. -/
def eTs : TReg d L K₁ K₂ Q ≃ ExtW K₁ K₂ Q × (Fin d × (Fin d ⊕ Fin L)) where
  toFun y := (((y.2.1.1.2, y.2.1.2), y.2.2), (y.2.1.1.1, y.1))
  invFun p := (p.2.2, (((p.2.1, p.1.1.1), p.1.1.2), p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

end Registers

section Circuit

variable {T : Type*} {d L K₁ K₂ Q : ℕ} [NeZero d] [NeZero Q] (B : ℕ) [NeZero B]

/-- The clean terminal work. -/
def tw₀ : TW d K₁ K₂ Q := (((0, false), false), scr₀)

/-- The terminal data port. -/
def tPort (j : Fin d) : TReg d L K₁ K₂ Q := (Sum.inl j, tw₀)

theorem tPort_injective : Function.Injective (tPort (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q)) := by
  intro j j' h; simpa [tPort] using h

/-- The uniform row state on `[0, d)` in the index register. -/
noncomputable def uRow (d L : ℕ) [NeZero d] : Matrix (Fin d ⊕ Fin L) Unit ℂ :=
  Matrix.of fun x _ => match x with
    | Sum.inl _ => ((Real.sqrt d : ℝ) : ℂ)⁻¹
    | Sum.inr _ => 0

theorem uRow_isometry : (uRow d L)ᴴ * uRow d L = 1 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  apply unit_mat_ext
  rw [conjTranspose_mul_apply_unit, Fintype.sum_sum_type, Matrix.one_apply_eq]
  simp only [uRow, Matrix.of_apply, star_zero, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.star_def,
    map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd.le]
  push_cast
  exact mul_inv_cancel₀ (by exact_mod_cast hd.ne')

/-- A fixed unitary preparing the uniform row from the clean index `0`. -/
noncomputable def uRowGate (d L : ℕ) [NeZero d] : Matrix (Fin d ⊕ Fin L) (Fin d ⊕ Fin L) ℂ :=
  Classical.choose (exists_unitary_col (Sum.inl 0) (uRow d L) uRow_isometry)

theorem uRowGate_mem : uRowGate d L ∈ unitaryGroup _ ℂ :=
  (Classical.choose_spec (exists_unitary_col (Sum.inl 0) (uRow d L) uRow_isometry)).1

theorem uRowGate_col : uRowGate d L * ket (Sum.inl (0 : Fin d) : Fin d ⊕ Fin L) = uRow d L :=
  (Classical.choose_spec (exists_unitary_col (Sum.inl 0) (uRow d L) uRow_isometry)).2

/-- The attenuation state `a'|0⟩ + √(1-a'²)|1⟩` on the flag. -/
noncomputable def attVec (a : ℝ) : Matrix Bool Unit ℂ :=
  Matrix.of fun b _ => if b then ((Real.sqrt (1 - a ^ 2) : ℝ) : ℂ) else (a : ℂ)

theorem attVec_isometry {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : (attVec a)ᴴ * attVec a = 1 := by
  apply unit_mat_ext
  rw [conjTranspose_mul_apply_unit, Fintype.sum_bool, Matrix.one_apply_eq]
  simp only [attVec, Matrix.of_apply, ite_true, Bool.false_eq_true, ite_false, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith : (0 : ℝ) ≤ 1 - a ^ 2)]
  push_cast; ring

open Classical in
/-- A fixed unitary attenuating the clean flag by `a` (when `0 ≤ a ≤ 1`). -/
noncomputable def attGate (a : ℝ) : Matrix Bool Bool ℂ :=
  if h : 0 ≤ a ∧ a ≤ 1 then Classical.choose (exists_unitary_col false (attVec a)
    (attVec_isometry h.1 h.2)) else 1

theorem attGate_mem (a : ℝ) : attGate a ∈ unitaryGroup Bool ℂ := by
  classical
  unfold attGate
  split_ifs with h
  · exact (Classical.choose_spec (exists_unitary_col false (attVec a) (attVec_isometry h.1 h.2))).1
  · exact Submonoid.one_mem _

theorem attGate_ff {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : attGate a false false = a := by
  classical
  have h : 0 ≤ a ∧ a ≤ 1 := ⟨ha, ha1⟩
  have hc := (Classical.choose_spec (exists_unitary_col false (attVec a)
    (attVec_isometry h.1 h.2))).2
  have h2 := mul_ket_apply' (Classical.choose (exists_unitary_col false (attVec a)
    (attVec_isometry h.1 h.2))) false false
  rw [hc] at h2
  unfold attGate
  rw [dite_eq_left h, ← h2]
  simp [attVec]

/-- The terminal attenuation `2√d sin(π/(4q+2))` at `q = 26`. -/
noncomputable def termAtt (d : ℕ) : ℝ := 2 * Real.sqrt d * Real.sin (Real.pi / (4 * (26 : ℕ) + 2))

/-- The labels of the terminal column: output index or failure. -/
def lgT : Fin d ⊕ Unit → Fin d × Bool
  | Sum.inl i => (i, false)
  | Sum.inr _ => (0, true)

theorem lgT_injective : Function.Injective (lgT (d := d)) := by
  rintro (i | u) (i' | u') h <;> simp_all [lgT]

/-- The code of the terminal labels (clean target `(0, ok)` at `0`). -/
def codeT : Fin d × Bool → Fin K₁ → ZMod 2 := zcode (Fin d × Bool) K₁ (0, false)

/-- The decoder of the terminal label words. -/
def decT (w : Fin K₁ → ZMod 2) : Fin d ⊕ Unit :=
  match zdec (Fin d × Bool) K₁ (0, false) w with
  | some (i, false) => Sum.inl i
  | _ => Sum.inr ()

theorem codeT_injective (h : 2 * d ≤ 2 ^ K₁) : Function.Injective (codeT (d := d) (K₁ := K₁)) :=
  zcode_injective (α := Fin d × Bool) _ (by
    show d * 2 ≤ 2 ^ K₁
    omega)

theorem decT_codeT (h : 2 * d ≤ 2 ^ K₁) (x : Fin d ⊕ Unit) :
    decT (d := d) (K₁ := K₁) (codeT (lgT x)) = x := by
  have h' : Enum.card (Fin d × Bool) ≤ 2 ^ K₁ := by
    show d * 2 ≤ 2 ^ K₁
    omega
  rcases x with i | u
  · simp only [decT, codeT, lgT, zdec_zcode h']
  · simp only [decT, codeT, lgT, zdec_zcode h']

/-- The unamplified terminal circuit. -/
noncomputable def unampT (t₁ t₂ : T) : WCirc T (K₁ + K₂) (TReg d L K₁ K₂ Q) :=
  .seq (.lift eT (stdPrep K₁ K₂ Q B codeT t₁ t₂))
    (.seq (.gate (liftR (uRowGate d L)ᴴ))
      (.seq (.gate ((ctrl fun _ : ExtA d L K₁ K₂ Q => attGate (termAtt d)).submatrix eA eA))
        (.gate (permMat (eTs.trans ((Equiv.prodCongr (Equiv.refl _)
          (decEquiv ⟨Sum.inl, Sum.inl_injective⟩)).trans eTs.symm))))))

/-- The terminal data port as a matrix. -/
noncomputable def tPortM : Matrix (TReg d L K₁ K₂ Q) (Fin d) ℂ := basisEmb tPort

theorem tPortM_isometry : (tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q))ᴴ *
    tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) = 1 :=
  basisEmb_isometry tPort_injective

/-- **The terminal circuit**: `q` rounds of amplification of `unampT`. -/
noncomputable def termC (t₁ t₂ : T) : ℕ → WCirc T (K₁ + K₂) (TReg d L K₁ K₂ Q)
  | 0 => unampT B t₁ t₂
  | q + 1 => .seq (termC t₁ t₂ q) (.seq (.gate (1 - (2 : ℂ) • (tPortM * tPortMᴴ)))
      (.seq (unampT B t₁ t₂).adj (.seq (.gate (-(1 - (2 : ℂ) • (tPortM * tPortMᴴ))))
        (unampT B t₁ t₂))))

theorem queries_unampT (t₁ t₂ : T) :
    (unampT (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B t₁ t₂).queries = 2 := by
  simp [unampT, stdPrep_queries]

/-- **The terminal query count**: `2(2q+1)`, i.e. `106` at `q = 26`. -/
theorem queries_termC (t₁ t₂ : T) (q : ℕ) :
    (termC (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B t₁ t₂ q).queries = 2 * (2 * q + 1) := by
  induction q with
  | zero => exact queries_unampT B t₁ t₂
  | succ q ih => simp [termC, ih, queries_unampT]; ring

theorem isUnitary_unampT (t₁ t₂ : T) :
    (unampT (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B t₁ t₂).IsUnitary := by
  refine ⟨WCirc.isUnitary_lift _ (stdPrep_isUnitary _ _ _), liftR_mem_unitaryGroup ?_,
    WCirc.submatrix_equiv_mem_unitaryGroup (ctrl_mem_unitaryGroup fun _ => attGate_mem _) _,
    permMat_mem_unitaryGroup _⟩
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem uRowGate_mem

theorem isUnitary_termC (t₁ t₂ : T) (q : ℕ) :
    (termC (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B t₁ t₂ q).IsUnitary := by
  have hneg : -(1 - (2 : ℂ) • (tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) *
      tPortMᴴ)) ∈ unitaryGroup _ ℂ := by
    have h := reflection_mem_unitaryGroup (tPortM_isometry (d := d) (L := L) (K₁ := K₁) (K₂ := K₂)
      (Q := Q))
    rw [mem_unitaryGroup_iff] at h ⊢
    rw [star_neg, neg_mul_neg]; exact h
  induction q with
  | zero => exact isUnitary_unampT B t₁ t₂
  | succ q ih =>
    exact ⟨ih, reflection_mem_unitaryGroup tPortM_isometry, WCirc.isUnitary_adj
      (isUnitary_unampT B t₁ t₂), hneg, isUnitary_unampT B t₁ t₂⟩

/-- The amplified terminal is `(-G)^q W` (as `TermGates.eval_circ`). -/
theorem evalW_termC (G : T → TReg d L K₁ K₂ Q → Fin (K₁ + K₂) → ZMod 2) (t₁ t₂ : T) (q : ℕ) :
    (termC B t₁ t₂ q).evalW G = (-groverIterate ((unampT B t₁ t₂).evalW G) tPortM tPortM) ^ q *
      (unampT B t₁ t₂).evalW G := by
  have hU := WCirc.evalW_mem_unitaryGroup G (isUnitary_unampT (d := d) (L := L) (K₁ := K₁)
    (K₂ := K₂) (Q := Q) B t₁ t₂)
  have hUU : (unampT B t₁ t₂).evalW G * ((unampT B t₁ t₂).evalW G)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using hU.2
  have hround : (unampT B t₁ t₂).evalW G * (-(1 - (2 : ℂ) • (tPortM * tPortMᴴ))) *
      ((unampT B t₁ t₂).evalW G)ᴴ * (1 - (2 : ℂ) • (tPortM * tPortMᴴ)) =
      -groverIterate ((unampT B t₁ t₂).evalW G) (tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂)
        (Q := Q)) tPortM := by
    rw [groverIterate, conjTranspose_mul]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((unampT B t₁ t₂).evalW G) (((unampT B t₁ t₂).evalW G)ᴴ), hUU,
      Matrix.one_mul]
    module
  induction q with
  | zero => simp [termC]
  | succ q ih =>
    rw [termC, WCirc.evalW, WCirc.evalW, WCirc.evalW, WCirc.evalW, WCirc.evalW_adj, ih, pow_succ',
      ← hround]
    simp only [WCirc.evalW, Matrix.mul_assoc]

end Circuit

section Bound

variable {T : Type*} [DecidableEq T] {d L K₁ K₂ Q : ℕ} [NeZero d] [NeZero Q] {B : ℕ} [NeZero B]

/-- The terminal column vector: `U_{:,j}/2` with the failure amplitude `√(1 - ‖U_{:,j}‖²/4)`
(`= √(3/4)` for a unitary `U`). -/
noncomputable def tVec (U : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) : Fin d ⊕ Unit → ℂ
  | Sum.inl i => U i j / 2
  | Sum.inr _ => ((Real.sqrt (1 - ∑ i, ‖U i j / 2‖ ^ 2) : ℝ) : ℂ)

/-- The vector read at the index register (a default off the valid indices). -/
noncomputable def tVecI (U : Matrix (Fin d) (Fin d) ℂ) : Fin d ⊕ Fin L → Fin d ⊕ Unit → ℂ
  | Sum.inl j => tVec U j
  | Sum.inr _ => tVec U 0

theorem sum_col_norm_sq {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ unitaryGroup (Fin d) ℂ)
    (j : Fin d) : ∑ i, ‖U i j‖ ^ 2 = 1 := by
  have h : (star U * U) j j = 1 := by rw [hU.1, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h
  have e : ∀ i, star U j i * U i j = ((‖U i j‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [Matrix.star_apply, Complex.star_def, Complex.conj_mul']; push_cast; ring
  simp only [e] at h
  exact_mod_cast h

theorem tVec_norm' {U : Matrix (Fin d) (Fin d) ℂ} (j : Fin d) (h : ∑ i, ‖U i j / 2‖ ^ 2 ≤ 1) :
    ∑ x, ‖tVec U j x‖ ^ 2 = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [tVec, Finset.univ_unique, Finset.sum_singleton]
  rw [norm_sq_ofReal_sqrt (by linarith)]
  ring

theorem tVec_norm {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ unitaryGroup (Fin d) ℂ) (j : Fin d) :
    ∑ x, ‖tVec U j x‖ ^ 2 = 1 := by
  refine tVec_norm' j ?_
  have e : ∀ i, ‖U i j / 2‖ ^ 2 = ‖U i j‖ ^ 2 / 4 := fun i => by rw [norm_div, div_pow]; norm_num
  simp only [e, ← Finset.sum_div, sum_col_norm_sq hU j]
  norm_num

/-- A column of a matrix has `ℓ²` norm at most the operator norm. -/
theorem sum_colEntry_normSq_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix m n ℂ) (j : n) : ∑ i, ‖X i j‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  have h := sum_row_normSq_le Xᴴ j
  rw [norm_conjTranspose'] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) h
  rw [conjTranspose_apply, norm_star]

/-- Minkowski's inequality in `ℓ²`: `‖f + g‖ ≤ ‖f‖ + ‖g‖`, squared. -/
theorem sum_sq_tri {X : Type*} [Fintype X] {f g : X → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ x, ‖f x‖ ^ 2 ≤ a ^ 2) (hg : ∑ x, ‖g x‖ ^ 2 ≤ b ^ 2) :
    ∑ x, ‖f x + g x‖ ^ 2 ≤ (a + b) ^ 2 := by
  have hsa : Real.sqrt (∑ x, ‖f x‖ ^ 2) ≤ a := (Real.sqrt_le_sqrt hf).trans (Real.sqrt_sq ha).le
  have hsb : Real.sqrt (∑ x, ‖g x‖ ^ 2) ≤ b := (Real.sqrt_le_sqrt hg).trans (Real.sqrt_sq hb).le
  calc ∑ x, ‖f x + g x‖ ^ 2 ≤ ∑ x, (‖f x‖ + ‖g x‖) ^ 2 :=
        Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ (Real.sqrt (∑ x, ‖f x‖ ^ 2) + Real.sqrt (∑ x, ‖g x‖ ^ 2)) ^ 2 :=
        sum_sq_add_le _ _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    _ ≤ (a + b) ^ 2 := by gcongr

theorem sum_norm_sq_discAmp {X : Type*} [Fintype X] [DecidableEq X] {v : X → ℂ}
    (hv : ∑ x, ‖v x‖ ^ 2 = 1) (Q B : ℕ) [NeZero Q] : ∑ x, ‖discAmp v Q B x‖ ^ 2 = 1 := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have e : ∀ x, ‖discAmp v Q B x‖ ^ 2 = (intervalLen v Q x : ℝ) / Q := fun x => by
    rw [discAmp, norm_mul, norm_binPhase, one_mul, norm_sq_ofReal_sqrt (by positivity)]
  simp only [e, ← Finset.sum_div]
  rw [← Nat.cast_sum, sum_intervalLen hv, div_self hQ.ne']

/-- **The terminal words from records**: the column records `rt` (one record set per index) at the
tags `t₁, t₂`. -/
def termWordR (B : ℕ) [NeZero B] (rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit))
    (t₁ t₂ : T) (t : T) (y : TReg d L K₁ K₂ Q) : Fin (K₁ + K₂) → ZMod 2 :=
  if t = t₁ then wordR₁ K₁ K₂ Q B codeT (rt y.1) lgT y.2.2.2
  else if t = t₂ then wordR₂ K₁ K₂ Q B decT (rt y.1) y.2.2.1.1
  else 0

/-- **The terminal words**: the column records of `U` at the tags `t₁, t₂`. -/
noncomputable def termWord (B : ℕ) [NeZero B] (U : Matrix (Fin d) (Fin d) ℂ) (t₁ t₂ : T) :
    T → TReg d L K₁ K₂ Q → Fin (K₁ + K₂) → ZMod 2 :=
  termWordR B (fun i => discRecs Q B (tVecI U i)) t₁ t₂

theorem unampT_tagsIn (B : ℕ) [NeZero B] (t₁ t₂ : T) :
    (unampT (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B t₁ t₂).TagsIn
      fun t => t = t₁ ∨ t = t₂ :=
  ⟨WCirc.tagsIn_lift _ (stdPrep_tagsIn _ _ _), trivial, trivial, trivial⟩

theorem termC_tagsIn (B : ℕ) [NeZero B] (t₁ t₂ : T) (q : ℕ) :
    (termC (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B t₁ t₂ q).TagsIn
      fun t => t = t₁ ∨ t = t₂ := by
  induction q with
  | zero => exact unampT_tagsIn B t₁ t₂
  | succ q ih =>
    exact ⟨ih, trivial, WCirc.tagsIn_adj (unampT_tagsIn B t₁ t₂), trivial, unampT_tagsIn B t₁ t₂⟩

theorem submatrix_equiv_mul_ket {Y Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z] (A : Matrix Z Z ℂ) (e : Y ≃ Z) (y : Y) (p : Y) :
    (A.submatrix e e * ket y) p () = (A * ket (e y)) (e p) () := by
  rw [mul_ket_apply', mul_ket_apply']; rfl

/-- The clean action of the lifted terminal column preparation, from valid records. -/
theorem colT_ketR (G : T → TReg d L K₁ K₂ Q → Fin (K₁ + K₂) → ZMod 2) (t₁ t₂ : T)
    (hKT : 2 * d ≤ 2 ^ K₁) (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂)
    (j : Fin d) {r : Recs (Fin d ⊕ Unit)} (hr : r.Valid Q B)
    (h₁ : ∀ t : Fin Q, G t₁ (Sum.inl j, (((0, false), false), ((0, (0, 0)), t))) =
      wordR₁ K₁ K₂ Q B codeT r lgT t)
    (h₂ : ∀ x : Fin d ⊕ Unit, G t₂ (Sum.inl j, (((0, false), false),
      ((codeT (d := d) (K₁ := K₁) (lgT x), (0, 0)), 0))) =
      wordR₂ K₁ K₂ Q B decT r (codeT (d := d) (K₁ := K₁) (lgT x)))
    (p : TReg d L K₁ K₂ Q) :
    ((WCirc.lift eT (stdPrep K₁ K₂ Q B codeT t₁ t₂)).evalW G * ket (tPort j) :
      Matrix (TReg d L K₁ K₂ Q) Unit ℂ) p () =
      ∑ x, recAmp Q B r x * (if p = (Sum.inl j, ((lgT x, false), scr₀)) then 1 else 0) := by
  have hcard : Fintype.card (Fin d × Bool) ≤ 2 ^ K₁ := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  have hc := stdPrep_cleanR (B := B) (codeT (d := d) (K₁ := K₁)) (codeT_injective hKT)
    (zcode_self _) t₁ t₂ hr lgT_injective hrec (decT_codeT hKT)
    (fun t y' => G t (eT.symm ((Sum.inl j, false), y'))) h₁ h₂
  rw [WCirc.evalW_lift, submatrix_equiv_mul_ket]
  have he : eT (tPort (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) j) =
      (((Sum.inl j, false), pClean ((0 : Fin d), false)) :
        ExtT d L × PReg (Fin d × Bool) K₁ K₂ Q) := rfl
  rw [he, ket_pair, ctrl_mul_ketC, hc]
  simp only [ketC, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, ket, smul_eq_mul]
  by_cases h' : (eT p).1 = (Sum.inl j, false)
  · rw [ite_eq_left h']
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    refine if_congr ?_ rfl rfl
    obtain ⟨p1, ⟨⟨o, at'⟩, ⟨⟨lb, ⟨rc, pd⟩⟩, off⟩⟩⟩ := p
    simp only [eT, Equiv.coe_fn_mk, pClean, scr₀, Prod.mk.injEq] at h' ⊢
    tauto
  · rw [ite_eq_right h']
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right, mul_zero]
    rintro rfl
    exact h' rfl

/-- The clean action of the lifted terminal column preparation. -/
theorem colT_ket (G : T → TReg d L K₁ K₂ Q → Fin (K₁ + K₂) → ZMod 2) (t₁ t₂ : T)
    (hKT : 2 * d ≤ 2 ^ K₁) (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂)
    {U : Matrix (Fin d) (Fin d) ℂ} (j : Fin d) (hn : ∑ x, ‖tVec U j x‖ ^ 2 = 1)
    (h₁ : ∀ t : Fin Q, G t₁ (Sum.inl j, (((0, false), false), ((0, (0, 0)), t))) =
      word₁ K₁ K₂ Q B codeT (tVec U j) lgT t)
    (h₂ : ∀ x : Fin d ⊕ Unit, G t₂ (Sum.inl j, (((0, false), false),
      ((codeT (d := d) (K₁ := K₁) (lgT x), (0, 0)), 0))) =
      word₂ K₁ K₂ Q B decT (tVec U j) (codeT (d := d) (K₁ := K₁) (lgT x)))
    (p : TReg d L K₁ K₂ Q) :
    ((WCirc.lift eT (stdPrep K₁ K₂ Q B codeT t₁ t₂)).evalW G * ket (tPort j) :
      Matrix (TReg d L K₁ K₂ Q) Unit ℂ) p () =
      ∑ x, discAmp (tVec U j) Q B x * (if p = (Sum.inl j, ((lgT x, false), scr₀)) then 1 else 0) := by
  have hcard : Fintype.card (Fin d × Bool) ≤ 2 ^ K₁ := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  have hc := stdPrep_clean (B := B) (codeT (d := d) (K₁ := K₁)) (codeT_injective hKT)
    (zcode_self _) t₁ t₂ hn lgT_injective hrec (decT_codeT hKT)
    (fun t y' => G t (eT.symm ((Sum.inl j, false), y'))) h₁ h₂
  rw [WCirc.evalW_lift, submatrix_equiv_mul_ket]
  have he : eT (tPort (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) j) =
      (((Sum.inl j, false), pClean ((0 : Fin d), false)) :
        ExtT d L × PReg (Fin d × Bool) K₁ K₂ Q) := rfl
  rw [he, ket_pair, ctrl_mul_ketC, hc]
  simp only [ketC, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, ket, smul_eq_mul]
  by_cases h' : (eT p).1 = (Sum.inl j, false)
  · rw [ite_eq_left h']
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    refine if_congr ?_ rfl rfl
    obtain ⟨p1, ⟨⟨o, at'⟩, ⟨⟨lb, ⟨rc, pd⟩⟩, off⟩⟩⟩ := p
    simp only [eT, Equiv.coe_fn_mk, pClean, scr₀, Prod.mk.injEq] at h' ⊢
    tauto
  · rw [ite_eq_right h']
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right, mul_zero]
    rintro rfl
    exact h' rfl

theorem uRowGate_adj_apply (j : Fin d) :
    (uRowGate d L)ᴴ (Sum.inl 0) (Sum.inl j) = ((Real.sqrt d : ℝ) : ℂ)⁻¹ := by
  rw [conjTranspose_apply, ← mul_ket_apply' (uRowGate d L) (Sum.inl j) (Sum.inl 0), uRowGate_col]
  simp only [uRow, Matrix.of_apply]
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- The swap of the output index into the index register sends the clean output at index `0`
to the data port. -/
theorem tSwap_inv (i : Fin d) :
    (eTs.trans ((Equiv.prodCongr (Equiv.refl _) (decEquiv ⟨Sum.inl, Sum.inl_injective⟩)).trans
      eTs.symm))⁻¹ (tPort (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) i) =
      ((Sum.inl 0, (((i, false), false), scr₀)) : TReg d L K₁ K₂ Q) := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  have h1 : eTs ((Sum.inl 0, (((i, false), false), scr₀)) : TReg d L K₁ K₂ Q) =
      (((false, false), scr₀), (i, Sum.inl 0)) := rfl
  have h2 : (decEquiv ⟨Sum.inl, Sum.inl_injective⟩) (i, (Sum.inl 0 : Fin d ⊕ Fin L)) =
      (0, Sum.inl i) := decFun_code ⟨Sum.inl, Sum.inl_injective⟩ i 0
  rw [Equiv.trans_apply, Equiv.trans_apply, h1, Equiv.prodCongr_apply, Prod.map_apply, h2]
  rfl

/-- The row functional of the fixed gates after the column preparation. -/
theorem tRow_apply (i : Fin d) (r : TReg d L K₁ K₂ Q) :
    (permMat (eTs.trans ((Equiv.prodCongr (Equiv.refl _)
          (decEquiv ⟨Sum.inl, Sum.inl_injective⟩)).trans eTs.symm)) *
        (ctrl fun _ : ExtA d L K₁ K₂ Q => attGate (termAtt d)).submatrix eA eA *
        liftR (uRowGate d L)ᴴ : Matrix (TReg d L K₁ K₂ Q) (TReg d L K₁ K₂ Q) ℂ) (tPort i) r =
      if r.2.1.1 = (i, false) ∧ r.2.2 = scr₀ then
        attGate (termAtt d) false r.2.1.2 * (uRowGate d L)ᴴ (Sum.inl 0) r.1 else 0 := by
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

/-- **The terminal unamplified block**, from valid records: between the data ports it
is `a (rowCtrl r · colCtrl b)` with the exact uniform row `r = 1/√d`, the exact attenuation
`a = 2√d sin θ` and the columns `b` prepared from the records. -/
theorem unampT_blockR (G : T → TReg d L K₁ K₂ Q → Fin (K₁ + K₂) → ZMod 2) (t₁ t₂ : T)
    (hKT : 2 * d ≤ 2 ^ K₁) (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂)
    (ha0 : 0 ≤ termAtt d) (ha1 : termAtt d ≤ 1)
    {rt : Fin d → Recs (Fin d ⊕ Unit)} (hv : ∀ j, (rt j).Valid Q B)
    (h₁ : ∀ (j : Fin d) (t : Fin Q), G t₁ (Sum.inl j, (((0, false), false), ((0, (0, 0)), t))) =
      wordR₁ K₁ K₂ Q B codeT (rt j) lgT t)
    (h₂ : ∀ (j : Fin d) (x : Fin d ⊕ Unit), G t₂ (Sum.inl j, (((0, false), false),
      ((codeT (d := d) (K₁ := K₁) (lgT x), (0, 0)), 0))) =
      wordR₂ K₁ K₂ Q B decT (rt j) (codeT (d := d) (K₁ := K₁) (lgT x))) :
    (tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q))ᴴ * (unampT B t₁ t₂).evalW G *
        tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) =
      ((termAtt d : ℝ) : ℂ) • (rowCtrl (fun (_ : Fin d) (_ : Fin d) => ((Real.sqrt d : ℝ) : ℂ)⁻¹) *
        colCtrl (fun j i => recAmp Q B (rt j) (Sum.inl i))) := by
  rw [tPortM, basisEmb_compress, rowCtrl_mul_colCtrl]
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hW : (unampT (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B t₁ t₂).evalW G =
      (permMat (eTs.trans ((Equiv.prodCongr (Equiv.refl _)
          (decEquiv ⟨Sum.inl, Sum.inl_injective⟩)).trans eTs.symm)) *
        (ctrl fun _ : ExtA d L K₁ K₂ Q => attGate (termAtt d)).submatrix eA eA *
        liftR (uRowGate d L)ᴴ : Matrix (TReg d L K₁ K₂ Q) (TReg d L K₁ K₂ Q) ℂ) *
        (WCirc.lift eT (stdPrep K₁ K₂ Q B codeT t₁ t₂)).evalW G := by
    simp only [unampT, WCirc.evalW]
  rw [hW]
  refine (mul_ket_apply' _ (tPort i) (tPort j)).symm.trans ?_
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [colT_ketR G t₁ t₂ hKT hrec j (hv j) (h₁ j) (h₂ j), tRow_apply, Finset.mul_sum]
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

/-- **The terminal unamplified block**: between the data ports it is
`a (rowCtrl r · colCtrl b)` with the exact uniform row `r = 1/√d`, the exact attenuation
`a = 2√d sin θ` and the discretised columns `b`. -/
theorem unampT_block (G : T → TReg d L K₁ K₂ Q → Fin (K₁ + K₂) → ZMod 2) (t₁ t₂ : T)
    (hKT : 2 * d ≤ 2 ^ K₁) (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂)
    (ha0 : 0 ≤ termAtt d) (ha1 : termAtt d ≤ 1)
    {U : Matrix (Fin d) (Fin d) ℂ} (hn : ∀ j, ∑ x, ‖tVec U j x‖ ^ 2 = 1)
    (h₁ : ∀ (j : Fin d) (t : Fin Q), G t₁ (Sum.inl j, (((0, false), false), ((0, (0, 0)), t))) =
      word₁ K₁ K₂ Q B codeT (tVec U j) lgT t)
    (h₂ : ∀ (j : Fin d) (x : Fin d ⊕ Unit), G t₂ (Sum.inl j, (((0, false), false),
      ((codeT (d := d) (K₁ := K₁) (lgT x), (0, 0)), 0))) =
      word₂ K₁ K₂ Q B decT (tVec U j) (codeT (d := d) (K₁ := K₁) (lgT x))) :
    (tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q))ᴴ * (unampT B t₁ t₂).evalW G *
        tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) =
      ((termAtt d : ℝ) : ℂ) • (rowCtrl (fun (_ : Fin d) (_ : Fin d) => ((Real.sqrt d : ℝ) : ℂ)⁻¹) *
        colCtrl (fun j i => discAmp (tVec U j) Q B (Sum.inl i))) := by
  rw [tPortM, basisEmb_compress, rowCtrl_mul_colCtrl]
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hW : (unampT (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B t₁ t₂).evalW G =
      (permMat (eTs.trans ((Equiv.prodCongr (Equiv.refl _)
          (decEquiv ⟨Sum.inl, Sum.inl_injective⟩)).trans eTs.symm)) *
        (ctrl fun _ : ExtA d L K₁ K₂ Q => attGate (termAtt d)).submatrix eA eA *
        liftR (uRowGate d L)ᴴ : Matrix (TReg d L K₁ K₂ Q) (TReg d L K₁ K₂ Q) ℂ) *
        (WCirc.lift eT (stdPrep K₁ K₂ Q B codeT t₁ t₂)).evalW G := by
    simp only [unampT, WCirc.evalW]
  rw [hW]
  refine (mul_ket_apply' _ (tPort i) (tPort j)).symm.trans ?_
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [colT_ket G t₁ t₂ hKT hrec j (hn j) (h₁ j) (h₂ j), tRow_apply, Finset.mul_sum]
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

/-- **The terminal bound from records** (the circuit proof for any evaluator): with
valid records `rt` whose column `j` prepares `U_{:,j}/2` within `ν` in `ℓ²` on the output labels,
the compressed block of `termC 26` is within `L_{26} ν` of the unitary `U`. -/
theorem termC_boundR (hd1 : 1 ≤ d) (hd : d < 256) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) (hKT : 2 * d ≤ 2 ^ K₁)
    (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) {rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)}
    (hv : ∀ j, (rt (Sum.inl j)).Valid Q B) {ν : ℝ} (hν : 0 ≤ ν)
    (hacc : ∀ j, ∑ i, ‖recAmp Q B (rt (Sum.inl j)) (Sum.inl i) - U i j / 2‖ ^ 2 ≤ ν ^ 2)
    {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q))ᴴ *
        (termC B t₁ t₂ 26).evalW (termWordR B rt t₁ t₂) *
        tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) - U‖ ≤ ampLip 26 * ν := by
  obtain ⟨hq, ha0, ha1, -⟩ := terminal_q26 hd1 hd
  have hW := WCirc.evalW_mem_unitaryGroup
    (termWordR (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B rt t₁ t₂)
    (isUnitary_unampT (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B t₁ t₂)
  have hB := unampT_blockR (termWordR (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B rt t₁ t₂) t₁ t₂
    hKT hrec ha0.le ha1 (rt := fun j => rt (Sum.inl j)) hv
    (fun j t => by simp only [termWordR, ite_true])
    (fun j x => by simp only [termWordR, ite_eq_right ht.symm, ite_true])
  rw [evalW_termC, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (tPortM (d := d) (L := L) (K₁ := K₁)
    (K₂ := K₂) (Q := Q)), Matrix.mul_assoc (tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂)
    (Q := Q))ᴴ]
  have h := terminal_circuit_error (q := 26) hd1 hU hq hW tPortM_isometry tPortM_isometry
    (b := fun j i => recAmp Q B (rt (Sum.inl j)) (Sum.inl i)) (ν₁ := ν) (ν₂ := 0) (ν₃ := 0)
    (r := fun (_ : Fin d) (_ : Fin d) => ((Real.sqrt d : ℝ) : ℂ)⁻¹) (a' := ((termAtt d : ℝ) : ℂ))
    (fun j => (sum_inl_le' (fun x => ‖recAmp Q B (rt (Sum.inl j)) x‖ ^ 2)
      fun _ => by positivity).trans (sum_norm_sq_recAmp (hv j)).le) hν hacc
    (fun i => by
      have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have e : ‖(((Real.sqrt d : ℝ) : ℂ))⁻¹‖ ^ 2 = (d : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          inv_pow, Real.sq_sqrt hd'.le]
      simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_inv_cancel₀ hd'.ne'])
    le_rfl (fun i => by simp) (by rw [termAtt, sub_self, norm_zero]) hB
  simpa using h

/-- **The records of Corollary D.2 of a perturbed matrix meet the terminal tolerance**: for `‖U' - U‖ ≤ e ≤ 1` and the interval budgets, the records of the columns of `U'` are
valid and prepare `U_{:,j}/2` within `δ + e/2`. -/
theorem discRecs_tVec_good {U U' : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ unitaryGroup (Fin d) ℂ)
    {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hUe : ‖U' - U‖ ≤ e) {δ : ℝ} (hδ : 0 < δ)
    (hQ : 8 * (Fintype.card (Fin d ⊕ Unit) : ℝ) / δ ^ 2 ≤ Q) (hBB : 2 * Real.pi / δ ≤ B)
    (j : Fin d) :
    (discRecs Q B (tVec U' j)).Valid Q B ∧
      ∑ i, ‖recAmp Q B (discRecs Q B (tVec U' j)) (Sum.inl i) - U i j / 2‖ ^ 2 ≤
        (δ + e / 2) ^ 2 := by
  have hU1 : ‖U‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hU
  have hU'n : ‖U'‖ ≤ 2 := by have := norm_sub_norm_le U' U; linarith
  have hcol' : ∑ i, ‖U' i j / 2‖ ^ 2 ≤ 1 := by
    have h := sum_colEntry_normSq_le U' j
    have e : ∀ i, ‖U' i j / 2‖ ^ 2 = ‖U' i j‖ ^ 2 / 4 := fun i => by
      rw [norm_div, div_pow]; norm_num
    simp only [e, ← Finset.sum_div]
    have : ‖U'‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg U']
    rw [div_le_one (by norm_num)]
    linarith
  have hn : ∑ x, ‖tVec U' j x‖ ^ 2 = 1 := tVec_norm' j hcol'
  refine ⟨discRecs_valid hn Q B, ?_⟩
  simp only [recAmp_discRecs]
  have h1 : ∑ i, ‖discAmp (tVec U' j) Q B (Sum.inl i) - U' i j / 2‖ ^ 2 ≤ δ ^ 2 :=
    (sum_inl_le' (fun x => ‖discAmp (tVec U' j) Q B x - tVec U' j x‖ ^ 2)
      fun _ => by positivity).trans (discretize_error_le hn hδ hQ hBB)
  have h2 : ∑ i, ‖(U' i j - U i j) / 2‖ ^ 2 ≤ (e / 2) ^ 2 := by
    have h := sum_colEntry_normSq_le (U' - U) j
    have e2 : ∀ i, ‖(U' i j - U i j) / 2‖ ^ 2 = ‖(U' - U) i j‖ ^ 2 / 4 := fun i => by
      rw [Matrix.sub_apply, norm_div, div_pow]; norm_num
    simp only [e2, ← Finset.sum_div]
    have : ‖U' - U‖ ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hUe 2
    have h4 : ((2 : ℝ)) ^ 2 = 4 := by norm_num
    rw [div_pow, h4, div_le_div_iff_of_pos_right (by norm_num)]
    linarith
  have h3 := sum_sq_tri hδ.le (by positivity) h1 h2
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) h3
  congr 2
  ring

/-- **The terminal bound** (with the input precision of Appendix E.6): with the
terminal words of a computed matrix `U'` with `‖U' - U‖ ≤ e ≤ 1` and the interval budgets
`Q ≥ 8·2^{K₁}/δ²`, `B ≥ 2π/δ`, the compressed block of `termC 26` is within `L_{26} (δ + e/2)` of
the unitary `U`. This is `termC_boundR` for the records of Corollary D.2 of `U'`. -/
theorem termC_bound (hd1 : 1 ≤ d) (hd : d < 256) {U U' : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hUe : ‖U' - U‖ ≤ e)
    {δ : ℝ} (hδ : 0 < δ) (hKT : 2 * d ≤ 2 ^ K₁)
    (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q)
    (hBB : 2 * Real.pi / δ ≤ B) {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q))ᴴ *
        (termC B t₁ t₂ 26).evalW (termWord B U' t₁ t₂) *
        tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) - U‖ ≤
      ampLip 26 * (δ + e / 2) := by
  have hX : Fintype.card (Fin d ⊕ Unit) ≤ 2 ^ K₁ := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
  have g := discRecs_tVec_good (Q := Q) (B := B) hU he he1 hUe hδ (q_bound hδ hX hQ) hBB
  unfold termWord
  exact termC_boundR (rt := fun i => discRecs Q B (tVecI U' i)) hd1 hd hU hKT hrec
    (fun j => (g j).1) (by positivity) (fun j => (g j).2) ht

/-- The terminal bound with the exact words (`U' = U`). -/
theorem termC_bound_exact (hd1 : 1 ≤ d) (hd : d < 256) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) {δ : ℝ} (hδ : 0 < δ) (hKT : 2 * d ≤ 2 ^ K₁)
    (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q)
    (hBB : 2 * Real.pi / δ ≤ B) {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q))ᴴ *
        (termC B t₁ t₂ 26).evalW (termWord B U t₁ t₂) *
        tPortM (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) - U‖ ≤ ampLip 26 * δ := by
  have h := termC_bound (L := L) hd1 hd hU le_rfl zero_le_one (by rw [sub_self, norm_zero]) hδ hKT
    hrec hQ hBB ht
  simpa using h

end Bound

end LinearQuerySynthesis
