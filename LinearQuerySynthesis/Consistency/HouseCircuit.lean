/-
* `hhCirc_queries`: `4N + 2` Boolean queries, all gates unitary;
* `hhCirc_card`: at most `2^{10⌈log₂ N⌉ + 12e + 56}` register states;
* `hhCirc_error`: on the clean workspace the circuit is within `4N·2^{-e} + η` of
  `J H_N ⋯ H_1 diag(φ)`.

The error proof follows Eq. (G.21): the step counter makes the circuit block diagonal, so on the
clean register it is `(∏_σ P_σ (I - 2|0,0⟩⟨0,0|) P_σ†) D`, every factor is compared with the exact
reflection through `reflection_perturbation` (the operator-norm bound on the whole register, so the
work register is reused), the preparation errors are those of `Dense.prep` (Corollary D.2), and the
diagonal operation is exact on the clean register (`HouseDefs` reflection and diagonal lemmas).
-/
import LinearQuerySynthesis.Consistency.HouseDefs

/-! # Proposition G.1: the Householder oracle circuit (queries, register states, error) -/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Kronecker

set_option synthInstance.maxSize 8192

namespace LinearQuerySynthesis

namespace Householder

open Matrix Exec

/-! ### Matrix helpers -/

section Helpers

variable {S Y X Z : Type*} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
  [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- A controlled gate on the block `σ` of `S × Y`. -/
theorem hh_ctrl_mul_blk (F : S → Matrix Y Y ℂ) (σ : S) :
    ctrl F * basisEmb (fun r : Y => (σ, r)) = basisEmb (fun r : Y => (σ, r)) * F σ := by
  ext ⟨s, y⟩ r
  rw [mul_basisEmb_apply, ctrl_apply]
  simp only [Matrix.mul_apply, basisEmb, Matrix.of_apply, Prod.mk.injEq, ite_mul, one_mul,
    zero_mul]
  by_cases h : s = σ
  · subst h; simp
  · simp [h]

theorem hh_ctrl_mul_blk_assoc {W : Type*} (F : S → Matrix Y Y ℂ) (σ : S) (M : Matrix Y W ℂ) :
    ctrl F * (basisEmb (fun r : Y => (σ, r)) * M) = basisEmb (fun r : Y => (σ, r)) * (F σ * M) := by
  rw [← Matrix.mul_assoc, hh_ctrl_mul_blk, Matrix.mul_assoc]

/-- The column vector of a function. -/
def hhCol (v : X → ℂ) : Matrix X Unit ℂ := Matrix.of fun x _ => v x

omit [DecidableEq X] [Fintype X] in
theorem hh_col_mul_colH (v : X → ℂ) :
    hhCol v * (hhCol v)ᴴ = Matrix.of fun i j => v i * star (v j) := by
  ext i j
  simp [hhCol, Matrix.mul_apply, conjTranspose_apply]

omit [DecidableEq X] in
theorem hh_col_isometry {v : X → ℂ} (hv : ∑ i, ‖v i‖ ^ 2 = 1) : (hhCol v)ᴴ * hhCol v = 1 := by
  ext u u'
  have hu : u = u' := Subsingleton.elim _ _
  subst hu
  simp only [Matrix.mul_apply, conjTranspose_apply, hhCol, Matrix.of_apply, Matrix.one_apply_eq]
  have h : ∀ i, star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  simp only [h]
  rw [← Complex.ofReal_sum, hv, Complex.ofReal_one]

omit [DecidableEq X] [Fintype Z] in
theorem hh_basisEmb_mul_col (f : X → Z) (v : X → ℂ) :
    basisEmb f * hhCol v = ∑ x, v x • ket (f x) := by
  ext z u
  simp only [Matrix.mul_apply, basisEmb, hhCol, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, ket, smul_eq_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]

/-- A matrix with the basis states `f x` as eigenvectors acts as a diagonal on `basisEmb f`. -/
theorem hh_mul_basisEmb_of_eig (A : Matrix Z Z ℂ) (f : X → Z) (d : X → ℂ)
    (h : ∀ x, A * ket (f x) = d x • ket (f x)) : A * basisEmb f = basisEmb f * diagonal d := by
  ext p x
  rw [mul_basisEmb_apply, Matrix.mul_diagonal]
  have := congrFun (congrFun (h x) p) ()
  simp only [Matrix.mul_apply, ket, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply, smul_eq_mul] at this
  rw [this]
  simp [basisEmb]

/-- A diagonal matrix has norm at most the largest modulus of its entries. -/
theorem hh_norm_diagonal_le {d : X → ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖d x‖ ≤ c) :
    ‖diagonal d‖ ≤ c := by
  refine norm_le_of_orthogonal_cols (fun j j' hjj' => ?_) hc (fun j => ?_)
  · refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : i = j
    · subst h1; simp [hjj']
    · simp [h1]
  · rw [Finset.sum_eq_single j]
    · simp only [diagonal_apply_eq]; exact pow_le_pow_left₀ (norm_nonneg _) (h j) 2
    · intro i _ hi; simp [hi]
    · simp

/-- A lifted circuit through the identity equivalence is a controlled circuit. -/
theorem hh_evalW_lift_refl {T : Type*} {K : ℕ} (G : T → S × Y → Fin K → ZMod 2)
    (c : WCirc T K Y) :
    (WCirc.lift (Equiv.refl (S × Y)) c).evalW G = ctrl fun σ => c.evalW fun t r => G t (σ, r) := by
  rw [WCirc.evalW_lift]; rfl


/-- The isometric image of the reflection about `c` (`J (I - 2cc†) = (I - 2(Jc)(Jc)†) J`). -/
theorem hh_emb_refl (J : Matrix Z X ℂ) (hJ : Jᴴ * J = 1) (c : Matrix X Unit ℂ) :
    J * (1 - (2 : ℂ) • (c * cᴴ)) = (1 - (2 : ℂ) • ((J * c) * (J * c)ᴴ)) * J := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul, conjTranspose_mul, Matrix.mul_assoc, hJ]

/-- **One reflection in Eq. (G.21), bounded by Eq. (G.7)**: an implemented reflection about `p` against the
isometric image of the exact reflection about `c`, on the whole register. -/
theorem hh_refl_cmp (J : Matrix Z X ℂ) (hJ : Jᴴ * J = 1) {p : Matrix Z Unit ℂ} (hp : pᴴ * p = 1)
    {c : Matrix X Unit ℂ} (hc : cᴴ * c = 1) :
    ‖(1 - (2 : ℂ) • (p * pᴴ)) * J - J * (1 - (2 : ℂ) • (c * cᴴ))‖ ≤ 4 * ‖p - J * c‖ := by
  have hw : (J * c)ᴴ * (J * c) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul, hc]
  rw [hh_emb_refl J hJ c, ← Matrix.sub_mul]
  calc _ ≤ ‖(1 - (2 : ℂ) • (p * pᴴ)) - (1 - (2 : ℂ) • ((J * c) * (J * c)ᴴ))‖ * ‖J‖ :=
        norm_mul_le' _ _
    _ ≤ (4 * ‖p - J * c‖) * 1 :=
        mul_le_mul (reflection_perturbation hp hw) (norm_le_one_of_isometry hJ) (norm_nonneg _)
          (by positivity)
    _ = _ := mul_one _


omit [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X] in
/-- A unitary image of a basis state is a unit vector. -/
theorem hh_unitary_ket {A : Matrix Z Z ℂ} (hA : A ∈ unitaryGroup Z ℂ) (s : Z) :
    (A * ket s)ᴴ * (A * ket s) = 1 := by
  have hAA : Aᴴ * A = 1 := by simpa [star_eq_conjTranspose] using hA.1
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hAA, Matrix.one_mul]
  exact ket_isometry s

end Helpers

/-- For a unit vector, `refl v = 1 - 2 v v†`. -/
theorem hh_refl_eq_of_unit {N : ℕ} {v : Fin N → ℂ} (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    refl v = 1 - (2 : ℂ) • (hhCol v * (hhCol v)ᴴ) := by
  rw [refl, hv, hh_col_mul_colH]; norm_num

theorem hh_refl_mem {N : ℕ} {v : Fin N → ℂ} (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    refl v ∈ unitaryGroup (Fin N) ℂ := by
  rw [hh_refl_eq_of_unit hv]; exact reflection_mem_unitaryGroup (hh_col_isometry hv)

/-! ### The circuit -/

section Circuit

open _root_.LinearQuerySynthesis.Dense

variable (N e : ℕ) [NeZero N]

omit [NeZero N] in
/-- The block of the step counter `σ`. -/
theorem hh_step_blk (σ : Fin (N + 1)) :
    permMat (stepPerm N e) * basisEmb (fun r : Dense.Reg N e => ((σ, r) : HReg N e)) =
      basisEmb (fun r : Dense.Reg N e => ((σ + 1, r) : HReg N e)) := by
  rw [permMat_mul_basisEmb]; rfl

omit [NeZero N] in
theorem hh_step_blk_assoc {W : Type*} (σ : Fin (N + 1)) (M : Matrix (Dense.Reg N e) W ℂ) :
    permMat (stepPerm N e) * (basisEmb (fun r : Dense.Reg N e => ((σ, r) : HReg N e)) * M) =
      basisEmb (fun r : Dense.Reg N e => ((σ + 1, r) : HReg N e)) * M := by
  rw [← Matrix.mul_assoc, hh_step_blk]

/-- The preparation read at the step counter `σ`. -/
noncomputable def hhA (y : Fin (N + 1) → Fin N → QC) (κ : Fin N → Fin (Bn e)) (σ : Fin (N + 1)) :
    Matrix (Dense.Reg N e) (Dense.Reg N e) ℂ :=
  (prepW N e).evalW fun t r => hhWords N e y κ t (σ, r)

/-- The implemented reflection at the step counter `σ`. -/
noncomputable def hhRf (y : Fin (N + 1) → Fin N → QC) (κ : Fin N → Fin (Bn e)) (σ : Fin (N + 1)) :
    Matrix (Dense.Reg N e) (Dense.Reg N e) ℂ :=
  hhA N e y κ σ * (zeroRefl N e * (hhA N e y κ σ)ᴴ)

/-- The product of the implemented reflections of the steps `1, …, i` (step `i` leftmost). -/
noncomputable def hhPr (y : Fin (N + 1) → Fin N → QC) (κ : Fin N → Fin (Bn e)) (i : ℕ) :
    Matrix (Dense.Reg N e) (Dense.Reg N e) ℂ :=
  ((List.range i).map fun k => hhRf N e y κ (Fin.ofNat (N + 1) (k + 1))).reverse.prod

variable {N e}

omit [NeZero N] in
theorem hh_ofNat_succ (i : ℕ) : Fin.ofNat (N + 1) i + 1 = Fin.ofNat (N + 1) (i + 1) := by
  apply Fin.ext
  simp [Fin.val_add, Nat.add_mod]

omit [NeZero N] in
theorem hh_ofNat_N : Fin.ofNat (N + 1) N + 1 = 0 := by
  rw [hh_ofNat_succ]; apply Fin.ext; simp

omit [NeZero N] in
theorem hh_succ_eq_ofNat (j : Fin N) : j.succ = Fin.ofNat (N + 1) ((j : ℕ) + 1) := by
  apply Fin.ext
  rw [Fin.val_succ, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem hhPr_succ (y : Fin (N + 1) → Fin N → QC) (κ : Fin N → Fin (Bn e)) (i : ℕ) :
    hhPr N e y κ (i + 1) = hhRf N e y κ (Fin.ofNat (N + 1) (i + 1)) * hhPr N e y κ i := by
  simp [hhPr, List.range_succ]

theorem hh_reflW_blk (y : Fin (N + 1) → Fin N → QC) (κ : Fin N → Fin (Bn e)) (σ : Fin (N + 1))
    {W : Type*} (M : Matrix (Dense.Reg N e) W ℂ) :
    (reflW N e).evalW (hhWords N e y κ) *
        (basisEmb (fun r : Dense.Reg N e => ((σ, r) : HReg N e)) * M) =
      basisEmb (fun r : Dense.Reg N e => ((σ + 1, r) : HReg N e)) * (hhRf N e y κ (σ + 1) * M) := by
  simp only [reflW, WCirc.evalW, hh_evalW_lift_refl, WCirc.evalW_adj, Matrix.mul_assoc,
    hh_step_blk_assoc, hh_ctrl_mul_blk_assoc, hhRf, hhA]

theorem hh_reflLoop_blk (y : Fin (N + 1) → Fin N → QC) (κ : Fin N → Fin (Bn e)) (i : ℕ)
    {W : Type*} (M : Matrix (Dense.Reg N e) W ℂ) :
    (reflLoop N e i).evalW (hhWords N e y κ) *
        (basisEmb (fun r : Dense.Reg N e => (((0 : Fin (N + 1)), r) : HReg N e)) * M) =
      basisEmb (fun r : Dense.Reg N e => ((Fin.ofNat (N + 1) i, r) : HReg N e)) *
        (hhPr N e y κ i * M) := by
  induction i with
  | zero =>
    simp [reflLoop, WCirc.evalW, hhPr]
  | succ i ih =>
    rw [reflLoop, WCirc.evalW, Matrix.mul_assoc, ih, hh_reflW_blk, hhPr_succ, hh_ofNat_succ,
      Matrix.mul_assoc]

/-- The whole word circuit on the block of step `0`. -/
theorem hh_hhW_blk (y : Fin (N + 1) → Fin N → QC) (κ : Fin N → Fin (Bn e))
    {W : Type*} (M : Matrix (Dense.Reg N e) W ℂ) :
    (hhW N e).evalW (hhWords N e y κ) *
        (basisEmb (fun r : Dense.Reg N e => (((0 : Fin (N + 1)), r) : HReg N e)) * M) =
      basisEmb (fun r : Dense.Reg N e => (((0 : Fin (N + 1)), r) : HReg N e)) *
        (hhPr N e y κ N * ((diagW N e).evalW (fun t r => hhWords N e y κ t (0, r)) * M)) := by
  simp only [hhW, WCirc.evalW, hh_evalW_lift_refl, Matrix.mul_assoc, hh_ctrl_mul_blk_assoc,
    hh_reflLoop_blk, hh_step_blk_assoc, hh_ofNat_N]

/-! #### Queries, unitarity, width -/

theorem hh_reflW_queries : (reflW N e).queries = 4 := by
  simp [reflW, prepW, stdPrep_queries]

theorem hh_reflLoop_queries (i : ℕ) : (reflLoop N e i).queries = 4 * i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [reflLoop, WCirc.queries_seq, ih, hh_reflW_queries]; ring

theorem hh_hhW_isUnitary : (hhW N e).IsUnitary := by
  have hprep : (prepW N e).IsUnitary := stdPrep_isUnitary _ _ _
  have hZ : zeroRefl N e ∈ unitaryGroup _ ℂ := reflection_mem_unitaryGroup (ket_isometry _)
  have hrefl : (reflW N e).IsUnitary :=
    ⟨permMat_mem_unitaryGroup _, WCirc.isUnitary_lift _ (WCirc.isUnitary_adj hprep),
      ctrl_mem_unitaryGroup fun _ => hZ, WCirc.isUnitary_lift _ hprep⟩
  have hloop : ∀ i, (reflLoop N e i).IsUnitary := by
    intro i
    induction i with
    | zero => exact Submonoid.one_mem _
    | succ i ih => exact ⟨ih, hrefl⟩
  refine ⟨WCirc.isUnitary_lift _ ⟨trivial, ctrl_mem_unitaryGroup fun _ =>
    binPhase_smul_mem_unitaryGroup _ _, trivial⟩, hloop N, permMat_mem_unitaryGroup _⟩

variable (N e)

/-- The step counter moved out of the compiled register. -/
def hhRegEquiv : CReg Bool (K₁ N + K₂ N e) (HReg N e) ≃
    Fin (N + 1) × CReg Bool (K₁ N + K₂ N e) (Dense.Reg N e) where
  toFun p := (p.1.1.2.2.1, (((p.1.1.1, (p.1.1.2.1, p.1.1.2.2.2)), p.1.2), ()))
  invFun q := (((q.2.1.1.1, (q.2.1.1.2.1, (q.1, q.2.1.1.2.2))), q.2.1.2), ())
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The query count** `4N + 2` (`O(N)` Boolean queries, Proposition G.1) and unitarity. -/
theorem hhCirc_queries : (hhCirc N e).queries = 4 * N + 2 ∧ (hhCirc N e).IsUnitary := by
  refine ⟨?_, isUnitary_compile hh_hhW_isUnitary⟩
  rw [hhCirc, queries_compile]
  simp only [hhW, WCirc.queries_seq, WCirc.queries_lift, WCirc.queries_gate, hh_reflLoop_queries]
  simp [diagW]
  ring

/-- **The width** in the oracle-circuit model (the count of `Dense.card_reg`, with the step
counter): the whole register, with the oracle address and response, has at most
`2^{10⌈log₂ N⌉ + 12e + 56}` states. -/
theorem hhCirc_card :
    Fintype.card (CReg Bool (K₁ N + K₂ N e) (HReg N e)) ≤ 2 ^ (10 * Nat.clog 2 N + 12 * e + 56) := by
  have hD := card_reg N e
  have h1 : Fintype.card (CReg Bool (K₁ N + K₂ N e) (HReg N e)) =
      (N + 1) * Fintype.card (CReg Bool (K₁ N + K₂ N e) (Dense.Reg N e)) := by
    rw [Fintype.card_congr (hhRegEquiv N e), Fintype.card_prod, Fintype.card_fin]
  have hN1 : N + 1 ≤ 2 ^ (Nat.clog 2 N + 1) := by
    have := Nat.le_pow_clog (by norm_num : 1 < 2) N
    rw [pow_succ]; have := Nat.one_le_two_pow (n := Nat.clog 2 N); omega
  rw [h1]
  calc (N + 1) * Fintype.card (CReg Bool (K₁ N + K₂ N e) (Dense.Reg N e))
      ≤ 2 ^ (Nat.clog 2 N + 1) * 2 ^ (9 * Nat.clog 2 N + 12 * e + 55) := Nat.mul_le_mul hN1 hD
    _ = 2 ^ (10 * Nat.clog 2 N + 12 * e + 56) := by rw [← pow_add]; congr 1; ring


/-! #### The error on the clean workspace -/

variable {N e}

/-- The phases of the diagonal operation. -/
noncomputable def hhB (κ : Fin N → Fin (Bn e)) (x : Fin N) : ℂ := binPhase (Bn e) ((κ x : ℕ) : ℤ)

theorem hh_add_self {K : ℕ} (w : Fin K → ZMod 2) : w + w = 0 := by
  simpa using word_add_add_self 0 w

/-- **The diagonal operation is exact on the clean register** (Appendix G.1, “Implementation and total error”): load the record word of the
data index, apply its phase, erase the word. -/
theorem hh_diagW_clean (y : Fin (N + 1) → Fin N → QC) (κ : Fin N → Fin (Bn e)) (x : Fin N) :
    (diagW N e).evalW (fun t r => hhWords N e y κ t (0, r)) * ket (pClean x : Dense.Reg N e) =
      hhB κ x • ket (pClean x : Dense.Reg N e) := by
  have hk : kFld (K₂ N e) (Qn N e) (Bn e) (recCode (K₂ N e) (Qn N e) (Bn e) (0, 0, κ x)) =
      ((κ x : ℕ) : ℤ) := by
    rw [kFld, recDec_recCode (rec_fits N e)]
  have h1 : (lensLR.xorEquiv fun r : Dense.Reg N e => hhWords N e y κ false (0, r)) (pClean x) =
      ((x, (0, (recCode (K₂ N e) (Qn N e) (Bn e) (0, 0, κ x), 0))), 0) := by
    simp [BitLens.xorEquiv, BitLens.xorFun, lensLR, pClean, hhWords]
  have h2 : (lensLR.xorEquiv fun r : Dense.Reg N e => hhWords N e y κ false (0, r))
      ((x, (0, (recCode (K₂ N e) (Qn N e) (Bn e) (0, 0, κ x), 0))), 0) = pClean x := by
    simp [BitLens.xorEquiv, BitLens.xorFun, lensLR, pClean, hhWords, hh_add_self]
  simp only [diagW, WCirc.evalW, Matrix.mul_assoc, permMat_mul_ket, h1]
  rw [ket_pair, ctrl_mul_ketC]
  simp only [hk, Matrix.smul_mul, Matrix.one_mul, ketC_smul, ← ket_pair, Matrix.mul_smul,
    permMat_mul_ket, h2, hhB]

theorem hh_diagW_emb (y : Fin (N + 1) → Fin N → QC) (κ : Fin N → Fin (Bn e)) :
    (diagW N e).evalW (fun t r => hhWords N e y κ t (0, r)) *
        basisEmb (pClean : Fin N → Dense.Reg N e) =
      basisEmb (pClean : Fin N → Dense.Reg N e) * diagonal (hhB κ) :=
  hh_mul_basisEmb_of_eig _ _ _ (hh_diagW_clean y κ)

theorem hhA_mem (y : Fin (N + 1) → Fin N → QC) (κ : Fin N → Fin (Bn e)) (σ : Fin (N + 1)) :
    hhA N e y κ σ ∈ unitaryGroup _ ℂ :=
  WCirc.evalW_mem_unitaryGroup _ (stdPrep_isUnitary _ _ _)

theorem hhRf_eq (y : Fin (N + 1) → Fin N → QC) (κ : Fin N → Fin (Bn e)) (σ : Fin (N + 1)) :
    hhRf N e y κ σ = 1 - (2 : ℂ) • ((hhA N e y κ σ * ket (pClean (0 : Fin N) : Dense.Reg N e)) *
      (hhA N e y κ σ * ket (pClean (0 : Fin N) : Dense.Reg N e))ᴴ) := by
  rw [hhRf, ← Matrix.mul_assoc, zeroRefl]; exact householder_reflection (hhA_mem y κ σ) _

theorem hhRf_mem (y : Fin (N + 1) → Fin N → QC) (κ : Fin N → Fin (Bn e)) (σ : Fin (N + 1)) :
    hhRf N e y κ σ ∈ unitaryGroup _ ℂ := by
  rw [hhRf_eq]
  refine reflection_mem_unitaryGroup ?_
  exact hh_unitary_ket (hhA_mem y κ σ) _

/-- **The preparation of Corollary D.2 at a reflection step** (`Dense.prep` on the word level). -/
theorem hh_prep_err (y : Fin (N + 1) → Fin N → QC) (κ : Fin N → Fin (Bn e)) {σ : Fin (N + 1)}
    (hσ : σ ≠ 0) {v : Fin N → ℂ} (hv : ∑ x, ‖v x‖ ^ 2 = 1)
    (hy : ∑ x, ‖QC.toC (y σ x) - v x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ e / 10) ^ 2) :
    ‖hhA N e y κ σ * ket (pClean (0 : Fin N) : Dense.Reg N e) -
        basisEmb (pClean : Fin N → Dense.Reg N e) * hhCol v‖ ≤
      (1 / 2 : ℝ) ^ e := by
  obtain ⟨hS, herr⟩ := prep_err N e v hv (y σ) hy
  have hG : (fun t r => hhWords N e y κ t (σ, r)) = Dense.words N e (y σ) := by
    funext t r; simp [hhWords, hσ]
  have h := stdPrep_cleanR (code N) (code_injective N) (code_zero N) false true
    (recs_valid N e (y σ) hS) (lg := id) Function.injective_id (rec_fits N e) (dec := dec N)
    (fun x => dec_code N x) (Dense.words N e (y σ)) (fun _ => rfl) (fun _ => rfl)
  rw [hhA, hG, prepW, h, hh_basisEmb_mul_col, ← Finset.sum_sub_distrib]
  simp only [id, ← sub_smul]
  exact norm_sum_smul_ket pClean pClean_injective _ (by positivity) herr

/-- The exact reflections of the steps `1, …, i` (step `i` leftmost). -/
noncomputable def hhPv (v : Fin (N + 1) → Fin N → ℂ) (i : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  ((List.range i).map fun k => refl (v (Fin.ofNat (N + 1) (k + 1)))).reverse.prod

omit [NeZero N] in
theorem hhPv_succ (v : Fin (N + 1) → Fin N → ℂ) (i : ℕ) :
    hhPv v (i + 1) = refl (v (Fin.ofNat (N + 1) (i + 1))) * hhPv v i := by
  simp [hhPv, List.range_succ]

omit [NeZero N] in
theorem hh_ofNat_ne_zero {i : ℕ} (hi : i + 1 ≤ N) : Fin.ofNat (N + 1) (i + 1) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  simp at this

omit [NeZero N] in
theorem hhPv_mem (v : Fin (N + 1) → Fin N → ℂ) (hv : ∀ σ, σ ≠ 0 → ∑ x, ‖v σ x‖ ^ 2 = 1) (i : ℕ)
    (hi : i ≤ N) : hhPv v i ∈ unitaryGroup (Fin N) ℂ := by
  induction i with
  | zero => simp [hhPv]
  | succ i ih =>
    rw [hhPv_succ]
    exact Submonoid.mul_mem _ (hh_refl_mem (hv _ (hh_ofNat_ne_zero hi))) (ih (by omega))

theorem hhPr_mem (y : Fin (N + 1) → Fin N → QC) (κ : Fin N → Fin (Bn e)) (i : ℕ) :
    hhPr N e y κ i ∈ unitaryGroup _ ℂ := by
  induction i with
  | zero => simp [hhPr]
  | succ i ih => rw [hhPr_succ]; exact Submonoid.mul_mem _ (hhRf_mem y κ _) ih

/-- **Eq. (G.21), the reflections**: the implemented reflections of the steps `1, …, i` against the
exact ones, on the clean data register: at most `4 i 2^{-e}`. -/
theorem hh_prod_err (y : Fin (N + 1) → Fin N → QC) (κ : Fin N → Fin (Bn e))
    (v : Fin (N + 1) → Fin N → ℂ) (hv : ∀ σ, σ ≠ 0 → ∑ x, ‖v σ x‖ ^ 2 = 1)
    (hy : ∀ σ, σ ≠ 0 → ∑ x, ‖QC.toC (y σ x) - v σ x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ e / 10) ^ 2) (i : ℕ)
    (hi : i ≤ N) :
    ‖hhPr N e y κ i * basisEmb (pClean : Fin N → Dense.Reg N e) -
        basisEmb (pClean : Fin N → Dense.Reg N e) * hhPv v i‖ ≤ 4 * i * (1 / 2 : ℝ) ^ e := by
  set J := basisEmb (pClean : Fin N → Dense.Reg N e) with hJdef
  have hJ : Jᴴ * J = 1 := basisEmb_isometry pClean_injective
  induction i with
  | zero => simp [hhPr, hhPv]
  | succ i ih =>
    have hσ := hh_ofNat_ne_zero (N := N) hi
    set σ := Fin.ofNat (N + 1) (i + 1)
    have hRv := hh_refl_eq_of_unit (hv σ hσ)
    have hstep : ‖hhRf N e y κ σ * J - J * refl (v σ)‖ ≤ 4 * (1 / 2 : ℝ) ^ e := by
      rw [hhRf_eq, hRv]
      refine (hh_refl_cmp J hJ (hh_unitary_ket (hhA_mem y κ σ) _)
        (hh_col_isometry (hv σ hσ))).trans ?_
      have := hh_prep_err y κ hσ (hv σ hσ) (hy σ hσ)
      linarith
    rw [hhPr_succ, hhPv_succ]
    have e1 : hhRf N e y κ σ * hhPr N e y κ i * J - J * (refl (v σ) * hhPv v i) =
        hhRf N e y κ σ * (hhPr N e y κ i * J - J * hhPv v i) +
          (hhRf N e y κ σ * J - J * refl (v σ)) * hhPv v i := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [e1]
    calc _ ≤ ‖hhRf N e y κ σ * (hhPr N e y κ i * J - J * hhPv v i)‖ +
          ‖(hhRf N e y κ σ * J - J * refl (v σ)) * hhPv v i‖ := norm_add_le _ _
      _ = ‖hhPr N e y κ i * J - J * hhPv v i‖ + ‖hhRf N e y κ σ * J - J * refl (v σ)‖ := by
          rw [norm_unitary_mul (hhRf_mem y κ σ), norm_mul_unitary (hhPv_mem v hv i (by omega))]
      _ ≤ 4 * i * (1 / 2 : ℝ) ^ e + 4 * (1 / 2 : ℝ) ^ e := add_le_add (ih (by omega)) hstep
      _ = 4 * ((i + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ e := by push_cast; ring

omit [NeZero N] in
theorem hh_Pv_eq (v : Fin (N + 1) → Fin N → ℂ) :
    ((List.finRange N).reverse.map fun j : Fin N => refl (v j.succ)).prod = hhPv v N := by
  have hf : (fun j : Fin N => refl (v j.succ)) =
      (fun k => refl (v (Fin.ofNat (N + 1) (k + 1)))) ∘ Fin.val := by
    funext j; simp only [Function.comp, hh_succ_eq_ofNat]
  rw [hhPv, hf, List.map_reverse, ← List.map_map, List.map_coe_finRange_eq_range]

variable (N e)

/-- **The circuit realises `H_1 ⋯ H_N V₀` on the clean workspace** (Eq. (G.2) and Appendix G.1, “Implementation and total error”): for unit vectors
`v σ` supplied as `y σ` within `2^{-e}/10`, and unit phases `φ` supplied as residues `κ` with
`|e^{2πiκ_x/B} - φ_x| ≤ η`, the oracle circuit is within `4N·2^{-e} + η` of
`J R_N ⋯ R_1 diag(φ)`, where `R_σ` is the reflection about `v σ`, applied at step `σ`; step `N` is the
last one applied, so it is the leftmost factor of the product below. For the vectors of `hhVecs`, `v σ` is the stored vector of QR step `N + 1 - σ`, so this is the manuscript's `J H_1 ⋯ H_N diag(φ)`. -/
theorem hhCirc_error (y : Fin (N + 1) → Fin N → QC) (κ : Fin N → Fin (Bn e))
    (v : Fin (N + 1) → Fin N → ℂ) (hv : ∀ σ, σ ≠ 0 → ∑ x, ‖v σ x‖ ^ 2 = 1)
    (hy : ∀ σ, σ ≠ 0 → ∑ x, ‖QC.toC (y σ x) - v σ x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ e / 10) ^ 2)
    (φ : Fin N → ℂ) {η : ℝ} (hφ : ∀ x, ‖binPhase (Bn e) ((κ x : ℕ) : ℤ) - φ x‖ ≤ η) :
    ‖(hhCirc N e).eval (hhOracle N e y κ) * hhEmb N e -
        hhEmb N e * (((List.finRange N).reverse.map fun j : Fin N => refl (v j.succ)).prod *
          diagonal φ)‖ ≤ 4 * N * (1 / 2 : ℝ) ^ e + η := by
  set J := basisEmb (pClean : Fin N → Dense.Reg N e) with hJdef
  set B0 := basisEmb (fun r : Dense.Reg N e => (((0 : Fin (N + 1)), r) : HReg N e)) with hB0
  have hJ : Jᴴ * J = 1 := basisEmb_isometry pClean_injective
  have hB : B0ᴴ * B0 = 1 := basisEmb_isometry fun r r' h => by simpa using h
  have hC : (cleanEmb (T := Bool) (K := K₁ N + K₂ N e) (Y := HReg N e))ᴴ *
      cleanEmb (T := Bool) (K := K₁ N + K₂ N e) (Y := HReg N e) = 1 :=
    basisEmb_isometry cleanPt_injective
  have hEmb : hhEmb N e = cleanEmb * (B0 * J) := by
    rw [hB0, hJdef, basisEmb_mul_basisEmb, cleanEmb, basisEmb_mul_basisEmb]; rfl
  have hη : 0 ≤ η := (norm_nonneg _).trans (hφ ⟨0, NeZero.pos N⟩)
  rw [hh_Pv_eq, hEmb, ← Matrix.mul_assoc, hhCirc, hhOracle, compile_correct, Matrix.mul_assoc,
    hh_hhW_blk, hh_diagW_emb, ← hB0, ← hJdef]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_sub, ← Matrix.mul_sub, norm_isometry_mul hC, norm_isometry_mul hB]
  have e1 : hhPr N e y κ N * (J * diagonal (hhB κ)) - J * (hhPv v N * diagonal φ) =
      (hhPr N e y κ N * J - J * hhPv v N) * diagonal (hhB κ) +
        J * (hhPv v N * diagonal fun x => hhB κ x - φ x) := by
    rw [← diagonal_sub]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  rw [e1]
  have hb : ‖diagonal (hhB κ)‖ ≤ 1 :=
    hh_norm_diagonal_le zero_le_one fun x => by rw [hhB, norm_binPhase]
  have hd : ‖diagonal fun x => hhB κ x - φ x‖ ≤ η := hh_norm_diagonal_le hη hφ
  have hP := hh_prod_err y κ v hv hy N le_rfl
  calc _ ≤ ‖(hhPr N e y κ N * J - J * hhPv v N) * diagonal (hhB κ)‖ +
        ‖J * (hhPv v N * diagonal fun x => hhB κ x - φ x)‖ := norm_add_le _ _
    _ ≤ ‖hhPr N e y κ N * J - J * hhPv v N‖ * ‖diagonal (hhB κ)‖ +
        ‖diagonal fun x => hhB κ x - φ x‖ := by
        rw [norm_isometry_mul hJ, norm_unitary_mul (hhPv_mem v hv N le_rfl)]
        exact add_le_add (norm_mul_le' _ _) le_rfl
    _ ≤ 4 * N * (1 / 2 : ℝ) ^ e * 1 + η :=
        add_le_add (mul_le_mul hP hb (norm_nonneg _) (by positivity)) hd
    _ = _ := by ring

end Circuit

end Householder

end LinearQuerySynthesis
