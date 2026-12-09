import LinearQuerySynthesis.RandomSubcubic.LookupUndo
import LinearQuerySynthesis.StageCircuit

/-! # A basis-recovery circuit on the same tagged oracle as the encoders

The core can leave work dirty: only its compressed block on the word-zero
port is tested. Unitarity implies the *left* intertwining relation needed
to compose its block with the two-query recovery, without an intermediate
projection. All other tags of the oracle remain unrestricted.
-/
namespace LinearQuerySynthesis.RandomSubcubic.QuantumAssembly
open Matrix LookupUndo
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

section General
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- If a unitary acts by a unitary on an embedded sector, leakage from the
orthogonal complement cannot subsequently contribute to this sector. -/
theorem left_intertwines {C : Matrix Y Y ℂ} {V : Matrix X X ℂ} {J : Matrix Y X ℂ}
    (hc : C ∈ unitaryGroup Y ℂ) (hv : V ∈ unitaryGroup X ℂ)
    (hi : C * J = J * V) : Jᴴ * C = V * Jᴴ := by
  have hc' : Cᴴ * C = 1 := by simpa [star_eq_conjTranspose] using hc.1
  have hv' : V * Vᴴ = 1 := by simpa [star_eq_conjTranspose] using hv.2
  have hh : Cᴴ * J = J * Vᴴ := calc
    Cᴴ * J = Cᴴ * ((J * V) * Vᴴ) := by rw [Matrix.mul_assoc J, hv', Matrix.mul_one]
    _ = J * Vᴴ := by rw [← hi, ← Matrix.mul_assoc Cᴴ, ← Matrix.mul_assoc Cᴴ, hc', Matrix.one_mul]
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose hh

variable {T : Type} [Fintype T] [DecidableEq T] {k : ℕ}

omit [Fintype X] [DecidableEq X] in
/-- Word-to-Boolean compilation preserves the compressed block between
any two logical ports, even if the circuit leaks outside those ports. -/
theorem compile_block (c : WCirc T k Y) (G : T → Y → Bits k) (P J : Matrix Y X ℂ) :
    (cleanEmb (Y := Y) (T := T) (K := k) * P)ᴴ * (compile c).eval (tagOracle G) *
      (cleanEmb (Y := Y) (T := T) (K := k) * J) = Pᴴ * c.evalW G * J := by
  let E : Matrix (CReg T k Y) Y ℂ := cleanEmb
  have he : Eᴴ * E = 1 := basisEmb_isometry cleanPt_injective
  change (E * P)ᴴ * (compile c).eval (tagOracle G) * (E * J) = Pᴴ * c.evalW G * J
  have h := compile_correct G c
  change (compile c).eval (tagOracle G) * E = E * c.evalW G at h
  rw [Matrix.conjTranspose_mul]
  calc
    _ = Pᴴ * (Eᴴ * ((compile c).eval (tagOracle G) * E)) * J := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, ← Matrix.mul_assoc Eᴴ, he, Matrix.one_mul]


/-- The encoder estimate for a *mixed* stage, followed by exact unmixing.
Here the assumptions are on the input encoder, output encoder, and compressed
child separately. There is no unproved assumption on the parent block and
no loss depending on the number of histories. -/
theorem stage_bound {Z : Type} [Fintype Z] [DecidableEq Z]
    {J : Matrix Y X ℂ} {Q : Matrix Y Z ℂ} {E O : Matrix Z X ℂ}
    {C A B W : Matrix Y Y ℂ} {F : Matrix Z Z ℂ} {R U : Matrix X X ℂ}
    (hJ : Jᴴ * J = 1) (hQ : Qᴴ * Q = 1) (hE : ‖E‖ ≤ 1) (hO : ‖O‖ ≤ 1)
    (hA : A ∈ unitaryGroup Y ℂ) (hC : ‖C‖ ≤ 1)
    (hW : W ∈ unitaryGroup Y ℂ) (hR : R ∈ unitaryGroup X ℂ) (hw : W * J = J * Rᴴ)
    {δi δo α : ℝ} (hi : ‖A * J - Q * E‖ ≤ δi) (ho : ‖B * J - Q * O‖ ≤ δo)
    (hf : ‖Qᴴ * C * Q - F‖ ≤ α) :
    ‖Jᴴ * (W * (Bᴴ * C * A)) * J - U‖ ≤ δo + δi + α + ‖Oᴴ * F * E - R * U‖ := by
  have hR' : Rᴴ ∈ unitaryGroup X ℂ := by rw [← star_eq_conjTranspose]; exact Unitary.star_mem hR
  have hleft := left_intertwines (J := J) hW hR' hw
  have h1 : R * Rᴴ = 1 := by simpa [star_eq_conjTranspose] using hR.2
  rw [← Matrix.mul_assoc Jᴴ, hleft,
    ← norm_unitary_mul hR (Rᴴ * Jᴴ * (Bᴴ * C * A) * J - U), Matrix.mul_sub,
    ← Matrix.mul_assoc R, ← Matrix.mul_assoc R, ← Matrix.mul_assoc R, h1, Matrix.one_mul]
  exact stage_error (V := R * U) hE hO hJ hQ hA hC hi ho hf

end General

section Tagged
variable {H D T : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
variable {k : ℕ}

/-- The program names one tag for the selected word, leaving other tags to the core.
Both occurrences read the same function of the history. -/
def recover (t : T) (F : Bits k → Matrix D D ℂ) : WCirc T k (Reg H D k) :=
  .seq (.look t lens) (.seq (.gate (interpreter F)) (.look t lens))

theorem recover_unitary {F : Bits k → Matrix D D ℂ} (hF : ∀ w, F w ∈ unitaryGroup D ℂ)
    (t : T) : (recover (H := H) t F).IsUnitary :=
  ⟨trivial, ctrl_mem_unitaryGroup (fun hw => hF hw.2), trivial⟩

theorem recover_clean (G : T → Reg H D k → Bits k) (t : T) (g : H → Bits k)
    (ht : G t = table (D := D) g ()) (F : Bits k → Matrix D D ℂ) :
    (recover (H := H) t F).evalW G * slot (D := D) (fun _ : H => 0) =
      slot (fun _ : H => 0) * ctrl (fun h => F (g h)) := by
  change (permMat (lens.xorEquiv (G t)) * interpreter F * permMat (lens.xorEquiv (G t))) * _ = _
  rw [ht]
  exact eval_clean g F

/-- Appending the actual word's adjoint to the unprojected core preserves its
compressed error *exactly*. The core is unrestricted; in particular no
bound on its off-port blocks, nor any block-diagonality in H, is required. -/
theorem recovered_error
    (G : T → Reg H D k → Bits k) (t : T) (g : H → Bits k)
    (ht : G t = table (D := D) g ()) (V : Bits k → Matrix D D ℂ)
    (hV : ∀ w, V w ∈ unitaryGroup D ℂ) (core : WCirc T k (Reg H D k))
    (U : Matrix (H × D) (H × D) ℂ) :
    let J := slot (D := D) (fun _ : H => (0 : Bits k))
    let c := WCirc.seq core (recover t (fun w => (V w)ᴴ))
    ‖Jᴴ * c.evalW G * J - U‖ =
      ‖Jᴴ * core.evalW G * J - ctrl (fun h => V (g h)) * U‖ := by
  dsimp only
  let J := slot (D := D) (fun _ : H => (0 : Bits k))
  let R := ctrl (fun h => V (g h))
  let u := recover (H := H) t (fun w => (V w)ᴴ)
  have hR : R ∈ unitaryGroup _ ℂ := ctrl_mem_unitaryGroup (fun h => hV (g h))
  have hV' (w : Bits k) : (V w)ᴴ ∈ unitaryGroup D ℂ := by rw [← star_eq_conjTranspose]; exact Unitary.star_mem (hV w)
  have hu : u.IsUnitary := recover_unitary (H := H) hV' t
  have hj : u.evalW G * J = J * Rᴴ := by
    rw [show Rᴴ = ctrl (fun h => (V (g h))ᴴ) from ctrl_conjTranspose _]
    exact recover_clean G t g ht _
  have hR' : Rᴴ ∈ unitaryGroup (H × D) ℂ := by rw [← star_eq_conjTranspose]; exact Unitary.star_mem hR
  have hleft := left_intertwines (J := J) (WCirc.evalW_mem_unitaryGroup G hu) hR' hj
  have h1 : R * Rᴴ = 1 := by simpa [star_eq_conjTranspose] using hR.2
  change ‖Jᴴ * (u.evalW G * core.evalW G) * J - U‖ = ‖Jᴴ * core.evalW G * J - R * U‖
  rw [← Matrix.mul_assoc Jᴴ, hleft, ← norm_unitary_mul hR,
    Matrix.mul_sub, ← Matrix.mul_assoc R, ← Matrix.mul_assoc R, ← Matrix.mul_assoc R,
    h1, Matrix.one_mul]

/-- Syntactic count for the same physical Boolean-query circuit. -/
theorem recovered_queries [Fintype T] [DecidableEq T] (t : T)
    (F : Bits k → Matrix D D ℂ) (core : WCirc T k (Reg H D k)) :
    (compile (.seq core (recover t F))).queries = core.queries + 2 := by
  rw [queries_compile]
  rfl

end Tagged

section Clean
variable {X Y T : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable [Fintype T] [DecidableEq T] {k : ℕ}

abbrev Aux := Bool × Bool

omit [Fintype Y] [DecidableEq Y] in
private theorem ctrl_swap (C : Matrix Y Y ℂ) :
    (ctrl fun _ : Aux => C).submatrix (Equiv.prodComm Y Aux) (Equiv.prodComm Y Aux) =
      Matrix.kronecker C 1 := by
  ext ⟨y,a⟩ ⟨z,b⟩
  simp only [Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, ctrl_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : a = b <;> simp [h]


/-- This is a single fixed circuit; the extra two bits never enter the original
word function. In particular there is no new draw of a selected basis. -/
noncomputable def attenuate (c : WCirc T k Y) : WCirc T k (Y × Aux) :=
  .seq (.lift (Equiv.prodComm _ _) c) (.gate (Matrix.kronecker 1 had2))

noncomputable def clean (c : WCirc T k Y) (P J : Matrix Y X ℂ) : WCirc T k (Y × Aux) :=
  ampC (K₁ := k) (K₂ := 0) (attenuate c)
    (1 - (2 : ℂ) • (withAncillas P * (withAncillas P)ᴴ))
    (-(1 - (2 : ℂ) • (withAncillas J * (withAncillas J)ᴴ)))

/-- The extra bits affect neither address field nor the old payload. -/
def forwardWords (G : T → Y → Bits k) : T → Y × Aux → Bits k := fun t y => G t y.1

omit [Fintype T] [DecidableEq T] in
theorem attenuate_eval (c : WCirc T k Y) (G : T → Y → Bits k) :
    (attenuate c).evalW (forwardWords G) = Matrix.kronecker (c.evalW G) had2 := by
  have hlift : (WCirc.lift (Equiv.prodComm Y Aux) c).evalW (forwardWords G) =
      Matrix.kronecker (c.evalW G) 1 := by
    rw [WCirc.evalW_lift, ← ctrl_swap]
    rfl
  change Matrix.kronecker 1 had2 * _ = _
  rw [hlift]
  have hk := (Matrix.mul_kronecker_mul (1 : Matrix Y Y ℂ) (c.evalW G) had2
    (1 : Matrix Aux Aux ℂ)).symm
  rw [Matrix.one_mul, Matrix.mul_one] at hk
  exact hk


/-- Pad the data-only circuit to the very same Boolean address as the cleaned
one. Both then use `tagOracle (forwardWords G)`, literally the same bit function. -/
theorem one_pass_block (c : WCirc T k Y) (G : T → Y → Bits k) (P J : Matrix Y X ℂ) :
    let u := WCirc.lift (Equiv.prodComm Y Aux) c
    let E := cleanEmb (Y := Y × Aux) (T := T) (K := k)
    (E * withAncillas P)ᴴ * (compile u).eval (tagOracle (forwardWords G)) *
      (E * withAncillas J) = Pᴴ * c.evalW G * J := by
  dsimp only
  rw [compile_block]
  have hl : (WCirc.lift (Equiv.prodComm Y Aux) c).evalW (forwardWords G) =
      Matrix.kronecker (c.evalW G) 1 := by
    rw [WCirc.evalW_lift, ← ctrl_swap]
    rfl
  rw [hl]
  have hk : Matrix.kronecker (c.evalW G) (1 : Matrix Aux Aux ℂ) = liftR (c.evalW G) := by
    ext ⟨a,b⟩ ⟨a',b'⟩
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, liftR, Matrix.of_apply]
    by_cases h : b = b' <;> simp [h]
  rw [hk]
  change (withZero P (false,false))ᴴ * liftR (c.evalW G) * withZero J (false,false) = _
  rw [Matrix.mul_assoc, liftR_mul_withZero, withZero_conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype T] [DecidableEq T] in
theorem clean_unitary {c : WCirc T k Y} (hc : c.IsUnitary) {P J : Matrix Y X ℂ}
    (hP : Pᴴ * P = 1) (hJ : Jᴴ * J = 1) : (clean c P J).IsUnitary := by
  have hu : (attenuate c).IsUnitary := ⟨WCirc.isUnitary_lift _ hc,
    Matrix.kronecker_mem_unitary (Submonoid.one_mem _) had2_mem_unitaryGroup⟩
  exact isUnitary_ampC (K₁ := k) (K₂ := 0) hu (withAncillas_isometry hJ) (withAncillas_isometry hP)

omit [DecidableEq X] in
theorem clean_queries (c : WCirc T k Y) (P J : Matrix Y X ℂ) :
    (compile (clean c P J)).queries = 3 * c.queries := by
  simp [clean, queries_ampC, attenuate]

/-- From a compressed-block guarantee for an arbitrary core to the actual
clean output of its compiled three-traversal circuit. This estimates the
*entire* output isometry (not just its zero-workspace block). Word values are
the same on all three traversals. The wider tagged address merely projects
away the two auxiliary bits through `forwardWords`. -/
theorem clean_error (c : WCirc T k Y) (hc : c.IsUnitary) (G : T → Y → Bits k)
    {P J : Matrix Y X ℂ} (hP : Pᴴ * P = 1) (hJ : Jᴴ * J = 1)
    {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ)
    {η : ℝ} (hη : ‖Pᴴ * c.evalW G * J - U‖ ≤ η) :
    let E := cleanEmb (Y := Y × Aux) (T := T) (K := k)
    ‖(compile (clean c P J)).eval (tagOracle (forwardWords G)) * (E * withAncillas J) -
      (E * withAncillas P) * U‖ ≤ 2 * Real.sqrt 2 * η := by
  dsimp only
  let E := cleanEmb (Y := Y × Aux) (T := T) (K := k)
  have he : Eᴴ * E = 1 := basisEmb_isometry cleanPt_injective
  have hsem : (clean c P J).evalW (forwardWords G) =
      oaaRound (Matrix.kronecker (c.evalW G) had2) (withAncillas J) (withAncillas P) := by
    rw [clean, evalW_ampC (K₁ := k) (K₂ := 0) (forwardWords G) (attenuate c) (withAncillas J) (withAncillas P), attenuate_eval]
  have hlogical := clean_isometry_error (WCirc.evalW_mem_unitaryGroup G hc)
    hJ hP hU hη
  rw [← hsem] at hlogical
  have hout := compile_correct (forwardWords G) (clean c P J)
  change (compile (clean c P J)).eval (tagOracle (forwardWords G)) * E =
    E * (clean c P J).evalW (forwardWords G) at hout
  change ‖_ * (E * withAncillas J) - (E * withAncillas P) * U‖ ≤ _
  rw [← Matrix.mul_assoc, hout, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_sub]
  exact norm_mul_le_of_norm_le_one (norm_le_one_of_isometry he) hlogical


/-- Full joint (data and workspace) diamond error, with the same random tape
and the same Boolean oracle as the one-pass theorem. -/
theorem clean_joint (c : WCirc T k Y) (hc : c.IsUnitary) (G : T → Y → Bits k)
    {P J : Matrix Y X ℂ} (hP : Pᴴ * P = 1) (hJ : Jᴴ * J = 1)
    {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ)
    {η : ℝ} (hη : ‖Pᴴ * c.evalW G * J - U‖ ≤ η) :
    let E := cleanEmb (Y := Y × Aux) (T := T) (K := k)
    Channels.DiamondNormLE
      (Channels.conjMap ((compile (clean c P J)).eval (tagOracle (forwardWords G)) *
        (E * withAncillas J)) - Channels.conjMap ((E * withAncillas P) * U))
      (2 * (2 * Real.sqrt 2 * η)) := by
  dsimp only
  let E := cleanEmb (Y := Y × Aux) (T := T) (K := k)
  have he : Eᴴ * E = 1 := basisEmb_isometry cleanPt_injective
  have hu := OCirc.eval_mem_unitaryGroup (tagOracle (forwardWords G))
    (isUnitary_compile (clean_unitary hc hP hJ))
  apply Channels.diamondNormLE_conjMap_sub_conjMap_of_le
  · rw [Channels.norm_toOp, norm_unitary_mul hu]
    exact norm_mul_le_of_norm_le_one (norm_le_one_of_isometry he)
      (norm_le_one_of_isometry (withAncillas_isometry hJ))
  · rw [Channels.norm_toOp]
    exact norm_mul_le_of_norm_le_one (norm_mul_le_of_norm_le_one (norm_le_one_of_isometry he)
      (norm_le_one_of_isometry (withAncillas_isometry hP))) (norm_le_one_of_mem_unitaryGroup hU)
  · rw [Channels.norm_toOp]
    exact clean_error c hc G hP hJ hU hη

end Clean

end LinearQuerySynthesis.RandomSubcubic.QuantumAssembly
