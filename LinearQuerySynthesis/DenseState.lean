/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.BitCostBound

/-!
# A dense state with clean workspace (Corollary D.2)

"A normalised vector of dimension `D₀` supplied to sufficient precision has a deterministic
two-query preparation to clean error `η`, using `O(log(D₀+1) + log(1/η))` qubits and polynomially
many gates in that width. For a single dense vector, its oracle evaluator can be constructed and run
in `D₀ poly(log(D₀+1) + log(1/η))` bit operations."

Here `η = 2^{-e}` and the vector has `D ≥ 1` entries. The construction (`Dense`):

* the parameters: `Q = 2^q`, `q = ⌈log₂ D⌉ + 2e + 8` (so `2D/Q ≤ (η/10)²`), phases on `B = 2^{e+4}`
  steps, angle-search precision `2e + 18`, label codes of `⌈log₂ D⌉` bits and record codes of
  `2q + e + 6` bits;
* the records of the supplied Gaussian-rational vector `y` (`Dense.recs`): the interval lengths
  `⌊Q c_{x+1}⌋ - ⌊Q c_x⌋` of the normalised masses `|y_x|² / ∑_j |y_j|²` in the order of the labels
  and the phase residues of the entries by the executable angle search
  (`angleIdx`);
* the circuit (`Dense.circ`): Lemma D.1 with the fixed gates of `stdPrep` and the two record lookups,
  compiled to **two Boolean queries** (`circ_queries`) of the oracle `Dense.oracle y`.

**`Dense.prep`**: for every unit vector `v` and every `y` with `‖y - v‖₂ ≤ η/10`, the circuit maps
the clean register with label `0` to within `η` of `∑_x v_x |x⟩` with clean workspace
(normalisation `2‖y - v‖`, grid `√(2D/Q)`, phases `π/B` plus the root errors of the angle search). **`Dense.card_reg`**: the register has at most `2^{9⌈log₂ D⌉ + 12e + 55}` states.
**`Dense.round_input`**: rounding `v` to `⌈log₂ D⌉ + e + 4` bits per real coordinate gives such a `y`.

The classical cost: **`Dense.bitC`** computes one oracle bit with every operation counted
(the total mass, the masses and interval lengths of all labels, the interval search or the label
decoding, one phase residue, the record, the codes and the parity; `bitC_val`), and
**`Dense.bitC_cost_le`** bounds it by `cDense · D · W⁵`, `W = ⌈log₂ D⌉ + e + bi + 1`, for an input
with denominators `2^{bi}`. **`Dense.corollary_4_2`** collects the statement.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix Exec

namespace Dense

variable (D e : ℕ)

/-- The interval resolution `Q = 2^q`, `q = ⌈log₂ D⌉ + 2e + 8`. -/
def q : ℕ := Nat.clog 2 D + 2 * e + 8

/-- The phase resolution `B = 2^b`, `b = e + 4`. -/
def bP : ℕ := e + 4

/-- The precision of the roots of unity in the angle search. -/
def prec : ℕ := 2 * e + 18

/-- The bits of a label code. -/
def K₁ : ℕ := Nat.clog 2 D

/-- The bits of a record code, so that `(Q + 1)² B ≤ 2^{K₂}`. -/
def K₂ : ℕ := 2 * q D e + bP e + 2

/-- `Q = 2^q`. -/
abbrev Qn : ℕ := 2 ^ q D e

/-- `B = 2^b`. -/
abbrev Bn : ℕ := 2 ^ bP e

/-- The register of the preparation (`PReg`): label, label word, record word, scratch, offset. -/
abbrev Reg : Type := PReg (Fin D) (K₁ D) (K₂ D e) (Qn D e)

theorem card_le : D ≤ 2 ^ K₁ D := Nat.le_pow_clog (by norm_num) D

theorem rec_fits : (Qn D e + 1) * (Qn D e + 1) * Bn e ≤ 2 ^ K₂ D e := by
  have h1 : Qn D e + 1 ≤ 2 ^ (q D e + 1) := by
    unfold Qn; rw [pow_succ]; have := Nat.one_le_two_pow (n := q D e); omega
  calc (Qn D e + 1) * (Qn D e + 1) * Bn e ≤ 2 ^ (q D e + 1) * 2 ^ (q D e + 1) * 2 ^ bP e := by
        gcongr
    _ = 2 ^ K₂ D e := by rw [← pow_add, ← pow_add]; unfold K₂; congr 1; ring

variable [NeZero D]

/-- The code of the labels, with the clean label `0` at the zero word. -/
def code : Fin D → Fin (K₁ D) → ZMod 2 := zcode (Fin D) (K₁ D) (0 : Fin D)

/-- The decoder of the label words. -/
def dec (w : Fin (K₁ D) → ZMod 2) : Fin D := (zdec (Fin D) (K₁ D) (0 : Fin D) w).getD 0

theorem code_injective : Function.Injective (code D) :=
  zcode_injective (α := Fin D) _ (show D ≤ 2 ^ K₁ D from card_le D)

theorem code_zero : code D 0 = 0 := zcode_self (α := Fin D) _

theorem dec_code (x : Fin D) : dec D (code D x) = x := by
  simp only [dec, code, zdec_zcode (α := Fin D) (show D ≤ 2 ^ K₁ D from card_le D), Option.getD_some]

/-! ### The records and the words -/

/-- The total mass `∑_j |y_j|²`. -/
def tot (y : Fin D → QC) : ℚ := ∑ x, QC.normSq (y x)

/-- The normalised masses `|y_x|² / ∑_j |y_j|²`. -/
def mass (y : Fin D → QC) (x : Fin D) : ℚ := QC.normSq (y x) / tot D y

/-- **The records of the supplied vector `y`**: the interval lengths of the
normalised masses in the order of the labels, and the phase residues of the entries. -/
def recs (y : Fin D → QC) : Recs (Fin D) :=
  ⟨lensQ (Qn D e) (mass D y) (Enum.labels (Fin D)), fun x => angleIdx (prec e) (bP e) (y x)⟩

/-- The words of the two lookups: tag `false` reads the offset, tag `true` the label word. -/
def words (y : Fin D → QC) (t : Bool) (r : Reg D e) : Fin (K₁ D + K₂ D e) → ZMod 2 :=
  if t then wordR₂ (K₁ D) (K₂ D e) (Qn D e) (Bn e) (dec D) (recs D e y) r.1.2.1
  else wordR₁ (K₁ D) (K₂ D e) (Qn D e) (Bn e) (code D) (recs D e y) id r.2

/-- **The oracle of the supplied vector `y`**: `f(w, (t, r)) = G_t(r) · w` (`tagOracle`). -/
def oracle (y : Fin D → QC) : CAddr Bool (K₁ D + K₂ D e) (Reg D e) → ZMod 2 :=
  tagOracle (words D e y)

/-- **The circuit**: Lemma D.1 with the fixed gates of `stdPrep` and its two lookups, compiled to
Boolean queries. It does not depend on the vector. -/
noncomputable def circ : OCirc (CAddr Bool (K₁ D + K₂ D e) (Reg D e)) Unit :=
  compile (stdPrep (K₁ D) (K₂ D e) (Qn D e) (Bn e) (code D) false true)

/-- **Two queries.** -/
theorem circ_queries : (circ D e).queries = 2 := by
  rw [circ, queries_compile, stdPrep_queries]

theorem circ_isUnitary : (circ D e).IsUnitary := isUnitary_compile (stdPrep_isUnitary _ _ _)

/-- The register with clean workspace and logical target `x`. -/
abbrev cl (x : Fin D) : CReg Bool (K₁ D + K₂ D e) (Reg D e) := cleanPt (pClean x)

theorem cl_injective : Function.Injective (cl D e) := fun x x' h => by
  have := cleanPt_injective h
  simpa [pClean] using this

theorem cleanEmb_ket (r : Reg D e) :
    cleanEmb (T := Bool) (K := K₁ D + K₂ D e) * ket r = ket (cleanPt r) := by
  ext p u
  simp only [cleanEmb, basisEmb, ket, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The circuit prepares the records exactly**: on the clean register with label `0` it gives
`∑_x e^{2πi k_x/B} √(d_x/Q) |x⟩` with clean workspace, for valid records. -/
theorem prep_exact (y : Fin D → QC) (hr : (recs D e y).Valid (Qn D e) (Bn e)) :
    (circ D e).eval (oracle D e y) * ket (cl D e 0) =
      ∑ x, recAmp (Qn D e) (Bn e) (recs D e y) x • ket (cl D e x) := by
  have h1 := compile_correct (words D e y)
    (stdPrep (K₁ D) (K₂ D e) (Qn D e) (Bn e) (code D) false true)
  have h2 := stdPrep_cleanR (code D) (code_injective D) (code_zero D) false true hr
    (lg := id) Function.injective_id (rec_fits D e) (dec := dec D) (fun x => dec_code D x)
    (words D e y) (fun _ => rfl) (fun _ => rfl)
  rw [cl, ← cleanEmb_ket, ← Matrix.mul_assoc]
  rw [circ, oracle, h1, Matrix.mul_assoc, h2, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul, cleanEmb_ket]
  rfl

/-! ### The accuracy -/

theorem normSq_nonneg' (z : QC) : 0 ≤ QC.normSq z := by
  unfold QC.normSq; nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]

theorem tot_nonneg (y : Fin D → QC) : 0 ≤ tot D y := Finset.sum_nonneg fun _ _ => normSq_nonneg' _

theorem mass_nonneg (y : Fin D → QC) (x : Fin D) : 0 ≤ mass D y x :=
  div_nonneg (normSq_nonneg' _) (tot_nonneg D y)

theorem sum_mass (y : Fin D → QC) (h : tot D y ≠ 0) : ∑ x, mass D y x = 1 := by
  unfold mass; rw [← Finset.sum_div]; exact div_self h

/-- With a nonzero vector the records are valid. -/
theorem recs_valid (y : Fin D → QC) (h : tot D y ≠ 0) : (recs D e y).Valid (Qn D e) (Bn e) := by
  refine ⟨?_, fun x => ?_⟩
  · show ∑ x, lensQ (Qn D e) (mass D y) (Enum.labels (Fin D)) x = Qn D e
    refine sum_lensQ Enum.labels_nodup Enum.mem_labels (mass_nonneg D y) ?_
    rw [← sum_eq_labels]; exact sum_mass D y h
  · show angleIdx (prec e) (bP e) (y x) < 2 ^ bP e
    unfold angleIdx; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The Euclidean vector of a function. -/
abbrev eu (f : Fin D → ℂ) : EuclideanSpace ℂ (Fin D) := WithLp.toLp 2 f

theorem norm_eu (f : Fin D → ℂ) : ‖eu D f‖ = Real.sqrt (∑ x, ‖f x‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]

theorem eu_sub (f g : Fin D → ℂ) : eu D f - eu D g = eu D (f - g) := rfl

/-- The phase errors: `π/2^b + 2(b - 1)π·28·2^{-prec} ≤ 2^{-e}/2`. -/
theorem phase_budget :
    Real.pi / 2 ^ bP e + 2 * (bP e - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec e)) ≤
      (1 / 2 : ℝ) ^ e / 2 := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  set r : ℝ := (1 / 2 : ℝ) ^ e with hr
  have hr0 : 0 < r := by positivity
  have hb1 : ((bP e - 1 : ℕ) : ℝ) = e + 3 := by
    rw [show bP e - 1 = e + 3 by unfold bP; omega]; push_cast; ring
  have h1 : Real.pi / 2 ^ bP e = Real.pi / 16 * r := by
    rw [hr, bP, pow_add, _root_.one_div_pow]; field_simp; norm_num
  have h2 : (1 / 2 : ℝ) ^ prec e = r * r * (1 / 2) ^ 18 := by
    rw [hr, prec, ← pow_add, ← pow_add]; congr 1; ring
  have hen : e + 3 ≤ 4 * 2 ^ e := by have := Nat.lt_two_pow_self (n := e); omega
  have he : ((e : ℝ) + 3) * r ≤ 4 := by
    have h' : ((e : ℝ) + 3) ≤ 4 * 2 ^ e := by exact_mod_cast hen
    have h2e : (2 : ℝ) ^ e * r = 1 := by rw [hr, ← mul_pow]; norm_num
    nlinarith
  have hr1 : r ≤ 1 := by rw [hr]; exact pow_le_one₀ (by norm_num) (by norm_num)
  rw [h1, h2, hb1]
  have : 2 * ((e : ℝ) + 3) * (Real.pi * (28 * (r * r * (1 / 2) ^ 18))) =
      56 * Real.pi * (((e : ℝ) + 3) * r) * r * (1 / 2) ^ 18 := by ring
  rw [this]
  have h3 : 56 * Real.pi * (((e : ℝ) + 3) * r) * r * (1 / 2) ^ 18 ≤ 56 * 4 * 4 * r * (1 / 2) ^ 18 := by
    have h4 : 0 ≤ ((e : ℝ) + 3) * r := by positivity
    have := mul_le_mul (mul_le_mul_of_nonneg_left hpi4 (by norm_num : (0 : ℝ) ≤ 56)) he h4 (by positivity)
    have h5 : 0 ≤ r * (1 / 2 : ℝ) ^ 18 := by positivity
    nlinarith
  have h6 : Real.pi / 16 * r ≤ 4 / 16 * r := by gcongr
  norm_num at h3 h6 ⊢
  nlinarith

/-- The grid error: `√(2D/Q) ≤ 2^{-e}/10`. -/
theorem grid_budget : Real.sqrt (2 * D / Qn D e) ≤ (1 / 2 : ℝ) ^ e / 10 := by
  set r : ℝ := (1 / 2 : ℝ) ^ e with hr
  have hr0 : 0 < r := by positivity
  have hQ : ((Qn D e : ℕ) : ℝ) = 2 ^ Nat.clog 2 D * 2 ^ (2 * e) * 2 ^ 8 := by
    rw [Qn, q]; push_cast; rw [← pow_add, ← pow_add]
  have hD : (D : ℝ) ≤ 2 ^ Nat.clog 2 D := by exact_mod_cast card_le D
  have h2e : (2 : ℝ) ^ (2 * e) * (r * r) = 1 := by
    rw [hr, ← mul_pow, pow_mul, ← mul_pow]; norm_num
  have hQ0 : (0 : ℝ) < (Qn D e : ℕ) := by positivity
  rw [show (1 / 2 : ℝ) ^ e / 10 = Real.sqrt ((r / 10) ^ 2) by
    rw [Real.sqrt_sq (by positivity)]]
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_iff₀ hQ0, hQ]
  have : (r / 10) ^ 2 * (2 ^ Nat.clog 2 D * 2 ^ (2 * e) * 2 ^ 8) =
      2 ^ Nat.clog 2 D * ((2 : ℝ) ^ (2 * e) * (r * r)) * (2 ^ 8 / 100) := by ring
  rw [this, h2e]
  have : (0 : ℝ) ≤ 2 ^ Nat.clog 2 D := by positivity
  nlinarith

/-- The norm of a combination of distinct basis kets is the `ℓ²` norm of its coefficients. -/
theorem norm_sum_smul_ket {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (f : X → Z) (hf : Function.Injective f) (c : X → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∑ x, ‖c x‖ ^ 2 ≤ δ ^ 2) : ‖∑ x, c x • ket (f x)‖ ≤ δ := by
  have e1 : ∑ x, c x • ket (f x) = basisEmb f * Matrix.of (fun x (_ : Unit) => c x) := by
    ext z u
    simp only [Matrix.sum_apply, Matrix.smul_apply, ket, Matrix.of_apply, smul_eq_mul,
      Matrix.mul_apply, basisEmb]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [e1, norm_isometry_mul (basisEmb_isometry hf)]
  refine norm_le_of_orthogonal_cols (fun j j' hjj' => absurd (Subsingleton.elim j j') hjj') hδ
    (fun j => ?_)
  simpa only [Matrix.of_apply] using h

/-- **The error of the prepared amplitudes**: normalisation `2‖y - v‖ ≤ η/5`,
grid `√(2D/Q) ≤ η/10`, phases `≤ η/2`; in total at most `4η/5`, which leaves `η/5` for the
rotations of an elementary implementation (`GatePrep.lean`). -/
theorem prep_err45 (v : Fin D → ℂ) (hv : ∑ x, ‖v x‖ ^ 2 = 1) (y : Fin D → QC)
    (hy : ∑ x, ‖QC.toC (y x) - v x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ e / 10) ^ 2) :
    tot D y ≠ 0 ∧
      ∑ x, ‖recAmp (Qn D e) (Bn e) (recs D e y) x - v x‖ ^ 2 ≤ (4 / 5 * (1 / 2 : ℝ) ^ e) ^ 2 := by
  set r : ℝ := (1 / 2 : ℝ) ^ e with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr]; exact pow_le_one₀ (by norm_num) (by norm_num)
  set Y := eu D fun x => QC.toC (y x) with hY
  set V := eu D v with hV
  have hVn : ‖V‖ = 1 := by rw [hV, norm_eu, hv, Real.sqrt_one]
  have hYV : ‖Y - V‖ ≤ r / 10 := by
    rw [hY, hV, eu_sub, norm_eu]
    calc Real.sqrt (∑ x, ‖((fun x => QC.toC (y x)) - v) x‖ ^ 2) ≤ Real.sqrt ((r / 10) ^ 2) :=
          Real.sqrt_le_sqrt (by simpa only [Pi.sub_apply] using hy)
      _ = r / 10 := Real.sqrt_sq (by positivity)
  have hYn : 1 - r / 10 ≤ ‖Y‖ := by
    have := norm_sub_norm_le V (V - Y)
    rw [sub_sub_cancel, norm_sub_rev] at this
    linarith
  have hYpos : 0 < ‖Y‖ := by linarith
  have hY0 : Y ≠ 0 := norm_pos_iff.1 hYpos
  have hYsq : ‖Y‖ ^ 2 = ∑ x, ‖QC.toC (y x)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have htot : ((tot D y : ℚ) : ℝ) = ‖Y‖ ^ 2 := by
    rw [hYsq, tot]; push_cast
    exact Finset.sum_congr rfl fun x _ => QC.normSq_eq _
  have hS : tot D y ≠ 0 := by
    intro h0
    have : ‖Y‖ ^ 2 = 0 := by rw [← htot, h0]; simp
    have := pow_pos hYpos 2
    linarith
  refine ⟨hS, ?_⟩
  -- the normalised vector
  set c : ℝ := ‖Y‖⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hYpos
  set u : Fin D → ℂ := fun x => (c : ℂ) * QC.toC (y x) with hu
  have hUe : eu D u = ‖Y‖⁻¹ • Y := by
    ext x
    simp only [hu, hY, PiLp.smul_apply, Complex.real_smul, hc]
  have hUV : ‖eu D u - V‖ ≤ 2 * (r / 10) := by
    rw [hUe]; exact (normalise_error hVn hY0).trans (by linarith)
  have hYne : ‖Y‖ ≠ 0 := hYpos.ne'
  have hnorm_u : ∀ x, ‖u x‖ = c * ‖QC.toC (y x)‖ := by
    intro x
    simp only [hu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
  have hnu : ∀ x, ‖u x‖ ^ 2 = ((mass D y x : ℚ) : ℝ) := by
    intro x
    rw [hnorm_u, mass, Rat.cast_div, htot, QC.normSq_eq, hc]
    field_simp
  have hu1 : ∑ x, ‖u x‖ ^ 2 = 1 := by
    simp only [hnu]
    rw [← Rat.cast_sum, sum_mass D y hS, Rat.cast_one]
  have hQ0 : 0 < Qn D e := Nat.two_pow_pos _
  have : NeZero (Qn D e) := ⟨hQ0.ne'⟩
  have hvalid := recs_valid D e y hS
  have hlen : ∀ x, |((recs D e y).len x : ℝ) / (Qn D e : ℕ) - ‖u x‖ ^ 2| ≤ 2 / (Qn D e : ℕ) := by
    intro x
    rw [hnu]
    exact lensQ_err Enum.labels_nodup Enum.mem_labels (mass_nonneg D y) hQ0 x
  have hzero : ∀ x, u x = 0 → (recs D e y).len x = 0 := by
    intro x hx
    refine lensQ_eq_zero Enum.labels_nodup Enum.mem_labels (mass_nonneg D y) ?_
    have h1 : ‖u x‖ ^ 2 = 0 := by rw [hx]; simp
    rw [hnu] at h1
    exact_mod_cast h1
  have hph : ∀ x, u x ≠ 0 → ‖binPhase (Bn e) ((recs D e y).ph x) - u x / ((‖u x‖ : ℝ) : ℂ)‖ ≤
      Real.pi / 2 ^ bP e + 2 * (bP e - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec e)) := by
    intro x hx
    have hyx : y x ≠ 0 := by
      intro h0; apply hx; simp [hu, h0, QC.toC_zero]
    have hratio : u x / ((‖u x‖ : ℝ) : ℂ) = QC.toC (y x) / ((‖QC.toC (y x)‖ : ℝ) : ℂ) := by
      have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
      rw [hnorm_u, hu]
      push_cast
      rw [mul_div_mul_left _ _ hc']
    rw [hratio]
    have hprec : 7 ≤ prec e := by unfold prec; omega
    have hb : 1 ≤ bP e := by unfold bP; omega
    have hε1 : 28 * (1 / 2 : ℝ) ^ prec e ≤ 1 / 2 := by
      have : (1 / 2 : ℝ) ^ prec e ≤ (1 / 2) ^ 18 := pow_le_pow_of_le_one (by norm_num)
        (by norm_num) (by unfold prec; omega)
      norm_num at this ⊢; linarith
    have hbε : ((bP e - 1 : ℕ) : ℝ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec e)) ≤ Real.pi / 8 := by
      have := phase_budget e
      have hpi := Real.pi_gt_three
      have h0 : 0 ≤ Real.pi / 2 ^ bP e := by positivity
      have hr' : (1 / 2 : ℝ) ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    exact angleIdx_err hprec hb hyx hbε hε1
  have hθ : 0 ≤ Real.pi / 2 ^ bP e + 2 * (bP e - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec e)) := by
    positivity
  have hA := recAmp_err (v := u) hu1 (Q := Qn D e) (B := Bn e) (r := recs D e y) hvalid.1 hlen
    hzero hθ hph
  rw [Fintype.card_fin] at hA
  set R := eu D fun x => recAmp (Qn D e) (Bn e) (recs D e y) x with hR
  have hRU : ‖R - eu D u‖ ≤ r / 2 + r / 10 := by
    rw [hR, eu_sub, norm_eu]
    have h1 : Real.sqrt (∑ x, ‖((fun x => recAmp (Qn D e) (Bn e) (recs D e y) x) - u) x‖ ^ 2) ≤
        Real.pi / 2 ^ bP e + 2 * (bP e - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec e)) +
          Real.sqrt (2 * D / (Qn D e : ℕ)) := by
      rw [show (∑ x, ‖((fun x => recAmp (Qn D e) (Bn e) (recs D e y) x) - u) x‖ ^ 2) =
        ∑ x, ‖recAmp (Qn D e) (Bn e) (recs D e y) x - u x‖ ^ 2 from rfl]
      calc _ ≤ Real.sqrt ((Real.pi / 2 ^ bP e + 2 * (bP e - 1 : ℕ) *
              (Real.pi * (28 * (1 / 2 : ℝ) ^ prec e)) + Real.sqrt (2 * D / (Qn D e : ℕ))) ^ 2) :=
            Real.sqrt_le_sqrt hA
        _ = _ := Real.sqrt_sq (by positivity)
    have h2 := phase_budget e
    have h3 := grid_budget D e
    linarith
  have hRV : ‖R - V‖ ≤ 4 / 5 * r := by
    have := norm_sub_le_norm_sub_add_norm_sub R (eu D u) V
    linarith
  have hfin : ‖R - V‖ ^ 2 = ∑ x, ‖recAmp (Qn D e) (Bn e) (recs D e y) x - v x‖ ^ 2 := by
    rw [hR, hV, eu_sub, EuclideanSpace.norm_sq_eq]; rfl
  rw [← hfin]
  exact pow_le_pow_left₀ (norm_nonneg _) hRV 2

/-- **The error of the prepared amplitudes**: at most `η = 2^{-e}` (`prep_err45`). -/
theorem prep_err (v : Fin D → ℂ) (hv : ∑ x, ‖v x‖ ^ 2 = 1) (y : Fin D → QC)
    (hy : ∑ x, ‖QC.toC (y x) - v x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ e / 10) ^ 2) :
    tot D y ≠ 0 ∧
      ∑ x, ‖recAmp (Qn D e) (Bn e) (recs D e y) x - v x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ e) ^ 2 := by
  obtain ⟨hS, h⟩ := prep_err45 D e v hv y hy
  refine ⟨hS, h.trans (pow_le_pow_left₀ (by positivity) ?_ 2)⟩
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ e := by positivity
  linarith

/-- **Corollary D.2, the preparation**: for every unit vector `v` and every Gaussian-rational `y`
within `2^{-e}/10` of it in `ℓ²`, the two-query circuit with the oracle of `y` maps the clean
register with label `0` to within `2^{-e}` of `∑_x v_x |x⟩` with clean workspace. -/
theorem prep (v : Fin D → ℂ) (hv : ∑ x, ‖v x‖ ^ 2 = 1) (y : Fin D → QC)
    (hy : ∑ x, ‖QC.toC (y x) - v x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ e / 10) ^ 2) :
    ‖(circ D e).eval (oracle D e y) * ket (cl D e 0) - ∑ x, v x • ket (cl D e x)‖ ≤
      (1 / 2 : ℝ) ^ e := by
  obtain ⟨hS, herr⟩ := prep_err D e v hv y hy
  rw [prep_exact D e y (recs_valid D e y hS), ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  exact norm_sum_smul_ket (cl D e) (cl_injective D e) _ (by positivity) herr

/-- **The width**: the register (address, response and the registers of the preparation) has at
most `2^{9⌈log₂ D⌉ + 12e + 55}` states, `O(log(D + 1) + log(1/η))` qubits. -/
theorem card_reg :
    Fintype.card (CReg Bool (K₁ D + K₂ D e) (Reg D e)) ≤ 2 ^ (9 * Nat.clog 2 D + 12 * e + 55) := by
  rw [show Fintype.card (CReg Bool (K₁ D + K₂ D e) (Reg D e)) =
      Fintype.card ((((Fin (K₁ D + K₂ D e) → ZMod 2) × (Option Bool × Reg D e)) × ZMod 2) × Unit)
    from Fintype.card_congr (Equiv.refl _)]
  simp only [Fintype.card_prod, card_word, Fintype.card_option, Fintype.card_bool, ZMod.card,
    Fintype.card_fin, Fintype.card_unit, mul_one]
  have hD := card_le D
  calc 2 ^ (K₁ D + K₂ D e) * ((2 + 1) * (D * (2 ^ K₁ D * (2 ^ K₂ D e * 2 ^ K₁ D)) * Qn D e)) * 2 ≤
      2 ^ (K₁ D + K₂ D e) * (2 ^ 2 * (2 ^ K₁ D * (2 ^ K₁ D * (2 ^ K₂ D e * 2 ^ K₁ D)) *
        Qn D e)) * 2 := by gcongr; norm_num
    _ = 2 ^ (9 * Nat.clog 2 D + 12 * e + 55) := by
      unfold Qn K₁ K₂ q bP; ring


/-! ### The counted evaluator (the classical cost) -/

/-- The counted squared modulus of an entry. -/
def nsqC (z : QC) : Cnt ℚ :=
  ⟨QC.normSq z, cQ z.re z.re + cQ z.im z.im + cQ (z.re * z.re) (z.im * z.im)⟩

/-- **The counted total mass** `∑_j |y_j|²`: the squared moduli and their sum. -/
def totC (y : Fin D → QC) : Cnt ℚ :=
  ⟨(sumQC ((Enum.labels (Fin D)).map fun x => QC.normSq (y x)) 0).val,
    ((Enum.labels (Fin D)).map fun x => (nsqC (y x)).cost).sum +
      (sumQC ((Enum.labels (Fin D)).map fun x => QC.normSq (y x)) 0).cost⟩

theorem totC_val (y : Fin D → QC) : (totC D y).val = tot D y := by
  simp only [totC, Cnt.val_mk, sumQC_val, zero_add, tot]
  rw [sum_eq_labels]

/-- The counted mass of a label for the total `S`: its squared modulus and the quotient. -/
def massC (y : Fin D → QC) (S : ℚ) (x : Fin D) : Cnt ℚ :=
  ⟨QC.normSq (y x) / S, (nsqC (y x)).cost + cQ (QC.normSq (y x)) S⟩

/-- The counted code of a label. -/
def codeC (g : Fin D) : Cnt (Fin (K₁ D) → ZMod 2) := ⟨code D g, zcodeCost (Fin D) (K₁ D) 0 g⟩

/-- The counted decoder of a label word. -/
def decC (w : Fin (K₁ D) → ZMod 2) : Cnt (Fin D) := ⟨dec D w, zdecCost (Fin D) (K₁ D) 0 w⟩

/-- The counted phase residue of an entry (the angle search). -/
def phC (y : Fin D → QC) (x : Fin D) : Cnt ℕ := angleIdxC (prec e) (bP e) (y x)

/-- The counted word of a lookup for the total `S`: the masses and lengths of all labels, then the
interval search (tag `false`) or the label decoding (tag `true`), one phase residue, the record
and its code. -/
def wordC (y : Fin D → QC) (S : ℚ) (t : Bool) (r : Reg D e) :
    Cnt (Fin (K₁ D + K₂ D e) → ZMod 2) :=
  if t then recWord₂C (K₁ D) (K₂ D e) (Qn D e) (Bn e) (massC D y S) (phC D e y) (decC D) r.1.2.1
  else recWord₁C (K₁ D) (K₂ D e) (Qn D e) (Bn e) (massC D y S) (phC D e y) (codeC D) id r.2

/-- **The counted oracle bit of the dense vector** at the address `a = (w, (t, r))`: the total
mass, the word of the lookup `t` at the register `r`, and the parity with the mask `w`. -/
def bitC (y : Fin D → QC) (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) : Cnt (ZMod 2) :=
  match a.2.1 with
  | none => ⟨0, 0⟩
  | some t =>
    ⟨dot (wordC D e y (totC D y).val t a.2.2).val a.1,
      (totC D y).cost + (wordC D e y (totC D y).val t a.2.2).cost + 2 * (K₁ D + K₂ D e) * cN 1 1⟩

theorem wordC_val (y : Fin D → QC) (t : Bool) (r : Reg D e) :
    (wordC D e y (tot D y) t r).val = words D e y t r := by
  cases t
  · simp only [wordC, words, Bool.false_eq_true, ↓reduceIte]
    exact recWord₁C_val _ _ _ _ (fun _ => rfl) (fun _ => angleIdxC_val _ _ _) (fun _ => rfl) id r.2
  · simp only [wordC, words, ↓reduceIte]
    exact recWord₂C_val _ _ _ _ (fun _ => rfl) (fun _ => angleIdxC_val _ _ _) (fun _ => rfl) _

/-- **The counted bit is the oracle bit.** -/
theorem bitC_val (y : Fin D → QC) (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) :
    (bitC D e y a).val = oracle D e y a := by
  obtain ⟨w, ot, r⟩ := a
  cases ot with
  | none => simp [bitC, oracle, tagOracle, wordFn, tagWord, dot]
  | some t =>
    simp only [bitC, oracle, tagOracle, wordFn, tagWord, Cnt.val_mk, totC_val, wordC_val]


/-! ### The cost of a bit -/

/-- A rational whose denominator divides `M`, times `M`, is an integer. -/
theorem mul_eq_int {x : ℚ} {M : ℕ} (h : x.den ∣ M) : ∃ A : ℤ, x * M = A := by
  obtain ⟨k, hk⟩ := h
  refine ⟨x.num * k, ?_⟩
  rw [hk]; push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

/-- The normalised masses have the common denominator `⌊tot · M⌋` (or `1`). -/
theorem mass_den (y : Fin D → QC) {M : ℕ} (hM : 0 < M) (hn : ∀ x, (QC.normSq (y x)).den ∣ M)
    (ht : (tot D y).den ∣ M) (x : Fin D) :
    (mass D y x).den ∣ max 1 (tot D y * M).num.toNat := by
  obtain ⟨A, hA⟩ := mul_eq_int (hn x)
  obtain ⟨Bz, hB⟩ := mul_eq_int ht
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hB0 : 0 ≤ Bz := by
    have : (0 : ℚ) ≤ Bz := by rw [← hB]; exact mul_nonneg (tot_nonneg D y) (Nat.cast_nonneg _)
    exact_mod_cast this
  have hnum : (tot D y * M).num.toNat = Bz.toNat := by rw [hB, Rat.num_intCast]
  have hBn : ((Bz.toNat : ℕ) : ℚ) = (Bz : ℚ) := by
    have : ((Bz.toNat : ℕ) : ℤ) = Bz := Int.toNat_of_nonneg hB0
    exact_mod_cast this
  have hm : mass D y x = (A : ℚ) / ((Bz.toNat : ℕ) : ℚ) := by
    rw [hBn, ← hA, ← hB, mass, mul_div_mul_right _ _ hM']
  rw [hnum, hm]
  rcases Nat.eq_zero_or_pos Bz.toNat with h0 | hpos
  · rw [h0]; simp
  · rw [max_eq_right hpos]; exact den_intDiv_dvd A _

/-- The size bound of the numbers of the dense evaluator, `64 (⌈log₂ D⌉ + e + bi + 1)` bits. -/
def Zd (bi : ℕ) : ℕ := 64 * (Nat.clog 2 D + e + bi + 1)

theorem size_le_of_lt {x k : ℕ} (h : x < 2 ^ k) : x.size ≤ k := Nat.size_le.2 h

set_option maxHeartbeats 800000 in
/-- **The cost of one bit of the dense oracle**, for an input with denominators dividing `2^{bi}`
and entries of modulus at most `2`: `(16D + 4K₂ + 7K₁ + 9)` operations on numbers of `Zd` bits and
one phase-residue search. -/
theorem bitC_cost (y : Fin D → QC) (bi : ℕ) (hy : ∀ x, Bd (2 ^ bi) 2 (y x))
    (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) :
    (bitC D e y a).cost ≤ (16 * D + 4 * K₂ D e + 7 * K₁ D + 9) * uN (Zd D e bi) +
      angCost (prec e) (bP e) (2 ^ bi) 2 := by
  obtain ⟨w, ot, r⟩ := a
  cases ot with
  | none => simp [bitC]
  | some t =>
  set Z := Zd D e bi with hZ
  set M := 2 ^ bi * 2 ^ bi with hMdef
  have hM0 : 0 < M := by positivity
  have hD1 : 1 ≤ D := NeZero.one_le
  have hK := card_le D
  have hP1 : 1 ≤ 2 ^ K₁ D := Nat.one_le_two_pow
  -- sizes
  have hsD : D.size ≤ K₁ D + 1 := size_le_of_lt (by rw [pow_succ]; omega)
  have hsM : M.size ≤ 2 * bi + 1 := by rw [hMdef, ← pow_add, size_two_pow]; omega
  have h4DM : 4 * D * M < 2 ^ (K₁ D + 2 * bi + 3) := by
    have a1 : D * M ≤ 2 ^ K₁ D * M := Nat.mul_le_mul_right _ hK
    have e1 : 2 ^ (K₁ D + 2 * bi + 3) = 8 * (2 ^ K₁ D * M) := by
      rw [hMdef, ← pow_add]; rw [show K₁ D + 2 * bi + 3 = 3 + (K₁ D + (bi + bi)) by ring, pow_add,
        pow_add]; norm_num
    have a2 : 0 < 2 ^ K₁ D * M := by positivity
    rw [e1, show 4 * D * M = 4 * (D * M) by ring]
    omega
  have hs4DM : (4 * D * M).size ≤ K₁ D + 2 * bi + 3 := size_le_of_lt h4DM
  have hZf : Zof (4 * D) M ≤ Z := by
    unfold Zof
    rw [hZ, Zd, K₁] at *
    omega
  have h2Z : 2 ≤ Z := by rw [hZ, Zd]; omega
  -- the entries
  have hq : ∀ x, _ := fun x => qc_facts (D := 2 ^ bi) (Mo := 2) (hy x).1 (by exact_mod_cast (hy x).2)
  have hbiM : 2 ^ bi ∣ M := Dvd.intro _ rfl
  have h4D : ((2 ^ 2 : ℕ) : ℚ) ≤ ((4 * D : ℕ) : ℚ) := by push_cast; norm_num; exact_mod_cast hD1
  have h2D : ((2 : ℕ) : ℚ) ≤ ((4 * D : ℕ) : ℚ) := by
    push_cast; linarith [show (1 : ℚ) ≤ D by exact_mod_cast hD1]
  have zz : ∀ q : ℚ, q.den ∣ M → |q| ≤ ((4 * D : ℕ) : ℚ) → szQ q ≤ Z :=
    fun q hq ha => (szQ_le_of hq hM0 ha).trans hZf
  have hnsq : ∀ x, (nsqC (y x)).cost ≤ 3 * uN Z := by
    intro x
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hq x
    have z1 := zz _ ((hy x).1.1.trans hbiM) (h4.trans h2D)
    have z2 := zz _ ((hy x).1.2.trans hbiM) (h5.trans h2D)
    have z3 := zz _ h1 (h6.trans h4D)
    have z4 := zz _ h2 (h7.trans h4D)
    have c1 := cQ_le_uN z1 z1
    have c2 := cQ_le_uN z2 z2
    have c3 := cQ_le_uN z3 z4
    simp only [nsqC]
    omega
  -- the total
  have hlist : ∀ v ∈ (Enum.labels (Fin D)).map (fun x => QC.normSq (y x)), v.den ∣ M := by
    intro v hv
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
    exact (hq x).2.2.1
  have hlsum : (((Enum.labels (Fin D)).map (fun x => QC.normSq (y x))).map fun v => |v|).sum ≤
      ((4 * D : ℕ) : ℚ) := by
    have := List.sum_le_length_nsmul (((Enum.labels (Fin D)).map (fun x => QC.normSq (y x))).map
      fun v => |v|) (4 : ℚ) (fun v hv => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hu
        have := (hq x).2.2.2.2.2.2.2
        push_cast at this; exact this)
    simp only [List.length_map, labels_length, nsmul_eq_mul] at this
    push_cast
    have hc : (Enum.card (Fin D) : ℚ) = D := by rfl
    rw [hc] at this; linarith
  have htot_eq : tot D y = ((Enum.labels (Fin D)).map fun x => QC.normSq (y x)).sum := by
    rw [tot, sum_eq_labels]
  have htd : (tot D y).den ∣ M := by rw [htot_eq]; exact den_sum_dvd _ hlist
  have hta : |tot D y| ≤ ((4 * D : ℕ) : ℚ) := by rw [htot_eq]; exact (abs_sum_le' _).trans hlsum
  have htot : (totC D y).cost ≤ 3 * D * uN Z + D * uN Z := by
    simp only [totC, Cnt.cost_mk]
    have c1 := list_sum_map_le (Enum.labels (Fin D)) (fun x => (nsqC (y x)).cost) (3 * uN Z)
      (fun x _ => hnsq x)
    have c2 := sumQC_cost_le hM0 hZf ((Enum.labels (Fin D)).map fun x => QC.normSq (y x)) 0
      (by simp) hlist (by simpa using hlsum)
    simp only [List.length_map, labels_length] at c1 c2
    have hc : Enum.card (Fin D) = D := rfl
    rw [hc] at c1 c2
    have e : D * (3 * uN Z) = 3 * D * uN Z := by ring
    omega
  -- the masses
  set Dm := max 1 (tot D y * M).num.toNat with hDm
  have hDm0 : 0 < Dm := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hNle : (tot D y * M).num.toNat ≤ 4 * D * M := by
    obtain ⟨Bz, hB⟩ := mul_eq_int htd
    have hB0 : 0 ≤ Bz := by
      have : (0 : ℚ) ≤ Bz := by rw [← hB]; exact mul_nonneg (tot_nonneg D y) (Nat.cast_nonneg _)
      exact_mod_cast this
    rw [hB, Rat.num_intCast]
    have h1 : (Bz : ℚ) ≤ ((4 * D * M : ℕ) : ℚ) := by
      rw [← hB]; push_cast
      have := (le_abs_self (tot D y)).trans hta
      push_cast at this
      exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
    have h2 : Bz ≤ ((4 * D * M : ℕ) : ℤ) := by exact_mod_cast h1
    omega
  have hsDm : Dm.size ≤ K₁ D + 2 * bi + 3 := by
    rw [hDm]
    rcases le_total 1 (tot D y * M).num.toNat with h | h
    · rw [max_eq_right h]; exact (Nat.size_le_size hNle).trans hs4DM
    · rw [max_eq_left h]; exact (Nat.size_le_size (le_refl 1)).trans (by norm_num)
  have hmd : ∀ x, ((massC D y (tot D y) x).val).den ∣ Dm := fun x =>
    mass_den D y hM0 (fun x => (hq x).2.2.1) htd x
  have hma : ∀ x, |(massC D y (tot D y) x).val| ≤ ((1 : ℕ) : ℚ) := by
    intro x
    show |QC.normSq (y x) / tot D y| ≤ ((1 : ℕ) : ℚ)
    have h0 := normSq_nonneg' (y x)
    have h1 : QC.normSq (y x) ≤ tot D y :=
      Finset.single_le_sum (f := fun x => QC.normSq (y x)) (fun j _ => normSq_nonneg' _)
        (Finset.mem_univ x)
    rw [abs_of_nonneg (div_nonneg h0 (tot_nonneg D y))]
    push_cast
    exact div_le_one_of_le₀ h1 (tot_nonneg D y)
  have hmc : ∀ x, (massC D y (tot D y) x).cost ≤ 4 * uN Z := by
    intro x
    obtain ⟨-, -, h3, -, -, -, -, h8⟩ := hq x
    have c1 := hnsq x
    have c2 := cQ_le_uN (zz _ h3 (h8.trans h4D)) (zz _ htd hta)
    simp only [massC, Cnt.cost_mk]
    omega
  have hph : ∀ x, (phC D e y x).cost ≤ angCost (prec e) (bP e) (2 ^ bi) 2 := fun x =>
    angleIdxC_cost (by unfold prec; omega) (by positivity) le_rfl (by exact_mod_cast hy x)
  have hphv : ∀ x, (phC D e y x).val < Bn e := fun x => by
    simp only [phC]; rw [angleIdxC_val]; exact Nat.mod_lt _ (by positivity)
  have hcX : (Enum.card (Fin D)).size ≤ Z := by
    show D.size ≤ Z; rw [hZ, Zd, K₁] at *; omega
  have hK1Z : K₁ D + 1 ≤ Z := by rw [hZ, Zd, K₁]; omega
  have hcd : ∀ g, (codeC D g).cost ≤ 5 * K₁ D * uN Z := by
    intro g
    have := zcodeCost_le (α := Fin D) (K₁ D) 0 g hcX h2Z
    simp only [codeC, Cnt.cost_mk]
    have hds : CEnum.dsteps (Fin D) = 0 := rfl
    rw [hds] at this; simpa using this
  have hdc : ∀ w, (decC D w).cost ≤ (5 * K₁ D + 1) * uN Z := by
    intro w
    have := zdecCost_le (α := Fin D) (K₁ D) 0 w hcX hK1Z h2Z
    simp only [decC, Cnt.cost_mk]
    have hds : CEnum.dsteps (Fin D) = 0 := rfl
    rw [hds] at this; simpa using this
  -- the sizes of the record lookups
  have hQs : (Qn D e + 1).size ≤ q D e + 1 := size_le_of_lt (by
    unfold Qn; rw [pow_succ]
    have : 2 ≤ 2 ^ q D e := by
      have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show 1 ≤ q D e by unfold q; omega)
      simpa using this
    omega)
  have hD1s : (D + 1).size ≤ K₁ D + 2 := size_le_of_lt (by
    rw [pow_succ, pow_succ]; omega)
  have hZ1 : Zof ((Qn D e + 1) * (Enum.card (Fin D) * 1 + 1)) Dm ≤ Z := by
    have hc : Enum.card (Fin D) * 1 + 1 = D + 1 := by rw [mul_one]; rfl
    rw [hc]
    unfold Zof
    have h1 := size_mul_le ((Qn D e + 1) * (D + 1)) Dm
    have h2 := size_mul_le (Qn D e + 1) (D + 1)
    rw [hZ, Zd, q, K₁] at *
    omega
  have hZ2 : (Enum.card (Fin D) * (Qn D e * (Enum.card (Fin D) * 1 + 1)) + Qn D e + Bn e +
      Enum.card (Fin D) + 2).size ≤ Z := by
    have hc : Enum.card (Fin D) = D := rfl
    rw [hc]
    have hB1 : 1 ≤ Bn e := Nat.one_le_two_pow
    have hQ1 : 1 ≤ Qn D e := Nat.one_le_two_pow
    have hlt : D * (Qn D e * (D * 1 + 1)) + Qn D e + Bn e + D + 2 <
        2 ^ (2 * K₁ D + q D e + bP e + 4) := by
      have e1 : 2 ^ (2 * K₁ D + q D e + bP e + 4) = 16 * (2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e) := by
        rw [Qn, Bn, ← pow_add, ← pow_add, ← pow_add]
        rw [show 2 * K₁ D + q D e + bP e + 4 = 4 + (K₁ D + K₁ D + q D e + bP e) by ring, pow_add]
        norm_num
      rw [e1]
      have a1 : D * (Qn D e * (D * 1 + 1)) ≤ 2 ^ K₁ D * (Qn D e * (2 ^ K₁ D + 1)) := by
        rw [mul_one]; gcongr
      have a2 : 2 ^ K₁ D * (Qn D e * (2 ^ K₁ D + 1)) ≤ 2 * (2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e) := by
        have : 2 ^ K₁ D + 1 ≤ 2 * 2 ^ K₁ D := by omega
        calc 2 ^ K₁ D * (Qn D e * (2 ^ K₁ D + 1)) ≤ 2 ^ K₁ D * (Qn D e * (2 * 2 ^ K₁ D)) := by gcongr
          _ = 2 * (2 ^ K₁ D * 2 ^ K₁ D * Qn D e * 1) := by ring
          _ ≤ 2 * (2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e) := by gcongr
      have hP : 1 ≤ 2 ^ K₁ D * 2 ^ K₁ D := Nat.one_le_iff_ne_zero.2 (by positivity)
      have a3 : Qn D e ≤ 2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e := by
        calc Qn D e = 1 * Qn D e * 1 := by ring
          _ ≤ 2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e := by gcongr
      have a4 : Bn e ≤ 2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e := by
        calc Bn e = 1 * 1 * Bn e := by ring
          _ ≤ 2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e := by gcongr
      have a5 : D ≤ 2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e := by
        calc D ≤ 2 ^ K₁ D * 1 * 1 * 1 := by simpa using hK
          _ ≤ 2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e := by gcongr
      have a6 : 1 ≤ 2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e := le_trans hD1 a5
      omega
    have := size_le_of_lt hlt
    rw [hZ, Zd]
    unfold q bP K₁ at this
    omega
  have hcR : (Enum.card (RecT (Qn D e) (Bn e))).size ≤ Z := by
    have hc : Enum.card (RecT (Qn D e) (Bn e)) = (Qn D e + 1) * ((Qn D e + 1) * Bn e) := rfl
    rw [hc]
    have h1 := size_mul_le (Qn D e + 1) ((Qn D e + 1) * Bn e)
    have h2 := size_mul_le (Qn D e + 1) (Bn e)
    have h3 : (Bn e).size = bP e + 1 := size_two_pow _
    rw [hZ, Zd]
    unfold q bP at *
    omega
  have hds : CEnum.dsteps (Fin D) = 0 := rfl
  have hdR : CEnum.dsteps (RecT (Qn D e) (Bn e)) = 4 := dsteps_RecT _ _
  have hcard : Enum.card (Fin D) = D := rfl
  have hdot : 2 * (K₁ D + K₂ D e) * cN 1 1 ≤ 2 * (K₁ D + K₂ D e) * uN Z :=
    Nat.mul_le_mul_left _ (cN_one_le h2Z)
  simp only [bitC, Cnt.cost_mk]
  rw [totC_val]
  cases t
  · have hw := recWord₁C_cost_le (K₁ D) (K₂ D e) (Qn D e) (Bn e) (massC := massC D y (tot D y))
      (phC := phC D e y) (codeC := codeC D) id r.2 (Dm := Dm) (A := 1) (Am := 4 * uN Z)
      (Aph := angCost (prec e) (bP e) (2 ^ bi) 2) (Acd := 5 * K₁ D * uN Z) (Z := Z) hDm0 hmd hma
      hmc hph hphv hcd hZ1 hZ2 hcX hcR h2Z
    simp only [wordC, Bool.false_eq_true, ↓reduceIte]
    rw [hds, hdR, hcard] at hw
    have e : (16 * D + 4 * K₂ D e + 7 * K₁ D + 9) * uN Z = 3 * D * uN Z + D * uN Z +
        (D * (4 * uN Z) + (8 * D + 4 + 0 + 4 + 2 * K₂ D e) * uN Z + 5 * K₁ D * uN Z) +
          2 * (K₁ D + K₂ D e) * uN Z + uN Z := by ring
    omega
  · have hw := recWord₂C_cost_le (K₁ D) (K₂ D e) (Qn D e) (Bn e) (massC := massC D y (tot D y))
      (phC := phC D e y) (decC := decC D) r.1.2.1 (Dm := Dm) (A := 1) (Am := 4 * uN Z)
      (Aph := angCost (prec e) (bP e) (2 ^ bi) 2) (Adec := (5 * K₁ D + 1) * uN Z) (Z := Z) hDm0 hmd
      hma hmc hph hphv hdc hZ1 hZ2 hcX hcR h2Z
    simp only [wordC, ↓reduceIte]
    rw [hds, hdR, hcard] at hw
    have e : (16 * D + 4 * K₂ D e + 7 * K₁ D + 9) * uN Z = 3 * D * uN Z + D * uN Z +
        (D * (4 * uN Z) + (8 * D + 4 + 0 + 4 + 2 * K₂ D e) * uN Z + (5 * K₁ D + 1) * uN Z) +
          2 * (K₁ D + K₂ D e) * uN Z := by ring
    omega


/-! ### The polynomial bound -/

/-- The constant of a phase-residue search with `Z₀ ≤ A W²`, `prec ≤ cp W` and `b ≤ cb W`. -/
def cAngW (A cp cb : ℕ) : ℕ :=
  96 * (6 * A + 8) ^ 2 +
    cb * (112 * (cb + 1) * (11 * cp + 22) ^ 3 + 32 * (6 * A + 8) ^ 2 + (2 * cb + 6)) +
      5 * (2 * cb + 10)

/-- A phase-residue search costs `O(W⁵)` when its precisions are `O(W)` and its numbers have
`O(W²)` bits. -/
theorem angCost_le_W {prec b Dz Mz A cp cb W : ℕ} (hW : 1 ≤ W) (hp : prec ≤ cp * W)
    (hb : b ≤ cb * W) (hZ : Zof (Mz * 2 ^ b) (Dz * 2 ^ (prec * b)) ≤ A * W ^ 2) :
    angCost prec b Dz Mz ≤ cAngW A cp cb * W ^ 5 := by
  unfold angCost cBis
  set Z0 := Zof (Mz * 2 ^ b) (Dz * 2 ^ (prec * b)) with hZ0
  have hu := cU_T (b := 0) (B := 0) (k := 2) hW (by norm_num) hZ (by simp)
  have hu' : cU Z0 0 ≤ 16 * (6 * A + 8) ^ 2 * W ^ 4 := by simpa using hu
  have hh : cHA prec ≤ 112 * (11 * cp + 22) ^ 3 * W ^ 3 := cHA_T hW hp
  have hb1 : b + 1 ≤ (cb + 1) * W := by rw [Nat.add_one_mul]; omega
  have hb3 : b + 3 ≤ (cb + 3) * W := by rw [Nat.add_mul]; omega
  have hi1 : cIdx (2 ^ (b + 1)) ≤ (2 * (cb + 1) + 4) * W := cIdx_pow_T hW hb1
  have hi2 : cIdx (2 ^ (b + 3)) ≤ (2 * (cb + 3) + 4) * W := cIdx_pow_T hW hb3
  have hW4 : W ≤ W ^ 4 := pow_ge_T hW (by norm_num)
  have hW5 : W ≤ W ^ 5 := pow_ge_T hW (by norm_num)
  have hW45 : W ^ 4 ≤ W ^ 5 := Nat.pow_le_pow_right hW (by norm_num)
  have hcb : (b + 1) * cHA prec ≤ 112 * (cb + 1) * (11 * cp + 22) ^ 3 * W ^ 4 := by
    calc (b + 1) * cHA prec ≤ ((cb + 1) * W) * (112 * (11 * cp + 22) ^ 3 * W ^ 3) :=
          Nat.mul_le_mul hb1 hh
      _ = 112 * (cb + 1) * (11 * cp + 22) ^ 3 * W ^ 4 := by ring
  have hbis : (b + 1) * cHA prec + 2 * cU Z0 0 + cIdx (2 ^ (b + 1)) ≤
      (112 * (cb + 1) * (11 * cp + 22) ^ 3 + 32 * (6 * A + 8) ^ 2 + (2 * cb + 6)) * W ^ 4 := by
    have e : (112 * (cb + 1) * (11 * cp + 22) ^ 3 + 32 * (6 * A + 8) ^ 2 + (2 * cb + 6)) * W ^ 4 =
        112 * (cb + 1) * (11 * cp + 22) ^ 3 * W ^ 4 + 2 * (16 * (6 * A + 8) ^ 2 * W ^ 4) +
          (2 * cb + 6) * W ^ 4 := by ring
    have : (2 * (cb + 1) + 4) * W ≤ (2 * cb + 6) * W ^ 4 := by
      calc (2 * (cb + 1) + 4) * W = (2 * cb + 6) * W := by ring
        _ ≤ (2 * cb + 6) * W ^ 4 := Nat.mul_le_mul_left _ hW4
    omega
  have hmul : b * ((b + 1) * cHA prec + 2 * cU Z0 0 + cIdx (2 ^ (b + 1))) ≤
      cb * (112 * (cb + 1) * (11 * cp + 22) ^ 3 + 32 * (6 * A + 8) ^ 2 + (2 * cb + 6)) * W ^ 5 := by
    calc _ ≤ (cb * W) * ((112 * (cb + 1) * (11 * cp + 22) ^ 3 + 32 * (6 * A + 8) ^ 2 +
          (2 * cb + 6)) * W ^ 4) := Nat.mul_le_mul hb hbis
      _ = _ := by ring
  have h6 : 6 * cU Z0 0 ≤ 96 * (6 * A + 8) ^ 2 * W ^ 5 := by
    have h1 : 16 * (6 * A + 8) ^ 2 * W ^ 4 ≤ 16 * (6 * A + 8) ^ 2 * W ^ 5 :=
      Nat.mul_le_mul_left _ hW45
    calc 6 * cU Z0 0 ≤ 6 * (16 * (6 * A + 8) ^ 2 * W ^ 5) := by omega
      _ = 96 * (6 * A + 8) ^ 2 * W ^ 5 := by ring
  have h5 : 5 * cIdx (2 ^ (b + 3)) ≤ 5 * (2 * cb + 10) * W ^ 5 := by
    have h1 : (2 * (cb + 3) + 4) * W ≤ (2 * cb + 10) * W ^ 5 := by
      calc (2 * (cb + 3) + 4) * W = (2 * cb + 10) * W := by ring
        _ ≤ (2 * cb + 10) * W ^ 5 := Nat.mul_le_mul_left _ hW5
    calc 5 * cIdx (2 ^ (b + 3)) ≤ 5 * ((2 * cb + 10) * W ^ 5) := by omega
      _ = 5 * (2 * cb + 10) * W ^ 5 := by ring
  have e : cAngW A cp cb * W ^ 5 = 96 * (6 * A + 8) ^ 2 * W ^ 5 +
      cb * (112 * (cb + 1) * (11 * cp + 22) ^ 3 + 32 * (6 * A + 8) ^ 2 + (2 * cb + 6)) * W ^ 5 +
        5 * (2 * cb + 10) * W ^ 5 := by unfold cAngW; ring
  rw [e]
  omega

/-- The constant of a bit of the dense oracle. -/
def cDense : ℕ := 7987680 + cAngW 422 20 5

/-- **Corollary D.2, the classical cost**: every bit of the oracle of a vector with denominators
dividing `2^{bi}` and entries of modulus at most `2` costs at most `cDense · D · W⁵` bit
operations, `W = ⌈log₂ D⌉ + e + bi + 1`. -/
theorem bitC_cost_le (y : Fin D → QC) (bi : ℕ) (hy : ∀ x, Bd (2 ^ bi) 2 (y x))
    (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) :
    (bitC D e y a).cost ≤ cDense * D * (Nat.clog 2 D + e + bi + 1) ^ 5 := by
  set W := Nat.clog 2 D + e + bi + 1 with hW
  have hW1 : 1 ≤ W := by omega
  have hD1 : 1 ≤ D := NeZero.one_le
  have h := bitC_cost D e y bi hy a
  have hu : uN (Zd D e bi) ≤ 66564 * W ^ 2 := by
    unfold uN Zd
    rw [← hW]
    calc 4 * (2 * (64 * W) + 1) ^ 2 ≤ 4 * (129 * W) ^ 2 := by gcongr; omega
      _ = 66564 * W ^ 2 := by ring
  have hc : 16 * D + 4 * K₂ D e + 7 * K₁ D + 9 ≤ 120 * (D * W) := by
    have hk : K₂ D e = 2 * K₁ D + 5 * e + 22 := by unfold K₂ q bP K₁; ring
    have h1 : D ≤ D * W := Nat.le_mul_of_pos_right _ hW1
    have h2 : W ≤ D * W := Nat.le_mul_of_pos_left _ hD1
    rw [hk]; unfold K₁; omega
  have k1 : (16 * D + 4 * K₂ D e + 7 * K₁ D + 9) * uN (Zd D e bi) ≤ 7987680 * D * W ^ 5 := by
    calc _ ≤ 120 * (D * W) * (66564 * W ^ 2) := Nat.mul_le_mul hc hu
      _ = 7987680 * D * W ^ 3 := by ring
      _ ≤ 7987680 * D * W ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by norm_num))
  have hZ : Zof (2 * 2 ^ bP e) (2 ^ bi * 2 ^ (prec e * bP e)) ≤ 422 * W ^ 2 := by
    refine (Zof_le' _ _).trans ?_
    have s1 : (2 * 2 ^ bP e).size = bP e + 2 := by
      rw [show 2 * 2 ^ bP e = 2 ^ (bP e + 1) by ring, size_two_pow]
    have s2 : (2 ^ bi * 2 ^ (prec e * bP e)).size = bi + prec e * bP e + 1 := by
      rw [← pow_add, size_two_pow]
    rw [s1, s2]
    have hpb : prec e * bP e ≤ (20 * W) * (5 * W) :=
      Nat.mul_le_mul (by unfold prec; omega) (by unfold bP; omega)
    have hWW : W ≤ W ^ 2 := pow_ge_T hW1 (by norm_num)
    have e2 : (20 * W) * (5 * W) = 100 * W ^ 2 := by ring
    unfold bP at *
    omega
  have k2 : angCost (prec e) (bP e) (2 ^ bi) 2 ≤ cAngW 422 20 5 * D * W ^ 5 := by
    have := angCost_le_W (A := 422) (cp := 20) (cb := 5) (W := W) hW1 (by unfold prec; omega)
      (by unfold bP; omega) hZ
    calc _ ≤ cAngW 422 20 5 * W ^ 5 := this
      _ = cAngW 422 20 5 * (1 * W ^ 5) := by ring
      _ ≤ cAngW 422 20 5 * (D * W ^ 5) := by gcongr
      _ = cAngW 422 20 5 * D * W ^ 5 := by ring
  have e : cDense * D * W ^ 5 = 7987680 * D * W ^ 5 + cAngW 422 20 5 * D * W ^ 5 := by
    unfold cDense; ring
  rw [e]
  omega

/-! ### The input precision -/

/-- The bits per real coordinate of the input: `⌈log₂ D⌉ + e + 4`. -/
def bIn : ℕ := Nat.clog 2 D + e + 4

/-- The dyadic rounding of a complex number to `b` bits per coordinate. -/
noncomputable def roundC (b : ℕ) (z : ℂ) : QC :=
  ⟨(round ((2 : ℝ) ^ b * z.re) : ℚ) / 2 ^ b, (round ((2 : ℝ) ^ b * z.im) : ℚ) / 2 ^ b⟩

theorem round_err (b : ℕ) (x : ℝ) :
    |(((round ((2 : ℝ) ^ b * x) : ℚ) / 2 ^ b : ℚ) : ℝ) - x| ≤ (1 / 2 : ℝ) ^ b / 2 := by
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  have h := abs_sub_round ((2 : ℝ) ^ b * x)
  push_cast
  have e : (round ((2 : ℝ) ^ b * x) : ℝ) / 2 ^ b - x =
      -(((2 : ℝ) ^ b * x - round ((2 : ℝ) ^ b * x)) / 2 ^ b) := by field_simp; ring
  rw [e, abs_neg, abs_div, abs_of_pos h2, div_le_iff₀ h2]
  have h3 : (1 / 2 : ℝ) ^ b * 2 ^ b = 1 := by rw [← mul_pow]; norm_num
  have : (1 / 2 : ℝ) ^ b / 2 * 2 ^ b = 1 / 2 := by
    calc (1 / 2 : ℝ) ^ b / 2 * 2 ^ b = ((1 / 2 : ℝ) ^ b * 2 ^ b) / 2 := by ring
      _ = 1 / 2 := by rw [h3]
  linarith

theorem round_den (b : ℕ) (x : ℝ) : (((round ((2 : ℝ) ^ b * x) : ℚ) / 2 ^ b : ℚ)).den ∣ 2 ^ b := by
  have := den_intDiv_dvd (round ((2 : ℝ) ^ b * x)) (2 ^ b)
  push_cast at this
  exact this

/-- **The rounded entry**: denominators `2^b`, error at most `√2 · 2^{-b}/2`, modulus at most `2`. -/
theorem roundC_facts (b : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Bd (2 ^ b) 2 (roundC b z) ∧ ‖QC.toC (roundC b z) - z‖ ^ 2 ≤ 2 * ((1 / 2 : ℝ) ^ b / 2) ^ 2 := by
  have h1 := round_err b z.re
  have h2 := round_err b z.im
  have hsq : ‖QC.toC (roundC b z) - z‖ ^ 2 ≤ 2 * ((1 / 2 : ℝ) ^ b / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, QC.toC, roundC]
    have a1 := (abs_le.1 h1)
    have a2 := (abs_le.1 h2)
    nlinarith
  refine ⟨⟨⟨round_den b z.re, round_den b z.im⟩, ?_⟩, hsq⟩
  have hb : (1 / 2 : ℝ) ^ b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hn : ‖QC.toC (roundC b z) - z‖ ≤ 1 := by
    have : ‖QC.toC (roundC b z) - z‖ ^ 2 ≤ 1 ^ 2 := by
      refine hsq.trans ?_
      have : 0 ≤ (1 / 2 : ℝ) ^ b := by positivity
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖QC.toC (roundC b z)‖ = ‖(QC.toC (roundC b z) - z) + z‖ := by rw [sub_add_cancel]
    _ ≤ ‖QC.toC (roundC b z) - z‖ + ‖z‖ := norm_add_le _ _
    _ ≤ 2 := by linarith

/-- **The input precision suffices**: rounding a unit vector to `bIn` bits per real coordinate
gives an input with denominators `2^{bIn}` and entries of modulus at most `2`, within
`2^{-e}/10` of the vector. -/
theorem round_input (v : Fin D → ℂ) (hv : ∑ x, ‖v x‖ ^ 2 = 1) :
    (∀ x, Bd (2 ^ bIn D e) 2 (roundC (bIn D e) (v x))) ∧
      ∑ x, ‖QC.toC (roundC (bIn D e) (v x)) - v x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ e / 10) ^ 2 := by
  have hvx : ∀ x, ‖v x‖ ≤ 1 := by
    intro x
    have h1 : ‖v x‖ ^ 2 ≤ 1 := by
      rw [← hv]
      exact Finset.single_le_sum (f := fun x => ‖v x‖ ^ 2) (fun j _ => by positivity)
        (Finset.mem_univ x)
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h1
  refine ⟨fun x => (roundC_facts _ _ (hvx x)).1, ?_⟩
  set r : ℝ := (1 / 2 : ℝ) ^ e with hr
  have hterm : ∀ x, ‖QC.toC (roundC (bIn D e) (v x)) - v x‖ ^ 2 ≤
      2 * ((1 / 2 : ℝ) ^ bIn D e / 2) ^ 2 := fun x => (roundC_facts _ _ (hvx x)).2
  calc ∑ x, ‖QC.toC (roundC (bIn D e) (v x)) - v x‖ ^ 2 ≤
      ∑ _x : Fin D, 2 * ((1 / 2 : ℝ) ^ bIn D e / 2) ^ 2 := Finset.sum_le_sum fun x _ => hterm x
    _ = D * (2 * ((1 / 2 : ℝ) ^ bIn D e / 2) ^ 2) := by simp
    _ ≤ (r / 10) ^ 2 := by
      have hD : (D : ℝ) ≤ 2 ^ Nat.clog 2 D := by exact_mod_cast card_le D
      have hc : (1 / 2 : ℝ) ^ bIn D e =
          r * ((1 / 2 : ℝ) ^ Nat.clog 2 D * (1 / 2) ^ 4) := by
        rw [hr, bIn, pow_add, pow_add]; ring
      have hc2 : (2 : ℝ) ^ Nat.clog 2 D * (1 / 2) ^ Nat.clog 2 D = 1 := by
        rw [← mul_pow]; norm_num
      have hcl : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Nat.clog 2 D := by positivity
      have hcl1 : (1 / 2 : ℝ) ^ Nat.clog 2 D ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hDc : (D : ℝ) * (1 / 2 : ℝ) ^ Nat.clog 2 D ≤ 1 := by nlinarith
      rw [hc]
      have hr0 : 0 ≤ r := by positivity
      have : (D : ℝ) * (2 * (r * ((1 / 2 : ℝ) ^ Nat.clog 2 D * (1 / 2) ^ 4) / 2) ^ 2) =
          ((D : ℝ) * (1 / 2 : ℝ) ^ Nat.clog 2 D) * (1 / 2 : ℝ) ^ Nat.clog 2 D * r ^ 2 / 512 := by
        ring
      rw [this]
      have h3 : ((D : ℝ) * (1 / 2 : ℝ) ^ Nat.clog 2 D) * (1 / 2 : ℝ) ^ Nat.clog 2 D ≤ 1 := by
        nlinarith
      have h4 : 0 ≤ r ^ 2 := by positivity
      nlinarith

/-! ### Corollary D.2 -/

/-- **Corollary D.2**, for `η = 2^{-e}`: a unit vector `v` of dimension `D`,
supplied to `bIn = ⌈log₂ D⌉ + e + 4` bits per real coordinate (`roundC`), has a two-query
preparation (a unitary circuit with `2^{9⌈log₂ D⌉ + 12e + 55}` register states, `O(log(D+1) +
log(1/η))` qubits) that maps the clean register to within `η` of `v` with clean workspace; its oracle
bits are computed by `bitC` in at most `cDense · D · (2⌈log₂ D⌉ + 2e + 5)⁵` bit operations each,
`D poly(log(D+1) + log(1/η))`. -/
theorem corollary_4_2 (v : Fin D → ℂ) (hv : ∑ x, ‖v x‖ ^ 2 = 1) :
    (circ D e).queries = 2 ∧ (circ D e).IsUnitary ∧
      Fintype.card (CReg Bool (K₁ D + K₂ D e) (Reg D e)) ≤ 2 ^ (9 * Nat.clog 2 D + 12 * e + 55) ∧
      ‖(circ D e).eval (oracle D e fun x => roundC (bIn D e) (v x)) * ket (cl D e 0) -
          ∑ x, v x • ket (cl D e x)‖ ≤ (1 / 2 : ℝ) ^ e ∧
      ∀ a, (bitC D e (fun x => roundC (bIn D e) (v x)) a).val =
          oracle D e (fun x => roundC (bIn D e) (v x)) a ∧
        (bitC D e (fun x => roundC (bIn D e) (v x)) a).cost ≤
          cDense * D * (2 * Nat.clog 2 D + 2 * e + 5) ^ 5 := by
  obtain ⟨hbd, herr⟩ := round_input D e v hv
  refine ⟨circ_queries D e, circ_isUnitary D e, card_reg D e, prep D e v hv _ herr,
    fun a => ⟨bitC_val D e _ a, ?_⟩⟩
  have := bitC_cost_le D e _ (bIn D e) hbd a
  rwa [show Nat.clog 2 D + e + bIn D e + 1 = 2 * Nat.clog 2 D + 2 * e + 5 by unfold bIn; ring]
    at this

end Dense

end LinearQuerySynthesis
