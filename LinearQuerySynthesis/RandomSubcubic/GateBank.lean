import LinearQuerySynthesis.RandomSubcubic.GateFields
import LinearQuerySynthesis.RandomSubcubic.OracleRecords

/-! A public local gate decoder, rather than an oracle for row maps. The entire
classical record reader can be specialised to the concrete nine-symbol alphabet;
a word served by its undo tag decodes to the same matrix used for screening.
All error bounds below concern the numerical mixing, prior to the public row
permutation. -/
namespace LinearQuerySynthesis.RandomSubcubic.GateBank
open Matrix Elem Exec WordNumerics OracleRecords
open scoped Matrix Matrix.Norms.L2Operator
variable {C : Config}

def wires (C : Config) (i : ℕ) := (dim C (i+1)).log2

def loc (C : Config) (i : ℕ) := GateRows.layout (d := dim C (i+1)) (wires C i)
  ((Nat.le_log2 (Nat.ne_of_gt (dimR_pos C.drop C.positive (i+1)))).mp (le_refl _))

def gates (C : Config) (length : ℕ → ℕ) (i : ℕ) (w : Code C) :=
  GateFields.decode (wires C i) (length i) w

/-- The sole private classical data in this bank are the already sampled
lists. Locations, padding and row actions are public and computable. -/
def bank (C : Config) (length : ℕ → ℕ) (lists : ℕ → List (Code C))
    (π : (i : ℕ) → Equiv.Perm (Split C i)) : Bank C where
  codes := lists
  rows := fun i w => (gates C length i w).map (GateRows.row (loc C i))
  perm := π

noncomputable def matrix (C : Config) (length : ℕ → ℕ) (i : ℕ) (w : Code C) :=
  UndoBasis.eval (GateRows.physical (loc C i)) (gates C length i w)

theorem unitary (length : ℕ → ℕ) (i : ℕ) (w : Code C) :
    matrix C length i w ∈ Matrix.unitaryGroup _ ℂ :=
  UndoBasis.eval_unitary (GateRows.physical_unitary _) _

private theorem initial_value {d : ℕ} (A : QArr d d) :
    value (A,QArr.ofMat 0) = cm A.get := by
  funext i j
  simp [value, val, atEntry, QC.toC_zero, cm]

private theorem initial_bound {d : ℕ} (A : QArr d d) (hf : fits A = true) :
    Bounded (A,QArr.ofMat 0) 4 := by
  have hb : ∀ i j, |(A.get i j).re| ≤ 2 ∧ |(A.get i j).im| ≤ 2 := of_decide_eq_true hf
  intro i j
  constructor
  · have hr : |(QC.toC (A.get i j)).re| ≤ 2 := by rw [QC.toC_re]; exact_mod_cast (hb i j).1
    have hi : |(QC.toC (A.get i j)).im| ≤ 2 := by rw [QC.toC_im]; exact_mod_cast (hb i j).2
    linarith [Complex.norm_le_abs_re_add_abs_im (QC.toC (A.get i j))]
  · simp [QC.toC_zero]

/-- Concrete precision including the dimension factor and word coefficient
growth. Dimensions and word lengths occur additively in the bit length. -/
theorem precision {d n l g b t : ℕ} (hd : d ≤ 2^n) (hl : l ≤ g)
    (hb : t+n+g+7 ≤ b) :
    (((d+d : ℕ):ℝ)/2) * ((2+28*((2:ℝ)^l*4))*(1/2:ℝ)^b) ≤ (1/2:ℝ)^t := by
  have hd' : (d:ℝ) ≤ 2^n := by exact_mod_cast hd
  have hp : (2:ℝ)^l ≤ 2^g := pow_le_pow_right₀ (by norm_num) hl
  have hp1 : 1 ≤ (2:ℝ)^g := one_le_pow₀ (by norm_num)
  have h1 : 2+28*((2:ℝ)^l*4) ≤ 128*2^g := by linarith
  have hh : (1/2:ℝ)^b ≤ (1/2:ℝ)^(t+n+g+7) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
  push_cast
  calc
    _ ≤ (2:ℝ)^n * ((128*2^g)*(1/2:ℝ)^(t+n+g+7)) := by
      gcongr
      linarith
    _ = _ := by
      simp only [pow_add]
      norm_num
      simp only [one_div, inv_pow]
      field_simp

theorem mixed_accurate (length : ℕ → ℕ) (lists : ℕ → List (Code C))
    (π : (i : ℕ) → Equiv.Perm (Split C i)) (i : ℕ) (w : Code C) (A : ArrayAt C (i+1))
    (hf : fits A = true) {n t : ℕ} (hd : dim C (i+1) ≤ 2^n)
    (hp : t+n+length i+7 ≤ C.mixBits i) :
    ‖cm (mixed (bank C length lists π) i A w).get - matrix C length i w * cm A.get‖ ≤
      (1/2:ℝ)^t := by
  let rs := ((bank C length lists π).rows i w)
  let x : ArrayPair _ _ := (A, QArr.ofMat 0)
  have h := word_error (C.mixBits i) (by omega) rs x (by norm_num) (initial_bound A hf)
  have hr : runRef rs (value x) = matrix C length i w * cm A.get := by
    rw [← run_spec]
    change value (run ((gates C length i w).map (GateRows.row (loc C i))) (A,QArr.ofMat 0)) = _
    rw [GateRows.word_action, initial_value]
    rfl
  rw [hr] at h
  refine h.trans (precision (g := length i) hd ?_ hp)
  simpa [rs, bank, gates] using GateFields.decode_length (K := C.K₁+C.K₂) (wires C i) (length i) w

/-- Actual payload served for a passing word, not a rank in its candidate
list. The very same decoder determines the numerical matrix above. -/
theorem undo_payload (length : ℕ → ℕ) (lists : ℕ → List (Code C))
    (π : (i : ℕ) → Equiv.Perm (Split C i)) [NeZero C.Q] {i : ℕ}
    {X A : ArrayAt C (i+1)} {w : Code C} (hf : fits X = true)
    (hc : choose (bank C length lists π) i X = some (w,A)) (v : ℕ) :
    matrix C length i (word (bank C length lists π) (i+1) X (undoTag C (i+1)) v) =
      matrix C length i w := by rw [word_undo _ X A w hf hc v]


/-- Mixer on the split used by the encoder: relabel, then apply the public
row permutation after the *actual* decoded gate matrix. -/
noncomputable def mixer (length : ℕ → ℕ) (π : (i : ℕ) → Equiv.Perm (Split C i))
    (i : ℕ) (w : Code C) : Matrix (Split C i) (Split C i) ℂ :=
  permMat (π i)⁻¹ * (matrix C length i w).submatrix finSumFinEquiv finSumFinEquiv

theorem mixer_unitary (length : ℕ → ℕ) (π : (i : ℕ) → Equiv.Perm (Split C i))
    (i : ℕ) (w : Code C) : mixer length π i w ∈ Matrix.unitaryGroup _ ℂ :=
  (Matrix.unitaryGroup _ ℂ).mul_mem (permMat_mem_unitaryGroup _) <|
    WCirc.submatrix_equiv_mem_unitaryGroup (unitary length i w) _

/-- The mixing error at the full working precision is inherited by the
permuted matrix, without a factor of the dimension. -/
theorem working_accurate (length : ℕ → ℕ) (lists : ℕ → List (Code C))
    (π : (i : ℕ) → Equiv.Perm (Split C i)) (i : ℕ) (w : Code C) (X : ArrayAt C (i+1))
    (hf : fits X = true) {n t : ℕ} (hd : dim C (i+1) ≤ 2^n)
    (hp : t+n+length i+7 ≤ C.mixBits i) :
    let b := bank C length lists π
    ‖cm (working b i (mixed b i X w)) -
        mixer length π i w * (cm X.get).submatrix finSumFinEquiv finSumFinEquiv‖ ≤
      (1/2:ℝ)^t := by
  dsimp only
  let e : Split C i ≃ Fin (dim C (i+1)) := finSumFinEquiv
  let b := bank C length lists π
  let A := mixed b i X w
  let M := matrix C length i w
  let P : Matrix (Split C i) (Split C i) ℂ := permMat (π i)⁻¹
  have he := Matrix.submatrix_mul_equiv M (cm X.get) e e e
  rw [working, cm_permRowsQ, mixer, Matrix.mul_assoc]
  change ‖P * (cm A.get).submatrix e e - P * (M.submatrix e e * (cm X.get).submatrix e e)‖ ≤ _
  rw [he, ← Matrix.mul_sub]
  apply norm_mul_le_of_norm_le_one (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup _))
  exact (norm_submatrix_le (cm A.get - M * cm X.get) e.injective e.injective).trans
    (mixed_accurate length lists π i w X hf hd hp)

/-- The coarse test-copy bound comes from the actual numerical update and
one explicitly charged final rounding (so no independent comparator is
assumed to select the same word). -/
theorem test_accurate (length : ℕ → ℕ) (lists : ℕ → List (Code C))
    (π : (i : ℕ) → Equiv.Perm (Split C i)) (i : ℕ) (w : Code C) (X : ArrayAt C (i+1))
    (hf : fits X = true) {n t : ℕ} (hd : dim C (i+1) ≤ 2^n)
    (hp : t+n+length i+7 ≤ C.mixBits i) (U : Matrix (Split C i) (Split C i) ℂ)
    {err : ℝ} (hin : ‖(cm X.get).submatrix finSumFinEquiv finSumFinEquiv - U‖ ≤ err) :
    let b := bank C length lists π
    ‖cm (coarse b i (mixed b i X w)).get - blkD (mixer length π i w * U)‖ ≤
      (C.drop (i+1) + C.drop (i+1) : ℕ)*(1/2:ℝ)^(C.testBits i) + ((1/2)^t + err) := by
  let b := bank C length lists π
  let A := mixed b i X w
  let V := (cm X.get).submatrix finSumFinEquiv finSumFinEquiv
  let R := mixer length π i w
  have he : ‖cm (working b i A) - R*V‖ ≤ (1/2:ℝ)^t :=
    working_accurate length lists π i w X hf hd hp
  have hU : ‖R*V - R*U‖ ≤ err := FeedbackM10b.transform_error (mixer_unitary length π i w) hin
  have total := norm_add_le (cm (working b i A) - R*V) (R*V - R*U)
  rw [sub_add_sub_cancel] at total
  have h := (coarse_error b i A (R*U)).trans (add_le_add le_rfl
    (total.trans (add_le_add he hU)))
  simpa only [Nat.cast_add, two_mul] using h

end LinearQuerySynthesis.RandomSubcubic.GateBank
