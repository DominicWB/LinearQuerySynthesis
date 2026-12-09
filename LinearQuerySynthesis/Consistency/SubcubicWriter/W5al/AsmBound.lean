import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.AsmS1

set_option autoImplicit false

/-!
# The size bounds of the assembly

The small fields of both plans are at most `20 (tailSmall + 1)` (`planSmall0_le`, `planSmall1_le`; the
index width `size (drop (i+1)) ≤ mixBits i + 1` from `drop ≤ 2^n ≤ 2^mixBits`), so a stage's work
`c (P.s + P.k + 1)^2 (planSmall + 1)^j` is at most `tailWork (c 21^j) j` (`planWork0_le`, `planWork1_le`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds PlanTwin

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

theorem drop_size_le (C₀ n p i : ℕ) : ((final C₀ n p).drop (i+1)).size ≤ (final C₀ n p).mixBits i + 1 := by
  have h1 : (final C₀ n p).drop (i+1) = PublicDepth.drop n (i+1) := rfl
  have h2 : n ≤ (final C₀ n p).mixBits i := by
    show n ≤ (PrecisionSchedule.tol _ i + 5) + n + _ + 7
    omega
  have h3 : PublicDepth.drop n (i+1) ≤ 2 ^ n := by
    unfold PublicDepth.drop
    have hp := PublicDepth.positive n (PublicDepth.levels n - (i+1))
    have hw := (Depth.rows_window hp).1
    have hb := PublicDepth.bounded n (PublicDepth.levels n - (i+1))
    calc _ ≤ Depth.rows (PublicDepth.d n (i+1)) := Nat.div_le_self _ _
      _ ≤ PublicDepth.d n (i+1) := hw
      _ ≤ 2 ^ n := hb
  rw [h1]
  calc (PublicDepth.drop n (i+1)).size ≤ (2 ^ n).size := Nat.size_le_size h3
    _ = n + 1 := Nat.size_pow
    _ ≤ _ := by omega

theorem tailSmall_ge (C₀ n p i : ℕ) :
    (final C₀ n p).L + (final C₀ n p).K + (final C₀ n p).K₁ + (final C₀ n p).K₂ + (final C₀ n p).Q.size +
      (final C₀ n p).Bbits + (final C₀ n p).prec + (final C₀ n p).rowBits + (final C₀ n p).zBits +
      (final C₀ n p).mixBits i + (ComplexStageSchedule.shape C₀ n p i).vSlot ≤ tailSmall C₀ n p i := by
  dsimp only [tailSmall]; omega

theorem planSmall0_le {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) :
    planSmall (plan0 H b) (ComplexStageSchedule.shape C₀ n p i).vSlot (wzN C₀ n p) ≤
      20 * (tailSmall C₀ n p i + 1) := by
  have h1 := drop_size_le C₀ n p i
  have h2 := tailSmall_ge C₀ n p i
  have h3 : ((final C₀ n p).L + 2).size ≤ (final C₀ n p).L + 2 := Nat.size_le.2 Nat.lt_two_pow_self
  have hE : RecordColumn.Arrays.Route.E ((final C₀ n p).mixBits i) (final C₀ n p).zBits (final C₀ n p).rowBits ≤
      (final C₀ n p).mixBits i + (final C₀ n p).zBits + (final C₀ n p).rowBits := by
    unfold RecordColumn.Arrays.Route.E
    exact max_le (by omega) (max_le (by omega) (by omega))
  unfold planSmall wzN
  simp only [shp_E, shp_b, n0, L0, Q0, ea0, ez0, va0, vz0, prec0, bB0, K10, K20, layb, ChildFrame.C]
  omega

theorem planSmall1_le {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) :
    planSmall (plan1 H b) ((ComplexStageSchedule.shape C₀ n p i).vSlot + 1) (wzN C₀ n p) ≤
      20 * (tailSmall C₀ n p i + 1) := by
  have h1 := drop_size_le C₀ n p i
  have h2 := tailSmall_ge C₀ n p i
  have h3 : ((final C₀ n p).L + 2).size ≤ (final C₀ n p).L + 2 := Nat.size_le.2 Nat.lt_two_pow_self
  have hE : RecordColumn.Arrays.Route.E ((final C₀ n p).mixBits i) (final C₀ n p).zBits (final C₀ n p).rowBits ≤
      (final C₀ n p).mixBits i + (final C₀ n p).zBits + (final C₀ n p).rowBits := by
    unfold RecordColumn.Arrays.Route.E
    exact max_le (by omega) (max_le (by omega) (by omega))
  unfold planSmall wzN
  simp only [shp_E, shp_b, n1, L1, Q1, ea1, ez1, va1, vz1, prec1, bB1, K11, K21, layb, ChildFrame.C]
  omega

theorem pow_small_le {S P j : ℕ} (h : P ≤ 20 * (S + 1)) : (P + 1) ^ j ≤ 21 ^ j * (S + 1) ^ j := by
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) j

theorem planWork0_le {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b c j : ℕ) :
    planWork (plan0 H b) (ComplexStageSchedule.shape C₀ n p i).vSlot (wzN C₀ n p) c j ≤
      tailWork C₀ n p i (c * 21 ^ j) j := by
  unfold planWork tailWork
  have hd : (shp (final C₀ n p) i ((final C₀ n p).mixBits i)).s + (shp (final C₀ n p) i ((final C₀ n p).mixBits i)).k =
      dim (final C₀ n p) (i+1) := by rw [shp_s, shp_k, dim_succ]; ring
  have hp := pow_small_le (j := j) (planSmall0_le H b)
  have e : (plan0 H b : ColumnWords.Plan _ _) = plan0 H b := rfl
  show c * ((shp (final C₀ n p) i ((final C₀ n p).mixBits i)).s +
      (shp (final C₀ n p) i ((final C₀ n p).mixBits i)).k + 1) ^ 2 * _ ≤ _
  rw [hd]
  calc c * (dim (final C₀ n p) (i + 1) + 1) ^ 2 * (planSmall (plan0 H b) _ _ + 1) ^ j
      ≤ c * (dim (final C₀ n p) (i + 1) + 1) ^ 2 * (21 ^ j * (tailSmall C₀ n p i + 1) ^ j) :=
        Nat.mul_le_mul_left _ hp
    _ = c * 21 ^ j * (dim (final C₀ n p) (i + 1) + 1) ^ 2 * (tailSmall C₀ n p i + 1) ^ j := by ring

theorem planWork1_le {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b c j : ℕ) :
    planWork (plan1 H b) ((ComplexStageSchedule.shape C₀ n p i).vSlot + 1) (wzN C₀ n p) c j ≤
      tailWork C₀ n p i (c * 21 ^ j) j := by
  unfold planWork tailWork
  have hd : (shp (final C₀ n p) i ((final C₀ n p).mixBits i)).s + (shp (final C₀ n p) i ((final C₀ n p).mixBits i)).k =
      dim (final C₀ n p) (i+1) := by rw [shp_s, shp_k, dim_succ]; ring
  have hp := pow_small_le (j := j) (planSmall1_le H b)
  show c * ((shp (final C₀ n p) i ((final C₀ n p).mixBits i)).s +
      (shp (final C₀ n p) i ((final C₀ n p).mixBits i)).k + 1) ^ 2 * _ ≤ _
  rw [hd]
  calc c * (dim (final C₀ n p) (i + 1) + 1) ^ 2 * (planSmall (plan1 H b) _ _ + 1) ^ j
      ≤ c * (dim (final C₀ n p) (i + 1) + 1) ^ 2 * (21 ^ j * (tailSmall C₀ n p i + 1) ^ j) :=
        Nat.mul_le_mul_left _ hp
    _ = c * 21 ^ j * (dim (final C₀ n p) (i + 1) + 1) ^ 2 * (tailSmall C₀ n p i + 1) ^ j := by ring

theorem tailWork_mono' {C₀ n p i c c' j j' : ℕ} (hc : c ≤ c') (hj : j ≤ j') :
    tailWork C₀ n p i c j ≤ tailWork C₀ n p i c' j' := by
  unfold tailWork
  have h1 : (tailSmall C₀ n p i + 1) ^ j ≤ (tailSmall C₀ n p i + 1) ^ j' := Nat.pow_le_pow_right (by omega) hj
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) h1

/-- The common factor of the work measures. -/
theorem tailWork_ge {C₀ n p i c j : ℕ} (hc : 1 ≤ c) (hj : 1 ≤ j) :
    dim (final C₀ n p) (i+1) + tailSmall C₀ n p i + 1 ≤ tailWork C₀ n p i c j := by
  unfold tailWork
  have h1 : tailSmall C₀ n p i + 1 ≤ (tailSmall C₀ n p i + 1) ^ j := by
    calc tailSmall C₀ n p i + 1 = (tailSmall C₀ n p i + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hj
  have h2 : dim (final C₀ n p) (i+1) + 1 ≤ (dim (final C₀ n p) (i+1) + 1) ^ 2 := by nlinarith
  calc dim (final C₀ n p) (i+1) + tailSmall C₀ n p i + 1
      ≤ (dim (final C₀ n p) (i+1) + 1) * (tailSmall C₀ n p i + 1) := by nlinarith
    _ ≤ (dim (final C₀ n p) (i+1) + 1) ^ 2 * (tailSmall C₀ n p i + 1) ^ j := Nat.mul_le_mul h2 h1
    _ ≤ c * (dim (final C₀ n p) (i+1) + 1) ^ 2 * (tailSmall C₀ n p i + 1) ^ j := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis
