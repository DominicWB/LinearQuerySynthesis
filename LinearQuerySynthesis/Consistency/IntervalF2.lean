/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.IntervalF2` (`intervalPrepG`, `intervalPrep_eq_intervalPrepG`, `splitProd`, `splitProd_mem_unitaryGroup`, `splitProd_sub_prepUpTo_le`, `splitProd_error`, ...). -/
import LinearQuerySynthesis.PaperRoute.Section6
import LinearQuerySynthesis.Refined.IvCoef
import LinearQuerySynthesis.Assembly
import LinearQuerySynthesis.Elem.Lift

/-! ## Appendix F.2: the finite-precision interval preparation with the constant C = 6 -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Sec6

open Matrix Finset Gates

section Rotations

variable {k s b m : ℕ}

/-- The interval preparation with arbitrary (implemented) acceptance unitaries; `intervalPrep` is
the case `R g x = flagRot (α g x)`. -/
noncomputable def intervalPrepG
    (Q : (Fin b → Bool) × Fin k → Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (R : (Fin b → Bool) × Fin k → (Fin m → Bool) → Matrix Bool Bool ℂ) :
    Matrix (((Fin b → Bool) × Fin k) × ((Fin m → Bool) × Bool))
      (((Fin b → Bool) × Fin k) × ((Fin m → Bool) × Bool)) ℂ :=
  ctrl fun g => ctrl (fun x => R g x) * (Q g ⊗ₖ (1 : Matrix Bool Bool ℂ))

theorem intervalPrep_eq_intervalPrepG
    (Q : (Fin b → Bool) × Fin k → Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (α : (Fin b → Bool) × Fin k → (Fin m → Bool) → ℂ) :
    intervalPrep Q α = intervalPrepG Q fun g x => flagRot (α g x) := by
  rfl

/-- The implemented split rotations of the depths below `n`, the depth `0` first (the shape of
`prepUpTo`). -/
noncomputable def splitProd (S : Fin m → Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    ℕ → Matrix (Fin m → Bool) (Fin m → Bool) ℂ
  | 0 => 1
  | n + 1 => (if h : n < m then S ⟨n, h⟩ else 1) * splitProd S n

/-- A product of unitary split rotations is unitary. -/
theorem splitProd_mem_unitaryGroup (S : Fin m → Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (hS : ∀ i, S i ∈ unitaryGroup (Fin m → Bool) ℂ) :
    ∀ n, splitProd S n ∈ unitaryGroup (Fin m → Bool) ℂ
  | 0 => one_mem _
  | n + 1 => by
    refine mul_mem ?_ (splitProd_mem_unitaryGroup S hS n)
    split_ifs with h
    · exact hS _
    · exact one_mem _

/-- The telescoping bound of `splitProd_error` for the first `n ≤ m` depths. -/
theorem splitProd_sub_prepUpTo_le {u : ℕ} (tbl : IntNode m → Fin (2 ^ u + 1))
    (S : Fin m → Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (hS : ∀ i, S i ∈ unitaryGroup (Fin m → Bool) ℂ) {η : ℝ}
    (h : ∀ i, ‖S i - splitRot tbl i‖ ≤ η) :
    ∀ n, n ≤ m → ‖splitProd S n - prepUpTo tbl n‖ ≤ n * η
  | 0, _ => by simp [splitProd, prepUpTo]
  | n + 1, hn => by
    have hlt : n < m := by omega
    have ih := splitProd_sub_prepUpTo_le tbl S hS h n hlt.le
    simp only [splitProd, prepUpTo, hlt, ↓reduceDIte]
    set A := S ⟨n, hlt⟩
    set R := splitRot tbl ⟨n, hlt⟩
    set P' := splitProd S n
    set P := prepUpTo tbl n
    have e : A * P' - R * P = (A - R) * P' + R * (P' - P) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    have hP' : ‖P'‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup (splitProd_mem_unitaryGroup S hS n)
    have hR : ‖R‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup (splitRot_mem_unitaryGroup tbl _)
    have hAR : ‖A - R‖ ≤ η := h _
    have hη : 0 ≤ η := (norm_nonneg _).trans hAR
    rw [e]
    calc ‖(A - R) * P' + R * (P' - P)‖ ≤ ‖A - R‖ * ‖P'‖ + ‖R‖ * ‖P' - P‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le' _ _) (norm_mul_le' _ _))
      _ ≤ η * 1 + 1 * (n * η) :=
          add_le_add (mul_le_mul hAR hP' (norm_nonneg _) hη)
            (mul_le_mul hR ih (norm_nonneg _) zero_le_one)
      _ = ((n + 1 : ℕ) : ℝ) * η := by push_cast; ring

/-- **Interval-rotation errors: "There are `h₀` split rotations"**: implemented unitary split rotations each
within `η` of the stored ones give a proposal unitary within `h₀ η` of `treePrep`. -/
theorem splitProd_error {u : ℕ} (tbl : IntNode m → Fin (2 ^ u + 1))
    (S : Fin m → Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (hS : ∀ i, S i ∈ unitaryGroup (Fin m → Bool) ℂ) {η : ℝ}
    (h : ∀ i, ‖S i - splitRot tbl i‖ ≤ η) :
    ‖splitProd S m - treePrep tbl‖ ≤ m * η := by
  exact splitProd_sub_prepUpTo_le tbl S hS h m le_rfl

/-- **Finite implementation of the interval rotations**: "Once the binary branch probabilities are fixed,
they define the same exact `q_i` in both preparation and acceptance. There are `h₀` split
rotations. Giving each operator error at most `ε/[C max{1,h₀}]` and the acceptance rotation error
at most `ε/C`, for a sufficiently large absolute constant `C`, bounds the complete amplified
preparation error by `ε`: one amplification round uses the preparation or its inverse three times,
so a factor-by-factor comparison sums only a constant multiple of these errors."

Here with the explicit constant `C = 6` and `h₀ = m`: for any stored table whose proposal obeys
(F.29), unitary implemented split rotations `S` and acceptance rotations `Racc` with those errors,
one signed amplification round followed by the flag flip is within `ε` of the ideal column, on the
whole register including the flag. -/
theorem interval_finite_error {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} {r : ℝ}
    {z : (Fin b → Bool) → Fin s → ℂ} (hV : V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ r)
    (hr : r < 1) (hz : ∀ l i, ‖z l i‖ = 1) (hk : k ≤ 2 ^ m) {u : ℕ}
    (tbl : (Fin b → Bool) × Fin k → IntNode m → Fin (2 ^ u + 1))
    (hq : ∀ g x, 8 / 17 * leafProb m V (diagonal (z g.1)) g.2 x + 1 / (34 * 2 ^ m) ≤
      tableProposal (tbl g) x)
    (S : (Fin b → Bool) × Fin k → Fin m → Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (hS : ∀ g i, S g i ∈ unitaryGroup (Fin m → Bool) ℂ)
    (Racc : (Fin b → Bool) × Fin k → (Fin m → Bool) → Matrix Bool Bool ℂ)
    (hR : ∀ g x, Racc g x ∈ unitaryGroup Bool ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hSerr : ∀ g i, ‖S g i - splitRot (tbl g) i‖ ≤ ε / (6 * max 1 (m : ℝ)))
    (hRerr : ∀ g x, ‖Racc g x - flagRot ((padRowsMSB m k * feedback V (diagonal (z g.1))) x g.2 /
      (2 * ((Real.sqrt (tableProposal (tbl g) x) : ℝ) : ℂ)))‖ ≤ ε / 6) :
    ‖permMat flagFlipE *
          oaaRound (intervalPrepG (fun g => splitProd (S g) m) Racc) intervalIn intervalSucc *
          intervalIn -
        intervalTarget V z‖ ≤ ε := by
  classical
  set α : (Fin b → Bool) × Fin k → (Fin m → Bool) → ℂ := fun g x =>
    (padRowsMSB m k * feedback V (diagonal (z g.1))) x g.2 /
      (2 * ((Real.sqrt (tableProposal (tbl g) x) : ℝ) : ℂ)) with hαdef
  -- the ideal round prepares the target exactly
  have hexact : permMat flagFlipE *
      oaaRound (intervalPrep (fun g => treePrep (tbl g)) α) intervalIn intervalSucc *
        intervalIn = intervalTarget V z :=
    interval_round_exact hV hD hr hz hk hq (fun g => treePrep (tbl g))
      fun g => ⟨treePrep_mem_unitaryGroup _, treePrep_mul_ket_zero _⟩
  set U := intervalPrep (fun g => treePrep (tbl g)) α with hUdef
  set U' := intervalPrepG (fun g => splitProd (S g) m) Racc with hU'def
  have hU : U ∈ unitaryGroup _ ℂ := by
    refine ctrl_mem_unitaryGroup fun g => mul_mem ?_ ?_
    · exact ctrl_mem_unitaryGroup fun x => flagRot_mem_unitaryGroup _
    · exact Matrix.kronecker_mem_unitary (treePrep_mem_unitaryGroup _) (one_mem _)
  have hU' : U' ∈ unitaryGroup _ ℂ := by
    refine ctrl_mem_unitaryGroup fun g => mul_mem ?_ ?_
    · exact ctrl_mem_unitaryGroup fun x => hR g x
    · exact Matrix.kronecker_mem_unitary (splitProd_mem_unitaryGroup _ (hS g) m) (one_mem _)
  have hι : (intervalIn (k := k) (b := b) (m := m))ᴴ * intervalIn (k := k) (b := b) (m := m) = 1 := by
    ext g g'
    simp only [intervalIn, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases h : g = g'
    · subst h; simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h1 : p = (g, (zeros (Fin m), false))
      · subst h1; simp [h]
      · simp [h1]
  have hυ : (intervalSucc (k := k) (b := b) (m := m))ᴴ * intervalSucc (k := k) (b := b) (m := m) = 1 := by
    ext g g'
    simp only [intervalSucc, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases h : g = g'
    · subst h; simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h1 : p = (g.1, (g.2, true))
      · subst h1
        have : ¬ ((g.1, (g.2, true)) : ((Fin b → Bool) × Fin k) × ((Fin m → Bool) × Bool)) =
            (g'.1, (g'.2, true)) := fun e => h (by
              simp only [Prod.mk.injEq] at e; exact Prod.ext e.1 e.2.1)
        rw [ite_eq_right this, mul_zero]
      · simp [h1]
  -- the split rotations: `m · ε/(6 max(1,m)) ≤ ε/6`
  have hm1 : (m : ℝ) * (ε / (6 * max 1 (m : ℝ))) ≤ ε / 6 := by
    have hM : (0 : ℝ) < max 1 (m : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hmM : (m : ℝ) / max 1 (m : ℝ) ≤ 1 := (div_le_one hM).2 (le_max_right _ _)
    have e : (m : ℝ) * (ε / (6 * max 1 (m : ℝ))) = ε / 6 * ((m : ℝ) / max 1 (m : ℝ)) := by
      field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) hmM
  -- the two preparations differ by at most `ε/3`
  have hdiff : ‖U' - U‖ ≤ ε / 3 := by
    have e : U' - U = ctrl fun g =>
        (ctrl (fun x => Racc g x) * (splitProd (S g) m ⊗ₖ (1 : Matrix Bool Bool ℂ)) -
          ctrl (fun x => flagRot (α g x)) * (treePrep (tbl g) ⊗ₖ (1 : Matrix Bool Bool ℂ))) := by
      rw [ctrl_sub]; rfl
    rw [e]
    refine norm_ctrl_le (by positivity) fun g => ?_
    set A' : Matrix ((Fin m → Bool) × Bool) ((Fin m → Bool) × Bool) ℂ :=
      ctrl (fun x => Racc g x) with hA'def
    set A : Matrix ((Fin m → Bool) × Bool) ((Fin m → Bool) × Bool) ℂ :=
      ctrl (fun x => flagRot (α g x)) with hAdef
    set B' : Matrix ((Fin m → Bool) × Bool) ((Fin m → Bool) × Bool) ℂ :=
      splitProd (S g) m ⊗ₖ (1 : Matrix Bool Bool ℂ) with hB'def
    set B : Matrix ((Fin m → Bool) × Bool) ((Fin m → Bool) × Bool) ℂ :=
      treePrep (tbl g) ⊗ₖ (1 : Matrix Bool Bool ℂ) with hBdef
    have e2 : A' * B' - A * B = (A' - A) * B' + A * (B' - B) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    have hA : ‖A' - A‖ ≤ ε / 6 := by
      rw [hA'def, hAdef, ← ctrl_sub]
      exact norm_ctrl_le (by positivity) fun x => hRerr g x
    have hB : ‖B' - B‖ ≤ ε / 6 := by
      have eB : B' - B = (splitProd (S g) m - treePrep (tbl g)) ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
        rw [hB'def, hBdef]
        ext p q
        simp [Matrix.kroneckerMap_apply, sub_mul]
      rw [eB]
      exact (Elem.norm_kron_one_le _).trans
        ((splitProd_error (tbl g) (S g) (hS g) (hSerr g)).trans hm1)
    have hB'1 : ‖B'‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup
      (Matrix.kronecker_mem_unitary (splitProd_mem_unitaryGroup _ (hS g) m) (one_mem _))
    have hA1 : ‖A‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup
      (ctrl_mem_unitaryGroup fun x => flagRot_mem_unitaryGroup _)
    rw [e2]
    calc ‖(A' - A) * B' + A * (B' - B)‖ ≤ ‖A' - A‖ * ‖B'‖ + ‖A‖ * ‖B' - B‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le' _ _) (norm_mul_le' _ _))
      _ ≤ ε / 6 * 1 + 1 * (ε / 6) :=
          add_le_add (mul_le_mul hA hB'1 (norm_nonneg _) (by positivity))
            (mul_le_mul hA1 hB (norm_nonneg _) zero_le_one)
      _ = ε / 3 := by ring
  -- one amplification round uses the preparation three times (`oaaRound_clean`, `J = 1`)
  have hround : ‖oaaRound U' intervalIn intervalSucc - oaaRound U intervalIn intervalSucc‖ ≤
      3 * (ε / 3) := by
    have h1 : ‖U' * 1 - 1 * U‖ ≤ ε / 3 := by
      rw [Matrix.mul_one, Matrix.one_mul]; exact hdiff
    have := Refined.IvC.oaaRound_clean hU' hU (J := 1) (by rw [conjTranspose_one, Matrix.one_mul])
      hι hυ h1
    simpa only [Matrix.one_mul, Matrix.mul_one] using this
  have hP : ‖permMat (flagFlipE (k := k) (b := b) (m := m))‖ ≤ 1 :=
    norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup _)
  have hι1 : ‖intervalIn (k := k) (b := b) (m := m)‖ ≤ 1 := norm_le_one_of_isometry hι
  rw [← hexact]
  have e3 : permMat flagFlipE * oaaRound U' intervalIn intervalSucc * intervalIn -
        permMat flagFlipE * oaaRound U intervalIn intervalSucc * intervalIn =
      permMat flagFlipE * (oaaRound U' intervalIn intervalSucc -
        oaaRound U intervalIn intervalSucc) * intervalIn := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [e3]
  calc ‖permMat flagFlipE * (oaaRound U' intervalIn intervalSucc -
          oaaRound U intervalIn intervalSucc) * intervalIn‖
      ≤ ‖permMat (flagFlipE (k := k) (b := b) (m := m))‖ *
          ‖oaaRound U' intervalIn intervalSucc - oaaRound U intervalIn intervalSucc‖ *
          ‖intervalIn (k := k) (b := b) (m := m)‖ :=
        (norm_mul_le' _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le' _ _) (norm_nonneg _))
    _ ≤ 1 * (3 * (ε / 3)) * 1 := by
        gcongr
    _ = ε := by ring

/-- **Sanity corollary**: with the stored split rotations and the exact acceptance rotations the
bound of `interval_finite_error` is `0`, so it recovers the exact one-round preparation of
`interval_round_exact` for the tree preparation. -/
theorem interval_finite_error_exact {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} {r : ℝ}
    {z : (Fin b → Bool) → Fin s → ℂ} (hV : V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ r)
    (hr : r < 1) (hz : ∀ l i, ‖z l i‖ = 1) (hk : k ≤ 2 ^ m) {u : ℕ}
    (tbl : (Fin b → Bool) × Fin k → IntNode m → Fin (2 ^ u + 1))
    (hq : ∀ g x, 8 / 17 * leafProb m V (diagonal (z g.1)) g.2 x + 1 / (34 * 2 ^ m) ≤
      tableProposal (tbl g) x) :
    permMat flagFlipE *
        oaaRound (intervalPrepG (fun g => splitProd (fun i => splitRot (tbl g) i) m)
          fun g x => flagRot ((padRowsMSB m k * feedback V (diagonal (z g.1))) x g.2 /
            (2 * ((Real.sqrt (tableProposal (tbl g) x) : ℝ) : ℂ))))
          intervalIn intervalSucc * intervalIn =
      intervalTarget V z := by
  have h := interval_finite_error hV hD hr hz hk tbl hq (fun g i => splitRot (tbl g) i)
    (fun g i => splitRot_mem_unitaryGroup _ _)
    (fun g x => flagRot ((padRowsMSB m k * feedback V (diagonal (z g.1))) x g.2 /
      (2 * ((Real.sqrt (tableProposal (tbl g) x) : ℝ) : ℂ))))
    (fun g x => flagRot_mem_unitaryGroup _) le_rfl (fun g i => by simp) (fun g x => by simp)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

end Rotations

end Sec6

end LinearQuerySynthesis
