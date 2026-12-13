/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.LargeFractionScan` (`quadM`, `lfM`, `lfPot`, `lfM_nonneg`, `quadM_nonneg`, `rtr_upd_mul`, ...). -/
import LinearQuerySynthesis.Exec.OnePass

/-! ## Appendix H.5: the larger-fraction scan and its potential argument -/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Exec

namespace LargeFraction

open Matrix OnePass

section Kill

/-!  ### The standalone check lemmas -/

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `t = y†My` for `y = C r†`: `Tr (C r† r C M)`. -/
noncomputable def quadM (C M : Matrix σ σ ℂ) (r : Matrix Unit σ ℂ) : ℝ :=
  rtr (C * rᴴ * (r * C) * M)

/-- The weight matrix `cI + vG` of the potential, `c = 1/1024`, `v = α(1-α) = 7/64`. -/
noncomputable def lfM (G : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  (1 / 1024 : ℝ) • (1 : Matrix σ σ ℂ) + (7 / 64 : ℝ) • G

/-- **The potential of H.5**, `F = A + (m₀ - j) a - Tr[R(cI + vG)]` with `a = 63/512`; `rem` is the
number `m₀ - j` of rows still to be scanned. -/
noncomputable def lfPot (C G : Matrix σ σ ℂ) (a : ℕ) (rem : ℝ) : ℝ :=
  a + rem * (63 / 512) - rtr (C * lfM G)

theorem lfM_nonneg {G : Matrix σ σ ℂ} (hG : 0 ≤ G) : 0 ≤ lfM G :=
  add_nonneg (smul_nonneg (by norm_num) zero_le_one) (smul_nonneg (by norm_num) hG)

theorem quadM_nonneg {C M : Matrix σ σ ℂ} (hC : C.IsHermitian) (hM : 0 ≤ M)
    (r : Matrix Unit σ ℂ) : 0 ≤ quadM C M r := by
  have e : C * rᴴ * (r * C) = (r * C)ᴴ * (r * C) := by
    rw [conjTranspose_mul, hC.eq]
  rw [quadM, e]
  exact rtr_mul_nonneg (conjTranspose_mul_self_nonneg _) hM

theorem rtr_upd_mul (C M : Matrix σ σ ℂ) (r : Matrix Unit σ ℂ) (sg : ℝ) :
    rtr (upd C r sg * M) = rtr (C * M) - coefT C r sg * quadM C M r := by
  rw [upd, Matrix.sub_mul, rtr_sub, Matrix.smul_mul, Complex.coe_smul, rtr_smul, quadM]

theorem rtr_mul_row (C : Matrix σ σ ℂ) (r : Matrix Unit σ ℂ) :
    rtr (C * (rᴴ * r)) = quadL C r := by
  rw [← Matrix.mul_assoc, rtr_mul_comm, quadL, rtr, Matrix.mul_assoc]

omit [Fintype σ] in
theorem lfM_add_row (G' : Matrix σ σ ℂ) (r : Matrix Unit σ ℂ) :
    lfM (G' + rᴴ * r) = lfM G' + (7 / 64 : ℝ) • (rᴴ * r) := by
  unfold lfM; module

/-- **Monotonicity of the scan potential** (before rounding).  `G' = G_{j+1}` is the
remaining-Gram matrix after the row `r`, `G_j = G' + r†r`, `l = r C r†`, `t = y†(cI + vG')y`,
`D₊ = 1 + l/8`, `D₋ = 1 - 7l/8`.  If the test `D₋ > 1/64` and `t ≤ D₊D₋` holds, the acceptance
update (`σ = α - 1 = -7/8`, one more accepted row) does not decrease `F`; otherwise the rejection
update (`σ = α = 1/8`) does not. -/
theorem lf_potential_mono {C G' : Matrix σ σ ℂ} (hC : C.PosDef) (hG' : 0 ≤ G')
    (r : Matrix Unit σ ℂ) (a : ℕ) (rem : ℝ) :
    ((1 / 64 < 1 - 7 / 8 * quadL C r ∧
        quadM C (lfM G') r ≤ (1 + 1 / 8 * quadL C r) * (1 - 7 / 8 * quadL C r)) →
      lfPot C (G' + rᴴ * r) a (rem + 1) ≤ lfPot (upd C r (-7 / 8)) G' (a + 1) rem) ∧
    (¬ (1 / 64 < 1 - 7 / 8 * quadL C r ∧
        quadM C (lfM G') r ≤ (1 + 1 / 8 * quadL C r) * (1 - 7 / 8 * quadL C r)) →
      lfPot C (G' + rᴴ * r) a (rem + 1) ≤ lfPot (upd C r (1 / 8)) G' a rem) := by
  have hl : 0 ≤ quadL C r := quadL_nonneg hC r
  have ht : 0 ≤ quadM C (lfM G') r := quadM_nonneg hC.isHermitian (lfM_nonneg hG') r
  have hold : rtr (C * lfM (G' + rᴴ * r)) = rtr (C * lfM G') + 7 / 64 * quadL C r := by
    rw [lfM_add_row, Matrix.mul_add, rtr_add, Matrix.mul_smul, rtr_smul, rtr_mul_row]
  set l := quadL C r with hldef
  set t := quadM C (lfM G') r with htdef
  constructor
  · rintro ⟨hD, htest⟩
    have hDm : 0 < 1 - 7 / 8 * l := by linarith
    have hcoef : coefT C r (-7 / 8) * t = -(7 / 8 * t / (1 - 7 / 8 * l)) := by
      rw [coefT, ← hldef]
      have : (1 : ℝ) + -7 / 8 * l = 1 - 7 / 8 * l := by ring
      rw [this]; field_simp
    have hq : 7 / 8 * t / (1 - 7 / 8 * l) ≤ 7 / 8 * (1 + 1 / 8 * l) := by
      rw [div_le_iff₀ hDm]; nlinarith
    simp only [lfPot, hold, rtr_upd_mul]
    push_cast
    nlinarith
  · intro hno
    have hDp : 0 < 1 + 1 / 8 * l := by nlinarith
    have hcoef : coefT C r (1 / 8) * t = 1 / 8 * t / (1 + 1 / 8 * l) := by
      rw [coefT, ← hldef]; field_simp
    have hq0 : 0 ≤ 1 / 8 * t / (1 + 1 / 8 * l) := by positivity
    simp only [lfPot, hold, rtr_upd_mul]
    by_cases hD : 1 / 64 < 1 - 7 / 8 * l
    · have ht2 : (1 + 1 / 8 * l) * (1 - 7 / 8 * l) < t := by
        by_contra h
        exact hno ⟨hD, not_lt.1 h⟩
      have hq : 1 / 8 * (1 - 7 / 8 * l) ≤ 1 / 8 * t / (1 + 1 / 8 * l) := by
        rw [le_div_iff₀ hDp]; nlinarith
      nlinarith
    · nlinarith

/-- Downward rounding (`E ⪯ 0`) of the stored inverse does not decrease the potential. -/
theorem lfPot_round {C E G : Matrix σ σ ℂ} (hE : E ≤ 0) (hG : 0 ≤ G) (a : ℕ) (rem : ℝ) :
    lfPot C G a rem ≤ lfPot (C + E) G a rem := by
  have h : 0 ≤ rtr (-E * lfM G) := rtr_mul_nonneg (neg_nonneg.2 hE) (lfM_nonneg hG)
  rw [Matrix.neg_mul, show rtr (-(E * lfM G)) = -rtr (E * lfM G) by
    simp [rtr, Matrix.trace_neg]] at h
  simp only [lfPot, Matrix.add_mul, rtr_add]
  linarith

/-- **The count**: a state with `F ≥ F₀ = 16 s a - (v + c) s / b₀` after all `m₀ = 16 s` rows has
accepted at least `(63/32 - 113/120) s = (493/480) s > s` of them. -/
theorem lf_count {s : ℕ} {C G : Matrix (Fin s) (Fin s) ℂ} (hC : 0 ≤ C) (hG : 0 ≤ G) {a : ℕ}
    (h : lfPot ((128 / 15 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ)) 1 0 (16 * s) ≤ lfPot C G a 0) :
    (493 / 480 : ℝ) * s ≤ a := by
  have h0 : 0 ≤ rtr (C * lfM G) := rtr_mul_nonneg hC (lfM_nonneg hG)
  have e : rtr ((128 / 15 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) * lfM 1) = 113 / 120 * s := by
    have : lfM (1 : Matrix (Fin s) (Fin s) ℂ) = (113 / 1024 : ℝ) • 1 := by
      unfold lfM; rw [← add_smul]; norm_num
    rw [this, smul_mul_smul_comm, Matrix.one_mul, rtr_smul, rtr_one]
    ring
  simp only [lfPot, e] at h
  push_cast at h
  linarith

end Kill

section Exec

/-!  ### The executable scan -/

variable {ρ : Type*} {s : ℕ}

/-- The state of the scan: the stored inverse `R`, the remaining-Gram matrix `G_j` ("we now keep
one extra `s × s` matrix", opening paragraph of Appendix H.5) and the accepted rows in order. -/
structure LFState (ρ : Type*) (s : ℕ) where
  R : Matrix (Fin s) (Fin s) QC
  G : Matrix (Fin s) (Fin s) QC
  acc : List ρ

/-- `D₊ = 1 + α l`, `α = 1/8`. -/
def lfDp (R : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) : ℚ := 1 + 1 / 8 * opL R r

/-- `D₋ = 1 - (1 - α) l`. -/
def lfDm (R : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) : ℚ := 1 - 7 / 8 * opL R r

/-- `y†(cI + vG_{j+1})y` for `y = R x`, `c = 1/1024`, `v = α(1 - α) = 7/64`. -/
def lfT (R G' : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) : ℚ :=
  ((r * R * ((QC.ofQ (1 / 1024) • (1 : Matrix (Fin s) (Fin s) QC) + QC.ofQ (7 / 64) • G') *
    (R * rᴴ))) () ()).re

/-- **The test of Eq. (H.28) (`eq:largefraction-test`)**: "Accept precisely when `D₋ > β` and
`y†(cI + ωG_{j+1})y ≤ D₊D₋`", `β = 1/64`. -/
def lfAccept (R G' : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) : Bool :=
  decide (1 / 64 < lfDm R r) && decide (lfT R G' r ≤ lfDp R r * lfDm R r)

/-- `σ = α - 1 = -7/8` on acceptance, `σ = α = 1/8` on rejection. -/
def lfSg (a : Bool) : ℚ := if a then -7 / 8 else 1 / 8

/-- The exact update of Eq. (B.4) (`eq:stream-update`), `R - σ y y†/(1 + σ l)`. -/
def lfPre (R : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) (a : Bool) :
    Matrix (Fin s) (Fin s) QC :=
  R - QC.ofQ (lfSg a / (1 + lfSg a * opL R r)) • ((R * rᴴ) * (R * rᴴ)ᴴ)

/-- **One step of the scan** on row `i`: "form `G_{j+1} = G_j - xx†`", decide by Eq. (H.28), update
by Eq. (B.4), round Hermitian to `b` bits and shift down by `2sh` ("the same downward matrix
rounding as above"). -/
def lfStep (b : ℕ) (X : Matrix ρ (Fin s) QC) (st : LFState ρ s) (i : ρ) : LFState ρ s :=
  let r := qrow X i
  let G' := (QArr.ofMat (st.G - rᴴ * r)).get
  let a := lfAccept st.R G' r
  { R := (QArr.ofMat (hround b (lfPre st.R r a) -
      QC.ofQ (opShift s b) • (1 : Matrix (Fin s) (Fin s) QC))).get
    G := G'
    acc := if a then st.acc ++ [i] else st.acc }

/-- "Start with `R = b₀⁻¹I` and `G₀ = I`", `b₀ = 15/128` (the fixed rational `128/15`, used
exactly in the first step). -/
def lfInit : LFState ρ s := ⟨QC.ofQ (128 / 15) • (1 : Matrix (Fin s) (Fin s) QC), 1, []⟩

/-- **The larger-fraction scan** of the rows in the given order. -/
def lfScan (b : ℕ) (X : Matrix ρ (Fin s) QC) (rows : List ρ) : LFState ρ s :=
  rows.foldl (lfStep b X) lfInit

end Exec

section Correspondence

/-! ### The exact images of the executable quantities -/

variable {ρ : Type*} {s : ℕ}

theorem lfStep_G (b : ℕ) (X : Matrix ρ (Fin s) QC) (st : LFState ρ s) (i : ρ) :
    (lfStep b X st i).G = st.G - (qrow X i)ᴴ * qrow X i := by
  simp only [lfStep, QArr.get_ofMat]

theorem lfStep_acc (b : ℕ) (X : Matrix ρ (Fin s) QC) (st : LFState ρ s) (i : ρ) :
    (lfStep b X st i).acc = if lfAccept st.R (st.G - (qrow X i)ᴴ * qrow X i) (qrow X i) then
      st.acc ++ [i] else st.acc := by
  simp only [lfStep, QArr.get_ofMat]

theorem cm_lfStep_R (b : ℕ) (X : Matrix ρ (Fin s) QC) (st : LFState ρ s) (i : ρ) :
    cm (lfStep b X st i).R =
      cm (hround b (lfPre st.R (qrow X i)
        (lfAccept st.R (st.G - (qrow X i)ᴴ * qrow X i) (qrow X i)))) -
        (2 * s * (1 / 2 : ℝ) ^ b) • 1 := by
  simp only [lfStep, QArr.get_ofMat]
  rw [cm_sub, cm_ofQ_smul_one, opShift]
  push_cast; ring_nf

theorem lfScan_append (b : ℕ) (X : Matrix ρ (Fin s) QC) (L : List ρ) (i : ρ) :
    lfScan b X (L ++ [i]) = lfStep b X (lfScan b X L) i := by
  simp only [lfScan, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem cm_lfInit_R :
    cm (lfInit : LFState ρ s).R = (128 / 15 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
  simp only [lfInit]; rw [cm_ofQ_smul_one]; norm_num

theorem cm_lfDm (R : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) :
    ((lfDm R r : ℚ) : ℝ) = 1 - 7 / 8 * quadL (cm R) (cm r) := by
  rw [lfDm]; push_cast; rw [cm_opL]

theorem cm_lfDp (R : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) :
    ((lfDp R r : ℚ) : ℝ) = 1 + 1 / 8 * quadL (cm R) (cm r) := by
  rw [lfDp]; push_cast; rw [cm_opL]

theorem cm_lfWeight (G' : Matrix (Fin s) (Fin s) QC) :
    cm (QC.ofQ (1 / 1024) • (1 : Matrix (Fin s) (Fin s) QC) + QC.ofQ (7 / 64) • G') =
      lfM (cm G') := by
  rw [cm_add, cm_ofQ_smul_one, cm_ofQ_smul, lfM]; norm_num

theorem cm_lfT (R G' : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) :
    ((lfT R G' r : ℚ) : ℝ) = quadM (cm R) (lfM (cm G')) (cm r) := by
  rw [quadM, Matrix.mul_assoc (cm R * (cm r)ᴴ), rtr_mul_comm, trace_unit, ← cm_lfWeight,
    ← cm_conjTranspose, ← cm_mul, ← cm_mul, ← cm_mul, ← cm_mul, cm_apply, QC.toC_re, lfT]
  simp only [Matrix.mul_assoc]

theorem cm_lfPre (R : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) (a : Bool)
    (hR : (cm R).IsHermitian) :
    cm (lfPre R r a) = upd (cm R) (cm r) ((lfSg a : ℚ) : ℝ) := by
  have ht : ((lfSg a / (1 + lfSg a * opL R r) : ℚ) : ℝ) =
      coefT (cm R) (cm r) ((lfSg a : ℚ) : ℝ) := by
    rw [coefT, ← cm_opL]; push_cast; ring
  rw [lfPre, upd, cm_sub, cm_ofQ_smul, ht, ← Complex.coe_smul]
  simp only [cm_mul, cm_conjTranspose]
  rw [conjTranspose_mul, conjTranspose_conjTranspose, hR.eq]

end Correspondence

section Invariant

/-! ### The prefix invariant -/

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {s : ℕ}

/-- The target `B(P, A) = b₀ I + α Σ_{i∈P} x_i x_i† - Σ_{i∈A} x_i x_i†`, `b₀ = 15/128`,
`α = 1/8` (Eq. (B.2) with the constants of Appendix H.5). -/
noncomputable def lfB (Y : Matrix ρ (Fin s) ℂ) (P A : Finset ρ) : Matrix (Fin s) (Fin s) ℂ :=
  (15 / 128 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) + (1 / 8 : ℝ) • rowGram Y P - rowGram Y A

theorem lfB_isHermitian (Y : Matrix ρ (Fin s) ℂ) (P A : Finset ρ) : (lfB Y P A).IsHermitian := by
  have hG : ∀ I, (rowGram Y I).IsHermitian := fun I =>
    ((Matrix.nonneg_iff_posSemidef).1 (rowGram_nonneg Y I)).isHermitian
  exact ((isHermitian_one.smul (IsSelfAdjoint.all _)).add
    ((hG P).smul (IsSelfAdjoint.all _))).sub (hG A)

/-- `B_j ⪯ (b₀ + α) I = (31/128) I`. -/
theorem lfB_le {Y : Matrix ρ (Fin s) ℂ} (hY : ‖Y‖ ≤ 1) (P A : Finset ρ) :
    lfB Y P A ≤ (31 / 128 : ℝ) • 1 := by
  rw [← sub_nonneg]
  have e : (31 / 128 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) - lfB Y P A =
      (1 / 8 : ℝ) • (1 - rowGram Y P) + rowGram Y A := by
    unfold lfB; module
  rw [e]
  exact add_nonneg (smul_nonneg (by norm_num) (sub_nonneg.2 (rowGram_le_one hY P)))
    (rowGram_nonneg Y A)

/-- **The prefix invariant** of the larger-fraction scan after the duplicate-free prefix `L`, with
`m` rows in total (`m₀ = 16 s` in the manuscript): the stored inverse is positive definite, the
remaining-Gram matrix is exact, the represented inverse is within `8|L|sh` of `B(L, A)`, the
potential `F` has not decreased, and the accepted rows form a sublist of `L`. -/
structure LFInv (b : ℕ) (X : Matrix ρ (Fin s) QC) (m : ℝ) (L : List ρ) (st : LFState ρ s) :
    Prop where
  pd : (cm st.R).PosDef
  G : cm st.G = 1 - rowGram (cm X) L.toFinset
  err : ‖(cm st.R)⁻¹ - lfB (cm X) L.toFinset st.acc.toFinset‖ ≤
    8 * L.length * s * (1 / 2 : ℝ) ^ b
  pot : lfPot ((128 / 15 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ)) 1 0 m ≤
    lfPot (cm st.R) (cm st.G) st.acc.length (m - L.length)
  sub : st.acc.Sublist L

omit [Fintype ρ] in
theorem lfInv_init (b : ℕ) (X : Matrix ρ (Fin s) QC) (m : ℝ) :
    LFInv b X m [] (lfInit : LFState ρ s) := by
  have hR : cm (lfInit : LFState ρ s).R = (128 / 15 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) :=
    cm_lfInit_R
  have hG : cm (lfInit : LFState ρ s).G = 1 := cm_one
  have hacc : (lfInit : LFState ρ s).acc = [] := rfl
  have hB : lfB (cm X) ([] : List ρ).toFinset ([] : List ρ).toFinset =
      (15 / 128 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
    simp [lfB, rowGram]
  refine ⟨?_, ?_, ?_, ?_, by rw [hacc]⟩
  · rw [hR]; exact posDef_smul_one (by norm_num)
  · rw [hG]; simp [rowGram]
  · rw [hR, hacc, inv_smul_one (by norm_num), hB]; norm_num
  · rw [hR, hG, hacc]; simp

/-- **One step preserves the invariant.** -/
theorem lfInv_step {b : ℕ} {X : Matrix ρ (Fin s) QC} (hX : ‖cm X‖ ≤ 1) {m : ℝ} {L : List ρ}
    {st : LFState ρ s} (hI : LFInv b X m L st) {i : ρ} (hi : i ∉ L)
    (hmesh : 8 * ((L.length : ℝ) + 1) * s * (1 / 2 : ℝ) ^ b ≤ 1 / 2048) :
    LFInv b X m (L ++ [i]) (lfStep b X st i) := by
  set C := cm st.R with hCdef
  set rc := rowVec (cm X) i with hrcdef
  have hrc : cm (qrow X i) = rc := cm_qrow X i
  have hC : C.PosDef := hI.pd
  have hCh : C.IsHermitian := hC.isHermitian
  set l := quadL C rc with hldef
  set h : ℝ := (1 / 2 : ℝ) ^ b with hhdef
  have hh0 : 0 ≤ h := by positivity
  have hl : 0 ≤ l := quadL_nonneg hC rc
  have hiL : i ∉ L.toFinset := fun h' => hi (List.mem_toFinset.1 h')
  have hiA : i ∉ st.acc.toFinset := fun h' => hi (hI.sub.subset (List.mem_toFinset.1 h'))
  -- the remaining-Gram matrix `G_{j+1}`
  set G' := cm (st.G - (qrow X i)ᴴ * qrow X i) with hG'def
  have hGj : cm st.G = G' + rcᴴ * rc := by
    rw [hG'def, cm_sub, cm_mul, cm_conjTranspose, hrc]; abel
  have hG'eq : G' = 1 - rowGram (cm X) (L ++ [i]).toFinset := by
    rw [hG'def, cm_sub, cm_mul, cm_conjTranspose, hrc, hI.G, toFinset_append_singleton,
      rowGram_insert _ hiL]
    abel
  have hG'0 : 0 ≤ G' := by rw [hG'eq]; exact sub_nonneg.2 (rowGram_le_one hX _)
  have hGnew : cm (lfStep b X st i).G = G' := by rw [lfStep_G]
  -- the test of Eq. (H.28) in exact form
  set t := quadM C (lfM G') rc with htdef
  obtain ⟨a, hadef⟩ : ∃ a, lfAccept st.R (st.G - (qrow X i)ᴴ * qrow X i) (qrow X i) = a :=
    ⟨_, rfl⟩
  have htest : a = true ↔ (1 / 64 < 1 - 7 / 8 * l ∧ t ≤ (1 + 1 / 8 * l) * (1 - 7 / 8 * l)) := by
    have e1 : ((lfDm st.R (qrow X i) : ℚ) : ℝ) = 1 - 7 / 8 * l := by rw [cm_lfDm, hrc]
    have e2 : ((lfDp st.R (qrow X i) : ℚ) : ℝ) = 1 + 1 / 8 * l := by rw [cm_lfDp, hrc]
    have e3 : ((lfT st.R (st.G - (qrow X i)ᴴ * qrow X i) (qrow X i) : ℚ) : ℝ) = t := by
      rw [cm_lfT, hrc]
    rw [← hadef]
    simp only [lfAccept, Bool.and_eq_true, decide_eq_true_eq]
    rw [← e1, ← e2, ← e3]
    have c64 : ((1 / 64 : ℚ) : ℝ) = 1 / 64 := by norm_num
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by exact_mod_cast h2⟩
      have := (Rat.cast_lt (K := ℝ)).2 h1
      rwa [c64] at this
    · rintro ⟨h1, h2⟩
      refine ⟨(Rat.cast_lt (K := ℝ)).1 (by rwa [c64]), by exact_mod_cast h2⟩
  -- the decision
  set Bold := lfB (cm X) L.toFinset st.acc.toFinset with hBold
  set Bnew := lfB (cm X) (L ++ [i]).toFinset (lfStep b X st i).acc.toFinset with hBnew
  have hmono := lf_potential_mono hC hG'0 rc st.acc.length (m - ((L.length : ℝ) + 1))
  rw [← hGj] at hmono
  obtain ⟨sg, bacc, hsg, hD, hpotU, hlen, hB, hsub⟩ : ∃ (sg : ℝ) (bacc : ℕ),
      ((lfSg a : ℚ) : ℝ) = sg ∧ 0 < 1 + sg * l ∧
      lfPot C (cm st.G) st.acc.length (m - ((L.length : ℝ) + 1) + 1) ≤
        lfPot (upd C rc sg) G' (st.acc.length + bacc) (m - ((L.length : ℝ) + 1)) ∧
      (lfStep b X st i).acc.length = st.acc.length + bacc ∧
      Bnew = Bold + sg • (rcᴴ * rc) ∧ (lfStep b X st i).acc.Sublist (L ++ [i]) := by
    by_cases ha : a = true
    · have hacc : (lfStep b X st i).acc = st.acc ++ [i] := by
        rw [lfStep_acc, hadef]; simp [ha]
      refine ⟨-7 / 8, 1, by rw [ha]; norm_num [lfSg], by linarith [(htest.1 ha).1],
        hmono.1 (htest.1 ha), by simp [hacc], ?_,
        by rw [hacc]; exact hI.sub.append (List.Sublist.refl _)⟩
      rw [hBnew, hBold, hacc, toFinset_append_singleton, toFinset_append_singleton, lfB, lfB,
        rowGram_insert _ hiL, rowGram_insert _ hiA]
      module
    · have hacc : (lfStep b X st i).acc = st.acc := by
        rw [lfStep_acc, hadef]; simp [ha]
      have ha' : a = false := by simpa using ha
      refine ⟨1 / 8, 0, by rw [ha']; norm_num [lfSg], by linarith,
        hmono.2 (fun h' => ha (htest.2 h')), by simp [hacc], ?_,
        by rw [hacc]; exact hI.sub.trans (List.sublist_append_left L [i])⟩
      rw [hBnew, hBold, hacc, toFinset_append_singleton, lfB, lfB, rowGram_insert _ hiL]
      module
  -- the exact update
  set C' := upd C rc sg with hC'def
  have hpre : cm (lfPre st.R (qrow X i) a) = C' := by rw [cm_lfPre _ _ _ hCh, hrc, hsg]
  have hC' : C'.PosDef := upd_posDef hC rc hD
  have hinv' : C'⁻¹ = C⁻¹ + (sg : ℂ) • (rcᴴ * rc) := upd_inv hC rc hD.ne'
  have hdiff : C'⁻¹ - Bnew = C⁻¹ - Bold := by
    rw [hinv', hB, Complex.coe_smul]; abel
  have hδ : 8 * (L.length : ℝ) * s * h ≤ 1 / 2048 := by
    have : 8 * (L.length : ℝ) * s * h ≤ 8 * ((L.length : ℝ) + 1) * s * h := by
      have : (0 : ℝ) ≤ 8 * s * h := by positivity
      nlinarith
    linarith
  -- `1 ⪯ C'`, since `b₀ + α + 1/2048 < 1`
  have hge1 : (1 : Matrix (Fin s) (Fin s) ℂ) ≤ C' := by
    have hCi0 : 0 ≤ C'⁻¹ := (Matrix.nonneg_iff_posSemidef).2 hC'.inv.posSemidef
    have hBh : Bnew.IsHermitian := by rw [hBnew]; exact lfB_isHermitian _ _ _
    have h1 := (le_add_norm_smul hC'.inv.isHermitian hBh).1
    have h2 : ‖C'⁻¹ - Bnew‖ ≤ 1 / 2048 := by rw [hdiff]; exact hI.err.trans hδ
    have h3 : C'⁻¹ ≤ (1 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
      calc C'⁻¹ ≤ Bnew + ‖C'⁻¹ - Bnew‖ • 1 := h1
        _ ≤ (31 / 128 : ℝ) • 1 + (1 / 2048 : ℝ) • 1 :=
            add_le_add (lfB_le hX _ _) (smul_one_mono h2)
        _ ≤ (1 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
            rw [← add_smul]; exact smul_one_mono (by norm_num)
    have h4 : ‖C'⁻¹‖ ≤ 1 := norm_le_of_nonneg_of_le hCi0 zero_le_one h3
    simpa using smul_one_le_of_norm_inv_le hC' one_pos h4
  -- rounding
  set F := cm (hround b (lfPre st.R (qrow X i) a)) - C' with hFdef
  have hFh : F.IsHermitian := (cm_hround_isHermitian b _).sub hC'.isHermitian
  have hF : ‖F‖ ≤ 2 * s * h := by
    have := cm_hround_err b (lfPre st.R (qrow X i) a) (by rw [hpre]; exact hC'.isHermitian)
    rwa [hpre] at this
  set E := F - (2 * s * h) • (1 : Matrix (Fin s) (Fin s) ℂ) with hEdef
  have hRn : cm (lfStep b X st i).R = C' + E := by
    rw [cm_lfStep_R, hadef, hEdef, hFdef]; abel
  obtain ⟨hElo, hEhi⟩ := shift_bounds hFh hF
  have he2 : 2 * (2 * (s : ℝ) * h) ≤ 1 / 2 := by
    have : (0 : ℝ) ≤ 8 * L.length * s * h := by positivity
    nlinarith
  obtain ⟨hpdn, hinvn, -, -⟩ :=
    round_step hge1 (e := 2 * (2 * s * h)) (by positivity) he2 hElo hEhi
  refine ⟨hRn ▸ hpdn, by rw [hGnew, hG'eq], ?_, ?_, hsub⟩
  · rw [hRn]
    calc ‖(C' + E)⁻¹ - Bnew‖ = ‖((C' + E)⁻¹ - C'⁻¹) + (C'⁻¹ - Bnew)‖ := by congr 1; abel
      _ ≤ ‖(C' + E)⁻¹ - C'⁻¹‖ + ‖C'⁻¹ - Bnew‖ := norm_add_le _ _
      _ ≤ 2 * (2 * (2 * s * h)) + 8 * L.length * s * h := by
          rw [hdiff]; exact add_le_add hinvn hI.err
      _ = 8 * ((L ++ [i]).length : ℕ) * s * h := by
          simp only [List.length_append, List.length_singleton]; push_cast; ring
  · rw [hRn, hGnew, hlen]
    have h3 := lfPot_round (C := C') hEhi hG'0 (st.acc.length + bacc) (m - ((L.length : ℝ) + 1))
    have h4 := hI.pot
    rw [← hCdef] at h4
    simp only [List.length_append, List.length_singleton]
    unfold lfPot at hpotU h3 h4 ⊢
    push_cast at hpotU h3 h4 ⊢
    linarith

/-- **The invariant along the scan.** -/
theorem lfInv_scan {b : ℕ} {X : Matrix ρ (Fin s) QC} (hX : ‖cm X‖ ≤ 1) {d : ℕ}
    (hmesh : 8 * (d : ℝ) * s * (1 / 2 : ℝ) ^ b ≤ 1 / 2048) (m : ℝ) :
    ∀ L : List ρ, L.Nodup → L.length ≤ d → LFInv b X m L (lfScan b X L) := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro _ _; exact lfInv_init b X m
  | append_singleton L i ih =>
    intro hnd hlen
    have hnd' : L.Nodup := hnd.sublist (List.sublist_append_left L [i])
    have hi : i ∉ L := by
      intro h'
      exact (List.nodup_append.1 hnd).2.2 i h' i (List.mem_singleton_self i) rfl
    have hlen' : L.length + 1 ≤ d := by simpa using hlen
    have hstep := lfInv_step hX (ih hnd' (by omega)) hi (by
      have hd : (L.length : ℝ) + 1 ≤ d := by exact_mod_cast hlen'
      have : (0 : ℝ) ≤ 8 * s * (1 / 2 : ℝ) ^ b := by positivity
      nlinarith)
    rw [lfScan_append]; exact hstep

/-- `Tr[b₀⁻¹ I (cI + v I)] = (v + c) s / b₀ = (113/120) s`. -/
theorem rtr_lfInit (s : ℕ) :
    rtr ((128 / 15 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) * lfM 1) = 113 / 120 * s := by
  have : lfM (1 : Matrix (Fin s) (Fin s) ℂ) = (113 / 1024 : ℝ) • 1 := by
    unfold lfM; rw [← add_smul]; norm_num
  rw [this, smul_mul_smul_comm, Matrix.one_mul, rtr_smul, rtr_one]
  ring

end Invariant

section Spec

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {s : ℕ}

/-- **The remaining-Gram matrix is exact**: `G_j = I - Σ_{i ≤ j} x_i x_i†` (before Eq. (H.28)). -/
theorem lfScan_G (b : ℕ) (X : Matrix ρ (Fin s) QC) (rows : List ρ) (hnd : rows.Nodup) :
    cm (lfScan b X rows).G = 1 - rowGram (cm X) rows.toFinset := by
  revert hnd
  induction rows using List.reverseRecOn with
  | nil => intro _; simp [lfScan, lfInit, rowGram, cm_one]
  | append_singleton L i ih =>
    intro hnd
    have hnd' : L.Nodup := hnd.sublist (List.sublist_append_left L [i])
    have hi : i ∉ L.toFinset := by
      intro h'
      exact (List.nodup_append.1 hnd).2.2 i (List.mem_toFinset.1 h') i
        (List.mem_singleton_self i) rfl
    rw [lfScan_append, lfStep_G, cm_sub, cm_mul, cm_conjTranspose, cm_qrow, ih hnd',
      toFinset_append_singleton, rowGram_insert _ hi]
    abel

/-- **Potential monotonicity: "this deterministic test never decreases `F_j`"**, for the executable scan
with its rounding, at every duplicate-free prefix of at most `m₀ = 16s` rows (`F₀` is the value at
the initial state with `m₀` rows to come), and the stored inverse stays positive definite. -/
theorem lfScan_potential {b : ℕ} {X : Matrix ρ (Fin s) QC} (hX : ‖cm X‖ ≤ 1) {L : List ρ}
    (hnd : L.Nodup) (hlen : L.length ≤ 16 * s)
    (hmesh : 8 * (16 * (s : ℝ)) * s * (1 / 2 : ℝ) ^ b ≤ 1 / 2048) :
    (cm (lfScan b X L).R).PosDef ∧
      lfPot ((128 / 15 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ)) 1 0 (16 * s) ≤
        lfPot (cm (lfScan b X L).R) (cm (lfScan b X L).G) (lfScan b X L).acc.length
          (16 * (s : ℝ) - L.length) := by
  have hI := lfInv_scan hX (d := 16 * s) (by exact_mod_cast hmesh) (16 * (s : ℝ)) L hnd hlen
  exact ⟨hI.pd, hI.pot⟩

/-- **Accepted-row count**: after the first `m₀ = 16s` rows the scan has accepted
`A_{m₀} ≥ (63/32 - 113/120)s > s` rows, and the Gram matrix of the accepted rows is at most
`(b₀ + α + 1/2048) I = (31/128 + 1/2048) I`. -/
theorem lfScan_spec {b : ℕ} {X : Matrix ρ (Fin s) QC} (hX : ‖cm X‖ ≤ 1) {rows : List ρ}
    (hnd : rows.Nodup) (hlen : rows.length = 16 * s)
    (hmesh : 8 * (16 * (s : ℝ)) * s * (1 / 2 : ℝ) ^ b ≤ 1 / 2048) :
    (lfScan b X rows).acc.Sublist rows ∧
      (493 / 480 : ℝ) * s ≤ (lfScan b X rows).acc.length ∧
      rowGram (cm X) (lfScan b X rows).acc.toFinset ≤
        (497 / 2048 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
  have hI := lfInv_scan hX (d := 16 * s) (by exact_mod_cast hmesh) (16 * (s : ℝ)) rows hnd
    hlen.le
  have hpd : (cm (lfScan b X rows).R).PosDef := hI.pd
  have hR0 : 0 ≤ cm (lfScan b X rows).R := (Matrix.nonneg_iff_posSemidef).2 hpd.posSemidef
  have hG0 : 0 ≤ cm (lfScan b X rows).G := by
    rw [hI.G]; exact sub_nonneg.2 (rowGram_le_one hX _)
  have hrem : 16 * (s : ℝ) - rows.length = 0 := by simp [hlen]
  have hpot := hI.pot
  rw [hrem] at hpot
  refine ⟨hI.sub, lf_count hR0 hG0 hpot, ?_⟩
  -- the Gram bound
  have hmeshL : 8 * (rows.length : ℝ) * s * (1 / 2 : ℝ) ^ b ≤ 1 / 2048 := by
    rw [hlen]; exact_mod_cast hmesh
  have herr := hI.err.trans hmeshL
  have hRi0 : 0 ≤ (cm (lfScan b X rows).R)⁻¹ :=
    (Matrix.nonneg_iff_posSemidef).2 hpd.inv.posSemidef
  have hup := (le_add_norm_smul hpd.inv.isHermitian
    (lfB_isHermitian (cm X) rows.toFinset (lfScan b X rows).acc.toFinset)).1
  have h3 : 0 ≤ lfB (cm X) rows.toFinset (lfScan b X rows).acc.toFinset +
      (1 / 2048 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) :=
    calc (0 : Matrix (Fin s) (Fin s) ℂ) ≤ (cm (lfScan b X rows).R)⁻¹ := hRi0
      _ ≤ _ := hup
      _ ≤ _ := add_le_add le_rfl (smul_one_mono herr)
  rw [← sub_nonneg]
  have e : (497 / 2048 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) -
      rowGram (cm X) (lfScan b X rows).acc.toFinset =
      (1 / 8 : ℝ) • (1 - rowGram (cm X) rows.toFinset) +
        (lfB (cm X) rows.toFinset (lfScan b X rows).acc.toFinset + (1 / 2048 : ℝ) • 1) := by
    unfold lfB; module
  rw [e]
  exact add_nonneg (smul_nonneg (by norm_num) (sub_nonneg.2 (rowGram_le_one hX _))) h3

/-- **Stored-word bound: "The same invariant implies `c Tr R ≤ m₀` after every initial sequence of inspected rows"**, so the stored words
have `O(1 + log d)` bits. -/
theorem lfScan_rtr_le {b : ℕ} {X : Matrix ρ (Fin s) QC} (hX : ‖cm X‖ ≤ 1) {L : List ρ}
    (hnd : L.Nodup) (hlen : L.length ≤ 16 * s)
    (hmesh : 8 * (16 * (s : ℝ)) * s * (1 / 2 : ℝ) ^ b ≤ 1 / 2048) :
    rtr (cm (lfScan b X L).R) ≤ 1024 * (16 * s) := by
  have hI := lfInv_scan hX (d := 16 * s) (by exact_mod_cast hmesh) (16 * (s : ℝ)) L hnd hlen
  have hR0 : 0 ≤ cm (lfScan b X L).R := (Matrix.nonneg_iff_posSemidef).2 hI.pd.posSemidef
  have hG0 : 0 ≤ cm (lfScan b X L).G := by
    rw [hI.G]; exact sub_nonneg.2 (rowGram_le_one hX _)
  have hRG : 0 ≤ rtr (cm (lfScan b X L).R * cm (lfScan b X L).G) := rtr_mul_nonneg hR0 hG0
  have hsplit : rtr (cm (lfScan b X L).R * lfM (cm (lfScan b X L).G)) =
      1 / 1024 * rtr (cm (lfScan b X L).R) +
        7 / 64 * rtr (cm (lfScan b X L).R * cm (lfScan b X L).G) := by
    rw [lfM, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, rtr_add,
      rtr_smul, rtr_smul]
  have hpot := hI.pot
  have hA : ((lfScan b X L).acc.length : ℝ) ≤ L.length := by exact_mod_cast hI.sub.length_le
  have hL : (L.length : ℝ) ≤ 16 * s := by exact_mod_cast hlen
  unfold lfPot at hpot
  rw [rtr_lfInit, hsplit] at hpot
  push_cast at hpot
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  nlinarith

end Spec

end LargeFraction

end Exec

end LinearQuerySynthesis
