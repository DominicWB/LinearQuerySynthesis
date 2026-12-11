/-
Template: `Refined/SelRange.lean` (`SelC.slot_ok`, `SelC.selProg_allIn`). Every subexpression of an
entry other than a division is bounded by `bndE Mv` (worst case the second test of Eq. (H.13),
`369 Mv²`, and the sums, `1 + 2 s Mv²`), hence by `LTb s Mv = (2 s + 400) Mv²`. The variables read
by each entry are bounded through `lfV_le`: every index an entry reads is shown directly to lie
below `oC m s + 3 m` (section `Ix`), so this unit does not use the P2 statement `lfProg_ok`. The
dividends of the two floor quotients are nonnegative by `hBP` and `D ≥ 2^{b+2c}` (`num_nonneg`), the
divisor `15 D ≥ 15`. Helpers live in the namespace `LFC.P4R`.
-/
import LinearQuerySynthesis.Consistency.LargeFractionP4Val

/-! # Appendix H.2: every entry of the scan program is in range -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Refined

namespace LFC

open SLC XC Exec Exec.OnePass Exec.LargeFraction

namespace P4R

/-! ### The indices read by the entries lie below `oC m s + 3 m` -/

section Ix

variable {m s : ℕ}

theorem SS_eq (s : ℕ) : SS s = 6 * s + 9 + 10 * (s * s) := rfl

theorem SS_pos (s : ℕ) : 0 < SS s := by rw [SS_eq]; omega

theorem stB_le {u : ℕ} (hu : u < m) : stB m s u + SS s ≤ oC m s := by
  have h := Nat.mul_le_mul_right (SS s) (show u + 1 ≤ m from hu)
  rw [Nat.add_mul, Nat.one_mul] at h
  unfold stB oC; omega

theorem stB_succ (u : ℕ) : stB m s u + SS s = stB m s (u + 1) := by unfold stB; ring

theorem nIn_le_oC : nIn m s ≤ oC m s := by unfold oC oS oG0 oR0; omega

theorem ix_yr {u l : ℕ} (hu : u < m) (hl : l < s) : yrI s u l < oC m s + 3 * m := by
  have h1 := CholC.lt_block hu hl
  have h2 := nIn_le_oC (m := m) (s := s)
  unfold yrI; unfold nIn at h2; omega

theorem ix_yi {u l : ℕ} (hu : u < m) (hl : l < s) : yiI m s u l < oC m s + 3 * m := by
  have h1 := CholC.lt_block hu hl
  have h2 := nIn_le_oC (m := m) (s := s)
  unfold yiI; unfold nIn at h2; omega

theorem rr_lt {u a j : ℕ} (ha : a < s) (hj : j < s) : rrI m s u a j < stB m s u := by
  have h := CholC.lt_block ha hj
  unfold rrI
  split_ifs with h0
  · subst h0; unfold r0rI stB oS oG0; omega
  · obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    rw [← stB_succ, Nat.add_sub_cancel]; unfold pairI oP; rw [SS_eq]; omega

theorem ri_lt {u a j : ℕ} (ha : a < s) (hj : j < s) : riI m s u a j < stB m s u := by
  have h := CholC.lt_block ha hj
  unfold riI
  split_ifs with h0
  · subst h0; unfold r0iI stB oS oG0; omega
  · obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    rw [← stB_succ, Nat.add_sub_cancel]; unfold pairI oP; rw [SS_eq]; omega

theorem gr_lt {u a j : ℕ} (ha : a < s) (hj : j < s) : grI m s u a j < stB m s u := by
  have h := CholC.lt_block ha hj
  unfold grI
  split_ifs with h0
  · subst h0; unfold g0rI stB oS; omega
  · obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    rw [← stB_succ, Nat.add_sub_cancel]; unfold gI; rw [SS_eq]; omega

theorem gi_lt {u a j : ℕ} (ha : a < s) (hj : j < s) : giI m s u a j < stB m s u := by
  have h := CholC.lt_block ha hj
  unfold giI
  split_ifs with h0
  · subst h0; unfold g0iI stB oS; omega
  · obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    rw [← stB_succ, Nat.add_sub_cancel]; unfold gI; rw [SS_eq]; omega

theorem ix_rr {u a j : ℕ} (hu : u < m) (ha : a < s) (hj : j < s) :
    rrI m s u a j < oC m s + 3 * m := by
  have := rr_lt (m := m) (u := u) ha hj; have := stB_le (s := s) hu; omega

theorem ix_ri {u a j : ℕ} (hu : u < m) (ha : a < s) (hj : j < s) :
    riI m s u a j < oC m s + 3 * m := by
  have := ri_lt (m := m) (u := u) ha hj; have := stB_le (s := s) hu; omega

theorem ix_gr {u a j : ℕ} (hu : u < m) (ha : a < s) (hj : j < s) :
    grI m s u a j < oC m s + 3 * m := by
  have := gr_lt (m := m) (u := u) ha hj; have := stB_le (s := s) hu; omega

theorem ix_gi {u a j : ℕ} (hu : u < m) (ha : a < s) (hj : j < s) :
    giI m s u a j < oC m s + 3 * m := by
  have := gi_lt (m := m) (u := u) ha hj; have := stB_le (s := s) hu; omega

theorem ix_v {u a : ℕ} (hu : u < m) (ha : a < s) : vI m s u a < oC m s + 3 * m := by
  have := stB_le (s := s) hu; rw [SS_eq] at this; unfold vI; omega

theorem ix_w {u a : ℕ} (hu : u < m) (ha : a < s) : wI m s u a < oC m s + 3 * m := by
  have := stB_le (s := s) hu; rw [SS_eq] at this; unfold wI; omega

theorem ix_pr {u a : ℕ} (hu : u < m) (ha : a < s) : prI m s u a < oC m s + 3 * m := by
  have := stB_le (s := s) hu; rw [SS_eq] at this; unfold prI; omega

theorem ix_pi {u a : ℕ} (hu : u < m) (ha : a < s) : piI m s u a < oC m s + 3 * m := by
  have := stB_le (s := s) hu; rw [SS_eq] at this; unfold piI; omega

theorem ix_l {u : ℕ} (hu : u < m) : lI m s u < oC m s + 3 * m := by
  have := stB_le (s := s) hu; rw [SS_eq] at this; unfold lI; omega

theorem ix_q {u : ℕ} (hu : u < m) : qI m s u < oC m s + 3 * m := by
  have := stB_le (s := s) hu; rw [SS_eq] at this; unfold qI; omega

theorem ix_g {u a j t : ℕ} (hu : u < m) (ha : a < s) (hj : j < s) (ht : t < 2) :
    gI m s u a j t < oC m s + 3 * m := by
  have h := CholC.lt_block ha hj
  have := stB_le (s := s) hu; rw [SS_eq] at this; unfold gI; omega

theorem ix_zr {u a : ℕ} (hu : u < m) (ha : a < s) : zrI m s u a < oC m s + 3 * m := by
  have := stB_le (s := s) hu; rw [SS_eq] at this; unfold zrI; omega

theorem ix_zi {u a : ℕ} (hu : u < m) (ha : a < s) : ziI m s u a < oC m s + 3 * m := by
  have := stB_le (s := s) hu; rw [SS_eq] at this; unfold ziI; omega

theorem ix_t {u : ℕ} (hu : u < m) : tI m s u < oC m s + 3 * m := by
  have := stB_le (s := s) hu; rw [SS_eq] at this; unfold tI oT; omega

theorem ix_x1 {u : ℕ} (hu : u < m) : x1I m s u < oC m s + 3 * m := by
  have := stB_le (s := s) hu; rw [SS_eq] at this; unfold x1I oT; omega

theorem ix_x2 {u : ℕ} (hu : u < m) : x2I m s u < oC m s + 3 * m := by
  have := stB_le (s := s) hu; rw [SS_eq] at this; unfold x2I oT; omega

theorem ix_acc {u : ℕ} (hu : u < m) : accI m s u < oC m s + 3 * m := by
  have := stB_le (s := s) hu; rw [SS_eq] at this; unfold accI oT; omega

theorem ix_sg {u : ℕ} (hu : u < m) : sgI m s u < oC m s + 3 * m := by
  have := stB_le (s := s) hu; rw [SS_eq] at this; unfold sgI oT; omega

theorem ix_d {u : ℕ} (hu : u < m) : dI m s u < oC m s + 3 * m := by
  have := stB_le (s := s) hu; rw [SS_eq] at this; unfold dI oT; omega

theorem ix_f {u : ℕ} (hu : u < m) : fI m s u < oC m s + 3 * m := by
  have := stB_le (s := s) hu; rw [SS_eq] at this; unfold fI oT; omega

theorem ix_pair {u a j t : ℕ} (hu : u < m) (ha : a < s) (hj : j < s) (ht : t < 8) :
    pairI m s u a j t < oC m s + 3 * m := by
  have h := CholC.lt_block ha hj
  have := stB_le (s := s) hu; rw [SS_eq] at this; unfold pairI oP; omega

theorem ix_c {u : ℕ} (hu : u < m) : cI m s u < oC m s + 3 * m := by unfold cI; omega

theorem ix_lt {u : ℕ} (hu : u < m) : ltI m s u < oC m s + 3 * m := by unfold ltI; omega

end Ix

/-! ### The values read by the two divisions -/

section Eval

variable {ρ : Type*} {m s c b B : ℕ} {X : Matrix ρ (Fin s) QC} {rows : List ρ} {x : ℕ → ℤ}

theorem stepV_pair {u a j t : ℕ} (ha : a < s) (hj : j < s) (ht : t < 8) :
    stepV m s c b B X rows x u (oP s + (8 * (a * s + j) + t)) = pairV m s c b B X rows x u a j t := by
  have hab := CholC.lt_block ha hj
  have hoT : oT s = 6 * s + 2 + 2 * (s * s) := rfl
  have hoP : oP s = 6 * s + 9 + 2 * (s * s) := rfl
  unfold stepV
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), Nat.add_sub_cancel_left,
    show (8 * (a * s + j) + t) / 8 = a * s + j by omega,
    show (8 * (a * s + j) + t) % 8 = t by omega,
    (CholC.div_mod_block hj).1, (CholC.div_mod_block hj).2]

theorem stepV_f {u : ℕ} : stepV m s c b B X rows x u (oT s + 6) = 15 * dU m s c b X rows x u := by
  have hoT : oT s = 6 * s + 2 + 2 * (s * s) := rfl
  unfold stepV
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]

theorem lfV_pairI {u a j t : ℕ} (hu : u < m) (ha : a < s) (hj : j < s) (ht : t < 8) :
    lfV m s c b B X rows x (pairI m s u a j t) = pairV m s c b B X rows x u a j t := by
  have hab := CholC.lt_block ha hj
  have hq : oP s + (8 * (a * s + j) + t) < SS s := by rw [SS_eq]; unfold oP; omega
  rw [show pairI m s u a j t = stB m s u + (oP s + (8 * (a * s + j) + t)) by unfold pairI; omega,
    lfV_step hu hq]
  exact stepV_pair ha hj ht

theorem lfV_fI {u : ℕ} (hu : u < m) :
    lfV m s c b B X rows x (fI m s u) = 15 * dU m s c b X rows x u := by
  rw [show fI m s u = stB m s u + (oT s + 6) by unfold fI; omega,
    lfV_step hu (by rw [SS_eq]; unfold oT; omega)]
  exact stepV_f

theorem pairV_two {u a j : ℕ} :
    pairV m s c b B X rows x u a j 2 =
      RrT s b X rows u (min a j) (max a j) * dU m s c b X rows x u -
        sgU m s c b X rows x u * pU m s b X rows x u (min a j) (max a j) +
          15 * B * dU m s c b X rows x u := by
  unfold pairV
  rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left (by norm_num)]

theorem pairV_four {u a j : ℕ} :
    pairV m s c b B X rows x u a j 4 =
      RiT s b X rows u (min a j) (max a j) * dU m s c b X rows x u -
        sgU m s c b X rows x u * qiU m s b X rows x u (min a j) (max a j) +
          15 * B * dU m s c b X rows x u := by
  unfold pairV
  rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_left (by norm_num)]

/-- **The dividends of the floor quotients are nonnegative**: with `|R̃| ≤ Rb`, `|σ̂| ≤ 7`,
`|P| ≤ Pb`, `D ≥ 2^{b+2c}` and the offset condition `Rb·2^{b+2c} + 7 Pb ≤ 15 B·2^{b+2c}`. -/
theorem num_nonneg (H : LFBounds m s c b X rows x) {u : ℕ} (hu : u < m)
    (hBP : Rb s b * 2 ^ (b + 2 * c) + 7 * Pb s c b ≤ 15 * B * 2 ^ (b + 2 * c)) {A P : ℤ}
    (hA : |A| ≤ Rb s b) (hP : |P| ≤ Pb s c b) :
    0 ≤ A * dU m s c b X rows x u - sgU m s c b X rows x u * P + 15 * (B : ℤ) * dU m s c b X rows x u := by
  have hD := H.hD u hu
  have hK : (0 : ℤ) < 2 ^ (b + 2 * c) := by positivity
  have hsg := sg_le (m := m) (s := s) (c := c) (b := b) (X := X) (rows := rows) (x := x) u
  have hPb := Pb_nonneg (s := s) (c := c) (b := b)
  have h1 : 0 ≤ 15 * (B : ℤ) - Rb s b := by
    by_contra hneg
    have : (15 * (B : ℤ) - Rb s b) * 2 ^ (b + 2 * c) < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hK
    linarith
  have h2 : (15 * (B : ℤ) - Rb s b) * 2 ^ (b + 2 * c) ≤
      (15 * (B : ℤ) - Rb s b) * dU m s c b X rows x u := mul_le_mul_of_nonneg_left hD h1
  have h3 : -(Rb s b * dU m s c b X rows x u) ≤ A * dU m s c b X rows x u := by
    have h4 : |A * dU m s c b X rows x u| ≤ Rb s b * dU m s c b X rows x u := by
      have hD0 : (0 : ℤ) < dU m s c b X rows x u := by linarith
      rw [abs_mul, abs_of_pos hD0]
      exact mul_le_mul_of_nonneg_right hA hD0.le
    linarith [neg_abs_le (A * dU m s c b X rows x u)]
  have h5 : sgU m s c b X rows x u * P ≤ 7 * Pb s c b :=
    (le_abs_self _).trans (PhaseC.abs_mul_le' hsg hP)
  linarith

end Eval

/-! ### Word bounds -/

section Word

variable {s W : ℕ}

theorem mx0 : max |(0 : ℤ)| 1 = 1 := by norm_num
theorem mx1 : max |(1 : ℤ)| 1 = 1 := by norm_num
theorem mx7 : max |(7 : ℤ)| 1 = 7 := by norm_num
theorem mx8 : max |(8 : ℤ)| 1 = 8 := by norm_num
theorem mx15 : max |(15 : ℤ)| 1 = 15 := by norm_num
theorem mx16 : max |(16 : ℤ)| 1 = 16 := by norm_num
theorem mx112 : max |(112 : ℤ)| 1 = 112 := by norm_num

theorem lt_of_400 {M z : ℤ} (hM : 1 ≤ M) (hWM : LTb s M < 2 ^ (W - 1))
    (hz : z ≤ 400 * (M * M)) : z < 2 ^ (W - 1) := by
  unfold LTb at hWM
  have : (0 : ℤ) ≤ 2 * (s : ℤ) * (M * M) := by positivity
  nlinarith

theorem sum_lt {M : ℤ} (hM : 1 ≤ M) (hWM : LTb s M < 2 ^ (W - 1)) (t : ℕ → WExp)
    (ht : ∀ l, SelC.bndE M (t l) = M * M + M * M) :
    SelC.bndE M (ChildC.sumE t s) < 2 ^ (W - 1) := by
  rw [SelC.bnd_sum2 ht]
  unfold LTb at hWM
  have h1 : (1 : ℤ) ≤ M * M := by nlinarith
  have h2 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  nlinarith

end Word

/-! ### The entries -/

section Ok

variable {ρ : Type*} {m s c b W B : ℕ} {X : Matrix ρ (Fin s) QC} {rows : List ρ} {x : ℕ → ℤ}

theorem gEnt_ok (hP : ∀ y < oC m s + 3 * m, |lfV m s c b B X rows x y| ≤ Mv s c b B)
    (hWM : LTb s (Mv s c b B) < 2 ^ (W - 1)) {u a j : ℕ} (hu : u < m) (ha : a < s) (hj : j < s)
    (t : ℕ) :
    (gEnt m s u a j t).AllIn W (lfV m s c b B X rows x) ∧
      (gEnt m s u a j t).Pre (lfV m s c b B X rows x) := by
  have hM := one_le_Mv (s := s) (c := c) (b := b) (B := B)
  have hMM : Mv s c b B ≤ Mv s c b B * Mv s c b B := by nlinarith
  unfold gEnt
  split_ifs
  · exact SelC.e_ok hM hP ⟨ix_gr hu ha hj, ⟨ix_yr hu ha, ix_yr hu hj⟩, ix_yi hu ha, ix_yi hu hj⟩
      (lt_of_400 hM hWM (by simp only [SelC.bndE]; linarith))
  · exact SelC.e_ok hM hP ⟨ix_gi hu ha hj, ⟨ix_yr hu ha, ix_yi hu hj⟩, ix_yi hu ha, ix_yr hu hj⟩
      (lt_of_400 hM hWM (by simp only [SelC.bndE]; linarith))

theorem pair_ok (H : LFBounds m s c b X rows x)
    (hP : ∀ y < oC m s + 3 * m, |lfV m s c b B X rows x y| ≤ Mv s c b B)
    (hWM : LTb s (Mv s c b B) < 2 ^ (W - 1))
    (hBP : Rb s b * 2 ^ (b + 2 * c) + 7 * Pb s c b ≤ 15 * B * 2 ^ (b + 2 * c))
    {u a j : ℕ} (hu : u < m) (ha : a < s) (hj : j < s) (t : ℕ) :
    (pairE m s B u a j t).AllIn W (lfV m s c b B X rows x) ∧
      (pairE m s B u a j t).Pre (lfV m s c b B X rows x) := by
  have hM := one_le_Mv (s := s) (c := c) (b := b) (B := B)
  have h15B := m15B (s := s) (c := c) (b := b) (B := B)
  have h32 := m32 (s := s) (c := c) (b := b) (B := B)
  have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  have hB0 : (0 : ℤ) ≤ B := Nat.cast_nonneg B
  have hf1 : 1 ≤ lfV m s c b B X rows x (fI m s u) := by
    rw [lfV_fI hu]
    have h1 := H.hD u hu
    have h2 : (1 : ℤ) ≤ 2 ^ (b + 2 * c) := one_le_pow₀ (by norm_num)
    linarith
  set M := Mv s c b B
  have hM0 : 0 ≤ M := by linarith
  have hMM : M ≤ M * M := by nlinarith
  have hT : ∀ {z : ℤ}, z ≤ 400 * (M * M) → z < 2 ^ (W - 1) := fun hz => lt_of_400 hM hWM hz
  have hA15B : max |15 * (B : ℤ)| 1 ≤ M :=
    SelC.mx_le hM (by rw [abs_of_nonneg (by positivity)]; exact h15B)
  have hAB : max |(B : ℤ)| 1 ≤ M := SelC.mx_le hM (by rw [abs_of_nonneg hB0]; linarith)
  have hAB2 : max |(B : ℤ) + 2 * s| 1 ≤ M :=
    SelC.mx_le hM (by rw [abs_of_nonneg (by positivity)]; linarith)
  have hmin : min a j < s := lt_of_le_of_lt (min_le_left _ _) ha
  have hmax : max a j < s := max_lt ha hj
  have hdiv : ∀ {y : ℕ}, y < oC m s + 3 * m →
      InRange W (lfV m s c b B X rows x y / lfV m s c b B X rows x (fI m s u)) :=
    fun hy => ChildC.inR ((Int.abs_ediv_le_abs _ _).trans (hP _ hy)) (hT (by linarith))
  unfold pairE
  by_cases g0 : t = 0
  · rw [ite_eq_left g0]
    exact SelC.e_ok hM hP ⟨⟨ix_v hu hmin, ix_v hu hmax⟩, ix_w hu hmin, ix_w hu hmax⟩
      (hT (by simp only [SelC.bndE]; linarith))
  rw [ite_eq_right g0]
  by_cases g1 : t = 1
  · rw [ite_eq_left g1]
    exact SelC.e_ok hM hP ⟨⟨ix_w hu hmin, ix_v hu hmax⟩, ix_v hu hmin, ix_w hu hmax⟩
      (hT (by simp only [SelC.bndE]; linarith))
  rw [ite_eq_right g1]
  have h15M : max |15 * (B : ℤ)| 1 * M ≤ M * M := mul_le_mul_of_nonneg_right hA15B hM0
  by_cases g2 : t = 2
  · rw [ite_eq_left g2]
    exact SelC.e_ok hM hP
      ⟨⟨⟨ix_rr hu hmin hmax, ix_d hu⟩, ix_sg hu, ix_pair hu ha hj (by norm_num)⟩, trivial, ix_d hu⟩
      (hT (by simp only [SelC.bndE]; linarith))
  rw [ite_eq_right g2]
  by_cases g3 : t = 3
  · rw [ite_eq_left g3]
    refine ⟨hdiv (ix_pair hu ha hj (by norm_num)), ?_, hf1⟩
    rw [lfV_pairI hu ha hj (by norm_num), pairV_two]
    exact num_nonneg H hu hBP (R_le H hu.le _ _).1 (pq_le H hu _ _).1
  rw [ite_eq_right g3]
  by_cases g4 : t = 4
  · rw [ite_eq_left g4]
    exact SelC.e_ok hM hP
      ⟨⟨⟨ix_ri hu hmin hmax, ix_d hu⟩, ix_sg hu, ix_pair hu ha hj (by norm_num)⟩, trivial, ix_d hu⟩
      (hT (by simp only [SelC.bndE]; linarith))
  rw [ite_eq_right g4]
  by_cases g5 : t = 5
  · rw [ite_eq_left g5]
    refine ⟨hdiv (ix_pair hu ha hj (by norm_num)), ?_, hf1⟩
    rw [lfV_pairI hu ha hj (by norm_num), pairV_four]
    exact num_nonneg H hu hBP (R_le H hu.le _ _).2 (pq_le H hu _ _).2
  rw [ite_eq_right g5]
  by_cases g6 : t = 6
  · rw [ite_eq_left g6]
    split_ifs
    · exact SelC.e_ok hM hP ⟨trivial, ix_pair hu ha hj (by norm_num), trivial⟩
        (hT (by simp only [SelC.bndE, mx15]; linarith))
    · exact SelC.e_ok hM hP ⟨trivial, ix_pair hu ha hj (by norm_num), trivial⟩
        (hT (by simp only [SelC.bndE, mx15]; linarith))
  rw [ite_eq_right g6]
  split_ifs
  · exact SelC.e_ok hM hP ⟨trivial, ix_pair hu ha hj (by norm_num), trivial⟩
      (hT (by simp only [SelC.bndE, mx15]; linarith))
  · exact SelC.e_ok hM hP ⟨trivial, trivial, ix_pair hu ha hj (by norm_num)⟩
      (hT (by simp only [SelC.bndE, mx15]; linarith))
  · exact SelC.e_ok hM hP trivial (hT (by simp only [SelC.bndE, mx0]; linarith))

theorem slot_ok (H : LFBounds m s c b X rows x)
    (hP : ∀ y < oC m s + 3 * m, |lfV m s c b B X rows x y| ≤ Mv s c b B)
    (hWM : LTb s (Mv s c b B) < 2 ^ (W - 1))
    (hBP : Rb s b * 2 ^ (b + 2 * c) + 7 * Pb s c b ≤ 15 * B * 2 ^ (b + 2 * c))
    {u q : ℕ} (hu : u < m) (hq : q < SS s) :
    (slotE m s c b W B u q).AllIn W (lfV m s c b B X rows x) ∧
      (slotE m s c b W B u q).Pre (lfV m s c b B X rows x) := by
  have hM := one_le_Mv (s := s) (c := c) (b := b) (B := B)
  have h120 := m120 (s := s) (c := c) (b := b) (B := B)
  have h135 := m135 (s := s) (c := c) (b := b) (B := B)
  have hGb := mGb (s := s) (c := c) (b := b) (B := B)
  unfold K1 at h120 h135
  unfold Gb at hGb
  set M := Mv s c b B
  have hM0 : 0 ≤ M := by linarith
  have hMM : M ≤ M * M := by nlinarith
  have hT : ∀ {z : ℤ}, z ≤ 400 * (M * M) → z < 2 ^ (W - 1) := fun hz => lt_of_400 hM hWM hz
  have hS : ∀ (t : ℕ → WExp), (∀ l, SelC.bndE M (t l) = M * M + M * M) →
      SelC.bndE M (ChildC.sumE t s) < 2 ^ (W - 1) := fun t ht => sum_lt hM hWM t ht
  have hA120 : max |(120 * 2 ^ (b + 2 * c) : ℤ)| 1 ≤ M :=
    SelC.mx_le hM (by rw [abs_of_pos (by positivity)]; exact h120)
  have hA135 : max |(135 * 2 ^ (b + 2 * c) : ℤ)| 1 ≤ M :=
    SelC.mx_le hM (by rw [abs_of_pos (by positivity)]; exact h135)
  have hAG : max |(2 ^ (2 * c) : ℤ)| 1 ≤ M :=
    SelC.mx_le hM (by rw [abs_of_pos (by positivity)]; exact hGb)
  have hA1 : (1 : ℤ) ≤ max |(120 * 2 ^ (b + 2 * c) : ℤ)| 1 := le_max_right _ _
  have hoT : oT s = 6 * s + 2 + 2 * (s * s) := rfl
  have hoP : oP s = 6 * s + 9 + 2 * (s * s) := rfl
  have hSS := SS_eq s
  unfold slotE
  by_cases h1 : q < s
  · rw [ite_eq_left h1]
    exact SelC.e_ok hM hP (ChildC.varsLt_sumE s fun l hl =>
      ⟨⟨ix_rr hu h1 hl, ix_yr hu hl⟩, ix_ri hu h1 hl, ix_yi hu hl⟩) (hS _ fun _ => rfl)
  rw [ite_eq_right h1]
  by_cases h2 : q < 2 * s
  · rw [ite_eq_left h2]
    exact SelC.e_ok hM hP (ChildC.varsLt_sumE s fun l hl =>
      ⟨⟨ix_ri hu (by omega) hl, ix_yr hu hl⟩, ix_rr hu (by omega) hl, ix_yi hu hl⟩)
      (hS _ fun _ => rfl)
  rw [ite_eq_right h2]
  by_cases h3 : q < 3 * s
  · rw [ite_eq_left h3]
    exact SelC.e_ok hM hP (ChildC.varsLt_sumE s fun l hl =>
      ⟨⟨ix_yr hu hl, ix_rr hu hl (by omega)⟩, ix_yi hu hl, ix_ri hu hl (by omega)⟩)
      (hS _ fun _ => rfl)
  rw [ite_eq_right h3]
  by_cases h4 : q < 4 * s
  · rw [ite_eq_left h4]
    exact SelC.e_ok hM hP (ChildC.varsLt_sumE s fun l hl =>
      ⟨⟨ix_yr hu hl, ix_ri hu hl (by omega)⟩, ix_yi hu hl, ix_rr hu hl (by omega)⟩)
      (hS _ fun _ => rfl)
  rw [ite_eq_right h4]
  by_cases h5 : q = 4 * s
  · rw [ite_eq_left h5]
    exact SelC.e_ok hM hP (ChildC.varsLt_sumE s fun l hl =>
      ⟨⟨ix_pr hu hl, ix_yr hu hl⟩, ix_pi hu hl, ix_yi hu hl⟩) (hS _ fun _ => rfl)
  rw [ite_eq_right h5]
  by_cases h6 : q = 4 * s + 1
  · rw [ite_eq_left h6]
    exact SelC.e_ok hM hP (ChildC.varsLt_sumE s fun l hl =>
      ⟨⟨ix_pr hu hl, ix_v hu hl⟩, ix_pi hu hl, ix_w hu hl⟩) (hS _ fun _ => rfl)
  rw [ite_eq_right h6]
  by_cases h7 : q < 4 * s + 2 + 2 * (s * s)
  · rw [ite_eq_left h7]
    have hr : (q - (4 * s + 2)) / 2 < s * s := by omega
    have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hr)
    exact gEnt_ok hP hWM hu (Nat.div_lt_of_lt_mul hr) (Nat.mod_lt _ hs) _
  rw [ite_eq_right h7]
  by_cases h8 : q < 5 * s + 2 + 2 * (s * s)
  · rw [ite_eq_left h8]
    exact SelC.e_ok hM hP (ChildC.varsLt_sumE s fun l hl =>
      ⟨⟨ix_g hu (by omega) hl (by norm_num), ix_v hu hl⟩, ix_g hu (by omega) hl (by norm_num),
        ix_w hu hl⟩) (hS _ fun _ => rfl)
  rw [ite_eq_right h8]
  by_cases h9 : q < oT s
  · rw [ite_eq_left h9]
    exact SelC.e_ok hM hP (ChildC.varsLt_sumE s fun l hl =>
      ⟨⟨ix_g hu (by omega) hl (by norm_num), ix_w hu hl⟩, ix_g hu (by omega) hl (by norm_num),
        ix_v hu hl⟩) (hS _ fun _ => rfl)
  rw [ite_eq_right h9]
  by_cases h10 : q = oT s
  · rw [ite_eq_left h10]
    exact SelC.e_ok hM hP (ChildC.varsLt_sumE s fun l hl =>
      ⟨⟨ix_pr hu hl, ix_zr hu hl⟩, ix_pi hu hl, ix_zi hu hl⟩) (hS _ fun _ => rfl)
  rw [ite_eq_right h10]
  by_cases h11 : q = oT s + 1
  · rw [ite_eq_left h11]
    exact SelC.e_ok hM hP ⟨⟨trivial, trivial, ix_l hu⟩, trivial⟩
      (hT (by simp only [SelC.bndE, mx8, mx1]; linarith))
  rw [ite_eq_right h11]
  by_cases h12 : q = oT s + 2
  · rw [ite_eq_left h12]
    refine SelC.e_ok hM hP
      ⟨⟨⟨trivial, trivial, ix_l hu⟩, trivial, trivial, ix_l hu⟩, ⟨trivial, ix_q hu⟩, trivial,
        ix_t hu⟩ (hT ?_)
    simp only [SelC.bndE, mx16, mx7, mx112]
    have e1 : (max |(120 * 2 ^ (b + 2 * c) : ℤ)| 1 + M) * (max |(120 * 2 ^ (b + 2 * c) : ℤ)| 1 + 7 * M) ≤
        (2 * M) * (8 * M) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have e2 : max |(2 ^ (2 * c) : ℤ)| 1 * M ≤ M * M := mul_le_mul_of_nonneg_right hAG hM0
    nlinarith
  rw [ite_eq_right h12]
  by_cases h13 : q = oT s + 3
  · rw [ite_eq_left h13]
    exact SelC.e_ok hM hP ⟨⟨trivial, ix_x1 hu⟩, trivial, ix_x2 hu⟩
      (hT (by simp only [SelC.bndE, mx1]; nlinarith))
  rw [ite_eq_right h13]
  by_cases h14 : q = oT s + 4
  · rw [ite_eq_left h14]
    exact SelC.e_ok hM hP ⟨trivial, trivial, ix_acc hu⟩
      (hT (by simp only [SelC.bndE, mx1, mx8]; linarith))
  rw [ite_eq_right h14]
  by_cases h15 : q = oT s + 5
  · rw [ite_eq_left h15]
    exact SelC.e_ok hM hP ⟨trivial, ix_sg hu, ix_l hu⟩ (hT (by simp only [SelC.bndE]; linarith))
  rw [ite_eq_right h15]
  by_cases h16 : q = oT s + 6
  · rw [ite_eq_left h16]
    exact SelC.e_ok hM hP ⟨trivial, ix_d hu⟩ (hT (by simp only [SelC.bndE, mx15]; linarith))
  rw [ite_eq_right h16]
  have hr : (q - oP s) / 8 < s * s := by omega
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hr)
  exact pair_ok H hP hWM hBP hu (Nat.div_lt_of_lt_mul hr) (Nat.mod_lt _ hs) _

theorem cnt_ok (hP : ∀ y < oC m s + 3 * m, |lfV m s c b B X rows x y| ≤ Mv s c b B)
    (hWM : LTb s (Mv s c b B) < 2 ^ (W - 1)) {u : ℕ} (hu : u < m) (t : ℕ) :
    (cntE m s W u t).AllIn W (lfV m s c b B X rows x) ∧
      (cntE m s W u t).Pre (lfV m s c b B X rows x) := by
  have hM := one_le_Mv (s := s) (c := c) (b := b) (B := B)
  have h32 := m32 (s := s) (c := c) (b := b) (B := B)
  have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  set M := Mv s c b B
  have hM0 : 0 ≤ M := by linarith
  have hMM : M ≤ M * M := by nlinarith
  have hT : ∀ {z : ℤ}, z ≤ 400 * (M * M) → z < 2 ^ (W - 1) := fun hz => lt_of_400 hM hWM hz
  have hAs : max |(s : ℤ)| 1 ≤ M := SelC.mx_le hM (by rw [abs_of_nonneg hs0]; linarith)
  unfold cntE
  split_ifs
  · exact SelC.e_ok hM hP trivial (hT (by simp only [SelC.bndE, mx0]; linarith))
  · exact SelC.e_ok hM hP ⟨ix_c (u := u - 1) (by omega), ix_acc (u := u - 1) (by omega)⟩
      (hT (by simp only [SelC.bndE]; linarith))
  · exact SelC.e_ok hM hP ⟨trivial, ix_c hu, trivial⟩
      (hT (by simp only [SelC.bndE, mx0]; linarith))
  · exact SelC.e_ok hM hP ⟨ix_acc hu, ix_lt hu⟩ (hT (by simp only [SelC.bndE]; linarith))

theorem r0_ok (hP : ∀ y < oC m s + 3 * m, |lfV m s c b B X rows x y| ≤ Mv s c b B)
    (hWM : LTb s (Mv s c b B) < 2 ^ (W - 1)) (p : ℕ) :
    (r0Ent s b p).AllIn W (lfV m s c b B X rows x) ∧ (r0Ent s b p).Pre (lfV m s c b B X rows x) := by
  have hM := one_le_Mv (s := s) (c := c) (b := b) (B := B)
  have h128 := m128 (s := s) (c := c) (b := b) (B := B)
  set M := Mv s c b B
  have hMM : M ≤ M * M := by nlinarith
  have hT : ∀ {z : ℤ}, z ≤ 400 * (M * M) → z < 2 ^ (W - 1) := fun hz => lt_of_400 hM hWM hz
  have hA : max |(128 * 2 ^ b : ℤ)| 1 ≤ M :=
    SelC.mx_le hM (by rw [abs_of_pos (by positivity)]; exact h128)
  unfold r0Ent
  split_ifs
  · exact SelC.e_ok hM hP trivial (hT (by simp only [SelC.bndE]; linarith))
  · exact SelC.e_ok hM hP trivial (hT (by simp only [SelC.bndE, mx0]; linarith))
  · exact SelC.e_ok hM hP trivial (hT (by simp only [SelC.bndE, mx0]; linarith))

theorem g0_ok (hP : ∀ y < oC m s + 3 * m, |lfV m s c b B X rows x y| ≤ Mv s c b B)
    (hWM : LTb s (Mv s c b B) < 2 ^ (W - 1)) (p : ℕ) :
    (g0Ent s c p).AllIn W (lfV m s c b B X rows x) ∧ (g0Ent s c p).Pre (lfV m s c b B X rows x) := by
  have hM := one_le_Mv (s := s) (c := c) (b := b) (B := B)
  have hGb := mGb (s := s) (c := c) (b := b) (B := B)
  unfold Gb at hGb
  set M := Mv s c b B
  have hMM : M ≤ M * M := by nlinarith
  have hT : ∀ {z : ℤ}, z ≤ 400 * (M * M) → z < 2 ^ (W - 1) := fun hz => lt_of_400 hM hWM hz
  have hA : max |(2 ^ (2 * c) : ℤ)| 1 ≤ M :=
    SelC.mx_le hM (by rw [abs_of_pos (by positivity)]; exact hGb)
  unfold g0Ent
  split_ifs
  · exact SelC.e_ok hM hP trivial (hT (by simp only [SelC.bndE]; linarith))
  · exact SelC.e_ok hM hP trivial (hT (by simp only [SelC.bndE, mx0]; linarith))
  · exact SelC.e_ok hM hP trivial (hT (by simp only [SelC.bndE, mx0]; linarith))

end Ok

end P4R

/-!  ### The interface statement -/

section P4

variable {ρ : Type*} {m s c b W B : ℕ} {X : Matrix ρ (Fin s) QC} {rows : List ρ} {x : ℕ → ℤ}

/-- **Every entry is in range and every division is defined.** `hBP`: the offset `B` makes the
dividends of the floor quotients nonnegative (`15 B D ≥ Rb D + 7 Pb`, using `D ≥ 2^{b+2c}`);
`hWM`: the word holds `(2s + 400) Mv²`. Both are discharged for `offB`, `lfW` in the H.2
instance. -/
theorem lfProg_allIn (H : LFBounds m s c b X rows x) (hm : m ≤ 16 * s)
    (hBP : Rb s b * 2 ^ (b + 2 * c) + 7 * Pb s c b ≤ 15 * B * 2 ^ (b + 2 * c))
    (hWM : LTb s (Mv s c b B) < 2 ^ (W - 1)) :
    ∀ y ∈ lfProg m s c b W B, y.AllIn W (lfV m s c b B X rows x) ∧
      y.Pre (lfV m s c b B X rows x) := by
  have hP : ∀ y < oC m s + 3 * m, |lfV m s c b B X rows x y| ≤ Mv s c b B :=
    fun y hy => lfV_le H hm hy
  intro y hy
  simp only [lfProg, List.mem_append] at hy
  rcases hy with hy | hy | hy | hy
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
    exact P4R.r0_ok hP hWM _
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
    exact P4R.g0_ok hP hWM _
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
    have hp := p.2
    exact P4R.slot_ok H hP hWM hBP
      (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (SS s) m]; exact hp)) (Nat.mod_lt _ (P4R.SS_pos s))
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
    have hp := p.2
    exact P4R.cnt_ok hP hWM (show (p : ℕ) / 3 < m by omega) _

end P4

end LFC

end Refined

end LinearQuerySynthesis
