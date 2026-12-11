/-
Template: `Refined/SelRange.lean` (`SelC.selV_le`): the same bound chain (inputs, `R r†`, `r R`,
`l`, `q`, pairs, numerators, quotients) plus the H.2 additions `G_{j+1}`, `z = G_{j+1} R̃ r†`,
`t̃ = Re p̃ z` and the two tests of Eq. (H.13). The bounds on `R̃ r†`, `r R̃`, `l̃`, `q̃` and the pairs
are proved once for arbitrary numerator functions (section `Abs`) and instantiated at the scan.
Helpers live in the namespace `LFC.P4R`.
-/
import LinearQuerySynthesis.Consistency.LargeFractionBounds
import LinearQuerySynthesis.Consistency.LargeFractionKill

/-! # Appendix H.2: every value of the scan program is in range -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Refined

namespace LFC

open SLC XC Exec Exec.OnePass Exec.LargeFraction

namespace P4R

/-! ### The summands of `Mv` -/

section BoundFacts

variable {s c b B : ℕ}

theorem Rb_nonneg : 0 ≤ Rb s b := by unfold Rb; positivity
theorem Yb_nonneg : 0 ≤ Yb c := by unfold Yb; positivity
theorem Gb_nonneg : 0 ≤ Gb c := by unfold Gb; positivity
theorem K1_pos : 0 < K1 c b := by unfold K1; positivity
theorem Vb_nonneg : 0 ≤ Vb s c b := by
  unfold Vb; have := Rb_nonneg (s := s) (b := b); have := Yb_nonneg (c := c); positivity
theorem Lb_nonneg : 0 ≤ Lb s c b := by
  unfold Lb; have := Vb_nonneg (s := s) (c := c) (b := b); have := Yb_nonneg (c := c); positivity
theorem Qb_nonneg : 0 ≤ Qb s c b := by
  unfold Qb; have := Vb_nonneg (s := s) (c := c) (b := b); positivity
theorem Zb_nonneg : 0 ≤ Zb s c b := by
  unfold Zb; have := Vb_nonneg (s := s) (c := c) (b := b); have := Gb_nonneg (c := c); positivity
theorem Tq_nonneg : 0 ≤ Tq s c b := by
  unfold Tq; have := Vb_nonneg (s := s) (c := c) (b := b)
  have := Zb_nonneg (s := s) (c := c) (b := b); positivity
theorem Pb_nonneg : 0 ≤ Pb s c b := by
  unfold Pb; have := Vb_nonneg (s := s) (c := c) (b := b); positivity
theorem X1b_nonneg : 0 ≤ X1b s c b := by
  unfold X1b; have := K1_pos (c := c) (b := b); have := Lb_nonneg (s := s) (c := c) (b := b)
  positivity
theorem X2b_nonneg : 0 ≤ X2b s c b := by
  unfold X2b; have := K1_pos (c := c) (b := b); have := Lb_nonneg (s := s) (c := c) (b := b)
  have := Gb_nonneg (c := c); have := Qb_nonneg (s := s) (c := c) (b := b)
  have := Tq_nonneg (s := s) (c := c) (b := b); positivity
theorem Db_nonneg : 0 ≤ Db s c b := by
  unfold Db; have := K1_pos (c := c) (b := b); have := Lb_nonneg (s := s) (c := c) (b := b)
  positivity
theorem numb_nonneg : 0 ≤ numb s c b B := by
  unfold numb; have := Rb_nonneg (s := s) (b := b); have := Db_nonneg (s := s) (c := c) (b := b)
  have := Pb_nonneg (s := s) (c := c) (b := b); positivity

/-- Each summand of `Mv` is at most `Mv`. -/
theorem le_Mv :
    Yb c ≤ Mv s c b B ∧ Gb c ≤ Mv s c b B ∧ 128 * 2 ^ b ≤ Mv s c b B ∧ Rb s b ≤ Mv s c b B ∧
    Vb s c b ≤ Mv s c b B ∧ Lb s c b ≤ Mv s c b B ∧ Qb s c b ≤ Mv s c b B ∧
    Zb s c b ≤ Mv s c b B ∧ Tq s c b ≤ Mv s c b B ∧ Pb s c b ≤ Mv s c b B ∧
    X1b s c b ≤ Mv s c b B ∧ X2b s c b ≤ Mv s c b B ∧ 15 * Db s c b ≤ Mv s c b B ∧
    numb s c b B ≤ Mv s c b B ∧ 15 * (B : ℤ) ≤ Mv s c b B ∧ 120 * K1 c b ≤ Mv s c b B ∧
    135 * K1 c b ≤ Mv s c b B ∧ 32 * ((s : ℤ) + 1) ≤ Mv s c b B ∧
    2 ^ (b + 8) ≤ Mv s c b B := by
  have h1 := Yb_nonneg (c := c)
  have h2 := Gb_nonneg (c := c)
  have h3 : (0 : ℤ) ≤ 128 * 2 ^ b := by positivity
  have h4 := Rb_nonneg (s := s) (b := b)
  have h5 := Vb_nonneg (s := s) (c := c) (b := b)
  have h6 := Lb_nonneg (s := s) (c := c) (b := b)
  have h7 := Qb_nonneg (s := s) (c := c) (b := b)
  have h8 := Zb_nonneg (s := s) (c := c) (b := b)
  have h9 := Tq_nonneg (s := s) (c := c) (b := b)
  have h10 := Pb_nonneg (s := s) (c := c) (b := b)
  have h11 := X1b_nonneg (s := s) (c := c) (b := b)
  have h12 := X2b_nonneg (s := s) (c := c) (b := b)
  have h13 := Db_nonneg (s := s) (c := c) (b := b)
  have h14 := numb_nonneg (s := s) (c := c) (b := b) (B := B)
  have h15 : (0 : ℤ) ≤ 15 * (B : ℤ) := by positivity
  have h16 := K1_pos (c := c) (b := b)
  have h18 : (0 : ℤ) ≤ 32 * ((s : ℤ) + 1) := by positivity
  have h19 : (0 : ℤ) ≤ 2 ^ (b + 8) := by positivity
  unfold Mv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem mYb : Yb c ≤ Mv s c b B := le_Mv.1
theorem mGb : Gb c ≤ Mv s c b B := le_Mv.2.1
theorem m128 : 128 * 2 ^ b ≤ Mv s c b B := le_Mv.2.2.1
theorem mRb : Rb s b ≤ Mv s c b B := le_Mv.2.2.2.1
theorem mVb : Vb s c b ≤ Mv s c b B := le_Mv.2.2.2.2.1
theorem mLb : Lb s c b ≤ Mv s c b B := le_Mv.2.2.2.2.2.1
theorem mQb : Qb s c b ≤ Mv s c b B := le_Mv.2.2.2.2.2.2.1
theorem mZb : Zb s c b ≤ Mv s c b B := le_Mv.2.2.2.2.2.2.2.1
theorem mTq : Tq s c b ≤ Mv s c b B := le_Mv.2.2.2.2.2.2.2.2.1
theorem mPb : Pb s c b ≤ Mv s c b B := le_Mv.2.2.2.2.2.2.2.2.2.1
theorem mX1 : X1b s c b ≤ Mv s c b B := le_Mv.2.2.2.2.2.2.2.2.2.2.1
theorem mX2 : X2b s c b ≤ Mv s c b B := le_Mv.2.2.2.2.2.2.2.2.2.2.2.1
theorem mDb : 15 * Db s c b ≤ Mv s c b B := le_Mv.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem mnumb : numb s c b B ≤ Mv s c b B := le_Mv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem m15B : 15 * (B : ℤ) ≤ Mv s c b B := le_Mv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem m120 : 120 * K1 c b ≤ Mv s c b B := le_Mv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem m135 : 135 * K1 c b ≤ Mv s c b B := le_Mv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem m32 : 32 * ((s : ℤ) + 1) ≤ Mv s c b B := le_Mv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem m2b8 : 2 ^ (b + 8) ≤ Mv s c b B := le_Mv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem one_le_Mv : 1 ≤ Mv s c b B := by
  have := m32 (s := s) (c := c) (b := b) (B := B)
  have hs : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  linarith

end BoundFacts

/-! ### Bounds for arbitrary numerator functions -/

section Abs

variable {s c b : ℕ} {Rr Ri : ℕ → ℕ → ℤ} {Yr Yi : ℕ → ℤ}

theorem v_abs (hR : ∀ a j, |Rr a j| ≤ Rb s b ∧ |Ri a j| ≤ Rb s b)
    (hY : ∀ j < s, |Yr j| ≤ Yb c ∧ |Yi j| ≤ Yb c) (a : ℕ) :
    |SelC.vrN s Rr Ri Yr Yi a| ≤ Vb s c b ∧ |SelC.viN s Rr Ri Yr Yi a| ≤ Vb s c b ∧
      |SelC.prN s Rr Ri Yr Yi a| ≤ Vb s c b ∧ |SelC.piN s Rr Ri Yr Yi a| ≤ Vb s c b :=
  ⟨SelC.abs_sum_le_card fun j hj => SelC.abs_pp_le (hR a j).1 (hY j hj).1 (hR a j).2 (hY j hj).2,
    SelC.abs_sum_le_card fun j hj => SelC.abs_pm_le (hR a j).2 (hY j hj).1 (hR a j).1 (hY j hj).2,
    SelC.abs_sum_le_card fun j hj => (SelC.abs_pm_le (hY j hj).1 (hR j a).1 (hY j hj).2
      (hR j a).2).trans (le_of_eq (by ring)),
    SelC.abs_sum_le_card fun j hj => (SelC.abs_pp_le (hY j hj).1 (hR j a).2 (hY j hj).2
      (hR j a).1).trans (le_of_eq (by ring))⟩

theorem lq_abs (hR : ∀ a j, |Rr a j| ≤ Rb s b ∧ |Ri a j| ≤ Rb s b)
    (hY : ∀ j < s, |Yr j| ≤ Yb c ∧ |Yi j| ≤ Yb c) :
    |SelC.lN s Rr Ri Yr Yi| ≤ Lb s c b ∧ |SelC.qN s Rr Ri Yr Yi| ≤ Qb s c b := by
  have hv := v_abs hR hY
  exact ⟨SelC.abs_sum_le_card fun a ha =>
      SelC.abs_pp_le (hv a).2.2.1 (hY a ha).1 (hv a).2.2.2 (hY a ha).2,
    SelC.abs_sum_le_card fun a _ => SelC.abs_pm_le (hv a).2.2.1 (hv a).1 (hv a).2.2.2 (hv a).2.1⟩

theorem pq_abs (hR : ∀ a j, |Rr a j| ≤ Rb s b ∧ |Ri a j| ≤ Rb s b)
    (hY : ∀ j < s, |Yr j| ≤ Yb c ∧ |Yi j| ≤ Yb c) (lo hi : ℕ) :
    |SelC.pN s Rr Ri Yr Yi lo hi| ≤ Pb s c b ∧ |SelC.qiN s Rr Ri Yr Yi lo hi| ≤ Pb s c b := by
  have hv := v_abs hR hY
  exact ⟨SelC.abs_pp_le (hv lo).1 (hv hi).1 (hv lo).2.1 (hv hi).2.1,
    SelC.abs_pm_le (hv lo).2.1 (hv hi).1 (hv lo).1 (hv hi).2.1⟩

end Abs

/-- A bound on both branches bounds the `if`. -/
theorem abs_ite_le {p : Prop} [Decidable p] {x y M : ℤ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |(if p then x else y)| ≤ M := by
  by_cases h : p
  · rw [ite_eq_left h]; exact hx
  · rw [ite_eq_right h]; exact hy

/-! ### The values of the scan program -/

section Val

variable {ρ : Type*} {m s c b B : ℕ} {X : Matrix ρ (Fin s) QC} {rows : List ρ} {x : ℕ → ℤ}

theorem R_le (H : LFBounds m s c b X rows x) {u : ℕ} (hu : u ≤ m) (a j : ℕ) :
    |RrT s b X rows u a j| ≤ Rb s b ∧ |RiT s b X rows u a j| ≤ Rb s b := by
  by_cases h : a < s ∧ j < s
  · exact H.hR u hu a j h.1 h.2
  · have h0 := Rb_nonneg (s := s) (b := b)
    unfold RrT RiT
    rw [dite_eq_right h, dite_eq_right h, abs_zero]
    exact ⟨h0, h0⟩

theorem G_le (H : LFBounds m s c b X rows x) {u : ℕ} (hu : u ≤ m) (a j : ℕ) :
    |GrT s c b X rows u a j| ≤ Gb c ∧ |GiT s c b X rows u a j| ≤ Gb c := by
  by_cases h : a < s ∧ j < s
  · exact H.hG u hu a j h.1 h.2
  · have h0 := Gb_nonneg (c := c)
    unfold GrT GiT
    rw [dite_eq_right h, dite_eq_right h, abs_zero]
    exact ⟨h0, h0⟩

theorem v_le (H : LFBounds m s c b X rows x) {u : ℕ} (hu : u < m) (a : ℕ) :
    |vN m s b X rows x u a| ≤ Vb s c b ∧ |wN m s b X rows x u a| ≤ Vb s c b ∧
      |prU m s b X rows x u a| ≤ Vb s c b ∧ |piU m s b X rows x u a| ≤ Vb s c b :=
  v_abs (R_le H hu.le) (H.hY u hu) a

theorem lq_le (H : LFBounds m s c b X rows x) {u : ℕ} (hu : u < m) :
    |lU m s b X rows x u| ≤ Lb s c b ∧ |qU m s b X rows x u| ≤ Qb s c b :=
  lq_abs (R_le H hu.le) (H.hY u hu)

theorem pq_le (H : LFBounds m s c b X rows x) {u : ℕ} (hu : u < m) (lo hi : ℕ) :
    |pU m s b X rows x u lo hi| ≤ Pb s c b ∧ |qiU m s b X rows x u lo hi| ≤ Pb s c b :=
  pq_abs (R_le H hu.le) (H.hY u hu) lo hi

theorem z_le (H : LFBounds m s c b X rows x) {u : ℕ} (hu : u < m) (a : ℕ) :
    |zrU m s c b X rows x u a| ≤ Zb s c b ∧ |ziU m s c b X rows x u a| ≤ Zb s c b := by
  have hG := G_le H (show u + 1 ≤ m by omega)
  have hv := v_le H hu
  exact ⟨SelC.abs_sum_le_card fun j _ => SelC.abs_pm_le (hG a j).1 (hv j).1 (hG a j).2 (hv j).2.1,
    SelC.abs_sum_le_card fun j _ => SelC.abs_pp_le (hG a j).1 (hv j).2.1 (hG a j).2 (hv j).1⟩

theorem t_le (H : LFBounds m s c b X rows x) {u : ℕ} (hu : u < m) :
    |tU m s c b X rows x u| ≤ Tq s c b := by
  have hz := z_le H hu
  have hv := v_le H hu
  exact SelC.abs_sum_le_card fun a _ => SelC.abs_pm_le (hv a).2.2.1 (hz a).1 (hv a).2.2.2 (hz a).2

theorem accT_01 (u : ℕ) :
    accT m s c b X rows x u = 0 ∨ accT m s c b X rows x u = 1 := by
  unfold accT; split_ifs <;> simp

theorem acc_le (u : ℕ) : |accT m s c b X rows x u| ≤ 1 := by
  rcases accT_01 (m := m) (s := s) (c := c) (b := b) (X := X) (rows := rows) (x := x) u with h | h <;>
    rw [h] <;> norm_num

theorem sg_le (u : ℕ) : |sgU m s c b X rows x u| ≤ 7 := by
  unfold sgU
  rcases accT_01 (m := m) (s := s) (c := c) (b := b) (X := X) (rows := rows) (x := x) u with h | h <;>
    rw [h] <;> norm_num

theorem x1_le (H : LFBounds m s c b X rows x) {u : ℕ} (hu : u < m) :
    |x1U m s c b X rows x u| ≤ X1b s c b := by
  have hl := abs_le.1 (lq_le H hu).1
  have hK : (0 : ℤ) < 2 ^ (b + 2 * c) := by positivity
  unfold x1U X1b K1
  rw [abs_le]
  constructor <;> linarith [hl.1, hl.2]

theorem x2_le (H : LFBounds m s c b X rows x) {u : ℕ} (hu : u < m) :
    |x2U m s c b X rows x u| ≤ X2b s c b := by
  obtain ⟨hl, hq⟩ := lq_le H hu
  have ht := t_le H hu
  have hL := Lb_nonneg (s := s) (c := c) (b := b)
  have hK0 : (0 : ℤ) < 2 ^ (b + 2 * c) := by positivity
  have hG0 : (0 : ℤ) < 2 ^ (2 * c) := by positivity
  unfold x2U X2b K1 Gb
  set K : ℤ := 2 ^ (b + 2 * c) with hKd
  set l := lU m s b X rows x u
  set q := qU m s b X rows x u
  set t := tU m s c b X rows x u
  have hl' := abs_le.1 hl
  have hP : |120 * K + l| ≤ 120 * K + Lb s c b := by
    rw [abs_le]; constructor <;> linarith [hl'.1, hl'.2]
  have hQ : |120 * K - 7 * l| ≤ 120 * K + 7 * Lb s c b := by
    rw [abs_le]; constructor <;> linarith [hl'.1, hl'.2]
  have h1 : |16 * (120 * K + l) * (120 * K - 7 * l)| ≤
      16 * (120 * K + Lb s c b) * (120 * K + 7 * Lb s c b) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 16)]
    exact mul_le_mul (by linarith) hQ (abs_nonneg _) (by linarith)
  have h2 : |2 ^ (2 * c) * q + 112 * t| ≤ 2 ^ (2 * c) * Qb s c b + 112 * Tq s c b := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hG0]; exact mul_le_mul_of_nonneg_left hq hG0.le
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 112)]; linarith
  have h3 := abs_sub (16 * (120 * K + l) * (120 * K - 7 * l)) (2 ^ (2 * c) * q + 112 * t)
  linarith

theorem d_le (H : LFBounds m s c b X rows x) {u : ℕ} (hu : u < m) :
    |dU m s c b X rows x u| ≤ Db s c b := by
  have h := abs_le.1 (PhaseC.abs_mul_le' (sg_le (m := m) (s := s) (c := c) (b := b) (X := X)
    (rows := rows) (x := x) u) (lq_le H hu).1)
  have hK : (0 : ℤ) < 2 ^ (b + 2 * c) := by positivity
  unfold dU Db K1
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem f_le (H : LFBounds m s c b X rows x) {u : ℕ} (hu : u < m) :
    |15 * dU m s c b X rows x u| ≤ 15 * Db s c b := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 15)]
  linarith [d_le H hu]

/-- The dividends of the floor quotients (before the division). -/
theorem num_le (H : LFBounds m s c b X rows x) {u : ℕ} (hu : u < m) {A P : ℤ}
    (hA : |A| ≤ Rb s b) (hP : |P| ≤ Pb s c b) :
    |A * dU m s c b X rows x u - sgU m s c b X rows x u * P + 15 * (B : ℤ) * dU m s c b X rows x u| ≤
      numb s c b B := by
  have hd := d_le H hu
  have h1 : |A * dU m s c b X rows x u| ≤ Rb s b * Db s c b := PhaseC.abs_mul_le' hA hd
  have h2 : |sgU m s c b X rows x u * P| ≤ 7 * Pb s c b :=
    PhaseC.abs_mul_le' (sg_le (m := m) (s := s) (c := c) (b := b) (X := X) (rows := rows)
      (x := x) u) hP
  have h3 : |15 * (B : ℤ) * dU m s c b X rows x u| ≤ 15 * B * Db s c b := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 15 * B)]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have h4 := abs_add_le (A * dU m s c b X rows x u - sgU m s c b X rows x u * P)
    (15 * (B : ℤ) * dU m s c b X rows x u)
  have h5 := abs_sub (A * dU m s c b X rows x u) (sgU m s c b X rows x u * P)
  unfold numb
  linarith

theorem pairV_le (H : LFBounds m s c b X rows x) {u : ℕ} (hu : u < m) (a j t : ℕ) :
    |pairV m s c b B X rows x u a j t| ≤ Mv s c b B := by
  have hp := pq_le H hu (min a j) (max a j)
  have hR := R_le H hu.le (min a j) (max a j)
  have hR' := R_le H (show u + 1 ≤ m by omega) a j
  have mP := mPb (s := s) (c := c) (b := b) (B := B)
  have mN := mnumb (s := s) (c := c) (b := b) (B := B)
  have mR := mRb (s := s) (c := c) (b := b) (B := B)
  unfold pairV
  split_ifs
  · exact hp.1.trans mP
  · exact hp.2.trans mP
  · exact (num_le H hu hR.1 hp.1).trans mN
  · exact (Int.abs_ediv_le_abs _ _).trans ((num_le H hu hR.1 hp.1).trans mN)
  · exact (num_le H hu hR.2 hp.2).trans mN
  · exact (Int.abs_ediv_le_abs _ _).trans ((num_le H hu hR.2 hp.2).trans mN)
  · exact hR'.1.trans mR
  · exact hR'.2.trans mR

theorem stepV_le (H : LFBounds m s c b X rows x) {u : ℕ} (hu : u < m) (q : ℕ) :
    |stepV m s c b B X rows x u q| ≤ Mv s c b B := by
  have hv := v_le H hu
  have hlq := lq_le H hu
  have hz := z_le H hu
  have hG := G_le H (show u + 1 ≤ m by omega)
  have hM := one_le_Mv (s := s) (c := c) (b := b) (B := B)
  have h32 := m32 (s := s) (c := c) (b := b) (B := B)
  have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  have hDb := mDb (s := s) (c := c) (b := b) (B := B)
  have hD0 := Db_nonneg (s := s) (c := c) (b := b)
  have hacc := acc_le (m := m) (s := s) (c := c) (b := b) (X := X) (rows := rows) (x := x) u
  have hsg := sg_le (m := m) (s := s) (c := c) (b := b) (X := X) (rows := rows) (x := x) u
  unfold stepV
  exact abs_ite_le ((hv _).1.trans mVb) <|
    abs_ite_le ((hv _).2.1.trans mVb) <|
    abs_ite_le ((hv _).2.2.1.trans mVb) <|
    abs_ite_le ((hv _).2.2.2.trans mVb) <|
    abs_ite_le (hlq.1.trans mLb) <|
    abs_ite_le (hlq.2.trans mQb) <|
    abs_ite_le (abs_ite_le ((hG _ _).1.trans mGb) ((hG _ _).2.trans mGb)) <|
    abs_ite_le ((hz _).1.trans mZb) <|
    abs_ite_le ((hz _).2.trans mZb) <|
    abs_ite_le ((t_le H hu).trans mTq) <|
    abs_ite_le ((x1_le H hu).trans mX1) <|
    abs_ite_le ((x2_le H hu).trans mX2) <|
    abs_ite_le (hacc.trans hM) <|
    abs_ite_le (hsg.trans (by linarith)) <|
    abs_ite_le ((d_le H hu).trans (by linarith)) <|
    abs_ite_le ((f_le H hu).trans hDb) (pairV_le H hu _ _ _)

theorem CT_bounds (u : ℕ) :
    0 ≤ CT m s c b X rows x u ∧ CT m s c b X rows x u ≤ u := by
  have h01 : ∀ v, 0 ≤ accT m s c b X rows x v ∧ accT m s c b X rows x v ≤ 1 := fun v => by
    rcases accT_01 (m := m) (s := s) (c := c) (b := b) (X := X) (rows := rows) (x := x) v
      with h | h <;> rw [h] <;> norm_num
  unfold CT
  refine ⟨Finset.sum_nonneg fun v _ => (h01 v).1, ?_⟩
  calc ∑ v ∈ Finset.range u, accT m s c b X rows x v ≤ ∑ _v ∈ Finset.range u, (1 : ℤ) :=
        Finset.sum_le_sum fun v _ => (h01 v).2
    _ = u := by simp

theorem cntV_le {u : ℕ} (hu : u < m) (hm : m ≤ 16 * s) (t : ℕ) :
    |cntV m s c b X rows x u t| ≤ Mv s c b B := by
  have hM := one_le_Mv (s := s) (c := c) (b := b) (B := B)
  have h32 := m32 (s := s) (c := c) (b := b) (B := B)
  have hC := CT_bounds (m := m) (s := s) (c := c) (b := b) (X := X) (rows := rows) (x := x) u
  have hu' : (u : ℤ) < 16 * s := by exact_mod_cast (lt_of_lt_of_le hu hm)
  have hacc := accT_01 (m := m) (s := s) (c := c) (b := b) (X := X) (rows := rows) (x := x) u
  unfold cntV selT ltT
  split_ifs
  · rw [abs_le]; constructor <;> linarith [hC.1, hC.2]
  · norm_num; exact hM
  · norm_num; linarith
  · rcases hacc with h | h <;> rw [h] <;> norm_num <;> linarith
  · rcases hacc with h | h <;> rw [h] <;> norm_num <;> linarith

theorem input_le (H : LFBounds m s c b X rows x) {v : ℕ} (hv : v < nIn m s) :
    |x v| ≤ Mv s c b B := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp [nIn] at hv
    · exact h
  have hY : |x v| ≤ 2 ^ c := by
    by_cases h : v < m * s
    · have hu : v / s < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
      have h1 := (H.hY (v / s) hu (v % s) (Nat.mod_lt _ hs)).1
      unfold YrT yrI at h1
      rwa [Nat.div_add_mod'] at h1
    · have hw : v - m * s < m * s := by unfold nIn at hv; omega
      have hu : (v - m * s) / s < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm s m]; exact hw)
      have h1 := (H.hY _ hu ((v - m * s) % s) (Nat.mod_lt _ hs)).2
      unfold YiT yiI at h1
      rwa [Nat.div_add_mod', show m * s + (v - m * s) = v by omega] at h1
  exact hY.trans (mYb (s := s) (b := b) (B := B))

theorem r0V_le (p : ℕ) : |r0V s b p| ≤ Mv s c b B := by
  have hM := one_le_Mv (s := s) (c := c) (b := b) (B := B)
  have h := m128 (s := s) (c := c) (b := b) (B := B)
  unfold r0V
  split_ifs
  · rw [abs_of_pos (by positivity)]; exact h
  · rw [abs_zero]; linarith
  · rw [abs_zero]; linarith

theorem g0V_le (p : ℕ) : |g0V s c p| ≤ Mv s c b B := by
  have hM := one_le_Mv (s := s) (c := c) (b := b) (B := B)
  have h := mGb (s := s) (c := c) (b := b) (B := B)
  unfold Gb at h
  unfold g0V
  split_ifs
  · rw [abs_of_pos (by positivity)]; exact h
  · rw [abs_zero]; linarith
  · rw [abs_zero]; linarith

end Val

end P4R

/-!  ### The interface statement -/

section P4

variable {ρ : Type*} {m s c b W B : ℕ} {X : Matrix ρ (Fin s) QC} {rows : List ρ} {x : ℕ → ℤ}

/-- **Every value of the program is at most `Mv`** (`m ≤ 16 s` rows). -/
theorem lfV_le (H : LFBounds m s c b X rows x) (hm : m ≤ 16 * s) {v : ℕ}
    (hv : v < oC m s + 3 * m) : |lfV m s c b B X rows x v| ≤ Mv s c b B := by
  unfold lfV
  by_cases h1 : v < nIn m s
  · rw [ite_eq_left h1]; exact P4R.input_le H h1
  rw [ite_eq_right h1]
  by_cases h2 : v < oG0 m s
  · rw [ite_eq_left h2]; exact P4R.r0V_le _
  rw [ite_eq_right h2]
  by_cases h3 : v < oS m s
  · rw [ite_eq_left h3]; exact P4R.g0V_le _
  rw [ite_eq_right h3]
  by_cases h4 : v < oC m s
  · rw [ite_eq_left h4]
    have hu : (v - oS m s) / SS s < m :=
      Nat.div_lt_of_lt_mul (by unfold oC at h4; rw [Nat.mul_comm (SS s) m]; omega)
    exact P4R.stepV_le H hu _
  rw [ite_eq_right h4]
  exact P4R.cntV_le (show (v - oC m s) / 3 < m by omega) hm _

end P4

end LFC

end Refined

end LinearQuerySynthesis
