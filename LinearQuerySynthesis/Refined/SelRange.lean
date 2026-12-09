/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.SelFix

set_option autoImplicit false

/-!
# The ranges of the selection program

* `bndE M e`: a bound on every subexpression of `e` when its variables are at most `M` in size
  (`abs_eval_le`); `allIn_of_bnd`: such an expression is in the range of `W`-bit words when
  `bndE M e < 2^{W-1}`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace SelC

open SLC XC Exec

/-! ### Bounds of expressions -/

/-- A bound on the subexpressions of `e` when its variables are at most `M` in size. -/
def bndE (M : ℤ) : WExp → ℤ
  | .var _ => M
  | .cst c => max |c| 1
  | .add a b => bndE M a + bndE M b
  | .sub a b => bndE M a + bndE M b
  | .mul a b => bndE M a * bndE M b
  | .sar a _ => bndE M a

/-- Every variable of `e` satisfies `P`. -/
def VarsB (P : ℕ → Prop) : WExp → Prop
  | .var u => P u
  | .cst _ => True
  | .add a b => VarsB P a ∧ VarsB P b
  | .sub a b => VarsB P a ∧ VarsB P b
  | .mul a b => VarsB P a ∧ VarsB P b
  | .sar a _ => VarsB P a

theorem varsB_of_varsLt {P : ℕ → Prop} {t : ℕ} (hP : ∀ u < t, P u) (e : WExp)
    (h : e.VarsLt t) : VarsB P e := by
  induction e with
  | var u => exact hP u h
  | cst _ => trivial
  | add a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | sub a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | mul a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | sar a c ih => exact ih h

theorem one_le_bndE {M : ℤ} (hM : 1 ≤ M) (e : WExp) : 1 ≤ bndE M e := by
  induction e with
  | var _ => exact hM
  | cst _ => exact le_max_right _ _
  | add a b iha ihb => simp only [bndE]; linarith
  | sub a b iha ihb => simp only [bndE]; linarith
  | mul a b iha ihb => simp only [bndE]; nlinarith
  | sar a c ih => exact ih

theorem abs_eval_le {M : ℤ} (hM : 1 ≤ M) {v : ℕ → ℤ} (e : WExp)
    (h : VarsB (fun u => |v u| ≤ M) e) : |e.eval v| ≤ bndE M e := by
  induction e with
  | var _ => exact h
  | cst _ => exact le_max_left _ _
  | add a b iha ihb =>
    simp only [WExp.eval, bndE]
    exact (abs_add_le _ _).trans (add_le_add (iha h.1) (ihb h.2))
  | sub a b iha ihb =>
    simp only [WExp.eval, bndE]
    exact (abs_sub _ _).trans (add_le_add (iha h.1) (ihb h.2))
  | mul a b iha ihb =>
    simp only [WExp.eval, bndE]
    rw [abs_mul]
    exact mul_le_mul (iha h.1) (ihb h.2) (abs_nonneg _) (by linarith [one_le_bndE hM a])
  | sar a c ih =>
    simp only [WExp.eval, bndE]
    exact (Int.abs_ediv_le_abs _ _).trans (ih h)

theorem allIn_of_bnd {M : ℤ} (hM : 1 ≤ M) {v : ℕ → ℤ} {W : ℕ} (e : WExp)
    (h : VarsB (fun u => |v u| ≤ M) e) (hb : bndE M e < 2 ^ (W - 1)) : e.AllIn W v := by
  induction e with
  | var _ => exact ChildC.inR h hb
  | cst _ => exact ChildC.inR (le_max_left _ _) hb
  | add a b iha ihb =>
    have ha1 := one_le_bndE hM a; have hb1 := one_le_bndE hM b
    simp only [bndE] at hb
    exact ⟨iha h.1 (by linarith), ihb h.2 (by linarith),
      ChildC.inR ((abs_add_le _ _).trans (add_le_add (abs_eval_le hM a h.1)
        (abs_eval_le hM b h.2))) hb⟩
  | sub a b iha ihb =>
    have ha1 := one_le_bndE hM a; have hb1 := one_le_bndE hM b
    simp only [bndE] at hb
    exact ⟨iha h.1 (by linarith), ihb h.2 (by linarith),
      ChildC.inR ((abs_sub _ _).trans (add_le_add (abs_eval_le hM a h.1)
        (abs_eval_le hM b h.2))) hb⟩
  | mul a b iha ihb =>
    have ha1 := one_le_bndE hM a; have hb1 := one_le_bndE hM b
    simp only [bndE] at hb
    refine ⟨iha h.1 (by nlinarith), ihb h.2 (by nlinarith), ?_⟩
    refine ChildC.inR ?_ hb
    rw [abs_mul]
    exact mul_le_mul (abs_eval_le hM a h.1) (abs_eval_le hM b h.2) (abs_nonneg _) (by linarith)
  | sar a c ih =>
    simp only [bndE] at hb
    exact ⟨ih h hb, ChildC.inR ((Int.abs_ediv_le_abs _ _).trans (abs_eval_le hM a h)) hb⟩

theorem bndE_sumE (M : ℤ) (t : ℕ → WExp) (n : ℕ) :
    bndE M (ChildC.sumE t n) = 1 + ∑ l ∈ Finset.range n, bndE M (t l) := by
  induction n with
  | zero => simp [ChildC.sumE, bndE]
  | succ n ih => rw [ChildC.sumE, bndE, ih, Finset.sum_range_succ]; ring

theorem bndE_cst_le {M c : ℤ} (hM : 1 ≤ M) (hc : |c| ≤ M) : bndE M (.cst c) ≤ M :=
  max_le hc hM

/-! ### The bounds of the values -/

section BoundDefs

variable (k s e bs b B : ℕ)

def Rb : ℤ := 2 ^ (b + 9) * (k + s)
def Yb : ℤ := 2 ^ (bs + 4)
def Vb : ℤ := s * (Rb k s b * Yb bs + Rb k s b * Yb bs)
def Lb : ℤ := s * (Vb k s bs b * Yb bs + Vb k s bs b * Yb bs)
def Qb : ℤ := s * (Vb k s bs b * Vb k s bs b + Vb k s bs b * Vb k s bs b)
def Pb : ℤ := Vb k s bs b * Vb k s bs b + Vb k s bs b * Vb k s bs b
def xab : ℤ := 2 ^ (2 * b + 2 * (bs + 3) + 7) + 2 ^ (b + 8) * Lb k s bs b + Qb k s bs b
def Db : ℤ := 16 * 2 ^ (b + 2 * (bs + 3)) + 15 * Lb k s bs b
def numb : ℤ := B * Db k s bs b + 15 * Pb k s bs b

/-- **The bound on every value of the selection program.** -/
def Mv : ℤ :=
  2 ^ (e + 1) * (k + s + 1) + 8 * Yb bs + 16 * 2 ^ b + Rb k s b + Vb k s bs b + Lb k s bs b +
    Qb k s bs b + Pb k s bs b + xab k s bs b + Db k s bs b + numb k s bs b B + B +
    4 * (k + s + 1) + 2 ^ (b + 8)

end BoundDefs

/-- The hypotheses on the sizes: the input numerators, the stored inverse along the scan, and the
denominators. -/
structure SelBounds (k s e bs b : ℕ) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (vr vi : ℕ → ℕ → ℤ) : Prop where
  hin : ∀ x y, x < k + s → y < k + s → |vr x y| ≤ 2 ^ (e + 1) ∧ |vi x y| ≤ 2 ^ (e + 1)
  hR : ∀ u ≤ k + s, ∀ a j, a < s → j < s →
    |RrT k s bs b V' u a j| ≤ Rb k s b ∧ |RiT k s bs b V' u a j| ≤ Rb k s b
  hD : ∀ u < k + s, 8 * 2 ^ (b + 2 * (bs + 3)) ≤ dU k s e bs b V' vr vi u

section BoundFacts

variable {k s e bs b B : ℕ}

theorem Rb_nonneg : 0 ≤ Rb k s b := by unfold Rb; positivity
theorem Yb_nonneg : 0 ≤ Yb bs := by unfold Yb; positivity
theorem Vb_nonneg : 0 ≤ Vb k s bs b := by
  unfold Vb; have := Rb_nonneg (k := k) (s := s) (b := b); have := Yb_nonneg (bs := bs); positivity
theorem Lb_nonneg : 0 ≤ Lb k s bs b := by
  unfold Lb; have := Vb_nonneg (k := k) (s := s) (bs := bs) (b := b)
  have := Yb_nonneg (bs := bs); positivity
theorem Qb_nonneg : 0 ≤ Qb k s bs b := by
  unfold Qb; have := Vb_nonneg (k := k) (s := s) (bs := bs) (b := b); positivity
theorem Pb_nonneg : 0 ≤ Pb k s bs b := by
  unfold Pb; have := Vb_nonneg (k := k) (s := s) (bs := bs) (b := b); positivity
theorem xab_nonneg : 0 ≤ xab k s bs b := by
  unfold xab; have := Lb_nonneg (k := k) (s := s) (bs := bs) (b := b)
  have := Qb_nonneg (k := k) (s := s) (bs := bs) (b := b); positivity
theorem Db_nonneg : 0 ≤ Db k s bs b := by
  unfold Db; have := Lb_nonneg (k := k) (s := s) (bs := bs) (b := b); positivity
theorem numb_nonneg : 0 ≤ numb k s bs b B := by
  unfold numb; have := Db_nonneg (k := k) (s := s) (bs := bs) (b := b)
  have := Pb_nonneg (k := k) (s := s) (bs := bs) (b := b); positivity

/-- Each summand of `Mv` is at most `Mv`. -/
theorem le_Mv :
    2 ^ (e + 1) * ((k : ℤ) + s + 1) ≤ Mv k s e bs b B ∧ 8 * Yb bs ≤ Mv k s e bs b B ∧
    16 * 2 ^ b ≤ Mv k s e bs b B ∧ Rb k s b ≤ Mv k s e bs b B ∧ Vb k s bs b ≤ Mv k s e bs b B ∧
    Lb k s bs b ≤ Mv k s e bs b B ∧ Qb k s bs b ≤ Mv k s e bs b B ∧
    Pb k s bs b ≤ Mv k s e bs b B ∧ xab k s bs b ≤ Mv k s e bs b B ∧
    Db k s bs b ≤ Mv k s e bs b B ∧ numb k s bs b B ≤ Mv k s e bs b B ∧
    (B : ℤ) ≤ Mv k s e bs b B ∧ 4 * ((k : ℤ) + s + 1) ≤ Mv k s e bs b B ∧
    2 ^ (b + 8) ≤ Mv k s e bs b B := by
  have h1 : (0 : ℤ) ≤ 2 ^ (e + 1) * ((k : ℤ) + s + 1) := by positivity
  have h2 := Yb_nonneg (bs := bs)
  have h3 : (0 : ℤ) ≤ 16 * 2 ^ b := by positivity
  have h4 := Rb_nonneg (k := k) (s := s) (b := b)
  have h5 := Vb_nonneg (k := k) (s := s) (bs := bs) (b := b)
  have h6 := Lb_nonneg (k := k) (s := s) (bs := bs) (b := b)
  have h7 := Qb_nonneg (k := k) (s := s) (bs := bs) (b := b)
  have h8 := Pb_nonneg (k := k) (s := s) (bs := bs) (b := b)
  have h9 := xab_nonneg (k := k) (s := s) (bs := bs) (b := b)
  have h10 := Db_nonneg (k := k) (s := s) (bs := bs) (b := b)
  have h11 := numb_nonneg (k := k) (s := s) (bs := bs) (b := b) (B := B)
  have h12 : (0 : ℤ) ≤ B := by positivity
  have h13 : (0 : ℤ) ≤ 4 * ((k : ℤ) + s + 1) := by positivity
  have h14 : (0 : ℤ) ≤ 2 ^ (b + 8) := by positivity
  unfold Mv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem one_le_Mv : 1 ≤ Mv k s e bs b B := by
  have := (le_Mv (k := k) (s := s) (e := e) (bs := bs) (b := b) (B := B)).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hs : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  linarith

theorem abs_sum_le_card {n : ℕ} {T : ℕ → ℤ} {C : ℤ} (h : ∀ j < n, |T j| ≤ C) :
    |∑ j ∈ Finset.range n, T j| ≤ n * C := by
  calc |∑ j ∈ Finset.range n, T j| ≤ ∑ j ∈ Finset.range n, |T j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range n, C := Finset.sum_le_sum fun j hj => h j (Finset.mem_range.1 hj)
    _ = n * C := by simp

theorem abs_pp_le {x y z w X Y Z U : ℤ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z)
    (hw : |w| ≤ U) : |x * y + z * w| ≤ X * Y + Z * U :=
  (abs_add_le _ _).trans (add_le_add (PhaseC.abs_mul_le' hx hy) (PhaseC.abs_mul_le' hz hw))

theorem abs_pm_le {x y z w X Y Z U : ℤ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z)
    (hw : |w| ≤ U) : |x * y - z * w| ≤ X * Y + Z * U :=
  (abs_sub _ _).trans (add_le_add (PhaseC.abs_mul_le' hx hy) (PhaseC.abs_mul_le' hz hw))

end BoundFacts

section ValueBounds

variable {k s e bs b B : ℕ} {V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {vr vi : ℕ → ℕ → ℤ}
  (H : SelBounds k s e bs b V' vr vi) {u : ℕ}

include H

theorem Y_le (hu : u < k + s) {j : ℕ} (hj : j < s) :
    |YrT k e bs vr u j| ≤ Yb bs ∧ |YiT k e bs vi u j| ≤ Yb bs := by
  obtain ⟨h1, h2⟩ := H.hin u (k + j) hu (by omega)
  have key : ∀ x : ℤ, |x| ≤ 2 ^ (e + 1) → |7 * (x * 2 ^ bs / 2 ^ e)| ≤ Yb bs := by
    intro x hx
    have h3 : |x * 2 ^ bs| ≤ 2 ^ (bs + 1) * 2 ^ e := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ bs)]
      calc |x| * 2 ^ bs ≤ 2 ^ (e + 1) * 2 ^ bs := by gcongr
        _ = 2 ^ (bs + 1) * 2 ^ e := by ring
    have h4 := ChildC.abs_ediv_pow_le h3
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 7), Yb]
    calc 7 * |x * 2 ^ bs / 2 ^ e| ≤ 7 * 2 ^ (bs + 1) := by gcongr
      _ ≤ 2 ^ (bs + 4) := by rw [pow_add, pow_add]; norm_num; nlinarith [pow_pos (two_pos (α := ℤ)) bs]
  exact ⟨key _ h1, key _ h2⟩

theorem v_le (hu : u < k + s) {a : ℕ} (ha : a < s) :
    |vrN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u) a| ≤ Vb k s bs b ∧
    |viN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u) a| ≤ Vb k s bs b ∧
    |prN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u) a| ≤ Vb k s bs b ∧
    |piN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u) a| ≤ Vb k s bs b := by
  have hR := fun j (hj : j < s) => H.hR u hu.le a j ha hj
  have hR' := fun j (hj : j < s) => H.hR u hu.le j a hj ha
  have hY := fun j (hj : j < s) => Y_le H hu hj
  refine ⟨abs_sum_le_card fun j hj => abs_pp_le (hR j hj).1 (hY j hj).1 (hR j hj).2 (hY j hj).2,
    abs_sum_le_card fun j hj => abs_pm_le (hR j hj).2 (hY j hj).1 (hR j hj).1 (hY j hj).2,
    abs_sum_le_card fun j hj => (abs_pm_le (hY j hj).1 (hR' j hj).1 (hY j hj).2 (hR' j hj).2).trans
      (le_of_eq (by ring)),
    abs_sum_le_card fun j hj => (abs_pp_le (hY j hj).1 (hR' j hj).2 (hY j hj).2 (hR' j hj).1).trans
      (le_of_eq (by ring))⟩

theorem lq_le (hu : u < k + s) :
    |lN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u)| ≤ Lb k s bs b ∧
    |qN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u)| ≤ Qb k s bs b := by
  have hv := fun a (ha : a < s) => v_le H hu ha
  have hY := fun j (hj : j < s) => Y_le H hu hj
  exact ⟨abs_sum_le_card fun a ha => abs_pp_le (hv a ha).2.2.1 (hY a ha).1 (hv a ha).2.2.2 (hY a ha).2,
    abs_sum_le_card fun a ha => abs_pm_le (hv a ha).2.2.1 (hv a ha).1 (hv a ha).2.2.2 (hv a ha).2.1⟩

omit H in
theorem acc_sg_le (u : ℕ) :
    |accT k s e bs b V' vr vi u| ≤ 1 ∧ |1 - 16 * accT k s e bs b V' vr vi u| ≤ 15 := by
  have := accT_01 (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr) (vi := vi) u
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem xa_le (hu : u < k + s) :
    |xaN s b (bs + 3) (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u)| ≤
      xab k s bs b := by
  obtain ⟨hl, hq⟩ := lq_le H hu
  unfold xaN xab
  have h1 : |(2 : ℤ) ^ (b + 8) * lN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u)
      (YiT k e bs vi u)| ≤ 2 ^ (b + 8) * Lb k s bs b := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (b + 8))]; gcongr
  calc _ ≤ |(2 : ℤ) ^ (2 * b + 2 * (bs + 3) + 7) - 2 ^ (b + 8) * lN s (RrT k s bs b V' u)
        (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u)| + |qN s (RrT k s bs b V' u)
        (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u)| := abs_sub _ _
    _ ≤ (|(2 : ℤ) ^ (2 * b + 2 * (bs + 3) + 7)| + 2 ^ (b + 8) * Lb k s bs b) + Qb k s bs b := by
        gcongr; exact (abs_sub _ _).trans (by gcongr)
    _ = _ := by rw [abs_of_pos (by positivity)]

theorem d_le (hu : u < k + s) : |dU k s e bs b V' vr vi u| ≤ Db k s bs b := by
  obtain ⟨hl, -⟩ := lq_le H hu
  have hs := (acc_sg_le (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr) (vi := vi) u).2
  unfold dU dN Db
  calc _ ≤ |(16 : ℤ) * 2 ^ (b + 2 * (bs + 3))| + |(1 - 16 * accT k s e bs b V' vr vi u) *
        lN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs vr u) (YiT k e bs vi u)| :=
        abs_add_le _ _
    _ ≤ 16 * 2 ^ (b + 2 * (bs + 3)) + 15 * Lb k s bs b := by
        rw [abs_of_pos (by positivity)]; gcongr; exact PhaseC.abs_mul_le' hs hl

theorem pq_le (hu : u < k + s) {lo hi : ℕ} (hlo : lo < s) (hhi : hi < s) :
    |pU k s e bs b V' vr vi u lo hi| ≤ Pb k s bs b ∧ |qU k s e bs b V' vr vi u lo hi| ≤ Pb k s bs b := by
  have h1 := v_le H hu hlo
  have h2 := v_le H hu hhi
  exact ⟨abs_pp_le h1.1 h2.1 h1.2.1 h2.2.1, abs_pm_le h1.2.1 h2.1 h1.1 h2.2.1⟩

theorem num_le (hu : u < k + s) {x : ℤ} (hx : |x| ≤ Pb k s bs b) :
    |(B : ℤ) * dU k s e bs b V' vr vi u - (1 - 16 * accT k s e bs b V' vr vi u) * x| ≤
      numb k s bs b B := by
  have hd := d_le H hu
  have hs := (acc_sg_le (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr) (vi := vi) u).2
  unfold numb
  calc _ ≤ |(B : ℤ) * dU k s e bs b V' vr vi u| + |(1 - 16 * accT k s e bs b V' vr vi u) * x| :=
        abs_sub _ _
    _ ≤ B * Db k s bs b + 15 * Pb k s bs b := by
        gcongr
        · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ B)]; gcongr
        · exact PhaseC.abs_mul_le' hs hx

theorem stepV_le (hu : u < k + s) {q : ℕ} (hq : q < SS s) :
    |stepV k s e bs b B V' vr vi u q| ≤ Mv k s e bs b B := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14⟩ :=
    le_Mv (k := k) (s := s) (e := e) (bs := bs) (b := b) (B := B)
  unfold stepV
  by_cases h1 : q < s
  · rw [ite_eq_left h1]; exact (v_le H hu h1).1.trans m5
  rw [ite_eq_right h1]
  by_cases h2 : q < 2 * s
  · rw [ite_eq_left h2]; exact (v_le H hu (by omega)).2.1.trans m5
  rw [ite_eq_right h2]
  by_cases h3 : q < 3 * s
  · rw [ite_eq_left h3]; exact (v_le H hu (by omega)).2.2.1.trans m5
  rw [ite_eq_right h3]
  by_cases h4 : q < 4 * s
  · rw [ite_eq_left h4]; exact (v_le H hu (by omega)).2.2.2.trans m5
  rw [ite_eq_right h4]
  by_cases h5 : q = 4 * s
  · rw [ite_eq_left h5]; exact (lq_le H hu).1.trans m6
  rw [ite_eq_right h5]
  by_cases h6 : q = 4 * s + 1
  · rw [ite_eq_left h6]; exact (lq_le H hu).2.trans m7
  rw [ite_eq_right h6]
  have h1M := one_le_Mv (k := k) (s := s) (e := e) (bs := bs) (b := b) (B := B)
  by_cases h7 : q = 4 * s + 2
  · rw [ite_eq_left h7]; exact (xa_le H hu).trans m9
  rw [ite_eq_right h7]
  have hacc := acc_sg_le (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr)
    (vi := vi) u
  by_cases h8 : q = 4 * s + 3
  · rw [ite_eq_left h8]; linarith [hacc.1]
  rw [ite_eq_right h8]
  by_cases h9 : q = 4 * s + 4
  · rw [ite_eq_left h9]
    have : (15 : ℤ) ≤ 16 * 2 ^ b := by
      have : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
      linarith
    linarith [hacc.2]
  rw [ite_eq_right h9]
  by_cases h10 : q = 4 * s + 5
  · rw [ite_eq_left h10]; exact (d_le H hu).trans m10
  rw [ite_eq_right h10]
  obtain ⟨ha, hj, -⟩ := slot_pair hq (by omega)
  set a := (q - (4 * s + 6)) / 8 / s
  set j := (q - (4 * s + 6)) / 8 % s
  set t := (q - (4 * s + 6)) % 8
  have hmin : min a j < s := lt_of_le_of_lt (min_le_left _ _) ha
  have hmax : max a j < s := max_lt ha hj
  have hp := pq_le H hu hmin hmax
  have hD := H.hD u hu
  have hD1 : 0 < dU k s e bs b V' vr vi u := lt_of_lt_of_le (by positivity) hD
  unfold pairV
  split_ifs
  · exact hp.1.trans m8
  · exact hp.2.trans m8
  · exact (num_le H hu hp.1).trans m11
  · exact (Int.abs_ediv_le_abs _ _).trans ((num_le H hu hp.1).trans m11)
  · exact (num_le H hu hp.2).trans m11
  · exact (Int.abs_ediv_le_abs _ _).trans ((num_le H hu hp.2).trans m11)
  · exact (H.hR (u + 1) (by omega) a j ha hj).1.trans m4
  · exact (H.hR (u + 1) (by omega) a j ha hj).2.trans m4

omit H in
theorem cntV_le (hu : u < k + s) (t : ℕ) :
    |cntV k s e bs b V' vr vi u t| ≤ Mv k s e bs b B := by
  have m13 := (le_Mv (k := k) (s := s) (e := e) (bs := bs) (b := b) (B := B)).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC := CT_bounds (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr)
    (vi := vi) u
  have hS := ST_bounds (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr)
    (vi := vi) u
  have hsel := selT_01 (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr)
    (vi := vi) u
  have hpos := posT_bounds (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr)
    (vi := vi) u
  have hu' : (u : ℤ) < k + s := by exact_mod_cast hu
  have hk : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hs : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  unfold cntV ltT
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

omit H in
theorem indV_le (p u : ℕ) : |indV k s e bs b V' vr vi p u| ≤ Mv k s e bs b B := by
  have := one_le_Mv (k := k) (s := s) (e := e) (bs := bs) (b := b) (B := B)
  unfold indV; split_ifs <;> simp <;> linarith

theorem outV_le {q : ℕ} (hq : q < 2 * ((k + s) * (k + s))) :
    |outV k s e bs b V' vr vi q| ≤ Mv k s e bs b B := by
  have m1 := (le_Mv (k := k) (s := s) (e := e) (bs := bs) (b := b) (B := B)).1
  have hd : 0 < k + s := by
    rcases Nat.eq_zero_or_pos (k + s) with h | h
    · rw [h] at hq; simp at hq
    · exact h
  have hind : ∀ p u, |indV k s e bs b V' vr vi p u| ≤ 1 := fun p u => by
    unfold indV; split_ifs <;> simp
  have key : ∀ (f : ℕ → ℤ) (p : ℕ), (∀ u < k + s, |f u| ≤ 2 ^ (e + 1)) →
      |∑ u ∈ Finset.range (k + s), indV k s e bs b V' vr vi p u * f u| ≤ Mv k s e bs b B := by
    intro f p hf
    refine (abs_sum_le_card (C := 2 ^ (e + 1)) fun u hu => ?_).trans ?_
    · exact (PhaseC.abs_mul_le' (hind p u) (hf u hu)).trans (le_of_eq (one_mul _))
    · push_cast
      have : ((k : ℤ) + s) * 2 ^ (e + 1) ≤ 2 ^ (e + 1) * ((k : ℤ) + s + 1) := by
        nlinarith [pow_pos (two_pos (α := ℤ)) (e + 1)]
      linarith
  unfold outV
  split_ifs with h
  · exact key _ _ fun u hu => (H.hin u _ hu (Nat.mod_lt _ hd)).1
  · exact key _ _ fun u hu => (H.hin u _ hu (Nat.mod_lt _ hd)).2

/-- **Every value of the selection program is at most `Mv`.** -/
theorem selV_le {x : ℕ} (hx : x < oO k s + 2 * ((k + s) * (k + s))) :
    |selV k s e bs b B V' vr vi x| ≤ Mv k s e bs b B := by
  obtain ⟨m1, m2, m3, m4, -⟩ := le_Mv (k := k) (s := s) (e := e) (bs := bs) (b := b) (B := B)
  have hd : 0 < k + s ∨ k + s = 0 := by omega
  unfold selV
  split_ifs with h1 h2 h3 h4 h5 h6
  · -- the inputs
    have hd0 : 0 < k + s := by
      rcases Nat.eq_zero_or_pos (k + s) with h | h
      · rw [nW_eq, h] at h1; simp at h1
      · exact h
    have hin2 : ∀ z : ℤ, |z| ≤ 2 ^ (e + 1) → |z| ≤ Mv k s e bs b B := fun z hz => by
      refine hz.trans (le_trans ?_ m1)
      have : (1 : ℤ) ≤ (k : ℤ) + s + 1 := by linarith [(Nat.cast_nonneg (k + s) : (0 : ℤ) ≤ _)]
      nlinarith [pow_pos (two_pos (α := ℤ)) (e + 1)]
    unfold ChildC.inpC
    rw [nW_eq] at h1
    split_ifs with g1
    · exact hin2 _ (H.hin _ _ (Nat.div_lt_of_lt_mul g1) (Nat.mod_lt _ hd0)).1
    · exact hin2 _ (H.hin _ _ (Nat.div_lt_of_lt_mul (by omega)) (Nat.mod_lt _ hd0)).2
  · -- the copy
    have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · subst h; unfold oR0 oY at h2; simp at h1 h2; omega
      · exact h
    unfold yV
    split_ifs with g
    · have hu : (x - StageC.nW k s) / s < k + s := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq g (Nat.mul_comm _ _))
      exact (Y_le H hu (Nat.mod_lt _ hs0)).1.trans (by linarith [Yb_nonneg (bs := bs)])
    · have hu : (x - StageC.nW k s - (k + s) * s) / s < k + s :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (show x - StageC.nW k s - (k + s) * s < (k + s) * s by
          unfold oR0 oY at h2; omega) (Nat.mul_comm _ _))
      exact (Y_le H hu (Nat.mod_lt _ hs0)).2.trans (by linarith [Yb_nonneg (bs := bs)])
  · unfold r0V
    split_ifs <;> simp <;> linarith [one_le_Mv (k := k) (s := s) (e := e) (bs := bs) (b := b) (B := B)]
  · have hSS : 0 < SS s := by unfold SS; omega
    have hu : (x - oS k s) / SS s < k + s := Nat.div_lt_of_lt_mul
      (lt_of_lt_of_eq (show x - oS k s < (k + s) * SS s by unfold oC at h4; omega) (Nat.mul_comm _ _))
    exact stepV_le H hu (Nat.mod_lt _ hSS)
  · have hu : (x - oC k s) / 5 < k + s := by unfold oI at h5; omega
    exact cntV_le hu _
  · exact indV_le _ _
  · exact outV_le H (by omega)

end ValueBounds

/-! ### The ranges of the entries -/

section EntryBounds

variable {k s e bs b B : ℕ}

theorem mx_eq {c : ℤ} (hc : 1 ≤ c) : max |c| 1 = c := by
  rw [abs_of_pos (by linarith), max_eq_left hc]

theorem mx_le {c M : ℤ} (hM : 1 ≤ M) (hc : |c| ≤ M) : max |c| 1 ≤ M := max_le hc hM

/-- A sum of `n` terms of two products of variables. -/
theorem bnd_sum2 {M : ℤ} {n : ℕ} {t : ℕ → WExp}
    (ht : ∀ l, bndE M (t l) = M * M + M * M) :
    bndE M (ChildC.sumE t n) = 1 + n * (M * M + M * M) := by
  rw [bndE_sumE]
  simp only [ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The target bound `(2d + 6) M²` of every entry. -/
def Tb (k s : ℕ) (M : ℤ) : ℤ := (2 * ((k : ℤ) + s) + 6) * (M * M)

theorem le_Tb_of {M x : ℤ} (hM : 1 ≤ M) (hx : x ≤ 6 * (M * M)) : x ≤ Tb k s M := by
  unfold Tb
  have : (0 : ℤ) ≤ 2 * ((k : ℤ) + s) * (M * M) := by positivity
  nlinarith

theorem sum2_le_Tb {M : ℤ} (hM : 1 ≤ M) {n : ℕ} (hn : n ≤ k + s) :
    1 + (n : ℤ) * (M * M + M * M) ≤ Tb k s M := by
  unfold Tb
  have hn' : (n : ℤ) ≤ (k : ℤ) + s := by exact_mod_cast hn
  have hMM : 1 ≤ M * M := by nlinarith
  nlinarith

end EntryBounds

section Entries

variable {k s e bs b B W : ℕ} {V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {vr vi : ℕ → ℕ → ℤ}

theorem e_ok {v : ℕ → ℤ} {M : ℤ} {T : ℕ} {w : WExp} (hM : 1 ≤ M) (hP : ∀ x < T, |v x| ≤ M)
    (hvl : w.VarsLt T) (hb : bndE M w < 2 ^ (W - 1)) : (XE.e w).AllIn W v ∧ (XE.e w).Pre v :=
  ⟨allIn_of_bnd hM w (varsB_of_varsLt hP w hvl) hb, trivial⟩

/-- `(var x op var y) op (var z op var w)` has bound `2M²`. -/
theorem bnd_pp (M : ℤ) (x y z w : ℕ) :
    bndE M (.add (.mul (.var x) (.var y)) (.mul (.var z) (.var w))) = M * M + M * M := rfl
theorem bnd_pm (M : ℤ) (x y z w : ℕ) :
    bndE M (.sub (.mul (.var x) (.var y)) (.mul (.var z) (.var w))) = M * M + M * M := rfl

variable (k s e bs b B)

/-- The key fact for the ranges: every entry other than a division has bound at most `Tb`. -/
theorem slot_ok (H : SelBounds k s e bs b V' vr vi)
    (hBP : 15 * Pb k s bs b ≤ B * (8 * 2 ^ (b + 2 * (bs + 3))))
    (hWM : Tb k s (Mv k s e bs b B) < 2 ^ (W - 1)) {T : ℕ}
    (hP : ∀ x < T, |selV k s e bs b B V' vr vi x| ≤ Mv k s e bs b B)
    {u q : ℕ} (hu : u < k + s) (hq : q < SS s) (hvl : (slotE k s bs b W B u q).VarsLt T) :
    (slotE k s bs b W B u q).AllIn W (selV k s e bs b B V' vr vi) ∧
      (slotE k s bs b W B u q).Pre (selV k s e bs b B V' vr vi) := by
  obtain ⟨-, -, m3, -, -, -, -, -, m9, m10, -, m12, m13, m14⟩ :=
    le_Mv (k := k) (s := s) (e := e) (bs := bs) (b := b) (B := B)
  have hx7 : (2 : ℤ) ^ (2 * b + 2 * (bs + 3) + 7) ≤ xab k s bs b := by
    unfold xab
    have := Lb_nonneg (k := k) (s := s) (bs := bs) (b := b)
    have := Qb_nonneg (k := k) (s := s) (bs := bs) (b := b)
    have : (0 : ℤ) ≤ 2 ^ (b + 8) := by positivity
    have : (0 : ℤ) ≤ 2 ^ (b + 8) * Lb k s bs b := by positivity
    linarith
  have hd16 : (16 : ℤ) * 2 ^ (b + 2 * (bs + 3)) ≤ Db k s bs b := by
    unfold Db; have := Lb_nonneg (k := k) (s := s) (bs := bs) (b := b); linarith
  have hM : 1 ≤ Mv k s e bs b B := one_le_Mv
  have h2b : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  set M := Mv k s e bs b B with hMdef
  have hM0 : 0 ≤ M := by linarith
  have hMM : M ≤ M * M := by nlinarith
  have hs : s ≤ k + s := by omega
  have hTb : ∀ {x : ℤ}, x ≤ 6 * (M * M) → x < 2 ^ (W - 1) := fun hx =>
    lt_of_le_of_lt (le_Tb_of (k := k) (s := s) hM hx) hWM
  have hsum : ∀ (t : ℕ → WExp), (∀ l, bndE M (t l) = M * M + M * M) →
      bndE M (ChildC.sumE t s) < 2 ^ (W - 1) := fun t ht => by
    rw [bnd_sum2 ht]; exact lt_of_le_of_lt (sum2_le_Tb hM hs) hWM
  have hBM : max |(B : ℤ)| 1 ≤ M := mx_le hM (by rw [abs_of_nonneg (by positivity)]; exact m12)
  have hBMM : max |(B : ℤ)| 1 * M ≤ M * M := mul_le_mul_of_nonneg_right hBM hM0
  unfold slotE at hvl ⊢
  by_cases h1 : q < s
  · rw [ite_eq_left h1] at hvl ⊢
    exact e_ok hM hP hvl (hsum _ fun l => bnd_pp M _ _ _ _)
  rw [ite_eq_right h1] at hvl ⊢
  by_cases h2 : q < 2 * s
  · rw [ite_eq_left h2] at hvl ⊢
    exact e_ok hM hP hvl (hsum _ fun l => bnd_pm M _ _ _ _)
  rw [ite_eq_right h2] at hvl ⊢
  by_cases h3 : q < 3 * s
  · rw [ite_eq_left h3] at hvl ⊢
    exact e_ok hM hP hvl (hsum _ fun l => bnd_pm M _ _ _ _)
  rw [ite_eq_right h3] at hvl ⊢
  by_cases h4 : q < 4 * s
  · rw [ite_eq_left h4] at hvl ⊢
    exact e_ok hM hP hvl (hsum _ fun l => bnd_pp M _ _ _ _)
  rw [ite_eq_right h4] at hvl ⊢
  by_cases h5 : q = 4 * s
  · rw [ite_eq_left h5] at hvl ⊢
    exact e_ok hM hP hvl (hsum _ fun l => bnd_pp M _ _ _ _)
  rw [ite_eq_right h5] at hvl ⊢
  by_cases h6 : q = 4 * s + 1
  · rw [ite_eq_left h6] at hvl ⊢
    exact e_ok hM hP hvl (hsum _ fun l => bnd_pm M _ _ _ _)
  rw [ite_eq_right h6] at hvl ⊢
  by_cases h7 : q = 4 * s + 2
  · rw [ite_eq_left h7] at hvl ⊢
    refine e_ok hM hP hvl (hTb ?_)
    simp only [bndE]
    rw [mx_eq (one_le_pow₀ (by norm_num)), mx_eq (one_le_pow₀ (by norm_num))]
    have g1 : (2 : ℤ) ^ (2 * b + 2 * (bs + 3) + 7) ≤ M := hx7.trans m9
    have g2 : (2 : ℤ) ^ (b + 8) * M ≤ M * M := mul_le_mul_of_nonneg_right m14 hM0
    linarith
  rw [ite_eq_right h7] at hvl ⊢
  by_cases h8 : q = 4 * s + 3
  · rw [ite_eq_left h8] at hvl ⊢
    refine e_ok hM hP hvl (hTb ?_)
    simp only [bndE]
    rw [mx_eq le_rfl]
    linarith
  rw [ite_eq_right h8] at hvl ⊢
  by_cases h9 : q = 4 * s + 4
  · rw [ite_eq_left h9] at hvl ⊢
    refine e_ok hM hP hvl (hTb ?_)
    simp only [bndE]
    rw [mx_eq le_rfl, mx_eq (by norm_num)]
    have g1 : (16 : ℤ) ≤ M := le_trans (by linarith) m3
    have g2 : (16 : ℤ) * M ≤ M * M := mul_le_mul_of_nonneg_right g1 hM0
    linarith
  rw [ite_eq_right h9] at hvl ⊢
  by_cases h10 : q = 4 * s + 5
  · rw [ite_eq_left h10] at hvl ⊢
    refine e_ok hM hP hvl (hTb ?_)
    simp only [bndE]
    rw [mx_eq (by have : (1 : ℤ) ≤ 2 ^ (b + 2 * (bs + 3)) := one_le_pow₀ (by norm_num); linarith)]
    have g1 : (16 : ℤ) * 2 ^ (b + 2 * (bs + 3)) ≤ M := hd16.trans m10
    linarith
  rw [ite_eq_right h10] at hvl ⊢
  -- the pairs
  obtain ⟨ha, hj, -⟩ := slot_pair hq (by omega)
  set a := (q - (4 * s + 6)) / 8 / s
  set j := (q - (4 * s + 6)) / 8 % s
  set t := (q - (4 * s + 6)) % 8
  have hD := H.hD u hu
  have hE : (1 : ℤ) ≤ 2 ^ (b + 2 * (bs + 3)) := one_le_pow₀ (by norm_num)
  unfold pairE at hvl ⊢
  by_cases g0 : t = 0
  · rw [ite_eq_left g0] at hvl ⊢
    exact e_ok hM hP hvl (hTb (by rw [bnd_pp]; linarith))
  rw [ite_eq_right g0] at hvl ⊢
  by_cases g1 : t = 1
  · rw [ite_eq_left g1] at hvl ⊢
    exact e_ok hM hP hvl (hTb (by rw [bnd_pm]; linarith))
  rw [ite_eq_right g1] at hvl ⊢
  have hnum : ∀ {x : ℤ}, |x| ≤ Pb k s bs b →
      0 ≤ (B : ℤ) * dU k s e bs b V' vr vi u - (1 - 16 * accT k s e bs b V' vr vi u) * x := by
    intro x hx
    have hsg := (acc_sg_le (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V') (vr := vr)
      (vi := vi) u).2
    have g1 := PhaseC.abs_mul_le' hsg hx
    have g2 : (B : ℤ) * (8 * 2 ^ (b + 2 * (bs + 3))) ≤ B * dU k s e bs b V' vr vi u :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    have g3 := le_abs_self ((1 - 16 * accT k s e bs b V' vr vi u) * x)
    linarith
  have hmin : min a j < s := lt_of_le_of_lt (min_le_left _ _) ha
  have hmax : max a j < s := max_lt ha hj
  have hp := pq_le H hu hmin hmax
  by_cases g2 : t = 2
  · rw [ite_eq_left g2] at hvl ⊢
    exact e_ok hM hP hvl (hTb (by simp only [bndE]; linarith))
  rw [ite_eq_right g2] at hvl ⊢
  have hdiv : ∀ {x : ℕ}, x < T → InRange W (selV k s e bs b B V' vr vi x /
      selV k s e bs b B V' vr vi (dI k s u)) := fun {x} hx => ChildC.inR
    ((Int.abs_ediv_le_abs _ _).trans (hP x hx)) (hTb (by linarith))
  have hDv : 1 ≤ selV k s e bs b B V' vr vi (dI k s u) := by
    rw [selV_d hu]; linarith
  by_cases g3 : t = 3
  · rw [ite_eq_left g3] at hvl ⊢
    refine ⟨hdiv hvl.1, ?_, hDv⟩
    rw [selV_pair hu ha hj (by norm_num)]
    simp only [pairV, show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
    exact hnum hp.1
  rw [ite_eq_right g3] at hvl ⊢
  by_cases g4 : t = 4
  · rw [ite_eq_left g4] at hvl ⊢
    exact e_ok hM hP hvl (hTb (by simp only [bndE]; linarith))
  rw [ite_eq_right g4] at hvl ⊢
  by_cases g5 : t = 5
  · rw [ite_eq_left g5] at hvl ⊢
    refine ⟨hdiv hvl.1, ?_, hDv⟩
    rw [selV_pair hu ha hj (by norm_num)]
    simp only [pairV, show (4 : ℕ) ≠ 0 by norm_num, show (4 : ℕ) ≠ 1 by norm_num,
      show (4 : ℕ) ≠ 2 by norm_num, show (4 : ℕ) ≠ 3 by norm_num, ↓reduceIte]
    exact hnum hp.2
  rw [ite_eq_right g5] at hvl ⊢
  have hB2 : max |(B : ℤ) + 2 * s| 1 ≤ M + M := by
    refine max_le ?_ (by linarith)
    rw [abs_of_nonneg (by positivity)]
    have : (2 : ℤ) * s ≤ 4 * ((k : ℤ) + s + 1) := by
      have := (Nat.cast_nonneg k : (0 : ℤ) ≤ k); linarith
    linarith
  by_cases g6 : t = 6
  · rw [ite_eq_left g6] at hvl ⊢
    split_ifs at hvl ⊢
    · exact e_ok hM hP hvl (hTb (by simp only [bndE]; linarith))
    · exact e_ok hM hP hvl (hTb (by simp only [bndE]; linarith))
    · exact e_ok hM hP hvl (hTb (by simp only [bndE]; linarith))
  rw [ite_eq_right g6] at hvl ⊢
  split_ifs at hvl ⊢
  · exact e_ok hM hP hvl (hTb (by simp only [bndE]; linarith))
  · exact e_ok hM hP hvl (hTb (by simp only [bndE]; linarith))
  · exact e_ok hM hP hvl (hTb (by simp only [bndE]; norm_num; linarith))

/-- **Every entry of the selection program is in range and meets its precondition.** -/
theorem selProg_allIn (H : SelBounds k s e bs b V' vr vi)
    (hBP : 15 * Pb k s bs b ≤ B * (8 * 2 ^ (b + 2 * (bs + 3))))
    (hWM : Tb k s (Mv k s e bs b B) < 2 ^ (W - 1)) :
    ∀ y ∈ selProg k s e bs b W B, y.AllIn W (selV k s e bs b B V' vr vi) ∧
      y.Pre (selV k s e bs b B V' vr vi) := by
  have hP : ∀ x < oO k s + 2 * ((k + s) * (k + s)),
      |selV k s e bs b B V' vr vi x| ≤ Mv k s e bs b B := fun x hx => selV_le H hx
  obtain ⟨-, m2, m3, -, -, -, -, -, -, -, -, -, m13, -⟩ :=
    le_Mv (k := k) (s := s) (e := e) (bs := bs) (b := b) (B := B)
  have hM : 1 ≤ Mv k s e bs b B := one_le_Mv
  set M := Mv k s e bs b B with hMdef
  have hM0 : 0 ≤ M := by linarith
  have hMM : M ≤ M * M := by nlinarith
  have hTb : ∀ {x : ℤ}, x ≤ 6 * (M * M) → x < 2 ^ (W - 1) := fun hx =>
    lt_of_le_of_lt (le_Tb_of (k := k) (s := s) hM hx) hWM
  have hk : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  have hsmall : ∀ {n : ℕ}, n ≤ k + s → max |(n : ℤ)| 1 ≤ M := fun {n} hn => by
    refine mx_le hM ?_
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    have : (n : ℤ) ≤ k + s := by exact_mod_cast hn
    linarith
  intro y hy
  have hvl0 := StageC.varsLt_of_mem (selProg_ok (k := k) (s := s) (e := e) (bs := bs) (b := b)
    (W := W) (B := B)) hy
  have hle : StageC.nW k s ≤ oO k s := by unfold oO oI oC oS oR0 oY; omega
  rw [selProg_length, show StageC.nW k s + (oO k s + 2 * ((k + s) * (k + s)) - StageC.nW k s) =
    oO k s + 2 * ((k + s) * (k + s)) by omega] at hvl0
  simp only [selProg, List.mem_append] at hy
  rcases hy with hy | hy | hy | hy | hy | hy
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
    have hb7 : bndE M (yE e bs 0) ≤ 6 * (M * M) := by
      simp only [yE, bndE]
      rw [mx_eq (by norm_num), mx_eq (one_le_pow₀ (by norm_num))]
      have g0 : (7 : ℤ) * 2 ^ bs ≤ 8 * Yb bs := by
        unfold Yb
        have : (2 : ℤ) ^ (bs + 4) = 16 * 2 ^ bs := by rw [pow_add]; norm_num; ring
        have : (0 : ℤ) ≤ 2 ^ bs := by positivity
        linarith
      have g1 : (7 : ℤ) * 2 ^ bs ≤ M := g0.trans m2
      have g2 : M * ((7 : ℤ) * 2 ^ bs) ≤ M * M := mul_le_mul_of_nonneg_left g1 hM0
      have g3 : (7 : ℤ) * (M * 2 ^ bs) = M * (7 * 2 ^ bs) := by ring
      have g4 : (0 : ℤ) ≤ M * M := by positivity
      linarith
    unfold yEnt at hvl0 ⊢
    split_ifs at hvl0 ⊢
    · exact e_ok hM hP hvl0 (hTb (by simpa only [yE, bndE] using hb7))
    · exact e_ok hM hP hvl0 (hTb (by simpa only [yE, bndE] using hb7))
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
    unfold r0Ent at hvl0 ⊢
    split_ifs at hvl0 ⊢
    · refine e_ok hM hP hvl0 (hTb ?_)
      simp only [bndE]
      rw [mx_eq (by have : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ (by norm_num); linarith)]
      linarith
    · exact e_ok hM hP hvl0 (hTb (by simp only [bndE]; norm_num; linarith))
    · exact e_ok hM hP hvl0 (hTb (by simp only [bndE]; norm_num; linarith))
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
    have hp := p.2
    have hSS : 0 < SS s := by unfold SS; omega
    exact slot_ok k s e bs b B H hBP hWM hP
      (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hp (Nat.mul_comm _ _))) (Nat.mod_lt _ hSS) hvl0
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
    have hp := p.2
    have hu : (p : ℕ) / 5 ≤ k + s := by omega
    unfold cntEnt cntE at hvl0 ⊢
    split_ifs at hvl0 ⊢
    · exact e_ok hM hP hvl0 (hTb (by simp only [bndE]; norm_num; linarith))
    · exact e_ok hM hP hvl0 (hTb (by simp only [bndE]; linarith))
    · have g := hsmall (n := s) (by omega)
      have g0 : max |(0 : ℤ)| 1 = 1 := by norm_num
      exact e_ok hM hP hvl0 (hTb (by simp only [bndE]; rw [g0]; linarith))
    · exact e_ok hM hP hvl0 (hTb (by simp only [bndE]; linarith))
    · exact e_ok hM hP hvl0 (hTb (by simp only [bndE]; norm_num; linarith))
    · exact e_ok hM hP hvl0 (hTb (by simp only [bndE]; linarith))
    · have g1 := hsmall (n := k) (by omega)
      have g2 := hsmall (n := (p : ℕ) / 5) hu
      refine e_ok hM hP hvl0 (hTb ?_)
      simp only [bndE]
      rw [mx_eq le_rfl]
      have g3 : M * (max |(k : ℤ)| 1 + M) ≤ M * (M + M) :=
        mul_le_mul_of_nonneg_left (by linarith) hM0
      have g4 : (1 + M) * (max |(((p : ℕ) / 5 : ℕ) : ℤ)| 1 + M) ≤ (M + M) * (M + M) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      nlinarith
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
    have hp := p.2
    have hpd : (p : ℕ) / (k + s) ≤ k + s := (Nat.div_lt_of_lt_mul hp).le
    have g : max |((p : ℕ) : ℤ) / ((k : ℤ) + s)| 1 ≤ M := by
      rw [show ((p : ℕ) : ℤ) / ((k : ℤ) + s) = (((p : ℕ) / (k + s) : ℕ) : ℤ) by
        rw [Int.natCast_div, Nat.cast_add]]
      exact hsmall hpd
    refine e_ok hM hP hvl0 (hTb ?_)
    simp only [bndE]
    rw [mx_eq le_rfl]
    linarith
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
    have hd : k + s ≤ k + s := le_rfl
    have hsum1 : ∀ (t : ℕ → WExp), (∀ l, bndE M (t l) = M * M) →
        bndE M (ChildC.sumE t (k + s)) < 2 ^ (W - 1) := fun t ht => by
      rw [bndE_sumE]
      simp only [ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine lt_of_le_of_lt ?_ hWM
      unfold Tb
      push_cast
      have : (1 : ℤ) ≤ M * M := by linarith
      nlinarith
    unfold outEnt at hvl0 ⊢
    split_ifs at hvl0 ⊢
    · exact e_ok hM hP hvl0 (hsum1 _ fun l => rfl)
    · exact e_ok hM hP hvl0 (hsum1 _ fun l => rfl)

end Entries

/-! ### The circuit -/

/-- The circuit of the selection and the permutation. -/
def selCirc (k s e bs b W B : ℕ) : List Gt :=
  xwcirc W (StageC.nW k s) (xletsProg (StageC.nW k s) (selProg k s e bs b W B))

/-- The output word of variable `u`. -/
def selOut (k s e bs b W B u : ℕ) : List ℕ :=
  xwout W (StageC.nW k s) (xletsProg (StageC.nW k s) (selProg k s e bs b W B))
    (xletsReg (StageC.nW k s) (selProg k s e bs b W B) u)

/-- The input words: the numerators of the supplied matrix. -/
def selIn (k s : ℕ) (vr vi : ℕ → ℕ → ℤ) (u : ℕ) : ℤ :=
  ChildC.inpC k s vr vi (fun _ _ => 0) (fun _ _ => 0) u

section Circuit

variable {k s e bs b W B : ℕ} {V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {vr vi : ℕ → ℕ → ℤ}

/-- **The Boolean circuit of the one-pass selection and the row permutation.** Under the size
hypotheses `SelBounds` (inputs, the stored inverse along the scan, and the denominators), the offset
condition `15 Pb ≤ 8B·2^{b+2bs+6}` and a word length with `(2d + 6) Mv² < 2^{W-1}`, the circuit is
well formed, has at most `2 + 32W²·size` gates, and its output words hold
`Σ_u [pos(u) = p] V'_{u,y}` for the positions `pos` of the scan. -/
theorem sel_circuit (hV : ChildC.VNum (k := k) e V' vr vi) (H : SelBounds k s e bs b V' vr vi)
    (hBP : 15 * Pb k s bs b ≤ B * (8 * 2 ^ (b + 2 * (bs + 3))))
    (hWM : Tb k s (Mv k s e bs b B) < 2 ^ (W - 1)) :
    WF (StageC.nW k s * W) (selCirc k s e bs b W B) ∧
      (selCirc k s e bs b W B).length ≤ 2 + 32 * W ^ 2 * xletsSize (selProg k s e bs b W B) ∧
      ∀ p y, p < k + s → y < k + s →
        Holds (run (inBits W (StageC.nW k s) (selIn k s vr vi)) (StageC.nW k s * W)
            (selCirc k s e bs b W B))
          (selOut k s e bs b W B (outRI k s p y)) W
          (∑ u ∈ Finset.range (k + s), indV k s e bs b V' vr vi p u * vr u y) ∧
        Holds (run (inBits W (StageC.nW k s) (selIn k s vr vi)) (StageC.nW k s * W)
            (selCirc k s e bs b W B))
          (selOut k s e bs b W B (outII k s p y)) W
          (∑ u ∈ Finset.range (k + s), indV k s e bs b V' vr vi p u * vi u y) := by
  obtain ⟨m1, -, -, -, -, -, -, -, m9, -, -, -, m13, -⟩ :=
    le_Mv (k := k) (s := s) (e := e) (bs := bs) (b := b) (B := B)
  have hM : 1 ≤ Mv k s e bs b B := one_le_Mv
  have hMT : Mv k s e bs b B < 2 ^ (W - 1) :=
    lt_of_le_of_lt (le_Tb_of (k := k) (s := s) hM (by nlinarith)) hWM
  have hW4 : 4 * (k + s) < 2 ^ (W - 1) := by
    have h1 : ((4 * (k + s) : ℕ) : ℤ) < 2 ^ (W - 1) := by push_cast; linarith
    exact_mod_cast h1
  have hxa : ∀ u < k + s, InRange W (xaN s b (bs + 3) (RrT k s bs b V' u) (RiT k s bs b V' u)
      (YrT k e bs vr u) (YiT k e bs vi u)) := fun u hu =>
    ChildC.inR ((xa_le H hu).trans m9) hMT
  have hD : ∀ u < k + s, 0 < dU k s e bs b V' vr vi u := fun u hu =>
    lt_of_lt_of_le (by positivity) (H.hD u hu)
  have hfix := selProg_fix (W := W) (B := B) hV hxa hD hW4
  have hall := selProg_allIn k s e bs b B H hBP hWM
  have hx : ∀ u < StageC.nW k s, selIn k s vr vi u = selV k s e bs b B V' vr vi u := fun u hu => by
    rw [selV, ite_eq_left hu]; rfl
  have hin : ∀ u < StageC.nW k s, InRange W (selV k s e bs b B V' vr vi u) := fun u hu =>
    ChildC.inR (selV_le H (by unfold oO oI oC oS oR0 oY; omega)) hMT
  have hW1 : 1 ≤ W := by
    by_contra h
    have : W - 1 = 0 := by omega
    rw [this] at hMT; norm_num at hMT; linarith
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW1 selProg_ok hx hin hfix hall
  refine ⟨c1, c3, fun p y hp hy => ⟨?_, ?_⟩⟩
  · have hlt : outRI k s p y < StageC.nW k s + (selProg k s e bs b W B).length := by
      have := CholC.lt_block hp hy
      rw [selProg_length]; unfold outRI oO oI oC oS oR0 oY; omega
    have := c2 _ hlt
    rwa [outRI, selV_out, outV, ite_eq_left (CholC.lt_block hp hy), (CholC.div_mod_block hy).1,
      (CholC.div_mod_block hy).2] at this
  · have hlt : outII k s p y < StageC.nW k s + (selProg k s e bs b W B).length := by
      have := CholC.lt_block hp hy
      rw [selProg_length]; unfold outII oO oI oC oS oR0 oY; omega
    have hval : selV k s e bs b B V' vr vi (outII k s p y) =
        ∑ u ∈ Finset.range (k + s), indV k s e bs b V' vr vi p u * vi u y := by
      rw [outII, Nat.add_assoc, selV_out, outV,
        ite_eq_right (by have := CholC.lt_block hp hy; omega), Nat.add_sub_cancel_left,
        (CholC.div_mod_block hy).1, (CholC.div_mod_block hy).2]
    have := c2 _ hlt
    rwa [hval] at this

/-- The fixed point, the ranges and the value bounds of the selection program, under the
hypotheses of `sel_circuit` (for composing it with other programs). -/
theorem sel_parts (hV : ChildC.VNum (k := k) e V' vr vi) (H : SelBounds k s e bs b V' vr vi)
    (hBP : 15 * Pb k s bs b ≤ B * (8 * 2 ^ (b + 2 * (bs + 3))))
    (hWM : Tb k s (Mv k s e bs b B) < 2 ^ (W - 1)) :
    XIsFix (selProg k s e bs b W B) (selV k s e bs b B V' vr vi) (StageC.nW k s) ∧
      (∀ y ∈ selProg k s e bs b W B, y.AllIn W (selV k s e bs b B V' vr vi) ∧
        y.Pre (selV k s e bs b B V' vr vi)) ∧
      ∀ x < oO k s + 2 * ((k + s) * (k + s)), InRange W (selV k s e bs b B V' vr vi x) := by
  obtain ⟨-, -, -, -, -, -, -, -, m9, -, -, -, m13, -⟩ :=
    le_Mv (k := k) (s := s) (e := e) (bs := bs) (b := b) (B := B)
  have hM : 1 ≤ Mv k s e bs b B := one_le_Mv
  have hMT : Mv k s e bs b B < 2 ^ (W - 1) :=
    lt_of_le_of_lt (le_Tb_of (k := k) (s := s) hM (by nlinarith)) hWM
  have hW4 : 4 * (k + s) < 2 ^ (W - 1) := by
    have h1 : ((4 * (k + s) : ℕ) : ℤ) < 2 ^ (W - 1) := by push_cast; linarith
    exact_mod_cast h1
  have hxa : ∀ u < k + s, InRange W (xaN s b (bs + 3) (RrT k s bs b V' u) (RiT k s bs b V' u)
      (YrT k e bs vr u) (YiT k e bs vi u)) := fun u hu =>
    ChildC.inR ((xa_le H hu).trans m9) hMT
  have hD : ∀ u < k + s, 0 < dU k s e bs b V' vr vi u := fun u hu =>
    lt_of_lt_of_le (by positivity) (H.hD u hu)
  exact ⟨selProg_fix (W := W) (B := B) hV hxa hD hW4, selProg_allIn k s e bs b B H hBP hWM,
    fun x hx => ChildC.inR (selV_le H hx) hMT⟩

end Circuit

end SelC

end Refined

end LinearQuerySynthesis
