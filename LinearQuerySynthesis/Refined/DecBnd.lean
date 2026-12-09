/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.DecOK

set_option autoImplicit false

/-!
# Bounds on the shapes of the decoder words

Value and range bounds (`vbd`, `rbd`) of the gadgets: sums, bits, the equality indicator, the
selection, and the bits of products over `𝔽_{2^m}` (`mulE_bd`, `addMulE_bd`) when every variable is
a bit.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace XC

open SLC SLC.WExp

theorem varsP_sumF_iff {P : ℕ → Prop} : ∀ (n : ℕ) (f : ℕ → WExp),
    VarsP P (sumF n f) ↔ ∀ i < n, VarsP P (f i)
  | 0, _ => by simp [sumF, VarsP]
  | n + 1, f => by
    rw [show VarsP P (sumF (n + 1) f) = (VarsP P (sumF n f) ∧ VarsP P (f n)) from rfl,
      varsP_sumF_iff n f]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
      · exact h1 i hi'
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

theorem rbd_sumF_le (B : ℕ → ℕ) : ∀ (n : ℕ) (f : ℕ → WExp) {R : ℕ},
    (∀ i < n, rbd B (f i) ≤ R) → ∑ i ∈ Finset.range n, vbd B (f i) ≤ R → rbd B (sumF n f) ≤ R
  | 0, _, _, _, _ => Nat.zero_le _
  | n + 1, f, R, h1, h2 => by
    show max (max (rbd B (sumF n f)) (rbd B (f n))) (vbd B (sumF n f) + vbd B (f n)) ≤ R
    rw [Finset.sum_range_succ] at h2
    have ih := rbd_sumF_le B n f (fun i hi => h1 i (by omega)) (by omega)
    rw [vbd_sumF]
    exact max_le (max_le ih (h1 n (by omega))) h2

theorem vbd_sumF_le (B : ℕ → ℕ) (n : ℕ) (f : ℕ → WExp) {V : ℕ} (h : ∀ i < n, vbd B (f i) ≤ V) :
    vbd B (sumF n f) ≤ n * V := by
  rw [vbd_sumF]
  calc ∑ i ∈ Finset.range n, vbd B (f i) ≤ ∑ _i ∈ Finset.range n, V :=
        Finset.sum_le_sum fun i hi => h i (Finset.mem_range.1 hi)
    _ = n * V := by simp

/-- Bounds of a bit of a value. -/
theorem bitE_bd (B : ℕ → ℕ) (x : WExp) (b : ℕ) {V R : ℕ} (hv : vbd B x ≤ V) (hr : rbd B x ≤ R) :
    vbd B (bitE x b) ≤ 2 * V + 3 ∧ rbd B (bitE x b) ≤ max R (2 * V + 3) := by
  have h1 : vbd B x / 2 ^ b ≤ V := (Nat.div_le_self _ _).trans hv
  have h2 : 2 * (vbd B x / 2 ^ (b + 1)) ≤ V := by
    have e1 := Nat.mul_div_le (vbd B x) (2 ^ (b + 1))
    have e2 : 2 ≤ 2 ^ (b + 1) := by
      have := Nat.one_le_two_pow (n := b); rw [pow_succ]; omega
    have e3 : 2 * (vbd B x / 2 ^ (b + 1)) ≤ 2 ^ (b + 1) * (vbd B x / 2 ^ (b + 1)) :=
      Nat.mul_le_mul_right _ e2
    omega
  simp only [bitE, vbd, rbd]
  generalize vbd B x / 2 ^ b = q1 at h1 ⊢
  generalize vbd B x / 2 ^ (b + 1) = q2 at h2 ⊢
  generalize rbd B x = r at hr ⊢
  have hc : (2 : ℤ).natAbs = 2 := rfl
  simp only [hc]
  constructor <;> omega

/-- Bounds of the equality indicator of values bounded by `X`, `(2X)² < 2^{W-1}`. -/
theorem eqE_bd (B : ℕ → ℕ) (W : ℕ) (x y : WExp) {X R : ℕ} (hx : vbd B x ≤ X) (hy : vbd B y ≤ X)
    (hrx : rbd B x ≤ R) (hry : rbd B y ≤ R) (hW : (2 * X) * (2 * X) < 2 ^ (W - 1)) :
    vbd B (eqE W x y) ≤ 2 ∧ rbd B (eqE W x y) ≤ max R (4 * X * X + 2) := by
  have hs : (vbd B x + vbd B y) * (vbd B y + vbd B x) ≤ (2 * X) * (2 * X) := by
    have : vbd B x + vbd B y ≤ 2 * X := by omega
    have : vbd B y + vbd B x ≤ 2 * X := by omega
    exact Nat.mul_le_mul ‹_› ‹_›
  have hq : (vbd B x + vbd B y) * (vbd B y + vbd B x) / 2 ^ (W - 1) = 0 :=
    Nat.div_eq_of_lt (lt_of_le_of_lt hs hW)
  simp only [eqE, vbd, rbd, hq, Int.natAbs_one]
  have hs' : (vbd B x + vbd B y) * (vbd B y + vbd B x) ≤ 4 * X * X := by nlinarith
  have hX : 2 * X ≤ 4 * X * X + 2 := by nlinarith
  generalize (vbd B x + vbd B y) * (vbd B y + vbd B x) = P at hs' ⊢
  generalize 4 * X * X = Q at hs' hX ⊢
  constructor <;> omega

/-- Bounds of a selection. -/
theorem selX_bd (B : ℕ → ℕ) (f a b : WExp) {V R : ℕ} (hf : vbd B f ≤ 1) (ha : vbd B a ≤ V)
    (hb : vbd B b ≤ V) (hrf : rbd B f ≤ R) (hra : rbd B a ≤ R) (hrb : rbd B b ≤ R) (hR : 2 ≤ R) :
    vbd B (Refined.DecC.DPar.selX f a b) ≤ 3 * V ∧
      rbd B (Refined.DecC.DPar.selX f a b) ≤ max R (3 * V) := by
  simp only [Refined.DecC.DPar.selX, vbd, rbd, Int.natAbs_one]
  have e1 : vbd B f * vbd B a ≤ V := by nlinarith
  have e2 : (1 + vbd B f) * vbd B b ≤ 2 * V := by nlinarith
  generalize vbd B f * vbd B a = P1 at e1 ⊢
  generalize (1 + vbd B f) * vbd B b = P2 at e2 ⊢
  constructor <;> omega

end XC

namespace DecC

open SLC SLC.WExp XC

namespace DPar

variable (D : DPar)

/-- The constants of the multiplication table are bits. -/
def RtB : Prop := ∀ u v h, (D.rt u v h).natAbs ≤ 1

theorem prodTerm_bd (B : ℕ → ℕ) {c : ℤ} (hc : c.natAbs ≤ 1) {a b : ℕ} (ha : B a ≤ 1)
    (hb : B b ≤ 1) : vbd B (mul (mul (cst c) (var a)) (var b)) ≤ 1 ∧
      rbd B (mul (mul (cst c) (var a)) (var b)) ≤ 1 := by
  simp only [vbd, rbd]
  have h1 : c.natAbs * B a ≤ 1 := by nlinarith
  have h2 : c.natAbs * B a * B b ≤ 1 := by nlinarith
  exact ⟨h2, max_le (max_le (max_le (max_le hc ha) h1) hb) h2⟩

theorem dsum_bd (B : ℕ → ℕ) (hrt : D.RtB) {pa pb : ℕ → ℕ} (h : ℕ)
    (ha : ∀ u < D.m, B (pa u) ≤ 1) (hb : ∀ v < D.m, B (pb v) ≤ 1) :
    vbd B (sumF D.m fun u => sumF D.m fun v => mul (mul (cst (D.rt u v h)) (var (pa u)))
      (var (pb v))) ≤ D.m * D.m ∧
    rbd B (sumF D.m fun u => sumF D.m fun v => mul (mul (cst (D.rt u v h)) (var (pa u)))
      (var (pb v))) ≤ D.m * D.m := by
  have hin : ∀ u < D.m, vbd B (sumF D.m fun v => mul (mul (cst (D.rt u v h)) (var (pa u)))
      (var (pb v))) ≤ D.m ∧ rbd B (sumF D.m fun v => mul (mul (cst (D.rt u v h)) (var (pa u)))
      (var (pb v))) ≤ D.m * D.m := fun u hu => by
    have ht := fun v (hv : v < D.m) => prodTerm_bd B (hrt u v h) (ha u hu) (hb v hv)
    refine ⟨by simpa using vbd_sumF_le B D.m _ fun v hv => (ht v hv).1, ?_⟩
    refine rbd_sumF_le B D.m _ (fun v hv => (ht v hv).2.trans
      (show 1 ≤ D.m * D.m from Nat.mul_pos (by omega) (by omega))) ?_
    calc ∑ v ∈ Finset.range D.m, vbd B (mul (mul (cst (D.rt u v h)) (var (pa u))) (var (pb v)))
        ≤ ∑ _v ∈ Finset.range D.m, 1 := Finset.sum_le_sum fun v hv => (ht v (Finset.mem_range.1 hv)).1
      _ = D.m := by simp
      _ ≤ D.m * D.m := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨by have := vbd_sumF_le B D.m _ fun u hu => (hin u hu).1; linarith, ?_⟩
  refine rbd_sumF_le B D.m _ (fun u hu => (hin u hu).2) ?_
  calc ∑ u ∈ Finset.range D.m, vbd B (sumF D.m fun v => mul (mul (cst (D.rt u v h)) (var (pa u)))
        (var (pb v))) ≤ ∑ _u ∈ Finset.range D.m, D.m :=
        Finset.sum_le_sum fun u hu => (hin u (Finset.mem_range.1 hu)).1
    _ = D.m * D.m := by simp

/-- **Bounds of the bits of a product** of bits. -/
theorem mulE_bd (B : ℕ → ℕ) (hrt : D.RtB) {pa pb : ℕ → ℕ} (h : ℕ)
    (ha : ∀ u < D.m, B (pa u) ≤ 1) (hb : ∀ v < D.m, B (pb v) ≤ 1) :
    vbd B (D.mulE pa pb h) ≤ 2 * (D.m * D.m) + 3 ∧ rbd B (D.mulE pa pb h) ≤ 2 * (D.m * D.m) + 3 := by
  obtain ⟨h1, h2⟩ := D.dsum_bd B hrt h ha hb
  obtain ⟨e1, e2⟩ := bitE_bd B _ 0 h1 h2
  exact ⟨e1, e2.trans (max_le (by omega) le_rfl)⟩

/-- **Bounds of the bits of `a + b c`.** -/
theorem addMulE_bd (B : ℕ → ℕ) (hrt : D.RtB) {pa : ℕ} {pb pc : ℕ → ℕ} (h : ℕ) (ha : B pa ≤ 1)
    (hb : ∀ u < D.m, B (pb u) ≤ 1) (hc : ∀ v < D.m, B (pc v) ≤ 1) :
    rbd B (D.addMulE pa pb pc h) ≤ 2 * (D.m * D.m) + 5 := by
  obtain ⟨h1, h2⟩ := D.dsum_bd B hrt h hb hc
  have v1 : vbd B (add (var pa) (sumF D.m fun u => sumF D.m fun v =>
      mul (mul (cst (D.rt u v h)) (var (pb u))) (var (pc v)))) ≤ D.m * D.m + 1 := by
    show B pa + _ ≤ _; omega
  have r1 : rbd B (add (var pa) (sumF D.m fun u => sumF D.m fun v =>
      mul (mul (cst (D.rt u v h)) (var (pb u))) (var (pc v)))) ≤ D.m * D.m + 1 := by
    show max (max (B pa) _) (B pa + _) ≤ _
    exact max_le (max_le (by omega) (by omega)) (by omega)
  obtain ⟨-, e2⟩ := bitE_bd B _ 0 v1 r1
  unfold addMulE
  exact e2.trans (max_le (by omega) (by omega))

end DPar

end DecC

end Refined

end LinearQuerySynthesis
