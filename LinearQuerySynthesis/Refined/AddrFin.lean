/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrPerm

set_option autoImplicit false

/-!
# The selection of the parity of the tag

The last block of the program (`AddrP.finP`) holds the indicators `[j = l]` of the level digit
(`l ≤ J`), `[k = c]` of the tag digit (`c < 8`), and the selected parity
`valid · ∑_{l} [j = l + 1] ([k = 6] P₆(l) + [k = 7] P₇(l))` (`fin_vals`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrP

open SLC XC Exec Bin ChainC WExp

section Final

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  {a : Fin (PrmB.width n p) → ZMod 2}

/-- The bound of the values of the selection. -/
def XF (n p : ℕ) : ℤ := (Prm.J n + 9) * (Prm.K₁ n p + 9)

/-- The standing hypotheses of the selection. -/
structure FinH (n p : ℕ) (G : ℕ → ℤ) (jd kd : ℕ) (P6 P7 : ℕ → ℤ) : Prop where
  hjd : G (dg n p (fU n p + 2)) = jd
  hjJ : jd ≤ Prm.J n
  hkd : G (dg n p (fU n p + 1)) = kd
  hk8 : kd < 8
  hvd : G (oV n p + AN n p) = 0 ∨ G (oV n p + AN n p) = 1
  hP6 : ∀ i < Prm.J n, G (oP n p + i * Bsz n + (2 * Nm n + 3)) = P6 i ∧ 0 ≤ P6 i ∧
    P6 i ≤ Prm.K₁ n p
  hP7 : ∀ i < Prm.J n, G (oP n p + i * Bsz n + (2 * Nm n + 4)) = P7 i ∧ 0 ≤ P7 i ∧
    P7 i ≤ Prm.K₁ n p
  hX : 4 * XF n p * XF n p < 2 ^ (PrmB.Wh n p - 1)

theorem fin_fix (hA : Adm n p Uin) {q : ℕ} (hq : q < Prm.J n + 10) :
    G n p Uin a (oR n p + q) = (finEnt n p q).eval (G n p Uin a) := by
  have e := (fix_parts a hA).2.2.2.2 q (by rw [finP_length]; exact hq)
  simp only [finP, List.getElem_ofFn] at e
  exact e

theorem XF_ge (n p : ℕ) : 1 ≤ XF n p ∧ (Prm.J n + 8 : ℤ) ≤ XF n p ∧
    2 * (Prm.J n : ℤ) * Prm.K₁ n p ≤ XF n p * XF n p ∧ 2 * (Prm.K₁ n p : ℤ) ≤ XF n p := by
  unfold XF
  have h1 : (0 : ℤ) ≤ Prm.J n := Nat.cast_nonneg _
  have h2 : (0 : ℤ) ≤ Prm.K₁ n p := Nat.cast_nonneg _
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- **The values of the selection.** -/
theorem fin_vals (hA : Adm n p Uin) {jd kd : ℕ} {P6 P7 : ℕ → ℤ}
    (H : FinH n p (G n p Uin a) jd kd P6 P7) :
    (∀ l ≤ Prm.J n, G n p Uin a (oR n p + l) = if (jd : ℤ) = l then 1 else 0) ∧
    (∀ c < 8, G n p Uin a (oR n p + (Prm.J n + 1 + c)) = if (kd : ℤ) = c then 1 else 0) ∧
    G n p Uin a (outPos n p) = G n p Uin a (oV n p + AN n p) *
      ∑ i ∈ Finset.range (Prm.J n), (if (jd : ℤ) = (i + 1 : ℕ) then 1 else 0) *
        ((if (kd : ℤ) = 6 then 1 else 0) * P6 i + (if (kd : ℤ) = 7 then 1 else 0) * P7 i) ∧
    ∀ q < Prm.J n + 10, (finEnt n p q).AllIn (PrmB.Wh n p) (G n p Uin a) := by
  obtain ⟨hX1, hXJ, hXJK, hXK⟩ := XF_ge n p
  have hXX : XF n p * XF n p < 2 ^ (PrmB.Wh n p - 1) := by nlinarith [H.hX]
  have hXW : XF n p * XF n p + XF n p < 2 ^ (PrmB.Wh n p - 1) := by nlinarith [H.hX]
  have hRange : ∀ x : ℤ, 0 ≤ x → x ≤ XF n p * XF n p + XF n p → InRange (PrmB.Wh n p) x :=
    fun x h0 h1 => inRange_of h0 h1 hXW
  have hXXX : XF n p ≤ XF n p * XF n p + XF n p := by nlinarith
  have hjX : (jd : ℤ) ≤ XF n p := by have := H.hjJ; have : (jd : ℤ) ≤ Prm.J n := by exact_mod_cast H.hjJ
                                     linarith
  have hkX : (kd : ℤ) ≤ XF n p := by have : (kd : ℤ) < 8 := by exact_mod_cast H.hk8
                                     linarith
  -- the level indicators
  have hj : ∀ l ≤ Prm.J n, G n p Uin a (oR n p + l) = (if (jd : ℤ) = l then 1 else 0) ∧
      (finEnt n p l).AllIn (PrmB.Wh n p) (G n p Uin a) := by
    intro l hl
    have he : finEnt n p l = .e (eqE (PrmB.Wh n p) (.var (dg n p (fU n p + 2))) (.cst l)) := by
      unfold finEnt; simp only []; rw [ite_eq_left hl]
    have hlX : (l : ℤ) ≤ XF n p := by have : (l : ℤ) ≤ Prm.J n := by exact_mod_cast hl
                                      linarith
    have hspec := eqE_spec (W := PrmB.Wh n p) (x := .var (dg n p (fU n p + 2))) (y := .cst l)
      (v := G n p Uin a) (X := XF n p)
      (by show InRange _ _; rw [H.hjd]; exact hRange _ (Nat.cast_nonneg _) (by linarith))
      (by show InRange _ _; exact hRange _ (Nat.cast_nonneg _) (by linarith))
      (by show 0 ≤ G n p Uin a _; rw [H.hjd]; exact Nat.cast_nonneg _)
      (by show G n p Uin a _ ≤ _; rw [H.hjd]; exact hjX)
      (by show (0 : ℤ) ≤ l; exact Nat.cast_nonneg _) (by show (l : ℤ) ≤ _; exact hlX) hX1 hXX
    refine ⟨?_, by rw [he]; exact hspec.2⟩
    rw [fin_fix hA (by omega), he]
    simp only [XE.eval]
    rw [hspec.1]
    simp only [WExp.eval, H.hjd]
  -- the tag indicators
  have hk : ∀ c < 8, G n p Uin a (oR n p + (Prm.J n + 1 + c)) = (if (kd : ℤ) = c then 1 else 0) ∧
      (finEnt n p (Prm.J n + 1 + c)).AllIn (PrmB.Wh n p) (G n p Uin a) := by
    intro c hc
    have he : finEnt n p (Prm.J n + 1 + c) =
        .e (eqE (PrmB.Wh n p) (.var (dg n p (fU n p + 1))) (.cst c)) := by
      unfold finEnt; simp only []
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have : ((Prm.J n + 1 + c : ℕ) : ℤ) - ((Prm.J n : ℤ) + 1) = c := by push_cast; ring
      rw [this]
    have hcX : (c : ℤ) ≤ XF n p := by have : (c : ℤ) < 8 := by exact_mod_cast hc
                                      linarith
    have hspec := eqE_spec (W := PrmB.Wh n p) (x := .var (dg n p (fU n p + 1))) (y := .cst c)
      (v := G n p Uin a) (X := XF n p)
      (by show InRange _ _; rw [H.hkd]; exact hRange _ (Nat.cast_nonneg _) (by linarith))
      (by show InRange _ _; exact hRange _ (Nat.cast_nonneg _) (by linarith))
      (by show 0 ≤ G n p Uin a _; rw [H.hkd]; exact Nat.cast_nonneg _)
      (by show G n p Uin a _ ≤ _; rw [H.hkd]; exact hkX)
      (by show (0 : ℤ) ≤ c; exact Nat.cast_nonneg _) (by show (c : ℤ) ≤ _; exact hcX) hX1 hXX
    refine ⟨?_, by rw [he]; exact hspec.2⟩
    rw [fin_fix hA (by omega), he]
    simp only [XE.eval]
    rw [hspec.1]
    simp only [WExp.eval, H.hkd]
  -- the selected parity
  have he : finEnt n p (Prm.J n + 9) = .e (.mul (.var (oV n p + AN n p)) (sumF (Prm.J n) fun i =>
      .mul (.var (oR n p + (i + 1)))
        (.add (.mul (.var (oR n p + (Prm.J n + 1 + 6)))
            (.var (oP n p + i * Bsz n + (2 * Nm n + 3))))
          (.mul (.var (oR n p + (Prm.J n + 1 + 7)))
            (.var (oP n p + i * Bsz n + (2 * Nm n + 4))))))) := by
    unfold finEnt; simp only []; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hk6 := (hk 6 (by norm_num)).1
  have hk7 := (hk 7 (by norm_num)).1
  simp only [Nat.cast_ofNat] at hk6 hk7
  set T : ℕ → ℤ := fun i => (if (jd : ℤ) = (i + 1 : ℕ) then 1 else 0) *
    ((if (kd : ℤ) = 6 then 1 else 0) * P6 i + (if (kd : ℤ) = 7 then 1 else 0) * P7 i) with hT
  have hterm : ∀ i < Prm.J n,
      (WExp.mul (.var (oR n p + (i + 1)))
        (.add (.mul (.var (oR n p + (Prm.J n + 1 + 6)))
            (.var (oP n p + i * Bsz n + (2 * Nm n + 3))))
          (.mul (.var (oR n p + (Prm.J n + 1 + 7)))
            (.var (oP n p + i * Bsz n + (2 * Nm n + 4)))))).eval (G n p Uin a) = T i ∧
      0 ≤ T i ∧ T i ≤ 2 * Prm.K₁ n p ∧
      (WExp.mul (.var (oR n p + (i + 1)))
        (.add (.mul (.var (oR n p + (Prm.J n + 1 + 6)))
            (.var (oP n p + i * Bsz n + (2 * Nm n + 3))))
          (.mul (.var (oR n p + (Prm.J n + 1 + 7)))
            (.var (oP n p + i * Bsz n + (2 * Nm n + 4)))))).AllIn (PrmB.Wh n p) (G n p Uin a) := by
    intro i hi
    obtain ⟨p6, p60, p61⟩ := H.hP6 i hi
    obtain ⟨p7, p70, p71⟩ := H.hP7 i hi
    have hji := (hj (i + 1) (by omega)).1
    have hK0 : (0 : ℤ) ≤ Prm.K₁ n p := Nat.cast_nonneg _
    have hKX' : (Prm.K₁ n p : ℤ) ≤ XF n p := by linarith
    have hval : (WExp.mul (.var (oR n p + (i + 1)))
        (.add (.mul (.var (oR n p + (Prm.J n + 1 + 6)))
            (.var (oP n p + i * Bsz n + (2 * Nm n + 3))))
          (.mul (.var (oR n p + (Prm.J n + 1 + 7)))
            (.var (oP n p + i * Bsz n + (2 * Nm n + 4)))))).eval (G n p Uin a) = T i := by
      simp only [WExp.eval]
      rw [hji, hk6, hk7, p6, p7]
    have hb : ∀ x : ℤ, (x = 0 ∨ x = 1) → ∀ y : ℤ, 0 ≤ y → y ≤ Prm.K₁ n p →
        0 ≤ x * y ∧ x * y ≤ Prm.K₁ n p := by
      rintro x (rfl | rfl) y h0 h1 <;> constructor <;> linarith
    have i01 : ∀ (P : Prop) [Decidable P], ((if P then (1 : ℤ) else 0) = 0 ∨
        (if P then (1 : ℤ) else 0) = 1) := fun P _ => by by_cases h : P <;> simp [h]
    obtain ⟨q60, q61⟩ := hb _ (i01 ((kd : ℤ) = 6)) _ p60 p61
    obtain ⟨q70, q71⟩ := hb _ (i01 ((kd : ℤ) = 7)) _ p70 p71
    have hs0 : 0 ≤ (if (kd : ℤ) = 6 then 1 else 0) * P6 i + (if (kd : ℤ) = 7 then 1 else 0) * P7 i :=
      by linarith
    have hs1 : (if (kd : ℤ) = 6 then 1 else 0) * P6 i + (if (kd : ℤ) = 7 then 1 else 0) * P7 i ≤
        2 * Prm.K₁ n p := by linarith
    have hT0 : 0 ≤ T i ∧ T i ≤ 2 * Prm.K₁ n p := by
      simp only [hT]
      rcases i01 ((jd : ℤ) = (i + 1 : ℕ)) with h | h <;> rw [h] <;> constructor <;> linarith
    refine ⟨hval, hT0.1, hT0.2, ?_⟩
    have hR2 : ∀ x : ℤ, 0 ≤ x → x ≤ 2 * Prm.K₁ n p → InRange (PrmB.Wh n p) x :=
      fun x h0 h1 => hRange x h0 (by nlinarith)
    have h1K : (1 : ℤ) ≤ XF n p * XF n p + XF n p := by linarith
    have h01R : ∀ (P : Prop) [Decidable P], InRange (PrmB.Wh n p) (if P then (1 : ℤ) else 0) :=
      fun P _ => by
        by_cases h : P
        · rw [ite_eq_left h]; exact hRange 1 (by norm_num) h1K
        · rw [ite_eq_right h]; exact hRange 0 le_rfl (by linarith)
    simp only [WExp.AllIn, WExp.eval]
    rw [hji, hk6, hk7, p6, p7]
    refine ⟨h01R _, ⟨⟨h01R _, hR2 _ p60 (by linarith), hR2 _ q60 (by linarith)⟩,
      ⟨h01R _, hR2 _ p70 (by linarith), hR2 _ q70 (by linarith)⟩, hR2 _ hs0 hs1⟩, ?_⟩
    have := hval
    simp only [WExp.eval] at this
    rw [hji, hk6, hk7, p6, p7] at this
    rw [this]
    exact hR2 _ hT0.1 hT0.2
  have hsum : ∀ j ≤ Prm.J n, ∑ i ∈ Finset.range j,
      (WExp.mul (.var (oR n p + (i + 1)))
        (.add (.mul (.var (oR n p + (Prm.J n + 1 + 6)))
            (.var (oP n p + i * Bsz n + (2 * Nm n + 3))))
          (.mul (.var (oR n p + (Prm.J n + 1 + 7)))
            (.var (oP n p + i * Bsz n + (2 * Nm n + 4)))))).eval (G n p Uin a) =
      ∑ i ∈ Finset.range j, T i := fun j hj =>
    Finset.sum_congr rfl fun i hi => (hterm i (by have := Finset.mem_range.1 hi; omega)).1
  have hvd := H.hvd
  have hfinal : G n p Uin a (outPos n p) =
      G n p Uin a (oV n p + AN n p) * ∑ i ∈ Finset.range (Prm.J n), T i := by
    unfold outPos
    rw [fin_fix hA (by omega), he]
    simp only [XE.eval]
    show G n p Uin a (oV n p + AN n p) * (sumF _ _).eval (G n p Uin a) = _
    rw [sumF_eval, hsum _ le_rfl]
  have hSb : ∀ j ≤ Prm.J n, 0 ≤ ∑ i ∈ Finset.range j, T i ∧
      ∑ i ∈ Finset.range j, T i ≤ j * (2 * Prm.K₁ n p) := fun j hj =>
    sum_bound j fun i hi => ⟨(hterm i (by omega)).2.1, (hterm i (by omega)).2.2.1⟩
  refine ⟨fun l hl => (hj l hl).1, fun c hc => (hk c hc).1, hfinal, fun q hq => ?_⟩
  by_cases hq1 : q ≤ Prm.J n
  · exact (hj q hq1).2
  by_cases hq2 : q < Prm.J n + 9
  · have := (hk (q - (Prm.J n + 1)) (by omega)).2
    rwa [show Prm.J n + 1 + (q - (Prm.J n + 1)) = q by omega] at this
  obtain rfl : q = Prm.J n + 9 := by omega
  rw [he]
  have hJK : (Prm.J n : ℤ) * (2 * Prm.K₁ n p) ≤ XF n p * XF n p := by linarith
  simp only [XE.AllIn, WExp.AllIn]
  refine ⟨?_, sumF_allIn _ _ (fun i hi => (hterm i hi).2.2.2) (fun j hj => ?_), ?_⟩
  · show InRange _ _
    rcases hvd with h | h <;> rw [h]
    · exact hRange 0 le_rfl (by linarith)
    · exact hRange 1 (by norm_num) (by linarith)
  · rw [hsum j hj]
    obtain ⟨b1, b2⟩ := hSb j hj
    have : (j : ℤ) * (2 * Prm.K₁ n p) ≤ Prm.J n * (2 * Prm.K₁ n p) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
    exact hRange _ b1 (by linarith)
  · show InRange _ (G n p Uin a (oV n p + AN n p) * (sumF _ _).eval (G n p Uin a))
    rw [sumF_eval, hsum _ le_rfl]
    obtain ⟨b1, b2⟩ := hSb _ le_rfl
    rcases hvd with h | h
    · rw [h, zero_mul]; exact hRange 0 le_rfl (by linarith)
    · rw [h, one_mul]; exact hRange _ b1 (by linarith)

end Final

end AddrP

end Refined

end LinearQuerySynthesis
