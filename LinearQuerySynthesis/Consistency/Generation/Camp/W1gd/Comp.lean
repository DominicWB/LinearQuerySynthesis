import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.Steps

set_option autoImplicit false

/-!
* `tzRb_zero`, `tnRb_zero`: the arrays of `envWRb`'s block that no piece writes are zero (integer tables
 `2, 3` because the row-word block has `bF = 1`, so its root tables are empty; integer tables from `9`,
 natural tables `5 … 9` and from `98` by the cut);
* `Step.dec`: the target `DecTabW` as a step (integer tables `6, 7, 8`);
* `Step.lvs`: the natural tables `10 … 97` one by one;
* **`genWRb_of_pieces`**: `GenWRb` from `DecTabW` and the writers of the numbers, the integers (with two
 scratch arrays), the integer tables `0, 1, 4, 5` and the natural tables `0 … 4`, `10 … 97`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gd

open Exec Gen SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin W1jB

/-- The row-stage environment, cut, at `r = rCh n p`. -/
abbrev EWR (n p : ℕ) : Env := WRowT.envWRb n p (RS.rCh n p)

theorem blk_tz' (E : Env) {g A t : ℕ} (h : A = g + 2 + 2 * t) (i : ℕ) : blk E g A i = E.tz t i := by
  subst h; exact blk_tz E g t i

theorem blk_tn' (E : Env) {g A t : ℕ} (h : A = g + 3 + 2 * t) (i : ℕ) : blk E g A i = (E.tn t i : ℤ) := by
  subst h; exact blk_tn E g t i

/-! ### The arrays nobody writes -/

/-- The root tables of the row-word block are empty (`bF = 1`, `nS 1 = 0`). -/
theorem rowTabs_rl0 (n p r : ℕ) {k : ℕ} (hk : 1 ≤ k) (y : ℕ) :
    AsmT.rowTabs (WRowT.Rl n p r 0) k y = 0 := by
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    simp [AsmT.rowTabs, AsmT.rreL, AngC.nS, WireR.rP]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    simp [AsmT.rowTabs, AsmT.rimL, AngC.nS, WireR.rP]

theorem tzRb_zero (n p r : ℕ) {t : ℕ} (ht : t = 2 ∨ t = 3 ∨ 9 ≤ t) (y : ℕ) : WRowT.tzRb n p r t y = 0 := by
  rcases ht with rfl | rfl | ht
  · rw [WRowT.tzRb_eq n p r (by norm_num) (by norm_num)]; exact rowTabs_rl0 n p r (k := 1) (by norm_num) y
  · rw [WRowT.tzRb_eq n p r (by norm_num) (by norm_num)]; exact rowTabs_rl0 n p r (k := 2) (by norm_num) y
  · unfold WRowT.tzRb
    rw [ite_eq_right (show ¬t = 0 by omega), ite_eq_right (show ¬t ≤ 3 by omega),
      ite_eq_right (show ¬t = 4 by omega), ite_eq_right (show ¬t = 5 by omega),
      ite_eq_right (show ¬t = 6 by omega), ite_eq_right (show ¬t = 7 by omega),
      ite_eq_right (show ¬t = 8 by omega)]

theorem tnRb_zero (n p r : ℕ) {t : ℕ} (ht : (5 ≤ t ∧ t < 10) ∨ 98 ≤ t) (y : ℕ) : WRowT.tnRb n p r t y = 0 := by
  have h : WRowT.tnRng n p r t = 0 := by
    unfold WRowT.tnRng
    rw [ite_eq_right (show ¬t = 0 by omega), ite_eq_right (show ¬t = 1 by omega),
      ite_eq_right (show ¬t ≤ 4 by omega), ite_eq_right (show ¬(10 ≤ t ∧ t < 98) by omega)]
  unfold WRowT.tnRb
  rw [h, ite_eq_right (Nat.not_lt_zero y)]

/-! ### The decoder tables -/

/--  **the target `DecTabW` as a step**: the integer tables `6, 7, 8` done. -/
theorem Step.dec (hDec : DecTabW) {g : ℕ} (hg : 4 ≤ g) {D : ℕ → Prop} (h14 : ¬ D (g + 14))
    (h16 : ¬ D (g + 16)) (h18 : ¬ D (g + 18)) :
    Step g (sig EWR g D) (sig EWR g (fun B => D B ∨ B = g + 14 ∨ B = g + 16 ∨ B = g + 18)) := by
  classical
  obtain ⟨P, K, hP⟩ := hDec g hg
  refine ⟨P, K, fun b a Zi hb ha hZ n p s hs => ?_⟩
  obtain ⟨h0, h1, h2⟩ := hs
  have z : ∀ t, 6 ≤ t → t ≤ 8 → ∀ i, s.arr (g + 2 + 2 * t) i = 0 := fun t ht ht' i => by
    rw [h2 _ (by omega) (by omega) i]
    have : ¬ D (g + 2 + 2 * t) := by
      rcases (show t = 6 ∨ t = 7 ∨ t = 8 by omega) with rfl | rfl | rfl
      · exact h14
      · exact h16
      · exact h18
    simp [sig, this]
  obtain ⟨⟨k1, k2, k3, k4⟩, kc⟩ := hP b a Zi hb (by omega) hZ n p s ⟨h0, h1, z⟩
  refine ⟨⟨fun B hB hB' i => ?_, k2, fun B hB hB' => k3 B hB (by omega) (by omega) (by omega), k4⟩, kc⟩
  by_cases hBin : B = g + 14 ∨ B = g + 16 ∨ B = g + 18
  · obtain ⟨t, ht, ht', rfl⟩ : ∃ t, 6 ≤ t ∧ t ≤ 8 ∧ B = g + 2 + 2 * t := by
      rcases hBin with rfl | rfl | rfl
      · exact ⟨6, by norm_num, by norm_num, by ring⟩
      · exact ⟨7, by norm_num, by norm_num, by ring⟩
      · exact ⟨8, by norm_num, by norm_num, by ring⟩
    rw [k1 t ht ht' i]
    have : (fun B => D B ∨ B = g + 14 ∨ B = g + 16 ∨ B = g + 18) (g + 2 + 2 * t) := Or.inr (by omega)
    simp only [sig, ite_eq_left this, blk_tz]
  · have hB1 : B ≠ g + 14 := fun e => hBin (Or.inl e)
    have hB2 : B ≠ g + 16 := fun e => hBin (Or.inr (Or.inl e))
    have hB3 : B ≠ g + 18 := fun e => hBin (Or.inr (Or.inr e))
    rw [k3 B (by omega) hB1 hB2 hB3, h2 B hB hB' i]
    simp [sig, hB1, hB2, hB3]

/-! ### The level tables -/

/-- The natural tables `10 … 9 + k` (arrays `g + 23, g + 25, …`). -/
def Dlv (g k B : ℕ) : Prop := g + 23 ≤ B ∧ B < g + 23 + 2 * k ∧ (B - g) % 2 = 1

/-- **The natural tables `10 … 9 + k` one by one.** -/
theorem Step.lvs {g : ℕ} {D0 : ℕ → Prop} (hD0 : ∀ B, g + 23 ≤ B → ¬ D0 B)
    (hlv : ∀ t, 10 ≤ t → t < 98 → TabW (fun n p i => ((EWR n p).tn t i : ℤ))) :
    ∀ k, k ≤ 88 → Step g (sig EWR g D0) (sig EWR g (fun B => D0 B ∨ Dlv g k B)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine Step.congrD (fun B => ?_) (Step.refl g _)
    unfold Dlv; constructor
    · exact fun h => Or.inl h
    · rintro (h | h)
      · exact h
      · omega
  | succ k ih =>
    intro hk
    refine Step.trans (ih (by omega)) (Step.congrD (fun B => ?_)
      (Step.tab (A := g + 23 + 2 * k) (hlv (10 + k) (by omega) (by omega)) (by omega) (by omega) ?_
        (fun n p i => (blk_tn' (EWR n p) (by omega) i).symm)))
    · unfold Dlv; constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr ⟨h.1, by omega, h.2.2⟩
        · exact Or.inr ⟨by omega, by omega, by omega⟩
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · by_cases hB : B = g + 23 + 2 * k
          · exact Or.inr hB
          · exact Or.inl (Or.inr ⟨h.1, by omega, h.2.2⟩)
    · rintro (h | h)
      · exact hD0 _ (by omega) h
      · unfold Dlv at h; omega

/-! ### The composition -/

/-- The arrays done by the pieces. -/
def Dall (g B : ℕ) : Prop :=
  B = g ∨ B = g + 1 ∨ B = g + 2 ∨ B = g + 3 ∨ B = g + 4 ∨ B = g + 5 ∨ B = g + 7 ∨ B = g + 9 ∨ B = g + 10 ∨
    B = g + 11 ∨ B = g + 12 ∨ B = g + 14 ∨ B = g + 16 ∨ B = g + 18 ∨ Dlv g 88 B

/--
 **`GenWRb` from its pieces**: the target `DecTabW` (integer tables `6, 7, 8`) and one writer per other
nonzero array of `envWRb`'s block.
-/
theorem genWRb_of_pieces (hDec : DecTabW)
    (hen : TabW (fun n p i => ((EWR n p).en i : ℤ)))
    (hez : TabWS (fun n p i => (EWR n p).ez i))
    (htz : ∀ t, t = 0 ∨ t = 1 ∨ t = 4 ∨ t = 5 → TabW (fun n p i => (EWR n p).tz t i))
    (htn : ∀ t, t ≤ 4 ∨ (10 ≤ t ∧ t < 98) → TabW (fun n p i => ((EWR n p).tn t i : ℤ))) : GenWRb := by
  intro T hT g hg
  have hS : Step g (fun _ _ _ _ => 0) (sig EWR g (Dall g)) := by
    rw [← sig_none EWR g]
    -- the fixed arrays
    have s1 := Step.tab (E := EWR) (g := g) (A := g) (D := fun _ => False) hen le_rfl (by omega) (by simp)
      (fun n p i => (blk_en _ _ _).symm)
    have s2 := Step.tabS (E := EWR) (g := g) (A := g + 1) (A₁ := g + 20) (A₂ := g + 22) hez (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (D := fun B => False ∨ B = g) (by simp) (by simp) (by simp) (fun n p i => (blk_ez _ _ _).symm)
    have s3 := Step.tab (E := EWR) (g := g) (A := g + 2) (D := fun B => (False ∨ B = g) ∨ B = g + 1)
      (htz 0 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tz' _ (A := g + 2) (t := 0) (by omega) i).symm)
    have s4 := Step.tab (E := EWR) (g := g) (A := g + 3) (D := fun B => ((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2)
      (htn 0 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tn' _ (A := g + 3) (t := 0) (by omega) i).symm)
    have s5 := Step.tab (E := EWR) (g := g) (A := g + 4)
      (D := fun B => (((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3)
      (htz 1 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tz' _ (A := g + 4) (t := 1) (by omega) i).symm)
    have s6 := Step.tab (E := EWR) (g := g) (A := g + 5)
      (D := fun B => ((((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3) ∨ B = g + 4)
      (htn 1 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tn' _ (A := g + 5) (t := 1) (by omega) i).symm)
    have s7 := Step.tab (E := EWR) (g := g) (A := g + 7)
      (D := fun B => (((((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3) ∨ B = g + 4) ∨ B = g + 5)
      (htn 2 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tn' _ (A := g + 7) (t := 2) (by omega) i).symm)
    have s8 := Step.tab (E := EWR) (g := g) (A := g + 9)
      (D := fun B => ((((((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3) ∨ B = g + 4) ∨ B = g + 5) ∨
        B = g + 7)
      (htn 3 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tn' _ (A := g + 9) (t := 3) (by omega) i).symm)
    have s9 := Step.tab (E := EWR) (g := g) (A := g + 10)
      (D := fun B => (((((((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3) ∨ B = g + 4) ∨ B = g + 5) ∨
        B = g + 7) ∨ B = g + 9)
      (htz 4 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tz' _ (A := g + 10) (t := 4) (by omega) i).symm)
    have s10 := Step.tab (E := EWR) (g := g) (A := g + 11)
      (D := fun B => ((((((((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3) ∨ B = g + 4) ∨ B = g + 5) ∨
        B = g + 7) ∨ B = g + 9) ∨ B = g + 10)
      (htn 4 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tn' _ (A := g + 11) (t := 4) (by omega) i).symm)
    have s11 := Step.tab (E := EWR) (g := g) (A := g + 12)
      (D := fun B => (((((((((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3) ∨ B = g + 4) ∨ B = g + 5) ∨
        B = g + 7) ∨ B = g + 9) ∨ B = g + 10) ∨ B = g + 11)
      (htz 5 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tz' _ (A := g + 12) (t := 5) (by omega) i).symm)
    have s12 := Step.dec hDec hg
      (D := fun B => ((((((((((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3) ∨ B = g + 4) ∨ B = g + 5) ∨
        B = g + 7) ∨ B = g + 9) ∨ B = g + 10) ∨ B = g + 11) ∨ B = g + 12) (by simp) (by simp) (by simp)
    have s13 := Step.lvs (g := g)
      (D0 := fun B => (((((((((((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3) ∨ B = g + 4) ∨
        B = g + 5) ∨ B = g + 7) ∨ B = g + 9) ∨ B = g + 10) ∨ B = g + 11) ∨ B = g + 12) ∨
        (B = g + 14 ∨ B = g + 16 ∨ B = g + 18))
      (fun B hB => by simp only [false_or, not_or]; omega)
      (fun t h1 h2 => htn t (Or.inr ⟨h1, h2⟩)) 88 le_rfl
    refine Step.congrD (fun B => ?_) ((((((((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans
      s7).trans s8).trans s9).trans s10).trans s11).trans s12).trans s13)
    unfold Dall; simp only [false_or]; tauto
  refine genOf hT hS (fun n p A hA hA' hnD i => ?_) (fun n p t ht i => WRowT.envWRb_zero n p _ t ht i)
  unfold Dall Dlv at hnD
  by_cases hpar : (A - g) % 2 = 0
  · rw [blk_tz' _ (t := (A - g - 2) / 2) (by omega)]
    exact tzRb_zero n p _ (by omega) i
  · rw [blk_tn' _ (t := (A - g - 3) / 2) (by omega)]
    show ((WRowT.tnRb n p _ _ i : ℕ) : ℤ) = 0
    rw [tnRb_zero n p _ (by omega) i]; rfl

end W1gd

end IBC

end LinearQuerySynthesis

