import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.IfcD
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.EnvRB
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowBX
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.Comp
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.Steps
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvRb
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvStmtB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.GenStmts
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.EnvRBb

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace W11p

open Exec Gen SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin W1jB W1gd

/-- The cut row-stage environment with the Boolean-block decoder, at `r = rCh n p`. -/
abbrev EWD (n p : ℕ) : Env := YGen.RowDY.envWRD n p (RS.rCh n p)

/-- The integer tables `2, 3` and from `9` of `envWRD` are zero. -/
theorem tzD_zero (n p : ℕ) {t : ℕ} (ht : t = 2 ∨ t = 3 ∨ 9 ≤ t) (y : ℕ) : (EWD n p).tz t y = 0 := by
  rcases ht with rfl | rfl | ht
  · exact (tzRb_zero n p (RS.rCh n p) (Or.inl rfl) y : (EWR n p).tz 2 y = 0)
  · exact (tzRb_zero n p (RS.rCh n p) (Or.inr (Or.inl rfl)) y : (EWR n p).tz 3 y = 0)
  · show WRowBT.tzRb n p (RS.rCh n p) t y = 0
    unfold WRowBT.tzRb
    rw [ite_eq_right (show ¬t = 0 by omega), ite_eq_right (show ¬t ≤ 3 by omega),
      ite_eq_right (show ¬t = 4 by omega), ite_eq_right (show ¬t = 5 by omega),
      ite_eq_right (show ¬t = 6 by omega), ite_eq_right (show ¬t = 7 by omega),
      ite_eq_right (show ¬t = 8 by omega)]

/-- The natural tables `7, 8, 9` and from `98` of `envWRD` are zero. -/
theorem tnD_zero (n p : ℕ) {t : ℕ} (ht : (7 ≤ t ∧ t < 10) ∨ 98 ≤ t) (y : ℕ) : (EWD n p).tn t y = 0 := by
  show YGen.RowDY.tnRDb n p (RS.rCh n p) t y = 0
  rw [YGen.RowDY.tnRDb_of n p _ (by omega) (by omega)]
  have h : WRowBT.tnRng n p (RS.rCh n p) t = 0 := by
    unfold WRowBT.tnRng
    rw [ite_eq_right (show ¬t = 0 by omega), ite_eq_right (show ¬t = 1 by omega),
      ite_eq_right (show ¬t ≤ 4 by omega), ite_eq_right (show ¬(10 ≤ t ∧ t < 98) by omega)]
  unfold WRowBT.tnRb
  rw [h, ite_eq_right (Nat.not_lt_zero y)]

/--  The integer tables `6, 7, 8` of `envWRD` are those of `envWRb` (`rfl`). -/
theorem tzD_dec (n p : ℕ) {t : ℕ} (ht : 6 ≤ t) (ht' : t ≤ 8) (i : ℕ) : (EWR n p).tz t i = (EWD n p).tz t i := by
  rcases (show t = 6 ∨ t = 7 ∨ t = 8 by omega) with rfl | rfl | rfl <;> rfl

/--  **the target `DecTabW` as a step for `envWRD`**: the integer tables `6, 7, 8` done. -/
theorem Step.decD (hDec : DecTabW) {g : ℕ} (hg : 4 ≤ g) {D : ℕ → Prop} (h14 : ¬ D (g + 14))
    (h16 : ¬ D (g + 16)) (h18 : ¬ D (g + 18)) :
    Step g (sig EWD g D) (sig EWD g (fun B => D B ∨ B = g + 14 ∨ B = g + 16 ∨ B = g + 18)) := by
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
    exact tzD_dec n p ht ht' i
  · have hB1 : B ≠ g + 14 := fun e => hBin (Or.inl e)
    have hB2 : B ≠ g + 16 := fun e => hBin (Or.inr (Or.inl e))
    have hB3 : B ≠ g + 18 := fun e => hBin (Or.inr (Or.inr e))
    rw [k3 B (by omega) hB1 hB2 hB3, h2 B hB hB' i]
    simp [sig, hB1, hB2, hB3]

/--  **The natural tables `10 … 9 + k` of `envWRD` one by one** (`Step.lvs` for `envWRD`). -/
theorem Step.lvsD {g : ℕ} {D0 : ℕ → Prop} (hD0 : ∀ B, g + 23 ≤ B → ¬ D0 B)
    (hlv : ∀ t, 10 ≤ t → t < 98 → TabW (fun n p i => ((EWD n p).tn t i : ℤ))) :
    ∀ k, k ≤ 88 → Step g (sig EWD g D0) (sig EWD g (fun B => D0 B ∨ Dlv g k B)) := by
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
        (fun n p i => (blk_tn' (EWD n p) (by omega) i).symm)))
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

/--  The arrays done by the pieces (`Dall` and the natural tables `5`, `6`: arrays `g + 13`, `g + 15`). -/
def DallD (g B : ℕ) : Prop :=
  B = g ∨ B = g + 1 ∨ B = g + 2 ∨ B = g + 3 ∨ B = g + 4 ∨ B = g + 5 ∨ B = g + 7 ∨ B = g + 9 ∨ B = g + 10 ∨
    B = g + 11 ∨ B = g + 12 ∨ B = g + 13 ∨ B = g + 15 ∨ B = g + 14 ∨ B = g + 16 ∨ B = g + 18 ∨ Dlv g 88 B

/--
 **The generator of `envWRD` from its pieces** at `BdG`, every `T ≥ 98`: the target `DecTabW` (integer
tables `6, 7, 8`) and one writer per other nonzero array of `envWRD`'s block.
-/
theorem genWRD_of_pieces (hDec : DecTabW)
    (hen : TabW (fun n p i => ((EWD n p).en i : ℤ)))
    (hez : TabWS (fun n p i => (EWD n p).ez i))
    (htz : ∀ t, t = 0 ∨ t = 1 ∨ t = 4 ∨ t = 5 → TabW (fun n p i => (EWD n p).tz t i))
    (htn : ∀ t, t ≤ 6 ∨ (10 ≤ t ∧ t < 98) → TabW (fun n p i => ((EWD n p).tn t i : ℤ))) :
    ∀ T, 98 ≤ T → ∀ g, 4 ≤ g → EnvGenZAB BdG (fun n p _ => EWD n p) g T := by
  intro T hT g hg
  have hS : Step g (fun _ _ _ _ => 0) (sig EWD g (DallD g)) := by
    rw [← sig_none EWD g]
    have s1 := Step.tab (E := EWD) (g := g) (A := g) (D := fun _ => False) hen le_rfl (by omega) (by simp)
      (fun n p i => (blk_en _ _ _).symm)
    have s2 := Step.tabS (E := EWD) (g := g) (A := g + 1) (A₁ := g + 20) (A₂ := g + 22) hez (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (D := fun B => False ∨ B = g) (by simp) (by simp) (by simp) (fun n p i => (blk_ez _ _ _).symm)
    have s3 := Step.tab (E := EWD) (g := g) (A := g + 2) (D := fun B => (False ∨ B = g) ∨ B = g + 1)
      (htz 0 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tz' _ (A := g + 2) (t := 0) (by omega) i).symm)
    have s4 := Step.tab (E := EWD) (g := g) (A := g + 3) (D := fun B => ((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2)
      (htn 0 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tn' _ (A := g + 3) (t := 0) (by omega) i).symm)
    have s5 := Step.tab (E := EWD) (g := g) (A := g + 4)
      (D := fun B => (((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3)
      (htz 1 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tz' _ (A := g + 4) (t := 1) (by omega) i).symm)
    have s6 := Step.tab (E := EWD) (g := g) (A := g + 5)
      (D := fun B => ((((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3) ∨ B = g + 4)
      (htn 1 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tn' _ (A := g + 5) (t := 1) (by omega) i).symm)
    have s7 := Step.tab (E := EWD) (g := g) (A := g + 7)
      (D := fun B => (((((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3) ∨ B = g + 4) ∨ B = g + 5)
      (htn 2 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tn' _ (A := g + 7) (t := 2) (by omega) i).symm)
    have s8 := Step.tab (E := EWD) (g := g) (A := g + 9)
      (D := fun B => ((((((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3) ∨ B = g + 4) ∨ B = g + 5) ∨
        B = g + 7)
      (htn 3 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tn' _ (A := g + 9) (t := 3) (by omega) i).symm)
    have s9 := Step.tab (E := EWD) (g := g) (A := g + 10)
      (D := fun B => (((((((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3) ∨ B = g + 4) ∨ B = g + 5) ∨
        B = g + 7) ∨ B = g + 9)
      (htz 4 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tz' _ (A := g + 10) (t := 4) (by omega) i).symm)
    have s10 := Step.tab (E := EWD) (g := g) (A := g + 11)
      (D := fun B => ((((((((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3) ∨ B = g + 4) ∨ B = g + 5) ∨
        B = g + 7) ∨ B = g + 9) ∨ B = g + 10)
      (htn 4 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tn' _ (A := g + 11) (t := 4) (by omega) i).symm)
    have s11 := Step.tab (E := EWD) (g := g) (A := g + 12)
      (D := fun B => (((((((((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3) ∨ B = g + 4) ∨ B = g + 5) ∨
        B = g + 7) ∨ B = g + 9) ∨ B = g + 10) ∨ B = g + 11)
      (htz 5 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tz' _ (A := g + 12) (t := 5) (by omega) i).symm)
    have s11b := Step.tab (E := EWD) (g := g) (A := g + 13)
      (D := fun B => ((((((((((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3) ∨ B = g + 4) ∨ B = g + 5) ∨
        B = g + 7) ∨ B = g + 9) ∨ B = g + 10) ∨ B = g + 11) ∨ B = g + 12)
      (htn 5 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tn' _ (A := g + 13) (t := 5) (by omega) i).symm)
    have s11c := Step.tab (E := EWD) (g := g) (A := g + 15)
      (D := fun B => (((((((((((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3) ∨ B = g + 4) ∨ B = g + 5) ∨
        B = g + 7) ∨ B = g + 9) ∨ B = g + 10) ∨ B = g + 11) ∨ B = g + 12) ∨ B = g + 13)
      (htn 6 (by simp)) (by omega) (by omega) (by simp) (fun n p i => (blk_tn' _ (A := g + 15) (t := 6) (by omega) i).symm)
    have s12 := Step.decD hDec hg
      (D := fun B => ((((((((((((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3) ∨ B = g + 4) ∨ B = g + 5) ∨
        B = g + 7) ∨ B = g + 9) ∨ B = g + 10) ∨ B = g + 11) ∨ B = g + 12) ∨ B = g + 13) ∨ B = g + 15)
      (by simp) (by simp) (by simp)
    have s13 := Step.lvsD (g := g)
      (D0 := fun B => (((((((((((((False ∨ B = g) ∨ B = g + 1) ∨ B = g + 2) ∨ B = g + 3) ∨ B = g + 4) ∨
        B = g + 5) ∨ B = g + 7) ∨ B = g + 9) ∨ B = g + 10) ∨ B = g + 11) ∨ B = g + 12) ∨ B = g + 13) ∨
        B = g + 15) ∨ (B = g + 14 ∨ B = g + 16 ∨ B = g + 18))
      (fun B hB => by simp only [false_or, not_or]; omega)
      (fun t h1 h2 => htn t (Or.inr ⟨h1, h2⟩)) 88 le_rfl
    refine Step.congrD (fun B => ?_) ((((((((((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans
      s7).trans s8).trans s9).trans s10).trans s11).trans s11b).trans s11c).trans s12).trans s13)
    unfold DallD; simp only [false_or]; tauto
  refine genOf hT hS (fun n p A hA hA' hnD i => ?_) (fun n p t ht i => YGen.RowDY.envWRD_zero n p _ t ht i)
  unfold DallD Dlv at hnD
  by_cases hpar : (A - g) % 2 = 0
  · rw [blk_tz' _ (t := (A - g - 2) / 2) (by omega)]
    exact tzD_zero n p (by omega) i
  · rw [blk_tn' _ (t := (A - g - 3) / 2) (by omega)]
    rw [tnD_zero n p (by omega) i]; rfl

end W11p

end D11G

end IBC

end LinearQuerySynthesis
