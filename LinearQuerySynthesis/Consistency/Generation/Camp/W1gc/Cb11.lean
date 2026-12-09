import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.Cb10

set_option autoImplicit false

/-!
**`envAt_cb`**: a state whose arrays hold `prmG` (array `g`), the three shared tables (`g + 2`, `g + 6`,
`g + 10`), the 116 level tables (`arrOf g idx`) and zero in every other array of the block meets
`EnvAt s g T (WCT.envCb n p (RS.rCh n p))` for every `T ≥ 290`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined W1jB W1ga

theorem not_arrOf (g A : ℕ) (h : ∀ idx < 116, arrOf g idx ≠ A) : ∀ idx < 116, A ≠ arrOf g idx :=
  fun idx hi he => h idx hi he.symm

set_option maxHeartbeats 1000000 in
theorem envAt_cb (n p g T : ℕ) (hT : 290 ≤ T) (t : St)
    (hg : ∀ i, t.arr g i = ((WCT.prmG n p (RS.rCh n p)).getD i 0 : ℤ))
    (hg2 : ∀ i, t.arr (g + 2) i = (AsmT.powL (WCT.BW n p (RS.rCh n p))).getD i 0)
    (hg6 : ∀ i, t.arr (g + 6) i = (AsmT.rreL (Prm.prec n p) (Prm.bB n p)).getD i 0)
    (hg10 : ∀ i, t.arr (g + 10) i = (AsmT.rimL (Prm.prec n p) (Prm.bB n p)).getD i 0)
    (hz : ∀ A, g ≤ A → A < g + 2 + 2 * T → A ≠ g → A ≠ g + 2 → A ≠ g + 6 → A ≠ g + 10 →
      (∀ idx < 116, arrOf g idx ≠ A) → ∀ i, t.arr A i = 0)
    (hit : ∀ idx < 116, ∀ i, t.arr (arrOf g idx) i = if i < Prm.J n then fT n p (kindOf idx) i else 0) :
    EnvAt t g T (WCT.envCb n p (RS.rCh n p)) := by
  refine ⟨fun i => hg i, fun i => ?_, fun t' ht i => ?_, fun t' ht i => WCT.envCb_zero n p _ t' (by omega) i⟩
  · rw [hz (g + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun idx hi h => by unfold arrOf at h; split_ifs at h <;> omega)]; rfl
  have htz : (WCT.envCb n p (RS.rCh n p)).tz t' i = WCT.tzCb n p (RS.rCh n p) t' i := rfl
  have htn : (WCT.envCb n p (RS.rCh n p)).tn t' i = WCT.tnC n p (RS.rCh n p) t' i := rfl
  rw [htz, htn]
  obtain ⟨q, ρ, hρ, rfl⟩ : ∃ q ρ, ρ < 4 ∧ t' = 4 * q + ρ := ⟨t' / 4, t' % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have zA : ∀ A, g ≤ A → A < g + 2 + 2 * T → A ≠ g → A ≠ g + 2 → A ≠ g + 6 → A ≠ g + 10 →
      (∀ idx, idx < 116 → arrOf g idx ≠ A) → t.arr A i = 0 := fun A a1 a2 a3 a4 a5 a6 a7 => hz A a1 a2 a3 a4 a5 a6 a7 i
  rcases (show ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 by omega) with rfl | rfl | rfl | rfl
  · -- even, t' = 4 q: the shared table 2 q, the natural table zero
    have h1 : WCT.tzCb n p (RS.rCh n p) (4 * q + 0) i = WCT.tabCb n p (RS.rCh n p) (2 * q) i := by
      show (if (4 * q + 0) % 2 = 0 then _ else _) = _
      rw [itT (by omega), show (4 * q + 0) / 2 = 2 * q by omega]
    have h2 : WCT.tnC n p (RS.rCh n p) (4 * q + 0) i = 0 := by
      show (if (4 * q + 0) % 2 = 0 then 0 else _) = _
      rw [itT (by omega)]
    rw [h1, h2]
    refine ⟨?_, ?_⟩
    · rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q by omega) with rfl | rfl | rfl | hq
      · rw [show g + 2 + 2 * (4 * 0 + 0) = g + 2 by omega, hg2]; rfl
      · rw [show g + 2 + 2 * (4 * 1 + 0) = g + 10 by omega, hg10]; rfl
      · rw [zA (g + 2 + 2 * (4 * 2 + 0)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun idx hi h => by unfold arrOf at h; split_ifs at h <;> omega)]
        exact (rimL_len_zero _ 1 i (by omega)).symm
      · rw [zA (g + 2 + 2 * (4 * q + 0)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun idx hi h => by unfold arrOf at h; split_ifs at h <;> omega)]
        obtain ⟨v, hv⟩ : ∃ v, 2 * q = v + 5 := ⟨2 * q - 5, by omega⟩
        rw [hv]; rfl
    · rw [zA (g + 3 + 2 * (4 * q + 0)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun idx hi h => by unfold arrOf at h; split_ifs at h <;> omega)]; rfl
  · -- t' = 4 q + 1: the integers and the numbers of the column-word prefix
    have h1 : WCT.tzCb n p (RS.rCh n p) (4 * q + 1) i =
        if i < Prm.J n then (ColT.zprms (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) i)).getD q 0 else 0 := by
      show (if (4 * q + 1) % 2 = 0 then _ else if i < Prm.J n then
        (if (4 * q + 1) % 4 = 1 then _ else _) else 0) = _
      rw [itF (show ¬ (4 * q + 1) % 2 = 0 by omega), itT (show (4 * q + 1) % 4 = 1 by omega), show (4 * q + 1) / 4 = q by omega]
    have h2 : WCT.tnC n p (RS.rCh n p) (4 * q + 1) i =
        if i < Prm.J n then (WCT.prmCB n p (RS.rCh n p) i).getD q 0 else 0 := by
      show (if (4 * q + 1) % 2 = 0 then 0 else if i < Prm.J n then
        (if (4 * q + 1) % 4 = 1 then _ else _) else 0) = _
      rw [itF (show ¬ (4 * q + 1) % 2 = 0 by omega), itT (show (4 * q + 1) % 4 = 1 by omega), show (4 * q + 1) / 4 = q by omega]
    rw [h1, h2]
    refine ⟨?_, ?_⟩
    · by_cases hq : q < 10
      · have ha : g + 2 + 2 * (4 * q + 1) = arrOf g (104 + q) := by unfold arrOf; split_ifs <;> omega
        rw [ha, hit (104 + q) (by omega) i]
        by_cases hi : i < Prm.J n
        · rw [itT hi, itT hi, fT_cz n p i q hq]
        · rw [itF hi, itF hi]
      · rw [zA (g + 2 + 2 * (4 * q + 1)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun idx hi h => by unfold arrOf at h; split_ifs at h <;> omega)]
        by_cases hi : i < Prm.J n
        · rw [itT hi, List.getD_eq_default _ _ (by simp [ColT.zprms]; omega)]
        · rw [itF hi]
    · by_cases hq : q < 73
      · have ha : g + 3 + 2 * (4 * q + 1) = arrOf g q := by unfold arrOf; rw [itT hq]; omega
        rw [ha, hit q (by omega) i]
        by_cases hi : i < Prm.J n
        · rw [itT hi, itT hi, fT_cb n p i q hq]
        · rw [itF hi, itF hi]; rfl
      · rw [zA (g + 3 + 2 * (4 * q + 1)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun idx hi h => by unfold arrOf at h; split_ifs at h <;> omega)]
        by_cases hi : i < Prm.J n
        · rw [itT hi, List.getD_eq_default _ _ (by rw [prmCB_length]; omega)]; rfl
        · rw [itF hi]; rfl
  · -- t' = 4 q + 2: the shared table 2 q + 1
    have h1 : WCT.tzCb n p (RS.rCh n p) (4 * q + 2) i = WCT.tabCb n p (RS.rCh n p) (2 * q + 1) i := by
      show (if (4 * q + 2) % 2 = 0 then _ else _) = _
      rw [itT (by omega), show (4 * q + 2) / 2 = 2 * q + 1 by omega]
    have h2 : WCT.tnC n p (RS.rCh n p) (4 * q + 2) i = 0 := by
      show (if (4 * q + 2) % 2 = 0 then 0 else _) = _
      rw [itT (by omega)]
    rw [h1, h2]
    refine ⟨?_, ?_⟩
    · rcases (show q = 0 ∨ q = 1 ∨ 2 ≤ q by omega) with rfl | rfl | hq
      · rw [show g + 2 + 2 * (4 * 0 + 2) = g + 6 by omega, hg6]; rfl
      · rw [zA (g + 2 + 2 * (4 * 1 + 2)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun idx hi h => by unfold arrOf at h; split_ifs at h <;> omega)]
        exact (rreL_len_zero _ 1 i (by omega)).symm
      · rw [zA (g + 2 + 2 * (4 * q + 2)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun idx hi h => by unfold arrOf at h; split_ifs at h <;> omega)]
        obtain ⟨v, hv⟩ : ∃ v, 2 * q + 1 = v + 5 := ⟨2 * q + 1 - 5, by omega⟩
        rw [hv]; rfl
    · rw [zA (g + 3 + 2 * (4 * q + 2)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun idx hi h => by unfold arrOf at h; split_ifs at h <;> omega)]; rfl
  · -- t' = 4 q + 3: the integers and the numbers of the rest of the level
    have h1 : WCT.tzCb n p (RS.rCh n p) (4 * q + 3) i =
        if i < Prm.J n then (WCT.zprmX n p (RS.rCh n p)).getD q 0 else 0 := by
      show (if (4 * q + 3) % 2 = 0 then _ else if i < Prm.J n then
        (if (4 * q + 3) % 4 = 1 then _ else _) else 0) = _
      rw [itF (show ¬ (4 * q + 3) % 2 = 0 by omega), itF (show ¬ (4 * q + 3) % 4 = 1 by omega), show (4 * q + 3) / 4 = q by omega]
    have h2 : WCT.tnC n p (RS.rCh n p) (4 * q + 3) i =
        if i < Prm.J n then (WCT.prmX n p (RS.rCh n p) i).getD q 0 else 0 := by
      show (if (4 * q + 3) % 2 = 0 then 0 else if i < Prm.J n then
        (if (4 * q + 3) % 4 = 1 then _ else _) else 0) = _
      rw [itF (show ¬ (4 * q + 3) % 2 = 0 by omega), itF (show ¬ (4 * q + 3) % 4 = 1 by omega), show (4 * q + 3) / 4 = q by omega]
    rw [h1, h2]
    refine ⟨?_, ?_⟩
    · by_cases hq : q < 2
      · have ha : g + 2 + 2 * (4 * q + 3) = arrOf g (114 + q) := by unfold arrOf; split_ifs <;> omega
        rw [ha, hit (114 + q) (by omega) i]
        by_cases hi : i < Prm.J n
        · rw [itT hi, itT hi, fT_cX n p i q hq]
        · rw [itF hi, itF hi]
      · rw [zA (g + 2 + 2 * (4 * q + 3)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun idx hi h => by unfold arrOf at h; split_ifs at h <;> omega)]
        by_cases hi : i < Prm.J n
        · rw [itT hi, List.getD_eq_default _ _ (by simp [WCT.zprmX]; omega)]
        · rw [itF hi]
    · by_cases hq : q < 31
      · have ha : g + 3 + 2 * (4 * q + 3) = arrOf g (73 + q) := by unfold arrOf; split_ifs <;> omega
        rw [ha, hit (73 + q) (by omega) i]
        by_cases hi : i < Prm.J n
        · rw [itT hi, itT hi, fT_cx n p i q hq]
        · rw [itF hi, itF hi]; rfl
      · rw [zA (g + 3 + 2 * (4 * q + 3)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun idx hi h => by unfold arrOf at h; split_ifs at h <;> omega)]
        by_cases hi : i < Prm.J n
        · rw [itT hi, List.getD_eq_default _ _ (by rw [prmX_length]; omega)]; rfl
        · rw [itF hi]; rfl

end W1gc

end IBC

end LinearQuerySynthesis

