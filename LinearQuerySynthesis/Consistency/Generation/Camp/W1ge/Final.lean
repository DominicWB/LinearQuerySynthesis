import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Tabs

set_option autoImplicit false

/-! Supporting definitions and lemmas (`getD_eval`, `f_lv`, `lvE_ops`, `lvE_wfB`, `lvE_get`, `blkY_one`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ge

open Exec Gen Gen.AE Gen.PrmC SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin W1jB W1gd

theorem getD_eval (as : List ℕ) : ∀ (es : List AE) (k : ℕ),
    (es.getD k (.lit 0)).eval as = (es.map (AE.eval as)).getD k 0
  | [], k => by simp; rfl
  | e :: es, 0 => by simp
  | e :: es, k + 1 => by simp only [List.getD_cons_succ, List.map_cons]; exact getD_eval as es k

set_option maxRecDepth 100000 in
theorem f_lv : lvI.wf 1 caS = true ∧ lvI.mx caS ≤ 256 ∧ lvJ.wf 1 caS = true ∧ lvJ.mx caS ≤ 256 ∧
    lvUpd.wf 1 caS = true ∧ lvUpd.mx caS ≤ 256 ∧ lvLen.wf 1 ca4b = true ∧ lvLen.mx ca4b ≤ 1048576 := by decide

set_option maxRecDepth 100000 in
theorem lvE_ops : (lvE.map AE.ops).foldr Max.max 0 ≤ 445 ∧ lvLen.ops + lvI.ops + lvJ.ops + lvUpd.ops ≤ 1000 := by
  decide

set_option maxRecDepth 100000 in
theorem lvE_wfB : wfL 1 caB lvE = true ∧ mxL caB lvE ≤ 1048576 := by decide

theorem lvE_get (k : ℕ) : (lvE.getD k (.lit 0)).ops ≤ 445 ∧ (lvE.getD k (.lit 0)).wf 1 caB = true ∧
    (lvE.getD k (.lit 0)).mx caB ≤ 1048576 := by
  by_cases hk : k < lvE.length
  · rw [List.getD_eq_getElem _ _ hk]
    have hm := List.getElem_mem hk
    exact ⟨(_root_.LinearQuerySynthesis.IBC.W1z.le_foldr_max _ _ (List.mem_map_of_mem hm)).trans lvE_ops.1, mem_wf lvE_wfB.1 hm,
      mem_mx lvE_wfB.2 hm⟩
  · rw [List.getD_eq_default _ _ (by omega)]
    exact ⟨Nat.zero_le _, rfl, by decide⟩

theorem blkY_one (n p y : ℕ) : blkY n p 1 y = b25 n p y y 0 (WireR.oc n p (RS.rCh n p) y) (PrmC.oRdL n p y) 0 := by
  simp only [blkY, Nat.div_one, Nat.mod_one]; rfl

/-- **`envWRb`'s natural table `t`, `10 ≤ t < 98`** (the numbers of the levels). -/
theorem lvTab (t : ℕ) (ht1 : 10 ≤ t) (ht2 : t < 98) : TabW (fun n p i => ((EWR n p).tn t i : ℤ)) := by
  obtain ⟨g1, g2, g3⟩ := lvE_get (t - 10)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := f_lv
  have hops := lvE_ops.2
  have h := tabGen (fun _ _ => 1) (fun n p y => (lv88 n p y).getD (t - 10) 0) lvLen lvI lvJ
    (lvE.getD (t - 10) (.lit 0)) lvUpd true (fun _ _ => le_rfl) (fun n p => by omega) (fun _ _ _ => rfl)
    (fun n p y => lvI_val n p y) (fun n p y => lvJ_val n p y) (fun n p => lvLen_val n p)
    (fun n p y _ => by rw [blkY_one, getD_eval, lvE_val])
    (fun n p y _ => lvUpd_val n p y _ _ _ _)
    (fun n p y hy => ltG le_rfl (by omega) hy lvI a1 a2) (fun n p y hy => ltG le_rfl (by omega) hy lvJ a3 a4)
    (fun n p => ltB (atomsOK4b n p) lvLen a7 a8)
    (fun n p y hy => by
      rw [blkY_one]; exact ltB (atomsOK_lv (by omega)) _ g2 g3)
    (fun n p y hy => ltY le_rfl (by omega) hy lvUpd a5 a6) (by omega)
  have e : (fun n p i => ((EWR n p).tn t i : ℤ)) = (fun n p y => if y < Prm.J n * 1 then
      (((lv88 n p y).getD (t - 10) 0 : ℕ) : ℤ) else 0) := by
    funext n p y
    show ((WRowT.tnRb n p (RS.rCh n p) t y : ℕ) : ℤ) = _
    unfold WRowT.tnRb
    rw [WRowT.tnRng_lv n p _ ht1 ht2, Nat.mul_one, WRowT.tnR_hi n p _ (by omega), lv_tn n p y t ht1 ht2]
    split_ifs <;> rfl
  rw [e]; exact h

/-! ### Round and level table writers (`wRbRoundTabs`, `wRbLevelTabs`) -/

/--  **`WRbRoundTabs`** (natural tables `2, 3, 4` of `envWRb`). -/
theorem wRbRoundTabs : WRbRoundTabs := fun t h2 h4 => by
  rcases (show t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl
  · exact tab_tn2
  · exact tab_tn3
  · exact tab_tn4

/--  **`WRbLevelTabs`** (natural tables `10 … 97` of `envWRb`). -/
theorem wRbLevelTabs : WRbLevelTabs := fun t h1 h2 => lvTab t h1 h2

/-- **`GenWRb` from the target `DecTabW`, `RootTabW` and the field table alone.** -/
theorem genWRb_of_field (hDec : DecTabW) (hRoot : RootTabW) (h5 : WRbFieldTab) : GenWRb :=
  genWRb_of' hDec hRoot h5 wRbRoundTabs wRbLevelTabs

end W1ge

end IBC

end LinearQuerySynthesis

