import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowLevels
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.IfcD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsGenD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsRdEq
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.EnvRB
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowBX
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.WW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.EnvR
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.RowX
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.AEvalStmt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.AeTab
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.Comp
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.Steps
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.TabsA
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvRb
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.EnvRBb

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace W11p

open Exec Gen Gen.AE Gen.PrmC SLC Refined W1jB W1gd

export _root_.LinearQuerySynthesis.IBC.AFINRow (oFi_W)

theorem getD_succ_tail {L : List ℕ} (k : ℕ) : L.getD (k + 1) 0 = L.tail.getD k 0 := by
  cases L <;> simp

variable (n p r : ℕ)

export _root_.LinearQuerySynthesis.IBC.AFINRow (dec_tail)

export _root_.LinearQuerySynthesis.IBC.AFINRow (row_tail)

theorem c1_tail (i : ℕ) : (WRowBT.c1Nums n p r i).tail = (WRowT.c1Nums n p r i).tail := rfl

theorem c2_tail (i : ℕ) : (WRowBT.c2Nums n p r i).tail = (WRowT.c2Nums n p r i).tail := rfl

theorem blk_eq (i : ℕ) : WRowBT.blkNums n p r i = WRowT.blkNums n p r i := rfl

/-- **The level tables other than `10, 20, 70, 80` of `envWRD` are those of `envWRb`.** -/
theorem tnD_lv_eq {t : ℕ} (h1 : 10 ≤ t) (h2 : t < 98) (h10 : t ≠ 10) (h20 : t ≠ 20) (h70 : t ≠ 70)
    (h80 : t ≠ 80) (y : ℕ) : (EWD n p).tn t y = (EWR n p).tn t y := by
  show YGen.RowDY.tnRDb n p (RS.rCh n p) t y = WRowT.tnRb n p (RS.rCh n p) t y
  rw [YGen.RowDY.tnRDb_of n p _ (by omega) (by omega)]
  unfold WRowBT.tnRb WRowT.tnRb
  rw [WRowBT.tnRng_lv n p _ h1 h2, WRowT.tnRng_lv n p _ h1 h2]
  split_ifs with hy
  · rw [WRowBT.tnR_hi n p _ (by omega), WRowT.tnR_hi n p _ (by omega)]
    unfold WRowBT.tnN WRowT.tnN
    by_cases a20 : t < 20
    · rw [ite_eq_left a20, ite_eq_left a20, show t - 10 = (t - 11) + 1 by omega, getD_succ_tail, getD_succ_tail,
        dec_tail]
    · rw [ite_eq_right a20, ite_eq_right a20]
      by_cases a70 : t < 70
      · rw [ite_eq_left a70, ite_eq_left a70, show t - 20 = (t - 21) + 1 by omega, getD_succ_tail, getD_succ_tail,
          row_tail]
      · rw [ite_eq_right a70, ite_eq_right a70]
        by_cases a80 : t < 80
        · rw [ite_eq_left a80, ite_eq_left a80, show t - 70 = (t - 71) + 1 by omega, getD_succ_tail, getD_succ_tail,
            c1_tail]
        · rw [ite_eq_right a80, ite_eq_right a80]
          by_cases a90 : t < 90
          · rw [ite_eq_left a90, ite_eq_left a90, show t - 80 = (t - 81) + 1 by omega, getD_succ_tail,
              getD_succ_tail, c2_tail]
          · rw [ite_eq_right a90, ite_eq_right a90, blk_eq]
  · rfl

/-- **The four word-length tables of `envWRD`** (`10`, `70`, `80`: `WWrS - 1`; `20`: `WWrS`; levels `< J`). -/
theorem tnD_w (y : ℕ) :
    (EWD n p).tn 10 y = (if y < Prm.J n then WireRS.WWrS n p (RS.rCh n p) - 1 else 0) ∧
    (EWD n p).tn 20 y = (if y < Prm.J n then WireRS.WWrS n p (RS.rCh n p) else 0) ∧
    (EWD n p).tn 70 y = (if y < Prm.J n then WireRS.WWrS n p (RS.rCh n p) - 1 else 0) ∧
    (EWD n p).tn 80 y = (if y < Prm.J n then WireRS.WWrS n p (RS.rCh n p) - 1 else 0) := by
  have e : ∀ t, 10 ≤ t → t < 98 → (EWD n p).tn t y =
      if y < Prm.J n then WRowBT.tnN n p (RS.rCh n p) t y else 0 := fun t h1 h2 => by
    show YGen.RowDY.tnRDb n p (RS.rCh n p) t y = _
    rw [YGen.RowDY.tnRDb_of n p _ (by omega) (by omega)]
    unfold WRowBT.tnRb
    rw [WRowBT.tnRng_lv n p _ h1 h2]
    split_ifs with hy
    · exact WRowBT.tnR_hi n p _ (by omega) y
    · rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e _ (by norm_num) (by norm_num)] <;> rfl

/--  The word length minus one (the closed form). -/
ae_def wwE1 (n p : ℕ) : ([n, p, Prm.J n]) ↦
  (32 * WireR.tDw n p (RS.rCh n p) + 3 * (Prm.qQ n p + 14) + 34 + 2 * Prm.J n + 4 * Bin.OW.jW n +
    (4 * CfB.bP (RS.rCh n p) (Prm.bB n p) + 2 * RS.rCh n p + 3 * Prm.qQ n p + 3 * Prm.Kh n p + 62) + 64 - 1)
/--  The word length (the closed form). -/
ae_def wwE0 (n p : ℕ) : ([n, p, Prm.J n]) ↦
  (32 * WireR.tDw n p (RS.rCh n p) + 3 * (Prm.qQ n p + 14) + 34 + 2 * Prm.J n + 4 * Bin.OW.jW n +
    (4 * CfB.bP (RS.rCh n p) (Prm.bB n p) + 2 * RS.rCh n p + 3 * Prm.qQ n p + 3 * Prm.Kh n p + 62) + 64)
ae_def wwZ1 (n p : ℕ) : ([n, p, Prm.J n]) ↦
  (Nat.size (32 * WireR.tDw n p (RS.rCh n p) + 3 * (Prm.qQ n p + 14) + 34 + 2 * Prm.J n + 4 * Bin.OW.jW n +
    (4 * CfB.bP (RS.rCh n p) (Prm.bB n p) + 2 * RS.rCh n p + 3 * Prm.qQ n p + 3 * Prm.Kh n p + 62) + 64 - 1) + 2)
ae_def wwZ0 (n p : ℕ) : ([n, p, Prm.J n]) ↦
  (Nat.size (32 * WireR.tDw n p (RS.rCh n p) + 3 * (Prm.qQ n p + 14) + 34 + 2 * Prm.J n + 4 * Bin.OW.jW n +
    (4 * CfB.bP (RS.rCh n p) (Prm.bB n p) + 2 * RS.rCh n p + 3 * Prm.qQ n p + 3 * Prm.Kh n p + 62) + 64) + 2)
ae_def lJ (n p : ℕ) : ([n, p, Prm.J n]) ↦ (Prm.J n)

theorem wwE1_wf : wwE1.wf 1 ca0 = true := by decide
theorem wwE1_mx : wwE1.mx ca0 ≤ 25834817 := by decide
theorem wwE1_st : wwE1.st ca0 = (25834816, 1, 49181, 1) := by decide
theorem wwE1_scr : W1ga.scr wwE1 ≤ 4000 := by decide
theorem wwE0_wf : wwE0.wf 1 ca0 = true := by decide
theorem wwE0_mx : wwE0.mx ca0 ≤ 25834817 := by decide
theorem wwE0_st : wwE0.st ca0 = (25834816, 1, 49181, 1) := by decide
theorem wwE0_scr : W1ga.scr wwE0 ≤ 4000 := by decide
theorem wwZ1_wf : wwZ1.wf 1 ca0 = true := by decide
theorem wwZ1_mx : wwZ1.mx ca0 ≤ 25834817 := by decide
theorem wwZ1_scr : W1ga.scr wwZ1 ≤ 4000 := by decide
theorem wwZ0_wf : wwZ0.wf 1 ca0 = true := by decide
theorem wwZ0_mx : wwZ0.mx ca0 ≤ 25834817 := by decide
theorem wwZ0_scr : W1ga.scr wwZ0 ≤ 4000 := by decide
theorem lJ_wf : lJ.wf 1 ca0 = true := by decide
theorem lJ_mx : lJ.mx ca0 ≤ 25834817 := by decide
theorem lJ_st : lJ.st ca0 = (1, 1, 1, 1) := by decide
theorem lJ_scr : W1ga.scr lJ ≤ 4000 := by decide
theorem at0_scr : W1ga.scr (AE.atom 0) ≤ 4000 := by decide

theorem wwE1_val' (n p : ℕ) : wwE1.eval [n, p, Prm.J n] = WireRS.WWrS n p (RS.rCh n p) - 1 := by
  rw [wwE1_val, D12.W12d.WWrS_eq]

theorem wwE0_val' (n p : ℕ) : wwE0.eval [n, p, Prm.J n] = WireRS.WWrS n p (RS.rCh n p) := by
  rw [wwE0_val, D12.W12d.WWrS_eq]

theorem wwZ1_val' (n p : ℕ) : wwZ1.eval [n, p, Prm.J n] = (WireRS.WWrS n p (RS.rCh n p) - 1).size + 2 := by
  rw [wwZ1_val, D12.W12d.WWrS_eq]

theorem wwZ0_val' (n p : ℕ) : wwZ0.eval [n, p, Prm.J n] = (WireRS.WWrS n p (RS.rCh n p)).size + 2 := by
  rw [wwZ0_val, D12.W12d.WWrS_eq]

export _root_.LinearQuerySynthesis.IBC.AFINRow (at0_ok)

export _root_.LinearQuerySynthesis.IBC.AFINRow (tab_w1)

export _root_.LinearQuerySynthesis.IBC.AFINRow (tab_w0)

theorem cast_ite (c : Prop) [Decidable c] (a : ℕ) : (((if c then a else 0 : ℕ)) : ℤ) = if c then (a : ℤ) else 0 := by
  split_ifs <;> rfl

/-- **The four word-length tables of `envWRD` have writers.** -/
theorem tab_lvW {t : ℕ} (ht : t = 10 ∨ t = 20 ∨ t = 70 ∨ t = 80) :
    TabW (fun n p i => ((EWD n p).tn t i : ℤ)) := by
  rcases ht with rfl | rfl | rfl | rfl
  · have e : (fun n p i => ((EWD n p).tn 10 i : ℤ)) =
        fun n p i => if i < Prm.J n then (((WireRS.WWrS n p (RS.rCh n p) - 1 : ℕ) : ℕ) : ℤ) else 0 := by
      funext n p i; rw [(tnD_w n p i).1, cast_ite]
    rw [e]; exact tab_w1
  · have e : (fun n p i => ((EWD n p).tn 20 i : ℤ)) =
        fun n p i => if i < Prm.J n then (((WireRS.WWrS n p (RS.rCh n p) : ℕ) : ℕ) : ℤ) else 0 := by
      funext n p i; rw [(tnD_w n p i).2.1, cast_ite]
    rw [e]; exact tab_w0
  · have e : (fun n p i => ((EWD n p).tn 70 i : ℤ)) =
        fun n p i => if i < Prm.J n then (((WireRS.WWrS n p (RS.rCh n p) - 1 : ℕ) : ℕ) : ℤ) else 0 := by
      funext n p i; rw [(tnD_w n p i).2.2.1, cast_ite]
    rw [e]; exact tab_w1
  · have e : (fun n p i => ((EWD n p).tn 80 i : ℤ)) =
        fun n p i => if i < Prm.J n then (((WireRS.WWrS n p (RS.rCh n p) - 1 : ℕ) : ℕ) : ℤ) else 0 := by
      funext n p i; rw [(tnD_w n p i).2.2.2, cast_ite]
    rw [e]; exact tab_w1

/-- **`W1ge.wRbLevelTabs` (`WRbLevelTabs` for `envWRb`) transfers to all level tables of `envWRD`**: the 84
tables without the word length by `tnD_lv_eq`, the four with it by `tab_lvW`. -/
theorem levelTabs_of (h : ∀ t, 10 ≤ t → t < 98 → TabW (fun n p i => ((EWR n p).tn t i : ℤ))) :
    ∀ t, 10 ≤ t → t < 98 → TabW (fun n p i => ((EWD n p).tn t i : ℤ)) := by
  intro t h1 h2
  by_cases hw : t = 10 ∨ t = 20 ∨ t = 70 ∨ t = 80
  · exact tab_lvW hw
  · have e : (fun n p i => ((EWD n p).tn t i : ℤ)) = (fun n p i => ((EWR n p).tn t i : ℤ)) := by
      funext n p i; rw [tnD_lv_eq n p h1 h2 (by omega) (by omega) (by omega) (by omega) i]
    rw [e]; exact h t h1 h2

end W11p

end D11G

end IBC

end LinearQuerySynthesis
