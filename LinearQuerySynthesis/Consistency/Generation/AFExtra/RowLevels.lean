import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowPieces

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.AFINRow
open Exec Gen Gen.AE Gen.PrmC SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1gd
theorem pdR_W (n p W W' i o : ℕ) :
    ∀ j, (AddrR.dP n p W i).pdR o j = (AddrR.dP n p W' i).pdR o j
  | 0 => rfl
  | j + 1 => by
    rw [DecC.DPar.pdR, DecC.DPar.pdR, Gen.PrmC.oRd_W n p i W W' j]
    rfl

/-- **The round tables of `envWRBb` are those of `envWRb`.** -/
theorem tnD_rd_eq (n p : ℕ) {t : ℕ} (h2 : 2 ≤ t) (h4 : t ≤ 4) (y : ℕ) : (EWB n p).tn t y = (EWR n p).tn t y := by
  show WRowBT.tnRb n p (RS.rCh n p) t y = WRowT.tnRb n p (RS.rCh n p) t y

  unfold WRowBT.tnRb WRowT.tnRb
  rw [WRowBT.tnRng_rd n p _ h2 h4, WRowT.tnRng_rd n p _ h2 h4]
  split_ifs with hy
  · rcases (show t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl
    · show (WRowBT.Dl n p _ (y / (Prm.L n p + 2))).oRd (y % (Prm.L n p + 2)) =
        (WRowT.Dl n p _ (y / (Prm.L n p + 2))).oRd (y % (Prm.L n p + 2))
      exact Gen.PrmC.oRd_W n p _ _ _ _
    · rfl
    · show (WRowBT.Dl n p _ (y / (Prm.L n p + 2))).pdR (WireR.oDe n p _ (y / (Prm.L n p + 2)))
          (y % (Prm.L n p + 2)) =
        (WRowT.Dl n p _ (y / (Prm.L n p + 2))).pdR (WireR.oDe n p _ (y / (Prm.L n p + 2)))
          (y % (Prm.L n p + 2))
      exact pdR_W n p _ _ _ _ _
  · rfl

/--  **`WRbRoundTabs` (for `envWRb`) gives the round tables of `envWRBb`.** -/
theorem roundTabs_of (h : ∀ t, 2 ≤ t → t ≤ 4 → TabW (fun n p i => ((EWR n p).tn t i : ℤ))) :
    ∀ t, 2 ≤ t → t ≤ 4 → TabW (fun n p i => ((EWB n p).tn t i : ℤ)) := by
  intro t h2 h4
  have e : (fun n p i => ((EWB n p).tn t i : ℤ)) = (fun n p i => ((EWR n p).tn t i : ℤ)) := by
    funext n p i; rw [tnD_rd_eq n p h2 h4 i]
  rw [e]; exact h t h2 h4

open Exec Gen Gen.AE Gen.PrmC SLC Refined W1jB W1gd

/-! ### The level numbers -/

theorem oFi_W (n p W W' i o : ℕ) : (AddrR.dP n p W i).oFi o = (AddrR.dP n p W' i).oFi o := by
  show (AddrR.dP n p W i).oR0 o + (AddrR.dP n p W i).oRd (Prm.L n p + 1) =
    (AddrR.dP n p W' i).oR0 o + (AddrR.dP n p W' i).oRd (Prm.L n p + 1)
  rw [Gen.PrmC.oRd_W n p i W W']
  rfl

theorem getD_succ_tail {L : List ℕ} (k : ℕ) : L.getD (k + 1) 0 = L.tail.getD k 0 := by
  cases L <;> simp

variable (n p r : ℕ)

theorem dec_tail (i : ℕ) : (WRowBT.decNums n p r i).tail = (WRowT.decNums n p r i).tail := by
  simp only [WRowBT.decNums, WRowT.decNums, List.tail_cons]
  rw [oFi_W n p (WireRS.WWrS n p r) (WireR.WWr n p r)]
  rfl

theorem row_tail (i : ℕ) : (WRowBT.rowNums n p r i).tail = (WRowT.rowNums n p r i).tail := by
  have h1 : (WRowBT.Dl n p r i).oFi (WireR.oDe n p r i) = (WRowT.Dl n p r i).oFi (WireR.oDe n p r i) :=
    oFi_W n p _ _ i _
  simp only [WRowBT.rowNums, WRowT.rowNums, RowT.prms, List.tail_cons, DecC.DPar.pSd, DecC.DPar.oU,
    DecC.DPar.pOk, DecC.DPar.oCu, h1]
  rfl

theorem c1_tail (i : ℕ) : (WRowBT.c1Nums n p r i).tail = (WRowT.c1Nums n p r i).tail := rfl

theorem c2_tail (i : ℕ) : (WRowBT.c2Nums n p r i).tail = (WRowT.c2Nums n p r i).tail := rfl

theorem blk_eq (i : ℕ) : WRowBT.blkNums n p r i = WRowT.blkNums n p r i := rfl

/-- **The level tables other than `10, 20, 70, 80` of `envWRBb` are those of `envWRb`.** -/
theorem tnD_lv_eq {t : ℕ} (h1 : 10 ≤ t) (h2 : t < 98) (h10 : t ≠ 10) (h20 : t ≠ 20) (h70 : t ≠ 70)
    (h80 : t ≠ 80) (y : ℕ) : (EWB n p).tn t y = (EWR n p).tn t y := by
  show WRowBT.tnRb n p (RS.rCh n p) t y = WRowT.tnRb n p (RS.rCh n p) t y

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

/-- **The four word-length tables of `envWRBb`** (`10`, `70`, `80`: `WWrS - 1`; `20`: `WWrS`; levels `< J`). -/
theorem tnD_w (y : ℕ) :
    (EWB n p).tn 10 y = (if y < Prm.J n then WireRS.WWrS n p (RS.rCh n p) - 1 else 0) ∧
    (EWB n p).tn 20 y = (if y < Prm.J n then WireRS.WWrS n p (RS.rCh n p) else 0) ∧
    (EWB n p).tn 70 y = (if y < Prm.J n then WireRS.WWrS n p (RS.rCh n p) - 1 else 0) ∧
    (EWB n p).tn 80 y = (if y < Prm.J n then WireRS.WWrS n p (RS.rCh n p) - 1 else 0) := by
  have e : ∀ t, 10 ≤ t → t < 98 → (EWB n p).tn t y =
      if y < Prm.J n then WRowBT.tnN n p (RS.rCh n p) t y else 0 := fun t h1 h2 => by
    show WRowBT.tnRb n p (RS.rCh n p) t y = _

    unfold WRowBT.tnRb
    rw [WRowBT.tnRng_lv n p _ h1 h2]
    split_ifs with hy
    · exact WRowBT.tnR_hi n p _ (by omega) y
    · rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e _ (by norm_num) (by norm_num)] <;> rfl

/-!  ### Writers of the four word-length tables (`aeTab`) -/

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

/-- The copy entry `g x i = x`: within `size x + 2` bits. -/
theorem at0_ok (u i : ℕ) : (AE.atom 0).Lt [u, i] (u.size + 2) ∧ (AE.atom 0).eval [u, i] = u := by
  refine ⟨?_, rfl⟩
  show u < 2 ^ (u.size + 2)
  exact (Nat.lt_size_self u).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- **The tables `WWrS - 1` on the levels `< J`** (tables `10`, `70`, `80` of `envWRBb`). -/
theorem tab_w1 : TabW (fun n p i => if i < Prm.J n then (((WireRS.WWrS n p (RS.rCh n p) - 1 : ℕ) : ℕ) : ℤ) else 0) :=
  aeTab wwE1 wwZ1 lJ (.atom 0) (fun n p => WireRS.WWrS n p (RS.rCh n p) - 1) (fun n p => Prm.J n) (fun x _ => x)
    (2000 * 25834817) (2000 * 1) (2000 * 25834816) wwE1_val' wwZ1_val' (fun n p => lJ_val n p)
    (lt_of_static0 wwE1 wwE1_wf wwE1_mx) (lt_of_static0 wwZ1 wwZ1_wf wwZ1_mx) (lt_of_static0 lJ lJ_wf lJ_mx)
    (fun n p => by rw [← lJ_val n p]; exact le_of_static0 lJ lJ_st n p)
    (fun n p => by rw [← wwE1_val' n p]; exact le_of_static0 wwE1 wwE1_st n p)
    (fun n p i _ => at0_ok _ i) wwE1_scr wwZ1_scr lJ_scr at0_scr

/-- **The table `WWrS` on the levels `< J`** (table `20` of `envWRBb`). -/
theorem tab_w0 : TabW (fun n p i => if i < Prm.J n then (((WireRS.WWrS n p (RS.rCh n p) : ℕ) : ℕ) : ℤ) else 0) :=
  aeTab wwE0 wwZ0 lJ (.atom 0) (fun n p => WireRS.WWrS n p (RS.rCh n p)) (fun n p => Prm.J n) (fun x _ => x)
    (2000 * 25834817) (2000 * 1) (2000 * 25834816) wwE0_val' wwZ0_val' (fun n p => lJ_val n p)
    (lt_of_static0 wwE0 wwE0_wf wwE0_mx) (lt_of_static0 wwZ0 wwZ0_wf wwZ0_mx) (lt_of_static0 lJ lJ_wf lJ_mx)
    (fun n p => by rw [← lJ_val n p]; exact le_of_static0 lJ lJ_st n p)
    (fun n p => by rw [← wwE0_val' n p]; exact le_of_static0 wwE0 wwE0_st n p)
    (fun n p i _ => at0_ok _ i) wwE0_scr wwZ0_scr lJ_scr at0_scr

theorem cast_ite (c : Prop) [Decidable c] (a : ℕ) : (((if c then a else 0 : ℕ)) : ℤ) = if c then (a : ℤ) else 0 := by
  split_ifs <;> rfl

/-- **The four word-length tables of `envWRBb` have writers.** -/
theorem tab_lvW {t : ℕ} (ht : t = 10 ∨ t = 20 ∨ t = 70 ∨ t = 80) :
    TabW (fun n p i => ((EWB n p).tn t i : ℤ)) := by
  rcases ht with rfl | rfl | rfl | rfl
  · have e : (fun n p i => ((EWB n p).tn 10 i : ℤ)) =
        fun n p i => if i < Prm.J n then (((WireRS.WWrS n p (RS.rCh n p) - 1 : ℕ) : ℕ) : ℤ) else 0 := by
      funext n p i; rw [(tnD_w n p i).1, cast_ite]
    rw [e]; exact tab_w1
  · have e : (fun n p i => ((EWB n p).tn 20 i : ℤ)) =
        fun n p i => if i < Prm.J n then (((WireRS.WWrS n p (RS.rCh n p) : ℕ) : ℕ) : ℤ) else 0 := by
      funext n p i; rw [(tnD_w n p i).2.1, cast_ite]
    rw [e]; exact tab_w0
  · have e : (fun n p i => ((EWB n p).tn 70 i : ℤ)) =
        fun n p i => if i < Prm.J n then (((WireRS.WWrS n p (RS.rCh n p) - 1 : ℕ) : ℕ) : ℤ) else 0 := by
      funext n p i; rw [(tnD_w n p i).2.2.1, cast_ite]
    rw [e]; exact tab_w1
  · have e : (fun n p i => ((EWB n p).tn 80 i : ℤ)) =
        fun n p i => if i < Prm.J n then (((WireRS.WWrS n p (RS.rCh n p) - 1 : ℕ) : ℕ) : ℤ) else 0 := by
      funext n p i; rw [(tnD_w n p i).2.2.2, cast_ite]
    rw [e]; exact tab_w1

/--
 **`WRbLevelTabs` (for `envWRb`, the unit) gives all level tables of `envWRBb`**: the 84
tables without the word length by `tnD_lv_eq`, the four with it by `tab_lvW`.
-/
theorem levelTabs_of (h : ∀ t, 10 ≤ t → t < 98 → TabW (fun n p i => ((EWR n p).tn t i : ℤ))) :
    ∀ t, 10 ≤ t → t < 98 → TabW (fun n p i => ((EWB n p).tn t i : ℤ)) := by
  intro t h1 h2
  by_cases hw : t = 10 ∨ t = 20 ∨ t = 70 ∨ t = 80
  · exact tab_lvW hw
  · have e : (fun n p i => ((EWB n p).tn t i : ℤ)) = (fun n p i => ((EWR n p).tn t i : ℤ)) := by
      funext n p i; rw [tnD_lv_eq n p h1 h2 (by omega) (by omega) (by omega) (by omega) i]
    rw [e]; exact h t h1 h2


end LinearQuerySynthesis.IBC.AFINRow
