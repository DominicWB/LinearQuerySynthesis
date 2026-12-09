import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsGenD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsRdEq
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsWidthD
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowBX
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.EnvR
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.Comp
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.Steps
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Bounds
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Exprs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Final
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Gen4
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Static
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Tabs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvRb

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace W11ai

open Exec Gen Gen.AE Gen.PrmC SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin W1jB W1gd W1ge

/--  **`size (tt j + 1)`** over the 25 registers of the block (`rd3E` for `tt j`). -/
def rd5E : AE := .size (.add rd3E (.lit 1))

theorem rd5E_val (n p y i j oc r1 r2 : ℕ) :
    rd5E.eval (b25 n p y i j oc r1 r2) = Nat.size ((PrmC.dP0 n p i).tt j + 1) := by
  show Nat.size (rd3E.eval (b25 n p y i j oc r1 r2) + 1) = _
  rw [rd3E_val]

set_option maxRecDepth 100000 in
theorem f_rd5 : rd5E.wf 1 caS = true ∧ rd5E.mx caS ≤ 256 ∧
    rdLen.ops + rdI.ops + rdJ.ops + rd5E.ops + rdUpd.ops ≤ 4000 := by decide

/-- **`envWRD`'s natural table `5`** (`bR (t_j)` of the rounds of the decoders). -/
theorem tab_tn5D : TabW (fun n p i => ((W11p.EWD n p).tn 5 i : ℤ)) := by
  have h := rdTab rd5E
    (fun n p y => Nat.size ((PrmC.dP0 n p (y / (Prm.L n p + 2))).tt (y % (Prm.L n p + 2)) + 1))
    (fun n p y _ => rd5E_val n p y _ _ _ _ _) f_rd5.1 f_rd5.2.1 f_rd5.2.2
  have e : (fun n p i => ((W11p.EWD n p).tn 5 i : ℤ)) = (fun n p y => if y < Prm.J n * (Prm.L n p + 2) then
      ((Nat.size ((PrmC.dP0 n p (y / (Prm.L n p + 2))).tt (y % (Prm.L n p + 2)) + 1) : ℕ) : ℤ) else 0) := by
    funext n p y
    have h3 : y < Prm.J n * (Prm.L n p + 2) →
        (W11p.EWD n p).tn 3 y = (PrmC.dP0 n p (y / (Prm.L n p + 2))).tt (y % (Prm.L n p + 2)) := by
      intro hy
      rw [W11p.tnD_rd_eq n p (t := 3) (by norm_num) (by norm_num) y]
      show WRowT.tnRb n p (RS.rCh n p) 3 y = _
      unfold WRowT.tnRb
      rw [WRowT.tnRng_rd n p _ (by norm_num) (by norm_num), ite_eq_left hy]
      rfl
    rw [W11p.tn5_eq]
    by_cases hy : y < Prm.J n * (Prm.L n p + 2)
    · simp only [ite_eq_left hy, h3 hy]
    · simp only [ite_eq_right hy, Nat.cast_zero]
  rw [e]; exact h

/--
 **`bS` of the decoder of level `i + 1`** over the block (`s (i + 1)` is atom `17`), without the wide number
`s 2^{L+1} + L` (`bS_size`).
-/
ae_def bsE (n p y i j oc r1 r2 : ℕ) : (b25 n p y i j oc r1 r2) ↦
  (if Prm.s n (i + 1) = 0 then Nat.size (Prm.L n p) else Nat.size (Prm.s n (i + 1)) + (Prm.L n p + 1))

set_option maxRecDepth 100000 in
theorem f_bs : bsE.wf 1 caS = true ∧ bsE.mx caS ≤ 256 ∧
    lvLen.ops + lvI.ops + lvJ.ops + bsE.ops + lvUpd.ops ≤ 4000 := by decide

/-- The entry of table `6` at level `y + 1`. -/
def F6 (n p y : ℕ) : ℕ :=
  if Prm.s n (y + 1) = 0 then Nat.size (Prm.L n p) else Nat.size (Prm.s n (y + 1)) + (Prm.L n p + 1)

/-- **`envWRD`'s natural table `6`** (`bS` of the decoders of the levels). -/
theorem tab_tn6D : TabW (fun n p i => ((W11p.EWD n p).tn 6 i : ℤ)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := f_lv
  obtain ⟨b1, b2, b3⟩ := f_bs
  have h := tabGen (fun _ _ => 1) F6 lvLen lvI lvJ bsE lvUpd false (fun _ _ => le_rfl) (fun n p => by omega)
    (fun _ _ _ => rfl) (fun n p y => lvI_val n p y) (fun n p y => lvJ_val n p y) (fun n p => lvLen_val n p)
    (fun n p y _ => by rw [blkY_one]; exact bsE_val n p y y 0 _ _ 0)
    (fun n p y _ => lvUpd_val n p y _ _ _ _)
    (fun n p y hy => ltG le_rfl (by omega) hy lvI a1 a2) (fun n p y hy => ltG le_rfl (by omega) hy lvJ a3 a4)
    (fun n p => ltB (atomsOK4b n p) lvLen a7 a8)
    (fun n p y hy => ltY le_rfl (by omega) hy bsE b1 b2)
    (fun n p y hy => ltY le_rfl (by omega) hy lvUpd a5 a6) b3
  have e : (fun n p i => ((W11p.EWD n p).tn 6 i : ℤ)) = (fun n p y => if y < Prm.J n * 1 then
      ((F6 n p y : ℕ) : ℤ) else 0) := by
    funext n p y
    have hs : (WRowBT.Dl n p (RS.rCh n p) y).s = Prm.s n (y + 1) := rfl
    rw [W11p.tn6_eq, Nat.mul_one, hs]
    unfold F6
    by_cases hy : y < Prm.J n
    · simp only [ite_eq_left hy]
    · simp only [ite_eq_right hy, Nat.cast_zero]
  rw [e]; exact h

/-- **`wRDWidthTabs`**: `envWRD`'s natural tables `5` and `6` have writers (`tab_tn5D`, `tab_tn6D`). -/
theorem wRDWidthTabs : ∀ t, 5 ≤ t → t ≤ 6 → TabW (fun n p i => ((W11p.EWD n p).tn t i : ℤ)) := fun t h5 h6 => by
  rcases (show t = 5 ∨ t = 6 by omega) with rfl | rfl
  · exact tab_tn5D
  · exact tab_tn6D

end W11ai

end D11G

end IBC

end LinearQuerySynthesis
