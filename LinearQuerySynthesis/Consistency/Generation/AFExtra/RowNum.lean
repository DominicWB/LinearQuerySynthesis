import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Final
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.RootTab
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Rt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Poly
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.WW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.EnvRBbB
import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EnvA2
import LinearQuerySynthesis.Refined.GenParH

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.AFINRow
open Exec Gen Gen.AE Gen.PrmC SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1gd
aeL_def enED (n p : ℕ) : ([n, p, Prm.J n, Prm.d₀ n]) ↦
  [32 * WireR.tDw n p (RS.rCh n p) + 3 * (Prm.qQ n p + 14) + 34 + 2 * Prm.J n + 4 * Bin.OW.jW n +
      (4 * CfB.bP (RS.rCh n p) (Prm.bB n p) + 2 * RS.rCh n p + 3 * Prm.qQ n p + 3 * Prm.Kh n p + 62) + 64 - 1,
    Prm.J n, Prm.L n p, Prm.K₁ n p, WireR.KMr n p (RS.rCh n p),
    WireR.nIn n p (RS.rCh n p), WireR.cWBw n p (RS.rCh n p),
    Prm.qQ n p + WireR.K2r n p (RS.rCh n p) + Prm.K₁ n p, Prm.qQ n p, Prm.bB n p,
    Prm.L n p * fieldDeg n * (2 ^ n - Prm.d₀ n),
    (2 ^ n - Prm.d₀ n) * ((2 ^ n - Prm.d₀ n) + 1) * fieldDeg n,
    (2 ^ n - Prm.d₀ n) * ((2 ^ n - Prm.d₀ n) + 1) * fieldDeg n * fieldDeg n]

theorem enED_wf : wfL 1 caD enED = true := by decide
theorem enED_mx : mxL caD enED ≤ 400000 := by decide
theorem enED_scr : W1ga.scrL enED ≤ 4000 := by decide
theorem enED_len : enED.length ≤ 40 := by decide

/-- `WRowBT.sB n = WRowT.sB n` (`rfl`), so `WRowBT.sB n = 2^n - Prm.d₀ n` by `sB_eq`. -/
theorem sB_eqB (n : ℕ) : WRowBT.sB n = 2 ^ n - Prm.d₀ n :=
  (show WRowBT.sB n = WRowT.sB n from rfl).trans (sB_eq n)

theorem prmsR_eqD (n p : ℕ) :
    enED.map (AE.eval [n, p, Prm.J n, Prm.d₀ n]) = WRowBT.prmsR n p (RS.rCh n p) := by
  rw [enED_val]
  simp only [WRowBT.prmsR, WRowBT.S6, WRowBT.S7, WRowBT.S8, sB_eqB, D12.W12d.WWrS_eq]

/-- **`envWRBb`'s numbers.** -/
theorem tab_enD : TabW (fun n p i => (((WRowBT.envWRBb n p (RS.rCh n p)).en i : ℕ) : ℤ)) := by
  have h := numTab enED (fun n p => WRowBT.prmsR n p (RS.rCh n p)) (2000 * 400000) enED_len prmsR_eqD
    (fun n p e he => by
      obtain ⟨hw, hm⟩ := mem_static enED enED_wf enED_mx e he
      have h := lt_of_static (Prm.Tb_pos n p) (atomsD n p) (D := 1) (K := 400000) (by decide) e hw hm
      have e1 : 400000 * Prm.Tb n p ^ 1 + 2 = 2000 * 400000 * (n + p + 1) + 2 := by unfold Prm.Tb; ring
      rw [e1] at h; exact h)
    enED_scr
  exact h


end LinearQuerySynthesis.IBC.AFINRow
