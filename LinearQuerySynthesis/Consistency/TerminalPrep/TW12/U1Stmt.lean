import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.LayT
import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.U1Defs
import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.Tables
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW TwinRC TwinLX LX CopyW

noncomputable section

/-! ### The statements -/

theorem ptOffT_twin : tabT ptOff := by
  exact TW12.ptOffT_twin

theorem ptTgLT_twin : tabT ptTgL := by
  exact TW12.ptTgLT_twin

theorem ptTgPT_twin : tabT ptTgP := by
  exact TW12.ptTgPT_twin

theorem ptSubT_twin : tabT ptSub := by
  exact TW12.ptSubT_twin

theorem ptXorT_twin : tabT ptXor := by
  exact TW12.ptXorT_twin

theorem ptCrDT_twin : tabT ptCrD := by
  exact TW12.ptCrDT_twin

theorem ptCrPT_twin : tabT ptCrP := by
  exact TW12.ptCrPT_twin

theorem ptCrWT_twin : tabT ptCrW := by
  exact TW12.ptCrWT_twin

theorem ptPoT_twin : tabT ptPo := by
  exact TW12.ptPoT_twin

theorem ptPhDT_twin : tabT ptPhD := by
  exact TW12.ptPhDT_twin

theorem ptPhPT_twin : tabT ptPhP := by
  exact TW12.ptPhPT_twin

theorem ptPhWT_twin : tabT ptPhW := by
  exact TW12.ptPhWT_twin

theorem ptRwCT_twin : tabT ptRwC := by
  exact TW12.ptRwCT_twin

theorem ptRwGT_twin : tabT ptRwG := by
  exact TW12.ptRwGT_twin

theorem ptNiDT_twin : tabT ptNiD := by
  exact TW12.ptNiDT_twin

theorem ptNiPT_twin : tabT ptNiP := by
  exact TW12.ptNiPT_twin

theorem ptNiWT_twin : tabT ptNiW := by
  exact TW12.ptNiWT_twin

theorem ptRuDT_twin : tabT ptRuD := by
  exact TW12.ptRuDT_twin

theorem ptRuPT_twin : tabT ptRuP := by
  exact TW12.ptRuPT_twin

theorem ptRuWT_twin : tabT ptRuW := by
  exact TW12.ptRuWT_twin

theorem ptScalT_twin : tabT ptScal := by
  exact TW12.ptScalT_twin

/-- **The mixed exchange table** of the terminal (`νTM` in the enumeration order of `LocW`). -/
theorem mixT_twin : NPTwin fun n p =>
    encL ((Enum.labels (TwinLX.LocW
      (LX.lpMixWd (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (Prm.K₁ n p) 0)
      (pMixN (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (Prm.K₁ n p) 0) 1
      (LX.lpMixG (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (Prm.K₁ n p) 0
        (tLX (Prm.K₁ n p))))).map (νTM n p)) := by
  exact TW12.mixT_twin

/-- **Injectivity** of the two numberings (TwinRC's `roundW_twin` needs `ρ = νTP ∘ gψF …` injective). -/
theorem νTP_inj : type_of% @_root_.LinearQuerySynthesis.Refined.RS.GenA2.TW12.νTP_injective :=
  @_root_.LinearQuerySynthesis.Refined.RS.GenA2.TW12.νTP_injective

end

end GenA2

end RS

end Refined

end LinearQuerySynthesis
