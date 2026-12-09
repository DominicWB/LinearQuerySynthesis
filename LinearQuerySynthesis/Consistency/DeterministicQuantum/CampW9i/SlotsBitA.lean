import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9i.TermBitA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.RowW
import LinearQuerySynthesis.Consistency.PromiseA2WireFull
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.ColBlkA
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefBlkA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.OracleA
import LinearQuerySynthesis.Consistency.PromiseA2WirePermO
import LinearQuerySynthesis.Consistency.PromiseA2WireRowO
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW

/-!
# Four-slot parity assembly for the amplitude oracle (`slotsA_bit_of`)

`slotsA_bit_of` proves that on every address under `AddrP.AdmW`, the parity of the four stage outputs
(`WireTA.GTA`, `WireCA.GCA`, `WireRS.GRS`, and `WireQ.GQ`) equals `Bin.OWA.oracleBitWireA`, combining:

* the terminal stage (`WireTAv.term_bitA'`, `WireTAv.term_zeroA` in `CampW9i.TermBitA`);
* the row stage (`WireRS.GRS_out_w`, `WireR.row_bit_w`, `WireR.row_zero_w`) and permutation stage
  (`WireQ.perm_bit_w`, `WireQ.perm_zero_w`);
* the column-stage and row/permutation hypotheses `hcol`, `hcz`, and `hrp` (discharged in
  `DeterministicQuantum.Camp.D9.Statements` to yield `WireBA.slotsA_bit`).
-/

open scoped Matrix Matrix.Norms.L2Operator


namespace LinearQuerySynthesis

namespace Refined

namespace WireTAv

open SLC SLC.WExp XC Exec Bin ChainC WireT

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

/--  **The four slots compute the new oracle on every address**. -/
theorem slotsA_bit_of (hA : AddrP.AdmW n p Uin) (a : Fin (OW.width n p r) → ZMod 2)
    (hcol : 1 ≤ OW.depthW a → OW.depthW a ≤ Prm.J n → ((OW.kindW a : ℕ) = 0 ∨
      (OW.kindW a : ℕ) = 1 ∨ (OW.kindW a : ℕ) = 4 ∨ (OW.kindW a : ℕ) = 5) →
      Bin.OWA.oracleBitWireA n p r Uin a =
        ((WireCA.GCA n p r Uin a (WireCA.outCA n p r) : ℤ) : ZMod 2))
    (hcz : ¬ (1 ≤ OW.depthW a ∧ OW.depthW a ≤ Prm.J n ∧ ((OW.kindW a : ℕ) = 0 ∨
      (OW.kindW a : ℕ) = 1 ∨ (OW.kindW a : ℕ) = 4 ∨ (OW.kindW a : ℕ) = 5)) →
      WireCA.GCA n p r Uin a (WireCA.outCA n p r) = 0)
    (hrp : 2 ≤ (OW.kindW a : ℕ) → (OW.kindW a : ℕ) ≠ 4 → (OW.kindW a : ℕ) ≠ 5 →
      Bin.OWA.oracleBitWireA n p r Uin a = OW.oracleBitWire n p r Uin a) :
    ((WireTA.GTA n p r Uin a (WireTA.outTA n p r) : ℤ) : ZMod 2) +
        ((WireCA.GCA n p r Uin a (WireCA.outCA n p r) : ℤ) : ZMod 2) +
        ((WireRS.GRS n p r Uin a (WireR.outR n p r) : ℤ) : ZMod 2) +
        ((WireQ.GQ n p r Uin a (WireQ.outq n p) : ℤ) : ZMod 2) =
      Bin.OWA.oracleBitWireA n p r Uin a := by
  rw [WireRS.GRS_out_w hA a]
  have hk8 : (OW.kindW a : ℕ) < 8 := (OW.kindW a).2
  by_cases h0 : OW.depthW a = 0
  · rw [← term_bitA' a hA h0, hcz (by omega), WireR.row_zero_w a hA (by omega),
      WireQ.perm_zero_w a hA (by omega)]
    simp
  · rw [term_zeroA a hA h0, Int.cast_zero, zero_add]
    by_cases hJ : OW.depthW a ≤ Prm.J n
    · obtain ⟨i, hi⟩ : ∃ i, OW.depthW a = i + 1 := ⟨OW.depthW a - 1, by omega⟩
      have hiJ : i < Prm.J n := by omega
      rcases (show ((OW.kindW a : ℕ) = 0 ∨ (OW.kindW a : ℕ) = 1 ∨ (OW.kindW a : ℕ) = 4 ∨
          (OW.kindW a : ℕ) = 5) ∨ ((OW.kindW a : ℕ) = 2 ∨ (OW.kindW a : ℕ) = 3) ∨
          ((OW.kindW a : ℕ) = 6 ∨ (OW.kindW a : ℕ) = 7) by omega) with hc | hc | hc
      · rw [← hcol (by omega) hJ hc, WireR.row_zero_w a hA (by omega),
          WireQ.perm_zero_w a hA (by omega)]
        simp
      · rw [hcz (by omega), ← WireR.row_bit_w a hA hiJ hi hc, WireQ.perm_zero_w a hA (by omega),
          hrp (by omega) (by omega) (by omega)]
        simp
      · rw [hcz (by omega), WireR.row_zero_w a hA (by omega), ← WireQ.perm_bit_w a hA hiJ hi hc,
          hrp (by omega) (by omega) (by omega)]
        simp
    · rw [hcz (by omega), WireR.row_zero_w a hA (by omega), WireQ.perm_zero_w a hA (by omega)]
      unfold Bin.OWA.oracleBitWireA
      rw [ite_eq_right hJ]
      simp

end WireTAv

end Refined

end LinearQuerySynthesis
