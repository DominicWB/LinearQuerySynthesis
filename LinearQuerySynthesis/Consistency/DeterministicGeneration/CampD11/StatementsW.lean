import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements

/-!
# The row stage `WireRD.circRD`, the circuit `WireD.oracleCircD`, Eq. (H.33)

the cubic compiler cost analysis in Appendix H (subsec:cubic-bits). The row stage with the bit-level decoder
`DecC.DPar.LevD` (`CampD11.Statements`), the generic four-slot assembly `oracleCircG` (`oracleCircB` is an instance, `rfl`), `oracleCircD` with the new row slot, its value (`= oracleCircB`'s),
its table (A.9), Eq. (H.33) term by term, and Theorem A.2's classical clauses.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

/-! ## The row stage with the Boolean-block decoder (`WireRD.circRD`) -/

namespace WireRD

open SLC SLC.WExp XC Exec Bin YC

section Params

variable (n p r : ℕ)

/--
 The block of level `i + 1`: `WireRB.blkWB` with `LevD` for `LevB` (the other entries as word
entries).
-/
def blkWD (W i : ℕ) : List YE :=
  [XE.e (WireR.vrE n p r W i), XE.e (WireR.mrE n p r i), XE.e (WireR.arE n p r i),
      XE.e (WireR.qrE n p r i)].map YE.x ++
    ((AddrR.dP n p W i).LevD (WireR.gB n p r i) (WireR.oDe n p r i) ++
      (WireRS.rowBS n p r W i ++ [XE.e (WireR.selE n p r W i)]).map YE.x)

/-- The blocks of the levels below `i`. -/
def blksWD (W : ℕ) : ℕ → List YE
  | 0 => []
  | i + 1 => blksWD W i ++ blkWD n p r W i

/--  **The program of the row stage with the Boolean-block decoder** (`progRB`, decoders replaced). -/
def progRD : List YE :=
  [XE.e (WireR.preN n p r), XE.e (WireR.preM n p r), XE.e (WireR.preA n p r)].map YE.x ++
    (blksWD n p r (WireRS.WWrS n p r) (Prm.J n) ++ [YE.x (XE.e (WireR.finE n p r))])

/--  **The circuit of the row stage with the Boolean-block decoder**, at the word length `WWrS`. -/
def circRD : List Gt :=
  ywcirc (WireRS.WWrS n p r) (WireR.nIn n p r) (yletsProg (WireR.nIn n p r) (progRD n p r))

/-- The output word of variable `u`. -/
def outWRD (u : ℕ) : List ℕ :=
  ywout (WireRS.WWrS n p r) (WireR.nIn n p r) (yletsProg (WireR.nIn n p r) (progRD n p r))
    (yletsReg (WireR.nIn n p r) (progRD n p r) u)

end Params

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}


end WireRD

/-! ## The assembly: generic four slots, `oracleCircD` -/

namespace WireD

open SLC SLC.WExp XC Exec Bin WireB

section Full

variable (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))

/--
 The row stage with the Boolean-block decoder, as a slot (same inputs, word length and output variable
as `rowSlot`).
-/
def rowSlotD : Slot :=
  ⟨WireRD.circRD n p r, WireR.srcR n p r, WireRS.WWrS n p r, WireR.nIn n p r,
    WireRD.outWRD n p r (WireR.outR n p r)⟩

variable (T C R Q : Slot)

/-- The start of the fourth slot. -/
noncomputable def bQG : ℕ := bR n p r Uin T C + (gS n p r Uin R (bR n p r Uin T C)).length
/-- The first wire after the four slots. -/
noncomputable def bXG : ℕ := bQG n p r Uin T C R + (gS n p r Uin Q (bQG n p r Uin T C R)).length

/--
 **The assembled circuit with four slots** (`oracleCircB` with the row and permutation stages as
slots `R`, `Q`): the first stage, the slots, the sum of their four output bits.
-/
noncomputable def oracleCircG : BCirc (OW.width n p r) where
  gates := WireM.gates1 n p r Uin ++ (gS n p r Uin T (WireM.base2 n p r Uin) ++
    (gS n p r Uin C (bC n p r Uin T) ++ (gS n p r Uin R (bR n p r Uin T C) ++
      (gS n p r Uin Q (bQG n p r Uin T C R) ++
        [Gt.xor (oS n p r Uin T (WireM.base2 n p r Uin)) (oS n p r Uin C (bC n p r Uin T)),
          Gt.xor (bXG n p r Uin T C R Q) (oS n p r Uin R (bR n p r Uin T C)),
          Gt.xor (bXG n p r Uin T C R Q + 1) (oS n p r Uin Q (bQG n p r Uin T C R))]))))
  out := bXG n p r Uin T C R Q + 2


/-- **The classical circuit of Theorem A.2 with the Boolean-block decoder (`oracleCircD`)**: `oracleCircG`
with `rowSlotD`, instantiated at `WireBA.termSlotA` and `WireBA.colSlotA`. -/
noncomputable def oracleCircD : BCirc (OW.width n p r) :=
  oracleCircG n p r Uin T C (rowSlotD n p r) (permSlot n p r)

end Full

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}


end WireD


namespace BitEval

open SLC Gen Exec RandomSubcubic Bin


end BitEval

end Refined

end LinearQuerySynthesis
