import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Iface3D
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.IfaceB
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Iface4D

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`pOpsW0 K₁ q Kh r β WT (refl (PrepA …)) [] t₁ t₂`, numbered by `ν = nuPc …` (column, `WT = MixW K₁ K₁`)
or `ν = nuPr …` (row, `WT = Fin K₁`) at the canonical numbering of stage `i + 1`, is made of: `onWs` on
`pOffW`, two lookups (`pTgtL`, `pTgtP`), `pSubWC0` and `lpXorC0` (lowered `lwordPermRC`: TwinLX's
`lpermCan` form, as `nuDtT`), `crC0` and `phC0` (`lwordActC`: Bennett circuits around a round
`roundW`), `nRιC` and `rυC` (`lwordPhaseC`), and one `xW` on the flag. Each part needs the tables
below: the `pt*` defs are generic in `WT` and `ν`; the statements are `NPITwin`s at `ν = νc`/`νr`
(column/row), and the two injectivity theorems.

* `lpermCan` tables (`ptSub`, `ptXor`): in the enumeration order of `TwinLX.LocW`, relabelled by
 `Sum.elim inW (Sum.inr ∘ pa)` as in IfaceB's `dtCX_eq` (`_eq` theorems must use the same).
* Bennett/phase tables (`ptCr*`, `ptPh*`, `ptNi*`, `ptRu*`): the inputs of TwinLX's `lwordPos_twin`
 (data wires `ofFn`, padding row by row `finRange`/`flatMap`, work wires `ofFn`), the output wires
 `ptPo` (`ofFn` of `poW`), and the scalars `ptScal`.
* round tables (`ptRwC`, `ptRwG`): TwinRC's `tblC`/`tblG` at `ρ = ν ∘ gψF (gwA …)`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW TwinRC TwinLX LX CopyW

noncomputable section

section Tables

variable (K₁ q Kh r β : ℕ) (WT : Type) [Fintype WT] [DecidableEq WT]
  (ν : XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β) → ℕ)






















end Tables

/-! ### The two numberings of stage `i + 1` -/

section Nu

variable (n p i : ℕ)

/-- The column preparation's numbering (`nuPc`). -/
noncomputable def νc : XWg (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) (Prm.K₁ n p)) (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) →
    ℕ :=
  nuPc (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
    (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl)

/-- The row preparation's numbering (`nuPr`). -/
noncomputable def νr : XWg (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Fin (Prm.K₁ n p)) (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) → ℕ :=
  nuPr (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
    (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl)

end Nu

/-- The two statements for a table: its column and row twins over `[n, p, i]`. -/
def tabs_stmt (fc fr : ℕ → ℕ → ℕ → List ℤ) : Prop :=
  NPITwin (fun n p i _ => fc n p i) ∧ NPITwin (fun n p i _ => fr n p i)

/-- `tabsOf F`: the twins of the table `F` at `ν = νc` (column, `WT = MixW K₁ K₁`) and at `ν = νr`
(row, `WT = Fin K₁`). -/
macro "tabsOfQ " F:ident : term =>
  `(tabs_stmt
    (fun n p i => $F (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (MixW (Prm.K₁ n p) (Prm.K₁ n p)) (νc n p i))
    (fun n p i => $F (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Fin (Prm.K₁ n p)) (νr n p i)))




end

end GenA2

end RS

end Refined

end LinearQuerySynthesis
