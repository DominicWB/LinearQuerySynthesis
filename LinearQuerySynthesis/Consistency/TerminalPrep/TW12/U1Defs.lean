import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.TrmCore
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.IfaceP
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Iface4D
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinLibD
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
The column preparation of the terminal (`RS.tPrepOpsX`, TrmIface's `PrepLeaf`) is
`pOpsW K₁ Kh β (MixW K₁ 0) tpPrX (lpMixC pp K₁ 0 (tLX K₁) 1 D tpMxX) t₁ t₂` mapped by `ιTX`; numbered by
TrmIface's `νT` it is (`pOpsW_num`, `lpMixC_num`; TwinLX `lpMixC_eq`) the canonical preparation
numbered by **`νTP n p = νT ∘ ιTX ∘ Sum.map (Sum.map id tpPrX) id`** (`= νT ∘ ιTX ∘ xwE tpPrX`), and
the canonical mixed exchange numbered by **`νTM n p = νT ∘ ιTX ∘ Sum.inl ∘ Sum.elim lpMixIn (Sum.inr ∘ tpMxX)`**
on TwinLX's local wires `LocW`.

The tables (each an `NPTwin` over `[n, p]`, TwinNum's form) (see `νTP`, `νTM`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW TwinRC TwinLX LX CopyW

noncomputable section

/-- **The numbering of the terminal preparation's wires**: `νT` through `ιTX`, the preparation's ancillas
in the terminal pool by `tpPrX`. -/
def νTP (n p : ℕ) : XWg (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) → ℕ :=
  νT n p ∘ ιTX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) ∘
    Sum.map (Sum.map id (tpPrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) id

/-- **The numbering of the terminal's mixed exchange**, on TwinLX's local wires: the data wires by
`lpMixIn`, the ancillas in the terminal pool by `tpMxX`. -/
def νTM (n p : ℕ) :
    TwinLX.LocW (LX.lpMixWd (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (Prm.K₁ n p) 0)
      (pMixN (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (Prm.K₁ n p) 0) 1
      (LX.lpMixG (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (Prm.K₁ n p) 0
        (tLX (Prm.K₁ n p))) → ℕ :=
  νT n p ∘ ιTX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) ∘ Sum.inl ∘
    Sum.elim (LX.lpMixIn (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (Prm.K₁ n p) 0)
      (Sum.inr ∘ tpMxX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))

/-- `tabT F`: the twin over `[n, p]` of the table `F` at `WT = MixW K₁ 0`, `ν = νTP n p`. -/
macro "tabT " F:ident : term =>
  `(NPTwin (fun n p => $F (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (MixW (Prm.K₁ n p) 0) (νTP n p)))


end

end GenA2

end RS

end Refined

end LinearQuerySynthesis
