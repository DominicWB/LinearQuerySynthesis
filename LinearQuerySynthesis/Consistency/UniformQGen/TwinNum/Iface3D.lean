import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Iface2D
import LinearQuerySynthesis.Consistency.UniformQGen.W3f.U5Prep
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.IfaceB

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
**The numberings of the preparations, the exchanges and the degree test of stage `i + 1`** (`pOpsW_num`, `colPX_num`, `rowOpsX_num`, `g4X_num` at the canonical numbering `ν = num ∘ poolInl` of the
stage wires `WL n p (i + 1)`), as tables encoded by `encL`:

* `nuPcT`, `nuPrT`: `nuPc`, `nuPr` at that `ν`, in the enumeration order of their domains
 `XWg … (MixW K₁ K₁) (PrepA …)` and `XWg … (Fin K₁) (PrepA …)`;
* `nuMxT`, `nuDcT`, `nuDtT`: `nuMx`, `nuDc`, `nuDt` at that `ν`, composed with the relabelling
 `Sum.elim inW Sum.inr` of TwinLX's canonical form (`lpMixC_eq`, `lpDecC_eq`, `dtCX_eq` at the
 identity pool map; `inW` = `LX.lpMixIn`, `LX.lpDecIn`, `dtInX1`), in the enumeration order of
 `TwinLX.LocW` (the order `TwinLX.lpermCan_twin` reads).

Here `pp = ppW K₁ qQ Kh rCh (D + 3)`, `ℓ = ⌈log₂(L + 1)⌉` and the stage parameters are those of
`chE`/`permE` (`mb = K₁`, `nR = fieldDeg n`, `Wch = WRE n p i`, `WP = WPE n p`, `ιS = ιSE n p`). All as
`NPITwin`s over `[n, p, i]`, `i ≤ J`.

The companion module `P_TW11A.lean:23` proves **the powers of two** `2^t`, `t ≤ estar L` (`pw2_twin`, an `NPTwin` over `[n, p]`, distinct from this module's local tables `nuPcT`, `nuMxT`, `nuPrT`, `nuDcT`, `nuDtT`): the constants of
the let-program templates of the degree test and the mixed exchange.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW

section Nu

variable (n p i : ℕ)

/-- **The numbers of the column preparation's wires of stage `i + 1`** (`nuPc` at `ν = num ∘ poolInl`),
in the enumeration order of `XWg … (MixW K₁ K₁) (PrepA …)`. -/
noncomputable def nuPcT : List ℤ :=
  encL ((Enum.labels (XWg (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (MixW (Prm.K₁ n p) (Prm.K₁ n p))
      (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))).map
    (nuPc (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl)))

/-- **The numbers of the mixed exchange's wires of stage `i + 1`** (`nuMx`), relabelled to the canonical
local wires (`lpMixC_eq`), in the enumeration order of `TwinLX.LocW`. -/
noncomputable def nuMxT : List ℤ :=
  encL ((Enum.labels (TwinLX.LocW
      (LX.lpMixWd (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (Prm.K₁ n p) (Prm.K₁ n p))
      (pMixN (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (Prm.K₁ n p) (Prm.K₁ n p)) 1
      (LX.lpMixG (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (Prm.K₁ n p) (Prm.K₁ n p) (Nat.clog 2 (Prm.L n p + 1))))).map
    (nuMx (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl) ∘
      (Sum.elim (LX.lpMixIn (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
          (Prm.K₁ n p) (Prm.K₁ n p)) Sum.inr :
        TwinLX.LocW
          (LX.lpMixWd (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
            (Prm.K₁ n p) (Prm.K₁ n p))
          (pMixN (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
            (Prm.K₁ n p) (Prm.K₁ n p)) 1
          (LX.lpMixG (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
            (Prm.K₁ n p) (Prm.K₁ n p) (Nat.clog 2 (Prm.L n p + 1))) → _)))

/-- **The numbers of the row preparation's wires of stage `i + 1`** (`nuPr`), as `nuPcT`. -/
noncomputable def nuPrT : List ℤ :=
  encL ((Enum.labels (XWg (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Fin (Prm.K₁ n p))
      (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))).map
    (nuPr (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl)))

/-- **The numbers of the label exchange's wires of stage `i + 1`** (`nuDc`), relabelled to the canonical
local wires (`lpDecC_eq`), in the enumeration order of `TwinLX.LocW`. -/
noncomputable def nuDcT : List ℤ :=
  encL ((Enum.labels (TwinLX.LocW
      ((ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)).K₁ + 2)
      (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)).K₁ 2
      (LX.lpDecG (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))))).map
    (nuDc (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl) ∘
      (Sum.elim (LX.lpDecIn (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
          Sum.inr :
        TwinLX.LocW
          ((ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)).K₁ + 2)
          (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)).K₁ 2
          (LX.lpDecG (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))) → _)))

/-- **The numbers of the degree test's wires of stage `i + 1`** (`nuDt`), relabelled to the canonical
local wires (`dtCX_eq`), in the enumeration order of `TwinLX.LocW`. -/
noncomputable def nuDtT : List ℤ :=
  encL ((Enum.labels (TwinLX.LocW (estar (Prm.L n p) + Prm.K₁ n p + 4)
      (estar (Prm.L n p) + Prm.K₁ n p + 1) 1 (LX.ldtG (estar (Prm.L n p)) (Prm.K₁ n p)))).map
    (nuDt (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl) ∘
      (Sum.elim (dtInX1 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
          (fieldDeg n) (Prm.K₁ n p)) Sum.inr :
        TwinLX.LocW (estar (Prm.L n p) + Prm.K₁ n p + 4) (estar (Prm.L n p) + Prm.K₁ n p + 1) 1
          (LX.ldtG (estar (Prm.L n p)) (Prm.K₁ n p)) → _)))

end Nu







end GenA2

end RS

end Refined

end LinearQuerySynthesis
