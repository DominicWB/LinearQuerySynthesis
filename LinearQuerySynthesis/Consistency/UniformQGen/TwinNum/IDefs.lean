import LinearQuerySynthesis.Consistency.UniformQGen.W3h.Iface
import LinearQuerySynthesis.Consistency.UniformQGen.W3f.U5Port
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinDefs
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.IDefs

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IDefs` (`frOutT`, `frInT`, `gOutT`, `gInT`, `gSwT`, `NPITwin`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW

/-! ### The values -/

section Vals

variable (n p : ℕ)



/-- **The tested wires of the output port** (`frOutX w = false`), numbered in the enumeration of the
encoder wires, in the order of `Explicit.subList`. -/
noncomputable def frOutT : List ℤ :=
  encL ((Explicit.subList (fun w : EWXE n p => frOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) w = false)).map num)

/-- **The tested wires of the input port** (`frInX w = false`), numbered as `frOutT`. -/
noncomputable def frInT : List ℤ :=
  encL ((Explicit.subList (fun w : EWXE n p => frInX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) w = false)).map num)

variable (i : ℕ)

/-- **The numbering of the output-port test of stage `i + 1`**: the number (in `num` of the stage
wires `WL n p (i + 1)`) of each wire of `PortW nOut 0`, in the enumeration order of `PortW nOut 0`. -/
noncomputable def gOutT : List ℤ :=
  encL ((Enum.labels (PortW (nOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) 0)).map
      ((num : WL n p (i + 1) → ℕ) ∘ poolInl ∘
        ιEnc0 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
          (Prm.K₁ n p) (WRE n p i) (WPE n p) ∘
        gOut (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
          (Prm.K₁ n p) (WPE n p) (ιSE n p)))

/-- **The numbering of the input-port test of stage `i + 1`**, as `gOutT`. -/
noncomputable def gInT : List ℤ :=
  encL ((Enum.labels (PortW (nInX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) (Prm.K₁ n p))).map
      ((num : WL n p (i + 1) → ℕ) ∘ poolInl ∘
        ιEnc0 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
          (Prm.K₁ n p) (WRE n p i) (WPE n p) ∘
        gIn (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
          (Prm.K₁ n p) (WPE n p) (ιSE n p)))

/-- **The numbering of the binary exchange with the child of stage `i + 1`** (`chE n p i hi`), as
`gOutT`, in the enumeration order of `SwpW K₁`. -/
noncomputable def gSwT (hi : i ≤ Prm.J n) : List ℤ :=
  encL ((Enum.labels (SwpW (Prm.K₁ n p))).map
      ((num : WL n p (i + 1) → ℕ) ∘ poolInl ∘
        gSw (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
          (Prm.K₁ n p) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i) (WPE n p) (ιSE n p)
          (ciE n p i hi)))

end Vals

/-! ### The twins over `[n, p]` -/


/-- A twin over `[n, p, i]`, for the levels `i ≤ J`, writing `v n p i hi`. -/
def NPITwin (v : (n p i : ℕ) → i ≤ Prm.J n → List ℤ) : Prop :=
  ∃ (T : LProg) (C j : ℕ), ∀ (n p i : ℕ) (hi : i ≤ Prm.J n),
    IsTwin T 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)]) (fun _ _ => v n p i hi)
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

end GenA2

end RS

end Refined

end LinearQuerySynthesis
