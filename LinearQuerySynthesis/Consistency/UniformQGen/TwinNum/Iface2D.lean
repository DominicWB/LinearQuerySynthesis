import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IDefs
import LinearQuerySynthesis.Consistency.UniformQGen.W3g.PermN

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Iface2D` (`gNT`, `pTgtT`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW Bin





/-! ### The numbering of the row permutation -/

section Perm

variable (n p i : ℕ)

/--
 **The label-exchange wires of the row permutation of stage `i + 1`**, numbered by `num` on
`WL n p (i + 1)` through `poolInl`, in the enumeration order of `PW (Fin K₁) pp ⊕ LX.LPDecA pp`
(the `gN` of `permX_num` at `permE`).
-/
noncomputable def gNT : List ℤ :=
  encL ((Enum.labels (PW (Fin (Prm.K₁ n p))
      (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) ⊕
      LX.LPDecA (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))).map
    fun w => (num : WL n p (i + 1) → ℕ) (poolInl
      (ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) (WRE n p i) (WPE n p) (Sum.inl (Sum.map id (pxDc (ιSE n p)) w)))))

/--
 **The lookup targets of the row permutation of stage `i + 1`** (the `tgtN` of `permX_num`
at `permE`), numbered as `gNT`.
-/
noncomputable def pTgtT : List ℤ :=
  encL (List.ofFn fun j => (num : WL n p (i + 1) → ℕ) (poolInl
    (ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p)
      (Sum.inl (pTgtL (Fin (Prm.K₁ n p))
        (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) j)))))

end Perm



end GenA2

end RS

end Refined

end LinearQuerySynthesis
