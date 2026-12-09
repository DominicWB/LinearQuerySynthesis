import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bs.LayerMath
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.KitP
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5z.DivKit

set_option autoImplicit false

/-!
# B3L: list programs for `RecordTerminalBatch.layer`

* `rangeP`: `[b0, W]` -> `encL (List.range' b0 W)`.
* `repP`: `[z, W]` -> `encL (List.replicate W z)`.
* `pinsP`: `[d, z, b0, aF, wF, aA, wA, W, k]` -> `encL (flat W 3 (data d a z b0 F A k))`.
* `layerP TPAY TLK`: `layArgs` -> `encGtL (layer a Q B b (data d a z b0 F A) (d + 1))`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5bs

open IBC IBC.LP IBC.LP.W5al

/-- `[b0, W]`: `encL (List.range' b0 W)`. -/
def rangeP : LProg := .loop (.var 1) (.bind .add (.var 0) (.var 2) (.out (.var 3)))

/-- `[z, W]`: `encL (List.replicate W z)`. -/
def repP : LProg := .loop (.var 1) (.out (.var 0))

/-- Field 0 of `pinsP`: `WiredScreen.resize (F k) W` at `[d, z, b0, aF, wF, aA, wA, W, k]`. -/
def pin0P : LProg :=
  .bind .mul (.var 8) (.var 4)
    (.bind .add (.var 3) (.var 9)
      (resizeP.call 3 11 [.var 10, .var 4, .var 7]))

/-- Field 1 of `pinsP`: `if k < d then resize (F (k+1)) W else range' b0 W`. -/
def pin1P : LProg :=
  .bind .lt (.var 8) (.var 0)
    (.ite (.var 9)
      (.bind .add (.var 8) (.lit 1)
        (.bind .mul (.var 10) (.var 4)
          (.bind .add (.var 3) (.var 11)
            (resizeP.call 3 13 [.var 12, .var 4, .var 7]))))
      (rangeP.call 2 10 [.var 2, .var 7]))

/-- Field 2 of `pinsP`: `if k < d then resize (A k) W else replicate W z`. -/
def pin2P : LProg :=
  .bind .lt (.var 8) (.var 0)
    (.ite (.var 9)
      (.bind .mul (.var 8) (.var 6)
        (.bind .add (.var 5) (.var 10)
          (resizeP.call 3 12 [.var 11, .var 6, .var 7])))
      (repP.call 2 10 [.var 1, .var 7]))

/-- `[d, z, b0, aF, wF, aA, wA, W, k]`: `encL (flat W 3 (data d a z b0 F A k))`. -/
def pinsP : LProg := .seq pin0P (.seq pin1P pin2P)

/-- One loop iteration of `layerP` at depth 22 (level 21 is `k`). -/
def layerStepP (TLK : LProg) : LProg :=
  .bind .mul (.var 21) (.var 20)
    (.bind .add (.var 5) (.var 22)
      (matP 24 (shiftP (pinsP.call 9 24 [.var 1, .var 4, .var 6, .var 7, .var 8, .var 9, .var 10, .var 12, .var 21]) 24 1)
        (TLK.call 5 27 [.var 23, .var 26, .var 24, .var 17, .var 18])))

/-- `layArgs` (11 params): `11: 1000*a`, `12: W`, `13: 3*W`, `14: d+1`,
`15..17: |G|, -, aG`, `18: |code|`, `19: 3*W + |code|`, `20: cost`. -/
def layerP (TPAY TLK : LProg) : LProg :=
  .bind .mul (.var 0) (.lit 1000)
    (.bind .add (.var 11) (.lit 604)
      (.bind .mul (.var 12) (.lit 3)
        (.bind .add (.var 1) (.lit 1)
          (matP 15 (shiftP (TPAY.call 3 15 [.var 0, .var 2, .var 3]) 15 1)
            (.bind .div (.var 15) (.lit 3)
              (.bind .add (.var 13) (.var 18)
                (.bind .add (.var 19) (.lit 1)
                  (.loop (.var 14) (layerStepP TLK)))))))))

end W5bs

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
