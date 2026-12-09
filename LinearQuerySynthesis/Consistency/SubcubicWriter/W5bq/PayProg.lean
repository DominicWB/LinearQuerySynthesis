import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bq.PayMath
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5z.DivProg

set_option autoImplicit false

/-!
# B3P: the list programs for `RecordTerminalPayload`

* `payEnc1`, `payEnc2`, `payEnc3`, `payEncP`: three-piece TwinLX encoding and assembled program for the zeroed payload expression (196 integers).
* `payBitsBody`, `payBitsP`: the patch bits `payBits a Q B = wbits (width a) [payload (width a) a Q B]`.
* `payCodeP TWC TP`: compile zeroed payload circuit (`TWC`) and patch its constant gates (`TP`).
* `payOutP TLO`: extract the register word `3` (`RecordTerminalPayload.out a Q B`) via `TLO`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5bq

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK FrontTwin.DivZ

/-- Piece 1 (`payEnc1`) of `payEncP`: `remE a B (.var 2)` zeroed (40 numbers). -/
def payEnc1 : List Atom :=
  [
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0,
    .lit 2, .lit 2, .lit (-1), .lit 0, .lit 1, .lit 0, .lit 0, .lit 0,
    .lit 4, .lit (-2), .lit (-1), .lit 0, .lit 5, .lit (-1), .var 3, .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 3, .lit (-2), .lit (-1), .lit 0,
    .lit 4, .lit (-8), .lit (-1), .lit 0, .lit 3, .lit 2, .lit (-1), .lit 0
  ]

/-- Piece 2 (`payEnc2`) of `payEncP`: `cst B` + `remE a (Q+1) n` zeroed (92 numbers). -/
def payEnc2 : List Atom :=
  [
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0,
    .lit 3, .lit 1, .lit 0, .lit 0, .lit 5, .lit (-1), .var 5, .lit 0,
    .lit 2, .lit (-3), .lit (-1), .lit 0, .lit 3, .lit 1, .lit 0, .lit 0,
    .lit 4, .lit (-2), .lit (-1), .lit 0, .lit 1, .lit 0, .lit 0, .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 3, .lit 1, .lit 0, .lit 0,
    .lit 5, .lit (-1), .var 5, .lit 0, .lit 2, .lit (-3), .lit (-1), .lit 0,
    .lit 3, .lit 1, .lit 0, .lit 0, .lit 4, .lit (-2), .lit (-1), .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 2, .lit (-2), .lit (-1), .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 4, .lit (-2), .lit (-1), .lit 0,
    .lit 5, .lit (-1), .var 3, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0,
    .lit 3, .lit (-2), .lit (-1), .lit 0, .lit 4, .lit (-14), .lit (-1), .lit 0,
    .lit 3, .lit (-16), .lit (-1), .lit 0
  ]

/-- Piece 3 (`payEnc3`) of `payEncP`: `cst (Q+1)` + `remE a (Q+1) (.var 0)` + closing tokens (64 numbers). -/
def payEnc3 : List Atom :=
  [
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 2, .lit 0, .lit (-1), .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 4, .lit (-2), .lit (-1), .lit 0,
    .lit 5, .lit (-1), .var 3, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0,
    .lit 3, .lit (-2), .lit (-1), .lit 0, .lit 4, .lit (-8), .lit (-1), .lit 0,
    .lit 3, .lit 0, .lit (-1), .lit 0, .lit 4, .lit (-11), .lit (-1), .lit 0,
    .lit 2, .lit (-13), .lit (-1), .lit 0, .lit 4, .lit (-36), .lit (-1), .lit 0,
    .lit 2, .lit (-38), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0
  ]

/-- `[a, Q, B]`; `3: 5a`, `4: 1000a`, `5: 1000a + 603`. -/
def payEncP : LProg :=
  .bind .mul (.var 0) (.lit 5)
    (.bind .mul (.var 0) (.lit 1000)
      (.bind .add (.var 4) (.lit 603)
        (.seq (outs payEnc1) (.seq (outs payEnc2) (outs payEnc3)))))

/-- Body of `payBitsP` at `[a, Q, B, 1000a, W, 5a, Q+1]`. -/
def payBitsBody : LProg :=
  .seq (outs [.lit 0, .lit 1])
    (.seq (shP.call 3 7 [.var 2, .lit 0, .var 4])
      (.seq (dbP.call 4 7 [.var 0, .var 2, .var 4, .var 5])
        (.seq (shP.call 3 7 [.var 2, .lit 0, .var 4])
          (.seq (shP.call 3 7 [.lit 1, .lit 0, .var 4])
            (.seq (shP.call 3 7 [.var 6, .lit 0, .var 4])
              (.seq (shP.call 3 7 [.lit 1, .lit 0, .var 4])
                (.seq (dbP.call 4 7 [.var 0, .var 6, .var 4, .var 5])
                  (.seq (shP.call 3 7 [.var 6, .lit 0, .var 4])
                    (.seq (shP.call 3 7 [.var 6, .lit 0, .var 4])
                      (dbP.call 4 7 [.var 0, .var 6, .var 4, .var 5]))))))))))

/-- `[a, Q, B]`; `3: 1000a`, `4: W = 1000a + 604`, `5: L = 5a`, `6: Q + 1`. -/
def payBitsP : LProg :=
  .bind .mul (.var 0) (.lit 1000)
    (.bind .add (.var 3) (.lit 604)
      (.bind .mul (.var 0) (.lit 5)
        (.bind .add (.var 1) (.lit 1) payBitsBody)))

/-- `[a, Q, B]`; `3: 1000a`, `4: W`, `5..7: |E|, -, aE`, `8..10: |G|, -, aG`,
`11..13: |B|, -, aB`, `14: |G| / 3`. -/
def payCodeP (TWC TP : LProg) : LProg :=
  .bind .mul (.var 0) (.lit 1000)
    (.bind .add (.var 3) (.lit 604)
      (matP 5 (shiftP (payEncP.call 3 5 [.var 0, .var 1, .var 2]) 5 1)
        (matP 8 (shiftP (TWC.call 4 8 [.var 4, .lit 3, .var 7, .var 5]) 8 1)
          (matP 11 (shiftP (payBitsP.call 3 11 [.var 0, .var 1, .var 2]) 11 1)
            (.bind .div (.var 8) (.lit 3)
              (TP.call 4 15 [.var 10, .var 14, .var 13, .var 11]))))))

/-- `[a, Q, B]`; `3: 1000a`, `4: W`, `5..7: |E|, -, aE`, `8..10: |O|, -, aO`. -/
def payOutP (TLO : LProg) : LProg :=
  .bind .mul (.var 0) (.lit 1000)
    (.bind .add (.var 3) (.lit 604)
      (matP 5 (shiftP (payEncP.call 3 5 [.var 0, .var 1, .var 2]) 5 1)
        (matP 8 (shiftP (toP.call 2 8 [.var 4, .lit 3]) 8 1)
          (TLO.call 6 11 [.var 4, .lit 3, .var 7, .var 5, .var 10, .var 4]))))

end W5bq

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
