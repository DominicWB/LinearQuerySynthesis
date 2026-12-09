import LinearQuerySynthesis.Consistency.SubcubicWriter.W5y.PatchL

set_option autoImplicit false

/-!
The twins of `WiredOverflow.gates W (2^(e+1)) n` and of its flag never hold the cap `2^(e+1)`
(G1dIface docstring): the expression is written with its constants zeroed (`exprP`, the TwinLX
encoding of `[LE.e (zeroCst (expr W cap n))]`), compiled by `wcircLets_twin`, and its constant
gates are patched (`patchLP`) from the bits `wbits W [expr W cap n]` (`bitsP`: bit `t` of the cap is
`t - e = 1`, so no number above `max (W, e) + 1` is formed). The flag is read from
`compLetsOut_twin` at the canonical layout (`k = nW + 2`, `z0 = nW`, `z1 = nW + 1`, source table
`range (nW + 2)` from `rangeP`). At `W = 0` both are constants (`[const 0, const 1]` and `0`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PK

open IBC IBC.LP IBC.LP.TW5

/-- One block (`single W cap i` zeroed, then the product node) of the encoded expression; levels:
`i` 3, `W - 1` 4. -/
def blkAtoms : List Atom :=
  [.lit 1, .lit 0, .lit 0, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0, .lit 3, .lit (-1), .var 3, .lit 0,
    .lit 5, .lit (-1), .var 4, .lit 0, .lit 2, .lit (-4), .lit (-1), .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0, .lit 2, .lit (-1), .var 3, .lit 0,
    .lit 5, .lit (-1), .var 4, .lit 0, .lit 2, .lit (-4), .lit (-1), .lit 0,
    .lit 4, .lit (-6), .lit (-1), .lit 0, .lit 4, .lit (-12), .lit (-1), .lit 0]

/-- **The encoded zeroed overflow expression** `encLEs [LE.e (zeroCst (expr W cap n))]`,
parameters `[W, e, n]`. -/
def exprP : LProg :=
  .seq (TW5.outs [.lit 1, .lit 0, .lit 0, .lit 0])
    (.seq (.loop (.var 2) (.bind .monus (.var 0) (.lit 1) (TW5.outs blkAtoms)))
      (TW5.outs [.lit 6, .lit (-1), .lit 0, .lit 0]))

/-- Bit `t` (level `d`) of the constant `1`. -/
def oneB (d : ℕ) : LProg := .bind .eq (.var d) (.lit 0) (TW5.outs [.var (d + 1)])

/-- Bit `t` (level `d`) of the constant `2^(e+1)` (`e` at level `1`): `t - e = 1`. -/
def capB (d : ℕ) : LProg :=
  .bind .sub (.var d) (.var 1) (.bind .eq (.var (d + 1)) (.lit 1) (TW5.outs [.var (d + 2)]))

/-- One block of patch bits (levels: `i` 3): `1`, the cap, `1`, the cap. -/
def bitBlk : LProg :=
  .seq (.loop (.var 0) (oneB 4)) (.seq (.loop (.var 0) (capB 4))
    (.seq (.loop (.var 0) (oneB 4)) (.loop (.var 0) (capB 4))))

/-- **The patch bits** `wbits W [expr W (2^(e+1)) n]`, parameters `[W, e, n]`. -/
def bitsP : LProg :=
  .seq (TW5.outs [.lit 0, .lit 1]) (.seq (.loop (.var 0) (oneB 3)) (.loop (.var 2) bitBlk))

/-- **`0, 1, …, N - 1`**, parameters `[N]`. -/
def rangeP : LProg := .loop (.var 0) (TW5.outs [.var 1])

/--  **The overflow test**, parameters `[W, e, n]`, from `wcircLets_twin` program `T₀`. -/
def gatesP (T₀ : LProg) : LProg :=
  .ite (.var 0)
    (matP 3 (shiftP exprP 3 1)
      (matP 6 (shiftP (T₀.call 4 6 [.var 0, .var 2, .var 5, .var 3]) 6 1)
        (matP 9 (shiftP (bitsP.call 3 9 [.var 0, .var 1, .var 2]) 9 1)
          (.bind .div (.var 6) (.lit 3) (patchLP.call 4 13 [.var 8, .var 12, .var 11, .var 9])))))
    (TW5.outs [.lit 0, .lit 0, .lit 0, .lit 0, .lit 1, .lit 0])

/--
 **The flag of the overflow test**, parameters `[W, e, n]`, from `compLetsOut_twin` program
`T₂`.
-/
def flagP (T₂ : LProg) : LProg :=
  .ite (.var 0)
    (matP 3 (shiftP exprP 3 1)
      (.bind .mul (.var 2) (.var 0)
        (.bind .add (.var 6) (.lit 2)
          (.bind .add (.var 6) (.lit 1)
            (matP 9 (shiftP (rangeP.call 1 9 [.var 7]) 9 1)
              (matP 12 (shiftP (TW5.outs [.var 2]) 12 1)
                (matP 15 (shiftP (T₂.call 10 15 [.var 0, .var 2, .var 7, .var 6, .var 8, .var 5, .var 3,
                    .var 11, .var 14, .lit 1]) 15 1)
                  (.ite (.var 15) (.hget (.var 17) (TW5.outs [.var 18])) (TW5.outs [.lit 0])))))))))
    (TW5.outs [.lit 0])

end PK

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
