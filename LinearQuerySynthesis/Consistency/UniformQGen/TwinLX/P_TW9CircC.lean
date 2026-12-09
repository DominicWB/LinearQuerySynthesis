import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW9CircR
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircC

set_option autoImplicit false

/-!
`cP_twin`: `cP` writes the gates of every instruction (`gateF` at `kk j`, on the final words `rdf`),
reading the first free wires and the words from the heap and calling the gate sub-programs; the
bound `kEnd = 2 kk len + 8` of every wire is passed to them.
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW9

open IBC IBC.LP Elem SLC Refined Refined.LX TwinRC

attribute [local simp] LProg.run LProg.work LProg.Fits Atom.ev Op.app List.cons_append
  List.nil_append List.getD_cons_succ List.getD_cons_zero Int.natAbs_natCast outs toNat_add_cast toNat_add_mul4

section CPass

variable (W nIn : ℕ) (prog : List LIns) (a aK aR : ℕ)




















theorem ws_call' {T : LProg} {k d : ℕ} {args : List Atom} (hk : args.length = k) (ha : ∀ a ∈ args, a.WS d)
    (hT : T.WS k) : (T.call k d args).WS d := ws_call hk ha T 0 hT







end CPass

end TW9

end TwinLX

end LinearQuerySynthesis
