import LinearQuerySynthesis.Consistency.Candidates.W5ao.PfMisc2
import LinearQuerySynthesis.Consistency.Candidates.W5ao.PureC
set_option autoImplicit false

/-!
`pfx` builds, from the code word and the source words of one candidate, the gate word, the powers,
the zeroed let-program of `complete`, the source table, the zeroed word circuit, the corner variables,
their words and the shifted corner words (all on the heap), then runs a continuation:
`frontK` (the bits of `rho b`, the patch, the realification gates) or `portK` (the port).
`fullP` builds the full words instead.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5

/-- Copy the output of `T` to the heap and continue (levels `k, k+1, k+2`). -/
abbrev mat (k : ℕ) (T body : LProg) : LProg := matP k (shiftP T k 1) body

/-- **The common prefix** (levels `0..17` the candidate, `18..54` built here). -/
def pfx (decT rzT cLT cOT cont : LProg) : LProg :=
  mat 18 (decT.call 4 18 [.var 1, .var 2, .var 3, .var 15]) (
  .bind .div (.var 18) (.lit 3) (
  .bind .add (.var 9) (.var 6) (
  .bind .add (.var 21) (.var 21) (
  .bind .add (.var 22) (.var 23) (
  .bind .add (.var 24) (.lit 4) (
  mat 26 (powP.call 1 26 [.var 1]) (
  .bind .add (.var 8) (.var 21) (
  mat 30 (elpP.call 6 30 [.var 0, .var 1, .var 21, .var 20, .var 28, .var 29]) (
  .bind .mul (.var 0) (.var 0) (
  .bind .mul (.var 33) (.lit 4) (
  mat 35 (.seq (rzT.call 4 35 [.var 34, .var 14, .var 25, .var 16]) (outs [.var 12, .var 13])) (
  mat 38 (cLT.call 8 38 [.var 25, .var 34, .var 11, .var 12, .var 13, .var 32, .var 30, .var 37]) (
  .bind .div (.var 38) (.lit 3) (
  mat 42 (slotP.call 5 42 [.var 4, .var 0, .var 21, .var 5, .var 17]) (
  mat 45 (cOT.call 10 45 [.var 25, .var 34, .var 11, .var 12, .var 13, .var 32, .var 30, .var 37, .var 44, .var 42]) (
  .bind .monus (.var 6) (.var 7) (
  .bind .mul (.var 4) (.var 4) (
  .bind .add (.var 49) (.var 49) (
  mat 51 (sarP.call 4 51 [.var 50, .var 25, .var 48, .var 47]) (
  .bind .add (.var 11) (.var 41) cont))))))))))))))))))))

/-- **The gates of one candidate** after the prefix: the bits of `rho b`, the patch, the realification. -/
def frontK (rhoT patchT gaussT : LProg) : LProg :=
  mat 55 (rhoT.call 2 55 [.var 6, .var 25]) (.seq
    (patchT.call 5 58 [.var 25, .var 6, .var 40, .var 41, .var 57])
    (gaussT.call 7 58 [.var 4, .var 25, .var 10, .var 54, .var 12, .var 13, .var 53]))

/-- **The port of one candidate** after the prefix. -/
def portK (gportT : LProg) : LProg :=
  gportT.call 7 55 [.var 4, .var 25, .var 10, .var 54, .var 12, .var 13, .var 53]

/-- **The full words of one candidate**, resized (levels `0..17` the candidate, `18` = `V'`). -/
def fullP (decT rzT cOT : LProg) : LProg :=
  mat 19 (decT.call 4 19 [.var 1, .var 2, .var 3, .var 15]) (
  .bind .div (.var 19) (.lit 3) (
  .bind .add (.var 9) (.var 6) (
  .bind .add (.var 22) (.var 22) (
  .bind .add (.var 23) (.var 24) (
  .bind .add (.var 25) (.lit 4) (
  mat 27 (powP.call 1 27 [.var 1]) (
  .bind .add (.var 8) (.var 22) (
  mat 31 (elpP.call 6 31 [.var 0, .var 1, .var 22, .var 21, .var 29, .var 30]) (
  .bind .mul (.var 0) (.var 0) (
  .bind .mul (.var 34) (.lit 4) (
  mat 36 (.seq (rzT.call 4 36 [.var 35, .var 14, .var 26, .var 16]) (outs [.var 12, .var 13])) (
  .bind .add (.var 22) (.lit 1) (
  .bind .mul (.var 39) (.var 35) (
  .bind .add (.var 34) (.var 34) (
  mat 42 (rangeP.call 2 42 [.var 40, .var 41]) (
  mat 45 (cOT.call 10 45 [.var 26, .var 35, .var 11, .var 12, .var 13, .var 33, .var 31, .var 38, .var 44, .var 42]) (
  rzT.call 4 48 [.var 41, .var 26, .var 18, .var 47])))))))))))))))))

/-! ## Helpers with an additive fit constant -/

theorem pt_bindC {L : List ℤ} {Q : Mem → Prop} (o : Op) (a b : Atom) (ha : a.WS L.length)
    (hb : b.WS L.length) {body : LProg} {x : ℤ} {ob : List ℤ} {Wb N C : ℕ} (hx : o.app (a.ev L) (b.ev L) = x)
    (hN : x.natAbs ≤ N) (hT : PT body (L ++ [x]) Q ob Wb ((N + 64).size + C)) :
    PT (.bind o a b body) L Q ob (1 + Wb) ((N + 64).size + C) :=
  pt_bind o a b ha hb hx hT (fun Z m hB _ _ _ _ => by
    have := lt_pow_of_size (show (N + 64).size ≤ Z by omega); omega)

/-- A call of a twin stated at its own arguments, its fit width raised to `B`. -/
theorem pt_callW {T : LProg} {L L' : List ℤ} {Q Q' : Mem → Prop} {o : List ℤ} {WT BT B W k dd : ℕ}
    (h : PT T L' Q' o WT BT) (args : List Atom) (hk : args.length = k) (hk' : L'.length = k)
    (hd : L.length = dd) (hargs : ∀ a ∈ args, a.WS dd) (hv : argVals L args = L') (hpre : ∀ m, Q m → Q' m)
    (hl : argsLmax args ≤ B) (hB : BT ≤ B) (hW : WT ≤ W) :
    PT (T.call k dd args) L Q o W B := by
  subst hk' hd
  exact pt_mono (pt_callT h args hk hargs hv hpre) hW (max_le hB hl)


end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
