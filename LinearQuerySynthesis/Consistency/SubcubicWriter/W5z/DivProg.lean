import LinearQuerySynthesis.Consistency.SubcubicWriter.W5z.DivKit

set_option autoImplicit false

/-!
* `halvP [x, n]`: the low `n` bits of `x` by repeated halving (state `x / 2^t` on the heap top);
* `shP [x, s, W]`: `s` zeros, then the low `W - s` bits of `x` (the bits of `2^s x`, `cbits_shift`);
* `ldP [m, L]`: `0`, then the quotient bits of the long division of `L` ones by `m` (state: the
  remainder `Gs m j < m`), i.e. `tblQ m L`;
* `cyP`: the carry pass adding `1` to the quotient, reading `tblQ` from the heap;
* `kP [m, L, W]`: the bits of `K = ⌊(2^L + m - 1)/m⌋` below `W` (`kB`);
* `dbP [d, m, W, L]`: `dB d m`; `bqP`, `brP [d, m]`: the patch bits `wbits` of the division and of the
  address kernel;
* `eqP`, `erP [d, m]`: the TwinLX encodings of the zeroed let-programs;
* `toP [W, u]`: the pairs `(u, t)`, `t < W`;
* `primP`, `outP`: the twins of the circuits and of the output words, from the twins of the word
  compiler (`wcircLets_twin`), of the patch step (`patchL_twin_pf`) and of the output wires
  (`TwinLX.TW9.lprogOut_twin_of`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace DivZ

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK

/-- `[x, n, t, hl, hl-1, s]`; `6: s % 2`, `7: s / 2`. -/
def halvBody : LProg :=
  .bind .mod (.var 5) (.lit 2) (.seq (.out (.var 6)) (.bind .div (.var 5) (.lit 2) (.push (.var 7))))

/-- `[x, n]`: the low `n` bits of `x`. -/
def halvP : LProg := .seq (.push (.var 0)) (.loop (.var 1) (rdTop 3 halvBody))

/-- `[x, s, W]`; `3: W - s`. -/
def shP : LProg :=
  .seq (.loop (.var 1) (.out (.lit 0))) (.bind .sub (.var 2) (.var 1) (halvP.call 2 4 [.var 0, .var 3]))

/-- `[m, L, j, hl, hl-1, G]`; `6: 2G`, `7: x = 2G + 1`, `8: q = [m ≤ x]`, `9: m q`, `10: x - m q`. -/
def ldBody : LProg :=
  .bind .mul (.var 5) (.lit 2) (.bind .add (.var 6) (.lit 1) (.bind .le (.var 0) (.var 7)
    (.seq (.out (.var 8)) (.bind .mul (.var 0) (.var 8) (.bind .sub (.var 7) (.var 9) (.push (.var 10)))))))

/-- `[m, L]`: `tblQ m L`. -/
def ldP : LProg := .seq (.out (.lit 0)) (.seq (.push (.lit 0)) (.loop (.var 1) (rdTop 3 ldBody)))

/-- `[m, L, W, len, hl', a, t, hl, hl-1, c]`; `10: L ∸ t`, `11: a + (L ∸ t)`, `12: q`, `13: q + c`,
`14: (q + c) % 2`, `15: (q + c) / 2`. -/
def cyBody : LProg :=
  .bind .monus (.var 1) (.var 6) (.bind .add (.var 5) (.var 10) (.hget (.var 11)
    (.bind .add (.var 12) (.var 9) (.bind .mod (.var 13) (.lit 2)
      (.seq (.out (.var 14)) (.bind .div (.var 13) (.lit 2) (.push (.var 15))))))))

/-- `[m, L, W, len, hl', a]`: the carry pass over the table at `a`. -/
def cyP : LProg := .seq (.push (.lit 1)) (.loop (.var 2) (rdTop 7 cyBody))

/-- `[m, L, W]`: `kB m L W`. -/
def kP : LProg :=
  .ite (.var 0) (matP 3 (shiftP (ldP.call 2 3 [.var 0, .var 1]) 3 1) cyP) (.loop (.var 2) (.out (.lit 0)))

/-- `[d, m, W, L]`: `dB d m`. -/
def dbP : LProg :=
  .seq (shP.call 3 4 [.var 1, .var 0, .var 2])
    (.seq (kP.call 3 4 [.var 1, .var 3, .var 2]) (shP.call 3 4 [.lit 1, .var 0, .var 2]))

/-- `[d, m]`; `2: 11 d`, `3: W = width d`, `4: L = 5 d`. -/
def wHead (body : LProg) : LProg :=
  .bind .mul (.var 0) (.lit 11) (.bind .add (.var 2) (.lit 1) (.bind .mul (.var 0) (.lit 5) body))

/-- `[d, m]`: the patch bits of the division. -/
def bqP : LProg := wHead (.seq (outs [.lit 0, .lit 1]) (dbP.call 4 5 [.var 0, .var 1, .var 3, .var 4]))

/-- `[d, m]`: the patch bits of the address kernel. -/
def brP : LProg :=
  wHead (.seq (outs [.lit 0, .lit 1]) (.seq (dbP.call 4 5 [.var 0, .var 1, .var 3, .var 4])
    (.seq (dbP.call 4 5 [.var 0, .var 1, .var 3, .var 4]) (.seq (shP.call 3 5 [.var 1, .lit 0, .var 3])
      (.seq (shP.call 3 5 [.lit 1, .lit 0, .var 3]) (shP.call 3 5 [.lit 0, .lit 0, .var 3]))))))

/-- `[d, m]`; `2: 5 d`, `3: 11 d`. -/
def eHead (as : List Atom) : LProg :=
  .bind .mul (.var 0) (.lit 5) (.bind .mul (.var 0) (.lit 11) (outs as))

/-- The encoding of the zeroed division program (32 numbers). -/
def eqAtoms : List Atom :=
  [.lit 1, .lit 0, .lit 0, .lit 0, .lit 2, .lit 0, .lit (-1), .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 4, .lit (-2), .lit (-1), .lit 0,
    .lit 5, .lit (-1), .var 2, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0,
    .lit 3, .lit (-2), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

/-- The encoding of the zeroed address-kernel program (104 numbers). -/
def erAtoms : List Atom :=
  [.lit 1, .lit 0, .lit 0, .lit 0, .lit 2, .lit 0, .lit (-1), .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 4, .lit (-2), .lit (-1), .lit 0,
    .lit 5, .lit (-1), .var 2, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0,
    .lit 3, .lit (-2), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 2, .lit 0, .lit (-1), .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 4, .lit (-2), .lit (-1), .lit 0,
    .lit 5, .lit (-1), .var 2, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0,
    .lit 3, .lit (-2), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 4, .lit 2, .lit (-1), .lit 0,
    .lit 3, .lit 0, .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0,
    .lit 3, .lit (-1), .lit 1, .lit 0, .lit 5, .lit (-1), .var 3, .lit 0,
    .lit 2, .lit (-4), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

def eqP : LProg := eHead eqAtoms

def erP : LProg := eHead erAtoms

/-- `[W, u]`: the pairs `(u, t)`, `t < W`. -/
def toP : LProg := .loop (.var 0) (outs [.var 1, .var 2])

/-- `[d, m]`; `2: 11d`, `3: W`, `4 5 6: |E|, -, aE`, `7 8 9: |G|, -, aG`, `10 11 12: |B|, -, aB`,
`13: |G| / 3`. -/
def primP (TE TB TWC TP : LProg) : LProg :=
  .bind .mul (.var 0) (.lit 11) (.bind .add (.var 2) (.lit 1)
  (matP 4 (shiftP (TE.call 2 4 [.var 0, .var 1]) 4 1)
  (matP 7 (shiftP (TWC.call 4 7 [.var 3, .lit 1, .var 6, .var 4]) 7 1)
  (matP 10 (shiftP (TB.call 2 10 [.var 0, .var 1]) 10 1)
  (.bind .div (.var 7) (.lit 3)
  (TP.call 4 14 [.var 9, .var 13, .var 12, .var 10]))))))

/-- `[d, m]`; `2: 11d`, `3: W`, `4 5 6: |E|, -, aE`, `7 8 9: |O|, -, aO`. -/
def outP (TE TLO : LProg) (u : ℤ) : LProg :=
  .bind .mul (.var 0) (.lit 11) (.bind .add (.var 2) (.lit 1)
  (matP 4 (shiftP (TE.call 2 4 [.var 0, .var 1]) 4 1)
  (matP 7 (shiftP (toP.call 2 7 [.var 3, .lit u]) 7 1)
  (TLO.call 6 10 [.var 3, .lit 1, .var 6, .var 4, .var 9, .var 3]))))

end DivZ

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
