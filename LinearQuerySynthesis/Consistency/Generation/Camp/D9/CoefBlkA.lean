import LinearQuerySynthesis.Refined.WireTerm
import LinearQuerySynthesis.Refined.ColW

/-!
# The amplitude-coefficient block and the terminal block without angle blocks

`CfA.CoefA`: the coefficient block of one word computed from its length `d` and the selected
amplitude numerators `(X, Y)` (Appendix H.3, “Roots of unity and state preparation data”: "dividing its real and
imaginary parts by its modulus gives the two coefficients of its phase; a zero entry receives the
fixed default"): the flag words of `CfB.Coef` unchanged (`CfB.flE`), then thirteen words for
`Coeffs.phaseCoeffs r X (-Y)` (one square sum, two quotients, two integer square roots, the signs, the
default at `X = Y = 0`), then the signs and magnitudes and the parity with the mask, as `CfB.Coef`.
No powering of a root of unity, no angle block: `O(1)` products at word length `O(r + E + q)`.

`TmA.TermA`: the prefix of `TmC.Term` (the selection of the record of the two words: left ends,
lengths, label code, the selected entry `(X, Y)`), then two `CoefA` blocks, then the parities of the
two words of `Bin.OWA.oracleBitWireA` (label code, `l`, `d`, the zero residue field contributes
nothing, the coefficient fields) and the tag selection. The angle blocks `AngC.Ang`, the record index
and the gate blocks `GtC.Gate` of `TmC.Term` (the equal-register words) are not part of the block.
-/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace CfA

open SLC SLC.WExp XC Exec

section Layout

variable (W q r Kh : ℕ)

/-- The number of words of the flag part (`CfB.nF`). -/
abbrev nF : ℕ := q + 13

/-- The start of the phase part. -/
abbrev oP (o : ℕ) : ℕ := o + nF q

/-- The start of the signs. -/
abbrev os (o : ℕ) : ℕ := oP q o + 13

/-- The position of the parity. -/
abbrev pP (o : ℕ) : ℕ := os q o + 8

/-- The number of words of the block. -/
abbrev nB : ℕ := nF q + 13 + 8 + 1

/-- **The phase words**: `N = X² + Y²`, `[N = 0]`, `N + [N = 0]`, `4^r X²`, the quotient, its root,
the sign of `X`, the cosine numerator `sgn(X) ⌊2^r |X|/√N⌋` (`2^r` at `N = 0`), the same for `-Y`
(`0` at `N = 0`): `Coeffs.phaseCoeffs r X (-Y)`. -/
def phE (px py o u : ℕ) : XE :=
  if u = 0 then .e (add (mul (var px) (var px)) (mul (var py) (var py)))
  else if u = 1 then .e (geZ W (sub (cst 0) (var (oP q o))))
  else if u = 2 then .e (add (var (oP q o)) (var (oP q o + 1)))
  else if u = 3 then .e (mul (cst (4 ^ r)) (mul (var px) (var px)))
  else if u = 4 then .div (oP q o + 3) (oP q o + 2)
  else if u = 5 then .sqrt (oP q o + 4)
  else if u = 6 then .e (sub (cst 1) (mul (cst 2) (geZ W (sub (cst (-1)) (var px)))))
  else if u = 7 then
    .e (add (mul (sub (cst 1) (var (oP q o + 1))) (mul (var (oP q o + 6)) (var (oP q o + 5))))
      (mul (var (oP q o + 1)) (cst (2 ^ r))))
  else if u = 8 then .e (mul (cst (4 ^ r)) (mul (var py) (var py)))
  else if u = 9 then .div (oP q o + 8) (oP q o + 2)
  else if u = 10 then .sqrt (oP q o + 9)
  else if u = 11 then .e (sub (cst 1) (mul (cst 2) (geZ W (sub (var py) (cst 1)))))
  else .e (mul (sub (cst 1) (var (oP q o + 1))) (mul (var (oP q o + 11)) (var (oP q o + 10))))

/-- The position of the value of field `f`: the flag cosine, the flag sine (as `CfB.vPos`), the
phase cosine, the phase sine. -/
def vPos (o f : ℕ) : ℕ :=
  if f = 0 then o + q + 12 else if f = 1 then o + q + 8 else if f = 2 then oP q o + 7
  else oP q o + 12

/-- The signs and magnitudes of the four fields (as `CfB.sgE`). -/
def sgE (o u : ℕ) : XE :=
  if u % 2 = 0 then .e (geZ W (sub (cst (-1)) (var (vPos q o (u / 2)))))
  else .e (sub (var (vPos q o (u / 2)))
    (mul (cst 2) (mul (var (os q o + 2 * (u / 2))) (var (vPos q o (u / 2))))))

/-- The parity of the coefficient fields with the mask words from `pm` (as `CfB.parE`). -/
def parE (pm o : ℕ) : XE :=
  .e (add (sumF Kh fun i => mul (bitE (var (o + q + 1)) i) (var (pm + i)))
    (sumF 4 fun f => add
      (sumF (r + 1) fun i => mul (bitE (var (os q o + 2 * f + 1)) i)
        (var (pm + Kh + f * (r + 2) + i)))
      (mul (var (os q o + 2 * f)) (var (pm + Kh + f * (r + 2) + (r + 1))))))

/-- **The amplitude-coefficient block** of one word: length at `pd`, amplitude numerators at `px`,
`py`, mask from `pm`, block at `o`. -/
def CoefA (pd px py pm o : ℕ) : List XE :=
  List.ofFn (fun u : Fin (nF q) => CfB.flE W q r pd o u) ++
    List.ofFn (fun u : Fin 13 => phE W q r px py o u) ++
    List.ofFn (fun u : Fin 8 => sgE W q o u) ++
    [parE q r Kh pm o]

theorem CoefA_length (pd px py pm o : ℕ) : (CoefA W q r Kh pd px py pm o).length = nB q := by
  simp only [CoefA, List.length_append, List.length_ofFn, List.length_singleton]

end Layout

end CfA

end Refined

namespace TmA

open SLC SLC.WExp Exec FbC TmC Refined Refined.XC

variable (T : TPar) (q r β Kh : ℕ)

/-- The start of the first coefficient block (right after the prefix of `TmC.Term`). -/
abbrev oC1 (o : ℕ) : ℕ := o + T.nPre

/-- The start of the second coefficient block. -/
abbrev oC2 (o : ℕ) : ℕ := oC1 T o + CfA.nB q

/-- The start of the parities. -/
abbrev oPW (o : ℕ) : ℕ := oC2 T q o + CfA.nB q

/-- The number of words of the block. -/
abbrev nTW : ℕ := T.nPre + 2 * CfA.nB q + 3

/-- The parities of the two words of `oracleBitWireA` (label code, `l`, `d`, coefficient fields; the
residue field is zero) and the tag selection. -/
def pW (p1 p2 o u : ℕ) : WExp :=
  if u = 0 then
    add (add (add (TPar.bitDot (o + T.oS1 + 2) 0 T.K₁) (TPar.bitDot (o + T.oS1) T.K₁ (q + 1)))
      (TPar.bitDot (o + T.oS1 + 1) (T.K₁ + (q + 1)) (q + 1)))
      (var (CfA.pP q (oC1 T o)))
  else if u = 1 then
    add (add (TPar.bitDot (o + T.oS2) T.K₁ (q + 1))
      (TPar.bitDot (o + T.oS2 + 1) (T.K₁ + (q + 1)) (q + 1)))
      (var (CfA.pP q (oC2 T q o)))
  else
    mul (Prm.eqW T.W (var p1) (cst 0))
      (add (mul (Prm.eqW T.W (var p2) (cst 0)) (var (oPW T q o)))
        (mul (Prm.eqW T.W (var p2) (cst 1)) (var (oPW T q o + 1))))

/-- **The terminal block with amplitude-coefficient records**: the prefix of `TmC.Term`, the two
coefficient blocks on the selected entries, the parities. No angle block. -/
def TermA (pr p1 p2 : ℕ) (msrc : ℕ → WExp) (o : ℕ) : List XE :=
  (List.ofFn (fun u : Fin T.nPre => T.preE pr msrc o u)).map XE.e ++
    CfA.CoefA T.W q r Kh (o + T.oS1 + 1) (o + T.oS1 + 3) (o + T.oS1 + 4)
      (T.K₁ + TmW.KR q β) (oC1 T o) ++
    CfA.CoefA T.W q r Kh (o + T.oS2 + 1) (o + T.oS2 + 2) (o + T.oS2 + 3)
      (T.K₁ + TmW.KR q β) (oC2 T q o) ++
    List.ofFn (fun u : Fin 3 => XE.e (pW T q p1 p2 o u))

theorem TermA_length (pr p1 p2 : ℕ) (msrc : ℕ → WExp) (o : ℕ) :
    (TermA T q r β Kh pr p1 p2 msrc o).length = nTW T q := by
  simp only [TermA, List.length_append, List.length_map, List.length_ofFn, CfA.CoefA_length]
  show _ = T.nPre + 2 * CfA.nB q + 3
  omega

end TmA

namespace Refined

namespace WireTA

open SLC SLC.WExp XC Exec Bin ChainC

variable (n p r : ℕ)

/-- **The word length of the new terminal stage**: `WireT.WT` without the angle term
`(prec + 3)(b_B + 1)`, without the gate blocks of the equal-register construction, and with the coefficient term for
`4^r X²` (`2r + 2E + O(1)` bits) in place of the powering term `4 b_P`. Linear in `n + p + r`. -/
def WTA : ℕ :=
  41 * (WireT.tP n p r 0).V0 + WireT.dT n + Prm.K₁ n p + (WireT.KRq n p + CoefR.KF r - 1) +
    Prm.Kh n p + 1 + 12 + (2 * (WireT.eT n p + 1) + 8) + (WireT.aT n p + Prm.qQ n p + 4) +
    (4 * (r + WireT.eT n p + 4) + 2 * r + 3 * Prm.qQ n p + 3 * Prm.Kh n p + 62)

/-- The terminal parameters at the new word length. -/
abbrev T : TmC.TPar := WireT.tP n p r (WTA n p r)

/-- The words before the block (`WireT.preW` at the word length `WTA`). -/
def preWA (u : ℕ) : WExp :=
  if u = 0 then geZ (WTA n p r)
    (sub (cst ((WireT.dT n + Prm.L n p - 1 : ℕ) : ℤ)) (var (WireT.KMt n p r + 4)))
  else if u = 1 then mul (var (WireT.nT n p r)) (var (WireT.KMt n p r + 4))
  else if u = 2 then
    sumF (Prm.K₁ n p) (fun i => mul (cst (2 ^ i)) (var (WireT.KMt n p r + 5 + i)))
  else add (mul (var (WireT.nT n p r + 1)) (cst (2 ^ WireT.eSc n p)))
    (add (var (WireT.KMt n p r + 3)) (mul (cst (2 ^ Prm.qQ n p)) (var (WireT.nT n p r + 2))))

/-- The block of the stage. -/
abbrev blkTA : List XE :=
  TmA.TermA (T n p r) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.pr n p r)
    (WireT.KMt n p r + 1) (WireT.KMt n p r + 2) (WireT.msrc n p r) (WireT.oTm n p r)

/-- The position of the tag selection of the block. -/
abbrev selTA : ℕ := TmA.oPW (T n p r) (Prm.qQ n p) (WireT.oTm n p r) + 2

/-- The output: validity times `v_X` times the tag selection of the block. -/
def finWA : WExp := mul (mul (var (WireT.KMt n p r)) (var (WireT.nT n p r))) (var (selTA n p r))

/-- **The program of the new terminal stage** (same inputs as `WireT.progT`). -/
def progTA : List XE :=
  List.ofFn (fun u : Fin 4 => XE.e (preWA n p r u)) ++ (blkTA n p r ++ [XE.e (finWA n p r)])

/-- The position of the output. -/
abbrev outTA : ℕ := WireT.oTm n p r + TmA.nTW (T n p r) (Prm.qQ n p)

/-- **The compiled circuit of the new terminal stage.** -/
def circTA : List Gt := xwcirc (WTA n p r) (WireT.nT n p r) (xletsProg (WireT.nT n p r) (progTA n p r))

/-- The wires of a variable of the stage. -/
def outWA (u : ℕ) : List ℕ :=
  xwout (WTA n p r) (WireT.nT n p r) (xletsProg (WireT.nT n p r) (progTA n p r))
    (xletsReg (WireT.nT n p r) (progTA n p r) u)

/-- **The values of the new terminal stage** on the inputs `WireT.xT` (those of `WireT.GT`). -/
noncomputable def GTA (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (OW.width n p r) → ZMod 2) : ℕ → ℤ :=
  xletsEval (progTA n p r) (WireT.xT n p r Uin a) (WireT.nT n p r)

end WireTA

end Refined

end LinearQuerySynthesis
