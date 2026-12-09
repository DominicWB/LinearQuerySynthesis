import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Refined.GenDec
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements

set_option autoImplicit false

/-!
# The template of the bit-level decoder `DecC.DPar.LevD` (definitions)

`levDY: YP` has the layout of the package's decoder template `GenS.DecT.levX` (the same contexts, loops
and offset templates `oPRAt`, `oClT`, …), every word a Boolean block (`YT.bc1`, `bcE`, `bcH`, `raw`) with
the gadget as a gadget call. The environment of the decoder (`DecOKD`) is the package's `DecOK` and two
more entries: the number `bS` (index `10`) and the table of the pivot-count widths `bR (t_j)` (number
table `4`, by round). The proof that `levDY` interprets to `LevD` is in `LevDX`.

Contexts (as in `GenS.DecT`): a column block reads `[j, t, o', pd, c, oc, pr, pb]` and its entry variable
`lv 8`; a round reads `[j, t, o', pd]` and `lv 4`; the decoder `[]` and `lv 0`. The loop variables of an
argument list or of a gadget's table come next.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

namespace DecY

open SLC Gen RT XC YC GenS.DecT

/-! ### Tables read by the gadgets -/

/-- The pivot-count width `bR (t_j)` of round `j` (loop variable `0`). -/
def bRN : NE := .tab 4 (.lv 0)

/-- The multiplication table `rt u v h` at the loop variables `k, k + 1, k + 2`. -/
def rtZ (k : ℕ) : ZE := .tab 3 (rtI (.lv k) (.lv (k + 1)) (.lv (k + 2)))

/-- The reduction table `rd d h = rt (min d (m-1)) (d - min d (m-1)) h` at the loop variables `k, k + 1`. -/
def rdZ (k : ℕ) : ZE :=
  .tab 3 (rtI (.min (.lv k) (.sub Mm (.lit 1))) (.sub (.lv k) (.min (.lv k) (.sub Mm (.lit 1)))) (.lv (k + 1)))

/-! ### A column block (context `[j, t, o', pd, c, oc, pr, pb]`, entry variable `lv 8`) -/

def isrY : YP := .ofFn T (.bc1 (.ofFn bRN PR (.lv 9)) (.eqC bRN X8))
def geY : YP := .ofFn T (.bc1 (.ofFn (.add X8 (.lit 1)) (.add OC (.lv 9)) (.lit 0)) (.xorR (.add X8 (.lit 1))))
def candY : YP :=
  .ofFn T (.bc1 (.app (.ofFn Mm (pMT X8 C (.lv 9)) (.lit 0)) (.one (.add (.add OC T) X8) (.lit 0))) (.cand Mm))
def npY : YP := .ofFn (.add T (.lit 1)) (.ite .eq X8 (.lit 0) (.bc1 .nil .k1)
  (.bc1 (.app (.one (.sub (.add (.add OC (.mul (.lit 3) T)) X8) (.lit 1)) (.lit 0))
    (.one (.sub (.add (.add OC (.mul (.lit 2) T)) X8) (.lit 1)) (.lit 0))) .anNt))
def fsY : YP := .ofFn T (.bc1 (.app (.one (.add (.add OC (.mul (.lit 2) T)) X8) (.lit 0))
  (.one (.add (.add OC (.mul (.lit 3) T)) X8) (.lit 0))) .an01)
def fdY : YP := .one (.bc1 (.one (.add (.add OC (.mul (.lit 3) T)) T) (.lit 0)) .nt0)
def prY : YP := .ofFn nMT (.bc1 (.app (.ofFn T (.add (.add (.add OC (.mul (.lit 4) T)) (.lit 1)) (.lv 9)) (.lit 0))
  (.ofFn T (pMT (.lv 9) (.div X8 Mm) (.mod X8 Mm)) (.lit 0))) (.selS T))
def rrY : YP := .ofFn nMT (.bc1 (.app (.ofFn T (.add OC (.lv 9)) (.lit 0))
  (.ofFn T (pMT (.lv 9) (.div X8 Mm) (.mod X8 Mm)) (.lit 0))) (.selS T))
def ivY : YP := .ofFn (.mul (.lit 2) (.mul Mm Mm))
  (.ite .eq (.div X8 Mm) (.lit 0) (.ite .eq (.mod X8 Mm) (.lit 0) (.bc1 .nil .k1) (.bc1 .nil .k0))
    (.ite .eq (.mod (.div X8 Mm) (.lit 2)) (.lit 1)
      (.bc1 (.ofFn Mm (ivA (.lv 9)) (.lit 0)) (.fsq Mm (rtZ 9) (.mod X8 Mm)))
      (.bcH (.app (.ofFn Mm (ivA (.lv 9)) (.lit 0)) (.ofFn Mm (.add (.add (oPRAt OC) (.mul C Mm)) (.lv 9)) (.lit 0)))
        (.fmul Mm (rdZ 9)) (.mod X8 Mm))))
def nrY : YP := .ofFn nMT
  (.bcH (.app (.ofFn Mm (.add (.add (oPRAt OC) (.mul (.div X8 Mm) Mm)) (.lv 9)) (.lit 0))
      (.ofFn Mm (.add (.add (oIvAt OC) (.mul (.sub (.mul (.lit 2) Mm) (.lit 1)) Mm)) (.lv 9)) (.lit 0)))
    (.fmul Mm (rdZ 9)) (.mod X8 Mm))
def srY : YP := .ofFn nXT (.bc1 (.app (.one (.add (.add (.add OC (.mul (.lit 4) T)) (.lit 1)) (.div X8 nMT)) (.lit 0))
  (.app (.one (.add (oRRAt OC) (.mod X8 nMT)) (.lit 0))
    (.one (pMT (.div X8 nMT) (.mod (.div X8 Mm) (.add T (.lit 1))) (.mod X8 Mm)) (.lit 0)))) .mx012)
def elY : YP := .ofFn nXT
  (.bcH (.app (.app
      (.ofFn Mm (.add (.add (.add (oSrAt OC) (.mul (.div X8 nMT) nMT)) (.mul (.mod (.div X8 Mm) (.add T (.lit 1))) Mm))
        (.lv 9)) (.lit 0))
      (.ofFn Mm (.add (.add (.add (oSrAt OC) (.mul (.div X8 nMT) nMT)) (.mul C Mm)) (.lv 9)) (.lit 0)))
      (.ofFn Mm (.add (.add (oNRAt OC) (.mul (.mod (.div X8 Mm) (.add T (.lit 1))) Mm)) (.lv 9)) (.lit 0)))
    (.faddMul Mm (rdZ 9)) (.mod X8 Mm))
def nwY : YP := .ofFn nXT (.bc1 (.app (.one (oFdAt OC) (.lit 0)) (.app (.one (.add OC (.div X8 nMT)) (.lit 0))
  (.app (.one (.add (oNRAt OC) (.mod X8 nMT)) (.lit 0)) (.app (.one (.add (oElAt OC) X8) (.lit 0))
    (.one (pMT (.div X8 nMT) (.mod (.div X8 Mm) (.add T (.lit 1))) (.mod X8 Mm)) (.lit 0)))))) .mxNw)
def pcY : YP := .one (.bcE (.app (.ofFn bRN PR (.lv 8)) (.one (oFdAt OC) (.lit 0))) (.incR bRN))

/-- **The template of a column block of `LevD`.** -/
def colBY : YP :=
  .app isrY (.app geY (.app candY (.app npY (.app fsY (.app fdY (.app prY (.app rrY (.app ivY
    (.app nrY (.app srY (.app elY (.app nwY pcY))))))))))))

/-! ### A round (context `[j, t, o', pd]`, entry variable `lv 4`) -/

/-- The label bit `bn (w/m/2) (w%m) i` (loop variable `5`). -/
def bnS : ZE := .tab 2 (bnI (.div (.div X4 Mm) (.lit 2)) (.mod X4 Mm) (.lv 5))

def sY : YP := .ofFn nST (.ite .eq (.mod (.div X4 Mm) (.lit 2)) (.lit 0)
  (.bc1 (.app (.ofFn (.add (.lv 0) (.lit 1)) (.add (.add (.prm 6) (.mul (.div (.div X4 Mm) (.lit 2)) Mm)) (.mod X4 Mm))
      (.lv 5)) (.loopIf Sp bnS (.ofFn (.add (.lv 0) (.lit 1)) (.add (.lv 3) (.lv 5)) (.lv 6))))
    (.subsF (.add (.lv 0) (.lit 1)) (.lv 0) Sp bnS))
  (.bc1 (.ofFn Mm (sA (.lv 5)) (.lit 0)) (.fsq Mm (rtZ 5) (.mod X4 Mm))))
def zeroY : YP := .one (.bcE .nil .nil)
def colY : YP :=
  .letN (oClT (.lv 4)) (.letN (.ite .eq (.lv 4) (.lit 0) (.add OB nST) (oRoAt (oClT (.sub (.lv 4) (.lit 1)))))
    (.letN (oNwAt (oClT (.sub (.lv 4) (.lit 1)))) colBY))
def colsY : YP := .loop (.add T (.lit 1)) colY
def apY : YP := .ofFn (.add T (.lit 2)) (.ite .eq X4 (.lit 0) (.bc1 .nil .k1)
  (.bc1 (.app (.one (.sub (.add oTT X4) (.lit 1)) (.lit 0)) (.one (oFdAt (oClT (.sub X4 (.lit 1)))) (.lit 0))) .an01))
def fnY : YP := .ofFn (.add T (.lit 1))
  (.bc1 (.app (.one (.add oTT X4) (.lit 0)) (.one (oFdAt (oClT X4)) (.lit 0))) .anNt)
/-- The row index `w/m mod (t + 1)` of a locator bit. -/
def yE2 : NE := .mod (.div X4 Mm) (.add T (.lit 1))
/-- The same row index as a loop count, `(t + 1) - ((t + 1) - y)`: its bound `vb` is `t + 1` (the package's
`e2X` form), not the bound of `w`. -/
def yE2B : NE := .sub (.add T (.lit 1)) (.sub (.add T (.lit 1)) yE2)
def e2Y : YP := .ofFn (.mul Sp nMT)
  (.bc1 (.loop yE2B (.ofFn Mm (.add (.add (.add (oNwAt (oClT T)) (.mul (.lv 5) nMT)) (.mul yE2 Mm)) (.lv 6)) (.lit 0)))
    (.lin (.tab 4 (caI (.div X4 nMT) yE2 (.mod X4 Mm))) (.mul yE2B Mm)
      (.tab 5 (cmI (.div X4 nMT) (.div (.lv 5) Mm) (.mod (.lv 5) Mm) (.mod X4 Mm)))))
def zY : YP := .ofFn (.mul Sp (.add T (.lit 1)))
  (.bc1 (.ofFn Mm (.add (.add oE2T (.mul X4 Mm)) (.lv 5)) (.lit 0)) (.norR Mm))
def hY : YP := .ofFn Sp (.bc1 (.app (.ofFn (.add T (.lit 1)) (.add oFnT (.lv 5)) (.lit 0))
  (.ofFn (.add T (.lit 1)) (.add (.add oZT (.mul X4 (.add T (.lit 1)))) (.lv 5)) (.lit 0))) (.selS (.add T (.lit 1))))
def dY : YP := .ofFn Sp
  (.raw (.app (.ofFn (.lv 0) (.add (.lv 3) X4) (.lv 5)) (.one (.add oHT X4) (.lit 0))) (.add (.lv 0) (.lit 1)))

/-- **The template of a round of `LevD`.** -/
def bodyY : YP := .app sY (.app zeroY (.app colsY (.app apY (.app fnY (.app e2Y (.app zY (.app hY dY)))))))

/-- Round `j` (loop variable `0`): its number of rows, base and multiplicities. -/
def roundY : YP := .letN (.tab 2 (.lv 0)) (.letN (.add (.prm 8) (.tab 1 (.lv 0))) (.letN (.tab 3 (.lv 0)) bodyY))
def rdsY : YP := .loop (.add (.prm 2) (.lit 1)) roundY

/-! ### The decoder (context `[]`, entry variable `lv 0`) -/

/-- The register width `e_{u+1}` of word `w` (`u = w / m`). -/
def euN : NE := .tab 0 (.div (.lv 0) Mm)
/-- The label bit `bn (w/m) (w%m) i` (loop variable `1`). -/
def bnC : ZE := .tab 2 (bnI (.div (.lv 0) Mm) (.mod (.lv 0) Mm) (.lv 1))

def wvY : YP := .ofFn (.prm 7) (.bcE (.ofFn euN (.add (.add (.prm 5) (.lit 1)) (.lv 0)) (.lv 1)) (.negR euN))
def d0Y : YP := .ofFn Sp (.bcE .nil .nil)
def cuY : YP := .ofFn (.prm 7)
  (.bc1 (.app (.ofFn euN (.add (.add (.prm 5) (.lit 1)) (.lv 0)) (.lv 1)) (.loopIf Sp bnC (.ofFn euN (.add pdL (.lv 1)) (.lv 2))))
    (.addsF euN Sp bnC))
def fAY : YT :=
  .bcE (.loop Sp (.ofFn (.add (.prm 2) (.lit 1)) (.add pdL (.lv 0)) (.lv 1))) (.sumExt (.prm 10) Sp (.add (.prm 2) (.lit 1)))
def fBY : YT := .bc1 (.ofFn (.prm 10) (.prm 9) (.lv 0)) (.leC (.prm 10) (.prm 2))
def fCY : YT := .bc1 (.app (.ofFn (.prm 4) (.prm 5) (.lv 0)) (.ofFn (.prm 4) (.prm 9) (.lv 0))) (.addNor (.prm 4))
def fDY : YT := .bc1 (.app (.app (.one (.add (.prm 9) (.lit 1)) (.lit 0)) (.one (.add (.prm 9) (.lit 2)) (.lit 0)))
  (.ofFn (.prm 7) (.add (.add (.prm 9) (.lit 3)) (.lv 0)) (.lit 0))) (.andR (.add (.prm 7) (.lit 2)))
def fFY : YT := .bc1 (.ofFn (.add (.prm 2) (.lit 1)) (.add pdL (.lv 0)) (.lv 1)) (.orR (.add (.prm 2) (.lit 1)))
def finY : YP := .app (.app (.app (.app (.one fAY) (.app (.one fBY) (.one fCY))) cuY) (.one fDY)) (.ofFn Sp fFY)

/-- **The template of the bit-level decoder `LevD`.** -/
def levDY : YP := .app wvY (.app d0Y (.app rdsY finY))

/-! ### The environment -/

/-- **The environment fits the bit-level decoder** `LevD pg o`: the package's `DecOK` (numbers `0`–`9`,
integer tables `0`–`5`, number tables `0`–`3`), the size width `bS` at number `10` and the pivot-count
widths `bR (t_j)` at number table `4`. -/
structure DecOKD (D : DecC.DPar) (pg o : ℕ) (E : Env) : Prop extends DecOK D pg o E where
  bS : E.en 10 = D.bS
  bR : ∀ j ≤ D.L, E.tn 4 j = DecC.DPar.bR (D.tt j)

end DecY

end YGen

end Refined

end LinearQuerySynthesis
