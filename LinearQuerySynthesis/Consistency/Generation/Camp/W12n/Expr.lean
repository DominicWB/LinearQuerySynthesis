import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TAE
import LinearQuerySynthesis.Consistency.Generation.CampW9f.ColAX

set_option autoImplicit false

/-!
# Column environment `envCA` generator: the numbers as arithmetic expressions

* per level `i < J n`, over the 13 atoms `asLA n p i = [n, p, r, J, i, kL i, sL i, s (i+2), kL (i+1), eS (i+1),
 iB i, ocA i, nC]` (`ocA = WireCA.oc`, the offsets of the column stage): `caE`, the 73 numbers `prmCB i`,
 the 25 numbers `prmXA i` and ten numbers whose integer value (minus `zOff j`) is entry `j` of
 `ColT.zprms (CC i)` for `j ∉ {6, 7}` (entries `6, 7`, the root numerators, are the same at every level and
 are written by the root writer);
* `cpE` (`eS (i+1)` over 9 atoms), `cnE` (`nB i`, `nE i` of `WireCA` over 10 atoms), `c0E` (`iB 0` over
 the terminal atoms `asT`);
* `cgE`: the global numbers over `asGA n p = [n, p, r, J, nC]`: `prmG`, the table length `BWA`, the root
 parameters `bZ`, `eK`, `eK - 3`, the scale `2^bZ` and the bound `2^BWA`.

The package's static analysis (`AE.lt_of_static`, checks by `decide`) bounds every intermediate number by
`2^Z`, `Z = ZT n p = 2^20 (n + p + 1) + 2` (the terminal width).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12n

open Exec Gen Refined W12m

/-! ### The atoms -/

/-- The atoms of level `i`. -/
def asLA (n p i : ℕ) : List ℕ :=
  [n, p, RS.rCh n p, Prm.J n, i, AddrC.kL n i, AddrC.sL n i, Prm.s n (i + 1 + 1), AddrC.kL n (i + 1),
    Bin.PrmB.eS n p (i + 1), WireC.iB n p (RS.rCh n p) i, WireCA.oc n p (RS.rCh n p) i,
    WireC.iB n p (RS.rCh n p) (Prm.J n)]

/-- The global atoms. -/
def asGA (n p : ℕ) : List ℕ := [n, p, RS.rCh n p, Prm.J n, WireC.iB n p (RS.rCh n p) (Prm.J n)]

theorem asLA_length (n p i : ℕ) : (asLA n p i).length = 13 := rfl
theorem asGA_length (n p : ℕ) : (asGA n p).length = 5 := rfl

/--  The static bounds of the level atoms (`caL`). -/
def caL : List AE.SB := [(1, 1, 1, 1), (1, 1, 1, 1), (128, 1, 128, 1), (180, 1, 180, 1), (180, 1, 180, 1),
  (0, AE.dInf, 1, 1), (0, AE.dInf, 1, 1), (0, AE.dInf, 1, 1), (0, AE.dInf, 1, 1), (4096, 1, 4096, 1),
  (0, AE.dInf, 1024, 1), (0, AE.dInf, 2048, 1), (0, AE.dInf, 1024, 1)]

/-- The static bounds of the global atoms. -/
def caG : List AE.SB := [(1, 1, 1, 1), (1, 1, 1, 1), (128, 1, 128, 1), (180, 1, 180, 1), (0, AE.dInf, 1024, 1)]

/-! ### The expressions -/

/-- The 108 numbers of level `i`: `prmCB i`, `prmXA i`, and the natural parts of `zprms (CC i)`. -/
aeL_def caE (n p r i : ℕ) : [n, p, r, Prm.J n, i, AddrC.kL n i, AddrC.sL n i, Prm.s n (i + 1 + 1),
    AddrC.kL n (i + 1), Bin.PrmB.eS n p (i + 1), WireC.iB n p r i, WireCA.oc n p r i,
    WireC.iB n p r (Prm.J n)] ↦
  (WCA9.prmCB n p r i ++ WCA9.prmXA n p r i ++
    [2 ^ (WireC.cP n p r (WireCA.WWA n p r) i).eSc, 2 ^ (WireC.cP n p r (WireCA.WWA n p r) i).qQ,
      (WireC.cP n p r (WireCA.WWA n p r) i).k, (WireC.cP n p r (WireCA.WWA n p r) i).d,
      2 * (WireC.cP n p r (WireCA.WWA n p r) i).D, 2 ^ (WireC.cP n p r (WireCA.WWA n p r) i).bZ, 0, 0,
      2 ^ (2 * (WireC.cP n p r (WireCA.WWA n p r) i).bR),
      2 ^ ((WireC.cP n p r (WireCA.WWA n p r) i).qQ - (WireC.cP n p r (WireCA.WWA n p r) i).eM)])

/--  The input scale of level `i + 1` (`cpE`). -/
aeL_def cpE (n p r i : ℕ) : [n, p, r, Prm.J n, i, AddrC.kL n i, AddrC.sL n i, Prm.s n (i + 1 + 1),
    AddrC.kL n (i + 1)] ↦ [Bin.PrmB.eS n p (i + 1)]

/--  The input words and the entries of level `i + 1` of the column stage. -/
aeL_def cnE (n p r i : ℕ) : [n, p, r, Prm.J n, i, AddrC.kL n i, AddrC.sL n i, Prm.s n (i + 1 + 1),
    AddrC.kL n (i + 1), Bin.PrmB.eS n p (i + 1)] ↦ [WireC.nB n p i, WireCA.nE n p r i]

/--  The start of the input words (`c0E`). -/
aeL_def c0E (n p r : ℕ) : [n, p, r, Prm.J n, Prm.d₀ n, Prm.s n 1] ↦ [WireC.iB n p r 0]

/-- The global numbers. -/
aeL_def cgE (n p r : ℕ) : [n, p, r, Prm.J n, WireC.iB n p r (Prm.J n)] ↦
  (WCA9.prmG n p r ++ [WCA9.BWA n p r, Bin.PrmB.bZ n p, AddrC.eK n p, AddrC.eK n p - 3,
    2 ^ Bin.PrmB.bZ n p, 2 ^ WCA9.BWA n p r, 2 ^ (Bin.PrmB.bZ n p + 3), 2 ^ AddrC.eK n p])

theorem caE_length : caE.length = 108 := rfl
theorem cgE_length : cgE.length = 16 := rfl

/-! ### The static checks -/

set_option maxRecDepth 100000 in
theorem caE_wf : AE.wfL 1 caL caE = true := by decide
set_option maxRecDepth 100000 in
theorem caE_mx : AE.mxL caL caE ≤ 1048576 := by decide
theorem cpE_wf : AE.wfL 1 caL cpE = true := by decide
theorem cpE_mx : AE.mxL caL cpE ≤ 1048576 := by decide
theorem cnE_wf : AE.wfL 1 caL cnE = true := by decide
theorem cnE_mx : AE.mxL caL cnE ≤ 1048576 := by decide
theorem c0E_wf : AE.wfL 1 caT c0E = true := by decide
theorem c0E_mx : AE.mxL caT c0E ≤ 1048576 := by decide
set_option maxRecDepth 100000 in
theorem cgE_wf : AE.wfL 1 caG cgE = true := by decide
set_option maxRecDepth 100000 in
theorem cgE_mx : AE.mxL caG cgE ≤ 1048576 := by decide

/-- The `j`-th expression of a list. -/
def ge (es : List AE) (j : ℕ) : AE := es.getD j (.lit 0)

theorem ge_mem {es : List AE} {j : ℕ} (hj : j < es.length) : ge es j ∈ es := by
  unfold ge; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _

theorem ge_eval (es : List AE) (as : List ℕ) {j : ℕ} (hj : j < es.length) :
    (ge es j).eval as = (es.map (AE.eval as)).getD j 0 := by
  unfold ge
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map]

theorem cn0_st : (ge cnE 0).st caL = (0, 2000, 387, 1) := by decide
theorem cn1_st : (ge cnE 1).st caL = (1588, 2000, 404, 1) := by decide

end W12n

end IBC

end LinearQuerySynthesis

