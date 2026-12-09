import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.WTbE

set_option autoImplicit false

/-!
The numbers of `WCT.envCb n p r` (`r = RS.rCh n p`) reflected (`aeL%`) into expressions over atoms:

* per level `i < J n`, over the 13 atoms `asL n p i = [n, p, r, J, i, kL i, sL i, s (i+2), kL (i+1),
  eS (i+1), iB i, oc i, nC]`: `cbE` (the 73 + 31 natural table entries `prmCB ++ prmX`), `czE` (the eight
  natural parts of the integer entries `zprms`);
* the per-level recursions over a prefix of the same atoms: `cpE` (`eS (i+1)`, 9 atoms) and `cnE`
  (`nB i`, `nE i`, 10 atoms);
* the global numbers over `asG n p = asT n p ++ [nC]`: `cgE` (`prmG`, the table lengths, precisions, indices,
  the starts `iB 0`, `oc 0`, and four powers that bound the lengths below the width).

Every atom is bounded (`atomsOK_asL` for `i < J n`, `atomsOK_asG`), with `iB i ≤ 2^{1024 T}`, `oc i ≤ 2^{2048 T}`
(`iB_le`, `oc_le`, from the static bounds of `nB`, `nE` by `AE.sound`), and the static analysis puts every
intermediate number below `2^Z`, `Z = ZT n p`, the width of the terminal stage.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined

/-! ### The atoms -/

/-- The atoms of level `i`. -/
def asL (n p i : ℕ) : List ℕ :=
  [n, p, RS.rCh n p, Prm.J n, i, AddrC.kL n i, AddrC.sL n i, Prm.s n (i + 1 + 1), AddrC.kL n (i + 1),
    Bin.PrmB.eS n p (i + 1), WireC.iB n p (RS.rCh n p) i, WireC.oc n p (RS.rCh n p) i,
    WireC.iB n p (RS.rCh n p) (Prm.J n)]

/-- The global atoms. -/
def asG (n p : ℕ) : List ℕ := [n, p, RS.rCh n p, Prm.J n, Prm.d₀ n, Prm.s n 1, WireC.iB n p (RS.rCh n p) (Prm.J n)]

theorem asL_length (n p i : ℕ) : (asL n p i).length = 13 := rfl
theorem asG_length (n p : ℕ) : (asG n p).length = 7 := rfl

def caL : List AE.SB := [(1, 1, 1, 1), (1, 1, 1, 1), (128, 1, 128, 1), (180, 1, 180, 1), (180, 1, 180, 1),
  (0, AE.dInf, 1, 1), (0, AE.dInf, 1, 1), (0, AE.dInf, 1, 1), (0, AE.dInf, 1, 1), (4096, 1, 4096, 1),
  (0, AE.dInf, 1024, 1), (0, AE.dInf, 2048, 1), (0, AE.dInf, 1024, 1)]

def caG : List AE.SB := caT ++ [(0, AE.dInf, 1024, 1)]

/-! ### The expressions -/

/-- The 104 natural entries of level `i`. -/
aeL_def cbE (n p r i : ℕ) : [n, p, r, Prm.J n, i, AddrC.kL n i, AddrC.sL n i, Prm.s n (i + 1 + 1),
    AddrC.kL n (i + 1), Bin.PrmB.eS n p (i + 1), WireC.iB n p r i, WireC.oc n p r i,
    WireC.iB n p r (Prm.J n)] ↦ (WCT.prmCB n p r i ++ WCT.prmX n p r i)

/-- The natural parts of the integer entries of level `i`. -/
aeL_def czE (n p r i : ℕ) : [n, p, r, Prm.J n, i, AddrC.kL n i, AddrC.sL n i, Prm.s n (i + 1 + 1),
    AddrC.kL n (i + 1), Bin.PrmB.eS n p (i + 1), WireC.iB n p r i, WireC.oc n p r i,
    WireC.iB n p r (Prm.J n)] ↦
  [2 ^ (WireC.cP n p r (WireC.WW n p r) i).eSc, 2 ^ (WireC.cP n p r (WireC.WW n p r) i).qQ,
    (WireC.cP n p r (WireC.WW n p r) i).k, (WireC.cP n p r (WireC.WW n p r) i).d,
    2 * (WireC.cP n p r (WireC.WW n p r) i).D, 2 ^ (WireC.cP n p r (WireC.WW n p r) i).bZ,
    2 ^ (2 * (WireC.cP n p r (WireC.WW n p r) i).bR),
    2 ^ ((WireC.cP n p r (WireC.WW n p r) i).qQ - (WireC.cP n p r (WireC.WW n p r) i).eM)]

/-- The input scale of level `i + 1`. -/
aeL_def cpE (n p r i : ℕ) : [n, p, r, Prm.J n, i, AddrC.kL n i, AddrC.sL n i, Prm.s n (i + 1 + 1),
    AddrC.kL n (i + 1)] ↦ [Bin.PrmB.eS n p (i + 1)]

/-- The input words and the entries of level `i + 1`. -/
aeL_def cnE (n p r i : ℕ) : [n, p, r, Prm.J n, i, AddrC.kL n i, AddrC.sL n i, Prm.s n (i + 1 + 1),
    AddrC.kL n (i + 1), Bin.PrmB.eS n p (i + 1)] ↦ [WireC.nB n p i, WireC.nE n p r i]

/-- The start of the input words. -/
aeL_def c0E (n p r : ℕ) : [n, p, r, Prm.J n, Prm.d₀ n, Prm.s n 1] ↦ [WireC.iB n p r 0]

/-- The global numbers. -/
aeL_def cgE (n p r : ℕ) : [n, p, r, Prm.J n, Prm.d₀ n, Prm.s n 1, WireC.iB n p r (Prm.J n)] ↦
  (WCT.prmG n p r ++ [WCT.BW n p r, WireC.oc n p r 0, Prm.prec n p, Prm.bB n p, Bin.PrmB.bZ n p,
    AddrC.eK n p, CfB.bP r (Prm.bB n p), Prm.bB n p - 3, AddrC.eK n p - 3, Prm.bB n p - 1, AddrC.eK n p - 1,
    Prm.J n + 1, 2 ^ Bin.PrmB.bZ n p,
    2 ^ WCT.BW n p r, 2 ^ (Prm.bB n p + Prm.prec n p + 1), 2 ^ (AddrC.eK n p + Bin.PrmB.bZ n p + 1),
    2 ^ (Prm.bB n p + CfB.bP r (Prm.bB n p) + 1)])

theorem cbE_length : cbE.length = 104 := rfl
theorem czE_length : czE.length = 8 := rfl
theorem cgE_length : cgE.length = 25 := rfl

/-! ### The static checks -/

set_option maxRecDepth 100000 in
theorem cbE_wf : AE.wfL 1 caL cbE = true := by decide
set_option maxRecDepth 100000 in
theorem cbE_mx : AE.mxL caL cbE ≤ 1048576 := by decide
set_option maxRecDepth 100000 in
theorem czE_wf : AE.wfL 1 caL czE = true := by decide
set_option maxRecDepth 100000 in
theorem czE_mx : AE.mxL caL czE ≤ 1048576 := by decide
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
theorem cn1_st : (ge cnE 1).st caL = (10214, 2000, 409, 1) := by decide

end W1gc

end IBC

end LinearQuerySynthesis
