import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefBlkA
import LinearQuerySynthesis.Refined.WireColR

/-!
# The column-word block and the column stage without angle blocks

`ClA.ColA`: the prefix of `ClC.CPar.Col` (the selection of the two column words: label code, left
ends, lengths, the selected entry `star g̃ = (X, Y)` at `sP o 4`, `sP o 5` and `sP o 10`, `sP o 11`,
flags), then two `CfA.CoefA` blocks on the selected entries (H.4, `oracle_synthesis_10-12-26.tex:2675`),
then the parities of the two words of `Bin.OWA.oracleBitWireA`. The angle blocks `AngC.Ang`
(`ColCirc.lean:311-312`), the record words, the gate blocks and the residue words `ClW.kE` of
`ClW.ColW` are not part of the block.

`WireCA`: the column stage of `WireC` with the block `ColA`, at the word length `WWA` (`WireC.WW`
without `(prec + 3)(b_B + 1)`, without the gate term, with the coefficient term at precision `r`).
Same inputs (`WireC.srcC`, `WireC.nC`, `WireC.xC`).
-/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace ClA

open SLC SLC.WExp Exec FbC ClC Refined Refined.XC

variable (C : CPar) (q r β Kh : ℕ)

/-- The start of the first coefficient block. -/
abbrev oC1 (o : ℕ) : ℕ := o + C.nPre

/-- The start of the second coefficient block. -/
abbrev oC2 (o : ℕ) : ℕ := oC1 C o + CfA.nB q

/-- The start of the parities. -/
abbrev oPW (o : ℕ) : ℕ := oC2 C q o + CfA.nB q

/-- The number of words of the block. -/
abbrev nCW : ℕ := C.nPre + 2 * CfA.nB q + 2

/-- The parities of the two words of `oracleBitWireA` (label code, `l`, `d`, coefficient fields; the
residue field is zero). -/
def parE (o u : ℕ) : WExp :=
  if u = 0 then
    add (add (add (TmC.TPar.bitDot (C.sP o 0) 0 C.K₁)
      (TmC.TPar.bitDot (C.sP o 1) C.K₁ (q + 1)))
      (TmC.TPar.bitDot (C.sP o 3) (C.K₁ + (q + 1)) (q + 1)))
      (var (CfA.pP q (oC1 C o)))
  else
    add (add (TmC.TPar.bitDot (C.sP o 7) C.K₁ (q + 1))
      (TmC.TPar.bitDot (C.sP o 9) (C.K₁ + (q + 1)) (q + 1)))
      (var (CfA.pP q (oC2 C q o)))

/-- **The column-word block with amplitude-coefficient records.** -/
def ColA (pq pρ pκ pW pB o : ℕ) : List XE :=
  (List.ofFn (fun u : Fin C.nPre => C.preE pq pρ pκ pW pB o u)).map XE.e ++
    CfA.CoefA C.W q r Kh (C.sP o 3) (C.sP o 4) (C.sP o 5) (C.K₁ + ClW.KR q β) (oC1 C o) ++
    CfA.CoefA C.W q r Kh (C.sP o 9) (C.sP o 10) (C.sP o 11) (C.K₁ + ClW.KR q β) (oC2 C q o) ++
    List.ofFn (fun u : Fin 2 => XE.e (parE C q o u))

theorem ColA_length (pq pρ pκ pW pB o : ℕ) :
    (ColA C q r β Kh pq pρ pκ pW pB o).length = nCW C q := by
  simp only [ColA, List.length_append, List.length_map, List.length_ofFn, CfA.CoefA_length]
  show _ = C.nPre + 2 * CfA.nB q + 2
  omega

end ClA

namespace Refined

namespace WireCA

open SLC SLC.WExp XC Exec FbC Bin WireC

variable (n p r : ℕ)

/-- **The word length of the new column stage**: `WireC.WW` without the angle term
`(prec + 3)(b_B + 1)` and the gate term, with the coefficient term at precision `r`. Linear in
`n + p + r`. -/
def WWA : ℕ :=
  PrmB.Wh n p + 20 * VW n p r + 2 * (Prm.bR n p + 1) + 2 * Prm.J n + 4 * OW.jW n +
    (4 * (r + VW n p r + 4) + 2 * r + 3 * Prm.qQ n p + 3 * Prm.Kh n p + 62) + 64

/-- The number of words of the block of level `i + 1`. -/
abbrev nCWL (i : ℕ) : ℕ := ClA.nCW (cP n p r 0 i) (Prm.qQ n p)

/-- The number of entries of level `i + 1`. -/
abbrev nE (i : ℕ) : ℕ := 2 + nCWL n p r i + 1

/-- The first entry of level `i + 1`. -/
def oc : ℕ → ℕ
  | 0 => nC n p r + 2
  | i + 1 => oc i + nE n p r i

/-- The column bit, the padded index, the block and the selection word of level `i + 1`. -/
abbrev pv (i : ℕ) : ℕ := oc n p r i
abbrev pρ (i : ℕ) : ℕ := oc n p r i + 1
abbrev oCo (i : ℕ) : ℕ := oc n p r i + 2
abbrev pSel (i : ℕ) : ℕ := oCo n p r i + nCWL n p r i

/-- The output word. -/
abbrev outCA : ℕ := oc n p r (Prm.J n)

/-- The padded index `v_X X` of level `i + 1`. -/
def rhoE (i : ℕ) : WExp := mul (var (pv n p r i)) (var (KMc n p r + 4))

/-- The selection word of level `i + 1`. -/
def selE (W i : ℕ) : WExp :=
  mul (mul (eqE W (var (KMc n p r + 1)) (cst ((i + 1 : ℕ) : ℤ))) (var (pv n p r i)))
    (add (mul (kd1 n p r W) (var (ClA.oPW (cP n p r W i) (Prm.qQ n p) (oCo n p r i))))
      (mul (kd2 n p r W) (var (ClA.oPW (cP n p r W i) (Prm.qQ n p) (oCo n p r i) + 1))))

/-- **The block of level `i + 1`.** -/
def blkW (W i : ℕ) : List XE :=
  [XE.e (vxE n p r W i), XE.e (rhoE n p r i)] ++
    (ClA.ColA (cP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (pq n p r) (pρ n p r i)
      (KMc n p r + 2) (WireC.pW n p r i) (pB n p r i) (oCo n p r i) ++ [XE.e (selE n p r W i)])

/-- The blocks of the levels below `i`. -/
def blksW (W : ℕ) : ℕ → List XE
  | 0 => []
  | i + 1 => blksW W i ++ blkW n p r W i

/-- The output: the validity bit times the sum of the selection words. -/
def finE : WExp := mul (var (KMc n p r)) (sumF (Prm.J n) fun i => var (pSel n p r i))

/-- **The program of the new column stage** (same inputs as `WireC.progC`). -/
def progCA : List XE :=
  [XE.e (preN n p r), XE.e (preQ n p r)] ++ (blksW n p r (WWA n p r) (Prm.J n) ++ [XE.e (finE n p r)])

/-- **The compiled circuit of the new column stage.** -/
def circCA : List Gt := xwcirc (WWA n p r) (nC n p r) (xletsProg (nC n p r) (progCA n p r))

/-- The wires of a variable of the stage. -/
def outWCA (u : ℕ) : List ℕ :=
  xwout (WWA n p r) (nC n p r) (xletsProg (nC n p r) (progCA n p r))
    (xletsReg (nC n p r) (progCA n p r) u)

/-- **The values of the new column stage** on the inputs `WireC.xC` (those of `WireC.GC`). -/
noncomputable def GCA (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (OW.width n p r) → ZMod 2) : ℕ → ℤ :=
  xletsEval (progCA n p r) (xC n p r Uin a) (nC n p r)

end WireCA

end Refined

end LinearQuerySynthesis
