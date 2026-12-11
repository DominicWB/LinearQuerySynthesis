import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.A1Cor
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.ExactSize

/-!
# Arbitrary-accuracy classical bounds of Theorem A.2 and Table 1

Defines the indexed evaluator `evalA2`, the arbitrary-accuracy classical proposition `ClassicalA2`
(Eq. (A.9) and evaluation cost `O(S v)`), and the row-replaced circuit `WireS.oracleCircS` (the
published arbitrary-accuracy endpoint `Refined.RS.GenA2.refined_wire_gen_D` uses the assembled
circuit with amplitude-coefficient slots and the Boolean-block row decoder `WireD.oracleCircD`).

* Eq. (A.9): "A deterministic classical compiler constructs a single
  bounded-fan-in Boolean evaluator of size $S=\mathcal{O}\!\left(N^2[N+\log(1/\eps)]\log^2(N/\eps)\right)$."
* Theorem A.2, after Eq. (A.9): "In the indexed bit-cost model, evaluating its explicit gate list at one input takes
  $\mathcal{O}(Sv)$ bit operations and generating the list takes $\mathcal{O}(Sv^2)$, where
  $v=\Theta\bigl(\log(N\log(1/\eps))\bigr)$."
* Eq. (A.8): $p=\lceil\log(1/\eps)\rceil$, $b=n+p+1$, $v=1+n+\lceil\log(b+2)\rceil$, with $n\ge1$ as assumed in Theorem A.2.
* Theorem A.1: "The time to compile $f$, its Boolean circuit size and the cost of evaluating
  one bit are each bounded by $N^4\poly(n+p)$ bit operations or gates, as appropriate."

Specifications in this module:

The specifications below are stated for an evaluator family existentially (a circuit for the queried
oracle bit `OW.oracleBitWire`, its size, and its indexed evaluation cost); this module defines the
row-replaced circuit `WireS.oracleCircS`, while the published arbitrary-accuracy Theorem A.2 endpoint
`Refined.RS.GenA2.refined_wire_gen_D` instantiates the full Boolean-block/amplitude-coefficient circuit
`WireD.oracleCircD`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

-- Uses `IBC.SA2` and `IBC.vA2` imported from `Consistency.Generation.Camp.D1.Statements`.

namespace Refined

namespace BitEval

open SLC Gen Exec RandomSubcubic Bin

/-- **The indexed evaluator of a Boolean circuit at one address**: runs `evalBits` (`Combined/BitEvaluation.lean`)
on the serialised gate list at field width `3 + ⌈log₂(A + G + 1)⌉`. Because `evalBits` returns the last
evaluated gate value (or `0` when `C.gates` is empty) without reading `C.out`, agreement with `C.eval`
applies to nonempty well-formed circuits whose output wire is the final gate (`C.out = k + C.gates.length - 1`). -/
noncomputable def evalA2 {k : ℕ} (C : BCirc k) (a : Fin k → ZMod 2) : Cnt (ZMod 2) :=
  evalBits (EvaluateBit.width k C.gates.length) C.gates.length (List.ofFn a)
    (ProductSerial.emit (EvaluateBit.width k C.gates.length) C.gates).val

/-- The evaluator of the existing wire oracle is `evalA2` of its circuit. -/
theorem wireEval_eq_evalA2 (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (OW.width n p r) → ZMod 2) :
    wireEval n p r Uin a = evalA2 (WireM.oracleCircW n p r Uin) a := rfl

/-- **The classical clauses of Theorem A.2 for a family `G` of Boolean circuits** on the address of
the queried oracle (`OW.width n p (rCh n p)` bits): for some constant `C`, for every `n ≥ 1`, `p` and
admissible input `U_in`, the circuit computes the queried oracle bit `OW.oracleBitWire` at every
address, has at most `C S` gates (Eq. (A.9), `S = IBC.SA2 n p`), and its indexed evaluation at one
address returns that bit at a cost of at most `C S v` (Theorem A.2, with `v = IBC.vA2 n p`). The circuit's gates
are `NOT`, `AND`, `XOR` and constants (`Gt`): bounded fan-in. -/
def ClassicalA2 (G : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) →
    BCirc (OW.width n p (RS.rCh n p))) : Prop :=
  ∃ C : ℕ, ∀ (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
    1 ≤ n → AddrP.Adm n p Uin →
    (∀ a, (G n p Uin).eval a = OW.oracleBitWire n p (RS.rCh n p) Uin a) ∧
    (G n p Uin).gates.length ≤ C * IBC.SA2 n p ∧
    ∀ a, (evalA2 (G n p Uin) a).val = OW.oracleBitWire n p (RS.rCh n p) Uin a ∧
      (evalA2 (G n p Uin) a).cost ≤ C * (IBC.SA2 n p * IBC.vA2 n p)


end BitEval

end Refined

/-!  ## The row-word block with one product per floor -/

namespace RwC

namespace RPar

open SLC SLC.WExp Exec FbC

variable (R : RPar)

/-- The register fields and the scalars, with the magic multiplier of `m` in word `15`. -/
def aES (pq pm pu pok o : ℕ) : ℕ → WExp
  | 15 => sumE ((List.range R.L).map fun j =>
      mul (Prm.eqW R.W (var (o + 5)) (cst ((j + 1 : ℕ) : ℤ)))
        (cst (((2 ^ R.tD + (j + 1) - 1) / (j + 1) : ℕ) : ℤ)))
  | _ + 16 => cst 0
  | j => R.aE pq pm pu pok o j

/-- `⌊Q C_x M / 2^{tD}⌋ = ⌊Q C_x / m⌋` for `1 ≤ m ≤ L`, else `0`. -/
def FgES (o x : ℕ) : WExp :=
  sar (mul (mul (cst (R.Q : ℤ)) (var (R.pCc o x))) (var (o + 15))) R.tD

/-- The prefix counts and the floors, with `FgES`. -/
def bES (pu o v : ℕ) : WExp :=
  if v % 2 = 0 then
    (if v / 2 = 0 then cst 0 else add (var (R.pCc o (v / 2 - 1))) (R.selE pu o (v / 2 - 1)))
  else
    add (mul (var (o + 13)) (R.FgES o (v / 2)))
      (mul (sub (cst 1) (var (o + 13))) (R.FbE o (v / 2)))

/-- The words before the gate blocks, with `aES` and `bES`. -/
def preES (pq pm pu pok o u : ℕ) : WExp :=
  if u < R.nA then R.aES pq pm pu pok o u
  else if u < R.oC then R.bES pu o (u - R.oB)
  else if u < R.oD then R.cE o (u - R.oC)
  else R.dE o (u - R.oD)

/-- **The row-word block with one product per floor.** -/
def RowS (pq pm pu pok o : ℕ) : List WExp :=
  List.ofFn (fun u : Fin R.nPre => R.preES pq pm pu pok o u) ++
    GtC.Gate R.W R.qQ R.bF (o + R.oD + 3) (R.oG1 o) ++
    GtC.Gate R.W R.qQ R.bF (o + R.oD + 6) (R.oG2 o) ++
    List.ofFn (fun u : Fin 2 => R.parE o u)

end RPar

end RwC

namespace SLC

namespace WExp

/-- The number of product nodes of an expression (each costs `Θ(W²)` gates in the word compiler;
every other node `O(W)`). -/
def mulCnt : WExp → ℕ
  | var _ => 0
  | cst _ => 0
  | add a b => mulCnt a + mulCnt b
  | sub a b => mulCnt a + mulCnt b
  | mul a b => mulCnt a + mulCnt b + 1
  | sar a _ => mulCnt a

end WExp

end SLC

namespace RwC

namespace RPar

open SLC SLC.WExp



end RPar

end RwC

/-!  ## Row-replaced Boolean evaluator circuit (`WireS.oracleCircS`; `refined_wire_gen_D` uses `WireD.oracleCircD`) -/

namespace RwW

open SLC SLC.WExp Exec FbC RwC Refined Refined.XC

/-- **The row word with one product per floor**: `RowS`, then the tail of `RowW` (the constant word,
the two coefficient blocks and the parities). Same length and layout as `RowW`. -/
def RowWS (R : RwC.RPar) (q r β Kh : ℕ) (wr wi : ℤ) (pq pm pu pok o : ℕ) : List XE :=
  (R.RowS pq pm pu pok o).map XE.e ++ (RowW R q r β Kh wr wi pq pm pu pok o).drop R.nRow

end RwW

namespace Refined

namespace WireRS

open SLC SLC.WExp XC Exec Bin

section Params

variable (n p r : ℕ)

/-- **The word length of the corrected row stage**: `WireR.WWr` with `t_D (11 L + 26)` replaced by
`32 t_D`. -/
def WWrS : ℕ :=
  WireR.WWr n p r - WireR.tDw n p r * (11 * Prm.L n p + 26) + WireR.tDw n p r * 32

/-- The row-word block of level `i + 1` with `RowS`. -/
abbrev rowBS (W i : ℕ) : List XE :=
  RwW.RowWS (WireR.rP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r)
    (WireT.wiR n p r) (WireR.pq n p r i) ((AddrR.dP n p W i).pSd (WireR.oDe n p r i))
    ((AddrR.dP n p W i).oU (WireR.oDe n p r i)) ((AddrR.dP n p W i).pOk (WireR.oDe n p r i))
    (WireR.oRw n p r i)

/-- The block of level `i + 1` (as `WireR.blkW`, with `rowBS`). -/
def blkWS (W i : ℕ) : List XE :=
  [XE.e (WireR.vrE n p r W i), XE.e (WireR.mrE n p r i), XE.e (WireR.arE n p r i),
      XE.e (WireR.qrE n p r i)] ++
    (((AddrR.dP n p W i).Lev (WireR.gB n p r i) (WireR.oDe n p r i)).map XE.e ++
      (rowBS n p r W i ++ [XE.e (WireR.selE n p r W i)]))

/-- The blocks of the levels below `i`. -/
def blksWS (W : ℕ) : ℕ → List XE
  | 0 => []
  | i + 1 => blksWS W i ++ blkWS n p r W i

/-- **The program of the corrected row stage.** -/
def progRS : List XE :=
  [XE.e (WireR.preN n p r), XE.e (WireR.preM n p r), XE.e (WireR.preA n p r)] ++
    (blksWS n p r (WWrS n p r) (Prm.J n) ++ [XE.e (WireR.finE n p r)])

/-- The circuit of the corrected row stage. -/
def circRS : List Gt :=
  xwcirc (WWrS n p r) (WireR.nIn n p r) (xletsProg (WireR.nIn n p r) (progRS n p r))

/-- The output word of variable `u`. -/
def outWRS (u : ℕ) : List ℕ :=
  xwout (WWrS n p r) (WireR.nIn n p r) (xletsProg (WireR.nIn n p r) (progRS n p r))
    (xletsReg (WireR.nIn n p r) (progRS n p r) u)

variable (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
  (a : Fin (OW.width n p r) → ZMod 2)

/-- The values of the corrected row stage at the address `a`. -/
noncomputable def GRS : ℕ → ℤ :=
  xletsEval (progRS n p r) (WireR.xR n p r Uin a) (WireR.nIn n p r)

end Params

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}






end WireRS

/-!  ### The other stages in table form -/





namespace WireS

open SLC SLC.WExp XC Exec Bin

section Full

variable (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))

/-- The corrected row stage, relocated after the column stage. -/
noncomputable def gRS : List Gt :=
  (WireRS.circRS n p r).map
    (Gt.reloc (WireM.relAt n p r Uin (WireR.srcR n p r) (WireRS.WWrS n p r) (WireR.nIn n p r)
      (WireM.bR n p r Uin)))

/-- The start of the permutation stage. -/
noncomputable def bQS : ℕ := WireM.bR n p r Uin + (gRS n p r Uin).length

/-- The permutation stage. -/
noncomputable def gQS : List Gt :=
  (WireQ.circQ n p).map
    (Gt.reloc (WireM.relAt n p r Uin (WireQ.srcQ n p r) (WireQ.Wq n p) (WireQ.nInq n p)
      (bQS n p r Uin)))

/-- The first wire after the four stages. -/
noncomputable def bXS : ℕ := bQS n p r Uin + (gQS n p r Uin).length

/-- The output wires of the corrected row stage and of the permutation stage. -/
noncomputable def oRS : ℕ :=
  WireM.relAt n p r Uin (WireR.srcR n p r) (WireRS.WWrS n p r) (WireR.nIn n p r) (WireM.bR n p r Uin)
    ((WireRS.outWRS n p r (WireR.outR n p r)).headD 0)
noncomputable def oQS : ℕ :=
  WireM.relAt n p r Uin (WireQ.srcQ n p r) (WireQ.Wq n p) (WireQ.nInq n p) (bQS n p r Uin)
    ((WireQ.outWQ n p (WireQ.outq n p)).headD 0)

/-- The three exclusive-or gates. -/
noncomputable def gXS : List Gt :=
  [Gt.xor (WireM.oT n p r Uin) (WireM.oC n p r Uin), Gt.xor (bXS n p r Uin) (oRS n p r Uin),
    Gt.xor (bXS n p r Uin + 1) (oQS n p r Uin)]

/-- Auxiliary specification `oracleCircS`. -/
noncomputable def oracleCircS : BCirc (OW.width n p r) where
  gates := WireM.gates1 n p r Uin ++ (WireM.gT n p r Uin ++ (WireM.gC n p r Uin ++
    (gRS n p r Uin ++ (gQS n p r Uin ++ gXS n p r Uin))))
  out := bXS n p r Uin + 2

end Full

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}





end WireS

end Refined

namespace Refined

/-!  ## Counting interface and the witness interface -/

namespace XC

open SLC

/-- The products of an entry: product nodes, and one for a division or a square root (each costs
`Θ(W²)` gates; every other node `O(W)`). -/
def XE.mulCnt : XE → ℕ
  | .e x => x.mulCnt
  | .div _ _ => 1
  | .sqrt _ => 1

/-- The products of a let-program. -/
def xletsMul (xs : List XE) : ℕ := (xs.map XE.mulCnt).sum


end XC

namespace BitEval


end BitEval

end Refined

end LinearQuerySynthesis
