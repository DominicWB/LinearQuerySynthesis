import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW

/-!
# The decoder of the Theorem A.2 evaluator at bit level, and the restated targets

* l.875-878, Eq. (A.9) `eq:refined-table-size`: "A deterministic classical compiler constructs a single
 bounded-fan-in Boolean evaluator of size $S=\mathcal{O}\!\left(N^2[N+\log(1/\eps)]\log^2(N/\eps)\right)$."
* l.880: "In the indexed bit-cost model, evaluating its explicit gate list at one input takes
 $\mathcal{O}(Sv)$ bit operations and generating the list takes $\mathcal{O}(Sv^2)$..."
* l.2656-2659 ("Decoding at the requested depth"): "Gaussian elimination can be unrolled with fixed pivot
 scans and masked row interchanges; this takes $\mathcal{O}(t^3)$ field operations, with at most
 $\mathcal{O}(t)$ field inversions. Evaluating the polynomial at every label costs $\mathcal{O}(s t)$
 field operations." and "a field product costs $\mathcal{O}(m^2)$ Boolean gates".

* `prBB`, `rrBB` (pivot row, row of the pivot index), `srBB` (source rows), `elBB` (eliminated rows,
 through `addMulEB`), `nwBB` (new matrix), and `e2BB` (locator values): the blocks cubic in `t`;
* `ivBB`, `nrBB`, `sBB` (inversion chain, normalised row, squares of the power sums, through `mulEB`):
 not needed for Eq. (A.9), but then no product of two bits is left and the `W²` term of the gate table
 drops from `(m+1)⁴` to `(m+1)` (via `LevB_mulCnt_le_sharp` and `LevB_size_le_sharp` in
 `Generation/AFExtra/Counts.lean`, converted to gates by `XC.xwcirc_length` and the exact identity `XC.xcomp_length` (`LinearQuerySynthesis/Consistency/Generation/Camp/D4/ExactSize.lean:173`, under its width premise)).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

/-! ## The bit gadgets and the new blocks of the decoder -/

namespace DecC

open SLC SLC.WExp XC

/-- **AND of two bits without a word product**: `⌊(x + y)/2⌋` (one sum and one shift, `O(W)` gates).
Equal to `x y` when `x, y ∈ {0, 1}`. -/
def andB (x y : WExp) : WExp := sar (add x y) 1

/-- **Bit `0` without a word product**: `x - (⌊x/2⌋ + ⌊x/2⌋) = x mod 2` for every integer `x` (the value
of `bitE x 0`, which multiplies by the constant `2`). -/
def parB (x : WExp) : WExp := sub x (add (sar x 1) (sar x 1))

/-- **Selection of bits by a bit without word products**: `andB f a + andB (1 - f) b`. Equal to
`selX f a b = f a + (1 - f) b` when `f, a, b ∈ {0, 1}`. -/
def selB (f a b : WExp) : WExp := add (andB f a) (andB (sub (cst 1) f) b)

namespace DPar

variable (D : DPar)

/-- **Bit `h` of `a + b c` over `𝔽_{2^m}` without word products** (the value of `addMulE`): the parity of
`a_h + Σ_{u,v} [e_u e_v]_h b_u c_v`, every term an `andB` of the constant bit and two bits. No product
node, `24 m² + 6 m + 13` nodes. -/
def addMulEB (pa : ℕ) (pb pc : ℕ → ℕ) (h : ℕ) : WExp :=
  parB (add (var pa) (sumF D.m fun u => sumF D.m fun v =>
    andB (andB (cst (D.rt u v h)) (var (pb u))) (var (pc v))))

/-- **Bit `h` of `a b` over `𝔽_{2^m}` without word products** (the value of `mulE`): the parity of
`Σ_{u,v} [e_u e_v]_h a_u b_v`, every term an `andB`. No product node, `18 m² + 6 m + 7` nodes. -/
def mulEB (pa pb : ℕ → ℕ) (h : ℕ) : WExp :=
  parB (sumF D.m fun u => sumF D.m fun v => andB (andB (cst (D.rt u v h)) (var (pa u))) (var (pb v)))

section Col

variable (t : ℕ) (pM : ℕ → ℕ → ℕ → ℕ) (pr c o : ℕ)

/-- The pivot row `∑_x [fst x] M_x` (as `prB`, with `andB`). -/
def prBB : List WExp := List.ofFn fun w : Fin (D.nM t) =>
  sumF t fun x => andB (var (oFs t o + x)) (var (pM x ((w : ℕ) / D.m) ((w : ℕ) % D.m)))

/-- The row `∑_x [x = r] M_x` (as `rrB`, with `andB`). -/
def rrBB : List WExp := List.ofFn fun w : Fin (D.nM t) =>
  sumF t fun x => andB (var (o + x)) (var (pM x ((w : ℕ) / D.m) ((w : ℕ) % D.m)))

/-- The inverse chain (as `ivB`, with `mulEB`). -/
def ivBB : List WExp := List.ofFn fun w : Fin (2 * (D.m * D.m)) =>
  if (w : ℕ) / D.m = 0 then cst (if (w : ℕ) % D.m = 0 then 1 else 0)
  else if (w : ℕ) / D.m % 2 = 1 then
    D.mulEB (fun v => D.oIv t o + ((w : ℕ) / D.m - 1) * D.m + v)
      (fun v => D.oIv t o + ((w : ℕ) / D.m - 1) * D.m + v) ((w : ℕ) % D.m)
  else
    D.mulEB (fun v => D.oIv t o + ((w : ℕ) / D.m - 1) * D.m + v) (fun v => oPR t o + c * D.m + v)
      ((w : ℕ) % D.m)

/-- The normalised pivot row (as `nrB`, with `mulEB`). -/
def nrBB : List WExp := List.ofFn fun w : Fin (D.nM t) =>
  D.mulEB (fun v => oPR t o + (w : ℕ) / D.m * D.m + v)
    (fun v => D.oIv t o + (2 * D.m - 1) * D.m + v) ((w : ℕ) % D.m)

/-- The source rows `[fst x] RR + [¬ fst x] M_x` (as `srB`, with `selB`). -/
def srBB : List WExp := List.ofFn fun w : Fin (D.nX t) =>
  selB (var (oFs t o + (w : ℕ) / D.nM t))
    (var (D.oRR t o + (w : ℕ) % D.nM t))
    (var (pM ((w : ℕ) / D.nM t) ((w : ℕ) / D.m % (t + 1)) ((w : ℕ) % D.m)))

/-- The eliminated rows `SRC_x + SRC_{x,c} NR` (as `elB`, with `addMulEB`). -/
def elBB : List WExp := List.ofFn fun w : Fin (D.nX t) =>
  D.addMulEB (D.oSr t o + w) (fun u => D.oSr t o + (w : ℕ) / D.nM t * D.nM t + c * D.m + u)
    (fun v => D.oNR t o + (w : ℕ) / D.m % (t + 1) * D.m + v) ((w : ℕ) % D.m)

/-- The new matrix `fnd ([x = r] NR + [x ≠ r] E) + (1 - fnd) M` (as `nwB`, with `selB`). -/
def nwBB : List WExp := List.ofFn fun w : Fin (D.nX t) =>
  selB (var (oFd t o))
    (selB (var (o + (w : ℕ) / D.nM t)) (var (D.oNR t o + (w : ℕ) % D.nM t)) (var (D.oEl t o + w)))
    (var (pM ((w : ℕ) / D.nM t) ((w : ℕ) / D.m % (t + 1)) ((w : ℕ) % D.m)))

/-- **The block of column `c` at bit level**: `colB` with `prBB, rrBB, ivBB, nrBB, srBB, elBB, nwBB`.
Same length and layout as `colB`. -/
def colBB : List WExp :=
  D.isrB t pr ++ geB t o ++ D.candB t pM c o ++ npB t o ++ fsB t o ++ [fdE t o] ++
    D.prBB t pM o ++ D.rrBB t pM o ++ D.ivBB t c o ++ D.nrBB t o ++ D.srBB t pM o ++ D.elBB t c o ++
    D.nwBB t pM o ++ [add (var pr) (var (oFd t o))]

end Col

section Round

variable (j : ℕ)

/-- The power-sum bits (as `sB`; the squares with `mulEB`, the parities unchanged: they multiply the
multiplicities, which are not bits, by constant bits). -/
def sBB (pw pd o : ℕ) : List WExp := List.ofFn fun w : Fin (D.nS j) =>
  if ((w : ℕ) / D.m) % 2 = 0 then
    bitE (sub (var (pw + (w : ℕ) / D.m / 2 * D.m + (w : ℕ) % D.m))
      (sumF D.s fun i => mul (cst (D.bn ((w : ℕ) / D.m / 2) ((w : ℕ) % D.m) i)) (var (pd + i)))) j
  else D.mulEB (fun v => o + (((w : ℕ) / D.m + 1) / 2 - 1) * D.m + v)
    (fun v => o + (((w : ℕ) / D.m + 1) / 2 - 1) * D.m + v) ((w : ℕ) % D.m)

/-- The column blocks `0, …, c - 1` at bit level. -/
def colsBB (o : ℕ) : ℕ → List WExp
  | 0 => []
  | c + 1 => colsBB o c ++ D.colBB (D.tt j) (D.pMc j o c) (D.prc j o c) c (D.oCl j o c)

/-- The bits of the locator values `α_i^k + ∑_{b<k} R_{b,k} α_i^b` (as `e2B`, with `parB` and `andB`
of the constant bit `[α_i^b e_v]_h`). -/
def e2BB (o : ℕ) : List WExp := List.ofFn fun w : Fin (D.s * D.nM (D.tt j)) =>
  parB (add (cst (D.ca ((w : ℕ) / D.nM (D.tt j)) ((w : ℕ) / D.m % (D.tt j + 1)) ((w : ℕ) % D.m)))
    (sumF ((w : ℕ) / D.m % (D.tt j + 1)) fun b => sumF D.m fun v =>
      andB (cst (D.cm ((w : ℕ) / D.nM (D.tt j)) b v ((w : ℕ) % D.m)))
        (var (D.pMc j o (D.tt j + 1) b ((w : ℕ) / D.m % (D.tt j + 1)) v))))

/-- **Round `j` at bit level** (as `rdB`, with `sBB`, `colsBB` and `e2BB`). -/
def rdBB (pw pd o : ℕ) : List WExp :=
  D.sBB j pw pd o ++ [cst 0] ++ D.colsBB j o (D.tt j + 1) ++ D.apB j o ++ D.fnB j o ++ D.e2BB j o ++
    D.zB j o ++ D.hB j o ++ D.dB j pd o

end Round

/-- The rounds `0, …, j - 1` at bit level. -/
def rdsBB (o : ℕ) : ℕ → List WExp
  | 0 => []
  | j + 1 => rdsBB o j ++ D.rdBB j o (D.pdR o j) (D.oR0 o + D.oRd j)

/-- **The decoder at bit level** of the grid point at `pg`, at `o`: `Lev` with the rounds `rdBB`. Same
length (`nLev`), layout and values as `Lev` (`LIn.LevB_fix`). -/
def LevB (pg o : ℕ) : List WExp := D.wvB pg ++ D.d0B ++ D.rdsBB o (D.L + 1) ++ D.finB pg o







namespace LIn

variable {D} {n pg o : ℕ} {G : ℕ → ℤ} {z : BGrid D.L (fieldDeg n)}



end LIn

end DPar

end DecC

/-! ## The row stage with the bit-level decoder (`WireRB.circRB`) -/

namespace WireRB

open SLC SLC.WExp XC Exec Bin

section Params

variable (n p r : ℕ)

/-- The block of level `i + 1` (as `WireRS.blkWS`, with `LevB`). -/
def blkWB (W i : ℕ) : List XE :=
  [XE.e (WireR.vrE n p r W i), XE.e (WireR.mrE n p r i), XE.e (WireR.arE n p r i),
      XE.e (WireR.qrE n p r i)] ++
    (((AddrR.dP n p W i).LevB (WireR.gB n p r i) (WireR.oDe n p r i)).map XE.e ++
      (WireRS.rowBS n p r W i ++ [XE.e (WireR.selE n p r W i)]))

/-- The blocks of the levels below `i`. -/
def blksWB (W : ℕ) : ℕ → List XE
  | 0 => []
  | i + 1 => blksWB W i ++ blkWB n p r W i

/-- **The program of the row stage with the bit-level decoder** (as `WireRS.progRS`). -/
def progRB : List XE :=
  [XE.e (WireR.preN n p r), XE.e (WireR.preM n p r), XE.e (WireR.preA n p r)] ++
    (blksWB n p r (WireRS.WWrS n p r) (Prm.J n) ++ [XE.e (WireR.finE n p r)])

/-- **The circuit of the row stage with the bit-level decoder**, at the word length `WWrS`. -/
def circRB : List Gt :=
  xwcirc (WireRS.WWrS n p r) (WireR.nIn n p r) (xletsProg (WireR.nIn n p r) (progRB n p r))

/-- The output word of variable `u`. -/
def outWRB (u : ℕ) : List ℕ :=
  xwout (WireRS.WWrS n p r) (WireR.nIn n p r) (xletsProg (WireR.nIn n p r) (progRB n p r))
    (xletsReg (WireR.nIn n p r) (progRB n p r) u)

end Params

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}






end WireRB

/-! ## The assembly with stage slots (`WireB.oracleCircB`) -/

namespace WireB

open SLC SLC.WExp XC Exec Bin

/-- Auxiliary specification `Slot`. -/
structure Slot where
  /-- The gates. -/
  circ : List Gt
  /-- The first-stage word read by input word `k`. -/
  src : ℕ → ℕ
  /-- The word length. -/
  W : ℕ
  /-- The number of input words. -/
  nIn : ℕ
  /-- The wires of the output word. -/
  out : List ℕ

/-- **The interface of a stage at an admissibility predicate `Ad`** (the hypotheses of `WireM.stage_val`):
for every input with `Ad` and every address, the stage circuit, run on the words `src k` of the first stage,
holds the value `v` in its output word, below its last wire. -/
def Slot.SpecA (S : Slot) (n p r : ℕ) (Ad : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → Prop)
    (v : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ) :
    Prop :=
  1 ≤ S.W ∧ WF (S.nIn * S.W) S.circ ∧
    ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)), Ad Uin →
      (∀ k < S.nIn, S.src k < WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length) ∧
      ∀ a : Fin (OW.width n p r) → ZMod 2, ∃ F : ℕ → ℤ,
        (∀ k < S.nIn, F k = WireP.G n p r Uin a (S.src k)) ∧
        Holds (run (inBits S.W S.nIn F) (S.nIn * S.W) S.circ) S.out S.W (v Uin a) ∧
        Below (S.nIn * S.W + S.circ.length) S.out

/-- **Slot interface `Slot.SpecW`**: at the operator tolerance `AddrP.AdmW`, which contains the
manuscript's promise `τ` (`oracle_synthesis_10-12-26.tex`, sec:inputprecision; `Prm.tauMs_le_tolW`). -/
abbrev Slot.SpecW (S : Slot) (n p r : ℕ)
    (v : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ) :
    Prop :=
  S.SpecA n p r (AddrP.AdmW n p) v

/-- The slot interface at the package's admissibility `AddrP.Adm` (follows from `SpecW`). -/
abbrev Slot.Spec (S : Slot) (n p r : ℕ)
    (v : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ) :
    Prop :=
  S.SpecA n p r (AddrP.Adm n p) v

/-- A slot interface at a weaker predicate gives the one at a stronger predicate. -/
theorem Slot.SpecA.mono {S : Slot} {n p r : ℕ}
    {Ad Ad' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → Prop}
    {v : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ}
    (hAd : ∀ Uin, Ad' Uin → Ad Uin) (h : S.SpecA n p r Ad v) : S.SpecA n p r Ad' v :=
  ⟨h.1, h.2.1, fun Uin hA => h.2.2 Uin (hAd Uin hA)⟩

/-- `SpecW` gives `Spec` (`AddrP.Adm.admW`). -/
theorem Slot.SpecW.spec {S : Slot} {n p r : ℕ}
    {v : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ}
    (h : S.SpecW n p r v) : S.Spec n p r v :=
  Slot.SpecA.mono (fun _ hA => AddrP.Adm.admW hA) h

section Full

variable (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))

/-- A slot relocated to start at the wire `B`. -/
noncomputable def gS (S : Slot) (B : ℕ) : List Gt :=
  S.circ.map (Gt.reloc (WireM.relAt n p r Uin S.src S.W S.nIn B))

/-- The output wire of a slot relocated to start at `B`. -/
noncomputable def oS (S : Slot) (B : ℕ) : ℕ :=
  WireM.relAt n p r Uin S.src S.W S.nIn B (S.out.headD 0)

/-- The row stage with the bit-level decoder, as a slot. -/
def rowSlot : Slot :=
  ⟨WireRB.circRB n p r, WireR.srcR n p r, WireRS.WWrS n p r, WireR.nIn n p r,
    WireRB.outWRB n p r (WireR.outR n p r)⟩

/-- The permutation stage, as a slot. -/
def permSlot : Slot :=
  ⟨WireQ.circQ n p, WireQ.srcQ n p r, WireQ.Wq n p, WireQ.nInq n p, WireQ.outWQ n p (WireQ.outq n p)⟩

/-- The terminal stage of `WireM.oracleCircW`, as a slot (replaced by `WireBA.termSlotA` in the amplitude-oracle circuit). -/
def termSlot0 : Slot :=
  ⟨WireT.circT n p r, WireT.src1 n p r, WireT.WT n p r, WireT.nT n p r,
    WireT.outW n p r (WireT.outT n p r)⟩

/-- The column stage of `WireM.oracleCircW`, as a slot (replaced by `WireBA.colSlotA` in the amplitude-oracle circuit). -/
def colSlot0 : Slot :=
  ⟨WireC.circC n p r, WireC.srcC n p r, WireC.WW n p r, WireC.nC n p r,
    WireC.outWC n p r (WireC.outC n p r)⟩

variable (T C : Slot)

/-- The start of the column stage. -/
noncomputable def bC : ℕ := WireM.base2 n p r Uin + (gS n p r Uin T (WireM.base2 n p r Uin)).length
/-- The start of the row stage. -/
noncomputable def bR : ℕ := bC n p r Uin T + (gS n p r Uin C (bC n p r Uin T)).length
/-- The start of the permutation stage. -/
noncomputable def bQ : ℕ := bR n p r Uin T C + (gS n p r Uin (rowSlot n p r) (bR n p r Uin T C)).length
/-- The first wire after the four stages. -/
noncomputable def bX : ℕ :=
  bQ n p r Uin T C + (gS n p r Uin (permSlot n p r) (bQ n p r Uin T C)).length

/-- **The classical circuit of Theorem A.2 with the bit-level decoder**: the first stage, the terminal
slot `T`, the column slot `C`, the row stage `circRB`, the permutation stage, and the sum of their four
output bits (the layout of `WireM.oracleCircW`). The Theorem A.2 witness is
`oracleCircB n p (rCh n p) U_in (T n p) (C n p)` with `WireBA.termSlotA` and `WireBA.colSlotA`. -/
noncomputable def oracleCircB : BCirc (OW.width n p r) where
  gates := WireM.gates1 n p r Uin ++ (gS n p r Uin T (WireM.base2 n p r Uin) ++
    (gS n p r Uin C (bC n p r Uin T) ++ (gS n p r Uin (rowSlot n p r) (bR n p r Uin T C) ++
      (gS n p r Uin (permSlot n p r) (bQ n p r Uin T C) ++
        [Gt.xor (oS n p r Uin T (WireM.base2 n p r Uin)) (oS n p r Uin C (bC n p r Uin T)),
          Gt.xor (bX n p r Uin T C) (oS n p r Uin (rowSlot n p r) (bR n p r Uin T C)),
          Gt.xor (bX n p r Uin T C + 1) (oS n p r Uin (permSlot n p r) (bQ n p r Uin T C))]))))
  out := bX n p r Uin T C + 2

end Full

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}











end WireB

/-! ## The classical clauses of Theorem A.2 for the assembled circuit -/

namespace BitEval

open SLC Gen Exec RandomSubcubic Bin

/-- **The classical clauses of Theorem A.2 for a family `G` of circuits, a queried bit `f` and an
admissibility predicate `Ad`** (`ClassicalA2` with `OW.oracleBitWire` replaced by `f` and `AddrP.Adm` by
`Ad`; replacing the terminal and column slots with `WireBA.termSlotA` and `WireBA.colSlotA` changes the
queried bit to `OWA.oracleBitWireA`, and Theorem A.2's quantum endpoint at the manuscript promise uses
`AddrP.AdmW`). -/
def ClassicalA2F
    (Ad : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → Prop)
    (f : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) →
      (Fin (OW.width n p (RS.rCh n p)) → ZMod 2) → ZMod 2)
    (G : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) →
      BCirc (OW.width n p (RS.rCh n p))) : Prop :=
  ∃ C : ℕ, ∀ (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
    1 ≤ n → Ad n p Uin →
    (∀ a, (G n p Uin).eval a = f n p Uin a) ∧
    (G n p Uin).gates.length ≤ C * IBC.SA2 n p ∧
    ∀ a, (evalA2 (G n p Uin) a).val = f n p Uin a ∧
      (evalA2 (G n p Uin) a).cost ≤ C * (IBC.SA2 n p * IBC.vA2 n p)

/-- `ClassicalA2` is `ClassicalA2F` at `AddrP.Adm` and the queried bit `OW.oracleBitWire`. -/
theorem classicalA2_iff
    (G : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) →
      BCirc (OW.width n p (RS.rCh n p))) :
    ClassicalA2 G ↔ ClassicalA2F (fun n p => AddrP.Adm n p)
      (fun n p Uin => OW.oracleBitWire n p (RS.rCh n p) Uin) G :=
  Iff.rfl

/-- The clauses at a weaker predicate give those at a stronger one (`AdmW` gives `Adm`,
`AddrP.Adm.admW`). -/
theorem ClassicalA2F.mono
    {Ad Ad' : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → Prop}
    {f : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) →
      (Fin (OW.width n p (RS.rCh n p)) → ZMod 2) → ZMod 2}
    {G : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) →
      BCirc (OW.width n p (RS.rCh n p))}
    (hAd : ∀ n p Uin, Ad' n p Uin → Ad n p Uin) (h : ClassicalA2F Ad f G) : ClassicalA2F Ad' f G := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun n p Uin hn hA => hC n p Uin hn (hAd n p Uin hA)⟩


end BitEval

end Refined

end LinearQuerySynthesis
