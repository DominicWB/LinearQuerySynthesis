/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.RowRange
import LinearQuerySynthesis.FbCirc.Feedback

/-!
# The column-word block

`ClC.CPar.Col pq pρ pκ pW pB o` computes the two column words of one level (`colRecsQ` of the
scanned matrix `W = P_π⁻¹ V` of the transition, or of its adjoint) from the register index `q`
(word `pq`), the padded index `ρ` (word `pρ`), the kind `κ` (word `pκ`), the scanned words of the
transition block (`pW + 2 (p d + c) + q'`) and the bits of the phase exponents of the transition
block (`pB + j P_s + i`):

* the register fields: the offset `t` and the label word `N`, `[ρ < k]`, `[k ≤ ρ < d]`, the
  matrix selector `[κ < 4]`, `⌊N/2⌋`, `N mod 2`, `[N < 2D][N even]` (`D = (L + 1) k`) and the
  indicators `[ρ = c]`, `c < d`;
* the blocks `D = V₂₂`, `C = V₂₁` of the selected matrix `V = W` or `W†`;
* the phases `Z̃_j = qpow b_Z (rootQ b_Z K) c_j` from the bits of `c_j`, by rounded powering from
  the top bit at scale `2^{b_Z}`;
* `X = D Z̃`, the path rows `u_0 = e_i Z̃`, `u_{h+1} = rnd_{b_R}(u_h X)` and the outputs
  `g_h = rnd_{b_R}(u_h C)` (`i = ρ - k`);
* the mass numerators at scale `2^{2 b_R + 2}`: `[ρ = a] 2^{2b_R}` for the labels `(0, a)` and
  `[k ≤ ρ < d] m |g_{m-1, a}|²` for the labels `(m, a)`, `m ≥ 1`; their prefix sums and the floors
  `F_x = ⌊Q P_x / 2^{2 b_R + 2}⌋`;
* the indicators of the two words, the selected left ends, lengths, entries `conj g` and phase
  flags, two angle blocks, the record indices, two gate field blocks and the two parities with
  the mask.
-/

namespace LinearQuerySynthesis

namespace ClC

open SLC SLC.WExp Exec FbC
open SelC.Par (cmulE)

/-- The parameters of a column-word block. -/
structure CPar where
  /-- The word size. -/
  W : ℕ
  /-- The kept and selected dimensions. -/
  k : ℕ
  s : ℕ
  L : ℕ
  /-- The grid exponent: the phase exponents have `K` bits. -/
  K : ℕ
  /-- The scale `2^{e_V}` of the scanned matrix. -/
  eV : ℕ
  /-- The bits of the phases and of the path rows. -/
  bZ : ℕ
  bR : ℕ
  /-- `Q = 2^qQ` offsets, `2^bB` phase steps, angle precision. -/
  qQ : ℕ
  bB : ℕ
  prec : ℕ
  /-- The fields of a complete word. -/
  K₁ : ℕ
  K₂ : ℕ
  Kh : ℕ
  bF : ℕ
  /-- `log₂` of the number of scratch values. -/
  eSc : ℕ
  /-- The stride of the phase blocks of the transition block. -/
  Ps : ℕ

theorem vv {x t : ℕ} (h : x < t) : (var x).VarsLt t := h

/-- `σ x + (1 - σ) y` for the real parts, `σ x - (1 - σ) y` for the imaginary parts (the selector
`σ = [κ < 4]` at `o + 6`). -/
def mixE (o q : ℕ) (x y : WExp) : WExp :=
  if q = 0 then add (mul (var (o + 6)) x) (mul (sub (cst 1) (var (o + 6))) y)
  else sub (mul (var (o + 6)) x) (mul (sub (cst 1) (var (o + 6))) y)

namespace CPar

variable (C : CPar)

abbrev d : ℕ := C.k + C.s
abbrev D : ℕ := (C.L + 1) * C.k
abbrev Q : ℕ := 2 ^ C.qQ
abbrev nZ : ℕ := 6 * C.K + 2
abbrev eM : ℕ := 2 * C.bR + 2

/-! ### The layout -/

abbrev nA : ℕ := 10 + C.d
abbrev oDs : ℕ := C.nA
abbrev oCs : ℕ := C.oDs + 2 * (C.s * C.s)
abbrev oZ : ℕ := C.oCs + 2 * (C.s * C.k)
abbrev oX : ℕ := C.oZ + C.s * C.nZ
abbrev oU : ℕ := C.oX + 2 * (C.s * C.s)
abbrev oG : ℕ := C.oU + 2 * (C.L * C.s)
abbrev oM : ℕ := C.oG + 2 * (C.L * C.k)
abbrev oP : ℕ := C.oM + C.D
abbrev oF : ℕ := C.oP + (C.D + 1)
abbrev oE : ℕ := C.oF + (C.D + 1)
abbrev oE2 : ℕ := C.oE + (C.D + 1)
abbrev oS : ℕ := C.oE2 + (C.D + 1)
abbrev nPre : ℕ := C.oS + 13
abbrev oA1 (o : ℕ) : ℕ := o + C.nPre
abbrev oA2 (o : ℕ) : ℕ := o + C.nPre + AngC.nA C.bB
abbrev oR (o : ℕ) : ℕ := o + C.nPre + 2 * AngC.nA C.bB
abbrev oG1 (o : ℕ) : ℕ := C.oR o + 2
abbrev oG2 (o : ℕ) : ℕ := C.oG1 o + GtC.nG C.qQ C.bF
abbrev oT (o : ℕ) : ℕ := C.oG2 o + GtC.nG C.qQ C.bF
abbrev nCol : ℕ := C.nPre + 2 * AngC.nA C.bB + 2 + 2 * GtC.nG C.qQ C.bF + 2

/-- The input positions: part `q` of entry `(p, c)` of the scanned matrix, bit `i` of `c_j`. -/
abbrev wP (pW p c q : ℕ) : ℕ := pW + (2 * (p * C.d + c) + q)
abbrev bP (pB j i : ℕ) : ℕ := pB + (j * C.Ps + i)

/-- The positions of the words. -/
abbrev dsP (o j l q : ℕ) : ℕ := o + C.oDs + (2 * (j * C.s + l) + q)
abbrev csP (o j a q : ℕ) : ℕ := o + C.oCs + (2 * (j * C.k + a) + q)
abbrev zbP (o j : ℕ) : ℕ := o + C.oZ + j * C.nZ
abbrev vZ (o j m q : ℕ) : ℕ := C.zbP o j + (6 * m + q)
abbrev sZ (o j m f : ℕ) : ℕ := C.zbP o j + (2 + 6 * m + f)
abbrev xP (o j l q : ℕ) : ℕ := o + C.oX + (2 * (j * C.s + l) + q)
abbrev uP (o h j q : ℕ) : ℕ := o + C.oU + (2 * (h * C.s + j) + q)
abbrev gP (o h a q : ℕ) : ℕ := o + C.oG + (2 * (h * C.k + a) + q)
abbrev mP (o x : ℕ) : ℕ := o + C.oM + x
abbrev pP (o x : ℕ) : ℕ := o + C.oP + x
abbrev fP (o x : ℕ) : ℕ := o + C.oF + x
abbrev eP (o x : ℕ) : ℕ := o + C.oE + x
abbrev e2P (o x : ℕ) : ℕ := o + C.oE2 + x
abbrev sP (o j : ℕ) : ℕ := o + C.oS + j

/-! ### The words -/

/-- The numerators of the root `rootQ b_Z K` and of `1`, at scale `2^{b_Z}`. -/
def wre : ℤ := numQ C.bZ (rootQ C.bZ C.K).re
def wim : ℤ := numQ C.bZ (rootQ C.bZ C.K).im
def one : ℤ := 2 ^ C.bZ

/-- The register fields and the scalars. -/
def aE (pq pρ pκ o : ℕ) : ℕ → WExp
  | 0 => sar (var pq) (C.eSc + 1)
  | 1 => sub (var o) (mul (cst (2 ^ C.eSc)) (sar (var o) C.eSc))
  | 2 => sub (var (o + 1)) (mul (cst (2 ^ C.qQ)) (sar (var (o + 1)) C.qQ))
  | 3 => sar (var (o + 1)) (C.qQ + C.K₂ + C.K₁)
  | 4 => geZ C.W (sub (cst ((C.k : ℤ) - 1)) (var pρ))
  | 5 => mul (geZ C.W (sub (var pρ) (cst (C.k : ℤ)))) (geZ C.W (sub (cst ((C.d : ℤ) - 1)) (var pρ)))
  | 6 => geZ C.W (sub (cst 3) (var pκ))
  | 7 => sar (var (o + 3)) 1
  | 8 => sub (var (o + 3)) (mul (cst 2) (var (o + 7)))
  | 9 => mul (geZ C.W (sub (cst (2 * (C.D : ℤ) - 1)) (var (o + 3)))) (sub (cst 1) (var (o + 8)))
  | c + 10 => Prm.eqW C.W (var pρ) (cst (c : ℤ))

/-- Entry `(j, l)` of the block `D` of the selected matrix. -/
def dsE (pW o v : ℕ) : WExp :=
  mixE o (v % 2) (var (C.wP pW (C.k + v / 2 / C.s) (C.k + v / 2 % C.s) (v % 2)))
    (var (C.wP pW (C.k + v / 2 % C.s) (C.k + v / 2 / C.s) (v % 2)))

/-- Entry `(j, a)` of the block `C` of the selected matrix. -/
def csE (pW o v : ℕ) : WExp :=
  mixE o (v % 2) (var (C.wP pW (C.k + v / 2 / C.k) (v / 2 % C.k) (v % 2)))
    (var (C.wP pW (v / 2 % C.k) (C.k + v / 2 / C.k) (v % 2)))

/-- Word `f` of step `m` of the phase block of row `j`: the factor (`f = 0, 1`), the square
(`f = 2, 3`) and the rounded product (`f = 4, 5`). -/
def zStep (pB o j m f : ℕ) : WExp :=
  if f = 0 then add (cst C.one) (mul (var (C.bP pB j (C.K - 1 - m))) (cst (C.wre - C.one)))
  else if f = 1 then mul (var (C.bP pB j (C.K - 1 - m))) (cst C.wim)
  else if f = 2 then sub (mul (var (C.vZ o j m 0)) (var (C.vZ o j m 0)))
    (mul (var (C.vZ o j m 1)) (var (C.vZ o j m 1)))
  else if f = 3 then mul (cst 2) (mul (var (C.vZ o j m 0)) (var (C.vZ o j m 1)))
  else if f = 4 then sar (sub (mul (var (C.sZ o j m 2)) (var (C.sZ o j m 0)))
    (mul (var (C.sZ o j m 3)) (var (C.sZ o j m 1)))) (2 * C.bZ)
  else sar (add (mul (var (C.sZ o j m 2)) (var (C.sZ o j m 1)))
    (mul (var (C.sZ o j m 3)) (var (C.sZ o j m 0)))) (2 * C.bZ)

/-- The phase blocks: for row `j`, the value `1`, then the steps from the top bit. -/
def zE (pB o v : ℕ) : WExp :=
  if v % C.nZ = 0 then cst C.one
  else if v % C.nZ = 1 then cst 0
  else C.zStep pB o (v / C.nZ) ((v % C.nZ - 2) / 6) ((v % C.nZ - 2) % 6)

/-- `X = D Z̃`. -/
def xE (o v : ℕ) : WExp :=
  cmulE (v % 2) (var (C.dsP o (v / 2 / C.s) (v / 2 % C.s) 0))
    (var (C.dsP o (v / 2 / C.s) (v / 2 % C.s) 1))
    (var (C.vZ o (v / 2 % C.s) C.K 0)) (var (C.vZ o (v / 2 % C.s) C.K 1))

/-- The shift of the path row `h + 1`. -/
def shU (h : ℕ) : ℕ := if h = 0 then 2 * C.bZ + C.eV - C.bR else C.bZ + C.eV

/-- The shift of the output `h`. -/
def shG (h : ℕ) : ℕ := if h = 0 then C.bZ + C.eV - C.bR else C.eV

/-- The path rows: `u_0 = [ρ = k + j] Z̃_j`, `u_{h+1} = rnd(u_h X)`. -/
def uE (o v : ℕ) : WExp :=
  if v / 2 / C.s = 0 then
    mul (var (o + (10 + C.k + v / 2 % C.s))) (var (C.vZ o (v / 2 % C.s) C.K (v % 2)))
  else
    sar (sumE ((List.range C.s).map fun l =>
      cmulE (v % 2) (var (C.uP o (v / 2 / C.s - 1) l 0)) (var (C.uP o (v / 2 / C.s - 1) l 1))
        (var (C.xP o l (v / 2 % C.s) 0)) (var (C.xP o l (v / 2 % C.s) 1))))
      (C.shU (v / 2 / C.s - 1))

/-- The outputs `g_h = rnd(u_h C)`. -/
def gE (o v : ℕ) : WExp :=
  sar (sumE ((List.range C.s).map fun l =>
    cmulE (v % 2) (var (C.uP o (v / 2 / C.k) l 0)) (var (C.uP o (v / 2 / C.k) l 1))
      (var (C.csP o l (v / 2 % C.k) 0)) (var (C.csP o l (v / 2 % C.k) 1))))
    (C.shG (v / 2 / C.k))

/-- The mass numerators: `[ρ = x] 2^{2 b_R}` for `x < k`, else `[k ≤ ρ < d] m |g_{m-1, a}|²` for
`x = m k + a`. -/
def mE (o x : ℕ) : WExp :=
  if x < C.k then mul (var (o + (10 + x))) (cst (2 ^ (2 * C.bR)))
  else mul (var (o + 5)) (mul (cst (((x - C.k) / C.k + 1 : ℕ) : ℤ))
    (add (mul (var (C.gP o ((x - C.k) / C.k) ((x - C.k) % C.k) 0))
        (var (C.gP o ((x - C.k) / C.k) ((x - C.k) % C.k) 0)))
      (mul (var (C.gP o ((x - C.k) / C.k) ((x - C.k) % C.k) 1))
        (var (C.gP o ((x - C.k) / C.k) ((x - C.k) % C.k) 1)))))

/-- The prefix sums of the mass numerators. -/
def pE (o x : ℕ) : WExp :=
  if x = 0 then cst 0 else add (var (C.pP o (x - 1))) (var (C.mP o (x - 1)))

/-- The floor `⌊2^q x / 2^{e_M}⌋`. -/
def shE (e : WExp) : WExp :=
  if C.eM ≤ C.qQ then mul e (cst (2 ^ (C.qQ - C.eM))) else sar e (C.eM - C.qQ)

/-- The floors. -/
def fE (o x : ℕ) : WExp := C.shE (var (C.pP o x))

/-- The right end of interval `x`: `F_{x+1}`, or `Q` for the failure label. -/
def fR (o x : ℕ) : WExp := if x < C.D then var (C.fP o (x + 1)) else cst (C.Q : ℤ)

/-- The indicators of the first word: `[F_x ≤ t < F_{x+1}]`. -/
def eE (o x : ℕ) : WExp :=
  if x < C.D then
    mul (geZ C.W (sub (var (o + 2)) (var (C.fP o x))))
      (geZ C.W (sub (sub (var (C.fP o (x + 1))) (cst 1)) (var (o + 2))))
  else geZ C.W (sub (var (o + 2)) (var (C.fP o C.D)))

/-- The indicators of the second word: the label `⌊N/2⌋` of a valid label word, else the failure
label. -/
def e2E (o x : ℕ) : WExp :=
  if x < C.D then mul (var (o + 9)) (Prm.eqW C.W (var (o + 7)) (cst (x : ℤ)))
  else sub (cst 1) (var (o + 9))

/-- The code value of label `x`. -/
def codeN (x : ℕ) : ℕ := if x < C.D then 2 * x else 1

/-- The selected record of a word with indicators `pe`, its words at `b, …, b + 5`: left end,
right end, length, entry `conj g`, phase flag `[k ≤ ρ < d][k ≤ x < D]`. -/
def wS (pe : ℕ → ℕ) (o b j : ℕ) : WExp :=
  if j = 0 then sumE ((List.range (C.D + 1)).map fun x => mul (var (pe x)) (var (C.fP o x)))
  else if j = 1 then sumE ((List.range (C.D + 1)).map fun x => mul (var (pe x)) (C.fR o x))
  else if j = 2 then sub (var (C.sP o (b + 1))) (var (C.sP o b))
  else if j = 3 then sumE ((List.range (C.L * C.k)).map fun μ =>
    mul (var (pe (C.k + μ))) (var (C.gP o (μ / C.k) (μ % C.k) 0)))
  else if j = 4 then sub (cst 0) (sumE ((List.range (C.L * C.k)).map fun μ =>
    mul (var (pe (C.k + μ))) (var (C.gP o (μ / C.k) (μ % C.k) 1))))
  else mul (var (o + 5)) (sumE ((List.range (C.L * C.k)).map fun μ => var (pe (C.k + μ))))

/-- The selections: the code of the first word, then the records of the two words. -/
def sE (o j : ℕ) : WExp :=
  if j = 0 then sumE ((List.range (C.D + 1)).map fun x => mul (var (C.eP o x)) (cst (C.codeN x : ℤ)))
  else if j < 7 then C.wS (C.eP o) o 1 (j - 1)
  else C.wS (C.e2P o) o 7 (j - 7)

/-- The words before the angle blocks. -/
def preE (pq pρ pκ pW pB o u : ℕ) : WExp :=
  if u < C.nA then C.aE pq pρ pκ o u
  else if u < C.oCs then C.dsE pW o (u - C.oDs)
  else if u < C.oZ then C.csE pW o (u - C.oCs)
  else if u < C.oX then C.zE pB o (u - C.oZ)
  else if u < C.oU then C.xE o (u - C.oX)
  else if u < C.oG then C.uE o (u - C.oU)
  else if u < C.oM then C.gE o (u - C.oG)
  else if u < C.oP then C.mE o (u - C.oM)
  else if u < C.oF then C.pE o (u - C.oP)
  else if u < C.oE then C.fE o (u - C.oF)
  else if u < C.oE2 then C.eE o (u - C.oE)
  else if u < C.oS then C.e2E o (u - C.oE2)
  else C.sE o (u - C.oS)

/-- The index word of an angle block at `oa`. -/
abbrev pIdx (oa : ℕ) : ℕ := oa + 7 + 3 * AngC.nS C.bB

/-- The record index: `flag k + B (l_d + (Q + 1) l)`. -/
def recE (pfl pidx plen pleft : ℕ) : WExp :=
  add (mul (var pfl) (var pidx))
    (mul (cst ((2 ^ C.bB : ℕ) : ℤ)) (add (var plen) (mul (cst ((C.Q + 1 : ℕ) : ℤ)) (var pleft))))

/-- The record words. -/
def rE (o u : ℕ) : WExp :=
  if u = 0 then C.recE (C.sP o 6) (C.pIdx (C.oA1 o)) (C.sP o 3) (C.sP o 1)
  else C.recE (C.sP o 12) (C.pIdx (C.oA2 o)) (C.sP o 9) (C.sP o 7)

/-- The parities of the two complete words with the mask (words `0, …`). -/
def tE (o u : ℕ) : WExp :=
  if u = 0 then
    add (add (add (TmC.TPar.bitDot (C.sP o 0) 0 C.K₁) (TmC.TPar.bitDot (C.oR o) C.K₁ C.K₂))
      (TmC.TPar.bitDot (GtC.pH C.qQ (C.oG1 o)) (C.K₁ + C.K₂) C.Kh))
      (TmC.TPar.bitDot (GtC.pR C.qQ C.bF (C.oG1 o)) (C.K₁ + C.K₂ + C.Kh) C.bF)
  else
    add (add (TmC.TPar.bitDot (C.oR o + 1) C.K₁ C.K₂)
      (TmC.TPar.bitDot (GtC.pH C.qQ (C.oG2 o)) (C.K₁ + C.K₂) C.Kh))
      (TmC.TPar.bitDot (GtC.pR C.qQ C.bF (C.oG2 o)) (C.K₁ + C.K₂ + C.Kh) C.bF)

/-- **The column-word block.** -/
def Col (pq pρ pκ pW pB o : ℕ) : List WExp :=
  List.ofFn (fun u : Fin C.nPre => C.preE pq pρ pκ pW pB o u) ++
    AngC.Ang C.W C.prec C.bB (C.sP o 4) (C.sP o 5) (C.oA1 o) ++
    AngC.Ang C.W C.prec C.bB (C.sP o 10) (C.sP o 11) (C.oA2 o) ++
    List.ofFn (fun u : Fin 2 => C.rE o u) ++
    GtC.Gate C.W C.qQ C.bF (C.sP o 3) (C.oG1 o) ++
    GtC.Gate C.W C.qQ C.bF (C.sP o 9) (C.oG2 o) ++
    List.ofFn (fun u : Fin 2 => C.tE o u)

/-- `omega` after unfolding the layout of the column-word block. -/
macro "comega" : tactic => `(tactic| (try simp only [CPar.d, CPar.D, CPar.Q, CPar.nZ, CPar.eM,
  CPar.nA, CPar.oDs, CPar.oCs, CPar.oZ, CPar.oX, CPar.oU, CPar.oG, CPar.oM, CPar.oP, CPar.oF,
  CPar.oE, CPar.oE2, CPar.oS, CPar.nPre, CPar.oA1, CPar.oA2, CPar.oR, CPar.oG1, CPar.oG2, CPar.oT,
  CPar.nCol, CPar.wP, CPar.bP, CPar.dsP, CPar.csP, CPar.zbP, CPar.vZ, CPar.sZ, CPar.xP, CPar.uP,
  CPar.gP, CPar.mP, CPar.pP, CPar.fP, CPar.eP, CPar.e2P, CPar.sP, CPar.pIdx, GtC.nG, GtC.n1, GtC.nC,
  GtC.Ks, GtC.pH, GtC.pR, GtC.sF, GtC.pF, AngC.nA, AngC.nS] at *) <;> omega)

theorem Col_length (pq pρ pκ pW pB o : ℕ) : (C.Col pq pρ pκ pW pB o).length = C.nCol := by
  simp only [Col, List.length_append, List.length_ofFn, AngC.Ang_length, GtC.Gate_length]
  comega

/-! ### Well-formedness -/

section Vars

variable {pq pρ pκ pW pB o : ℕ}

theorem idx2 {v m n : ℕ} (hv : v < 2 * (m * n)) : v / 2 / n < m ∧ v / 2 % n < n ∧ v % 2 < 2 := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hv
    · exact h
  refine ⟨?_, Nat.mod_lt _ hn, Nat.mod_lt _ (by norm_num)⟩
  rw [Nat.div_div_eq_div_mul]
  exact Nat.div_lt_of_lt_mul (by rw [show 2 * n * m = 2 * (m * n) by ring]; exact hv)

theorem idx2_eq (v n : ℕ) : v = 2 * (v / 2 / n * n + v / 2 % n) + v % 2 := by
  have h1 := Nat.div_add_mod (v / 2) n
  have h2 := Nat.div_add_mod v 2
  rw [Nat.mul_comm n] at h1
  omega

theorem aE_vars (hpq : pq < o) (hpρ : pρ < o) (hpκ : pκ < o) :
    ∀ {u : ℕ}, u < C.nA → (C.aE pq pρ pκ o u).VarsLt (o + u)
  | 0, _ => vv (by omega)
  | 1, _ => ⟨vv (by omega), trivial, vv (by omega)⟩
  | 2, _ => ⟨vv (by omega), trivial, vv (by omega)⟩
  | 3, _ => vv (by omega)
  | 4, _ => ⟨trivial, trivial, vv (by omega)⟩
  | 5, _ => ⟨⟨trivial, vv (by omega), trivial⟩, ⟨trivial, trivial, vv (by omega)⟩⟩
  | 6, _ => ⟨trivial, trivial, vv (by omega)⟩
  | 7, _ => vv (by omega)
  | 8, _ => ⟨vv (by omega), trivial, vv (by omega)⟩
  | 9, _ => ⟨⟨trivial, trivial, vv (by omega)⟩, trivial, vv (by omega)⟩
  | c + 10, _ => ⟨⟨trivial, vv (by omega), trivial⟩, trivial, trivial, vv (by omega)⟩

theorem mixE_vars {q t : ℕ} {x y : WExp} (ho : o + 6 < t) (hx : x.VarsLt t) (hy : y.VarsLt t) :
    (mixE o q x y).VarsLt t := by
  unfold mixE; split_ifs
  · exact ⟨⟨vv ho, hx⟩, ⟨trivial, vv ho⟩, hy⟩
  · exact ⟨⟨vv ho, hx⟩, ⟨trivial, vv ho⟩, hy⟩

theorem cmulE_vars {q a0 a1 b0 b1 t : ℕ} (h0 : a0 < t) (h1 : a1 < t) (h2 : b0 < t) (h3 : b1 < t) :
    (cmulE q (var a0) (var a1) (var b0) (var b1)).VarsLt t := by
  unfold cmulE; split_ifs
  · exact ⟨⟨vv h0, vv h2⟩, vv h1, vv h3⟩
  · exact ⟨⟨vv h0, vv h3⟩, vv h1, vv h2⟩

theorem dsE_vars (hpW : ∀ p < C.d, ∀ c < C.d, ∀ q < 2, C.wP pW p c q < o) {v : ℕ}
    (hv : v < 2 * (C.s * C.s)) : (C.dsE pW o v).VarsLt (o + C.oDs + v) := by
  obtain ⟨h1, h2, h3⟩ := idx2 hv
  unfold dsE
  exact mixE_vars (by comega) (vv ((hpW _ (by comega) _ (by comega) _ h3).trans_le (by comega)))
    (vv ((hpW _ (by comega) _ (by comega) _ h3).trans_le (by comega)))

theorem csE_vars (hpW : ∀ p < C.d, ∀ c < C.d, ∀ q < 2, C.wP pW p c q < o) {v : ℕ}
    (hv : v < 2 * (C.s * C.k)) : (C.csE pW o v).VarsLt (o + C.oCs + v) := by
  obtain ⟨h1, h2, h3⟩ := idx2 hv
  unfold csE
  exact mixE_vars (by comega) (vv ((hpW _ (by comega) _ (by comega) _ h3).trans_le (by comega)))
    (vv ((hpW _ (by comega) _ (by comega) _ h3).trans_le (by comega)))

theorem zStep_vars (hpB : ∀ j < C.s, ∀ i < C.K, C.bP pB j i < o) {j m f : ℕ} (hj : j < C.s)
    (hm : m < C.K) (hf : f < 6) : (C.zStep pB o j m f).VarsLt (C.sZ o j m f) := by
  have hb : C.bP pB j (C.K - 1 - m) < C.sZ o j m f :=
    (hpB j hj _ (by omega)).trans_le (by comega)
  unfold zStep
  split_ifs with f0 f1 f2 f3 f4
  · exact ⟨trivial, vv hb, trivial⟩
  · exact ⟨vv hb, trivial⟩
  · exact ⟨⟨vv (by comega), vv (by comega)⟩, vv (by comega), vv (by comega)⟩
  · exact ⟨trivial, vv (by comega), vv (by comega)⟩
  · exact ⟨⟨vv (by comega), vv (by comega)⟩, vv (by comega), vv (by comega)⟩
  · exact ⟨⟨vv (by comega), vv (by comega)⟩, vv (by comega), vv (by comega)⟩

theorem zE_vars (hpB : ∀ j < C.s, ∀ i < C.K, C.bP pB j i < o) {v : ℕ} (hv : v < C.s * C.nZ) :
    (C.zE pB o v).VarsLt (o + C.oZ + v) := by
  have hnZ : 0 < C.nZ := by comega
  have hj : v / C.nZ < C.s := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv)
  have hl := Nat.mod_lt v hnZ
  have e1 := Nat.div_add_mod v C.nZ
  unfold zE
  split_ifs with h0 h1
  · trivial
  · trivial
  · have e2 := Nat.div_add_mod (v % C.nZ - 2) 6
    have hf := Nat.mod_lt (v % C.nZ - 2) (show 0 < 6 by norm_num)
    have hm : (v % C.nZ - 2) / 6 < C.K := by
      have : C.nZ = 6 * C.K + 2 := rfl
      omega
    have hpos : C.sZ o (v / C.nZ) ((v % C.nZ - 2) / 6) ((v % C.nZ - 2) % 6) = o + C.oZ + v := by
      simp only [CPar.sZ, CPar.zbP]
      rw [Nat.mul_comm (v / C.nZ)] at *
      omega
    rw [← hpos]
    exact C.zStep_vars hpB hj hm hf

theorem xE_vars {v : ℕ} (hv : v < 2 * (C.s * C.s)) : (C.xE o v).VarsLt (o + C.oX + v) := by
  obtain ⟨h1, h2, h3⟩ := idx2 hv
  unfold xE
  have hz : ∀ q < 2, C.vZ o (v / 2 % C.s) C.K q < o + C.oX := by
    intro q hq
    have : (v / 2 % C.s + 1) * C.nZ ≤ C.s * C.nZ := Nat.mul_le_mul_right _ h2
    simp only [CPar.vZ, CPar.zbP, CPar.oX]
    rw [Nat.succ_mul] at this
    simp only [CPar.nZ] at this ⊢
    omega
  have := idx_lt h1 h2
  exact cmulE_vars (by comega) (by comega) ((hz 0 (by norm_num)).trans_le (by omega))
    ((hz 1 (by norm_num)).trans_le (by omega))

theorem uE_vars {v : ℕ} (hv : v < 2 * (C.L * C.s)) : (C.uE o v).VarsLt (o + C.oU + v) := by
  obtain ⟨h1, h2, h3⟩ := idx2 hv
  have e := idx2_eq v C.s
  unfold uE
  split_ifs with h0
  · have hz : C.vZ o (v / 2 % C.s) C.K (v % 2) < o + C.oX := by
      have : (v / 2 % C.s + 1) * C.nZ ≤ C.s * C.nZ := Nat.mul_le_mul_right _ h2
      simp only [CPar.vZ, CPar.zbP, CPar.oX]
      rw [Nat.succ_mul] at this
      simp only [CPar.nZ] at this ⊢
      omega
    exact ⟨vv (by comega), vv (hz.trans_le (by comega))⟩
  · refine varsLt_sumE _ fun x hx => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    have hl' := List.mem_range.1 hl
    have hu : ∀ q < 2, C.uP o (v / 2 / C.s - 1) l q < o + C.oU + v := by
      intro q hq
      have : (v / 2 / C.s - 1) * C.s + l < v / 2 / C.s * C.s := by
        have : (v / 2 / C.s - 1 + 1) * C.s = v / 2 / C.s * C.s := by
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
        rw [Nat.succ_mul] at this; omega
      simp only [CPar.uP]
      omega
    have hx' : ∀ q < 2, C.xP o l (v / 2 % C.s) q < o + C.oU + v := fun q hq => by
      have := idx_lt hl' h2
      comega
    exact cmulE_vars (hu 0 (by norm_num)) (hu 1 (by norm_num)) (hx' 0 (by norm_num))
      (hx' 1 (by norm_num))

theorem gE_vars {v : ℕ} (hv : v < 2 * (C.L * C.k)) : (C.gE o v).VarsLt (o + C.oG + v) := by
  obtain ⟨h1, h2, h3⟩ := idx2 hv
  unfold gE
  refine varsLt_sumE _ fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  have hl' := List.mem_range.1 hl
  have hu : ∀ q < 2, C.uP o (v / 2 / C.k) l q < o + C.oG + v := fun q hq => by
    have := idx_lt h1 hl'
    comega
  have hc : ∀ q < 2, C.csP o l (v / 2 % C.k) q < o + C.oG + v := fun q hq => by
    have := idx_lt hl' h2
    comega
  exact cmulE_vars (hu 0 (by norm_num)) (hu 1 (by norm_num)) (hc 0 (by norm_num))
    (hc 1 (by norm_num))

theorem mE_vars {x : ℕ} (hx : x < C.D) : (C.mE o x).VarsLt (o + C.oM + x) := by
  unfold mE
  split_ifs with h
  · exact ⟨vv (by comega), trivial⟩
  · have hk : 0 < C.k := Nat.pos_of_ne_zero (fun h0 => by simp [CPar.D, h0] at hx)
    have hm : (x - C.k) / C.k < C.L := Nat.div_lt_of_lt_mul (by
      simp only [CPar.D] at hx
      have : (C.L + 1) * C.k = C.k * C.L + C.k := by ring
      omega)
    have ha := Nat.mod_lt (x - C.k) hk
    have hg : ∀ q < 2, C.gP o ((x - C.k) / C.k) ((x - C.k) % C.k) q < o + C.oM + x :=
      fun q hq => by
        have := idx_lt hm ha
        comega
    exact ⟨vv (by comega), trivial, ⟨vv (hg 0 (by norm_num)), vv (hg 0 (by norm_num))⟩,
      vv (hg 1 (by norm_num)), vv (hg 1 (by norm_num))⟩

theorem pE_vars {x : ℕ} (hx : x < C.D + 1) : (C.pE o x).VarsLt (o + C.oP + x) := by
  unfold pE
  split_ifs with h
  · trivial
  · exact ⟨vv (by comega), vv (by comega)⟩

theorem fE_vars {x : ℕ} (hx : x < C.D + 1) : (C.fE o x).VarsLt (o + C.oF + x) := by
  unfold fE shE
  split_ifs
  · exact ⟨vv (by comega), trivial⟩
  · exact vv (by comega)

theorem eE_vars {x : ℕ} (hx : x < C.D + 1) : (C.eE o x).VarsLt (o + C.oE + x) := by
  unfold eE
  split_ifs with h
  · exact ⟨⟨trivial, vv (by comega), vv (by comega)⟩,
      ⟨trivial, ⟨vv (by comega), trivial⟩, vv (by comega)⟩⟩
  · exact ⟨trivial, vv (by comega), vv (by comega)⟩

theorem e2E_vars {x : ℕ} (hx : x < C.D + 1) : (C.e2E o x).VarsLt (o + C.oE2 + x) := by
  unfold e2E
  split_ifs with h
  · exact ⟨vv (by comega), ⟨trivial, vv (by comega), trivial⟩, trivial, trivial, vv (by comega)⟩
  · exact ⟨trivial, vv (by comega)⟩

theorem wS_vars {pe : ℕ → ℕ} {b j t : ℕ} (hpe : ∀ x ≤ C.D, pe x < t) (hF : o + C.oE ≤ t)
    (hb : j = 2 → C.sP o (b + 1) < t) : (C.wS pe o b j).VarsLt t := by
  have hk : ∀ μ < C.L * C.k, C.k + μ ≤ C.D := fun μ hμ => by
    simp only [CPar.D]; nlinarith
  have hg : ∀ μ < C.L * C.k, ∀ q < 2, C.gP o (μ / C.k) (μ % C.k) q < t := by
    intro μ hμ q hq
    have hk0 : 0 < C.k := by
      rcases Nat.eq_zero_or_pos C.k with h | h
      · rw [h] at hμ; simp at hμ
      · exact h
    have h1 : μ / C.k < C.L := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hμ)
    have h2 := Nat.mod_lt μ hk0
    have := idx_lt h1 h2
    comega
  unfold wS
  split_ifs with h0 h1 h2 h3 h4
  · refine varsLt_sumE _ fun e he => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    have hx' := List.mem_range.1 hx
    exact ⟨vv (hpe x (by omega)), vv (by comega)⟩
  · refine varsLt_sumE _ fun e he => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    have hx' := List.mem_range.1 hx
    refine ⟨vv (hpe x (by omega)), ?_⟩
    unfold fR
    split_ifs
    · exact vv (by comega)
    · trivial
  · have := hb h2
    exact ⟨vv this, vv (by comega)⟩
  · refine varsLt_sumE _ fun e he => ?_
    obtain ⟨μ, hμ, rfl⟩ := List.mem_map.1 he
    have hμ' := List.mem_range.1 hμ
    exact ⟨vv (hpe _ (hk μ hμ')), vv (hg μ hμ' 0 (by norm_num))⟩
  · refine ⟨trivial, varsLt_sumE _ fun e he => ?_⟩
    obtain ⟨μ, hμ, rfl⟩ := List.mem_map.1 he
    have hμ' := List.mem_range.1 hμ
    exact ⟨vv (hpe _ (hk μ hμ')), vv (hg μ hμ' 1 (by norm_num))⟩
  · refine ⟨vv (by comega), varsLt_sumE _ fun e he => ?_⟩
    obtain ⟨μ, hμ, rfl⟩ := List.mem_map.1 he
    exact vv (hpe _ (hk μ (List.mem_range.1 hμ)))

theorem sE_vars {j : ℕ} (hj : j < 13) : (C.sE o j).VarsLt (o + C.oS + j) := by
  unfold sE
  split_ifs with h0 h1
  · refine varsLt_sumE _ fun e he => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    have hx' := List.mem_range.1 hx
    exact ⟨vv (by comega), trivial⟩
  · exact C.wS_vars (fun x hx => by comega) (by comega) (fun h => by comega)
  · exact C.wS_vars (fun x hx => by comega) (by comega) (fun h => by comega)

theorem preE_vars (hpq : pq < o) (hpρ : pρ < o) (hpκ : pκ < o)
    (hpW : ∀ p < C.d, ∀ c < C.d, ∀ q < 2, C.wP pW p c q < o)
    (hpB : ∀ j < C.s, ∀ i < C.K, C.bP pB j i < o) {u : ℕ} (hu : u < C.nPre) :
    (C.preE pq pρ pκ pW pB o u).VarsLt (o + u) := by
  unfold preE
  by_cases h1 : u < C.nA
  · rw [ite_eq_left h1]; exact C.aE_vars hpq hpρ hpκ h1
  rw [ite_eq_right h1]
  by_cases h2 : u < C.oCs
  · rw [ite_eq_left h2]; exact VarsLt.mono (by comega) (C.dsE_vars hpW (v := u - C.oDs) (by comega))
  rw [ite_eq_right h2]
  by_cases h3 : u < C.oZ
  · rw [ite_eq_left h3]; exact VarsLt.mono (by comega) (C.csE_vars hpW (v := u - C.oCs) (by comega))
  rw [ite_eq_right h3]
  by_cases h4 : u < C.oX
  · rw [ite_eq_left h4]; exact VarsLt.mono (by comega) (C.zE_vars hpB (v := u - C.oZ) (by comega))
  rw [ite_eq_right h4]
  by_cases h5 : u < C.oU
  · rw [ite_eq_left h5]; exact VarsLt.mono (by comega) (C.xE_vars (v := u - C.oX) (by comega))
  rw [ite_eq_right h5]
  by_cases h6 : u < C.oG
  · rw [ite_eq_left h6]; exact VarsLt.mono (by comega) (C.uE_vars (v := u - C.oU) (by comega))
  rw [ite_eq_right h6]
  by_cases h7 : u < C.oM
  · rw [ite_eq_left h7]; exact VarsLt.mono (by comega) (C.gE_vars (v := u - C.oG) (by comega))
  rw [ite_eq_right h7]
  by_cases h8 : u < C.oP
  · rw [ite_eq_left h8]; exact VarsLt.mono (by comega) (C.mE_vars (x := u - C.oM) (by comega))
  rw [ite_eq_right h8]
  by_cases h9 : u < C.oF
  · rw [ite_eq_left h9]; exact VarsLt.mono (by comega) (C.pE_vars (x := u - C.oP) (by comega))
  rw [ite_eq_right h9]
  by_cases h10 : u < C.oE
  · rw [ite_eq_left h10]; exact VarsLt.mono (by comega) (C.fE_vars (x := u - C.oF) (by comega))
  rw [ite_eq_right h10]
  by_cases h11 : u < C.oE2
  · rw [ite_eq_left h11]; exact VarsLt.mono (by comega) (C.eE_vars (x := u - C.oE) (by comega))
  rw [ite_eq_right h11]
  by_cases h12 : u < C.oS
  · rw [ite_eq_left h12]; exact VarsLt.mono (by comega) (C.e2E_vars (x := u - C.oE2) (by comega))
  rw [ite_eq_right h12]
  exact VarsLt.mono (by comega) (C.sE_vars (j := u - C.oS) (by comega))

theorem rE_vars {u : ℕ} (hu : u < 2) : (C.rE o u).VarsLt (C.oR o + u) := by
  unfold rE recE
  split_ifs
  · exact ⟨⟨vv (by comega), vv (by comega)⟩, trivial, vv (by comega), trivial, vv (by comega)⟩
  · exact ⟨⟨vv (by comega), vv (by comega)⟩, trivial, vv (by comega), trivial, vv (by comega)⟩

theorem tE_vars (hmask : C.K₁ + C.K₂ + C.Kh + C.bF ≤ o) {u : ℕ} (hu : u < 2) :
    (C.tE o u).VarsLt (C.oT o + u) := by
  unfold tE
  split_ifs
  · exact ⟨⟨⟨TmC.TPar.bitDot_vars (by comega) (by comega),
      TmC.TPar.bitDot_vars (by comega) (by comega)⟩,
      TmC.TPar.bitDot_vars (by comega) (by comega)⟩, TmC.TPar.bitDot_vars (by comega) (by comega)⟩
  · exact ⟨⟨TmC.TPar.bitDot_vars (by comega) (by comega),
      TmC.TPar.bitDot_vars (by comega) (by comega)⟩, TmC.TPar.bitDot_vars (by comega) (by comega)⟩

/-- **The column-word block is a let-program.** -/
theorem Col_ok (hpq : pq < o) (hpρ : pρ < o) (hpκ : pκ < o)
    (hpW : ∀ p < C.d, ∀ c < C.d, ∀ q < 2, C.wP pW p c q < o)
    (hpB : ∀ j < C.s, ∀ i < C.K, C.bP pB j i < o)
    (hmask : C.K₁ + C.K₂ + C.Kh + C.bF ≤ o) (hbF : 1 ≤ C.bF) :
    LetsOK (C.Col pq pρ pκ pW pB o) o := by
  unfold Col
  refine LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append
    (LetsOK_append (letsOK_ofFn fun u => C.preE_vars hpq hpρ hpκ hpW hpB u.2) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [List.length_ofFn]
    exact FPar.letsOK_eq (AngC.Ang_ok _ _ _ (by comega) (by comega)) (by comega)
  · simp only [List.length_append, List.length_ofFn, AngC.Ang_length]
    exact FPar.letsOK_eq (AngC.Ang_ok _ _ _ (by comega) (by comega)) (by comega)
  · simp only [List.length_append, List.length_ofFn, AngC.Ang_length]
    exact FPar.letsOK_eq (letsOK_ofFn fun u => C.rE_vars u.2) (by comega)
  · simp only [List.length_append, List.length_ofFn, AngC.Ang_length]
    exact FPar.letsOK_eq (GtC.Gate_ok _ _ _ (by comega) hbF) (by comega)
  · simp only [List.length_append, List.length_ofFn, AngC.Ang_length, GtC.Gate_length]
    exact FPar.letsOK_eq (GtC.Gate_ok _ _ _ (by comega) hbF) (by comega)
  · simp only [List.length_append, List.length_ofFn, AngC.Ang_length, GtC.Gate_length]
    exact FPar.letsOK_eq (letsOK_ofFn fun u => C.tE_vars hmask u.2) (by comega)

end Vars

end CPar

end ClC

end LinearQuerySynthesis
