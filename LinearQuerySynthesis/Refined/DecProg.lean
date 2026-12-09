/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WBnd
import LinearQuerySynthesis.FbCirc.Vars

set_option autoImplicit false

/-!
# The multiplicity-bit decoder as a let-program

`DecC.DPar.Lev pg o` decodes the frequency `w = -z` of a grid point of the binary grid whose
registers are the words `pg` (`z₀`) and `pg + 1 + u m + h` (`z_{u,h}`), as `Decoder.decodeB`
over `𝔽_{2^m}` with the elements represented by their `m` bits:

* `wvB`: the registers `w_{u,h} = (-z_{u,h}) mod 2^{e_{u+1}}`; `d0B`: the multiplicities `0`;
* round `j` (`rdB`), with `t = min(s, ⌊L/2^j⌋)`: the bits of the power sums `S_1, …, S_{2t}`
  (`sB`: the parities of `w_{u,h} - ∑_i d_i [α_i^{2u+1}]_h` at bit `j` for odd indices, squares for
  even ones); the oblivious column sweep of the Hankel matrix `(S_{a+b+1})` (`colB`, one block per
  column: candidate rows, first candidate, pivot row, the inverse `x^{2^m-2}` by squarings and
  products, normalised row, eliminated rows, new matrix, new pivot count); the first column without
  a pivot (`apB`, `fnB`), the locator values at the labels (`e2B`, `zB`) and the new
  multiplicities `d_i + 2^j [locator vanishes at α_i]` (`hB`, `dB`);
* `finB`: the size `∑ d_i`, the acceptance `[∑ d_i ≤ L] [the frequency of d is w]` and the
  memberships `[d_i ≥ 1]`.

The constants (`bn`, `rt`, `ca`, `cm`: bits of powers of the labels and of products of basis
vectors; the register widths) are parameters of `DPar`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

open SLC SLC.WExp XC

/-- The parameters and constants of the decoder. -/
structure DPar where
  /-- The word size. -/
  W : ℕ
  /-- The labels. -/
  s : ℕ
  /-- The bound on the size of the multisets. -/
  L : ℕ
  /-- The bits of a field element. -/
  m : ℕ
  /-- `bn u h i = [α_i^{2u+1}]_h`. -/
  bn : ℕ → ℕ → ℕ → ℤ
  /-- `rt u v h = [e_u e_v]_h`. -/
  rt : ℕ → ℕ → ℕ → ℤ
  /-- `ca i k h = [α_i^k]_h`. -/
  ca : ℕ → ℕ → ℕ → ℤ
  /-- `cm i b v h = [α_i^b e_v]_h`. -/
  cm : ℕ → ℕ → ℕ → ℕ → ℤ
  /-- `eu u = e_{u+1}`. -/
  eu : ℕ → ℕ
  /-- `e_*`. -/
  es : ℕ

namespace DPar

variable (D : DPar)

/-! ### Gadgets -/

/-- Bit `h` of the product of the elements with bits at `pa u`, `pb v`. -/
def mulE (pa pb : ℕ → ℕ) (h : ℕ) : WExp :=
  bitE (sumF D.m fun u => sumF D.m fun v => mul (mul (cst (D.rt u v h)) (var (pa u))) (var (pb v)))
    0

/-- Bit `h` of `a + b c`, for the bit `a` at `pa` and the elements at `pb`, `pc`. -/
def addMulE (pa : ℕ) (pb pc : ℕ → ℕ) (h : ℕ) : WExp :=
  bitE (add (var pa) (sumF D.m fun u => sumF D.m fun v =>
    mul (mul (cst (D.rt u v h)) (var (pb u))) (var (pc v)))) 0

/-- The selection `f a + (1 - f) b`. -/
def selX (f a b : WExp) : WExp := add (mul f a) (mul (sub (cst 1) f) b)

/-- The indicator of a value `x ≡ 0 (mod 2^e)`, `x ≥ 0`. -/
def dvE (x : WExp) (e : ℕ) : WExp := eqE D.W (sub x (mul (cst (2 ^ e)) (sar x e))) (cst 0)

/-! ### The column block -/

section Col

variable (t : ℕ)

/-- The words of a row of the matrix (`t + 1` columns of `m` bits). -/
abbrev nM : ℕ := (t + 1) * D.m
/-- The words of the matrix. -/
abbrev nX : ℕ := t * D.nM t

abbrev oGe (o : ℕ) : ℕ := o + t
abbrev oCa (o : ℕ) : ℕ := o + 2 * t
abbrev oNp (o : ℕ) : ℕ := o + 3 * t
abbrev oFs (o : ℕ) : ℕ := o + 4 * t + 1
abbrev oFd (o : ℕ) : ℕ := o + 5 * t + 1
abbrev oPR (o : ℕ) : ℕ := o + 5 * t + 2
abbrev oRR (o : ℕ) : ℕ := oPR t o + D.nM t
abbrev oIv (o : ℕ) : ℕ := D.oRR t o + D.nM t
abbrev oNR (o : ℕ) : ℕ := D.oIv t o + 2 * (D.m * D.m)
abbrev oSr (o : ℕ) : ℕ := D.oNR t o + D.nM t
abbrev oEl (o : ℕ) : ℕ := D.oSr t o + D.nX t
abbrev oNw (o : ℕ) : ℕ := D.oEl t o + D.nX t
abbrev oRo (o : ℕ) : ℕ := D.oNw t o + D.nX t
/-- The words of a column block. -/
abbrev nCol : ℕ := 5 * t + 3 + 3 * D.nM t + 2 * (D.m * D.m) + 3 * D.nX t

variable (pM : ℕ → ℕ → ℕ → ℕ) (pr c o : ℕ)

/-- `[x = r]`. -/
def isrB : List WExp := List.ofFn fun x : Fin t => eqE D.W (var pr) (cst (x : ℕ))

/-- `[r ≤ x] = ∑_{x' ≤ x} [x' = r]`. -/
def geB : List WExp := List.ofFn fun x : Fin t => sumF ((x : ℕ) + 1) fun x' => var (o + x')

/-- The candidates `[r ≤ x] [M_{x,c} ≠ 0]`. -/
def candB : List WExp := List.ofFn fun x : Fin t =>
  mul (sub (cst 1) (eqE D.W (sumF D.m fun h => var (pM x c h)) (cst 0))) (var (oGe t o + x))

/-- `[no candidate below x]`. -/
def npB : List WExp := List.ofFn fun x : Fin (t + 1) =>
  if (x : ℕ) = 0 then cst 1
  else mul (var (oNp t o + x - 1)) (sub (cst 1) (var (oCa t o + x - 1)))

/-- The first candidate. -/
def fsB : List WExp := List.ofFn fun x : Fin t => mul (var (oCa t o + x)) (var (oNp t o + x))

/-- Some candidate. -/
def fdE : WExp := sub (cst 1) (var (oNp t o + t))

/-- The pivot row `∑_x [fst x] M_x`. -/
def prB : List WExp := List.ofFn fun w : Fin (D.nM t) =>
  sumF t fun x => mul (var (oFs t o + x)) (var (pM x (w / D.m) (w % D.m)))

/-- The row `∑_x [x = r] M_x`. -/
def rrB : List WExp := List.ofFn fun w : Fin (D.nM t) =>
  sumF t fun x => mul (var (o + x)) (var (pM x (w / D.m) (w % D.m)))

/-- The inverse chain: `A_0 = 1`, `Q_k = A_k²`, `A_{k+1} = Q_k · pv`; the last block is
`A_{m-1}² = pv^{2^m - 2}`. -/
def ivB : List WExp := List.ofFn fun w : Fin (2 * (D.m * D.m)) =>
  if (w : ℕ) / D.m = 0 then cst (if (w : ℕ) % D.m = 0 then 1 else 0)
  else if (w : ℕ) / D.m % 2 = 1 then
    D.mulE (fun v => D.oIv t o + ((w : ℕ) / D.m - 1) * D.m + v)
      (fun v => D.oIv t o + ((w : ℕ) / D.m - 1) * D.m + v) ((w : ℕ) % D.m)
  else
    D.mulE (fun v => D.oIv t o + ((w : ℕ) / D.m - 1) * D.m + v) (fun v => oPR t o + c * D.m + v)
      ((w : ℕ) % D.m)

/-- The normalised pivot row. -/
def nrB : List WExp := List.ofFn fun w : Fin (D.nM t) =>
  D.mulE (fun v => oPR t o + (w : ℕ) / D.m * D.m + v)
    (fun v => D.oIv t o + (2 * D.m - 1) * D.m + v) ((w : ℕ) % D.m)

/-- The source rows `[fst x] RR + [¬ fst x] M_x`. -/
def srB : List WExp := List.ofFn fun w : Fin (D.nX t) =>
  selX (var (oFs t o + (w : ℕ) / D.nM t))
    (var (D.oRR t o + (w : ℕ) % D.nM t))
    (var (pM ((w : ℕ) / D.nM t) ((w : ℕ) / D.m % (t + 1)) ((w : ℕ) % D.m)))

/-- The eliminated rows `SRC_x + SRC_{x,c} NR`. -/
def elB : List WExp := List.ofFn fun w : Fin (D.nX t) =>
  D.addMulE (D.oSr t o + w) (fun u => D.oSr t o + (w : ℕ) / D.nM t * D.nM t + c * D.m + u)
    (fun v => D.oNR t o + (w : ℕ) / D.m % (t + 1) * D.m + v) ((w : ℕ) % D.m)

/-- The new matrix `fnd ([x = r] NR + [x ≠ r] E) + (1 - fnd) M`. -/
def nwB : List WExp := List.ofFn fun w : Fin (D.nX t) =>
  selX (var (oFd t o))
    (selX (var (o + (w : ℕ) / D.nM t)) (var (D.oNR t o + (w : ℕ) % D.nM t)) (var (D.oEl t o + w)))
    (var (pM ((w : ℕ) / D.nM t) ((w : ℕ) / D.m % (t + 1)) ((w : ℕ) % D.m)))

/-- **The block of column `c`** at `o`, on the matrix at `pM` and the pivot count at `pr`. -/
def colB : List WExp :=
  D.isrB t pr ++ geB t o ++ D.candB t pM c o ++ npB t o ++ fsB t o ++ [fdE t o] ++
    D.prB t pM o ++ D.rrB t pM o ++ D.ivB t c o ++ D.nrB t o ++ D.srB t pM o ++ D.elB t c o ++
    D.nwB t pM o ++ [add (var pr) (var (oFd t o))]

theorem colB_length : (D.colB t pM pr c o).length = D.nCol t := by
  simp [colB, isrB, geB, candB, npB, fsB, prB, rrB, ivB, nrB, srB, elB, nwB]
  ring

end Col

/-! ### A round -/

section Round

/-- The rows of the Hankel matrix of round `j`. -/
abbrev tt (j : ℕ) : ℕ := min D.s (D.L / 2 ^ j)

variable (j : ℕ)

/-- The power-sum words. -/
abbrev nS : ℕ := 2 * D.tt j * D.m
abbrev oCl (o c : ℕ) : ℕ := o + D.nS j + 1 + c * D.nCol (D.tt j)
abbrev oT (o : ℕ) : ℕ := D.oCl j o (D.tt j + 1)
abbrev oFn (o : ℕ) : ℕ := D.oT j o + (D.tt j + 2)
abbrev oE2 (o : ℕ) : ℕ := D.oFn j o + (D.tt j + 1)
abbrev oZ (o : ℕ) : ℕ := D.oE2 j o + D.s * D.nM (D.tt j)
abbrev oH (o : ℕ) : ℕ := D.oZ j o + D.s * (D.tt j + 1)
abbrev oD (o : ℕ) : ℕ := D.oH j o + D.s
/-- The words of round `j`. -/
abbrev nRd : ℕ := D.nS j + 1 + (D.tt j + 1) * D.nCol (D.tt j) + (D.tt j + 2) + (D.tt j + 1) +
  D.s * D.nM (D.tt j) + D.s * (D.tt j + 1) + 2 * D.s

/-- The matrix read by the block of column `c`: the Hankel matrix of the power sums for `c = 0`,
else the new matrix of column `c - 1`. -/
def pMc (o c x y h : ℕ) : ℕ :=
  if c = 0 then o + (x + y) * D.m + h
  else D.oNw (D.tt j) (D.oCl j o (c - 1)) + x * D.nM (D.tt j) + y * D.m + h

/-- The pivot count read by the block of column `c`. -/
def prc (o c : ℕ) : ℕ := if c = 0 then o + D.nS j else D.oRo (D.tt j) (D.oCl j o (c - 1))

variable (pw pd o : ℕ)

/-- The power-sum bits: parities for odd indices, squares for even ones. -/
def sB : List WExp := List.ofFn fun w : Fin (D.nS j) =>
  if ((w : ℕ) / D.m) % 2 = 0 then
    bitE (sub (var (pw + (w : ℕ) / D.m / 2 * D.m + (w : ℕ) % D.m))
      (sumF D.s fun i => mul (cst (D.bn ((w : ℕ) / D.m / 2) ((w : ℕ) % D.m) i)) (var (pd + i)))) j
  else D.mulE (fun v => o + (((w : ℕ) / D.m + 1) / 2 - 1) * D.m + v)
    (fun v => o + (((w : ℕ) / D.m + 1) / 2 - 1) * D.m + v) ((w : ℕ) % D.m)

/-- The column blocks `0, …, c - 1`. -/
def colsB : ℕ → List WExp
  | 0 => []
  | c + 1 => colsB c ++ D.colB (D.tt j) (D.pMc j o c) (D.prc j o c) c (D.oCl j o c)

/-- The products `∏_{k' < k} [k' is a pivot column]`. -/
def apB : List WExp := List.ofFn fun k : Fin (D.tt j + 2) =>
  if (k : ℕ) = 0 then cst 1
  else mul (var (D.oT j o + k - 1)) (var (oFd (D.tt j) (D.oCl j o (k - 1))))

/-- The first column without a pivot. -/
def fnB : List WExp := List.ofFn fun k : Fin (D.tt j + 1) =>
  mul (var (D.oT j o + k)) (sub (cst 1) (var (oFd (D.tt j) (D.oCl j o k))))

/-- The bits of the locator values `α_i^k + ∑_{b<k} R_{b,k} α_i^b`. -/
def e2B : List WExp := List.ofFn fun w : Fin (D.s * D.nM (D.tt j)) =>
  bitE (add (cst (D.ca ((w : ℕ) / D.nM (D.tt j)) ((w : ℕ) / D.m % (D.tt j + 1)) ((w : ℕ) % D.m)))
    (sumF ((w : ℕ) / D.m % (D.tt j + 1)) fun b => sumF D.m fun v =>
      mul (cst (D.cm ((w : ℕ) / D.nM (D.tt j)) b v ((w : ℕ) % D.m)))
        (var (D.pMc j o (D.tt j + 1) b ((w : ℕ) / D.m % (D.tt j + 1)) v)))) 0

/-- The zero tests of the locator values. -/
def zB : List WExp := List.ofFn fun w : Fin (D.s * (D.tt j + 1)) =>
  eqE D.W (sumF D.m fun h => var (D.oE2 j o + (w : ℕ) * D.m + h)) (cst 0)

/-- The labels hit: `∑_k [k first column without a pivot] [locator at k vanishes]`. -/
def hB : List WExp := List.ofFn fun i : Fin D.s =>
  sumF (D.tt j + 1) fun k => mul (var (D.oFn j o + k)) (var (D.oZ j o + (i : ℕ) * (D.tt j + 1) + k))

/-- The new multiplicities. -/
def dB : List WExp := List.ofFn fun i : Fin D.s =>
  add (var (pd + i)) (mul (cst (2 ^ j)) (var (D.oH j o + i)))

/-- **Round `j`** at `o`, on the registers `w` at `pw` and the multiplicities at `pd`. -/
def rdB : List WExp :=
  D.sB j pw pd o ++ [cst 0] ++ D.colsB j o (D.tt j + 1) ++ D.apB j o ++ D.fnB j o ++ D.e2B j o ++
    D.zB j o ++ D.hB j o ++ D.dB j pd o

theorem colsB_length : ∀ c, (D.colsB j o c).length = c * D.nCol (D.tt j)
  | 0 => by simp [colsB]
  | c + 1 => by rw [colsB, List.length_append, colsB_length c, colB_length]; ring

theorem rdB_length : (D.rdB j pw pd o).length = D.nRd j := by
  simp only [rdB, List.length_append, colsB_length, List.length_singleton]
  simp [sB, apB, fnB, e2B, zB, hB, dB]
  ring

end Round

/-! ### The decoder of one grid point -/

section Lev

/-- The base of round `j`, relative to the first round. -/
def oRd : ℕ → ℕ
  | 0 => 0
  | j + 1 => oRd j + D.nRd j

abbrev nW : ℕ := D.L * D.m
/-- The first round. -/
abbrev oR0 (o : ℕ) : ℕ := o + D.nW + D.s
/-- The multiplicities after `j` rounds. -/
def pdR (o : ℕ) : ℕ → ℕ
  | 0 => o + D.nW
  | j + 1 => D.oD j (D.oR0 o + D.oRd j)

/-- The final block. -/
abbrev oFi (o : ℕ) : ℕ := D.oR0 o + D.oRd (D.L + 1)
abbrev pSd (o : ℕ) : ℕ := D.oFi o
abbrev pLe (o : ℕ) : ℕ := D.oFi o + 1
abbrev pC0 (o : ℕ) : ℕ := D.oFi o + 2
abbrev oCu (o : ℕ) : ℕ := D.oFi o + 3
abbrev pOk (o : ℕ) : ℕ := D.oCu o + D.nW
abbrev oU (o : ℕ) : ℕ := D.pOk o + 1
/-- The words of the decoder. -/
abbrev nLev : ℕ := D.nW + D.s + D.oRd (D.L + 1) + 4 + D.nW + D.s

variable (pg o : ℕ)

/-- The registers `w_{u,h} = (-z_{u,h}) mod 2^{e_{u+1}}`. -/
def wvB : List WExp := List.ofFn fun w : Fin D.nW =>
  mul (sub (cst 1) (eqE D.W (var (pg + 1 + w)) (cst 0)))
    (sub (cst (2 ^ D.eu ((w : ℕ) / D.m))) (var (pg + 1 + w)))

/-- The multiplicities `0`. -/
def d0B : List WExp := List.ofFn fun _ : Fin D.s => cst 0

/-- The rounds `0, …, j - 1`. -/
def rdsB : ℕ → List WExp
  | 0 => []
  | j + 1 => rdsB j ++ D.rdB j o (D.pdR o j) (D.oR0 o + D.oRd j)

/-- The register checks `[(z_{u,h} + ∑_i d_i [α_i^{2u+1}]_h) ≡ 0 (mod 2^{e_{u+1}})]`. -/
def cuB : List WExp := List.ofFn fun w : Fin D.nW =>
  D.dvE (add (var (pg + 1 + w)) (sumF D.s fun i =>
    mul (cst (D.bn ((w : ℕ) / D.m) ((w : ℕ) % D.m) i)) (var (D.pdR o (D.L + 1) + i))))
    (D.eu ((w : ℕ) / D.m))

/-- The final block: the size, the checks, the acceptance and the memberships. -/
def finB : List WExp :=
  [sumF D.s fun i => var (D.pdR o (D.L + 1) + i),
    sumF (D.L + 1) fun v => eqE D.W (var (D.pSd o)) (cst (v : ℕ)),
    D.dvE (add (var pg) (var (D.pSd o))) D.es] ++
  D.cuB pg o ++
  [eqE D.W (add (add (sub (cst 1) (var (D.pLe o))) (sub (cst 1) (var (D.pC0 o))))
    (sumF D.nW fun w => sub (cst 1) (var (D.oCu o + w)))) (cst 0)] ++
  List.ofFn fun i : Fin D.s => sub (cst 1) (eqE D.W (var (D.pdR o (D.L + 1) + i)) (cst 0))

/-- **The decoder** of the grid point at `pg`, at `o`. -/
def Lev : List WExp := D.wvB pg ++ D.d0B ++ D.rdsB o (D.L + 1) ++ D.finB pg o

theorem rdsB_length : ∀ j, (D.rdsB o j).length = D.oRd j
  | 0 => by simp [rdsB, oRd]
  | j + 1 => by rw [rdsB, List.length_append, rdsB_length j, rdB_length, oRd]

theorem Lev_length : (D.Lev pg o).length = D.nLev := by
  simp only [Lev, finB, List.length_append, rdsB_length, List.length_cons]
  simp [wvB, d0B, cuB]
  ring

end Lev

end DPar

end DecC

end Refined

end LinearQuerySynthesis
