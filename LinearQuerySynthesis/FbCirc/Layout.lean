/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Basic

/-!
# The let-program of two consecutive stages: selector, feedback, selector

One reduction step of the evaluator (`Prm.pathC`, level `i + 1`) on a dyadic matrix `V` on
`Fin k ⊕ Fin s` (`d = k + s`, denominators `2^{e_V}`), at the grid point `z` of the address:

1. the row selection (`execRows V`), giving the stage permutation `π = execPerm V`;
2. the rounded child `F̃ = childQ V π K P t z` (`feedbackQ` on `permRowsQ π V`, the phases `Z̃(z)`
   of `phaseQ`, the rounded Neumann iteration `neuIter`), with denominators `2^{b_S}`;
3. the row selection of the next level on `F̃` split as `Fin k₂ ⊕ Fin s₂` (`k = k₂ + s₂`).

The program, as integer numerators (all positions absolute; the inputs are the numerators of `V`
at scale `2^{e_V}` and the coordinates of `z`):

* `S1`: the frame inputs `16·V_{r, k+a}` of the first selector and its stage program, shifted;
* `Meq`, `Mw`: the masked scan `W_{p,c} = ∑_r [dest_r = p] V_{r,c}`, which reads the source row
  of every destination from the selector's destination words (`eqE`, `wE`);
* `Phi`: for every selected row `j`, the exponent `c_j = (z₀ + ∑_l ((j+1)^{l+1} mod P) z_l) mod 2^K`,
  its bits, and the rounded powering of the root from the top bit (`qpowTop`), at scale
  `2^{b_ph}`;
* `Xb`, `BZb`: `X = D Z̃` and `B Z̃` (exact, scale `2^{e_V + b_ph}`);
* `Hb`: the rounded iteration `H ← rnd_{b_S}(C + X H)` from `H = 0`, `n_I` times;
* `Fb`: the child `F̃ = rnd_{b_S}(A + (B Z̃) H)`, scale `2^{b_S}`;
* `S2`: the frame inputs `16·F̃_{r, k₂+a}` of the second selector and its stage program, shifted.

Every rounding is an arithmetic shift of a numerator at a known scale, at exactly the steps of
the evaluator.
-/

namespace LinearQuerySynthesis

namespace FbC

open SLC SLC.WExp Exec SelC
open SelC.Par (cmulE)

/-- The parameters of two consecutive stages. -/
structure FPar where
  /-- The rows kept by the second stage. -/
  k2 : ℕ
  /-- The rows selected by the second stage. -/
  s2 : ℕ
  /-- The rows selected by the first stage. -/
  s : ℕ
  /-- The denominators of the supplied matrix, `2^{e_V}`. -/
  eV : ℕ
  /-- The rounding bits of the child (`stepBits`). -/
  bS : ℕ
  /-- The bits of the phases (`phaseBits`). -/
  bph : ℕ
  /-- The iterations of the Neumann series (`stepIters`). -/
  nI : ℕ
  /-- The grid exponent, `M = 2^K`. -/
  K : ℕ
  /-- The length of the grid. -/
  L : ℕ
  /-- The frequency modulus. -/
  Pm : ℕ
  /-- The word width. -/
  W : ℕ
  /-- The width parameter of the selectors. -/
  E1 : ℕ

namespace FPar

variable (F : FPar)

/-- The rows kept by the first stage: the dimension of the child, split as `k₂ + s₂`. -/
def k : ℕ := F.k2 + F.s2

/-- The dimension of the first stage. -/
def d : ℕ := F.k + F.s

/-- The first selector. -/
def P1 : Par := ⟨F.d, F.s, selDbl F.d, selBits F.d, 17 * 2 ^ F.eV, F.W, F.E1⟩

/-- The second selector. -/
def P2 : Par := ⟨F.k, F.s2, selDbl F.k, selBits F.k, 17 * 2 ^ F.bS, F.W, F.E1⟩

/-- The numerators of the root `exp(2πi/2^K)` and of `1`, at scale `2^{b_ph}`. -/
def wre : ℤ := numQ F.bph (rootQ F.bph F.K).re
def wim : ℤ := numQ F.bph (rootQ F.bph F.K).im
def one : ℤ := 2 ^ F.bph

/-- The frequency coefficient of row `j` and grid coordinate `l`. -/
def coef (j l : ℕ) : ℕ := (j + 1) ^ (l + 1) % F.Pm

/-! ### Inputs -/

/-- The number of inputs: the numerators of `V` and the grid point. -/
def nIn0 : ℕ := 2 * (F.d * F.d) + 1 + F.L

/-- Part `q` of entry `(i, j)` of `V`. -/
def vI (i j q : ℕ) : ℕ := 2 * (i * F.d + j) + q

/-- The grid coordinates. -/
def zI0 : ℕ := 2 * (F.d * F.d)
def zIl (l : ℕ) : ℕ := 2 * (F.d * F.d) + 1 + l

/-! ### The first selector -/

/-- The frame input `u = 2(r s + a) + q` of the first selector: `16·V_{r, k+a}`. -/
def in1E (u : ℕ) : WExp :=
  mul (cst 16) (var (F.vI (u / (2 * F.s)) (F.k + u / 2 % F.s) (u % 2)))

/-- The first selector: its frame inputs and its stage program, shifted to `nIn0`. -/
def S1 : List WExp :=
  List.ofFn (fun u : Fin F.P1.nIn => F.in1E u) ++ F.P1.prog.map (shift F.nIn0)

/-- The destination word of row `r`. -/
def dest (r : ℕ) : ℕ := F.nIn0 + F.P1.dI r

/-! ### The masked scan -/

def oM : ℕ := F.nIn0 + (F.P1.nIn + F.P1.total)

/-- `[dest_r = p]`. -/
def eqI (r p : ℕ) : ℕ := F.oM + (r * F.d + p)

def eqE (r p : ℕ) : WExp :=
  mul (geZ F.W (sub (var (F.dest r)) (cst p))) (geZ F.W (sub (cst p) (var (F.dest r))))

def Meq : List WExp := List.ofFn fun u : Fin (F.d * F.d) => F.eqE (u / F.d) (u % F.d)

/-- Part `q` of entry `(p, c)` of the permuted matrix `W = P_π⁻¹ V`. -/
def wI (p c q : ℕ) : ℕ := F.oM + F.d * F.d + (2 * (p * F.d + c) + q)

def wE (p c q : ℕ) : WExp :=
  sumE ((List.range F.d).map fun r => mul (var (F.eqI r p)) (var (F.vI r c q)))

def Mw : List WExp := List.ofFn fun u : Fin (2 * (F.d * F.d)) => F.wE (u / 2 / F.d) (u / 2 % F.d) (u % 2)

/-! ### The phases -/

def oP : ℕ := F.oM + 3 * (F.d * F.d)

/-- The block of row `j`: the sum, the exponent, `K` bits, the start `1` and `6` words per
step. -/
def Phs : ℕ := 7 * F.K + 4

def sI (j : ℕ) : ℕ := F.oP + j * F.Phs
def cI (j : ℕ) : ℕ := F.sI j + 1
def bitI (j i : ℕ) : ℕ := F.sI j + 2 + i
/-- The value after `m` steps (`m ≤ K`), part `q`. -/
def vpI (j m q : ℕ) : ℕ := F.sI j + 2 + F.K + 6 * m + q
/-- Field `f` of step `m + 1`: `0, 1` the factor, `2, 3` the square, `4, 5` the value. -/
def stI (j m f : ℕ) : ℕ := F.sI j + 4 + F.K + 6 * m + f

/-- Local word `ℓ` of the block of row `j`. -/
def phE (j ℓ : ℕ) : WExp :=
  if ℓ = 0 then
    sumE (var F.zI0 :: (List.range F.L).map fun l => mul (cst (F.coef j l : ℤ)) (var (F.zIl l)))
  else if ℓ = 1 then
    sub (var (F.sI j)) (mul (cst (2 ^ F.K)) (sar (var (F.sI j)) F.K))
  else if ℓ < 2 + F.K then
    sub (sar (var (F.cI j)) (ℓ - 2)) (mul (cst 2) (sar (var (F.cI j)) (ℓ - 2 + 1)))
  else if ℓ = 2 + F.K then cst F.one
  else if ℓ = 3 + F.K then cst 0
  else
    let m := (ℓ - (4 + F.K)) / 6
    let f := (ℓ - (4 + F.K)) % 6
    let bit := var (F.bitI j (F.K - 1 - m))
    if f = 0 then add (cst F.one) (mul bit (cst (F.wre - F.one)))
    else if f = 1 then mul bit (cst F.wim)
    else if f = 2 then sub (mul (var (F.vpI j m 0)) (var (F.vpI j m 0)))
      (mul (var (F.vpI j m 1)) (var (F.vpI j m 1)))
    else if f = 3 then mul (cst 2) (mul (var (F.vpI j m 0)) (var (F.vpI j m 1)))
    else if f = 4 then sar (sub (mul (var (F.stI j m 2)) (var (F.stI j m 0)))
      (mul (var (F.stI j m 3)) (var (F.stI j m 1)))) (2 * F.bph)
    else sar (add (mul (var (F.stI j m 2)) (var (F.stI j m 1)))
      (mul (var (F.stI j m 3)) (var (F.stI j m 0)))) (2 * F.bph)

def Phi : List WExp := List.ofFn fun u : Fin (F.s * F.Phs) => F.phE (u / F.Phs) (u % F.Phs)

/-- Part `q` of the phase `ζ_j`. -/
def zeI (j q : ℕ) : ℕ := F.vpI j F.K q

/-! ### The feedback update -/

def oN : ℕ := F.oP + F.s * F.Phs

/-- `X = D Z̃` (`s × s`). -/
def xI (i j q : ℕ) : ℕ := F.oN + (2 * (i * F.s + j) + q)

def xE (i j q : ℕ) : WExp :=
  cmulE q (var (F.wI (F.k + i) (F.k + j) 0)) (var (F.wI (F.k + i) (F.k + j) 1))
    (var (F.zeI j 0)) (var (F.zeI j 1))

def Xb : List WExp := List.ofFn fun u : Fin (2 * (F.s * F.s)) => F.xE (u / 2 / F.s) (u / 2 % F.s) (u % 2)

/-- `B Z̃` (`k × s`). -/
def bzI (i j q : ℕ) : ℕ := F.oN + 2 * (F.s * F.s) + (2 * (i * F.s + j) + q)

def bzE (i j q : ℕ) : WExp :=
  cmulE q (var (F.wI i (F.k + j) 0)) (var (F.wI i (F.k + j) 1)) (var (F.zeI j 0)) (var (F.zeI j 1))

def BZb : List WExp := List.ofFn fun u : Fin (2 * (F.k * F.s)) => F.bzE (u / 2 / F.s) (u / 2 % F.s) (u % 2)

/-- The size of one iterate `H` (`s × k`). -/
def hsz : ℕ := 2 * (F.s * F.k)

def oH : ℕ := F.oN + 2 * (F.s * F.s) + 2 * (F.k * F.s)

/-- Part `q` of entry `(i, j)` of the `m`-th iterate. -/
def hI (m i j q : ℕ) : ℕ := F.oH + (m * F.hsz + (2 * (i * F.k + j) + q))

/-- The scale of `C` in the update: `2^{b_ph + b_S}`. -/
def cScale : ℤ := 2 ^ (F.bph + F.bS)

/-- Entry `(i, j)` of `H_{m+1} = rnd(C + X H_m)`. -/
def hE (m i j q : ℕ) : WExp :=
  sar (add (mul (cst F.cScale) (var (F.wI (F.k + i) j q)))
    (sumE ((List.range F.s).map fun l =>
      cmulE q (var (F.xI i l 0)) (var (F.xI i l 1)) (var (F.hI m l j 0)) (var (F.hI m l j 1)))))
    (F.eV + F.bph)

/-- The iterates: `H_0 = 0`, then `n_I` updates. -/
def hAt (u : ℕ) : WExp :=
  if u < F.hsz then cst 0 else
    F.hE (u / F.hsz - 1) (u % F.hsz / 2 / F.k) (u % F.hsz / 2 % F.k) (u % F.hsz % 2)

def Hb : List WExp := List.ofFn fun u : Fin ((F.nI + 1) * F.hsz) => F.hAt u

def oF : ℕ := F.oH + (F.nI + 1) * F.hsz

/-- Part `q` of entry `(i, j)` of the child (`k × k`, scale `2^{b_S}`). -/
def fI (i j q : ℕ) : ℕ := F.oF + (2 * (i * F.k + j) + q)

def fE (i j q : ℕ) : WExp :=
  sar (add (mul (cst F.cScale) (var (F.wI i j q)))
    (sumE ((List.range F.s).map fun l =>
      cmulE q (var (F.bzI i l 0)) (var (F.bzI i l 1)) (var (F.hI F.nI l j 0)) (var (F.hI F.nI l j 1)))))
    (F.eV + F.bph)

def Fb : List WExp := List.ofFn fun u : Fin (2 * (F.k * F.k)) => F.fE (u / 2 / F.k) (u / 2 % F.k) (u % 2)

/-! ### The second selector -/

def o2 : ℕ := F.oF + 2 * (F.k * F.k)

/-- The frame input `u = 2(r s₂ + a) + q` of the second selector: `16·F̃_{r, k₂+a}`. -/
def in2E (u : ℕ) : WExp :=
  mul (cst 16) (var (F.fI (u / (2 * F.s2)) (F.k2 + u / 2 % F.s2) (u % 2)))

def S2 : List WExp :=
  List.ofFn (fun u : Fin F.P2.nIn => F.in2E u) ++ F.P2.prog.map (shift F.o2)

/-- **The transition program**: the first selector and the feedback update. -/
def tprog : List WExp := F.S1 ++ F.Meq ++ F.Mw ++ F.Phi ++ F.Xb ++ F.BZb ++ F.Hb ++ F.Fb

/-- **The program of two consecutive stages.** -/
def prog : List WExp := F.S1 ++ F.Meq ++ F.Mw ++ F.Phi ++ F.Xb ++ F.BZb ++ F.Hb ++ F.Fb ++ F.S2

theorem prog_eq : F.prog = F.tprog ++ F.S2 := rfl

/-! ### Block lengths -/

theorem S1_length : F.S1.length = F.P1.nIn + F.P1.total := by simp [S1, Par.prog_length]
theorem Meq_length : F.Meq.length = F.d * F.d := by simp [Meq]
theorem Mw_length : F.Mw.length = 2 * (F.d * F.d) := by simp [Mw]
theorem Phi_length : F.Phi.length = F.s * F.Phs := by simp [Phi]
theorem Xb_length : F.Xb.length = 2 * (F.s * F.s) := by simp [Xb]
theorem BZb_length : F.BZb.length = 2 * (F.k * F.s) := by simp [BZb]
theorem Hb_length : F.Hb.length = (F.nI + 1) * F.hsz := by simp [Hb]
theorem Fb_length : F.Fb.length = 2 * (F.k * F.k) := by simp [Fb]
theorem S2_length : F.S2.length = F.P2.nIn + F.P2.total := by simp [S2, Par.prog_length]

end FPar

end FbC

end LinearQuerySynthesis
