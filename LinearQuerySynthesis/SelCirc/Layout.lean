/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.SLBlock

/-!
# The let-program of a row-selection stage: layout

The circuit of one row-selection stage (the executable choice
`Exec.selRows`) is generated as one let-program (`SLExpr.lean`). This file fixes its variables and
its expressions; `SelCirc/Step.lean` proves what they compute.

**Inputs.** The frame `X` (`n` rows in scan order, `s` columns), as numerators over a common
denominator `D_X`: variable `xI r a p = 2(r s + a) + p` holds part `p` (real, imaginary) of
`X_{r a} D_X`.

**One greedy step `j`** (`SZ` variables from `sb j`), reading the used bits `uIn j r` of the rows
before the step:

* `T` (`tE`): the Gram matrix of the used rows, `T_{ac} = ∑_r u_r X̄_{ra} X_{rc}` (scale `D_X²`);
* `E_z = 1 - Q_z` (`eE`) for the two barrier matrices `Q_z = (u + 4z/d) I - T` (scale
  `L = d D_X²`);
* `K` rounded Neumann doublings of each (`nE`): the first rounds `E²` and `1 + E` to `b`
  fractional bits by a division by the constants `L²` and `L` (`divE`), the others by a shift
  (scale `2^b`);
* `R̃²` (`r2E`, scale `2^{2b}`), `b̃ = Tr Ã - Tr R̃` (`bE`, scale `2^b`);
* per row the two quadratic forms `q₁ = v R̃ v†`, `q₂ = v R̃² v†` through the vectors `R̃ v†`
  and `R̃² v†` (`wE`, `qE`);
* per row the accept bit `(1 - u_r) [4(b̃ q₁ + q₂) < 3 b̃]` (`accE`, by the sign of
  `3 b̃ - 4(b̃ q₁ + q₂) - 1` after clearing denominators), the first-hit bit
  `acc_r [∑_{r' < r} acc_{r'} = 0]` (`hE`), the index of the hit (`idxE`) and the new used bits
  (`uE`).

**The permutation** (`dE`, after the `s` steps): the destination of every row, its selection rank
`k + j` if it was selected at step `j`, its rank among the unselected rows otherwise.

The program is `prog = [exprAt 0, …]`: `exprAt` decodes a position into its block and entry.
-/

namespace LinearQuerySynthesis

namespace SelC

open SLC SLC.WExp

/-- `2(a s + c) + p`: part `p` of entry `(a, c)` of a block with `s` columns of complex entries. -/
def mI (s a c p : ℕ) : ℕ := 2 * (a * s + c) + p

theorem mI_lt {s n a c p : ℕ} (ha : a < n) (hc : c < s) (hp : p < 2) :
    mI s a c p < 2 * (n * s) := by
  unfold mI
  have : a * s + c < n * s := by
    have : (a + 1) * s ≤ n * s := Nat.mul_le_mul_right _ ha
    rw [Nat.succ_mul] at this
    omega
  omega

theorem dec_mI {s a c p : ℕ} (hc : c < s) (hp : p < 2) :
    mI s a c p / (2 * s) = a ∧ mI s a c p / 2 % s = c ∧ mI s a c p % 2 = p := by
  have hs : 0 < s := by omega
  unfold mI
  refine ⟨?_, ?_, by omega⟩
  · rw [show 2 * (a * s + c) + p = (2 * c + p) + 2 * s * a by ring,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  · rw [show (2 * (a * s + c) + p) / 2 = a * s + c by omega,
      show a * s + c = c + s * a by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

theorem dec_blk {j m o : ℕ} (ho : o < m) : (j * m + o) / m = j ∧ (j * m + o) % m = o := by
  have hm : 0 < m := by omega
  refine ⟨?_, ?_⟩
  · rw [show j * m + o = o + m * j by ring, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt ho,
      zero_add]
  · rw [show j * m + o = o + m * j by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ho]

/-- The parameters of a stage circuit: `n` rows, `s` steps (and frame columns), `K` doublings,
`b` fractional bits, the frame denominator `D_X`, the word width `W` and the exponent `E₁` of
the constant divisions. -/
structure Par where
  n : ℕ
  s : ℕ
  K : ℕ
  b : ℕ
  DX : ℕ
  W : ℕ
  E1 : ℕ

namespace Par

variable (P : Par)

/-- The number of variables of a complex `s × s` matrix. -/
def q2 : ℕ := 2 * (P.s * P.s)

/-- The number of input variables (the frame). -/
def nIn : ℕ := 2 * (P.n * P.s)

/-- The common denominator `L = d D_X²` of the barrier matrices. -/
def L : ℕ := P.n * (P.DX * P.DX)

/-! ### Offsets within a step -/

def oNA : ℕ := 3 * P.q2
def oR2 : ℕ := 3 * P.q2 + 4 * (P.K * P.q2)
def oB : ℕ := 4 * P.q2 + 4 * (P.K * P.q2)
def oW1 : ℕ := P.oB + 1
def oQ1 : ℕ := P.oW1 + P.nIn
def oW2 : ℕ := P.oQ1 + P.n
def oQ2 : ℕ := P.oW2 + P.nIn
def oAcc : ℕ := P.oQ2 + P.n
def oH : ℕ := P.oAcc + P.n
def oIdx : ℕ := P.oH + P.n
def oU : ℕ := P.oIdx + 1

/-- The number of variables of one step. -/
def SZ : ℕ := P.oU + P.n

/-- The total number of defined variables: the initial used bits, `s` steps, the destinations. -/
def total : ℕ := P.n + P.s * P.SZ + P.n

/-! ### Variables -/

/-- The first variable of step `j`. -/
def sb (j : ℕ) : ℕ := P.nIn + P.n + j * P.SZ

/-- Frame entry `(r, a)`, part `p`. -/
def xI (r a p : ℕ) : ℕ := mI P.s r a p

/-- The used bit of row `r` before step `j`. -/
def uIn (j r : ℕ) : ℕ := P.nIn + j * P.SZ + r

def tI (j a c p : ℕ) : ℕ := P.sb j + mI P.s a c p

def eI (j z a c p : ℕ) : ℕ := P.sb j + (1 + z) * P.q2 + mI P.s a c p

/-- Doubling `k ≥ 1` of chain `z` (`0`: `Ã`, `1`: `R̃`), part `w` (`0`: `P̃`, `1`: `S̃`). -/
def nI (j z k w a c p : ℕ) : ℕ :=
  P.sb j + P.oNA + z * (2 * (P.K * P.q2)) + (k - 1) * (2 * P.q2) + w * P.q2 + mI P.s a c p

def r2I (j a c p : ℕ) : ℕ := P.sb j + P.oR2 + mI P.s a c p

def bI (j : ℕ) : ℕ := P.sb j + P.oB

def wI (j z r a p : ℕ) : ℕ := P.sb j + (if z = 0 then P.oW1 else P.oW2) + mI P.s r a p

def qI (j z r : ℕ) : ℕ := P.sb j + (if z = 0 then P.oQ1 else P.oQ2) + r

def accI (j r : ℕ) : ℕ := P.sb j + P.oAcc + r

def hI (j r : ℕ) : ℕ := P.sb j + P.oH + r

def idxI (j : ℕ) : ℕ := P.sb j + P.oIdx

def dI (r : ℕ) : ℕ := P.nIn + P.n + P.s * P.SZ + r

/-! ### Expressions -/

/-- Part `p` of a product of complex numbers `(x₀ + i x₁)(y₀ + i y₁)`. -/
def cmulE (p : ℕ) (x0 x1 y0 y1 : WExp) : WExp :=
  if p = 0 then sub (mul x0 y0) (mul x1 y1) else add (mul x0 y1) (mul x1 y0)

/-- Part `p` of entry `(a, c)` of the product of the matrices with variables `A`, `B`. -/
def prodE (s : ℕ) (A B : ℕ → ℕ → ℕ → ℕ) (a c p : ℕ) : WExp :=
  sumE ((List.range s).map fun m =>
    cmulE p (var (A a m 0)) (var (A a m 1)) (var (B m c 0)) (var (B m c 1)))

/-- The identity pattern: `1` at the real part of a diagonal entry. -/
def dlt (a c p : ℕ) : ℤ := if a = c ∧ p = 0 then 1 else 0

/-- Part `p` of `x̄ y` for `x = x₀ + i x₁`, `y = y₀ + i y₁`. -/
def gramTerm (p : ℕ) (x0 x1 y0 y1 : WExp) : WExp :=
  if p = 0 then add (mul x0 y0) (mul x1 y1) else sub (mul x0 y1) (mul x1 y0)

/-- The Gram matrix of the used rows. -/
def tE (j a c p : ℕ) : WExp :=
  sumE ((List.range P.n).map fun r => mul (var (P.uIn j r))
    (gramTerm p (var (P.xI r a 0)) (var (P.xI r a 1)) (var (P.xI r c 0)) (var (P.xI r c 1))))

/-- The diagonal constant of `E_z L`: `(d - 4s - 4j - 4z) D_X²`. -/
def eC (j z : ℕ) : ℤ := ((P.n : ℤ) - 4 * P.s - 4 * j - 4 * z) * ((P.DX * P.DX : ℕ) : ℤ)

/-- `E_z = 1 - Q_z = (1 - u - 4z/d) I + T`, scaled by `L`. -/
def eE (j z a c p : ℕ) : WExp :=
  add (cst (dlt a c p * P.eC j z)) (mul (cst (P.n : ℤ)) (var (P.tI j a c p)))

/-- The offset `2^{E₁}` of the constant divisions. -/
def offs : ℕ := 2 ^ P.E1

/-- The shift `3E₁ + 1` of the constant divisions. -/
def dT : ℕ := 3 * P.E1 + 1

/-- Doubling `k` of chain `z`, part `w`: for `k = 1` from `E` (rounding `E²` and `1 + E` by the
constant divisions), for `k ≥ 2` from doubling `k - 1` (rounding by a shift). -/
def nE (j z k w a c p : ℕ) : WExp :=
  if k ≤ 1 then
    if w = 0 then
      divE (mul (prodE P.s (P.eI j z) (P.eI j z) a c p) (cst ((2 ^ P.b : ℕ) : ℤ)))
        (P.L * P.L) P.offs P.dT
    else
      divE (mul (add (cst (dlt a c p * (P.L : ℤ))) (var (P.eI j z a c p)))
        (cst ((2 ^ P.b : ℕ) : ℤ))) P.L P.offs P.dT
  else
    if w = 0 then sar (prodE P.s (P.nI j z (k - 1) 0) (P.nI j z (k - 1) 0) a c p) P.b
    else add (var (P.nI j z (k - 1) 1 a c p))
      (sar (prodE P.s (P.nI j z (k - 1) 0) (P.nI j z (k - 1) 1) a c p) P.b)

/-- `R̃²`. -/
def r2E (j a c p : ℕ) : WExp := prodE P.s (P.nI j 1 P.K 1) (P.nI j 1 P.K 1) a c p

/-- `b̃ = Tr Ã - Tr R̃` (real parts). -/
def bE (j : ℕ) : WExp :=
  sub (sumE ((List.range P.s).map fun a => var (P.nI j 0 P.K 1 a a 0)))
    (sumE ((List.range P.s).map fun a => var (P.nI j 1 P.K 1 a a 0)))

/-- Part `p` of `m ȳ` for `m = m₀ + i m₁`, `y = y₀ + i y₁`. -/
def wTerm (p : ℕ) (m0 m1 y0 y1 : WExp) : WExp :=
  if p = 0 then add (mul m0 y0) (mul m1 y1) else sub (mul m1 y0) (mul m0 y1)

/-- The matrix of the quadratic form `z` (`0`: `R̃`, `1`: `R̃²`). -/
def mOf (j z : ℕ) : ℕ → ℕ → ℕ → ℕ := if z = 0 then P.nI j 1 P.K 1 else P.r2I j

/-- `(M v̄)_a = ∑_c M_{ac} v̄_c` for row `r`. -/
def wE (j z r a p : ℕ) : WExp :=
  sumE ((List.range P.s).map fun c => wTerm p (var (P.mOf j z a c 0)) (var (P.mOf j z a c 1))
    (var (P.xI r c 0)) (var (P.xI r c 1)))

/-- `Re ∑_a v_a (M v̄)_a = v M v†`. -/
def qE (j z r : ℕ) : WExp :=
  sumE ((List.range P.s).map fun a => sub (mul (var (P.xI r a 0)) (var (P.wI j z r a 0)))
    (mul (var (P.xI r a 1)) (var (P.wI j z r a 1))))

/-- `3 b̃ - 4(b̃ q₁ + q₂) - 1`, scaled by `D_X² 2^{2b}`. -/
def testE (j r : ℕ) : WExp :=
  sub (sub (mul (cst ((3 * (P.DX * P.DX) * 2 ^ P.b : ℕ) : ℤ)) (var (P.bI j)))
    (mul (cst 4) (add (mul (var (P.bI j)) (var (P.qI j 0 r))) (var (P.qI j 1 r))))) (cst 1)

/-- The accept bit of row `r`: unused and passing the test. -/
def accE (j r : ℕ) : WExp := mul (sub (cst 1) (var (P.uIn j r))) (geZ P.W (P.testE j r))

/-- The first-hit bit of row `r`: accepted, and no earlier row accepted. -/
def hE (j r : ℕ) : WExp :=
  mul (var (P.accI j r)) (geZ P.W (sub (cst 0) (sumE ((List.range r).map fun r' => var (P.accI j r')))))

/-- The index of the hit. -/
def idxE (j : ℕ) : WExp :=
  sumE ((List.range P.n).map fun (r : ℕ) => mul (cst (r : ℤ)) (var (P.hI j r)))

/-- The used bits after the step. -/
def uE (j r : ℕ) : WExp := add (var (P.uIn j r)) (var (P.hI j r))

/-- The destination of row `r`: `k + j` if it was selected at step `j` (`k = n - s`), its rank
among the unselected rows otherwise. -/
def dE (r : ℕ) : WExp :=
  add (mul (var (P.uIn P.s r)) (add (cst ((P.n - P.s : ℕ) : ℤ))
      (sumE ((List.range P.s).map fun (j : ℕ) => mul (cst (j : ℤ)) (var (P.hI j r))))))
    (mul (sub (cst 1) (var (P.uIn P.s r)))
      (sumE ((List.range r).map fun r' => sub (cst 1) (var (P.uIn P.s r')))))

/-- Decode an entry offset of a block with `s` columns. -/
def dec3 (e : ℕ) (f : ℕ → ℕ → ℕ → WExp) : WExp := f (e / (2 * P.s)) (e / 2 % P.s) (e % 2)

/-- The expression at offset `o` of step `j`. -/
def stepE (j o : ℕ) : WExp :=
  if o < P.q2 then P.dec3 o (P.tE j)
  else if o < 3 * P.q2 then P.dec3 ((o - P.q2) % P.q2) (P.eE j ((o - P.q2) / P.q2))
  else if o < P.oR2 then
    P.dec3 ((o - P.oNA) % (2 * (P.K * P.q2)) % (2 * P.q2) % P.q2)
      (P.nE j ((o - P.oNA) / (2 * (P.K * P.q2)))
        ((o - P.oNA) % (2 * (P.K * P.q2)) / (2 * P.q2) + 1)
        ((o - P.oNA) % (2 * (P.K * P.q2)) % (2 * P.q2) / P.q2))
  else if o < P.oB then P.dec3 (o - P.oR2) (P.r2E j)
  else if o < P.oW1 then P.bE j
  else if o < P.oQ1 then P.dec3 (o - P.oW1) (P.wE j 0)
  else if o < P.oW2 then P.qE j 0 (o - P.oQ1)
  else if o < P.oQ2 then P.dec3 (o - P.oW2) (P.wE j 1)
  else if o < P.oAcc then P.qE j 1 (o - P.oQ2)
  else if o < P.oH then P.accE j (o - P.oAcc)
  else if o < P.oIdx then P.hE j (o - P.oH)
  else if o < P.oU then P.idxE j
  else P.uE j (o - P.oU)

/-- **The expression defining variable `nIn + u`.** -/
def exprAt (u : ℕ) : WExp :=
  if u < P.n then cst 0
  else if u < P.n + P.s * P.SZ then P.stepE ((u - P.n) / P.SZ) ((u - P.n) % P.SZ)
  else P.dE (u - (P.n + P.s * P.SZ))

/-- **The let-program of the stage.** -/
def prog : List WExp := List.ofFn fun u : Fin P.total => P.exprAt u

theorem prog_length : P.prog.length = P.total := by simp [prog]

theorem prog_get (u : ℕ) (hu : u < P.prog.length) : P.prog[u] = P.exprAt u := by
  simp [prog]

/-! ### Positions -/

theorem SZ_pos : 0 < P.SZ := by unfold SZ oU; omega

theorem exprAt_zero {r : ℕ} (hr : r < P.n) : P.exprAt r = cst 0 := by
  simp [exprAt, hr]

theorem exprAt_step {j o : ℕ} (hj : j < P.s) (ho : o < P.SZ) :
    P.exprAt (P.n + j * P.SZ + o) = P.stepE j o := by
  have h1 : (j + 1) * P.SZ ≤ P.s * P.SZ := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at h1
  have hd := dec_blk (j := j) ho
  simp only [exprAt]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show P.n + j * P.SZ + o - P.n = j * P.SZ + o by omega,
    hd.1, hd.2]

theorem exprAt_dest {r : ℕ} : P.exprAt (P.n + P.s * P.SZ + r) = P.dE r := by
  simp only [exprAt]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

section StepPos

variable {j a c p : ℕ} (hc : c < P.s) (hp : p < 2)
include hc hp

theorem stepE_t (ha : a < P.s) : P.stepE j (mI P.s a c p) = P.tE j a c p := by
  have hl := mI_lt ha hc hp
  have hd := dec_mI (a := a) hc hp
  simp only [stepE]
  rw [ite_eq_left (by unfold q2; exact hl)]
  simp only [dec3, hd.1, hd.2.1, hd.2.2]

theorem stepE_e (ha : a < P.s) {z : ℕ} (hz : z < 2) :
    P.stepE j ((1 + z) * P.q2 + mI P.s a c p) = P.eE j z a c p := by
  have hl : mI P.s a c p < P.q2 := mI_lt ha hc hp
  have hd := dec_mI (a := a) hc hp
  have hb := dec_blk (j := z) hl
  have hz' : z * P.q2 ≤ P.q2 := by
    have := Nat.mul_le_mul_right P.q2 (show z ≤ 1 by omega); simpa using this
  simp only [stepE]
  rw [ite_eq_right (by rw [add_mul, one_mul]; omega), ite_eq_left (by rw [add_mul, one_mul]; omega),
    show (1 + z) * P.q2 + mI P.s a c p - P.q2 = z * P.q2 + mI P.s a c p by rw [add_mul, one_mul]; omega,
    hb.1, hb.2]
  simp only [dec3, hd.1, hd.2.1, hd.2.2]

theorem stepE_n (ha : a < P.s) {z k w : ℕ} (hz : z < 2) (hk1 : 1 ≤ k) (hk : k ≤ P.K) (hw : w < 2) :
    P.stepE j (P.oNA + z * (2 * (P.K * P.q2)) + (k - 1) * (2 * P.q2) + w * P.q2 + mI P.s a c p) =
      P.nE j z k w a c p := by
  have hl : mI P.s a c p < P.q2 := mI_lt ha hc hp
  have hd := dec_mI (a := a) hc hp
  have hw' : w * P.q2 + mI P.s a c p < 2 * P.q2 := by
    have := Nat.mul_le_mul_right P.q2 (show w ≤ 1 by omega); simp at this; omega
  have hk' : (k - 1) * (2 * P.q2) + (w * P.q2 + mI P.s a c p) < 2 * (P.K * P.q2) := by
    have := Nat.mul_le_mul_right (2 * P.q2) (show k - 1 + 1 ≤ P.K by omega)
    rw [Nat.succ_mul] at this
    have e : P.K * (2 * P.q2) = 2 * (P.K * P.q2) := by ring
    omega
  have hz' : z * (2 * (P.K * P.q2)) + ((k - 1) * (2 * P.q2) + (w * P.q2 + mI P.s a c p)) <
      4 * (P.K * P.q2) := by
    have := Nat.mul_le_mul_right (2 * (P.K * P.q2)) (show z ≤ 1 by omega)
    omega
  have h1 := dec_blk (j := z) hk'
  have h2 := dec_blk (j := k - 1) hw'
  have h3 := dec_blk (j := w) hl
  have ePos : P.oNA + z * (2 * (P.K * P.q2)) + (k - 1) * (2 * P.q2) + w * P.q2 + mI P.s a c p -
      P.oNA = z * (2 * (P.K * P.q2)) + ((k - 1) * (2 * P.q2) + (w * P.q2 + mI P.s a c p)) := by
    omega
  simp only [stepE]
  rw [ite_eq_right (by unfold oNA; omega), ite_eq_right (by unfold oNA; omega),
    ite_eq_left (by unfold oNA oR2 at *; omega), ePos, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2,
    show k - 1 + 1 = k by omega]
  simp only [dec3, hd.1, hd.2.1, hd.2.2]

theorem stepE_r2 (ha : a < P.s) : P.stepE j (P.oR2 + mI P.s a c p) = P.r2E j a c p := by
  have hl : mI P.s a c p < P.q2 := mI_lt ha hc hp
  have hd := dec_mI (a := a) hc hp
  simp only [stepE]
  rw [ite_eq_right (by unfold oR2; omega), ite_eq_right (by unfold oR2; omega), ite_eq_right (by unfold oR2; omega),
    ite_eq_left (by unfold oR2 oB; omega), show P.oR2 + mI P.s a c p - P.oR2 = mI P.s a c p by omega]
  simp only [dec3, hd.1, hd.2.1, hd.2.2]

theorem stepE_w {r z : ℕ} (hr : r < P.n) (hz : z < 2) :
    P.stepE j ((if z = 0 then P.oW1 else P.oW2) + mI P.s r c p) = P.wE j z r c p := by
  have hl : mI P.s r c p < P.nIn := mI_lt hr hc hp
  have hd := dec_mI (a := r) hc hp
  simp only [stepE]
  rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
  · simp only [ite_true]
    rw [ite_eq_right (by unfold oW1 oB; omega), ite_eq_right (by unfold oW1 oB; omega),
      ite_eq_right (by unfold oW1 oB oR2; omega), ite_eq_right (by unfold oW1 oB; omega),
      ite_eq_right (by unfold oW1; omega), ite_eq_left (by unfold oQ1; omega),
      show P.oW1 + mI P.s r c p - P.oW1 = mI P.s r c p by omega]
    simp only [dec3, hd.1, hd.2.1, hd.2.2]
  · simp only [show (1 : ℕ) ≠ 0 by omega, ite_false]
    rw [ite_eq_right (by unfold oW2 oQ1 oW1 oB; omega), ite_eq_right (by unfold oW2 oQ1 oW1 oB; omega),
      ite_eq_right (by unfold oW2 oQ1 oW1 oB oR2; omega), ite_eq_right (by unfold oW2 oQ1 oW1 oB; omega),
      ite_eq_right (by unfold oW2 oQ1 oW1; omega), ite_eq_right (by unfold oW2 oQ1; omega),
      ite_eq_right (by unfold oW2; omega), ite_eq_left (by unfold oQ2; omega),
      show P.oW2 + mI P.s r c p - P.oW2 = mI P.s r c p by omega]
    simp only [dec3, hd.1, hd.2.1, hd.2.2]

end StepPos

theorem stepE_b {j : ℕ} : P.stepE j P.oB = P.bE j := by
  simp only [stepE]
  rw [ite_eq_right (by unfold oB; omega), ite_eq_right (by unfold oB; omega), ite_eq_right (by unfold oB oR2; omega),
    ite_eq_right (by omega), ite_eq_left (by unfold oW1; omega)]

theorem stepE_q {j r z : ℕ} (hr : r < P.n) (hz : z < 2) :
    P.stepE j ((if z = 0 then P.oQ1 else P.oQ2) + r) = P.qE j z r := by
  simp only [stepE]
  rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
  · simp only [ite_true]
    rw [ite_eq_right (by unfold oQ1 oW1 oB; omega), ite_eq_right (by unfold oQ1 oW1 oB; omega),
      ite_eq_right (by unfold oQ1 oW1 oB oR2; omega), ite_eq_right (by unfold oQ1 oW1 oB; omega),
      ite_eq_right (by unfold oQ1 oW1; omega), ite_eq_right (by unfold oQ1; omega),
      ite_eq_left (by unfold oW2; omega), show P.oQ1 + r - P.oQ1 = r by omega]
  · simp only [show (1 : ℕ) ≠ 0 by omega, ite_false]
    rw [ite_eq_right (by unfold oQ2 oW2 oQ1 oW1 oB; omega), ite_eq_right (by unfold oQ2 oW2 oQ1 oW1 oB; omega),
      ite_eq_right (by unfold oQ2 oW2 oQ1 oW1 oB oR2; omega),
      ite_eq_right (by unfold oQ2 oW2 oQ1 oW1 oB; omega), ite_eq_right (by unfold oQ2 oW2 oQ1 oW1; omega),
      ite_eq_right (by unfold oQ2 oW2 oQ1; omega), ite_eq_right (by unfold oQ2 oW2; omega),
      ite_eq_right (by unfold oQ2; omega), ite_eq_left (by unfold oAcc; omega),
      show P.oQ2 + r - P.oQ2 = r by omega]

/-- The conditions `o < …` of the later offsets fail below them. -/
theorem stepE_late {j o : ℕ} (ho : P.oAcc ≤ o) :
    P.stepE j o = if o < P.oH then P.accE j (o - P.oAcc)
      else if o < P.oIdx then P.hE j (o - P.oH)
      else if o < P.oU then P.idxE j
      else P.uE j (o - P.oU) := by
  have h1 : P.oQ2 ≤ o := by unfold oAcc at ho; omega
  have h2 : P.oW2 ≤ o := by unfold oQ2 at h1; omega
  have h3 : P.oQ1 ≤ o := by unfold oW2 at h2; omega
  have h4 : P.oW1 ≤ o := by unfold oQ1 at h3; omega
  have h5 : P.oB ≤ o := by unfold oW1 at h4; omega
  have h6 : P.oR2 ≤ o := by unfold oB oR2 at *; omega
  simp only [stepE]
  rw [ite_eq_right (by unfold oR2 at h6; omega), ite_eq_right (by unfold oR2 at h6; omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

theorem stepE_acc {j r : ℕ} (hr : r < P.n) : P.stepE j (P.oAcc + r) = P.accE j r := by
  rw [P.stepE_late (by omega), ite_eq_left (by unfold oH; omega)]
  congr 1; omega

theorem stepE_h {j r : ℕ} (hr : r < P.n) : P.stepE j (P.oH + r) = P.hE j r := by
  rw [P.stepE_late (by unfold oH; omega), ite_eq_right (by omega), ite_eq_left (by unfold oIdx; omega)]
  congr 1; omega

theorem stepE_idx {j : ℕ} : P.stepE j P.oIdx = P.idxE j := by
  rw [P.stepE_late (by unfold oIdx oH; omega), ite_eq_right (by unfold oIdx; omega), ite_eq_right (by omega),
    ite_eq_left (by unfold oU; omega)]

theorem stepE_u {j r : ℕ} : P.stepE j (P.oU + r) = P.uE j r := by
  rw [P.stepE_late (by unfold oU oIdx oH; omega), ite_eq_right (by unfold oU oIdx oH; omega),
    ite_eq_right (by unfold oU oIdx; omega), ite_eq_right (by unfold oU; omega)]
  congr 1; omega

end Par

end SelC

end LinearQuerySynthesis
