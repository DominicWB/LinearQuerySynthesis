/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WordX
import LinearQuerySynthesis.Refined.CholFix

/-!
# The fixed-point Cholesky solve as an extended let-program

The program `prog d k f W` has `2d² + 2dk` input variables (the numerators of `G` and of the `k`
right-hand sides, scale `4^f`) and three regions of entries:

* **the factor**: for each column `j` the argument `x_j` of the pivot (an integer dot product), the
  pivot `⌊√x_j⌋`, and for each row `i` ten entries: the two parts of the numerator (zero above the
  diagonal) and two signed truncated divisions by the pivot (sign, absolute value, quotient,
  signed quotient);
* **the forward substitution**: ten entries for each `(i, c)`;
* **the back substitution**: ten entries for each `(i, c)`, rows from the bottom.

`Fv` is the table of the intended values; **`prog_fix`**: under `Good` (positive pivots and
numerators inside the word range), `Fv` satisfies every defining equation, so the program computes
it (`xletsEval_eq_self`), and its values at the factor and solution slots are the integer parts of
`fac (rqF f) (rsF f) G`, `fwd` and `bwd` (`Fv_lr`, `Fv_yr`, `Fv_xr`, …).
-/

open scoped Matrix ComplexConjugate

namespace LinearQuerySynthesis

namespace Refined

namespace CholC

open SLC XC Chol

/-! ### Layout -/

section Layout

variable (d k : ℕ)

/-- The number of entries of a column block of the factor. -/
def bc : ℕ := 2 + 10 * d

/-- The number of input variables. -/
def nIn : ℕ := 2 * (d * d) + 2 * (d * k)

/-- The number of entries. -/
def nEnt : ℕ := d * bc d + 20 * (d * k)

/-- Input variables: the numerators of `G` and `B`. -/
def grI (i j : ℕ) : ℕ := i * d + j
def giI (i j : ℕ) : ℕ := d * d + (i * d + j)
def brI (i c : ℕ) : ℕ := 2 * (d * d) + (i * k + c)
def biI (i c : ℕ) : ℕ := 2 * (d * d) + d * k + (i * k + c)

/-- The variables of the factor region: `x_j`, the pivot, and slot `s` of row `i`. -/
def xI (j : ℕ) : ℕ := nIn d k + j * bc d
def pI (j : ℕ) : ℕ := nIn d k + j * bc d + 1
def cI (i j s : ℕ) : ℕ := nIn d k + j * bc d + (2 + (10 * i + s))

/-- Slot `s` of `(i, c)` in the forward and the back substitution. -/
def yI (i c s : ℕ) : ℕ := nIn d k + d * bc d + (10 * (i * k + c) + s)
def zI (i c s : ℕ) : ℕ := nIn d k + d * bc d + 10 * (d * k) + (10 * ((d - 1 - i) * k + c) + s)

/-- The signed quotients: the entries of the factor and of the two solutions. -/
def lrV (i m : ℕ) : ℕ := cI d k i m 5
def liV (i m : ℕ) : ℕ := cI d k i m 9
def yrV (i c : ℕ) : ℕ := yI d k i c 5
def yiV (i c : ℕ) : ℕ := yI d k i c 9
def xrV (i c : ℕ) : ℕ := zI d k i c 5
def xiV (i c : ℕ) : ℕ := zI d k i c 9

end Layout

/-! ### Expressions -/

/-- The product of two variables. -/
def pp (a b : ℕ) : WExp := .mul (.var a) (.var b)

/-- `∑_{m<n} term m` as an expression. -/
def dotE (term : ℕ → WExp) : ℕ → WExp
  | 0 => .cst 0
  | n + 1 => .add (dotE term n) (term n)

theorem dotE_eval (term : ℕ → WExp) (v : ℕ → ℤ) :
    ∀ n, (dotE term n).eval v = ∑ m ∈ Finset.range n, (term m).eval v
  | 0 => rfl
  | n + 1 => by rw [dotE, WExp.eval, dotE_eval term v n, Finset.sum_range_succ]

/-- The sign factor `2s + 1 ∈ {±1}` from the sign `s ∈ {0, -1}` at variable `t`. -/
def sgnE (t : ℕ) : WExp := .add (.mul (.cst 2) (.var t)) (.cst 1)

/-- **A signed truncated division** of variable `n` by variable `p`, its four slots at
`t, …, t + 3`: the sign `⌊N / 2^{W-1}⌋`, the absolute value, the quotient and the signed quotient. -/
def sdivE (W n p t : ℕ) : ℕ → XE
  | 0 => .e (.sar (.var n) (W - 1))
  | 1 => .e (.mul (.var n) (sgnE t))
  | 2 => .div (t + 1) p
  | _ => .e (.mul (.var (t + 2)) (sgnE t))

/-- The values of the four slots of a signed division. -/
def sdivV (W : ℕ) (N P : ℤ) : ℕ → ℤ
  | 0 => N / 2 ^ (W - 1)
  | 1 => N * (2 * (N / 2 ^ (W - 1)) + 1)
  | 2 => N * (2 * (N / 2 ^ (W - 1)) + 1) / P
  | _ => N * (2 * (N / 2 ^ (W - 1)) + 1) / P * (2 * (N / 2 ^ (W - 1)) + 1)

section Program

variable (d k f W : ℕ)

/-- The argument of pivot `j`. -/
def xNE (j : ℕ) : XE :=
  .e (.sub (.var (grI d j j)) (dotE (fun m =>
    .add (pp (lrV d k j m) (lrV d k j m)) (pp (liV d k j m) (liV d k j m))) j))

/-- Slot `s` of row `i` in column `j` of the factor. -/
def rowE (i j s : ℕ) : XE :=
  if s = 0 then
    (if j < i then .e (.sub (.var (grI d i j)) (dotE (fun m =>
      .add (pp (lrV d k i m) (lrV d k j m)) (pp (liV d k i m) (liV d k j m))) j))
    else .e (.cst 0))
  else if s = 1 then
    (if j < i then .e (.sub (.var (giI d i j)) (dotE (fun m =>
      .sub (pp (liV d k i m) (lrV d k j m)) (pp (lrV d k i m) (liV d k j m))) j))
    else .e (.cst 0))
  else if s < 6 then sdivE W (cI d k i j 0) (pI d k j) (cI d k i j 2) (s - 2)
  else sdivE W (cI d k i j 1) (pI d k j) (cI d k i j 6) (s - 6)

/-- Entry `q` of column `j` of the factor. -/
def cholE (j q : ℕ) : XE :=
  if q = 0 then xNE d k j
  else if q = 1 then .sqrt (xI d k j)
  else rowE d k W ((q - 2) / 10) j ((q - 2) % 10)

/-- Slot `s` of `(i, c)` in the forward substitution. -/
def fwdE (i c s : ℕ) : XE :=
  if s = 0 then .e (.sub (.var (brI d k i c)) (dotE (fun m =>
    .sub (pp (lrV d k i m) (yrV d k m c)) (pp (liV d k i m) (yiV d k m c))) i))
  else if s = 1 then .e (.sub (.var (biI d k i c)) (dotE (fun m =>
    .add (pp (lrV d k i m) (yiV d k m c)) (pp (liV d k i m) (yrV d k m c))) i))
  else if s < 6 then sdivE W (yI d k i c 0) (pI d k i) (yI d k i c 2) (s - 2)
  else sdivE W (yI d k i c 1) (pI d k i) (yI d k i c 6) (s - 6)

/-- Slot `s` of `(i, c)` in the back substitution. -/
def bwdE (i c s : ℕ) : XE :=
  if s = 0 then .e (.sub (.mul (.var (yrV d k i c)) (.cst (2 ^ f))) (dotE (fun n =>
    .add (pp (lrV d k (i + 1 + n) i) (xrV d k (i + 1 + n) c))
      (pp (liV d k (i + 1 + n) i) (xiV d k (i + 1 + n) c))) (d - 1 - i)))
  else if s = 1 then .e (.sub (.mul (.var (yiV d k i c)) (.cst (2 ^ f))) (dotE (fun n =>
    .sub (pp (lrV d k (i + 1 + n) i) (xiV d k (i + 1 + n) c))
      (pp (liV d k (i + 1 + n) i) (xrV d k (i + 1 + n) c))) (d - 1 - i)))
  else if s < 6 then sdivE W (zI d k i c 0) (pI d k i) (zI d k i c 2) (s - 2)
  else sdivE W (zI d k i c 1) (pI d k i) (zI d k i c 6) (s - 6)

/-- The entry at relative position `p`. -/
def entryAt (p : ℕ) : XE :=
  if p < d * bc d then cholE d k W (p / bc d) (p % bc d)
  else if p < d * bc d + 10 * (d * k) then
    fwdE d k W ((p - d * bc d) / 10 / k) ((p - d * bc d) / 10 % k) ((p - d * bc d) % 10)
  else
    bwdE d k f W (d - 1 - (p - d * bc d - 10 * (d * k)) / 10 / k)
      ((p - d * bc d - 10 * (d * k)) / 10 % k) ((p - d * bc d - 10 * (d * k)) % 10)

/-- **The program of the fixed-point Cholesky solve.** -/
def prog : List XE := List.ofFn fun p : Fin (nEnt d k) => entryAt d k f W p

theorem prog_length : (prog d k f W).length = nEnt d k := by simp [prog]

theorem prog_get (p : ℕ) (hp : p < (prog d k f W).length) :
    (prog d k f W)[p] = entryAt d k f W p := by simp [prog]

end Program

/-! ### The intended values -/

section Values

variable (d k f W : ℕ) (gr gi br bi : ℕ → ℕ → ℤ)

/-- The input numerators of `G` and `B` as matrices over `Fin`. -/
def gF (g : ℕ → ℕ → ℤ) : Fin d → Fin d → ℤ := fun i j => g i j
def bF (b : ℕ → ℕ → ℤ) : Fin d → Fin k → ℤ := fun i c => b i c

/-- The input values: the numerators in the order of the input variables. -/
def inp (u : ℕ) : ℤ :=
  if u < d * d then gr (u / d) (u % d)
  else if u < 2 * (d * d) then gi ((u - d * d) / d) ((u - d * d) % d)
  else if u < 2 * (d * d) + d * k then br ((u - 2 * (d * d)) / k) ((u - 2 * (d * d)) % k)
  else bi ((u - 2 * (d * d) - d * k) / k) ((u - 2 * (d * d) - d * k) % k)

/-- The integer parts of the factor, indexed by naturals. -/
noncomputable def Lre (i j : ℕ) : ℤ :=
  if h : i < d ∧ j < d then dre f (LF f (gF d gr) (gF d gi) ⟨i, h.1⟩ ⟨j, h.2⟩) else 0
noncomputable def Lim (i j : ℕ) : ℤ :=
  if h : i < d ∧ j < d then dim f (LF f (gF d gr) (gF d gi) ⟨i, h.1⟩ ⟨j, h.2⟩) else 0

/-- The integer parts of the two solutions. -/
noncomputable def Yre (i c : ℕ) : ℤ :=
  if h : i < d ∧ c < k then
    dre f (YF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, h.1⟩ ⟨c, h.2⟩) else 0
noncomputable def Yim (i c : ℕ) : ℤ :=
  if h : i < d ∧ c < k then
    dim f (YF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, h.1⟩ ⟨c, h.2⟩) else 0
noncomputable def Xre (i c : ℕ) : ℤ :=
  if h : i < d ∧ c < k then
    dre f (XF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, h.1⟩ ⟨c, h.2⟩) else 0
noncomputable def Xim (i c : ℕ) : ℤ :=
  if h : i < d ∧ c < k then
    dim f (XF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, h.1⟩ ⟨c, h.2⟩) else 0

/-- The argument of pivot `j` and the pivot. -/
noncomputable def xNv (j : ℕ) : ℤ := if h : j < d then xN f (gF d gr) (gF d gi) ⟨j, h⟩ else 0
noncomputable def pv (j : ℕ) : ℤ := (Nat.sqrt (xNv d f gr gi j).toNat : ℤ)

/-- The numerators of the factor (zero on and above the diagonal). -/
noncomputable def nRv (i j : ℕ) : ℤ :=
  if h : i < d ∧ j < d then (if j < i then nRe f (gF d gr) (gF d gi) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)
  else 0
noncomputable def nIv (i j : ℕ) : ℤ :=
  if h : i < d ∧ j < d then (if j < i then nIm f (gF d gr) (gF d gi) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)
  else 0

/-- The numerators of the two substitutions. -/
noncomputable def yRv (i c : ℕ) : ℤ :=
  if h : i < d ∧ c < k then
    yRe f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, h.1⟩ ⟨c, h.2⟩ else 0
noncomputable def yIv (i c : ℕ) : ℤ :=
  if h : i < d ∧ c < k then
    yIm f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, h.1⟩ ⟨c, h.2⟩ else 0
noncomputable def xRv (i c : ℕ) : ℤ :=
  if h : i < d ∧ c < k then
    xRe f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, h.1⟩ ⟨c, h.2⟩ else 0
noncomputable def xIv (i c : ℕ) : ℤ :=
  if h : i < d ∧ c < k then
    xIm f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, h.1⟩ ⟨c, h.2⟩ else 0

/-- The values of the factor region. -/
noncomputable def rowV (i j s : ℕ) : ℤ :=
  if s = 0 then nRv d f gr gi i j
  else if s = 1 then nIv d f gr gi i j
  else if s < 6 then sdivV W (nRv d f gr gi i j) (pv d f gr gi j) (s - 2)
  else sdivV W (nIv d f gr gi i j) (pv d f gr gi j) (s - 6)

noncomputable def cholV (j q : ℕ) : ℤ :=
  if q = 0 then xNv d f gr gi j
  else if q = 1 then pv d f gr gi j
  else rowV d f W gr gi ((q - 2) / 10) j ((q - 2) % 10)

/-- The values of the two substitutions. -/
noncomputable def fwdV (i c s : ℕ) : ℤ :=
  if s = 0 then yRv d k f gr gi br bi i c
  else if s = 1 then yIv d k f gr gi br bi i c
  else if s < 6 then sdivV W (yRv d k f gr gi br bi i c) (pv d f gr gi i) (s - 2)
  else sdivV W (yIv d k f gr gi br bi i c) (pv d f gr gi i) (s - 6)

noncomputable def bwdV (i c s : ℕ) : ℤ :=
  if s = 0 then xRv d k f gr gi br bi i c
  else if s = 1 then xIv d k f gr gi br bi i c
  else if s < 6 then sdivV W (xRv d k f gr gi br bi i c) (pv d f gr gi i) (s - 2)
  else sdivV W (xIv d k f gr gi br bi i c) (pv d f gr gi i) (s - 6)

/-- The value at relative position `p`. -/
noncomputable def valAt (p : ℕ) : ℤ :=
  if p < d * bc d then cholV d f W gr gi (p / bc d) (p % bc d)
  else if p < d * bc d + 10 * (d * k) then
    fwdV d k f W gr gi br bi ((p - d * bc d) / 10 / k) ((p - d * bc d) / 10 % k)
      ((p - d * bc d) % 10)
  else
    bwdV d k f W gr gi br bi (d - 1 - (p - d * bc d - 10 * (d * k)) / 10 / k)
      ((p - d * bc d - 10 * (d * k)) / 10 % k) ((p - d * bc d - 10 * (d * k)) % 10)

/-- **The table of intended values.** -/
noncomputable def Fv (u : ℕ) : ℤ :=
  if u < nIn d k then inp d k gr gi br bi u else valAt d k f W gr gi br bi (u - nIn d k)

end Values

/-! ### Decoding -/

theorem div_mod_block {B q j : ℕ} (hq : q < B) : (j * B + q) / B = j ∧ (j * B + q) % B = q := by
  have hB : 0 < B := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hq, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

theorem lt_block {B q j n : ℕ} (hj : j < n) (hq : q < B) : j * B + q < n * B :=
  calc j * B + q < j * B + B := by omega
    _ = (j + 1) * B := by ring
    _ ≤ n * B := Nat.mul_le_mul_right _ hj

theorem div_mod_ten {i s : ℕ} (hs : s < 10) : (10 * i + s) / 10 = i ∧ (10 * i + s) % 10 = s := by
  rw [Nat.mul_comm]; exact div_mod_block hs

section Decode

variable {d k f W : ℕ} {gr gi br bi : ℕ → ℕ → ℤ}

theorem Fv_rel (p : ℕ) :
    Fv d k f W gr gi br bi (nIn d k + p) = valAt d k f W gr gi br bi p := by
  rw [Fv, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem Fv_gr {i j : ℕ} (hi : i < d) (hj : j < d) :
    Fv d k f W gr gi br bi (grI d i j) = gr i j := by
  have h1 : i * d + j < d * d := lt_block hi hj
  rw [Fv, ite_eq_left (by unfold nIn grI; omega), inp, grI, ite_eq_left h1,
    (div_mod_block hj).1, (div_mod_block hj).2]

theorem Fv_gi {i j : ℕ} (hi : i < d) (hj : j < d) :
    Fv d k f W gr gi br bi (giI d i j) = gi i j := by
  have h1 : i * d + j < d * d := lt_block hi hj
  rw [Fv, ite_eq_left (by unfold nIn giI; omega), inp, giI, ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left, (div_mod_block hj).1, (div_mod_block hj).2]

theorem Fv_br {i c : ℕ} (hi : i < d) (hc : c < k) :
    Fv d k f W gr gi br bi (brI d k i c) = br i c := by
  have h1 : i * k + c < d * k := lt_block hi hc
  rw [Fv, ite_eq_left (by unfold nIn brI; omega), inp, brI, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
    (div_mod_block hc).1, (div_mod_block hc).2]

theorem Fv_bi {i c : ℕ} (hi : i < d) (hc : c < k) :
    Fv d k f W gr gi br bi (biI d k i c) = bi i c := by
  have h1 : i * k + c < d * k := lt_block hi hc
  rw [Fv, ite_eq_left (by unfold nIn biI; omega), inp, biI, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega),
    show 2 * (d * d) + d * k + (i * k + c) - 2 * (d * d) - d * k = i * k + c by omega,
    (div_mod_block hc).1, (div_mod_block hc).2]

theorem Fv_x {j : ℕ} (hj : j < d) : Fv d k f W gr gi br bi (xI d k j) = xNv d f gr gi j := by
  have hb : 0 < bc d := by unfold bc; omega
  have h1 : j * bc d + 0 < d * bc d := lt_block hj hb
  rw [xI, Fv_rel, valAt, ite_eq_left (by simpa using h1)]
  have := div_mod_block (j := j) hb
  rw [add_zero] at this
  rw [this.1, this.2, cholV, ite_eq_left rfl]

theorem Fv_p {j : ℕ} (hj : j < d) : Fv d k f W gr gi br bi (pI d k j) = pv d f gr gi j := by
  have hb : 1 < bc d := by unfold bc; omega
  have h1 : j * bc d + 1 < d * bc d := lt_block hj hb
  rw [pI, Nat.add_assoc, Fv_rel, valAt, ite_eq_left h1, (div_mod_block hb).1,
    (div_mod_block hb).2, cholV, ite_eq_right (by omega), ite_eq_left rfl]

theorem Fv_c {i j s : ℕ} (hi : i < d) (hj : j < d) (hs : s < 10) :
    Fv d k f W gr gi br bi (cI d k i j s) = rowV d f W gr gi i j s := by
  have hq : 2 + (10 * i + s) < bc d := by unfold bc; omega
  have h1 : j * bc d + (2 + (10 * i + s)) < d * bc d := lt_block hj hq
  rw [cI, Nat.add_assoc, Fv_rel, valAt, ite_eq_left h1, (div_mod_block hq).1,
    (div_mod_block hq).2, cholV, ite_eq_right (by omega), ite_eq_right (by omega),
    Nat.add_sub_cancel_left, (div_mod_ten hs).1, (div_mod_ten hs).2]

theorem Fv_y {i c s : ℕ} (hi : i < d) (hc : c < k) (hs : s < 10) :
    Fv d k f W gr gi br bi (yI d k i c s) = fwdV d k f W gr gi br bi i c s := by
  have h1 : i * k + c < d * k := lt_block hi hc
  have h2 : 10 * (i * k + c) + s < 10 * (d * k) := by omega
  rw [yI, Nat.add_assoc, Fv_rel, valAt, ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left, (div_mod_ten hs).1, (div_mod_ten hs).2, (div_mod_block hc).1,
    (div_mod_block hc).2]

theorem Fv_z {i c s : ℕ} (hi : i < d) (hc : c < k) (hs : s < 10) :
    Fv d k f W gr gi br bi (zI d k i c s) = bwdV d k f W gr gi br bi i c s := by
  have h1 : (d - 1 - i) * k + c < d * k := lt_block (by omega) hc
  have h2 : 10 * ((d - 1 - i) * k + c) + s < 10 * (d * k) := by omega
  rw [zI, Nat.add_assoc, Nat.add_assoc, Fv_rel, valAt, ite_eq_right (by omega),
    ite_eq_right (by omega),
    show d * bc d + (10 * (d * k) + (10 * ((d - 1 - i) * k + c) + s)) - d * bc d - 10 * (d * k) =
      10 * ((d - 1 - i) * k + c) + s by omega,
    (div_mod_ten hs).1, (div_mod_ten hs).2, (div_mod_block hc).1, (div_mod_block hc).2,
    show d - 1 - (d - 1 - i) = i by omega]

end Decode

/-! ### Signed division -/

theorem sign_div {W : ℕ} {N : ℤ} (hN : |N| < 2 ^ (W - 1)) :
    N / 2 ^ (W - 1) = if 0 ≤ N then 0 else -1 := by
  have hp : (0 : ℤ) < 2 ^ (W - 1) := by positivity
  rw [abs_lt] at hN
  split_ifs with h
  · exact Int.ediv_eq_zero_of_lt h hN.2
  · have := (Int.ediv_emod_unique (a := N) (r := N + 2 ^ (W - 1)) (q := -1) hp).2
      ⟨by ring, by linarith, by linarith [not_le.1 h]⟩
    exact this.1

theorem sdivV_one {W : ℕ} {N P : ℤ} (hN : |N| < 2 ^ (W - 1)) : sdivV W N P 1 = |N| := by
  simp only [sdivV]
  rw [sign_div hN]
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (not_le.1 h)]; ring

theorem sdivV_three {W : ℕ} {N P : ℤ} (hN : |N| < 2 ^ (W - 1)) : sdivV W N P 3 = tq N P := by
  simp only [sdivV, tq]
  rw [sign_div hN]
  split_ifs with h
  · ring_nf
  · ring_nf

theorem sdivE_eval {W n p t : ℕ} {v : ℕ → ℤ} {N P : ℤ} (hn : v n = N) (hp : v p = P)
    (ht : ∀ r < 3, v (t + r) = sdivV W N P r) {r : ℕ} (hr : r < 4) :
    (sdivE W n p t r).eval v = sdivV W N P r := by
  have h0 := ht 0 (by norm_num)
  have h1 := ht 1 (by norm_num)
  have h2 := ht 2 (by norm_num)
  rw [add_zero] at h0
  match r, hr with
  | 0, _ => simp only [sdivE, XE.eval, WExp.eval, sdivV, hn]
  | 1, _ => simp only [sdivE, XE.eval, WExp.eval, sgnE, sdivV, hn, h0]
  | 2, _ => simp only [sdivE, XE.eval, h1, hp, sdivV]
  | 3, _ => simp only [sdivE, XE.eval, WExp.eval, sgnE, h2, h0, sdivV]

/-! ### Sums over `Fin` as sums over ranges -/

theorem sum_fin_lt {d : ℕ} (j : Fin d) (g : Fin d → ℤ) (g' : ℕ → ℤ)
    (hg : ∀ (m : ℕ) (hm : m < (j : ℕ)), g ⟨m, lt_trans hm j.2⟩ = g' m) :
    ∑ m : Fin d, (if m < j then g m else 0) = ∑ m ∈ Finset.range j, g' m := by
  have h1 : ∑ m : Fin d, (if m < j then g m else 0) =
      ∑ m : Fin d, (fun n : ℕ => if n < (j : ℕ) then g' n else 0) (m : ℕ) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.lt_def]
    split_ifs with h
    · exact hg m h
    · rfl
  rw [h1, Fin.sum_univ_eq_sum_range (fun n => if n < (j : ℕ) then g' n else 0) d,
    ← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  have := j.2
  omega

theorem sum_fin_gt {d : ℕ} (i : Fin d) (g : Fin d → ℤ) (g' : ℕ → ℤ)
    (hg : ∀ (m : ℕ) (_h1 : (i : ℕ) < m) (h2 : m < d), g ⟨m, h2⟩ = g' m) :
    ∑ m : Fin d, (if i < m then g m else 0) = ∑ n ∈ Finset.range (d - 1 - i), g' (i + 1 + n) := by
  have h1 : ∑ m : Fin d, (if i < m then g m else 0) =
      ∑ m : Fin d, (fun n : ℕ => if (i : ℕ) < n ∧ n < d then g' n else 0) (m : ℕ) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only
    by_cases h : i < m
    · have h' : (i : ℕ) < m ∧ (m : ℕ) < d := ⟨h, m.2⟩
      rw [ite_eq_left h, ite_eq_left h']; exact hg m h m.2
    · have h' : ¬ ((i : ℕ) < m ∧ (m : ℕ) < d) := fun hh => h hh.1
      rw [ite_eq_right h, ite_eq_right h']
  rw [h1, Fin.sum_univ_eq_sum_range (fun n => if (i : ℕ) < n ∧ n < d then g' n else 0) d,
    ← Finset.sum_filter]
  have hf : (Finset.range d).filter (fun n => (i : ℕ) < n ∧ n < d) = Finset.Ico ((i : ℕ) + 1) d := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hf, Finset.sum_Ico_eq_sum_range, show d - ((i : ℕ) + 1) = d - 1 - i by omega]

/-! ### The defining equations -/

/-- **The numerical hypotheses of the fixed point**: positive pivots, and the numerators of the
divisions inside the word range. -/
structure Good (d k f W : ℕ) (gr gi br bi : ℕ → ℕ → ℤ) : Prop where
  piv : ∀ j < d, 1 ≤ pv d f gr gi j
  nR : ∀ i j, |nRv d f gr gi i j| < 2 ^ (W - 1)
  nI : ∀ i j, |nIv d f gr gi i j| < 2 ^ (W - 1)
  yR : ∀ i c, |yRv d k f gr gi br bi i c| < 2 ^ (W - 1)
  yI : ∀ i c, |yIv d k f gr gi br bi i c| < 2 ^ (W - 1)
  xR : ∀ i c, |xRv d k f gr gi br bi i c| < 2 ^ (W - 1)
  xI : ∀ i c, |xIv d k f gr gi br bi i c| < 2 ^ (W - 1)

section Fix

variable {d k f W : ℕ} {gr gi br bi : ℕ → ℕ → ℤ}

theorem pv_eq {j : ℕ} (hj : j < d) :
    pv d f gr gi j = dre f (LF f (gF d gr) (gF d gi) ⟨j, hj⟩ ⟨j, hj⟩) := by
  rw [(pivot_int f (gF d gr) (gF d gi) ⟨j, hj⟩).1, pv, xNv, dite_eq_left hj]

theorem rowV_five (i j : ℕ) :
    rowV d f W gr gi i j 5 = sdivV W (nRv d f gr gi i j) (pv d f gr gi j) 3 := by simp [rowV]

theorem rowV_nine (i j : ℕ) :
    rowV d f W gr gi i j 9 = sdivV W (nIv d f gr gi i j) (pv d f gr gi j) 3 := by simp [rowV]

/-- **The factor slots hold the integer parts of the factor.** -/
theorem Fv_lr (G : Good d k f W gr gi br bi) {i m : ℕ} (hmi : m < i) (hi : i < d) :
    Fv d k f W gr gi br bi (lrV d k i m) =
      dre f (LF f (gF d gr) (gF d gi) ⟨i, hi⟩ ⟨m, lt_trans hmi hi⟩) ∧
    Fv d k f W gr gi br bi (liV d k i m) =
      dim f (LF f (gF d gr) (gF d gi) ⟨i, hi⟩ ⟨m, lt_trans hmi hi⟩) := by
  have hm : m < d := lt_trans hmi hi
  have hp := G.piv m hm
  rw [pv_eq hm] at hp
  obtain ⟨b1, b2⟩ := below_int f (gF d gr) (gF d gi) (i := ⟨i, hi⟩) (j := ⟨m, hm⟩) hmi (by omega)
  constructor
  · rw [lrV, Fv_c hi hm (by norm_num), rowV_five, sdivV_three (G.nR i m), b1, pv_eq hm, nRv,
      dite_eq_left ⟨hi, hm⟩, ite_eq_left hmi]
  · rw [liV, Fv_c hi hm (by norm_num), rowV_nine, sdivV_three (G.nI i m), b2, pv_eq hm, nIv,
      dite_eq_left ⟨hi, hm⟩, ite_eq_left hmi]

/-- **The forward slots hold the integer parts of the forward substitution.** -/
theorem Fv_yr (G : Good d k f W gr gi br bi) {i c : ℕ} (hi : i < d) (hc : c < k) :
    Fv d k f W gr gi br bi (yrV d k i c) =
      dre f (YF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩) ∧
    Fv d k f W gr gi br bi (yiV d k i c) =
      dim f (YF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩) := by
  have hp := G.piv i hi
  rw [pv_eq hi] at hp
  obtain ⟨b1, b2⟩ := fwd_int f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩
    (by omega)
  constructor
  · rw [yrV, Fv_y hi hc (by norm_num), fwdV, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_left (by norm_num), show (5 : ℕ) - 2 = 3 by norm_num, sdivV_three (G.yR i c), b1,
      pv_eq hi, yRv, dite_eq_left ⟨hi, hc⟩]
  · rw [yiV, Fv_y hi hc (by norm_num), fwdV, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), show (9 : ℕ) - 6 = 3 by norm_num, sdivV_three (G.yI i c), b2,
      pv_eq hi, yIv, dite_eq_left ⟨hi, hc⟩]

/-- **The back slots hold the integer parts of the back substitution.** -/
theorem Fv_xr (G : Good d k f W gr gi br bi) {i c : ℕ} (hi : i < d) (hc : c < k) :
    Fv d k f W gr gi br bi (xrV d k i c) =
      dre f (XF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩) ∧
    Fv d k f W gr gi br bi (xiV d k i c) =
      dim f (XF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩) := by
  have hp := G.piv i hi
  rw [pv_eq hi] at hp
  obtain ⟨b1, b2⟩ := bwd_int f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩
    (by omega)
  constructor
  · rw [xrV, Fv_z hi hc (by norm_num), bwdV, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_left (by norm_num), show (5 : ℕ) - 2 = 3 by norm_num, sdivV_three (G.xR i c), b1,
      pv_eq hi, xRv, dite_eq_left ⟨hi, hc⟩]
  · rw [xiV, Fv_z hi hc (by norm_num), bwdV, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), show (9 : ℕ) - 6 = 3 by norm_num, sdivV_three (G.xI i c), b2,
      pv_eq hi, xIv, dite_eq_left ⟨hi, hc⟩]

end Fix

section FixMain

variable {d k f W : ℕ} {gr gi br bi : ℕ → ℕ → ℤ}

theorem fix_row (G : Good d k f W gr gi br bi) {i j s : ℕ} (hi : i < d) (hj : j < d)
    (hs : s < 10) :
    rowV d f W gr gi i j s = (rowE d k W i j s).eval (Fv d k f W gr gi br bi) := by
  unfold rowV rowE
  by_cases hs0 : s = 0
  · rw [ite_eq_left hs0, ite_eq_left hs0]
    by_cases hji : j < i
    · rw [ite_eq_left hji]
      simp only [XE.eval, WExp.eval, dotE_eval]
      rw [Fv_gr hi hj, nRv, dite_eq_left ⟨hi, hj⟩, ite_eq_left hji, nRe]
      congr 1
      apply sum_fin_lt
      intro m hm
      obtain ⟨a1, a2⟩ := Fv_lr G (show m < i by simp at hm; omega) hi
      obtain ⟨b1, b2⟩ := Fv_lr G hm hj
      simp only [pp, WExp.eval]
      rw [a1, a2, b1, b2]
    · rw [ite_eq_right hji]
      simp only [XE.eval, WExp.eval]
      rw [nRv, dite_eq_left ⟨hi, hj⟩, ite_eq_right hji]
  · rw [ite_eq_right hs0, ite_eq_right hs0]
    by_cases hs1 : s = 1
    · rw [ite_eq_left hs1, ite_eq_left hs1]
      by_cases hji : j < i
      · rw [ite_eq_left hji]
        simp only [XE.eval, WExp.eval, dotE_eval]
        rw [Fv_gi hi hj, nIv, dite_eq_left ⟨hi, hj⟩, ite_eq_left hji, nIm]
        congr 1
        apply sum_fin_lt
        intro m hm
        obtain ⟨a1, a2⟩ := Fv_lr G (show m < i by simp at hm; omega) hi
        obtain ⟨b1, b2⟩ := Fv_lr G hm hj
        simp only [pp, WExp.eval]
        rw [a1, a2, b1, b2]
      · rw [ite_eq_right hji]
        simp only [XE.eval, WExp.eval]
        rw [nIv, dite_eq_left ⟨hi, hj⟩, ite_eq_right hji]
    · rw [ite_eq_right hs1, ite_eq_right hs1]
      by_cases hs6 : s < 6
      · rw [ite_eq_left hs6, ite_eq_left hs6]
        symm
        refine sdivE_eval (N := nRv d f gr gi i j) (P := pv d f gr gi j) ?_ (Fv_p hj) ?_ (by omega)
        · rw [Fv_c hi hj (by norm_num)]; simp [rowV]
        · intro r hr
          rw [show cI d k i j 2 + r = cI d k i j (2 + r) by simp only [cI]; omega,
            Fv_c hi hj (by omega), rowV, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), show 2 + r - 2 = r by omega]
      · rw [ite_eq_right hs6, ite_eq_right hs6]
        symm
        refine sdivE_eval (N := nIv d f gr gi i j) (P := pv d f gr gi j) ?_ (Fv_p hj) ?_ (by omega)
        · rw [Fv_c hi hj (by norm_num)]; simp [rowV]
        · intro r hr
          rw [show cI d k i j 6 + r = cI d k i j (6 + r) by simp only [cI]; omega,
            Fv_c hi hj (by omega), rowV, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), show 6 + r - 6 = r by omega]

theorem fix_chol (G : Good d k f W gr gi br bi) {j q : ℕ} (hj : j < d) (hq : q < bc d) :
    cholV d f W gr gi j q = (cholE d k W j q).eval (Fv d k f W gr gi br bi) := by
  unfold cholV cholE
  by_cases hq0 : q = 0
  · rw [ite_eq_left hq0, ite_eq_left hq0]
    simp only [xNE, XE.eval, WExp.eval, dotE_eval]
    rw [Fv_gr hj hj, xNv, dite_eq_left hj, xN]
    congr 1
    apply sum_fin_lt
    intro m hm
    obtain ⟨b1, b2⟩ := Fv_lr G hm hj
    simp only [pp, WExp.eval]
    rw [b1, b2]; ring
  · rw [ite_eq_right hq0, ite_eq_right hq0]
    by_cases hq1 : q = 1
    · rw [ite_eq_left hq1, ite_eq_left hq1]
      simp only [XE.eval]
      rw [Fv_x hj, pv]
    · rw [ite_eq_right hq1, ite_eq_right hq1]
      exact fix_row G (by unfold bc at hq; omega) hj (Nat.mod_lt _ (by norm_num))

theorem fix_fwd (G : Good d k f W gr gi br bi) {i c s : ℕ} (hi : i < d) (hc : c < k)
    (hs : s < 10) :
    fwdV d k f W gr gi br bi i c s = (fwdE d k W i c s).eval (Fv d k f W gr gi br bi) := by
  unfold fwdV fwdE
  by_cases hs0 : s = 0
  · rw [ite_eq_left hs0, ite_eq_left hs0]
    simp only [XE.eval, WExp.eval, dotE_eval]
    rw [Fv_br hi hc, yRv, dite_eq_left ⟨hi, hc⟩, yRe]
    congr 1
    apply sum_fin_lt
    intro m hm
    obtain ⟨a1, a2⟩ := Fv_lr G hm hi
    obtain ⟨b1, b2⟩ := Fv_yr G (lt_trans hm hi) hc
    simp only [pp, WExp.eval]
    rw [a1, a2, b1, b2]
  · rw [ite_eq_right hs0, ite_eq_right hs0]
    by_cases hs1 : s = 1
    · rw [ite_eq_left hs1, ite_eq_left hs1]
      simp only [XE.eval, WExp.eval, dotE_eval]
      rw [Fv_bi hi hc, yIv, dite_eq_left ⟨hi, hc⟩, yIm]
      congr 1
      apply sum_fin_lt
      intro m hm
      obtain ⟨a1, a2⟩ := Fv_lr G hm hi
      obtain ⟨b1, b2⟩ := Fv_yr G (lt_trans hm hi) hc
      simp only [pp, WExp.eval]
      rw [a1, a2, b1, b2]
    · rw [ite_eq_right hs1, ite_eq_right hs1]
      by_cases hs6 : s < 6
      · rw [ite_eq_left hs6, ite_eq_left hs6]
        symm
        refine sdivE_eval (N := yRv d k f gr gi br bi i c) (P := pv d f gr gi i) ?_ (Fv_p hi) ?_
          (by omega)
        · rw [Fv_y hi hc (by norm_num)]; simp [fwdV]
        · intro r hr
          rw [show yI d k i c 2 + r = yI d k i c (2 + r) by simp only [yI]; omega,
            Fv_y hi hc (by omega), fwdV, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), show 2 + r - 2 = r by omega]
      · rw [ite_eq_right hs6, ite_eq_right hs6]
        symm
        refine sdivE_eval (N := yIv d k f gr gi br bi i c) (P := pv d f gr gi i) ?_ (Fv_p hi) ?_
          (by omega)
        · rw [Fv_y hi hc (by norm_num)]; simp [fwdV]
        · intro r hr
          rw [show yI d k i c 6 + r = yI d k i c (6 + r) by simp only [yI]; omega,
            Fv_y hi hc (by omega), fwdV, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), show 6 + r - 6 = r by omega]

theorem fix_bwd (G : Good d k f W gr gi br bi) {i c s : ℕ} (hi : i < d) (hc : c < k)
    (hs : s < 10) :
    bwdV d k f W gr gi br bi i c s = (bwdE d k f W i c s).eval (Fv d k f W gr gi br bi) := by
  unfold bwdV bwdE
  by_cases hs0 : s = 0
  · rw [ite_eq_left hs0, ite_eq_left hs0]
    simp only [XE.eval, WExp.eval, dotE_eval]
    rw [(Fv_yr G hi hc).1, xRv, dite_eq_left ⟨hi, hc⟩, xRe, mul_comm _ ((2 : ℤ) ^ f)]
    congr 1
    refine sum_fin_gt ⟨i, hi⟩ _ (fun m => Fv d k f W gr gi br bi (lrV d k m i) *
      Fv d k f W gr gi br bi (xrV d k m c) + Fv d k f W gr gi br bi (liV d k m i) *
      Fv d k f W gr gi br bi (xiV d k m c)) ?_
    intro m h1 h2
    obtain ⟨a1, a2⟩ := Fv_lr G h1 h2
    obtain ⟨b1, b2⟩ := Fv_xr G h2 hc
    rw [a1, a2, b1, b2]
  · rw [ite_eq_right hs0, ite_eq_right hs0]
    by_cases hs1 : s = 1
    · rw [ite_eq_left hs1, ite_eq_left hs1]
      simp only [XE.eval, WExp.eval, dotE_eval]
      rw [(Fv_yr G hi hc).2, xIv, dite_eq_left ⟨hi, hc⟩, xIm, mul_comm _ ((2 : ℤ) ^ f)]
      congr 1
      refine sum_fin_gt ⟨i, hi⟩ _ (fun m => Fv d k f W gr gi br bi (lrV d k m i) *
        Fv d k f W gr gi br bi (xiV d k m c) - Fv d k f W gr gi br bi (liV d k m i) *
        Fv d k f W gr gi br bi (xrV d k m c)) ?_
      intro m h1 h2
      obtain ⟨a1, a2⟩ := Fv_lr G h1 h2
      obtain ⟨b1, b2⟩ := Fv_xr G h2 hc
      rw [a1, a2, b1, b2]
    · rw [ite_eq_right hs1, ite_eq_right hs1]
      by_cases hs6 : s < 6
      · rw [ite_eq_left hs6, ite_eq_left hs6]
        symm
        refine sdivE_eval (N := xRv d k f gr gi br bi i c) (P := pv d f gr gi i) ?_ (Fv_p hi) ?_
          (by omega)
        · rw [Fv_z hi hc (by norm_num)]; simp [bwdV]
        · intro r hr
          rw [show zI d k i c 2 + r = zI d k i c (2 + r) by simp only [zI]; omega,
            Fv_z hi hc (by omega), bwdV, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), show 2 + r - 2 = r by omega]
      · rw [ite_eq_right hs6, ite_eq_right hs6]
        symm
        refine sdivE_eval (N := xIv d k f gr gi br bi i c) (P := pv d f gr gi i) ?_ (Fv_p hi) ?_
          (by omega)
        · rw [Fv_z hi hc (by norm_num)]; simp [bwdV]
        · intro r hr
          rw [show zI d k i c 6 + r = zI d k i c (6 + r) by simp only [zI]; omega,
            Fv_z hi hc (by omega), bwdV, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), show 6 + r - 6 = r by omega]

/-- **The defining equations hold for the intended values.** -/
theorem prog_fix (G : Good d k f W gr gi br bi) :
    XIsFix (prog d k f W) (Fv d k f W gr gi br bi) (nIn d k) := by
  intro p hp
  have hp' : p < nEnt d k := by rwa [prog_length] at hp
  rw [prog_get, Fv_rel]
  unfold valAt entryAt
  by_cases h1 : p < d * bc d
  · rw [ite_eq_left h1, ite_eq_left h1]
    have hb : 0 < bc d := by unfold bc; omega
    exact fix_chol G (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h1)) (Nat.mod_lt _ hb)
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : p < d * bc d + 10 * (d * k)
    · rw [ite_eq_left h2, ite_eq_left h2]
      have hq : p - d * bc d < 10 * (d * k) := by omega
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h] at hq; simp at hq
        · exact h
      have hq10 : (p - d * bc d) / 10 < k * d := by
        have := Nat.div_lt_of_lt_mul hq; rwa [mul_comm d k] at this
      exact fix_fwd G (Nat.div_lt_of_lt_mul hq10) (Nat.mod_lt _ hk) (Nat.mod_lt _ (by norm_num))
    · rw [ite_eq_right h2, ite_eq_right h2]
      have hq : p - d * bc d - 10 * (d * k) < 10 * (d * k) := by unfold nEnt at hp'; omega
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h] at hq; simp at hq
        · exact h
      have hq10 : (p - d * bc d - 10 * (d * k)) / 10 < k * d :=
        lt_of_lt_of_eq (Nat.div_lt_of_lt_mul hq) (mul_comm d k)
      have ht := Nat.div_lt_of_lt_mul hq10
      have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) ht
      exact fix_bwd G (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hd one_pos)) (Nat.mod_lt _ hk)
        (Nat.mod_lt _ (by norm_num))

end FixMain

end CholC

end Refined

end LinearQuerySynthesis
