/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.LargeFractionDefs` (`nIn`, `yrI`, `yiI`, `oR0`, `r0rI`, `r0iI`, ...). -/
import LinearQuerySynthesis.Consistency.LargeFractionRows
import LinearQuerySynthesis.Consistency.ScanGates

/-! ## Appendix H.2: the gate count of the larger-fraction scan, definitions -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Refined

namespace LFC

open SLC XC Exec Exec.OnePass Exec.LargeFraction

/-! ### The layout

The input words are the numerators (scale `2^c`) of the first `m` rows of the copy: real parts at
`yrI`, imaginary parts at `yiI`. Then: the initial `15 R₀ = 128 I` (scale `2^b`), the initial
`G₀ = I` (scale `2^{2c}`), the `m` steps of `SS s` slots, and three counts per row. -/

section Layout

/-- The number of input words, `2 m s`. -/
def nIn (m s : ℕ) : ℕ := 2 * (m * s)
/-- Input word: real numerator of entry `(u, j)` of the copy. -/
def yrI (s u j : ℕ) : ℕ := u * s + j
/-- Input word: imaginary numerator of entry `(u, j)` of the copy. -/
def yiI (m s u j : ℕ) : ℕ := m * s + (u * s + j)

def oR0 (m s : ℕ) : ℕ := nIn m s
def r0rI (m s a j : ℕ) : ℕ := oR0 m s + (a * s + j)
def r0iI (m s a j : ℕ) : ℕ := oR0 m s + s * s + (a * s + j)
def oG0 (m s : ℕ) : ℕ := oR0 m s + 2 * (s * s)
def g0rI (m s a j : ℕ) : ℕ := oG0 m s + (a * s + j)
def g0iI (m s a j : ℕ) : ℕ := oG0 m s + s * s + (a * s + j)

/-- **The size of one step**: `R r†`, `r R` (`4s`), `l`, `q`, `G_{j+1}` (`2s²`), `G_{j+1} R r†`
(`2s`), `t`, the two tests, the acceptance bit, `σ̂`, `D`, `15 D`, and eight slots per pair. -/
def SS (s : ℕ) : ℕ := 6 * s + 9 + 10 * (s * s)

/-- Offset of the scalar block of a step (`t`, `x₁`, `x₂`, `acc`, `σ̂`, `D`, `15D`). -/
def oT (s : ℕ) : ℕ := 6 * s + 2 + 2 * (s * s)
/-- Offset of the pair block of a step. -/
def oP (s : ℕ) : ℕ := 6 * s + 9 + 2 * (s * s)

def oS (m s : ℕ) : ℕ := oG0 m s + 2 * (s * s)
def stB (m s u : ℕ) : ℕ := oS m s + u * SS s

def vI (m s u a : ℕ) : ℕ := stB m s u + a
def wI (m s u a : ℕ) : ℕ := stB m s u + s + a
def prI (m s u a : ℕ) : ℕ := stB m s u + 2 * s + a
def piI (m s u a : ℕ) : ℕ := stB m s u + 3 * s + a
def lI (m s u : ℕ) : ℕ := stB m s u + 4 * s
def qI (m s u : ℕ) : ℕ := stB m s u + 4 * s + 1
/-- `G_{u+1}` (after the row `u`): real part `t = 0`, imaginary part `t = 1`. -/
def gI (m s u a j t : ℕ) : ℕ := stB m s u + 4 * s + 2 + (2 * (a * s + j) + t)
def zrI (m s u a : ℕ) : ℕ := stB m s u + 4 * s + 2 + 2 * (s * s) + a
def ziI (m s u a : ℕ) : ℕ := stB m s u + 5 * s + 2 + 2 * (s * s) + a
def tI (m s u : ℕ) : ℕ := stB m s u + oT s
def x1I (m s u : ℕ) : ℕ := stB m s u + oT s + 1
def x2I (m s u : ℕ) : ℕ := stB m s u + oT s + 2
def accI (m s u : ℕ) : ℕ := stB m s u + oT s + 3
def sgI (m s u : ℕ) : ℕ := stB m s u + oT s + 4
def dI (m s u : ℕ) : ℕ := stB m s u + oT s + 5
def fI (m s u : ℕ) : ℕ := stB m s u + oT s + 6
def pairI (m s u a j t : ℕ) : ℕ := stB m s u + oP s + (8 * (a * s + j) + t)

/-- The numerators of `15 R` read by step `u`. -/
def rrI (m s u a j : ℕ) : ℕ := if u = 0 then r0rI m s a j else pairI m s (u - 1) a j 6
def riI (m s u a j : ℕ) : ℕ := if u = 0 then r0iI m s a j else pairI m s (u - 1) a j 7
/-- The numerators of `G_u` read by step `u`. -/
def grI (m s u a j : ℕ) : ℕ := if u = 0 then g0rI m s a j else gI m s (u - 1) a j 0
def giI (m s u a j : ℕ) : ℕ := if u = 0 then g0iI m s a j else gI m s (u - 1) a j 1

/-- The counts: accepted rows before `u`, `[C_u < s]`, and the selection bit of row `u`. -/
def oC (m s : ℕ) : ℕ := oS m s + m * SS s
def cI (m s u : ℕ) : ℕ := oC m s + 3 * u
def ltI (m s u : ℕ) : ℕ := oC m s + 3 * u + 1
def selI (m s u : ℕ) : ℕ := oC m s + 3 * u + 2

end Layout

/-! ### The entries -/

section Entries

variable (m s c b W B : ℕ)

/-- `15 R₀ = 128 I` at scale `2^b` (the exact start `R₀ = (128/15) I`). -/
def r0Ent (p : ℕ) : XE :=
  if p < s * s then (if p / s = p % s then .e (.cst (128 * 2 ^ b)) else .e (.cst 0)) else .e (.cst 0)

/-- `G₀ = I` at scale `2^{2c}`. -/
def g0Ent (p : ℕ) : XE :=
  if p < s * s then (if p / s = p % s then .e (.cst (2 ^ (2 * c))) else .e (.cst 0)) else .e (.cst 0)

/-- `G_{u+1} = G_u - x x†` at `(a, j)`: real part `t = 0`, imaginary part `t = 1`
("form `G_{j+1} = G_j - x x†`", before Eq. (H.13)). -/
def gEnt (u a j t : ℕ) : XE :=
  if t = 0 then
    .e (.sub (.var (grI m s u a j)) (.add (.mul (.var (yrI s u a)) (.var (yrI s u j)))
      (.mul (.var (yiI m s u a)) (.var (yiI m s u j)))))
  else
    .e (.sub (.var (giI m s u a j)) (.sub (.mul (.var (yrI s u a)) (.var (yiI m s u j)))
      (.mul (.var (yiI m s u a)) (.var (yrI s u j)))))

/-- The eight slots of the pair `(a, j)` of step `u`: `Re`, `Im` of `ṽ_lo conj ṽ_hi`, the offset
numerators `15 B D + R̃ D - σ̂ P`, their floor quotients by `15 D`, and the next numerators of
`15 R` (Hermitian rounding, the diagonal shifted by `2s`). -/
def pairE (u a j t : ℕ) : XE :=
  if t = 0 then
    .e (.add (.mul (.var (vI m s u (min a j))) (.var (vI m s u (max a j))))
      (.mul (.var (wI m s u (min a j))) (.var (wI m s u (max a j)))))
  else if t = 1 then
    .e (.sub (.mul (.var (wI m s u (min a j))) (.var (vI m s u (max a j))))
      (.mul (.var (vI m s u (min a j))) (.var (wI m s u (max a j)))))
  else if t = 2 then
    .e (.add (.sub (.mul (.var (rrI m s u (min a j) (max a j))) (.var (dI m s u)))
      (.mul (.var (sgI m s u)) (.var (pairI m s u a j 0)))) (.mul (.cst (15 * (B : ℤ))) (.var (dI m s u))))
  else if t = 3 then .div (pairI m s u a j 2) (fI m s u)
  else if t = 4 then
    .e (.add (.sub (.mul (.var (riI m s u (min a j) (max a j))) (.var (dI m s u)))
      (.mul (.var (sgI m s u)) (.var (pairI m s u a j 1)))) (.mul (.cst (15 * (B : ℤ))) (.var (dI m s u))))
  else if t = 5 then .div (pairI m s u a j 4) (fI m s u)
  else if t = 6 then
    (if a = j then .e (.mul (.cst 15) (.sub (.var (pairI m s u a j 3)) (.cst ((B : ℤ) + 2 * s))))
     else .e (.mul (.cst 15) (.sub (.var (pairI m s u a j 3)) (.cst (B : ℤ)))))
  else
    (if a < j then .e (.mul (.cst 15) (.sub (.var (pairI m s u a j 5)) (.cst (B : ℤ))))
     else if j < a then .e (.mul (.cst 15) (.sub (.cst (B : ℤ)) (.var (pairI m s u a j 5))))
     else .e (.cst 0))

/-- **The entries of step `u` at slot `q`.** With `R̃ = 15 R` (scale `2^b`), the row `x = r` of the
copy (scale `2^c`), `G_{u+1}` (scale `2^{2c}`) and `S₁ = 2^{b+2c}`:
`ṽ = R̃ r†`, `p̃ = r R̃` (scale `2^{b+c}`), `l̃ = p̃ r†` (`= 15 l`), `q̃ = p̃ ṽ` (`= 225 ‖y‖²`),
`G_{u+1}`, `z = G_{u+1} ṽ` (scale `2^{b+3c}`), `t̃ = Re p̃ z` (`= 225 y†G_{u+1}y`),
`x₁ = 135 S₁ - 8 l̃ - 1` (`D₋ > β` iff `x₁ ≥ 0`),
`x₂ = 16 (120 S₁ + l̃)(120 S₁ - 7 l̃) - (2^{2c} q̃ + 112 t̃)` (`y†(cI + vG_{j+1})y ≤ D₊D₋` iff `x₂ ≥ 0`),
`acc = [x₁ ≥ 0][x₂ ≥ 0]`, `σ̂ = 1 - 8 acc = 8σ`, `D = 120 S₁ + σ̂ l̃` (`= 120 S₁ (1 + σ l)`), `15 D`,
and the pairs. -/
def slotE (u q : ℕ) : XE :=
  if q < s then
    .e (ChildC.sumE (fun j => .add (.mul (.var (rrI m s u q j)) (.var (yrI s u j)))
      (.mul (.var (riI m s u q j)) (.var (yiI m s u j)))) s)
  else if q < 2 * s then
    .e (ChildC.sumE (fun j => .sub (.mul (.var (riI m s u (q - s) j)) (.var (yrI s u j)))
      (.mul (.var (rrI m s u (q - s) j)) (.var (yiI m s u j)))) s)
  else if q < 3 * s then
    .e (ChildC.sumE (fun j => .sub (.mul (.var (yrI s u j)) (.var (rrI m s u j (q - 2 * s))))
      (.mul (.var (yiI m s u j)) (.var (riI m s u j (q - 2 * s))))) s)
  else if q < 4 * s then
    .e (ChildC.sumE (fun j => .add (.mul (.var (yrI s u j)) (.var (riI m s u j (q - 3 * s))))
      (.mul (.var (yiI m s u j)) (.var (rrI m s u j (q - 3 * s))))) s)
  else if q = 4 * s then
    .e (ChildC.sumE (fun a => .add (.mul (.var (prI m s u a)) (.var (yrI s u a)))
      (.mul (.var (piI m s u a)) (.var (yiI m s u a)))) s)
  else if q = 4 * s + 1 then
    .e (ChildC.sumE (fun a => .sub (.mul (.var (prI m s u a)) (.var (vI m s u a)))
      (.mul (.var (piI m s u a)) (.var (wI m s u a)))) s)
  else if q < 4 * s + 2 + 2 * (s * s) then
    gEnt m s u ((q - (4 * s + 2)) / 2 / s) ((q - (4 * s + 2)) / 2 % s) ((q - (4 * s + 2)) % 2)
  else if q < 5 * s + 2 + 2 * (s * s) then
    .e (ChildC.sumE (fun j =>
      .sub (.mul (.var (gI m s u (q - (4 * s + 2 + 2 * (s * s))) j 0)) (.var (vI m s u j)))
        (.mul (.var (gI m s u (q - (4 * s + 2 + 2 * (s * s))) j 1)) (.var (wI m s u j)))) s)
  else if q < oT s then
    .e (ChildC.sumE (fun j =>
      .add (.mul (.var (gI m s u (q - (5 * s + 2 + 2 * (s * s))) j 0)) (.var (wI m s u j)))
        (.mul (.var (gI m s u (q - (5 * s + 2 + 2 * (s * s))) j 1)) (.var (vI m s u j)))) s)
  else if q = oT s then
    .e (ChildC.sumE (fun a => .sub (.mul (.var (prI m s u a)) (.var (zrI m s u a)))
      (.mul (.var (piI m s u a)) (.var (ziI m s u a)))) s)
  else if q = oT s + 1 then
    .e (.sub (.sub (.cst (135 * 2 ^ (b + 2 * c))) (.mul (.cst 8) (.var (lI m s u)))) (.cst 1))
  else if q = oT s + 2 then
    .e (.sub (.mul (.mul (.cst 16) (.add (.cst (120 * 2 ^ (b + 2 * c))) (.var (lI m s u))))
        (.sub (.cst (120 * 2 ^ (b + 2 * c))) (.mul (.cst 7) (.var (lI m s u)))))
      (.add (.mul (.cst (2 ^ (2 * c))) (.var (qI m s u))) (.mul (.cst 112) (.var (tI m s u)))))
  else if q = oT s + 3 then
    .e (.mul (.add (.cst 1) (.sar (.var (x1I m s u)) (W - 1)))
      (.add (.cst 1) (.sar (.var (x2I m s u)) (W - 1))))
  else if q = oT s + 4 then .e (.sub (.cst 1) (.mul (.cst 8) (.var (accI m s u))))
  else if q = oT s + 5 then
    .e (.add (.cst (120 * 2 ^ (b + 2 * c))) (.mul (.var (sgI m s u)) (.var (lI m s u))))
  else if q = oT s + 6 then .e (.mul (.cst 15) (.var (dI m s u)))
  else pairE m s B u ((q - oP s) / 8 / s) ((q - oP s) / 8 % s) ((q - oP s) % 8)

def stepEnt (p : ℕ) : XE := slotE m s c b W B (p / SS s) (p % SS s)

/-- The counts of row `u`: accepted rows before `u`, `[C_u < s]`, the selection bit. -/
def cntE (u t : ℕ) : XE :=
  if t = 0 then
    (if u = 0 then .e (.cst 0) else .e (.add (.var (cI m s (u - 1))) (.var (accI m s (u - 1)))))
  else if t = 1 then .e (.sub (.cst 0) (.sar (.sub (.var (cI m s u)) (.cst s)) (W - 1)))
  else .e (.mul (.var (accI m s u)) (.var (ltI m s u)))

def cntEnt (p : ℕ) : XE := cntE m s W (p / 3) (p % 3)

/-- **The program of the larger-fraction scan** of `m` rows. -/
def lfProg : List XE :=
  List.ofFn (fun p : Fin (2 * (s * s)) => r0Ent s b p) ++
    (List.ofFn (fun p : Fin (2 * (s * s)) => g0Ent s c p) ++
      (List.ofFn (fun p : Fin (m * SS s) => stepEnt m s c b W B p) ++
        List.ofFn (fun p : Fin (3 * m) => cntEnt m s W p)))

/-- The Boolean circuit of the program (words of `W` bits, `nIn m s` input words). -/
def lfCirc : List Gt := xwcirc W (nIn m s) (xletsProg (nIn m s) (lfProg m s c b W B))

/-- The output word of variable `u`. -/
def lfOut (u : ℕ) : List ℕ :=
  xwout W (nIn m s) (xletsProg (nIn m s) (lfProg m s c b W B))
    (xletsReg (nIn m s) (lfProg m s c b W B) u)

end Entries

/-! ### The numerators of one step

`Rr`, `Ri`: numerators of `15 R` at scale `2^b`; `Gr`, `Gi`: numerators of `G_{j+1}` at scale
`2^{2c}`; `Yr`, `Yi`: numerators of the row at scale `2^c`. The numerators of `R r†`, `r R`, `l`,
`‖y‖²`, `v_lo v̄_hi` are those of the H.1 stack (`SelC.vrN viN prN piN lN qN pN qiN`), applied to
`15 R`. -/

section Num

variable (s b c : ℕ) (Rr Ri Gr Gi : ℕ → ℕ → ℤ) (Yr Yi : ℕ → ℤ)

/-- The numerators of `z = G_{j+1} (15 R) r†` at scale `2^{b+3c}`. -/
def zrN (a : ℕ) : ℤ :=
  ∑ j ∈ Finset.range s, (Gr a j * SelC.vrN s Rr Ri Yr Yi j - Gi a j * SelC.viN s Rr Ri Yr Yi j)
def ziN (a : ℕ) : ℤ :=
  ∑ j ∈ Finset.range s, (Gr a j * SelC.viN s Rr Ri Yr Yi j + Gi a j * SelC.vrN s Rr Ri Yr Yi j)
/-- `225 y† G_{j+1} y` at scale `2^{2b+4c}`. -/
def tN : ℤ :=
  ∑ a ∈ Finset.range s, (SelC.prN s Rr Ri Yr Yi a * zrN s Rr Ri Gr Gi Yr Yi a -
    SelC.piN s Rr Ri Yr Yi a * ziN s Rr Ri Gr Gi Yr Yi a)

/-- The first test of Eq. (H.13): `D₋ > β` iff `x1N ≥ 0` (`S₁ = 2^{b+2c}`). -/
def x1N : ℤ := 135 * 2 ^ (b + 2 * c) - 8 * SelC.lN s Rr Ri Yr Yi - 1
/-- The second test of Eq. (H.13): `y†(cI + vG_{j+1})y ≤ D₊ D₋` iff `x2N ≥ 0`. -/
def x2N : ℤ :=
  16 * (120 * 2 ^ (b + 2 * c) + SelC.lN s Rr Ri Yr Yi) *
      (120 * 2 ^ (b + 2 * c) - 7 * SelC.lN s Rr Ri Yr Yi) -
    (2 ^ (2 * c) * SelC.qN s Rr Ri Yr Yi + 112 * tN s Rr Ri Gr Gi Yr Yi)

/-- The denominator `D = 120 S₁ + σ̂ l̃` (`= 120 S₁ (1 + σ l)`), `σ̂ = 1 - 8 acc = 8 σ`. -/
def DN (acc : ℤ) : ℤ := 120 * 2 ^ (b + 2 * c) + (1 - 8 * acc) * SelC.lN s Rr Ri Yr Yi

/-- **The next numerators of `15 R`, real parts** (the floor of Eq. (H.2) at `2^b`, times 15). -/
def nRe15 (acc : ℤ) (a j : ℕ) : ℤ :=
  if a < j then
    15 * ((Rr a j * DN s b c Rr Ri Yr Yi acc - (1 - 8 * acc) * SelC.pN s Rr Ri Yr Yi a j) /
      (15 * DN s b c Rr Ri Yr Yi acc))
  else if j < a then
    15 * ((Rr j a * DN s b c Rr Ri Yr Yi acc - (1 - 8 * acc) * SelC.pN s Rr Ri Yr Yi j a) /
      (15 * DN s b c Rr Ri Yr Yi acc))
  else
    15 * ((Rr a a * DN s b c Rr Ri Yr Yi acc - (1 - 8 * acc) * SelC.pN s Rr Ri Yr Yi a a) /
      (15 * DN s b c Rr Ri Yr Yi acc) - 2 * s)

/-- **The next numerators of `15 R`, imaginary parts.** -/
def nIm15 (acc : ℤ) (a j : ℕ) : ℤ :=
  if a < j then
    15 * ((Ri a j * DN s b c Rr Ri Yr Yi acc - (1 - 8 * acc) * SelC.qiN s Rr Ri Yr Yi a j) /
      (15 * DN s b c Rr Ri Yr Yi acc))
  else if j < a then
    -(15 * ((Ri j a * DN s b c Rr Ri Yr Yi acc - (1 - 8 * acc) * SelC.qiN s Rr Ri Yr Yi j a) /
      (15 * DN s b c Rr Ri Yr Yi acc)))
  else 0

end Num

/-! ### The values the program computes

`X` is the copy, `rows` the scan order, `x` the input words. The scan state after `u` rows is
`lfScan b X (rows.take u)`; `RrT`, `RiT` are the numerators of `15 R` at scale `2^b`, `GrT`, `GiT`
those of `G` at scale `2^{2c}`. -/

section Values

variable {ρ : Type*} (m s c b B : ℕ) (X : Matrix ρ (Fin s) QC) (rows : List ρ) (x : ℕ → ℤ)

/-- The state of the scan after the first `u` rows. -/
def stAt (u : ℕ) : LFState ρ s := lfScan b X (rows.take u)

def RrT (u a j : ℕ) : ℤ :=
  if h : a < s ∧ j < s then numQ b (15 * ((stAt s b X rows u).R ⟨a, h.1⟩ ⟨j, h.2⟩).re) else 0
def RiT (u a j : ℕ) : ℤ :=
  if h : a < s ∧ j < s then numQ b (15 * ((stAt s b X rows u).R ⟨a, h.1⟩ ⟨j, h.2⟩).im) else 0
def GrT (u a j : ℕ) : ℤ :=
  if h : a < s ∧ j < s then numQ (2 * c) ((stAt s b X rows u).G ⟨a, h.1⟩ ⟨j, h.2⟩).re else 0
def GiT (u a j : ℕ) : ℤ :=
  if h : a < s ∧ j < s then numQ (2 * c) ((stAt s b X rows u).G ⟨a, h.1⟩ ⟨j, h.2⟩).im else 0
def YrT (u j : ℕ) : ℤ := x (yrI s u j)
def YiT (u j : ℕ) : ℤ := x (yiI m s u j)

/-- `ṽ = R̃ r†` (real `vN`, imaginary `wN`), `p̃ = r R̃`, `l̃`, `q̃` of step `u`. -/
def vN (u a : ℕ) : ℤ := SelC.vrN s (RrT s b X rows u) (RiT s b X rows u) (YrT s x u) (YiT m s x u) a
def wN (u a : ℕ) : ℤ := SelC.viN s (RrT s b X rows u) (RiT s b X rows u) (YrT s x u) (YiT m s x u) a
def prU (u a : ℕ) : ℤ := SelC.prN s (RrT s b X rows u) (RiT s b X rows u) (YrT s x u) (YiT m s x u) a
def piU (u a : ℕ) : ℤ := SelC.piN s (RrT s b X rows u) (RiT s b X rows u) (YrT s x u) (YiT m s x u) a
def lU (u : ℕ) : ℤ := SelC.lN s (RrT s b X rows u) (RiT s b X rows u) (YrT s x u) (YiT m s x u)
def qU (u : ℕ) : ℤ := SelC.qN s (RrT s b X rows u) (RiT s b X rows u) (YrT s x u) (YiT m s x u)

/-- `z = G_{u+1} ṽ`. -/
def zrU (u a : ℕ) : ℤ :=
  ∑ j ∈ Finset.range s, (GrT s c b X rows (u + 1) a j * vN m s b X rows x u j -
    GiT s c b X rows (u + 1) a j * wN m s b X rows x u j)
def ziU (u a : ℕ) : ℤ :=
  ∑ j ∈ Finset.range s, (GrT s c b X rows (u + 1) a j * wN m s b X rows x u j +
    GiT s c b X rows (u + 1) a j * vN m s b X rows x u j)
/-- `t̃ = Re p̃ z`. -/
def tU (u : ℕ) : ℤ :=
  ∑ a ∈ Finset.range s, (prU m s b X rows x u a * zrU m s c b X rows x u a -
    piU m s b X rows x u a * ziU m s c b X rows x u a)

def x1U (u : ℕ) : ℤ := 135 * 2 ^ (b + 2 * c) - 8 * lU m s b X rows x u - 1
def x2U (u : ℕ) : ℤ :=
  16 * (120 * 2 ^ (b + 2 * c) + lU m s b X rows x u) * (120 * 2 ^ (b + 2 * c) - 7 * lU m s b X rows x u) -
    (2 ^ (2 * c) * qU m s b X rows x u + 112 * tU m s c b X rows x u)

/-- The acceptance bit of step `u`. -/
def accT (u : ℕ) : ℤ := if 0 ≤ x1U m s c b X rows x u ∧ 0 ≤ x2U m s c b X rows x u then 1 else 0
def sgU (u : ℕ) : ℤ := 1 - 8 * accT m s c b X rows x u
def dU (u : ℕ) : ℤ := 120 * 2 ^ (b + 2 * c) + sgU m s c b X rows x u * lU m s b X rows x u

def pU (u lo hi : ℕ) : ℤ :=
  SelC.pN s (RrT s b X rows u) (RiT s b X rows u) (YrT s x u) (YiT m s x u) lo hi
def qiU (u lo hi : ℕ) : ℤ :=
  SelC.qiN s (RrT s b X rows u) (RiT s b X rows u) (YrT s x u) (YiT m s x u) lo hi

/-- The values of the pair `(a, j)` of step `u`. -/
def pairV (u a j t : ℕ) : ℤ :=
  if t = 0 then pU m s b X rows x u (min a j) (max a j)
  else if t = 1 then qiU m s b X rows x u (min a j) (max a j)
  else if t = 2 then
    RrT s b X rows u (min a j) (max a j) * dU m s c b X rows x u -
      sgU m s c b X rows x u * pU m s b X rows x u (min a j) (max a j) + 15 * B * dU m s c b X rows x u
  else if t = 3 then
    (RrT s b X rows u (min a j) (max a j) * dU m s c b X rows x u -
      sgU m s c b X rows x u * pU m s b X rows x u (min a j) (max a j) +
        15 * B * dU m s c b X rows x u) / (15 * dU m s c b X rows x u)
  else if t = 4 then
    RiT s b X rows u (min a j) (max a j) * dU m s c b X rows x u -
      sgU m s c b X rows x u * qiU m s b X rows x u (min a j) (max a j) + 15 * B * dU m s c b X rows x u
  else if t = 5 then
    (RiT s b X rows u (min a j) (max a j) * dU m s c b X rows x u -
      sgU m s c b X rows x u * qiU m s b X rows x u (min a j) (max a j) +
        15 * B * dU m s c b X rows x u) / (15 * dU m s c b X rows x u)
  else if t = 6 then RrT s b X rows (u + 1) a j
  else RiT s b X rows (u + 1) a j

/-- The values of step `u` at slot `q`. -/
def stepV (u q : ℕ) : ℤ :=
  if q < s then vN m s b X rows x u q
  else if q < 2 * s then wN m s b X rows x u (q - s)
  else if q < 3 * s then prU m s b X rows x u (q - 2 * s)
  else if q < 4 * s then piU m s b X rows x u (q - 3 * s)
  else if q = 4 * s then lU m s b X rows x u
  else if q = 4 * s + 1 then qU m s b X rows x u
  else if q < 4 * s + 2 + 2 * (s * s) then
    (if (q - (4 * s + 2)) % 2 = 0 then
      GrT s c b X rows (u + 1) ((q - (4 * s + 2)) / 2 / s) ((q - (4 * s + 2)) / 2 % s)
     else GiT s c b X rows (u + 1) ((q - (4 * s + 2)) / 2 / s) ((q - (4 * s + 2)) / 2 % s))
  else if q < 5 * s + 2 + 2 * (s * s) then zrU m s c b X rows x u (q - (4 * s + 2 + 2 * (s * s)))
  else if q < oT s then ziU m s c b X rows x u (q - (5 * s + 2 + 2 * (s * s)))
  else if q = oT s then tU m s c b X rows x u
  else if q = oT s + 1 then x1U m s c b X rows x u
  else if q = oT s + 2 then x2U m s c b X rows x u
  else if q = oT s + 3 then accT m s c b X rows x u
  else if q = oT s + 4 then sgU m s c b X rows x u
  else if q = oT s + 5 then dU m s c b X rows x u
  else if q = oT s + 6 then 15 * dU m s c b X rows x u
  else pairV m s c b B X rows x u ((q - oP s) / 8 / s) ((q - oP s) / 8 % s) ((q - oP s) % 8)

/-- The counts. -/
def CT (u : ℕ) : ℤ := ∑ v ∈ Finset.range u, accT m s c b X rows x v
def ltT (u : ℕ) : ℤ := if CT m s c b X rows x u < s then 1 else 0
def selT (u : ℕ) : ℤ := accT m s c b X rows x u * ltT m s c b X rows x u
def cntV (u t : ℕ) : ℤ :=
  if t = 0 then CT m s c b X rows x u else if t = 1 then ltT m s c b X rows x u
  else selT m s c b X rows x u

def r0V (p : ℕ) : ℤ := if p < s * s then (if p / s = p % s then 128 * 2 ^ b else 0) else 0
def g0V (p : ℕ) : ℤ := if p < s * s then (if p / s = p % s then 2 ^ (2 * c) else 0) else 0

/-- **The values of the program**: the input words, the initial matrices, the steps, the counts. -/
def lfV (u : ℕ) : ℤ :=
  if u < nIn m s then x u
  else if u < oG0 m s then r0V s b (u - oR0 m s)
  else if u < oS m s then g0V s c (u - oG0 m s)
  else if u < oC m s then stepV m s c b B X rows x ((u - oS m s) / SS s) ((u - oS m s) % SS s)
  else cntV m s c b X rows x ((u - oC m s) / 3) ((u - oC m s) % 3)

end Values

/-! ### Word-length bounds used by the larger-fraction scan (`LargeFractionP3`) -/

section BoundDefs

variable (s c b B : ℕ)

/-- `|15·2^b R_{aj}| ≤ 15·2^b Tr R ≤ 15·2^b·2^{14} s` (from `lfScan_rtr_le`). -/
def Rb : ℤ := 2 ^ (b + 18) * s
def Yb : ℤ := 2 ^ c
def Gb : ℤ := 2 ^ (2 * c)
def Vb : ℤ := s * (Rb s b * Yb c + Rb s b * Yb c)
def Lb : ℤ := s * (Vb s c b * Yb c + Vb s c b * Yb c)
def Qb : ℤ := s * (Vb s c b * Vb s c b + Vb s c b * Vb s c b)
def Zb : ℤ := s * (Gb c * Vb s c b + Gb c * Vb s c b)
def Tq : ℤ := s * (Vb s c b * Zb s c b + Vb s c b * Zb s c b)
def Pb : ℤ := Vb s c b * Vb s c b + Vb s c b * Vb s c b
def K1 : ℤ := 2 ^ (b + 2 * c)
def X1b : ℤ := 135 * K1 c b + 8 * Lb s c b + 1
def X2b : ℤ :=
  16 * (120 * K1 c b + Lb s c b) * (120 * K1 c b + 7 * Lb s c b) + Gb c * Qb s c b + 112 * Tq s c b
def Db : ℤ := 120 * K1 c b + 7 * Lb s c b
def numb : ℤ := Rb s b * Db s c b + 7 * Pb s c b + 15 * B * Db s c b

/-- **The bound on every value of the program** (`m ≤ 16 s` rows). -/
def Mv : ℤ :=
  Yb c + Gb c + 128 * 2 ^ b + Rb s b + Vb s c b + Lb s c b + Qb s c b + Zb s c b + Tq s c b +
    Pb s c b + X1b s c b + X2b s c b + 15 * Db s c b + numb s c b B + 15 * B + 120 * K1 c b +
    135 * K1 c b + 32 * (s + 1) + 2 ^ (b + 8)

/-- The bound on every entry other than a division: `(2s + 400) M²`. -/
def LTb (M : ℤ) : ℤ := (2 * (s : ℤ) + 400) * (M * M)

end BoundDefs

/-! ### The parameters in Eqs. (H.12)–(H.13) and the circuit of the scan of the first `16 s` rows -/

section H2

/-- The copy scale: `(255/256) rnd_{⌈log₂ d⌉ + 11}` has numerators at scale `2^{⌈log₂ d⌉ + 19}`. -/
def lfC (d : ℕ) : ℕ := lfSelBits d + 8

/-- The offset of the floor quotients. -/
def offB (k s : ℕ) : ℕ := 2 ^ (onePassMeshBits (k + s) s + 44) * (k + s + 1) ^ 4

/-- **The word length of the scan circuit**: `40 ⌈log₂ d⌉ + 480` bits. -/
def lfW (d : ℕ) : ℕ := 40 * Nat.clog 2 d + 480

/-- **The Boolean circuit of the larger-fraction scan** of the first `m₀ = 16 s` rows of the copy. -/
def lfScanCirc (k s : ℕ) : List Gt :=
  lfCirc (16 * s) s (lfC (k + s)) (onePassMeshBits (k + s) s) (lfW (k + s)) (offB k s)

/-- Its output word of variable `u`. -/
def lfScanOut (k s u : ℕ) : List ℕ :=
  lfOut (16 * s) s (lfC (k + s)) (onePassMeshBits (k + s) s) (lfW (k + s)) (offB k s) u

/-- The canonical input words: the numerators of the copy `lfCopy V'` at scale `2^{lfC d}`. -/
def lfIn {k s : ℕ} (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (u : ℕ) : ℤ :=
  let p := if u < 16 * s * s then u else u - 16 * s * s
  if h : p / s < k + s ∧ 0 < s then
    (if u < 16 * s * s then
      numQ (lfC (k + s)) (lfCopy V' (ChildC.toIx (p / s) h.1) ⟨p % s, Nat.mod_lt _ h.2⟩).re
     else numQ (lfC (k + s)) (lfCopy V' (ChildC.toIx (p / s) h.1) ⟨p % s, Nat.mod_lt _ h.2⟩).im)
  else 0

end H2

end LFC

end Refined

end LinearQuerySynthesis
