/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.CoefOracle

/-!
# The Boolean oracle on wire addresses with binary coefficient records (`oracleBitWire`)

The oracle `CoefO.PrmC.oracleBitC` addresses a lookup by the mask and the binary digits of the
mixed-radix number `r + c_R (u + 2^n τ)` of the whole register, and its record part is the
mixed-radix index of `(l, d, k)`. A quantum circuit must then convert its register into that
number at every query, and decode `l` and `d` from the index at every preparation. This file
defines a second oracle, `oracleBitWire`, for which neither conversion is needed; `oracleBitC` and
the route of the equal-register construction are unchanged.

**The record words** (`CoefW`). The record part stores `l`, `d` in `q + 1` bits each (both can be
`Q = 2^q`) and `k` in `β` bits, followed by the coefficient fields of `CoefR.cwC` (the width
`h_d`, the flag coefficients and the phase coefficients): `recW`, **`cwW`**; the fields read from a
word, `lW`, `dW`, `kW`. **`cwW_same`**: on every record, both layouts decode to the same record
`(l, d, k)` and carry the same coefficient fields (their masked bits differ, since the record bits
have moved). **`famCW`**: the exact-angle comparison family on these words, the `PrepFam` of the
words of the new oracle (its interval unitaries are those of `CoefR.famCE`).

**The address** (`Bin.OW`). After the mask (`K₁ + K_W` bits) come the depth field (the level `j`,
`⌈log₂(J+1)⌉` bits), the kind field (`c ∈ Fin 8`, three bits), the local field (the index, the
degree and the output index in `K₁` bits each, the offset in `q` bits, the label word in `K₁` bits)
and the **retained phase history**: the grid points `z_J, …, z_1`, one block of `bgridBits` bits
per level, the top level first, each block register by register in the order of
`PhaseC.gridWord` (the degree register, then `(u, h)` with `h` fastest), lowest bit first.
* `bitAt`, `fieldV`, `zAt`: the bits, the fields and the grid points of an address.
* `wordW`: the word of a site of level `j` and kind `c`, by descent through the evaluator's tree
  along the history (`(o.2 z_{i+1})` from level `i + 1` to level `i`), as the words of the levels:
  `termWordRF` at level `0` (the column from the index field), `stageWordRF` at level `j ≥ 1` (the
  index, the target `(z_j, m, a)`, the offset and the label word from the local field). A field
  that the kind reads and that is out of range gives the word `0`.
* **`oracleBitWire n p r U_in`**: the parity of the mask with `wordW` of the evaluator's tree
  `PrmB.qEval n p (Prm.inQC n p U_in)` and the family `famW` (`famCW` at the parameters of Theorem A.1); `0` when the
  depth field exceeds `J`.
* **`oracleBitWire_suffix`**: a site of level `j ≥ 1` reads only the blocks of the levels
  `J, …, j`: changing any bit after them (the history of the levels below `j`, whatever it holds,
  for instance during a reverse call) does not change the answer.
* **`oracleBitWire_term`**: at an address of depth `0` the bit is the parity of the mask with the
  terminal word `termWordRF famW` of the evaluator's level-`0` records along the history, which are
  the records of the matrix `histM` reached along the grid points (`wordW_qTreeB`).
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace CoefW

open Matrix

/-! ### The binary coefficient record words -/

section Words

variable (q Kh r β : ℕ)

/-- The width of the binary record part: `l` and `d` in `q + 1` bits each, `k` in `β` bits. -/
abbrev KR : ℕ := (q + 1) + ((q + 1) + β)

/-- The width of a binary coefficient record word. -/
abbrev KW : ℕ := KR q β + CoefR.KC Kh r

/-- **The binary record part** of `ρ = (l, d, k)`. -/
def recW (ρ : RecT (2 ^ q) (2 ^ β)) : Fin (KR q β) → ZMod 2 :=
  Fin.append (natBits (q + 1) ρ.1) (Fin.append (natBits (q + 1) ρ.2.1) (natBits β ρ.2.2))

/-- **The binary coefficient record word**: the binary record part, then the coefficient fields of
`CoefR.cwC`. -/
def cwW (ρ : RecT (2 ^ q) (2 ^ β)) : Fin (KW q Kh r β) → ZMod 2 :=
  Fin.append (recW q β ρ) (CoefR.coefFields Kh r β ρ.2.1 ρ.2.2)

variable {q Kh r β}

/-- The left end read from a word. -/
def lW (w : Fin (KW q Kh r β) → ZMod 2) : ℕ := bitsNat (splitL (splitL w))

/-- The length read from a word. -/
def dW (w : Fin (KW q Kh r β) → ZMod 2) : ℕ := bitsNat (splitL (splitR (splitL w)))

/-- The phase residue read from a word. -/
def kW (w : Fin (KW q Kh r β) → ZMod 2) : ℕ := bitsNat (splitR (splitR (splitL w)))

theorem lt_pow_succ_of_fin (x : Fin (2 ^ q + 1)) : (x : ℕ) < 2 ^ (q + 1) := by
  have := x.2
  have := Nat.two_pow_pos q
  rw [pow_succ]
  omega

variable (ρ : RecT (2 ^ q) (2 ^ β))

theorem lW_cwW : lW (cwW q Kh r β ρ) = (ρ.1 : ℕ) := by
  simp [lW, cwW, recW, bitsNat_natBits (lt_pow_succ_of_fin ρ.1)]

theorem dW_cwW : dW (cwW q Kh r β ρ) = (ρ.2.1 : ℕ) := by
  simp [dW, cwW, recW, bitsNat_natBits (lt_pow_succ_of_fin ρ.2.1)]

theorem kW_cwW : kW (cwW q Kh r β ρ) = (ρ.2.2 : ℕ) := by
  simp [kW, cwW, recW, bitsNat_natBits ρ.2.2.2]

theorem coef_cwW : splitR (cwW q Kh r β ρ) = CoefR.coefFields Kh r β ρ.2.1 ρ.2.2 := by
  simp [cwW]

/-- **The two layouts carry the same record and coefficients**: on every record, the fields read
from the binary word are the record `(l, d, k)` decoded from the mixed-radix word `CoefR.cwC`, and
the coefficient fields of the two words are equal. -/
theorem cwW_same (K₂ : ℕ) (hrec : (2 ^ q + 1) * (2 ^ q + 1) * 2 ^ β ≤ 2 ^ K₂) :
    lW (cwW q Kh r β ρ) = lFld K₂ (2 ^ q) (2 ^ β) (splitL (CoefR.cwC K₂ (2 ^ q) (2 ^ β) Kh r β ρ)) ∧
    dW (cwW q Kh r β ρ) = dFld K₂ (2 ^ q) (2 ^ β) (splitL (CoefR.cwC K₂ (2 ^ q) (2 ^ β) Kh r β ρ)) ∧
    ((kW (cwW q Kh r β ρ) : ℕ) : ℤ) =
      kFld K₂ (2 ^ q) (2 ^ β) (splitL (CoefR.cwC K₂ (2 ^ q) (2 ^ β) Kh r β ρ)) ∧
    splitR (cwW q Kh r β ρ) = splitR (CoefR.cwC K₂ (2 ^ q) (2 ^ β) Kh r β ρ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lW_cwW, lFld, CoefR.recDec_cwC hrec]
  · rw [dW_cwW, dFld, CoefR.recDec_cwC hrec]
  · rw [kW_cwW, kFld, CoefR.recDec_cwC hrec]
  · rw [coef_cwW, CoefR.cwC, splitR_append]

end Words

/-! ### The exact-angle family on the binary words -/

section Fam

variable (q Kh r β : ℕ)

/-- The exact-angle interval unitary of the length read from a binary word. -/
noncomputable def famCWU (w : Fin (KW q Kh r β) → ZMod 2) :
    Matrix (Fin (2 ^ q) × Bool) (Fin (2 ^ q) × Bool) ℂ :=
  gateU q (flagH (dW w)) (dW w) (flagAngle (dW w))

/-- **The `PrepFam` of the binary coefficient record words** (the ideal comparison family): the
record word is `cwW`, the fields are read from the binary record part, the uniform-offset gate is
the Hadamards on all offset bits, and the interval unitaries are those of the exact flag angle. -/
noncomputable def famCW : PrepFam (KW q Kh r β) (2 ^ q) (2 ^ β) where
  cw := cwW q Kh r β
  lF := lW
  kF w := (kW w : ℤ)
  lF_cw ρ := lW_cwW ρ
  kF_cw ρ := by rw [kW_cwW]
  had := hadF q
  fam := famCWU q Kh r β
  had_mem := hadF_mem q
  had_ket := hadF_ket q
  fam_mem w := gateU_mem _ _ _ _
  fam_col ρ hd hdQ := by
    simp only [famCWU, dW_cwW]
    rw [gateU_clean hd hdQ, uStateF]

/-- The interval unitaries of the two families agree on the words of every record. -/
theorem famCW_fam_cwW (K₂ : ℕ) (hrec : (2 ^ q + 1) * (2 ^ q + 1) * 2 ^ β ≤ 2 ^ K₂)
    (ρ : RecT (2 ^ q) (2 ^ β)) :
    (famCW q Kh r β).fam (cwW q Kh r β ρ) =
      (CoefR.famCE q K₂ Kh r β (2 ^ β) hrec).fam (CoefR.cwC K₂ (2 ^ q) (2 ^ β) Kh r β ρ) := by
  show famCWU q Kh r β _ = CoefR.famCEU q K₂ Kh r (2 ^ β) _
  rw [famCWU, CoefR.famCEU, (cwW_same ρ K₂ hrec).2.1]

end Fam

end CoefW

namespace Bin

namespace OW

open Matrix Exec

/-! ### The bits and fields of an address -/

section Fields

variable {N : ℕ}

/-- The bit at position `t` of an address (`0` beyond its end). -/
def bitAt (a : Fin N → ZMod 2) (t : ℕ) : ZMod 2 := if h : t < N then a ⟨t, h⟩ else 0

/-- The number on the `k` bits from position `o`, the lowest bit first. -/
def fieldV (a : Fin N → ZMod 2) (o k : ℕ) : ℕ := bitsNat fun i : Fin k => bitAt a (o + i)

theorem fieldV_lt (a : Fin N → ZMod 2) (o k : ℕ) : fieldV a o k < 2 ^ k := bitsNat_lt _

theorem fieldV_congr {a a' : Fin N → ZMod 2} {o k : ℕ}
    (h : ∀ t, o ≤ t → t < o + k → bitAt a t = bitAt a' t) : fieldV a o k = fieldV a' o k := by
  unfold fieldV
  congr 1
  funext i
  exact h _ (by omega) (by omega)

end Fields

/-! ### The words of the sites -/

/-- The index register `(κ ⊕ Fin s) ⊕ Fin L` of number `x < d + s + L` (`κ = Fin d`). -/
def idxOf (d s' L x : ℕ) (h : x < d + s' + L) : (Fin d ⊕ Fin s') ⊕ Fin L :=
  if h1 : x < d then .inl (.inl ⟨x, h1⟩)
  else if h2 : x < d + s' then .inl (.inr ⟨x - d, by omega⟩)
  else .inr ⟨x - (d + s'), by omega⟩

/-- The column `Fin d ⊕ Fin L` of number `x < d + L`. -/
def colOf (d L x : ℕ) (h : x < d + L) : Fin d ⊕ Fin L :=
  if h1 : x < d then .inl ⟨x, h1⟩ else .inr ⟨x - d, by omega⟩

section Word

variable {KW Q B : ℕ} [NeZero Q] [NeZero B] (F : PrepFam KW Q B) (L m K₁ d₀ : ℕ) (hd0 : 1 ≤ d₀)
  (s : ℕ → ℕ) (RR : (s k : ℕ) → BGrid L m × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))

/-- The scratch read by a lookup: the label word and the offset. -/
def scrOf (lab : Fin K₁ → ZMod 2) (off : Fin Q) : ScrF K₁ KW Q := ((lab, (0, 0)), (off, false))

/-- **The terminal word** of kind `c`: the words of `termWordRF` at the terminal register with the
column of number `x`, the offset `off` and the label word `lab`; `0` for `x ≥ d₀ + L`. -/
def termW (rt : TermOut L d₀) (x : ℕ) (off : Fin Q) (lab : Fin K₁ → ZMod 2) (c : Fin 8) :
    Fin (K₁ + KW) → ZMod 2 :=
  haveI : NeZero d₀ := ⟨by omega⟩
  if h : x < d₀ + L then
    termWordRF (d := d₀) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) F rt (0 : Fin 8) (1 : Fin 8) c
      (colOf d₀ L x h, (((0, false), false), scrOf (KW := KW) K₁ lab off))
  else 0

/-- **The stage word** of kind `c` at a stage on `d + s'` coordinates: the words of `stageWordRF`
at the encoder register with the index of number `x`, the target `(z, m, a)`, the offset and the
label word (in both scratches); `0` when a field that the kind reads is out of range (the target
for the kinds `2`, `3`, the index for the others). -/
def stageW {d s' : ℕ} [NeZero d] (o : StageOut L m d s')
    (rr : BGrid L m × (Fin (L + 1) × Fin d) → Recs (TgR L s' (Fin d))) (z : BGrid L m)
    (x mm aa : ℕ) (off : Fin Q) (lab : Fin K₁ → ZMod 2) (c : Fin 8) : Fin (K₁ + KW) → ZMod 2 :=
  let scr : ScrF K₁ KW Q := scrOf (KW := KW) K₁ lab off
  let y : (Fin d ⊕ Fin s') ⊕ Fin L → EncReg L m s' (Fin d) (WcTF K₁ KW Q) (ScrF K₁ KW Q) :=
    fun i => (i, (((z, (if hm : mm < L + 1 then ⟨mm, hm⟩ else 0,
      if ha : aa < d then ⟨aa, ha⟩ else 0)), (false, scr)), (scr, false)))
  if c = 2 ∨ c = 3 then
    (if mm < L + 1 ∧ aa < d then
      stageWordRF (CW := Unit) F (id : Fin 8 → Fin 8) (0 : Fin d) o.colIn o.colOut rr o.perm
        (fun _ _ _ => 0) c (y (.inl (.inl 0)), ())
    else 0)
  else if h : x < d + s' + L then
    stageWordRF (CW := Unit) F (id : Fin 8 → Fin 8) (0 : Fin d) o.colIn o.colOut rr o.perm
      (fun _ _ _ => 0) c (y (idxOf d s' L x h), ())
  else 0

/-- **The word of a site of level `j` and kind `c`**, from the evaluator's tree of level `i`:
descent along the history `zs` to level `j`, then the terminal or the stage word read from the
local field `(x, m, a, offset, label word)`. -/
def wordW (zs : ℕ → BGrid L m) (x mm aa : ℕ) (off : Fin Q) (lab : Fin K₁ → ZMod 2) (c : Fin 8)
    (j : ℕ) : (i : ℕ) → EvalTree L m d₀ s i → Fin (K₁ + KW) → ZMod 2
  | 0, rt => if j = 0 then termW F L K₁ d₀ hd0 rt x off lab c else 0
  | i + 1, o =>
    haveI : NeZero (dimR d₀ s i) := ⟨by have := dimR_pos s hd0 i; omega⟩
    if j = i + 1 then
      stageW F L m K₁ o.1 (RR (s (i + 1)) (dimR d₀ s i)) (zs (i + 1)) x mm aa off lab c
    else wordW zs x mm aa off lab c j i (o.2 (zs (i + 1)))

/-- The word of a site above the current level is `0`. -/
theorem wordW_gt {zs : ℕ → BGrid L m} (x mm aa : ℕ) (off : Fin Q) (lab : Fin K₁ → ZMod 2)
    (c : Fin 8) (j : ℕ) : ∀ (i : ℕ) (o : EvalTree L m d₀ s i), i < j →
      wordW F L m K₁ d₀ hd0 s RR zs x mm aa off lab c j i o = 0
  | 0, rt, h => by simp only [wordW]; rw [ite_eq_right (by omega)]
  | i + 1, o, h => by
    have : NeZero (dimR d₀ s i) := ⟨by have := dimR_pos s hd0 i; omega⟩
    simp only [wordW]
    rw [ite_eq_right (by omega)]
    exact wordW_gt x mm aa off lab c j i _ (by omega)

/-- **The words of a level read only the history down to that level**: the word of a site of
level `j` depends on the grid points of the levels `max j 1, …, i` only. -/
theorem wordW_congr {zs zs' : ℕ → BGrid L m} (x mm aa : ℕ) (off : Fin Q)
    (lab : Fin K₁ → ZMod 2) (c : Fin 8) (j : ℕ) :
    ∀ (i : ℕ) (o : EvalTree L m d₀ s i), (∀ l, 1 ≤ l → j ≤ l → l ≤ i → zs l = zs' l) →
      wordW F L m K₁ d₀ hd0 s RR zs x mm aa off lab c j i o =
        wordW F L m K₁ d₀ hd0 s RR zs' x mm aa off lab c j i o
  | 0, rt, _ => rfl
  | i + 1, o, h => by
    have : NeZero (dimR d₀ s i) := ⟨by have := dimR_pos s hd0 i; omega⟩
    by_cases hji : i + 1 < j
    · rw [wordW_gt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hji,
        wordW_gt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hji]
    simp only [wordW]
    by_cases hj : j = i + 1
    · rw [ite_eq_left hj, ite_eq_left hj, h (i + 1) (by omega) (by omega) le_rfl]
    · rw [ite_eq_right hj, ite_eq_right hj, h (i + 1) (by omega) (by omega) le_rfl]
      exact wordW_congr x mm aa off lab c j i _ fun l h1 h2 h3 => h l h1 h2 (by omega)

end Word

/-! ### The evaluator's tree along a history -/

section Descend

variable {L nR : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] (Kf : (s : ℕ) → Code 𝔽 s nR)
  {Qr prec bB bR bZ Dτ d₀ : ℕ} (hd0 : 1 ≤ d₀) {s : ℕ → ℕ} {KW Q B : ℕ} [NeZero Q] [NeZero B]
  (F : PrepFam KW Q B) {K₁ : ℕ}
  (RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))

/-- **The descent of the evaluator's tree**: the word of a site of level `j` at the tree of level
`i` of a matrix `U` is the word at the tree of level `j` of the matrix `histM` reached along the
history. -/
theorem wordW_qTreeB (zs : ℕ → BGrid L nR) (x mm aa : ℕ) (off : Fin Q) (lab : Fin K₁ → ZMod 2)
    (c : Fin 8) (j : ℕ) :
    ∀ (i : ℕ), j ≤ i → ∀ U : ChainC.Mat d₀ s i,
      wordW F L nR K₁ d₀ hd0 s RR zs x mm aa off lab c j i
          (qTreeB (L := L) RowSelector.onePass Qr prec bB bR bZ Dτ Kf d₀ hd0 s i U) =
        wordW F L nR K₁ d₀ hd0 s RR zs x mm aa off lab c j j
          (qTreeB (L := L) RowSelector.onePass Qr prec bB bR bZ Dτ Kf d₀ hd0 s j
            (AddrS.histM L nR d₀ Dτ s Kf zs i U j))
  | 0, hj, U => by
    obtain rfl : j = 0 := by omega
    rw [AddrS.histM_self]
  | i + 1, hj, U => by
    rcases Nat.lt_or_ge i j with hij | hij
    · obtain rfl : j = i + 1 := by omega
      rw [AddrS.histM_self]
    · have ih := wordW_qTreeB zs x mm aa off lab c j i hij
        (ChainC.stepM L nR d₀ Dτ s Kf i U (zs (i + 1)))
      rw [AddrS.histM_succ Kf zs i U hij, ← ih]
      have hne : j ≠ i + 1 := by omega
      simp only [wordW, ite_eq_right hne]
      rfl

end Descend

/-! ### The oracle at the parameters of Theorem A.1 -/

variable (n p r : ℕ)

/-- The word width of the wire oracle. -/
abbrev KWW : ℕ := CoefW.KW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3)

/-- **The family of the wire oracle**: the exact-angle family on the binary coefficient record
words, at the parameters of Theorem A.1 (`Q = 2^q`, `B = 2^{D+3}`). -/
noncomputable def famW : PrepFam (KWW n p r) (Prm.Q n p) (Prm.B n p) :=
  CoefW.famCW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3)

/-- The mask width. -/
abbrev KM : ℕ := Prm.K₁ n p + KWW n p r

/-- The bits of the depth field. -/
abbrev jW : ℕ := Nat.size (Prm.J n)

/-- The bits of a block of the history. -/
abbrev gW : ℕ := bgridBits (Prm.L n p) (fieldDeg n)

/-- The bits of the local field: index, degree and output index (`K₁` bits each), offset (`q`
bits), label word (`K₁` bits). -/
abbrev locW : ℕ := 4 * Prm.K₁ n p + Prm.qQ n p

/-- **The address width**: the mask, the depth and kind fields, the local field, the history. -/
abbrev width : ℕ := KM n p r + (jW n + 3 + locW n p + Prm.J n * gW n p)

/-- The position of the depth field. -/
abbrev pJ : ℕ := KM n p r
/-- The position of the kind field. -/
abbrev pC : ℕ := pJ n p r + jW n
/-- The position of the index field. -/
abbrev pX : ℕ := pC n p r + 3
/-- The position of the degree field. -/
abbrev pM : ℕ := pX n p r + Prm.K₁ n p
/-- The position of the output-index field. -/
abbrev pA : ℕ := pM n p r + Prm.K₁ n p
/-- The position of the offset field. -/
abbrev pO : ℕ := pA n p r + Prm.K₁ n p
/-- The position of the label field. -/
abbrev pLb : ℕ := pO n p r + Prm.qQ n p
/-- The position of the history. -/
abbrev pH : ℕ := pLb n p r + Prm.K₁ n p

/-- The position of the block of level `l` (`1 ≤ l ≤ J`): the top level first. -/
def blk (l : ℕ) : ℕ := pH n p r + (Prm.J n - l) * gW n p

/-- The offset of grid register `(u, h)` in a block: after the degree register and the registers of
the coordinates `u' < u`. -/
def regOff (u h : ℕ) : ℕ :=
  estar (Prm.L n p) + fieldDeg n * (∑ v ∈ Finset.range u, eu (Prm.L n p) (v + 1)) +
    h * eu (Prm.L n p) (u + 1)

variable {n p r}

/-- **The grid point of level `l`** in the history of an address. -/
def zAt (a : Fin (width n p r) → ZMod 2) (l : ℕ) : BGrid (Prm.L n p) (fieldDeg n) :=
  (((fieldV a (blk n p r l) (estar (Prm.L n p)) : ℕ) : ZMod (2 ^ estar (Prm.L n p))),
    fun u h => ((fieldV a (blk n p r l + regOff n p u h) (eu (Prm.L n p) (u + 1)) : ℕ) :
      ZMod (2 ^ eu (Prm.L n p) (u + 1))))

/-- The mask of an address. -/
def maskW (a : Fin (width n p r) → ZMod 2) : Fin (KM n p r) → ZMod 2 :=
  fun i => a (Fin.castAdd _ i)

/-- The label word of an address. -/
def labW (a : Fin (width n p r) → ZMod 2) : Fin (Prm.K₁ n p) → ZMod 2 :=
  fun i => bitAt a (pLb n p r + i)

/-- The offset of an address. -/
def offW (a : Fin (width n p r) → ZMod 2) : Fin (Prm.Q n p) :=
  ⟨fieldV a (pO n p r) (Prm.qQ n p), fieldV_lt a _ _⟩

/-- The kind of an address. -/
def kindW (a : Fin (width n p r) → ZMod 2) : Fin 8 :=
  ⟨fieldV a (pC n p r) 3, fieldV_lt a _ _⟩

/-- The depth of an address. -/
def depthW (a : Fin (width n p r) → ZMod 2) : ℕ := fieldV a (pJ n p r) (jW n)

variable (n p r)

/-- **The word of an address** for the evaluator's tree `o` at the top. -/
noncomputable def wordAt (o : PrmB.Tree n p) (a : Fin (width n p r) → ZMod 2) : Fin (KM n p r) → ZMod 2 :=
  wordW (famW n p r) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.d₀ n) (Prm.ok n p).hd0 (Prm.s n)
    (PrmB.RR n p) (zAt a) (fieldV a (pX n p r) (Prm.K₁ n p)) (fieldV a (pM n p r) (Prm.K₁ n p))
    (fieldV a (pA n p r) (Prm.K₁ n p)) (offW a) (labW a) (kindW a) (depthW a) (Prm.J n) o

/-- **The Boolean oracle on wire addresses**: for the input matrix `U_in` with dyadic entries, the
parity of the mask with the word of the address, for the evaluator's tree `PrmB.qEval n p (Prm.inQC n p U_in)` and the
binary coefficient record words; `0` when the depth exceeds `J`. -/
noncomputable def oracleBitWire (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (width n p r) → ZMod 2) : ZMod 2 :=
  if depthW a ≤ Prm.J n then dot (wordAt n p r (PrmB.qEval n p (Prm.inQC n p Uin)) a) (maskW a)
  else 0

/-! ### What the oracle reads -/

variable {n p r}

theorem blk_add_le {l : ℕ} (hlJ : l ≤ Prm.J n) {t : ℕ} (ht : t < gW n p) :
    blk n p r l + t < pH n p r + (Prm.J n + 1 - l) * gW n p := by
  unfold blk
  have : (Prm.J n - l) * gW n p + gW n p = (Prm.J n + 1 - l) * gW n p := by
    rw [show Prm.J n + 1 - l = (Prm.J n - l) + 1 by omega, Nat.succ_mul]
  omega

theorem regOff_add_lt {u : ℕ} (hu : u < Prm.L n p) (h : ℕ) (hh : h < fieldDeg n) {t : ℕ}
    (ht : t < eu (Prm.L n p) (u + 1)) : regOff n p u h + t < gW n p := by
  unfold regOff gW bgridBits
  have e : ∑ v : Fin (Prm.L n p), eu (Prm.L n p) (v + 1) =
      ∑ v ∈ Finset.range (Prm.L n p), eu (Prm.L n p) (v + 1) :=
    Fin.sum_univ_eq_sum_range (fun v => eu (Prm.L n p) (v + 1)) _
  have hs : ∑ v ∈ Finset.range (u + 1), eu (Prm.L n p) (v + 1) ≤
      ∑ v ∈ Finset.range (Prm.L n p), eu (Prm.L n p) (v + 1) :=
    Finset.sum_le_sum_of_subset (fun x hx => by
      simp only [Finset.mem_range] at hx ⊢; omega)
  rw [Finset.sum_range_succ] at hs
  have h1 : h * eu (Prm.L n p) (u + 1) + t < fieldDeg n * eu (Prm.L n p) (u + 1) := by
    have : (h + 1) * eu (Prm.L n p) (u + 1) ≤ fieldDeg n * eu (Prm.L n p) (u + 1) :=
      Nat.mul_le_mul_right _ hh
    rw [Nat.succ_mul] at this
    omega
  rw [e]
  have h2 := Nat.mul_le_mul_left (fieldDeg n) hs
  rw [Nat.mul_add] at h2
  linarith

/-- The grid point of level `l` depends only on its block. -/
theorem zAt_congr {a a' : Fin (width n p r) → ZMod 2} {l : ℕ}
    (h : ∀ t < gW n p, bitAt a (blk n p r l + t) = bitAt a' (blk n p r l + t)) :
    zAt a l = zAt a' l := by
  have hd : estar (Prm.L n p) ≤ gW n p := by unfold gW bgridBits; omega
  have h1 : fieldV a (blk n p r l) (estar (Prm.L n p)) =
      fieldV a' (blk n p r l) (estar (Prm.L n p)) := fieldV_congr fun t h1 h2 => by
    obtain ⟨u, rfl⟩ : ∃ u, t = blk n p r l + u := ⟨t - blk n p r l, by omega⟩
    exact h u (by omega)
  have h2 : ∀ (u : Fin (Prm.L n p)) (hh : Fin (fieldDeg n)),
      fieldV a (blk n p r l + regOff n p u hh) (eu (Prm.L n p) (u + 1)) =
        fieldV a' (blk n p r l + regOff n p u hh) (eu (Prm.L n p) (u + 1)) := fun u hh =>
    fieldV_congr fun t h1 h2 => by
      obtain ⟨v, rfl⟩ : ∃ v, t = blk n p r l + v := ⟨t - blk n p r l, by omega⟩
      exact h v (by
        have := regOff_add_lt (n := n) (p := p) u.2 hh.1 hh.2
          (t := v - regOff n p u hh) (by omega)
        omega)
  unfold zAt
  rw [h1]
  congr 1
  funext u hh
  rw [h2 u hh]

/-- **A site of level `j ≥ 1` does not read the history below `j`**: if two addresses agree on
every bit before the end of the block of level `j` (the mask, the tag, the local field and the
grid points of the levels `J, …, j`), the oracle gives the same bit, whatever the later blocks
hold. -/
theorem oracleBitWire_suffix (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    {a a' : Fin (width n p r) → ZMod 2}
    (h : ∀ t < pH n p r + (Prm.J n + 1 - depthW a) * gW n p, bitAt a t = bitAt a' t) :
    oracleBitWire n p r Uin a = oracleBitWire n p r Uin a' := by
  have hpre : ∀ o k, o + k ≤ pH n p r → fieldV a o k = fieldV a' o k := fun o k hk =>
    fieldV_congr fun t h1 h2 => h t (by omega)
  have hD : depthW a = depthW a' := hpre _ _ (by unfold pH pLb pO pA pM pX pC pJ; omega)
  have hC : kindW a = kindW a' := Fin.ext (hpre _ _ (by unfold pH pLb pO pA pM pX pC; omega))
  have hO : offW a = offW a' := Fin.ext (hpre _ _ (by unfold pH pLb; omega))
  have hL : labW a = labW a' := funext fun i => h _ (by unfold pH; omega)
  have hM : maskW a = maskW a' := funext fun i => by
    have e : ∀ b : Fin (width n p r) → ZMod 2, bitAt b (i : ℕ) = maskW b i := fun b => by
      unfold bitAt maskW
      rw [dite_eq_left (by have := i.2; unfold width; omega)]
      rfl
    rw [← e a, ← e a']
    exact h i (by have := i.2; unfold pH pLb pO pA pM pX pC pJ; omega)
  have hX := hpre (pX n p r) (Prm.K₁ n p) (by unfold pH pLb pO pA pM; omega)
  have hMM := hpre (pM n p r) (Prm.K₁ n p) (by unfold pH pLb pO pA; omega)
  have hA := hpre (pA n p r) (Prm.K₁ n p) (by unfold pH pLb pO; omega)
  unfold oracleBitWire wordAt
  rw [← hD, hC, hO, hL, hM, hX, hMM, hA]
  split_ifs with hJ
  · congr 1
    refine wordW_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Prm.J n) _ fun l _ h2 h3 => ?_
    exact zAt_congr fun t ht => h _ (lt_of_lt_of_le (blk_add_le h3 ht)
      (by
        have : Prm.J n + 1 - l ≤ Prm.J n + 1 - depthW a := by omega
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _))
  · rfl

/-- **The oracle at a terminal address**: at depth `0` the bit is the parity of the mask with the
terminal word of the level-`0` records of the matrix reached along the history of the address. -/
theorem oracleBitWire_term (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (width n p r) → ZMod 2) (h0 : depthW a = 0) :
    oracleBitWire n p r Uin a =
      dot (termW (famW n p r) (Prm.L n p) (Prm.K₁ n p) (Prm.d₀ n) (Prm.ok n p).hd0
        (qTreeB (L := Prm.L n p) RowSelector.onePass (Prm.Q n p) (Prm.prec n p) (Prm.bB n p)
          (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p) (PrmB.Kf n) (Prm.d₀ n) (Prm.ok n p).hd0
          (Prm.s n) 0
          (AddrS.histM (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
            (zAt a) (Prm.J n) (Prm.toTopQ n (Prm.inQC n p Uin)) 0))
        (fieldV a (pX n p r) (Prm.K₁ n p)) (offW a) (labW a) (kindW a)) (maskW a) := by
  unfold oracleBitWire wordAt
  rw [ite_eq_left (by omega)]
  congr 1
  rw [PrmB.qEval, h0, wordW_qTreeB (PrmB.Kf n) (Prm.ok n p).hd0 (famW n p r) (PrmB.RR n p)
    (zAt a) _ _ _ _ _ _ 0 (Prm.J n) (Nat.zero_le _)]
  simp only [wordW, ↓reduceIte]

end OW

end Bin

end Refined

end LinearQuerySynthesis
