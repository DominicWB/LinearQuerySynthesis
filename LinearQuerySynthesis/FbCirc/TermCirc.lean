/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.GateCirc
import LinearQuerySynthesis.FbCirc.Crude
import LinearQuerySynthesis.FbCirc.TermSpec
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The terminal words as a let-program block

`TmC.Term T pr p1 p2 msrc o`: from the register number `r` (word `pr`), the tag fields `⌊τ/8⌋`,
`τ mod 8` (words `p1`, `p2`), the numerators of the matrix of level `0` (expressions `msrc`, at scale
`2^E`) and the mask bits (words `0, 1, …`), the block at position `o` computes the parity of the
complete terminal word of the address with the mask:

* the terminal register `v = r mod c_R(0)`, its column index `⌊v / c_TW⌋`, offset
  `(v mod c_Scr) mod Q` and label word `⌊(v mod c_Scr)/2^{q+K₂+K₁}⌋`, and `[column < d]`;
* the selected column, the masses `X² + Y²`, their prefix sums `P_k` and the floors
  `F_k = ⌊2^q P_k / 2^{2E+2}⌋`;
* the first word: the indicators `[F_k ≤ t < F_{k+1}]` (`F_{d+1} = Q`) and the selected left end,
  length, label code and entry; the second word: the decoded label (`[N < 2d][N even]`, `N/2`) and
  its left end, length and entry;
* the phase residues by two angle blocks, the record indices `k + B(l_d + (Q + 1) l)`, the gate
  fields by two gate field blocks, and the parities of the two complete words with the mask.
-/

namespace LinearQuerySynthesis

namespace TmC

open SLC SLC.WExp Exec FbC

/-- The numbers of the terminal block. -/
structure TPar where
  W : ℕ
  /-- The bits of the register numbers. -/
  A : ℕ
  d : ℕ
  cR0 : ℕ
  cTW : ℕ
  /-- `log₂ c_Scr`. -/
  eSc : ℕ
  /-- `log₂ Q`. -/
  qQ : ℕ
  /-- `q + K₂ + K₁`. -/
  eLb : ℕ
  /-- The scale of the matrix numerators. -/
  E : ℕ
  prec : ℕ
  bB : ℕ
  K₁ : ℕ
  K₂ : ℕ
  Kh : ℕ
  bF : ℕ

namespace TPar

variable (T : TPar)

/-- The precision of the divisions. -/
abbrev tD : ℕ := 2 * T.A + 2

/-- The crude bound exponent of the terminal block. -/
abbrev V0 : ℕ := 2 * T.A + 2 * T.E + 2 * T.qQ + T.eSc + T.bB + T.bF + T.K₁ + T.K₂ + T.Kh + 10

/-- A bound on the sizes of the simple words. -/
abbrev S0 : ℕ := 6 * T.d + 7 * (T.K₁ + T.K₂ + T.Kh + T.bF) + 40


/-! ### The layout of the first words -/

abbrev oC : ℕ := 7 + T.d
abbrev oD : ℕ := 7 + 3 * T.d
abbrev oP : ℕ := 7 + 4 * T.d
abbrev oF : ℕ := 8 + 5 * T.d
abbrev oE : ℕ := 9 + 6 * T.d
abbrev oS1 : ℕ := 10 + 7 * T.d
abbrev oL : ℕ := 16 + 7 * T.d
abbrev oE2 : ℕ := 19 + 7 * T.d
abbrev oS2 : ℕ := 20 + 8 * T.d
abbrev nPre : ℕ := 25 + 8 * T.d

/-- The floor `⌊2^q x / 2^{2E+2}⌋`. -/
def shE (e : WExp) : WExp :=
  if 2 * T.E + 2 ≤ T.qQ then mul e (cst (2 ^ (T.qQ - (2 * T.E + 2))))
  else sar e (2 * T.E + 2 - T.qQ)

/-- The right end of interval `k`: `F_{k+1}`, or `Q` for the failure label. -/
def fNext (o k : ℕ) : WExp := if k < T.d then var (o + T.oF + k + 1) else cst ((2 ^ T.qQ : ℕ) : ℤ)

/-- The code value of label `k`. -/
def codeN (k : ℕ) : ℤ := if k < T.d then 2 * k else 1

/-- The decoding words: `⌊r / c_R(0)⌋`, `v`, the column index, `v mod c_Scr`, the offset, the label
word and `[column < d]`. -/
def segA (pr o u : ℕ) : WExp :=
  if u = 0 then divE (var pr) T.cR0 0 T.tD
  else if u = 1 then sub (var pr) (mul (cst T.cR0) (var o))
  else if u = 2 then divE (var (o + 1)) T.cTW 0 T.tD
  else if u = 3 then sub (var (o + 1)) (mul (cst (2 ^ T.eSc)) (sar (var (o + 1)) T.eSc))
  else if u = 4 then sub (var (o + 3)) (mul (cst (2 ^ T.qQ)) (sar (var (o + 3)) T.qQ))
  else if u = 5 then sar (var (o + 3)) T.eLb
  else geZ T.W (sub (cst ((T.d : ℤ) - 1)) (var (o + 2)))

/-- The indicator of the first word's interval `k`. -/
def eE (o k : ℕ) : WExp :=
  if k < T.d then
    mul (geZ T.W (sub (var (o + 4)) (var (o + T.oF + k))))
      (geZ T.W (sub (sub (var (o + T.oF + k + 1)) (cst 1)) (var (o + 4))))
  else geZ T.W (sub (var (o + 4)) (var (o + T.oF + T.d)))

/-- The selected record of the first word: left end, length, code, entry, `[label ≠ fail]`. -/
def segS1 (o j : ℕ) : WExp :=
  if j = 0 then
    sumE ((List.range (T.d + 1)).map fun k => mul (var (o + T.oE + k)) (var (o + T.oF + k)))
  else if j = 1 then
    sumE ((List.range (T.d + 1)).map fun k =>
      mul (var (o + T.oE + k)) (sub (T.fNext o k) (var (o + T.oF + k))))
  else if j = 2 then
    sumE ((List.range (T.d + 1)).map fun k => mul (var (o + T.oE + k)) (cst (T.codeN k)))
  else if j = 3 then
    sumE ((List.range T.d).map fun k => mul (var (o + T.oE + k)) (var (o + T.oC + 2 * k)))
  else if j = 4 then
    sumE ((List.range T.d).map fun k => mul (var (o + T.oE + k)) (var (o + T.oC + 2 * k + 1)))
  else sub (cst 1) (var (o + T.oE + T.d))

/-- The decoding of the label word: `⌊N/2⌋`, `N mod 2`, `[N < 2d][N even]`. -/
def segL (o j : ℕ) : WExp :=
  if j = 0 then sar (var (o + 5)) 1
  else if j = 1 then sub (var (o + 5)) (mul (cst 2) (var (o + T.oL)))
  else mul (geZ T.W (sub (cst (2 * (T.d : ℤ) - 1)) (var (o + 5)))) (sub (cst 1) (var (o + T.oL + 1)))

/-- The indicator of the second word's label `k`. -/
def fE (o k : ℕ) : WExp :=
  if k < T.d then mul (var (o + T.oL + 2)) (Prm.eqW T.W (cst (k : ℤ)) (var (o + T.oL)))
  else sub (cst 1) (var (o + T.oL + 2))

/-- The selected record of the second word: left end, length, entry, `[label ≠ fail]`. -/
def segS2 (o j : ℕ) : WExp :=
  if j = 0 then
    sumE ((List.range (T.d + 1)).map fun k => mul (var (o + T.oE2 + k)) (var (o + T.oF + k)))
  else if j = 1 then
    sumE ((List.range (T.d + 1)).map fun k =>
      mul (var (o + T.oE2 + k)) (sub (T.fNext o k) (var (o + T.oF + k))))
  else if j = 2 then
    sumE ((List.range T.d).map fun k => mul (var (o + T.oE2 + k)) (var (o + T.oC + 2 * k)))
  else if j = 3 then
    sumE ((List.range T.d).map fun k => mul (var (o + T.oE2 + k)) (var (o + T.oC + 2 * k + 1)))
  else sub (cst 1) (var (o + T.oE2 + T.d))

/-- The entry `(i, q)` of the selected column. -/
def xsE (msrc : ℕ → WExp) (o j : ℕ) : WExp :=
  sumE ((List.range T.d).map fun c => mul (var (o + 7 + c)) (msrc (2 * (j / 2 * T.d + c) + j % 2)))

/-- The mass `X_i² + Y_i²`. -/
def nE (o i : ℕ) : WExp :=
  add (mul (var (o + T.oC + 2 * i)) (var (o + T.oC + 2 * i)))
    (mul (var (o + T.oC + 2 * i + 1)) (var (o + T.oC + 2 * i + 1)))

/-- **The first words of the block.** -/
def preE (pr : ℕ) (msrc : ℕ → WExp) (o u : ℕ) : WExp :=
  if u < 7 then T.segA pr o u
  else if u < T.oC then Prm.eqW T.W (cst ((u - 7 : ℕ) : ℤ)) (var (o + 2))
  else if u < T.oD then T.xsE msrc o (u - T.oC)
  else if u < T.oP then T.nE o (u - T.oD)
  else if u < T.oF then sumE ((List.range (u - T.oP)).map fun i => var (o + T.oD + i))
  else if u < T.oE then T.shE (var (o + T.oP + (u - T.oF)))
  else if u < T.oS1 then T.eE o (u - T.oE)
  else if u < T.oL then T.segS1 o (u - T.oS1)
  else if u < T.oE2 then T.segL o (u - T.oL)
  else if u < T.oS2 then T.fE o (u - T.oE2)
  else T.segS2 o (u - T.oS2)

/-! ### The layout of the blocks -/

abbrev oA1 (o : ℕ) : ℕ := o + T.nPre
abbrev oA2 (o : ℕ) : ℕ := o + T.nPre + AngC.nA T.bB
abbrev oR (o : ℕ) : ℕ := o + T.nPre + 2 * AngC.nA T.bB
abbrev oG1 (o : ℕ) : ℕ := o + T.nPre + 2 * AngC.nA T.bB + 2
abbrev oG2 (o : ℕ) : ℕ := o + T.nPre + 2 * AngC.nA T.bB + 2 + GtC.nG T.qQ T.bF
abbrev oT (o : ℕ) : ℕ := o + T.nPre + 2 * AngC.nA T.bB + 2 + 2 * GtC.nG T.qQ T.bF
abbrev nTerm : ℕ := T.nPre + 2 * AngC.nA T.bB + 2 + 2 * GtC.nG T.qQ T.bF + 3

/-- The index word of an angle block at `oa`. -/
abbrev pIdx (oa : ℕ) : ℕ := oa + 7 + 3 * AngC.nS T.bB

/-- The record index: `[col][label ≠ fail] k + B (l_d + (Q + 1) l)`. -/
def recE (o pnf pidx plen pleft : ℕ) : WExp :=
  add (mul (mul (var (o + 6)) (var pnf)) (var pidx))
    (mul (cst ((2 ^ T.bB : ℕ) : ℤ)) (add (var plen) (mul (cst ((2 ^ T.qQ + 1 : ℕ) : ℤ)) (var pleft))))

/-- The record words. -/
def rE (o u : ℕ) : WExp :=
  if u = 0 then T.recE o (o + T.oS1 + 5) (T.pIdx (T.oA1 o)) (o + T.oS1 + 1) (o + T.oS1)
  else T.recE o (o + T.oS2 + 4) (T.pIdx (T.oA2 o)) (o + T.oS2 + 1) (o + T.oS2)

/-- The bit `m` of the word `pv`. -/
def bitE (pv m : ℕ) : WExp := sub (sar (var pv) m) (mul (cst 2) (sar (var pv) (m + 1)))

/-- `∑_{m < K} bit_m(v) x_{p + m}`. -/
def bitDot (pv p K : ℕ) : WExp :=
  sumE ((List.range K).map fun m => mul (bitE pv m) (var (p + m)))

/-- The parity words and the tag selection. -/
def tE (p1 p2 o u : ℕ) : WExp :=
  if u = 0 then
    add (add (add (bitDot (o + T.oS1 + 2) 0 T.K₁) (bitDot (T.oR o) T.K₁ T.K₂))
      (bitDot (GtC.pH T.qQ (T.oG1 o)) (T.K₁ + T.K₂) T.Kh))
      (bitDot (GtC.pR T.qQ T.bF (T.oG1 o)) (T.K₁ + T.K₂ + T.Kh) T.bF)
  else if u = 1 then
    add (add (bitDot (T.oR o + 1) T.K₁ T.K₂) (bitDot (GtC.pH T.qQ (T.oG2 o)) (T.K₁ + T.K₂) T.Kh))
      (bitDot (GtC.pR T.qQ T.bF (T.oG2 o)) (T.K₁ + T.K₂ + T.Kh) T.bF)
  else
    mul (Prm.eqW T.W (var p1) (cst 0))
      (add (mul (Prm.eqW T.W (var p2) (cst 0)) (var (T.oT o)))
        (mul (Prm.eqW T.W (var p2) (cst 1)) (var (T.oT o + 1))))

/-- **The terminal block.** -/
def Term (pr p1 p2 : ℕ) (msrc : ℕ → WExp) (o : ℕ) : List WExp :=
  List.ofFn (fun u : Fin T.nPre => T.preE pr msrc o u) ++
    AngC.Ang T.W T.prec T.bB (o + T.oS1 + 3) (o + T.oS1 + 4) (T.oA1 o) ++
    AngC.Ang T.W T.prec T.bB (o + T.oS2 + 2) (o + T.oS2 + 3) (T.oA2 o) ++
    List.ofFn (fun u : Fin 2 => T.rE o u) ++
    GtC.Gate T.W T.qQ T.bF (o + T.oS1 + 1) (T.oG1 o) ++
    GtC.Gate T.W T.qQ T.bF (o + T.oS2 + 1) (T.oG2 o) ++
    List.ofFn (fun u : Fin 3 => T.tE p1 p2 o u)

/-- `omega` after unfolding the layout of the terminal block. -/
macro "tomega" : tactic => `(tactic| (try simp only [TPar.oC, TPar.oD, TPar.oP, TPar.oF, TPar.oE,
  TPar.oS1, TPar.oL, TPar.oE2, TPar.oS2, TPar.nPre, TPar.oA1, TPar.oA2, TPar.oR, TPar.oG1,
  TPar.oG2, TPar.oT, TPar.nTerm, TPar.pIdx, TPar.tD, TPar.V0, TPar.S0, AngC.nA, AngC.nS, GtC.nG, GtC.n1, GtC.nC,
  GtC.Ks, GtC.sF, GtC.pF, GtC.pH, GtC.pR, GtC.oS, GtC.oA] at *) <;> omega)

theorem Term_length (pr p1 p2 : ℕ) (msrc : ℕ → WExp) (o : ℕ) :
    (T.Term pr p1 p2 msrc o).length = T.nTerm := by
  simp only [Term, List.length_append, List.length_ofFn, AngC.Ang_length, GtC.Gate_length]
  tomega

/-! ### Well-formedness -/

theorem sumE_vars {l : List WExp} {t : ℕ} (h : ∀ e ∈ l, e.VarsLt t) : (sumE l).VarsLt t :=
  varsLt_sumE l h

theorem preE_vars {pr : ℕ} {msrc : ℕ → WExp} {o : ℕ} (hpr : pr < o) (hm : ∀ j, (msrc j).VarsLt o)
    {u : ℕ} (hu : u < T.nPre) : (T.preE pr msrc o u).VarsLt (o + u) := by
  unfold preE
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  · unfold segA
    split_ifs <;> simp only [VarsLt, geZ, divE, and_true, true_and] <;>
      (repeat' apply And.intro) <;> tomega
  · simp only [VarsLt, Prm.eqW, geZ, and_true, true_and]
    (repeat' apply And.intro) <;> tomega
  · unfold xsE
    apply sumE_vars
    intro e he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    have := List.mem_range.1 hc
    exact ⟨show _ < _ by tomega, (hm _).mono (by tomega)⟩
  · unfold nE
    simp only [VarsLt]
    (repeat' apply And.intro) <;> tomega
  · apply sumE_vars
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    have := List.mem_range.1 hi
    show _ < _
    tomega
  · unfold shE
    split_ifs <;> simp only [VarsLt, and_true] <;> tomega
  · unfold eE
    split_ifs <;> simp only [VarsLt, geZ, and_true, true_and] <;>
      (repeat' apply And.intro) <;> tomega
  · unfold segS1
    split_ifs
    all_goals first
      | (simp only [VarsLt, true_and]; tomega)
      | (apply sumE_vars
         intro e he
         obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
         have := List.mem_range.1 hk
         simp only [VarsLt, fNext, and_true]
         (repeat' apply And.intro)
         all_goals first
           | tomega
           | (split_ifs <;> simp only [VarsLt]; tomega))
  · unfold segL
    split_ifs <;> simp only [VarsLt, geZ, true_and] <;>
      (repeat' apply And.intro) <;> tomega
  · unfold fE
    split_ifs <;> simp only [VarsLt, Prm.eqW, geZ, and_true, true_and] <;>
      (repeat' apply And.intro) <;> tomega
  · unfold segS2
    split_ifs
    all_goals first
      | (simp only [VarsLt, true_and]; tomega)
      | (apply sumE_vars
         intro e he
         obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
         have := List.mem_range.1 hk
         simp only [VarsLt, fNext]
         (repeat' apply And.intro)
         all_goals first
           | tomega
           | (split_ifs <;> simp only [VarsLt]; tomega))

theorem rE_vars {o u : ℕ} (hu : u < 2) : (T.rE o u).VarsLt (T.oR o + u) := by
  unfold rE recE
  split_ifs <;> simp only [VarsLt, true_and] <;> (repeat' apply And.intro) <;> tomega

theorem bitDot_vars {pv p K t : ℕ} (hv : pv < t) (hp : p + K ≤ t) : (bitDot pv p K).VarsLt t := by
  apply varsLt_sumE
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 he
  have := List.mem_range.1 hm
  simp only [bitE, VarsLt, true_and]
  exact ⟨⟨hv, hv⟩, by omega⟩

theorem tE_vars {p1 p2 o u : ℕ} (hp1 : p1 < o) (hp2 : p2 < o)
    (hmask : T.K₁ + T.K₂ + T.Kh + T.bF ≤ o) (hu : u < 3) : (T.tE p1 p2 o u).VarsLt (T.oT o + u) := by
  unfold tE
  split_ifs
  · simp only [VarsLt]
    refine ⟨⟨⟨bitDot_vars (by tomega) (by tomega), bitDot_vars (by tomega) (by tomega)⟩,
      bitDot_vars (by tomega) (by tomega)⟩, bitDot_vars (by tomega) (by tomega)⟩
  · simp only [VarsLt]
    refine ⟨⟨bitDot_vars (by tomega) (by tomega), bitDot_vars (by tomega) (by tomega)⟩,
      bitDot_vars (by tomega) (by tomega)⟩
  · simp only [VarsLt, Prm.eqW, geZ, and_true, true_and]
    (repeat' apply And.intro) <;> tomega

/-- **The terminal block is a let-program.** -/
theorem Term_ok {pr p1 p2 : ℕ} {msrc : ℕ → WExp} {o : ℕ} (hpr : pr < o) (hp1 : p1 < o)
    (hp2 : p2 < o) (hm : ∀ j, (msrc j).VarsLt o) (hmask : T.K₁ + T.K₂ + T.Kh + T.bF ≤ o)
    (hbB : 1 ≤ T.bB) (hbF : 1 ≤ T.bF) : LetsOK (T.Term pr p1 p2 msrc o) o := by
  have _ := hbB  -- not needed by this proof; kept in the statement
  unfold Term
  refine LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append
    (letsOK_ofFn fun u => T.preE_vars hpr hm u.2) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [List.length_ofFn]
    exact FPar.letsOK_eq (AngC.Ang_ok _ _ _ (by tomega) (by tomega)) (by tomega)
  · simp only [List.length_append, List.length_ofFn, AngC.Ang_length]
    exact FPar.letsOK_eq (AngC.Ang_ok _ _ _ (by tomega) (by tomega)) (by tomega)
  · simp only [List.length_append, List.length_ofFn, AngC.Ang_length]
    exact FPar.letsOK_eq (letsOK_ofFn fun u => T.rE_vars u.2) (by tomega)
  · simp only [List.length_append, List.length_ofFn, AngC.Ang_length]
    exact FPar.letsOK_eq (GtC.Gate_ok _ _ _ (by tomega) hbF) (by tomega)
  · simp only [List.length_append, List.length_ofFn, AngC.Ang_length, GtC.Gate_length]
    exact FPar.letsOK_eq (GtC.Gate_ok _ _ _ (by tomega) hbF) (by tomega)
  · simp only [List.length_append, List.length_ofFn, AngC.Ang_length, GtC.Gate_length]
    exact FPar.letsOK_eq (letsOK_ofFn fun u => T.tE_vars hp1 hp2 hmask u.2) (by tomega)

/-! ### The specification -/

/-- The terminal register. -/
def vOf (r : ℕ) : ℕ := r % T.cR0
/-- The column index. -/
def cOf (r : ℕ) : ℕ := T.vOf r / T.cTW
/-- The scratch index `v mod c_Scr`. -/
def scOf (r : ℕ) : ℕ := T.vOf r % 2 ^ T.eSc
/-- The offset. -/
def tOf (r : ℕ) : ℕ := T.scOf r % 2 ^ T.qQ
/-- The value of the label word. -/
def lbOf (r : ℕ) : ℕ := T.scOf r / 2 ^ T.eLb

/-- The entries of the selected column (zero off the matrix). -/
def xsel (Xn : ℕ → ℕ → ℤ) (r i : ℕ) : ℤ := if T.cOf r < T.d then Xn i (T.cOf r) else 0

/-- The masses of the selected column. -/
def msG (Xn Yn : ℕ → ℕ → ℤ) (r : ℕ) (i : Fin T.d) : ℚ :=
  (((T.xsel Xn r i : ℤ) : ℚ) ^ 2 + ((T.xsel Yn r i : ℤ) : ℚ) ^ 2) / 4 ^ (T.E + 1)

/-- The cumulative floors of the selected column. -/
def FF (Xn Yn : ℕ → ℕ → ℤ) (r k : ℕ) : ℕ := TermS.cumF (2 ^ T.qQ) (T.msG Xn Yn r) k

/-- The right end of interval `k`. -/
def FN (Xn Yn : ℕ → ℕ → ℤ) (r k : ℕ) : ℕ := if k < T.d then T.FF Xn Yn r (k + 1) else 2 ^ T.qQ

/-- The prefix sums of the integer masses. -/
def PN (Xn Yn : ℕ → ℕ → ℤ) (r k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, (T.xsel Xn r i ^ 2 + T.xsel Yn r i ^ 2)

/-- The prefix sums of the integer masses, as natural numbers. -/
def PNn (Xn Yn : ℕ → ℕ → ℤ) (r k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, ((T.xsel Xn r i).natAbs ^ 2 + (T.xsel Yn r i).natAbs ^ 2)

/-- The index of the first word's interval: the last `k ≤ d` with `F_k ≤ t`. -/
def k1 (Xn Yn : ℕ → ℕ → ℤ) (r : ℕ) : ℕ := Nat.findGreatest (fun k => T.FF Xn Yn r k ≤ T.tOf r) T.d

/-- The index of the second word's label: `N/2` for a valid label word `N`, else `d`. -/
def k2 (r : ℕ) : ℕ := if T.lbOf r < 2 * T.d ∧ T.lbOf r % 2 = 0 then T.lbOf r / 2 else T.d

/-- The label of index `k`. -/
def lab (k : ℕ) : Fin T.d ⊕ Unit := if h : k < T.d then Sum.inl ⟨k, h⟩ else Sum.inr ()

/-- The phase residues of the selected column. -/
def phG (Xn Yn : ℕ → ℕ → ℤ) (r : ℕ) (i : Fin T.d) : ℕ :=
  if T.cOf r < T.d then
    angleIdx T.prec T.bB ⟨((T.xsel Xn r i : ℤ) : ℚ) / 2 ^ T.E, ((T.xsel Yn r i : ℤ) : ℚ) / 2 ^ T.E⟩
  else 0

theorem PN_eq (Xn Yn : ℕ → ℕ → ℤ) (r k : ℕ) : T.PN Xn Yn r k = (T.PNn Xn Yn r k : ℤ) := by
  unfold PN PNn
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq_abs, sq_abs]

theorem cumM_eq (Xn Yn : ℕ → ℕ → ℤ) (r : ℕ) {k : ℕ} (hk : k ≤ T.d) :
    TermS.cumM (T.msG Xn Yn r) k = (T.PNn Xn Yn r k : ℚ) / 4 ^ (T.E + 1) := by
  unfold TermS.cumM PNn
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < T.d := by have := Finset.mem_range.1 hi; omega
  unfold TermS.msN msG
  rw [dite_eq_left hi']
  push_cast
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, sq_abs, sq_abs]

theorem FF_eq (Xn Yn : ℕ → ℕ → ℤ) (r : ℕ) {k : ℕ} (hk : k ≤ T.d) :
    T.FF Xn Yn r k = T.PNn Xn Yn r k * 2 ^ T.qQ / 2 ^ (2 * T.E + 2) := by
  unfold FF TermS.cumF
  rw [T.cumM_eq Xn Yn r hk]
  have e : ((2 ^ T.qQ : ℕ) : ℚ) * ((T.PNn Xn Yn r k : ℚ) / 4 ^ (T.E + 1)) =
      ((T.PNn Xn Yn r k * 2 ^ T.qQ : ℕ) : ℚ) / ((2 ^ (2 * T.E + 2) : ℕ) : ℚ) := by
    push_cast
    rw [show (4 : ℚ) ^ (T.E + 1) = 2 ^ (2 * T.E + 2) by
      rw [show 2 * T.E + 2 = 2 * (T.E + 1) by ring, pow_mul]; norm_num]
    ring
  rw [e, Nat.floor_div_eq_div]

theorem FF_mono (Xn Yn : ℕ → ℕ → ℤ) (r : ℕ) : Monotone (T.FF Xn Yn r) :=
  TermS.cumF_mono _ (fun i => by
    unfold msG; positivity)

theorem FF_zero (Xn Yn : ℕ → ℕ → ℤ) (r : ℕ) : T.FF Xn Yn r 0 = 0 := TermS.cumF_zero _ _

/-- **The interval of the first word's index** contains the offset. -/
theorem k1_spec (Xn Yn : ℕ → ℕ → ℤ) (r : ℕ) (htQ : T.tOf r < 2 ^ T.qQ) :
    T.k1 Xn Yn r ≤ T.d ∧ T.FF Xn Yn r (T.k1 Xn Yn r) ≤ T.tOf r ∧
      T.tOf r < T.FN Xn Yn r (T.k1 Xn Yn r) := by
  refine ⟨Nat.findGreatest_le _, Nat.findGreatest_spec (P := fun k => T.FF Xn Yn r k ≤ T.tOf r)
    (m := 0) (Nat.zero_le _) (by show T.FF Xn Yn r 0 ≤ T.tOf r; rw [T.FF_zero]; exact Nat.zero_le _), ?_⟩
  unfold FN
  split_ifs with h
  · have := Nat.findGreatest_is_greatest (P := fun k => T.FF Xn Yn r k ≤ T.tOf r)
      (Nat.lt_succ_self (T.k1 Xn Yn r)) h
    exact not_le.1 this
  · exact htQ

/-- **The first word's index is unique.** -/
theorem k1_unique (Xn Yn : ℕ → ℕ → ℤ) (r : ℕ) (htQ : T.tOf r < 2 ^ T.qQ) {j : ℕ} (hj : j ≤ T.d)
    (h1 : T.FF Xn Yn r j ≤ T.tOf r) (h2 : T.tOf r < T.FN Xn Yn r j) : j = T.k1 Xn Yn r := by
  obtain ⟨hk, hk1, hk2⟩ := T.k1_spec Xn Yn r htQ
  have hm := T.FF_mono Xn Yn r
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · -- j < k1
    have hjd : j < T.d := by omega
    unfold FN at h2
    rw [ite_eq_left hjd] at h2
    have := hm (show j + 1 ≤ T.k1 Xn Yn r by omega)
    omega
  · have hkd : T.k1 Xn Yn r < T.d := by omega
    unfold FN at hk2
    rw [ite_eq_left hkd] at hk2
    have := hm (show T.k1 Xn Yn r + 1 ≤ j by omega)
    omega

theorem lab_lt {k : ℕ} (hk : k < T.d) : T.lab k = Sum.inl ⟨k, hk⟩ := by
  unfold lab; rw [dite_eq_left hk]

theorem lab_d : T.lab T.d = Sum.inr () := by
  unfold lab; rw [dite_eq_right (lt_irrefl _)]

theorem leftOf_lab (Xn Yn : ℕ → ℕ → ℤ) (r : ℕ) {k : ℕ} (hk : k ≤ T.d) :
    TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab k) = T.FF Xn Yn r k := by
  rcases Nat.lt_or_ge k T.d with h | h
  · rw [T.lab_lt h]; rfl
  · rw [show k = T.d by omega, T.lab_d]; rfl

theorem lenOf_lab (Xn Yn : ℕ → ℕ → ℤ) (r : ℕ) {k : ℕ} (hk : k ≤ T.d) :
    TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab k) = T.FN Xn Yn r k - T.FF Xn Yn r k := by
  rcases Nat.lt_or_ge k T.d with h | h
  · rw [T.lab_lt h]; unfold FN; rw [ite_eq_left h]; rfl
  · rw [show k = T.d by omega, T.lab_d]; unfold FN; rw [ite_eq_right (lt_irrefl _)]; rfl

theorem codeOf_lab {k : ℕ} (hk : k ≤ T.d) : (TermS.codeOf (T.lab k) : ℤ) = T.codeN k := by
  rcases Nat.lt_or_ge k T.d with h | h
  · rw [T.lab_lt h]; unfold codeN; rw [ite_eq_left h]; simp [TermS.codeOf]
  · rw [show k = T.d by omega, T.lab_d]; unfold codeN; rw [ite_eq_right (lt_irrefl _)]; rfl

theorem k1_le (Xn Yn : ℕ → ℕ → ℤ) (r : ℕ) : T.k1 Xn Yn r ≤ T.d := Nat.findGreatest_le _

/-- One-hot sums. -/
theorem sel_sum {n k : ℕ} (hk : k < n) (e g : ℕ → ℤ) (he : ∀ j < n, e j = if j = k then 1 else 0) :
    ∑ j ∈ Finset.range n, e j * g j = g k := by
  rw [Finset.sum_eq_single k (fun j hj hne => by rw [he j (Finset.mem_range.1 hj), ite_eq_right hne]; ring)
    (fun h => absurd (Finset.mem_range.2 hk) h), he k hk, ite_eq_left rfl, one_mul]

theorem sel_sum' {n k : ℕ} (e g : ℕ → ℤ) (he : ∀ j < n, e j = if j = k then 1 else 0) :
    ∑ j ∈ Finset.range n, e j * g j = if k < n then g k else 0 := by
  split_ifs with hk
  · exact sel_sum hk e g he
  · exact Finset.sum_eq_zero fun j hj => by
      rw [he j (Finset.mem_range.1 hj), ite_eq_right (by have := Finset.mem_range.1 hj; omega)]; ring

/-- `∑_{m < K} bit_m(v) G(p + m)`. -/
def bsum (G : ℕ → ℤ) (v p K : ℕ) : ℤ := ∑ m ∈ Finset.range K, ((v / 2 ^ m % 2 : ℕ) : ℤ) * G (p + m)

theorem lab_k2_lt {r : ℕ} (h : T.lbOf r < 2 * T.d ∧ T.lbOf r % 2 = 0) : T.k2 r < T.d := by
  unfold k2; rw [ite_eq_left h]; omega

theorem k2_le (r : ℕ) : T.k2 r ≤ T.d := by
  unfold k2; split_ifs with h
  · omega
  · exact le_rfl

theorem size_bitDot (pv p K : ℕ) : (bitDot pv p K).size ≤ 7 * K + 1 := by
  have := SelC.Par.size_sumE_range (m := K) (c := 6) (f := fun m => mul (bitE pv m) (var (p + m)))
    (fun i _ => by simp [bitE, size])
  unfold bitDot; omega

theorem size_preE {pr : ℕ} {msrc : ℕ → WExp} {o u : ℕ} (hm : ∀ j, (msrc j).size ≤ 1) :
    (T.preE pr msrc o u).size ≤ T.S0 := by
  have hsum : ∀ (n c : ℕ) (f : ℕ → WExp), (∀ i < n, (f i).size ≤ c) →
      (sumE ((List.range n).map f)).size ≤ n * (c + 1) + 1 :=
    fun n c f h => SelC.Par.size_sumE_range h
  unfold preE
  split_ifs
  · unfold segA
    split_ifs <;> simp only [size, size_geZ, divE] <;> tomega
  · simp only [Prm.eqW, size, size_geZ]; tomega
  · unfold xsE
    have hterm : ∀ i < T.d, (mul (var (o + 7 + i))
        (msrc (2 * ((u - T.oC) / 2 * T.d + i) + (u - T.oC) % 2))).size ≤ 2 := fun i _ => by
      have := hm (2 * ((u - T.oC) / 2 * T.d + i) + (u - T.oC) % 2)
      simp only [size]
      omega
    have := hsum T.d 2 _ hterm
    have h2 : T.d * (2 + 1) + 1 ≤ T.S0 := by tomega
    omega
  · unfold nE; simp only [size]; tomega
  · have := hsum (u - T.oP) 0 (fun i => var (o + T.oD + i)) (fun i _ => by simp [size])
    have : (u - T.oP) * (0 + 1) + 1 ≤ T.S0 := by tomega
    omega
  · unfold shE; split_ifs <;> simp only [size] <;> tomega
  · unfold eE; split_ifs <;> simp only [size, size_geZ] <;> tomega
  · unfold segS1
    split_ifs
    · have := hsum (T.d + 1) 1 (fun k => mul (var (o + T.oE + k)) (var (o + T.oF + k)))
        (fun i _ => by simp [size])
      have : (T.d + 1) * (1 + 1) + 1 ≤ T.S0 := by tomega
      omega
    · have := hsum (T.d + 1) 3 (fun k => mul (var (o + T.oE + k)) (sub (T.fNext o k)
        (var (o + T.oF + k)))) (fun i _ => by
          simp only [size, fNext]; split_ifs <;> simp only [size] <;> omega)
      have : (T.d + 1) * (3 + 1) + 1 ≤ T.S0 := by tomega
      omega
    · have := hsum (T.d + 1) 2 (fun k => mul (var (o + T.oE + k)) (cst (T.codeN k)))
        (fun i _ => by simp [size])
      have : (T.d + 1) * (2 + 1) + 1 ≤ T.S0 := by tomega
      omega
    · have := hsum T.d 1 (fun k => mul (var (o + T.oE + k)) (var (o + T.oC + 2 * k)))
        (fun i _ => by simp [size])
      have : T.d * (1 + 1) + 1 ≤ T.S0 := by tomega
      omega
    · have := hsum T.d 1 (fun k => mul (var (o + T.oE + k)) (var (o + T.oC + 2 * k + 1)))
        (fun i _ => by simp [size])
      have : T.d * (1 + 1) + 1 ≤ T.S0 := by tomega
      omega
    · simp only [size]; tomega
  · unfold segL; split_ifs <;> simp only [size, size_geZ] <;> tomega
  · unfold fE; split_ifs <;> simp only [size, size_geZ, Prm.eqW] <;> tomega
  · unfold segS2
    split_ifs
    · have := hsum (T.d + 1) 1 (fun k => mul (var (o + T.oE2 + k)) (var (o + T.oF + k)))
        (fun i _ => by simp [size])
      have : (T.d + 1) * (1 + 1) + 1 ≤ T.S0 := by tomega
      omega
    · have := hsum (T.d + 1) 3 (fun k => mul (var (o + T.oE2 + k)) (sub (T.fNext o k)
        (var (o + T.oF + k)))) (fun i _ => by
          simp only [size, fNext]; split_ifs <;> simp only [size] <;> omega)
      have : (T.d + 1) * (3 + 1) + 1 ≤ T.S0 := by tomega
      omega
    · have := hsum T.d 1 (fun k => mul (var (o + T.oE2 + k)) (var (o + T.oC + 2 * k)))
        (fun i _ => by simp [size])
      have : T.d * (1 + 1) + 1 ≤ T.S0 := by tomega
      omega
    · have := hsum T.d 1 (fun k => mul (var (o + T.oE2 + k)) (var (o + T.oC + 2 * k + 1)))
        (fun i _ => by simp [size])
      have : T.d * (1 + 1) + 1 ≤ T.S0 := by tomega
      omega
    · simp only [size]; tomega

theorem size_rE (o u : ℕ) : (T.rE o u).size ≤ T.S0 := by
  unfold rE recE; split_ifs <;> simp only [size] <;> tomega

theorem size_tE (p1 p2 o u : ℕ) (hd : 1 ≤ T.d) : (T.tE p1 p2 o u).size ≤ T.S0 := by
  unfold tE
  split_ifs
  · have h1 := size_bitDot (o + T.oS1 + 2) 0 T.K₁
    have h2 := size_bitDot (T.oR o) T.K₁ T.K₂
    have h3 := size_bitDot (GtC.pH T.qQ (T.oG1 o)) (T.K₁ + T.K₂) T.Kh
    have h4 := size_bitDot (GtC.pR T.qQ T.bF (T.oG1 o)) (T.K₁ + T.K₂ + T.Kh) T.bF
    simp only [size]; tomega
  · have h2 := size_bitDot (T.oR o + 1) T.K₁ T.K₂
    have h3 := size_bitDot (GtC.pH T.qQ (T.oG2 o)) (T.K₁ + T.K₂) T.Kh
    have h4 := size_bitDot (GtC.pR T.qQ T.bF (T.oG2 o)) (T.K₁ + T.K₂ + T.Kh) T.bF
    simp only [size]; tomega
  · simp only [Prm.eqW, size, size_geZ]; tomega

set_option maxHeartbeats 1600000 in
/-- The first words are small or sums of at most `d + 1` small terms. -/
theorem pre_shape {pr : ℕ} {msrc : ℕ → WExp} {o u : ℕ} (hm : ∀ j, (msrc j).size ≤ 1) :
    (T.preE pr msrc o u).size ≤ 40 ∨ ∃ l : List WExp, T.preE pr msrc o u = sumE l ∧
      l.length ≤ T.d + 1 ∧ ∀ e ∈ l, e.size ≤ 3 := by
  unfold preE
  split_ifs
  · left; unfold segA; split_ifs <;> simp only [size, size_geZ, divE] <;> omega
  · left; simp only [Prm.eqW, size, size_geZ]; omega
  · right
    refine ⟨_, rfl, by simp, fun e he => ?_⟩
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 he
    simp only [size]
    have := hm (2 * ((u - T.oC) / 2 * T.d + c) + (u - T.oC) % 2)
    omega
  · left; unfold nE; simp only [size]; omega
  · right
    refine ⟨_, rfl, by simp; tomega, fun e he => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 he
    simp [size]
  · left; unfold shE; split_ifs <;> simp only [size] <;> omega
  · left; unfold eE; split_ifs <;> simp only [size, size_geZ] <;> omega
  · unfold segS1
    split_ifs
    · right; refine ⟨_, rfl, by simp, fun e he => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 he; simp [size]
    · right; refine ⟨_, rfl, by simp, fun e he => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 he
      simp only [size, fNext]; split_ifs <;> simp only [size] <;> omega
    · right; refine ⟨_, rfl, by simp, fun e he => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 he; simp [size]
    · right; refine ⟨_, rfl, by simp, fun e he => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 he; simp [size]
    · right; refine ⟨_, rfl, by simp, fun e he => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 he; simp [size]
    · left; simp only [size]; omega
  · left; unfold segL; split_ifs <;> simp only [size, size_geZ] <;> omega
  · left; unfold fE; split_ifs <;> simp only [size, size_geZ, Prm.eqW] <;> omega
  · unfold segS2
    split_ifs
    · right; refine ⟨_, rfl, by simp, fun e he => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 he; simp [size]
    · right; refine ⟨_, rfl, by simp, fun e he => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 he
      simp only [size, fNext]; split_ifs <;> simp only [size] <;> omega
    · right; refine ⟨_, rfl, by simp, fun e he => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 he; simp [size]
    · right; refine ⟨_, rfl, by simp, fun e he => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 he; simp [size]
    · left; simp only [size]; omega

/-- **The inputs of the terminal block.** -/
structure TIn (pr p1 p2 : ℕ) (msrc : ℕ → WExp) (o : ℕ) (G : ℕ → ℤ) (r : ℕ)
    (Xn Yn : ℕ → ℕ → ℤ) : Prop where
  fix : IsFix (T.Term pr p1 p2 msrc o) G o
  hr : G pr = (r : ℤ)
  hrA : r < 2 ^ T.A
  hcR : 0 < T.cR0
  hcRA : T.cR0 ≤ 2 ^ T.A
  hcT : 0 < T.cTW
  hcTA : T.cTW ≤ 2 ^ T.A
  hdA : T.d ≤ 2 ^ T.A
  hd : 1 ≤ T.d
  hX : ∀ i c, i < T.d → c < T.d → (msrc (2 * (i * T.d + c))).eval G = Xn i c
  hY : ∀ i c, i < T.d → c < T.d → (msrc (2 * (i * T.d + c) + 1)).eval G = Yn i c
  hXb : ∀ i c, i < T.d → c < T.d → (Xn i c).natAbs ≤ 2 ^ (T.E + 1)
  hYb : ∀ i c, i < T.d → c < T.d → (Yn i c).natAbs ≤ 2 ^ (T.E + 1)
  hS : T.FF Xn Yn r T.d ≤ 2 ^ T.qQ
  hWa : T.A + T.qQ + 4 < T.W - 1
  hprec : 7 ≤ T.prec
  hbB : 1 ≤ T.bB
  hWang : 2 * (T.E + 1) + (T.prec + 3) * (T.bB + 1) + 8 < T.W - 1
  hbF : 1 ≤ T.bF
  hWgate : 3 * GtC.Ks T.qQ T.bF + (GtC.pF T.bF + 3) * (T.bF + 1) + 8 < T.W - 1
  hp1 : 0 ≤ G p1 ∧ G p1 ≤ 2 ^ T.A
  hp2 : 0 ≤ G p2 ∧ G p2 ≤ 2 ^ T.A
  hmask : ∀ m < T.K₁ + T.K₂ + T.Kh + T.bF, 0 ≤ G m ∧ G m ≤ 1
  hmC : ∀ j < 2 * (T.d * T.d), (msrc j).CBd (fun u => (G u).natAbs) (T.E + 1)
  hmS : ∀ j, (msrc j).size ≤ 1
  hWc : 41 * T.V0 + T.d + T.K₁ + T.K₂ + T.Kh + T.bF + 10 < T.W - 1

namespace TIn

variable {T} {pr p1 p2 : ℕ} {msrc : ℕ → WExp} {o : ℕ} {G : ℕ → ℤ} {r : ℕ} {Xn Yn : ℕ → ℕ → ℤ}
  (S : T.TIn pr p1 p2 msrc o G r Xn Yn)
include S

theorem fixPre : IsFix (List.ofFn fun u : Fin T.nPre => T.preE pr msrc o u) G o :=
  S.fix.left.left.left.left.left.left

theorem atP {u v : ℕ} (hu : u < T.nPre) (hv : v = o + u) : G v = (T.preE pr msrc o u).eval G := by
  subst hv; exact S.fixPre.ofFn ⟨u, hu⟩

theorem inR {x : ℤ} (h : x.natAbs ≤ 2 ^ (T.A + 2) + 2 ^ (T.qQ + 2)) : InRange T.W x := by
  have hW := S.hWa
  have h1 : 2 ^ (T.A + 2) ≤ 2 ^ (T.W - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (T.qQ + 2) ≤ 2 ^ (T.W - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : 2 ^ (T.W - 1) = 4 * 2 ^ (T.W - 3) := by
    rw [show T.W - 1 = T.W - 3 + 2 by omega, pow_add]; ring
  have h3 : (x.natAbs : ℤ) < 2 ^ (T.W - 1) := by
    have : x.natAbs < 2 ^ (T.W - 1) := by
      have := Nat.one_le_two_pow (n := T.W - 3)
      omega
    exact_mod_cast this
  rw [Int.natCast_natAbs] at h3
  constructor
  · have := neg_abs_le x; linarith
  · exact lt_of_le_of_lt (le_abs_self x) h3

theorem nab (a b : ℤ) : (a - b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_sub_le a b

theorem inRb {x : ℤ} (h1 : -((2 ^ (T.A + 2) + 2 ^ (T.qQ + 2) : ℕ) : ℤ) ≤ x)
    (h2 : x ≤ ((2 ^ (T.A + 2) + 2 ^ (T.qQ + 2) : ℕ) : ℤ)) : InRange T.W x :=
  S.inR (by omega)

theorem bA : ((2 ^ T.A : ℕ) : ℤ) ≤ ((2 ^ (T.A + 2) + 2 ^ (T.qQ + 2) : ℕ) : ℤ) := by
  exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_add_right _ _)

theorem pA : 2 ^ T.A + 1 + 2 ^ T.A ≤ 2 ^ (T.A + 2) := by
  rw [pow_add]; have := Nat.one_le_two_pow (n := T.A); omega

theorem divE_nat {u N m : ℕ} (hG : G u = (N : ℤ)) (hN : N < 2 ^ T.A) (hm : 0 < m)
    (hmA : m ≤ 2 ^ T.A) : (divE (var u) m 0 T.tD).eval G = ((N / m : ℕ) : ℤ) := by
  have ht : m * 2 ^ T.A ≤ 2 ^ T.tD := by
    have : 2 ^ T.tD = 2 ^ T.A * 2 ^ T.A * 4 := by
      rw [show T.tD = T.A + T.A + 2 by unfold tD; ring, pow_add, pow_add]; norm_num
    rw [this]
    calc m * 2 ^ T.A ≤ 2 ^ T.A * 2 ^ T.A := Nat.mul_le_mul_right _ hmA
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by norm_num)
  rw [eval_divE G (var u) (Q := T.A) hm (by simp [eval, hG]) (by simp [eval, hG]; exact_mod_cast hN) ht]
  simp only [eval, hG]
  push_cast; rfl

/-! #### The decoding -/

theorem q0_val : G o = ((r / T.cR0 : ℕ) : ℤ) := by
  rw [S.atP (u := 0) (by tomega) (by ring), preE, ite_eq_left (by tomega), segA, ite_eq_left rfl]
  exact S.divE_nat S.hr S.hrA S.hcR S.hcRA

theorem v_val : G (o + 1) = (T.vOf r : ℤ) := by
  rw [S.atP (u := 1) (by tomega) rfl, preE, ite_eq_left (by tomega), segA, ite_eq_right (by tomega),
    ite_eq_left rfl]
  simp only [eval, S.hr, S.q0_val]
  rw [Prm.sub_mul_div]; rfl

theorem vOf_lt : T.vOf r < 2 ^ T.A := (Nat.mod_le _ _).trans_lt S.hrA

theorem c_val : G (o + 2) = (T.cOf r : ℤ) := by
  rw [S.atP (u := 2) (by tomega) rfl, preE, ite_eq_left (by tomega), segA, ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_left rfl]
  exact S.divE_nat S.v_val S.vOf_lt S.hcT S.hcTA

theorem cOf_le : T.cOf r ≤ 2 ^ T.A := (Nat.div_le_self _ _).trans S.vOf_lt.le

theorem sc_val : G (o + 3) = (T.scOf r : ℤ) := by
  rw [S.atP (u := 3) (by tomega) rfl, preE, ite_eq_left (by tomega), segA, ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_left rfl]
  simp only [eval, S.v_val]
  rw [Prm.cast_div_pow, show ((2 : ℤ) ^ T.eSc) = ((2 ^ T.eSc : ℕ) : ℤ) by push_cast; rfl,
    Prm.sub_mul_div]; rfl

theorem t_val : G (o + 4) = (T.tOf r : ℤ) := by
  rw [S.atP (u := 4) (by tomega) rfl, preE, ite_eq_left (by tomega), segA, ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_left rfl]
  simp only [eval, S.sc_val]
  rw [Prm.cast_div_pow, show ((2 : ℤ) ^ T.qQ) = ((2 ^ T.qQ : ℕ) : ℤ) by push_cast; rfl,
    Prm.sub_mul_div]; rfl

theorem tOf_lt : T.tOf r < 2 ^ T.qQ := Nat.mod_lt _ (by positivity)

theorem lb_val : G (o + 5) = (T.lbOf r : ℤ) := by
  rw [S.atP (u := 5) (by tomega) rfl, preE, ite_eq_left (by tomega), segA, ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_left rfl]
  simp only [eval, S.sc_val]
  rw [Prm.cast_div_pow]; rfl

theorem lbOf_le : T.lbOf r ≤ 2 ^ T.A :=
  (Nat.div_le_self _ _).trans ((Nat.mod_le _ _).trans S.vOf_lt.le)

theorem cv_val : G (o + 6) = if T.cOf r < T.d then 1 else 0 := by
  rw [S.atP (u := 6) (by tomega) rfl, preE, ite_eq_left (by tomega), segA, ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega)]
  have hev : (sub (cst ((T.d : ℤ) - 1)) (var (o + 2))).eval G = (T.d : ℤ) - 1 - T.cOf r := by
    simp only [eval, S.c_val]
  have hR : InRange T.W ((sub (cst ((T.d : ℤ) - 1)) (var (o + 2))).eval G) := by
    rw [hev]
    have h1 : ((T.cOf r : ℕ) : ℤ) ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast S.cOf_le
    have h2 : ((T.d : ℕ) : ℤ) ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast S.hdA
    have h3 := S.bA
    have h4 : (1 : ℤ) ≤ T.d := by exact_mod_cast S.hd
    exact S.inRb (by omega) (by omega)
  by_cases hc : T.cOf r < T.d
  · rw [ite_eq_left hc, AngC.geZ_one hR (by rw [hev]; omega)]
  · rw [ite_eq_right hc, AngC.geZ_zero hR (by rw [hev]; omega)]

/-! #### The selected column and its masses -/

theorem eqv {x y : WExp} {a b : ℤ} (ha : x.eval G = a) (hb : y.eval G = b)
    (h : (a - b).natAbs ≤ 2 ^ (T.A + 2) + 2 ^ (T.qQ + 2)) :
    (Prm.eqW T.W x y).eval G = if a = b then 1 else 0 := by
  rw [Prm.eval_eqW (by rw [ha, hb]; exact S.inR h) (by rw [ha, hb]; apply S.inR; omega), ha, hb]

theorem eq_val {c : ℕ} (hc : c < T.d) : G (o + 7 + c) = if c = T.cOf r then 1 else 0 := by
  rw [S.atP (u := 7 + c) (by tomega) (by ring), preE, ite_eq_right (by tomega), ite_eq_left (by tomega)]
  have h1 : ((T.cOf r : ℕ) : ℤ) ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast S.cOf_le
  have h2 : ((T.d : ℕ) : ℤ) ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast S.hdA
  have h3 := S.bA
  have hc' : (((7 + c - 7 : ℕ) : ℤ)) < T.d := by
    rw [show 7 + c - 7 = c by omega]; exact_mod_cast hc
  rw [Prm.eval_eqW (by simp only [eval]; rw [S.c_val]; exact S.inRb (by omega) (by omega))
    (by simp only [eval]; rw [S.c_val]; exact S.inRb (by omega) (by omega))]
  simp only [eval, S.c_val, show 7 + c - 7 = c by omega, Nat.cast_inj]

theorem xs_val {i q : ℕ} (hi : i < T.d) (hq : q < 2) :
    G (o + T.oC + (2 * i + q)) = T.xsel (if q = 0 then Xn else Yn) r i := by
  rw [S.atP (u := T.oC + (2 * i + q)) (by tomega) (by ring), preE, ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_left (by tomega), show T.oC + (2 * i + q) - T.oC = 2 * i + q by omega,
    xsE, eval_sumE, List.map_map, SelC.listSum_range]
  have hdiv : (2 * i + q) / 2 = i := by omega
  have hmod : (2 * i + q) % 2 = q := by omega
  simp only [hdiv, hmod, Function.comp, eval]
  have e : ∀ c ∈ Finset.range T.d, G (o + 7 + c) * (msrc (2 * (i * T.d + c) + q)).eval G =
      if c = T.cOf r then (if q = 0 then Xn else Yn) i c else 0 := by
    intro c hc
    have hc' := Finset.mem_range.1 hc
    rw [S.eq_val hc']
    have hv : (msrc (2 * (i * T.d + c) + q)).eval G = (if q = 0 then Xn else Yn) i c := by
      rcases (show q = 0 ∨ q = 1 by omega) with h | h
      · subst h; simpa using S.hX i c hi hc'
      · subst h; simpa using S.hY i c hi hc'
    rw [hv]; split_ifs <;> simp
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq' (Finset.range T.d) (T.cOf r)]
  unfold xsel
  simp only [Finset.mem_range]

theorem x_val {i : ℕ} (hi : i < T.d) : G (o + T.oC + 2 * i) = T.xsel Xn r i := by
  have := S.xs_val (q := 0) hi (by norm_num)
  simpa using this

theorem y_val {i : ℕ} (hi : i < T.d) : G (o + T.oC + 2 * i + 1) = T.xsel Yn r i := by
  have := S.xs_val (q := 1) hi (by norm_num)
  simpa [Nat.add_assoc] using this

theorem n_val {i : ℕ} (hi : i < T.d) :
    G (o + T.oD + i) = T.xsel Xn r i ^ 2 + T.xsel Yn r i ^ 2 := by
  rw [S.atP (u := T.oD + i) (by tomega) (by ring), preE, ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_left (by tomega), show T.oD + i - T.oD = i by omega, nE]
  simp only [eval]
  rw [S.x_val hi, S.y_val hi]
  ring

theorem p_val {k : ℕ} (hk : k ≤ T.d) : G (o + T.oP + k) = T.PN Xn Yn r k := by
  rw [S.atP (u := T.oP + k) (by tomega) (by ring), preE, ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_left (by tomega), show T.oP + k - T.oP = k by omega,
    eval_sumE, List.map_map, SelC.listSum_range]
  unfold PN
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  simp only [Function.comp, eval]
  rw [S.n_val (by tomega)]

/-! #### The floors and the first word -/

theorem PNn_le_S (k : ℕ) (hk : k ≤ T.d) : T.FF Xn Yn r k ≤ 2 ^ T.qQ :=
  (T.FF_mono Xn Yn r hk).trans S.hS

theorem f_val {k : ℕ} (hk : k ≤ T.d) : G (o + T.oF + k) = (T.FF Xn Yn r k : ℤ) := by
  rw [S.atP (u := T.oF + k) (by tomega) (by ring), preE, ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_left (by tomega),
    show T.oF + k - T.oF = k by omega, T.FF_eq Xn Yn r hk]
  unfold shE
  have hP : G (o + T.oP + k) = ((T.PNn Xn Yn r k : ℕ) : ℤ) := by rw [S.p_val hk, T.PN_eq]
  split_ifs with h
  · simp only [eval, hP]
    have e : T.PNn Xn Yn r k * 2 ^ T.qQ / 2 ^ (2 * T.E + 2) =
        T.PNn Xn Yn r k * 2 ^ (T.qQ - (2 * T.E + 2)) := by
      rw [show 2 ^ T.qQ = 2 ^ (T.qQ - (2 * T.E + 2)) * 2 ^ (2 * T.E + 2) by
        rw [← pow_add]; congr 1; omega, ← Nat.mul_assoc,
        Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    rw [e]; push_cast; ring
  · simp only [eval, hP]
    rw [Prm.cast_div_pow]
    congr 1
    rw [show 2 ^ (2 * T.E + 2) = 2 ^ T.qQ * 2 ^ (2 * T.E + 2 - T.qQ) by
      rw [← pow_add]; congr 1; omega, Nat.mul_comm (2 ^ T.qQ),
      Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]

theorem fn_val {k : ℕ} (hk : k ≤ T.d) : (T.fNext o k).eval G = (T.FN Xn Yn r k : ℤ) := by
  have _ := hk  -- not needed by this proof; kept in the statement
  unfold fNext FN
  split_ifs with h
  · simp only [eval]; rw [show o + T.oF + k + 1 = o + T.oF + (k + 1) by ring, S.f_val (by omega)]
  · rfl

theorem bQ : ((2 ^ T.qQ : ℕ) : ℤ) + 1 ≤ ((2 ^ (T.A + 2) + 2 ^ (T.qQ + 2) : ℕ) : ℤ) := by
  have : 2 ^ T.qQ + 1 ≤ 2 ^ (T.A + 2) + 2 ^ (T.qQ + 2) := by
    have e : 2 ^ (T.qQ + 2) = 4 * 2 ^ T.qQ := by rw [pow_add]; ring
    have := Nat.one_le_two_pow (n := T.A + 2); omega
  exact_mod_cast this

/-- **The indicators of the first word.** -/
theorem e_val {k : ℕ} (hk : k ≤ T.d) :
    G (o + T.oE + k) = if T.FF Xn Yn r k ≤ T.tOf r ∧ T.tOf r < T.FN Xn Yn r k then 1 else 0 := by
  rw [S.atP (u := T.oE + k) (by tomega) (by ring), preE, ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_left (by tomega), show T.oE + k - T.oE = k by omega]
  have ht := S.tOf_lt
  have hb := S.bQ
  have hFk := S.PNn_le_S k hk
  have htc : ((T.tOf r : ℕ) : ℤ) < ((2 ^ T.qQ : ℕ) : ℤ) := by exact_mod_cast ht
  have hFc : ((T.FF Xn Yn r k : ℕ) : ℤ) ≤ ((2 ^ T.qQ : ℕ) : ℤ) := by exact_mod_cast hFk
  have hev1 : (sub (var (o + 4)) (var (o + T.oF + k))).eval G =
      (T.tOf r : ℤ) - T.FF Xn Yn r k := by simp only [eval, S.t_val, S.f_val hk]
  have hR1 : InRange T.W ((sub (var (o + 4)) (var (o + T.oF + k))).eval G) := by
    rw [hev1]; exact S.inRb (by omega) (by omega)
  unfold eE
  by_cases hkd : k < T.d
  · rw [ite_eq_left hkd]
    have hFk1 := S.PNn_le_S (k + 1) (by omega)
    have hFc1 : ((T.FF Xn Yn r (k + 1) : ℕ) : ℤ) ≤ ((2 ^ T.qQ : ℕ) : ℤ) := by exact_mod_cast hFk1
    have hev2 : (sub (sub (var (o + T.oF + k + 1)) (cst 1)) (var (o + 4))).eval G =
        (T.FF Xn Yn r (k + 1) : ℤ) - 1 - T.tOf r := by
      simp only [eval, S.t_val]
      rw [show o + T.oF + k + 1 = o + T.oF + (k + 1) by ring, S.f_val (by omega)]
    have hR2 : InRange T.W ((sub (sub (var (o + T.oF + k + 1)) (cst 1)) (var (o + 4))).eval G) := by
      rw [hev2]; exact S.inRb (by omega) (by omega)
    have hFN : T.FN Xn Yn r k = T.FF Xn Yn r (k + 1) := by unfold FN; rw [ite_eq_left hkd]
    rw [hFN]
    simp only [eval]
    rw [eval_geZ G _ hR1, eval_geZ G _ hR2, hev1, hev2]
    by_cases c1 : T.FF Xn Yn r k ≤ T.tOf r
    · by_cases c2 : T.tOf r < T.FF Xn Yn r (k + 1)
      · rw [ite_eq_left (show (0 : ℤ) ≤ (T.tOf r : ℤ) - T.FF Xn Yn r k by omega),
          ite_eq_left (show (0 : ℤ) ≤ (T.FF Xn Yn r (k + 1) : ℤ) - 1 - T.tOf r by omega),
          ite_eq_left ⟨c1, c2⟩]; norm_num
      · rw [ite_eq_left (show (0 : ℤ) ≤ (T.tOf r : ℤ) - T.FF Xn Yn r k by omega),
          ite_eq_right (show ¬ ((0 : ℤ) ≤ (T.FF Xn Yn r (k + 1) : ℤ) - 1 - T.tOf r) by omega),
          mul_zero, ite_eq_right (show ¬ (T.FF Xn Yn r k ≤ T.tOf r ∧ T.tOf r < T.FF Xn Yn r (k + 1)) by tauto)]
    · rw [ite_eq_right (show ¬ ((0 : ℤ) ≤ (T.tOf r : ℤ) - T.FF Xn Yn r k) by omega), zero_mul,
        ite_eq_right (show ¬ (T.FF Xn Yn r k ≤ T.tOf r ∧ T.tOf r < T.FF Xn Yn r (k + 1)) by tauto)]
  · rw [ite_eq_right hkd]
    have hkd' : k = T.d := by omega
    subst hkd'
    have hFN : T.FN Xn Yn r T.d = 2 ^ T.qQ := by unfold FN; rw [ite_eq_right (lt_irrefl _)]
    rw [hFN, eval_geZ G _ hR1, hev1]
    by_cases c1 : T.FF Xn Yn r T.d ≤ T.tOf r
    · rw [ite_eq_left (show (0 : ℤ) ≤ (T.tOf r : ℤ) - T.FF Xn Yn r T.d by omega), ite_eq_left ⟨c1, ht⟩]
    · rw [ite_eq_right (show ¬ ((0 : ℤ) ≤ (T.tOf r : ℤ) - T.FF Xn Yn r T.d) by omega),
        ite_eq_right (show ¬ (T.FF Xn Yn r T.d ≤ T.tOf r ∧ T.tOf r < 2 ^ T.qQ) by tauto)]

theorem e_val' {k : ℕ} (hk : k ≤ T.d) :
    G (o + T.oE + k) = if k = T.k1 Xn Yn r then 1 else 0 := by
  rw [S.e_val hk]
  obtain ⟨h0, h1, h2⟩ := T.k1_spec Xn Yn r S.tOf_lt
  by_cases hc : T.FF Xn Yn r k ≤ T.tOf r ∧ T.tOf r < T.FN Xn Yn r k
  · rw [ite_eq_left hc, ite_eq_left (T.k1_unique Xn Yn r S.tOf_lt hk hc.1 hc.2)]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (by rw [h]; exact ⟨h1, h2⟩))]

theorem s1_at {j : ℕ} (hj : j < 6) : G (o + T.oS1 + j) = (T.segS1 o j).eval G := by
  rw [S.atP (u := T.oS1 + j) (by tomega) (by ring), preE, ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_left (by tomega), show T.oS1 + j - T.oS1 = j by omega]


/-- **The selected left end.** -/
theorem left1_val : G (o + T.oS1) = (T.FF Xn Yn r (T.k1 Xn Yn r) : ℤ) := by
  have := S.s1_at (j := 0) (by norm_num)
  rw [Nat.add_zero] at this
  rw [this, segS1, ite_eq_left rfl, eval_sumE, List.map_map, SelC.listSum_range]
  simp only [Function.comp, eval]
  calc _ = ∑ j ∈ Finset.range (T.d + 1), G (o + T.oE + j) * (T.FF Xn Yn r j : ℤ) :=
        Finset.sum_congr rfl fun j hj => by
          rw [S.f_val (by have := Finset.mem_range.1 hj; omega)]
    _ = _ := sel_sum (Nat.lt_succ_of_le (T.k1_le Xn Yn r)) (fun j => G (o + T.oE + j))
        (fun j => (T.FF Xn Yn r j : ℤ)) (fun j hj => S.e_val' (by omega))

theorem FF_le_FN {k : ℕ} (hk : k ≤ T.d) : T.FF Xn Yn r k ≤ T.FN Xn Yn r k := by
  unfold FN; split_ifs with h
  · exact T.FF_mono Xn Yn r (Nat.le_succ k)
  · exact S.PNn_le_S k hk

/-- **The selected length.** -/
theorem len1_val : G (o + T.oS1 + 1) =
    ((T.FN Xn Yn r (T.k1 Xn Yn r) - T.FF Xn Yn r (T.k1 Xn Yn r) : ℕ) : ℤ) := by
  rw [S.s1_at (by norm_num), segS1, ite_eq_right (by norm_num), ite_eq_left rfl, eval_sumE, List.map_map,
    SelC.listSum_range]
  simp only [Function.comp, eval]
  calc _ = ∑ j ∈ Finset.range (T.d + 1), G (o + T.oE + j) *
        ((T.FN Xn Yn r j - T.FF Xn Yn r j : ℕ) : ℤ) :=
        Finset.sum_congr rfl fun j hj => by
          have hj' : j ≤ T.d := by have := Finset.mem_range.1 hj; omega
          rw [S.fn_val hj', S.f_val hj', Nat.cast_sub (S.FF_le_FN hj')]
    _ = _ := sel_sum (Nat.lt_succ_of_le (T.k1_le Xn Yn r)) (fun j => G (o + T.oE + j))
        (fun j => ((T.FN Xn Yn r j - T.FF Xn Yn r j : ℕ) : ℤ)) (fun j hj => S.e_val' (by omega))

/-- **The selected label code.** -/
theorem code1_val : G (o + T.oS1 + 2) = T.codeN (T.k1 Xn Yn r) := by
  rw [S.s1_at (by norm_num), segS1, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl,
    eval_sumE, List.map_map, SelC.listSum_range]
  simp only [Function.comp, eval]
  exact sel_sum (Nat.lt_succ_of_le (T.k1_le Xn Yn r)) (fun j => G (o + T.oE + j)) (fun j => T.codeN j)
    (fun j hj => S.e_val' (by omega))

/-- **The selected entry.** -/
theorem xy1_val {q : ℕ} (hq : q < 2) : G (o + T.oS1 + 3 + q) =
    if T.k1 Xn Yn r < T.d then T.xsel (if q = 0 then Xn else Yn) r (T.k1 Xn Yn r) else 0 := by
  rw [show o + T.oS1 + 3 + q = o + T.oS1 + (3 + q) by ring, S.s1_at (by omega), segS1,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have key : ∀ (f : ℕ → ℤ), (∀ k < T.d, G (o + T.oC + 2 * k + q) = f k) →
      ∑ k ∈ Finset.range T.d, G (o + T.oE + k) * G (o + T.oC + 2 * k + q) =
        if T.k1 Xn Yn r < T.d then f (T.k1 Xn Yn r) else 0 := fun f hf => by
    rw [← sel_sum' (fun j => G (o + T.oE + j)) f (fun j hj => S.e_val' (by omega))]
    exact Finset.sum_congr rfl fun k hk => by rw [hf k (Finset.mem_range.1 hk)]
  rcases (show q = 0 ∨ q = 1 by omega) with h | h
  · subst h
    rw [ite_eq_left rfl, eval_sumE, List.map_map, SelC.listSum_range]
    simp only [Function.comp, eval]
    have := key (T.xsel Xn r) (fun k hk => by simpa using S.x_val hk)
    simpa using this
  · subst h
    rw [ite_eq_right (by norm_num), ite_eq_left rfl, eval_sumE, List.map_map, SelC.listSum_range]
    simp only [Function.comp, eval]
    exact key (T.xsel Yn r) (fun k hk => S.y_val hk)

/-- `[the first word's label is not the failure label]`. -/
theorem nf1_val : G (o + T.oS1 + 5) = if T.k1 Xn Yn r < T.d then 1 else 0 := by
  rw [S.s1_at (by norm_num), segS1, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  simp only [eval]
  rw [S.e_val' le_rfl]
  have := (T.k1_le Xn Yn r)
  split_ifs <;> omega

/-! #### The second word -/

theorem L_at {j : ℕ} (hj : j < 3) : G (o + T.oL + j) = (T.segL o j).eval G := by
  rw [S.atP (u := T.oL + j) (by tomega) (by ring), preE, ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_left (by tomega), show T.oL + j - T.oL = j by omega]

theorem lbH_val : G (o + T.oL) = ((T.lbOf r / 2 : ℕ) : ℤ) := by
  have := S.L_at (j := 0) (by norm_num)
  rw [Nat.add_zero] at this
  rw [this, segL, ite_eq_left rfl]
  simp only [eval, S.lb_val]
  rw [Prm.cast_div_pow, pow_one]

theorem par_val : G (o + T.oL + 1) = ((T.lbOf r % 2 : ℕ) : ℤ) := by
  rw [S.L_at (by norm_num), segL, ite_eq_right (by norm_num), ite_eq_left rfl]
  simp only [eval, S.lb_val]
  have := S.lbH_val
  rw [show o + T.oL = o + T.oL from rfl] at this
  rw [this, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) by norm_num, Prm.sub_mul_div]

theorem ok2_val : G (o + T.oL + 2) =
    if T.lbOf r < 2 * T.d ∧ T.lbOf r % 2 = 0 then 1 else 0 := by
  rw [S.L_at (by norm_num), segL, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  have hev : (sub (cst (2 * (T.d : ℤ) - 1)) (var (o + 5))).eval G = 2 * (T.d : ℤ) - 1 - T.lbOf r := by
    simp only [eval, S.lb_val]
  have h1 : ((T.lbOf r : ℕ) : ℤ) ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast S.lbOf_le
  have h2 : ((T.d : ℕ) : ℤ) ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast S.hdA
  have h4 : (1 : ℤ) ≤ T.d := by exact_mod_cast S.hd
  have h5 : ((2 ^ T.A : ℕ) : ℤ) * 2 ≤ ((2 ^ (T.A + 2) + 2 ^ (T.qQ + 2) : ℕ) : ℤ) := by
    have : 2 ^ T.A * 2 ≤ 2 ^ (T.A + 2) + 2 ^ (T.qQ + 2) := by
      have e : 2 ^ (T.A + 2) = 4 * 2 ^ T.A := by rw [pow_add]; ring
      have := Nat.one_le_two_pow (n := T.qQ + 2)
      omega
    exact_mod_cast this
  have hR : InRange T.W ((sub (cst (2 * (T.d : ℤ) - 1)) (var (o + 5))).eval G) := by
    rw [hev]; exact S.inRb (by omega) (by omega)
  simp only [eval]
  rw [eval_geZ G _ hR, hev, S.par_val]
  have hp := Nat.mod_lt (T.lbOf r) (show 0 < 2 by norm_num)
  by_cases c1 : T.lbOf r < 2 * T.d
  · by_cases c2 : T.lbOf r % 2 = 0
    · rw [ite_eq_left (by omega), ite_eq_left ⟨c1, c2⟩, c2]; norm_num
    · rw [ite_eq_left (by omega), ite_eq_right (by tauto), show T.lbOf r % 2 = 1 by omega]; norm_num
  · rw [ite_eq_right (by omega), ite_eq_right (by tauto)]; norm_num

theorem f_at {k : ℕ} (hk : k ≤ T.d) : G (o + T.oE2 + k) = (T.fE o k).eval G := by
  rw [S.atP (u := T.oE2 + k) (by tomega) (by ring), preE, ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_left (by tomega),
    show T.oE2 + k - T.oE2 = k by omega]

/-- **The indicators of the second word.** -/
theorem f_val' {k : ℕ} (hk : k ≤ T.d) : G (o + T.oE2 + k) = if k = T.k2 r then 1 else 0 := by
  rw [S.f_at hk, fE]
  have hok := S.ok2_val
  by_cases hkd : k < T.d
  · rw [ite_eq_left hkd]
    simp only [eval]
    have h1 : ((T.lbOf r / 2 : ℕ) : ℤ) ≤ ((2 ^ T.A : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_le_self _ _).trans S.lbOf_le
    have h2 : ((T.d : ℕ) : ℤ) ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast S.hdA
    have h3 := S.bA
    have hk' : (k : ℤ) < T.d := by exact_mod_cast hkd
    rw [Prm.eval_eqW (by simp only [eval]; rw [S.lbH_val]; exact S.inRb (by omega) (by omega))
      (by simp only [eval]; rw [S.lbH_val]; exact S.inRb (by omega) (by omega))]
    simp only [eval, S.lbH_val, hok, Nat.cast_inj]
    unfold k2
    split_ifs with c1 c2 c3 <;> first | rfl | omega
  · rw [ite_eq_right hkd]
    have hkd' : k = T.d := by omega
    subst hkd'
    simp only [eval, hok]
    unfold k2
    split_ifs with c1 c2 <;> first | rfl | omega

theorem s2_at {j : ℕ} (hj : j < 5) : G (o + T.oS2 + j) = (T.segS2 o j).eval G := by
  rw [S.atP (u := T.oS2 + j) (by tomega) (by ring), preE, ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega),
    show T.oS2 + j - T.oS2 = j by omega]

theorem left2_val : G (o + T.oS2) = (T.FF Xn Yn r (T.k2 r) : ℤ) := by
  have := S.s2_at (j := 0) (by norm_num)
  rw [Nat.add_zero] at this
  rw [this, segS2, ite_eq_left rfl, eval_sumE, List.map_map, SelC.listSum_range]
  simp only [Function.comp, eval]
  calc _ = ∑ j ∈ Finset.range (T.d + 1), G (o + T.oE2 + j) * (T.FF Xn Yn r j : ℤ) :=
        Finset.sum_congr rfl fun j hj => by
          rw [S.f_val (by have := Finset.mem_range.1 hj; omega)]
    _ = _ := sel_sum (Nat.lt_succ_of_le (T.k2_le r)) (fun j => G (o + T.oE2 + j))
        (fun j => (T.FF Xn Yn r j : ℤ)) (fun j hj => S.f_val' (by omega))

theorem len2_val : G (o + T.oS2 + 1) =
    ((T.FN Xn Yn r (T.k2 r) - T.FF Xn Yn r (T.k2 r) : ℕ) : ℤ) := by
  rw [S.s2_at (by norm_num), segS2, ite_eq_right (by norm_num), ite_eq_left rfl, eval_sumE, List.map_map,
    SelC.listSum_range]
  simp only [Function.comp, eval]
  calc _ = ∑ j ∈ Finset.range (T.d + 1), G (o + T.oE2 + j) *
        ((T.FN Xn Yn r j - T.FF Xn Yn r j : ℕ) : ℤ) :=
        Finset.sum_congr rfl fun j hj => by
          have hj' : j ≤ T.d := by have := Finset.mem_range.1 hj; omega
          rw [S.fn_val hj', S.f_val hj', Nat.cast_sub (S.FF_le_FN hj')]
    _ = _ := sel_sum (Nat.lt_succ_of_le (T.k2_le r)) (fun j => G (o + T.oE2 + j))
        (fun j => ((T.FN Xn Yn r j - T.FF Xn Yn r j : ℕ) : ℤ)) (fun j hj => S.f_val' (by omega))

theorem xy2_val {q : ℕ} (hq : q < 2) : G (o + T.oS2 + 2 + q) =
    if T.k2 r < T.d then T.xsel (if q = 0 then Xn else Yn) r (T.k2 r) else 0 := by
  rw [show o + T.oS2 + 2 + q = o + T.oS2 + (2 + q) by ring, S.s2_at (by omega), segS2,
    ite_eq_right (by omega), ite_eq_right (by omega)]
  have key : ∀ (f : ℕ → ℤ), (∀ k < T.d, G (o + T.oC + 2 * k + q) = f k) →
      ∑ k ∈ Finset.range T.d, G (o + T.oE2 + k) * G (o + T.oC + 2 * k + q) =
        if T.k2 r < T.d then f (T.k2 r) else 0 := fun f hf => by
    rw [← sel_sum' (fun j => G (o + T.oE2 + j)) f (fun j hj => S.f_val' (by omega))]
    exact Finset.sum_congr rfl fun k hk => by rw [hf k (Finset.mem_range.1 hk)]
  rcases (show q = 0 ∨ q = 1 by omega) with h | h
  · subst h
    rw [ite_eq_left rfl, eval_sumE, List.map_map, SelC.listSum_range]
    simp only [Function.comp, eval]
    have := key (T.xsel Xn r) (fun k hk => by simpa using S.x_val hk)
    simpa using this
  · subst h
    rw [ite_eq_right (by norm_num), ite_eq_left rfl, eval_sumE, List.map_map, SelC.listSum_range]
    simp only [Function.comp, eval]
    exact key (T.xsel Yn r) (fun k hk => S.y_val hk)

theorem nf2_val : G (o + T.oS2 + 4) = if T.k2 r < T.d then 1 else 0 := by
  rw [S.s2_at (by norm_num), segS2, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  simp only [eval]
  rw [S.f_val' le_rfl]
  have := T.k2_le r
  split_ifs <;> omega

/-! #### The fixed points of the blocks -/

theorem fixA1 : IsFix (AngC.Ang T.W T.prec T.bB (o + T.oS1 + 3) (o + T.oS1 + 4) (T.oA1 o)) G
    (T.oA1 o) := by
  have := S.fix.left.left.left.left.left.right
  rw [List.length_ofFn] at this
  exact IsFix.congr_t this rfl

theorem fixA2 : IsFix (AngC.Ang T.W T.prec T.bB (o + T.oS2 + 2) (o + T.oS2 + 3) (T.oA2 o)) G
    (T.oA2 o) := by
  have := S.fix.left.left.left.left.right
  simp only [List.length_append, List.length_ofFn, AngC.Ang_length] at this
  exact IsFix.congr_t this (by tomega)

theorem fixR : IsFix (List.ofFn fun u : Fin 2 => T.rE o u) G (T.oR o) := by
  have := S.fix.left.left.left.right
  simp only [List.length_append, List.length_ofFn, AngC.Ang_length] at this
  exact IsFix.congr_t this (by tomega)

theorem fixG1 : IsFix (GtC.Gate T.W T.qQ T.bF (o + T.oS1 + 1) (T.oG1 o)) G (T.oG1 o) := by
  have := S.fix.left.left.right
  simp only [List.length_append, List.length_ofFn, AngC.Ang_length] at this
  exact IsFix.congr_t this (by tomega)

theorem fixG2 : IsFix (GtC.Gate T.W T.qQ T.bF (o + T.oS2 + 1) (T.oG2 o)) G (T.oG2 o) := by
  have := S.fix.left.right
  simp only [List.length_append, List.length_ofFn, AngC.Ang_length, GtC.Gate_length] at this
  exact IsFix.congr_t this (by tomega)

theorem fixT : IsFix (List.ofFn fun u : Fin 3 => T.tE p1 p2 o u) G (T.oT o) := by
  have := S.fix.right
  simp only [List.length_append, List.length_ofFn, AngC.Ang_length, GtC.Gate_length] at this
  exact IsFix.congr_t this (by tomega)

/-! #### The phase residues -/

theorem xsel_bd {i : ℕ} (hi : i < T.d) (Zn : ℕ → ℕ → ℤ)
    (hZ : ∀ i c, i < T.d → c < T.d → (Zn i c).natAbs ≤ 2 ^ (T.E + 1)) :
    (T.xsel Zn r i).natAbs ≤ 2 ^ (T.E + 1) := by
  unfold xsel; split_ifs with h
  · exact hZ i _ hi h
  · simp

theorem xy1_bd {q : ℕ} (hq : q < 2) : (G (o + T.oS1 + 3 + q)).natAbs ≤ 2 ^ (T.E + 1) := by
  rw [S.xy1_val hq]
  by_cases h : T.k1 Xn Yn r < T.d
  · rw [ite_eq_left h]
    rcases (show q = 0 ∨ q = 1 by omega) with h' | h'
    · subst h'; simpa using S.xsel_bd h Xn S.hXb
    · subst h'; simpa using S.xsel_bd h Yn S.hYb
  · rw [ite_eq_right h]; simp

theorem xy2_bd {q : ℕ} (hq : q < 2) : (G (o + T.oS2 + 2 + q)).natAbs ≤ 2 ^ (T.E + 1) := by
  rw [S.xy2_val hq]
  by_cases h : T.k2 r < T.d
  · rw [ite_eq_left h]
    rcases (show q = 0 ∨ q = 1 by omega) with h' | h'
    · subst h'; simpa using S.xsel_bd h Xn S.hXb
    · subst h'; simpa using S.xsel_bd h Yn S.hYb
  · rw [ite_eq_right h]; simp

/-- The point of an angle block from its two input words. -/
def zOf (E : ℕ) (G : ℕ → ℤ) (px py : ℕ) : QC := ⟨((G px : ℤ) : ℚ) / 2 ^ E, ((G py : ℤ) : ℚ) / 2 ^ E⟩

theorem angIn1 : AngC.AIn T.W T.prec T.bB (o + T.oS1 + 3) (o + T.oS1 + 4) (T.oA1 o) G
    (zOf T.E G (o + T.oS1 + 3) (o + T.oS1 + 4)) T.E (T.E + 1) := by
  refine ⟨S.fixA1, ?_, ?_, S.xy1_bd (q := 0) (by norm_num), ?_, S.hprec, S.hbB,
    by have := S.hWang; nlinarith⟩
  · show _ = (((G (o + T.oS1 + 3) : ℤ) : ℚ) / 2 ^ T.E) * 2 ^ T.E
    field_simp
  · show _ = (((G (o + T.oS1 + 4) : ℤ) : ℚ) / 2 ^ T.E) * 2 ^ T.E
    field_simp
  · have := S.xy1_bd (q := 1) (by norm_num)
    simpa using this

theorem angIn2 : AngC.AIn T.W T.prec T.bB (o + T.oS2 + 2) (o + T.oS2 + 3) (T.oA2 o) G
    (zOf T.E G (o + T.oS2 + 2) (o + T.oS2 + 3)) T.E (T.E + 1) := by
  refine ⟨S.fixA2, ?_, ?_, S.xy2_bd (q := 0) (by norm_num), ?_, S.hprec, S.hbB,
    by have := S.hWang; nlinarith⟩
  · show _ = (((G (o + T.oS2 + 2) : ℤ) : ℚ) / 2 ^ T.E) * 2 ^ T.E
    field_simp
  · show _ = (((G (o + T.oS2 + 3) : ℤ) : ℚ) / 2 ^ T.E) * 2 ^ T.E
    field_simp
  · have := S.xy2_bd (q := 1) (by norm_num)
    simpa using this

/-- **The phase residue of a label**: the selected entry's residue, `0` for the failure label
and off the matrix. -/
theorem ph_eq {k : ℕ} (hk : k ≤ T.d) {px py : ℕ}
    (hx : G px = if k < T.d then T.xsel Xn r k else 0)
    (hy : G py = if k < T.d then T.xsel Yn r k else 0) :
    G (o + 6) * (if k < T.d then 1 else 0) *
        (angleIdx T.prec T.bB (zOf T.E G px py) : ℤ) =
      (TermS.phOf (T.phG Xn Yn r) (T.lab k) : ℤ) := by
  rw [S.cv_val]
  by_cases hkd : k < T.d
  · rw [ite_eq_left hkd, T.lab_lt hkd]
    simp only [TermS.phOf, phG]
    unfold zOf
    rw [hx, hy, ite_eq_left hkd, ite_eq_left hkd]
    split_ifs <;> simp
  · rw [ite_eq_right hkd, show k = T.d by omega, T.lab_d]
    simp [TermS.phOf]

theorem ph1_val : G (o + 6) * G (o + T.oS1 + 5) * G (T.pIdx (T.oA1 o)) =
    (TermS.phOf (T.phG Xn Yn r) (T.lab (T.k1 Xn Yn r)) : ℤ) := by
  rw [S.nf1_val, show T.pIdx (T.oA1 o) = T.oA1 o + 7 + 3 * AngC.nS T.bB from rfl, S.angIn1.idx]
  exact S.ph_eq (T.k1_le Xn Yn r) (by simpa using S.xy1_val (q := 0) (by norm_num))
    (by simpa using S.xy1_val (q := 1) (by norm_num))

theorem ph2_val : G (o + 6) * G (o + T.oS2 + 4) * G (T.pIdx (T.oA2 o)) =
    (TermS.phOf (T.phG Xn Yn r) (T.lab (T.k2 r)) : ℤ) := by
  rw [S.nf2_val, show T.pIdx (T.oA2 o) = T.oA2 o + 7 + 3 * AngC.nS T.bB from rfl, S.angIn2.idx]
  exact S.ph_eq (T.k2_le r) (by simpa using S.xy2_val (q := 0) (by norm_num))
    (by simpa using S.xy2_val (q := 1) (by norm_num))

/-! #### The record indices -/

theorem rec_val {k pnf pidx plen pleft : ℕ} (hk : k ≤ T.d)
    (hph : G (o + 6) * G pnf * G pidx = (TermS.phOf (T.phG Xn Yn r) (T.lab k) : ℤ))
    (hlen : G plen = ((T.FN Xn Yn r k - T.FF Xn Yn r k : ℕ) : ℤ))
    (hleft : G pleft = (T.FF Xn Yn r k : ℤ)) :
    (T.recE o pnf pidx plen pleft).eval G =
      (TermS.recIdx (2 ^ T.qQ) (2 ^ T.bB) (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab k))
        (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab k))
        (TermS.phOf (T.phG Xn Yn r) (T.lab k)) : ℤ) := by
  unfold recE TermS.recIdx
  simp only [eval]
  rw [hph, hlen, hleft, T.leftOf_lab Xn Yn r hk, T.lenOf_lab Xn Yn r hk]
  push_cast; ring

theorem rec1_val : G (T.oR o) =
    (TermS.recIdx (2 ^ T.qQ) (2 ^ T.bB)
      (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k1 Xn Yn r)))
      (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k1 Xn Yn r)))
      (TermS.phOf (T.phG Xn Yn r) (T.lab (T.k1 Xn Yn r))) : ℤ) := by
  have := S.fixR.ofFn ⟨0, by norm_num⟩
  simp only [Nat.add_zero] at this
  rw [this, rE, ite_eq_left rfl]
  exact S.rec_val (T.k1_le Xn Yn r) S.ph1_val S.len1_val S.left1_val

theorem rec2_val : G (T.oR o + 1) =
    (TermS.recIdx (2 ^ T.qQ) (2 ^ T.bB)
      (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r)))
      (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r)))
      (TermS.phOf (T.phG Xn Yn r) (T.lab (T.k2 r))) : ℤ) := by
  have := S.fixR.ofFn ⟨1, by norm_num⟩
  simp only at this
  rw [this, rE, ite_eq_right (by norm_num)]
  exact S.rec_val (T.k2_le r) S.ph2_val S.len2_val S.left2_val

/-! #### The gate fields -/

theorem FN_le {k : ℕ} (hk : k ≤ T.d) : T.FN Xn Yn r k ≤ 2 ^ T.qQ := by
  have _ := hk  -- not needed by this proof; kept in the statement
  unfold FN; split_ifs with h
  · exact S.PNn_le_S (k + 1) (by omega)
  · exact le_rfl

theorem gIn1 : GtC.GIn T.W T.qQ T.bF (o + T.oS1 + 1) (T.oG1 o) G
    (T.FN Xn Yn r (T.k1 Xn Yn r) - T.FF Xn Yn r (T.k1 Xn Yn r)) :=
  ⟨S.fixG1, S.len1_val, (Nat.sub_le _ _).trans (S.FN_le (T.k1_le Xn Yn r)), S.hbF, S.hWgate⟩

theorem gIn2 : GtC.GIn T.W T.qQ T.bF (o + T.oS2 + 1) (T.oG2 o) G
    (T.FN Xn Yn r (T.k2 r) - T.FF Xn Yn r (T.k2 r)) :=
  ⟨S.fixG2, S.len2_val, (Nat.sub_le _ _).trans (S.FN_le (T.k2_le r)), S.hbF, S.hWgate⟩

/-! #### The parities -/

theorem bitDot_val {pv p K v : ℕ} (hv : G pv = (v : ℤ)) : (bitDot pv p K).eval G = bsum G v p K := by
  unfold bitDot bsum
  rw [eval_sumE, List.map_map, SelC.listSum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp, bitE, eval, hv]
  rw [Prm.cast_div_pow, Prm.cast_div_pow, pow_succ, ← Nat.div_div_eq_div_mul,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Prm.sub_mul_div]

theorem P1_val : G (T.oT o) =
    bsum G (TermS.codeOf (T.lab (T.k1 Xn Yn r))) 0 T.K₁ +
      bsum G (TermS.recIdx (2 ^ T.qQ) (2 ^ T.bB)
        (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k1 Xn Yn r)))
        (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k1 Xn Yn r)))
        (TermS.phOf (T.phG Xn Yn r) (T.lab (T.k1 Xn Yn r)))) T.K₁ T.K₂ +
      bsum G (flagH (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k1 Xn Yn r))))
        (T.K₁ + T.K₂) T.Kh +
      bsum G (flagRes T.bF (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k1 Xn Yn r))))
        (T.K₁ + T.K₂ + T.Kh) T.bF := by
  have := S.fixT.ofFn ⟨0, by norm_num⟩
  simp only [Nat.add_zero] at this
  rw [this, tE, ite_eq_left rfl]
  have hlen := T.lenOf_lab Xn Yn r (T.k1_le Xn Yn r)
  simp only [eval]
  rw [S.bitDot_val (v := TermS.codeOf (T.lab (T.k1 Xn Yn r)))
      (by rw [S.code1_val, T.codeOf_lab (T.k1_le Xn Yn r)]),
    S.bitDot_val S.rec1_val, S.bitDot_val (v := flagH (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r)
      (T.lab (T.k1 Xn Yn r)))) (by rw [hlen]; exact S.gIn1.h_val),
    S.bitDot_val (v := flagRes T.bF (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r)
      (T.lab (T.k1 Xn Yn r)))) (by rw [hlen]; exact S.gIn1.fr_val)]

theorem P2_val : G (T.oT o + 1) =
    bsum G (TermS.recIdx (2 ^ T.qQ) (2 ^ T.bB)
        (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r)))
        (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r)))
        (TermS.phOf (T.phG Xn Yn r) (T.lab (T.k2 r)))) T.K₁ T.K₂ +
      bsum G (flagH (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r)))) (T.K₁ + T.K₂) T.Kh +
      bsum G (flagRes T.bF (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r))))
        (T.K₁ + T.K₂ + T.Kh) T.bF := by
  have := S.fixT.ofFn ⟨1, by norm_num⟩
  simp only at this
  rw [this, tE, ite_eq_right (by norm_num), ite_eq_left rfl]
  have hlen := T.lenOf_lab Xn Yn r (T.k2_le r)
  simp only [eval]
  rw [S.bitDot_val S.rec2_val, S.bitDot_val (v := flagH (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r)
      (T.lab (T.k2 r)))) (by rw [hlen]; exact S.gIn2.h_val),
    S.bitDot_val (v := flagRes T.bF (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r)
      (T.lab (T.k2 r)))) (by rw [hlen]; exact S.gIn2.fr_val)]

/-- **The output word of the terminal block.** -/
theorem tw_val : G (T.oT o + 2) =
    (if G p1 = 0 then 1 else 0) * ((if G p2 = 0 then 1 else 0) * G (T.oT o) +
      (if G p2 = 1 then 1 else 0) * G (T.oT o + 1)) := by
  have := S.fixT.ofFn ⟨2, by norm_num⟩
  simp only at this
  rw [this, tE, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  have hn : ∀ {x : ℤ} {N : ℕ}, 0 ≤ x → x ≤ (N : ℤ) → x.natAbs ≤ N := fun h0 h1 => by omega
  have hp1 : (G p1).natAbs ≤ 2 ^ T.A := hn S.hp1.1 (by exact_mod_cast S.hp1.2)
  have hp2 : (G p2).natAbs ≤ 2 ^ T.A := hn S.hp2.1 (by exact_mod_cast S.hp2.2)
  have hA : 2 ^ T.A + 1 ≤ 2 ^ (T.A + 2) + 2 ^ (T.qQ + 2) := by
    have e : 2 ^ (T.A + 2) = 4 * 2 ^ T.A := by rw [pow_add]; ring
    have := Nat.one_le_two_pow (n := T.A)
    have := Nat.one_le_two_pow (n := T.qQ + 2)
    omega
  have h21 : (G p2 - 1).natAbs ≤ 2 ^ T.A + 1 := by
    have := Int.natAbs_sub_le (G p2) 1
    simp only [Int.natAbs_one] at this
    omega
  simp only [eval]
  rw [S.eqv (a := G p1) (b := 0) rfl rfl (by rw [sub_zero]; omega),
    S.eqv (a := G p2) (b := 0) rfl rfl (by rw [sub_zero]; omega),
    S.eqv (a := G p2) (b := 1) rfl rfl (by omega)]

/-! ### Ranges -/

theorem cb {x : ℕ} {k : ℕ} (h : x ≤ 2 ^ k) (hk : k ≤ T.V0) : ((x : ℤ)).natAbs ≤ 2 ^ T.V0 := by
  rw [Int.natAbs_natCast]; exact h.trans (Nat.pow_le_pow_right (by norm_num) hk)

theorem cb01 {x : ℤ} (h : x = 0 ∨ x = 1) : x.natAbs ≤ 2 ^ T.V0 := by
  have := Nat.one_le_two_pow (n := T.V0)
  rcases h with h | h <;> subst h <;> simp [this]

theorem ite01 (P : Prop) [Decidable P] : (if P then (1 : ℤ) else 0) = 0 ∨ (if P then (1 : ℤ) else 0) = 1 := by
  split_ifs <;> simp

theorem xsel_bd' {i : ℕ} (hi : i < T.d) (Zn : ℕ → ℕ → ℤ)
    (hZ : ∀ i c, i < T.d → c < T.d → (Zn i c).natAbs ≤ 2 ^ (T.E + 1)) :
    (T.xsel Zn r i).natAbs ≤ 2 ^ T.V0 :=
  (S.xsel_bd hi Zn hZ).trans (Nat.pow_le_pow_right (by norm_num) (by tomega))

theorem sel_bd {k : ℕ} (Zn : ℕ → ℕ → ℤ)
    (hZ : ∀ i c, i < T.d → c < T.d → (Zn i c).natAbs ≤ 2 ^ (T.E + 1)) :
    (if k < T.d then T.xsel Zn r k else 0).natAbs ≤ 2 ^ T.V0 := by
  split_ifs with h
  · exact S.xsel_bd' h Zn hZ
  · simp

theorem PNn_le (k : ℕ) (hk : k ≤ T.d) : T.PNn Xn Yn r k ≤ 2 ^ (T.A + 2 * T.E + 3) := by
  unfold PNn
  have hterm : ∀ i ∈ Finset.range k,
      (T.xsel Xn r i).natAbs ^ 2 + (T.xsel Yn r i).natAbs ^ 2 ≤ 2 ^ (2 * T.E + 3) := by
    intro i hi
    have hi' : i < T.d := by have := Finset.mem_range.1 hi; omega
    have h1 := S.xsel_bd hi' Xn S.hXb
    have h2 := S.xsel_bd hi' Yn S.hYb
    have e : 2 ^ (2 * T.E + 3) = 2 ^ (T.E + 1) * 2 ^ (T.E + 1) * 2 := by
      rw [← pow_add, ← pow_succ]; ring_nf
    have h1' := Nat.mul_le_mul h1 h1
    have h2' := Nat.mul_le_mul h2 h2
    rw [sq, sq]; omega
  calc _ ≤ ∑ _i ∈ Finset.range k, 2 ^ (2 * T.E + 3) := Finset.sum_le_sum hterm
    _ = k * 2 ^ (2 * T.E + 3) := by simp
    _ ≤ 2 ^ T.A * 2 ^ (2 * T.E + 3) := Nat.mul_le_mul_right _ (hk.trans S.hdA)
    _ = 2 ^ (T.A + 2 * T.E + 3) := by rw [← pow_add]; ring_nf

/-- **Every first word is at most `2^{V₀}`.** -/
theorem pre_bd {v : ℕ} (hv : v < T.nPre) : (G (o + v)).natAbs ≤ 2 ^ T.V0 := by
  have hA : T.A ≤ T.V0 := by tomega
  have hrA := S.hrA
  rcases Nat.lt_or_ge v 7 with h7 | h7
  · interval_cases v
    · rw [Nat.add_zero, S.q0_val]; exact S.cb ((Nat.div_le_self _ _).trans hrA.le) hA
    · rw [S.v_val]; exact S.cb S.vOf_lt.le hA
    · rw [S.c_val]; exact S.cb S.cOf_le hA
    · rw [S.sc_val]; exact S.cb ((Nat.mod_le _ _).trans S.vOf_lt.le) hA
    · rw [S.t_val]; exact S.cb S.tOf_lt.le (by tomega)
    · rw [S.lb_val]; exact S.cb S.lbOf_le hA
    · rw [S.cv_val]; exact S.cb01 (S.ite01 _)
  rcases Nat.lt_or_ge v T.oC with hC | hC
  · rw [show o + v = o + 7 + (v - 7) by omega, S.eq_val (by tomega)]; exact S.cb01 (S.ite01 _)
  rcases Nat.lt_or_ge v T.oD with hD | hD
  · have e := Nat.div_add_mod (v - T.oC) 2
    have hm := Nat.mod_lt (v - T.oC) (show 0 < 2 by norm_num)
    rw [show o + v = o + T.oC + (2 * ((v - T.oC) / 2) + (v - T.oC) % 2) by tomega,
      S.xs_val (by tomega) hm]
    split_ifs
    · exact S.xsel_bd' (by tomega) Xn S.hXb
    · exact S.xsel_bd' (by tomega) Yn S.hYb
  rcases Nat.lt_or_ge v T.oP with hP | hP
  · rw [show o + v = o + T.oD + (v - T.oD) by tomega, S.n_val (by tomega)]
    have hi : v - T.oD < T.d := by tomega
    have h1 := S.xsel_bd hi Xn S.hXb
    have h2 := S.xsel_bd hi Yn S.hYb
    have e : (T.xsel Xn r (v - T.oD) ^ 2 + T.xsel Yn r (v - T.oD) ^ 2) =
        (((T.xsel Xn r (v - T.oD)).natAbs ^ 2 + (T.xsel Yn r (v - T.oD)).natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs, sq_abs]
    rw [e]
    refine S.cb (k := 2 * T.E + 3) ?_ (by tomega)
    have e2 : 2 ^ (2 * T.E + 3) = 2 ^ (T.E + 1) * 2 ^ (T.E + 1) * 2 := by
      rw [← pow_add, ← pow_succ]; ring_nf
    have h1' := Nat.mul_le_mul h1 h1
    have h2' := Nat.mul_le_mul h2 h2
    rw [sq, sq]; omega
  rcases Nat.lt_or_ge v T.oF with hF | hF
  · rw [show o + v = o + T.oP + (v - T.oP) by tomega, S.p_val (by tomega), T.PN_eq]
    exact S.cb (S.PNn_le _ (by tomega)) (by tomega)
  rcases Nat.lt_or_ge v T.oE with hE | hE
  · rw [show o + v = o + T.oF + (v - T.oF) by tomega, S.f_val (by tomega)]
    exact S.cb (S.PNn_le_S _ (by tomega)) (by tomega)
  rcases Nat.lt_or_ge v T.oS1 with hS1 | hS1
  · rw [show o + v = o + T.oE + (v - T.oE) by tomega, S.e_val' (by tomega)]
    exact S.cb01 (S.ite01 _)
  rcases Nat.lt_or_ge v T.oL with hL | hL
  · have hj : v - T.oS1 < 6 := by tomega
    have hk1 := T.k1_le Xn Yn r
    rw [show o + v = o + T.oS1 + (v - T.oS1) by tomega]
    interval_cases hjv : v - T.oS1
    · rw [Nat.add_zero, S.left1_val]; exact S.cb (S.PNn_le_S _ hk1) (by tomega)
    · rw [S.len1_val]; exact S.cb ((Nat.sub_le _ _).trans (S.FN_le hk1)) (by tomega)
    · rw [S.code1_val]
      unfold codeN
      split_ifs with h
      · rw [show (2 * (T.k1 Xn Yn r : ℤ)) = ((2 * T.k1 Xn Yn r : ℕ) : ℤ) by push_cast; ring]
        refine S.cb (k := T.A + 1) ?_ (by tomega)
        rw [pow_succ]; have := S.hdA; omega
      · exact S.cb01 (Or.inr rfl)
    · have := S.xy1_val (q := 0) (by norm_num)
      simp only [Nat.add_zero, ite_eq_left] at this
      rw [show o + T.oS1 + 3 = o + T.oS1 + 3 + 0 by ring, S.xy1_val (q := 0) (by norm_num)]
      simpa using S.sel_bd (k := T.k1 Xn Yn r) Xn S.hXb
    · rw [show o + T.oS1 + 4 = o + T.oS1 + 3 + 1 by ring, S.xy1_val (q := 1) (by norm_num)]
      simpa using S.sel_bd (k := T.k1 Xn Yn r) Yn S.hYb
    · rw [S.nf1_val]; exact S.cb01 (S.ite01 _)
  rcases Nat.lt_or_ge v T.oE2 with hL2 | hL2
  · have hj : v - T.oL < 3 := by tomega
    rw [show o + v = o + T.oL + (v - T.oL) by tomega]
    interval_cases hjv : v - T.oL
    · rw [Nat.add_zero, S.lbH_val]; exact S.cb ((Nat.div_le_self _ _).trans S.lbOf_le) hA
    · rw [S.par_val]
      have := Nat.mod_lt (T.lbOf r) (show 0 < 2 by norm_num)
      exact S.cb (k := 1) (by tomega) (by tomega)
    · rw [S.ok2_val]; exact S.cb01 (S.ite01 _)
  rcases Nat.lt_or_ge v T.oS2 with hf | hf
  · rw [show o + v = o + T.oE2 + (v - T.oE2) by tomega, S.f_val' (by tomega)]
    exact S.cb01 (S.ite01 _)
  · have hj : v - T.oS2 < 5 := by tomega
    have hk2 := T.k2_le r
    rw [show o + v = o + T.oS2 + (v - T.oS2) by tomega]
    interval_cases hjv : v - T.oS2
    · rw [Nat.add_zero, S.left2_val]; exact S.cb (S.PNn_le_S _ hk2) (by tomega)
    · rw [S.len2_val]; exact S.cb ((Nat.sub_le _ _).trans (S.FN_le hk2)) (by tomega)
    · rw [show o + T.oS2 + 2 = o + T.oS2 + 2 + 0 by ring, S.xy2_val (q := 0) (by norm_num)]
      simpa using S.sel_bd (k := T.k2 r) Xn S.hXb
    · rw [show o + T.oS2 + 3 = o + T.oS2 + 2 + 1 by ring, S.xy2_val (q := 1) (by norm_num)]
      simpa using S.sel_bd (k := T.k2 r) Yn S.hYb
    · rw [S.nf2_val]; exact S.cb01 (S.ite01 _)

theorem cdiv {m : ℕ} (hm : 0 < m) : (((2 ^ T.tD + m - 1) / m : ℕ) : ℤ).natAbs ≤ 2 ^ T.V0 := by
  rw [Int.natAbs_natCast]
  have h1 : (2 ^ T.tD + m - 1) / m ≤ 2 ^ T.tD := by
    apply Nat.div_le_of_le_mul
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have : k ≤ k * 2 ^ T.tD := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have := Nat.two_pow_pos T.tD
    rw [Nat.succ_mul]
    omega
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by tomega))

theorem pw {k : ℕ} (hk : k ≤ T.V0) : ((2 : ℤ) ^ k).natAbs ≤ 2 ^ T.V0 := by
  rw [Int.natAbs_pow]; exact Nat.pow_le_pow_right (by norm_num) hk

set_option maxHeartbeats 4000000 in
/-- **Every first word passes the crude bound.** -/
theorem pre_cbd {u : ℕ} (hu : u < T.nPre) :
    (T.preE pr msrc o u).CBd (fun v => (G v).natAbs) T.V0 := by
  have hvP : ∀ v < T.nPre, (var (o + v)).CBd (fun v => (G v).natAbs) T.V0 := fun v hv =>
    S.pre_bd hv
  have hv' : ∀ w, o ≤ w → w < o + T.nPre → (var w).CBd (fun v => (G v).natAbs) T.V0 :=
    fun w h1 h2 => by
      have := hvP (w - o) (by omega)
      rwa [show o + (w - o) = w by omega] at this
  have hvr : (var pr).CBd (fun v => (G v).natAbs) T.V0 := by
    show (G pr).natAbs ≤ _
    rw [S.hr]; exact S.cb S.hrA.le (by tomega)
  have hc : ∀ c : ℤ, c.natAbs ≤ 2 ^ T.V0 → (cst c).CBd (fun v => (G v).natAbs) T.V0 := fun c h => h
  have h1 : (1 : ℤ).natAbs ≤ 2 ^ T.V0 := by simpa using Nat.one_le_two_pow
  have h0 : (0 : ℤ).natAbs ≤ 2 ^ T.V0 := by simp
  have h2 : (2 : ℤ).natAbs ≤ 2 ^ T.V0 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 1 ≤ T.V0 by tomega)
    simpa using this
  have hz : ∀ m : ℕ, ((0 * m : ℕ) : ℤ).natAbs ≤ 2 ^ T.V0 := fun m => by simp
  have hgeZ : ∀ {e : WExp}, e.CBd (fun v => (G v).natAbs) T.V0 →
      (geZ T.W e).CBd (fun v => (G v).natAbs) T.V0 := fun h => CBd_geZ h
  have heqW : ∀ {x y : WExp}, x.CBd (fun v => (G v).natAbs) T.V0 → y.CBd (fun v => (G v).natAbs) T.V0 →
      (Prm.eqW T.W x y).CBd (fun v => (G v).natAbs) T.V0 := fun hx hy =>
    ⟨CBd_geZ ⟨hx, hy⟩, CBd_geZ ⟨hy, hx⟩⟩
  have hdA := S.hdA
  have hd1 := S.hd
  unfold preE
  split_ifs with c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  · unfold segA
    split_ifs
    · exact ⟨⟨⟨hvr, hc _ (hz _)⟩, hc _ (S.cdiv S.hcR)⟩, hc _ h0⟩
    · exact ⟨hvr, hc _ (S.cb S.hcRA (by tomega)), hv' _ (by tomega) (by tomega)⟩
    · exact ⟨⟨⟨hv' _ (by tomega) (by tomega), hc _ (hz _)⟩, hc _ (S.cdiv S.hcT)⟩, hc _ h0⟩
    · exact ⟨hv' _ (by tomega) (by tomega), hc _ (S.pw (by tomega)), hv' _ (by tomega) (by tomega)⟩
    · exact ⟨hv' _ (by tomega) (by tomega), hc _ (S.pw (by tomega)), hv' _ (by tomega) (by tomega)⟩
    · exact hv' _ (by tomega) (by tomega)
    · refine hgeZ ⟨hc _ ?_, hv' _ (by tomega) (by tomega)⟩
      have : ((T.d : ℤ) - 1).natAbs ≤ T.d := by omega
      exact this.trans (hdA.trans (Nat.pow_le_pow_right (by norm_num) (by tomega)))
  · refine heqW (hc _ ?_) (hv' _ (by tomega) (by tomega))
    exact S.cb (k := T.A) ((show u - 7 ≤ T.d by tomega).trans hdA) (by tomega)
  · unfold xsE
    apply CBd_sumE
    intro e he
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 he
    have := List.mem_range.1 hc'
    refine ⟨hv' _ (by tomega) (by tomega), CBd_mono (by tomega) _ (S.hmC _ ?_)⟩
    have hi : (u - T.oC) / 2 < T.d := by tomega
    have := idx_lt hi this
    have := Nat.mod_lt (u - T.oC) (show 0 < 2 by norm_num)
    omega
  · unfold nE
    exact ⟨⟨hv' _ (by tomega) (by tomega), hv' _ (by tomega) (by tomega)⟩,
      ⟨hv' _ (by tomega) (by tomega), hv' _ (by tomega) (by tomega)⟩⟩
  · apply CBd_sumE
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    have := List.mem_range.1 hi
    exact hv' _ (by tomega) (by tomega)
  · unfold shE
    split_ifs
    · exact ⟨hv' _ (by tomega) (by tomega), hc _ (S.pw (by tomega))⟩
    · exact hv' _ (by tomega) (by tomega)
  · unfold eE
    split_ifs
    · exact ⟨hgeZ ⟨hv' _ (by tomega) (by tomega), hv' _ (by tomega) (by tomega)⟩,
        hgeZ ⟨⟨hv' _ (by tomega) (by tomega), hc _ h1⟩, hv' _ (by tomega) (by tomega)⟩⟩
    · exact hgeZ ⟨hv' _ (by tomega) (by tomega), hv' _ (by tomega) (by tomega)⟩
  · have hfn : ∀ k ≤ T.d, (T.fNext o k).CBd (fun v => (G v).natAbs) T.V0 := fun k hk => by
      unfold fNext
      split_ifs
      · exact hv' _ (by tomega) (by tomega)
      · exact hc _ (S.cb (le_refl _) (by tomega))
    unfold segS1
    split_ifs
    all_goals first
      | exact ⟨hc _ h1, hv' _ (by tomega) (by tomega)⟩
      | (apply CBd_sumE
         intro e he
         obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
         have := List.mem_range.1 hk
         first
           | exact ⟨hv' _ (by tomega) (by tomega), hv' _ (by tomega) (by tomega)⟩
           | exact ⟨hv' _ (by tomega) (by tomega), hfn k (by omega), hv' _ (by tomega) (by tomega)⟩
           | (refine ⟨hv' _ (by tomega) (by tomega), hc _ ?_⟩
              unfold codeN
              split_ifs
              · rw [show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring]
                exact S.cb (k := T.A + 1) (by rw [pow_succ]; omega) (by tomega)
              · exact h1))
  · unfold segL
    split_ifs
    · exact hv' _ (by tomega) (by tomega)
    · exact ⟨hv' _ (by tomega) (by tomega), hc _ h2, hv' _ (by tomega) (by tomega)⟩
    · refine ⟨hgeZ ⟨hc _ ?_, hv' _ (by tomega) (by tomega)⟩, ⟨hc _ h1, hv' _ (by tomega) (by tomega)⟩⟩
      have : (2 * (T.d : ℤ) - 1).natAbs ≤ 2 * T.d := by omega
      exact this.trans ((show 2 * T.d ≤ 2 ^ (T.A + 1) by rw [pow_succ]; omega).trans
        (Nat.pow_le_pow_right (by norm_num) (by tomega)))
  · unfold fE
    split_ifs with hk
    · refine ⟨hv' _ (by tomega) (by tomega), heqW (hc _ ?_) (hv' _ (by tomega) (by tomega))⟩
      exact S.cb (k := T.A) ((show u - T.oE2 ≤ T.d by tomega).trans hdA) (by tomega)
    · exact ⟨hc _ h1, hv' _ (by tomega) (by tomega)⟩
  · have hfn : ∀ k ≤ T.d, (T.fNext o k).CBd (fun v => (G v).natAbs) T.V0 := fun k hk => by
      unfold fNext
      split_ifs
      · exact hv' _ (by tomega) (by tomega)
      · exact hc _ (S.cb (le_refl _) (by tomega))
    unfold segS2
    split_ifs
    all_goals first
      | exact ⟨hc _ h1, hv' _ (by tomega) (by tomega)⟩
      | (apply CBd_sumE
         intro e he
         obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
         have := List.mem_range.1 hk
         first
           | exact ⟨hv' _ (by tomega) (by tomega), hv' _ (by tomega) (by tomega)⟩
           | exact ⟨hv' _ (by tomega) (by tomega), hfn k (by omega), hv' _ (by tomega) (by tomega)⟩)

/-! #### The bounds of the later words -/

theorem idx1_bd : (G (T.pIdx (T.oA1 o))).natAbs ≤ 2 ^ T.bB := by
  rw [show T.pIdx (T.oA1 o) = T.oA1 o + 7 + 3 * AngC.nS T.bB from rfl, S.angIn1.idx,
    Int.natAbs_natCast]
  exact (Nat.mod_lt _ (by positivity)).le

theorem idx2_bd : (G (T.pIdx (T.oA2 o))).natAbs ≤ 2 ^ T.bB := by
  rw [show T.pIdx (T.oA2 o) = T.oA2 o + 7 + 3 * AngC.nS T.bB from rfl, S.angIn2.idx,
    Int.natAbs_natCast]
  exact (Nat.mod_lt _ (by positivity)).le

theorem recIdx_bd {k : ℕ} (hk : k ≤ T.d) :
    TermS.recIdx (2 ^ T.qQ) (2 ^ T.bB) (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab k))
      (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab k)) (TermS.phOf (T.phG Xn Yn r) (T.lab k)) ≤
      2 ^ (T.bB + 2 * T.qQ + 2) := by
  have _ := hk  -- not needed by this proof; kept in the statement
  have hm : ∀ i, 0 ≤ T.msG Xn Yn r i := fun i => by unfold msG; positivity
  have hl := TermS.leftOf_le (2 ^ T.qQ) hm S.hS (T.lab k)
  have hd := TermS.lenOf_le (2 ^ T.qQ) hm S.hS (T.lab k)
  have hp : TermS.phOf (T.phG Xn Yn r) (T.lab k) < 2 ^ T.bB := by
    unfold TermS.phOf lab
    split_ifs with h
    · unfold phG; split_ifs
      · exact Nat.mod_lt _ (by positivity)
      · positivity
    · positivity
  have := TermS.recIdx_lt (K₂ := T.bB + 2 * T.qQ + 2) (B := 2 ^ T.bB) hl hd hp (by
    have e : 2 ^ (T.bB + 2 * T.qQ + 2) = 2 ^ T.bB * (2 ^ (T.qQ + 1) * 2 ^ (T.qQ + 1)) := by
      rw [← pow_add, ← pow_add]; ring_nf
    rw [e]
    have : 2 ^ T.qQ + 1 ≤ 2 ^ (T.qQ + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := T.qQ); omega
    calc (2 ^ T.qQ + 1) * (2 ^ T.qQ + 1) * 2 ^ T.bB
        ≤ 2 ^ (T.qQ + 1) * 2 ^ (T.qQ + 1) * 2 ^ T.bB := Nat.mul_le_mul_right _ (Nat.mul_le_mul this this)
      _ = _ := by ring)
  omega

theorem bsum_bd (v p K : ℕ) (hp : p + K ≤ T.K₁ + T.K₂ + T.Kh + T.bF) : (bsum G v p K).natAbs ≤ K := by
  unfold bsum
  have h : ∀ m ∈ Finset.range K, |((v / 2 ^ m % 2 : ℕ) : ℤ) * G (p + m)| ≤ 1 := by
    intro m hm
    have hm' := Finset.mem_range.1 hm
    obtain ⟨h0, h1⟩ := S.hmask (p + m) (by omega)
    have hb := Nat.mod_lt (v / 2 ^ m) (show 0 < 2 by norm_num)
    rw [abs_mul, abs_of_nonneg h0, abs_of_nonneg (by positivity)]
    have : ((v / 2 ^ m % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (by omega : v / 2 ^ m % 2 ≤ 1)
    nlinarith
  have := Finset.abs_sum_le_sum_abs (fun m => ((v / 2 ^ m % 2 : ℕ) : ℤ) * G (p + m)) (Finset.range K)
  have h2 := Finset.sum_le_sum h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
  have h3 : |∑ m ∈ Finset.range K, ((v / 2 ^ m % 2 : ℕ) : ℤ) * G (p + m)| ≤ K := le_trans this h2
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  omega

theorem bitDot_cbd {pv p K : ℕ} (hv : (G pv).natAbs ≤ 2 ^ T.V0)
    (hm : ∀ m < K, (G (p + m)).natAbs ≤ 2 ^ T.V0) :
    (bitDot pv p K).CBd (fun v => (G v).natAbs) T.V0 := by
  apply CBd_sumE
  intro e he
  obtain ⟨m, hm', rfl⟩ := List.mem_map.1 he
  have := List.mem_range.1 hm'
  have h2 : (2 : ℤ).natAbs ≤ 2 ^ T.V0 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 1 ≤ T.V0 by tomega)
    simpa using this
  exact ⟨⟨hv, h2, hv⟩, hm m this⟩

theorem mask_bd {m : ℕ} (hm : m < T.K₁ + T.K₂ + T.Kh + T.bF) : (G m).natAbs ≤ 2 ^ T.V0 := by
  obtain ⟨h0, h1⟩ := S.hmask m hm
  have : (G m).natAbs ≤ 1 := by omega
  exact this.trans Nat.one_le_two_pow

theorem pre_bd' {w : ℕ} (h1 : o ≤ w) (h2 : w < o + T.nPre) : (G w).natAbs ≤ 2 ^ T.V0 := by
  have := S.pre_bd (v := w - o) (by omega)
  rwa [show o + (w - o) = w by omega] at this

theorem rE_cbd {u : ℕ} (hu : u < 2) : (T.rE o u).CBd (fun v => (G v).natAbs) T.V0 := by
  have _ := hu  -- not needed by this proof; kept in the statement
  have hP : ∀ w, o ≤ w → w < o + T.nPre → (var w).CBd (fun v => (G v).natAbs) T.V0 :=
    fun w h1 h2 => S.pre_bd' h1 h2
  have hqb : ((2 ^ T.qQ + 1 : ℕ) : ℤ).natAbs ≤ 2 ^ T.V0 := by
    refine S.cb (k := T.qQ + 1) ?_ (by tomega)
    rw [pow_succ]; have := Nat.one_le_two_pow (n := T.qQ); omega
  have hB : ((2 ^ T.bB : ℕ) : ℤ).natAbs ≤ 2 ^ T.V0 := S.cb le_rfl (by tomega)
  have hi1 : (G (T.pIdx (T.oA1 o))).natAbs ≤ 2 ^ T.V0 :=
    S.idx1_bd.trans (Nat.pow_le_pow_right (by norm_num) (by tomega))
  have hi2 : (G (T.pIdx (T.oA2 o))).natAbs ≤ 2 ^ T.V0 :=
    S.idx2_bd.trans (Nat.pow_le_pow_right (by norm_num) (by tomega))
  unfold rE recE
  split_ifs
  · exact ⟨⟨⟨hP _ (by tomega) (by tomega), hP _ (by tomega) (by tomega)⟩, hi1⟩,
      hB, hP _ (by tomega) (by tomega), hqb, hP _ (by tomega) (by tomega)⟩
  · exact ⟨⟨⟨hP _ (by tomega) (by tomega), hP _ (by tomega) (by tomega)⟩, hi2⟩,
      hB, hP _ (by tomega) (by tomega), hqb, hP _ (by tomega) (by tomega)⟩

theorem tE_cbd {u : ℕ} (hu : u < 3) : (T.tE p1 p2 o u).CBd (fun v => (G v).natAbs) T.V0 := by
  have _ := hu  -- not needed by this proof; kept in the statement
  have hk1 := T.k1_le Xn Yn r
  have hk2 := T.k2_le r
  have hc1 : (G (o + T.oS1 + 2)).natAbs ≤ 2 ^ T.V0 := S.pre_bd' (by tomega) (by tomega)
  have hr1 : (G (T.oR o)).natAbs ≤ 2 ^ T.V0 := by
    rw [S.rec1_val]; exact S.cb (S.recIdx_bd hk1) (by tomega)
  have hr2 : (G (T.oR o + 1)).natAbs ≤ 2 ^ T.V0 := by
    rw [S.rec2_val]; exact S.cb (S.recIdx_bd hk2) (by tomega)
  have hm : ∀ {y : ℕ}, y ≤ T.qQ → ((y : ℕ) : ℤ).natAbs ≤ 2 ^ T.V0 := fun h => by
    rw [Int.natAbs_natCast]
    have h2 : T.qQ < 2 ^ T.qQ := Nat.lt_two_pow_self
    have h3 : 2 ^ T.qQ ≤ 2 ^ T.V0 := Nat.pow_le_pow_right (by norm_num) (by tomega)
    omega
  have hh1 : (G (GtC.pH T.qQ (T.oG1 o))).natAbs ≤ 2 ^ T.V0 := by
    rw [S.gIn1.h_val]; exact hm S.gIn1.flagH_le'
  have hh2 : (G (GtC.pH T.qQ (T.oG2 o))).natAbs ≤ 2 ^ T.V0 := by
    rw [S.gIn2.h_val]; exact hm S.gIn2.flagH_le'
  have hf1 : (G (GtC.pR T.qQ T.bF (T.oG1 o))).natAbs ≤ 2 ^ T.V0 := by
    rw [S.gIn1.fr_val]; exact S.cb (flagRes_lt _ _).le (by tomega)
  have hf2 : (G (GtC.pR T.qQ T.bF (T.oG2 o))).natAbs ≤ 2 ^ T.V0 := by
    rw [S.gIn2.fr_val]; exact S.cb (flagRes_lt _ _).le (by tomega)
  have hmk : ∀ p K, p + K ≤ T.K₁ + T.K₂ + T.Kh + T.bF → ∀ m < K, (G (p + m)).natAbs ≤ 2 ^ T.V0 :=
    fun p K h m hm => S.mask_bd (by omega)
  have hKV : T.K₁ + T.K₂ + T.Kh + T.bF ≤ 2 ^ T.V0 :=
    (show T.K₁ + T.K₂ + T.Kh + T.bF ≤ T.V0 by tomega).trans Nat.lt_two_pow_self.le
  unfold tE
  split_ifs
  · exact ⟨⟨⟨S.bitDot_cbd hc1 (hmk 0 T.K₁ (by omega)), S.bitDot_cbd hr1 (hmk T.K₁ T.K₂ (by omega))⟩,
      S.bitDot_cbd hh1 (hmk _ _ (by omega))⟩, S.bitDot_cbd hf1 (hmk _ _ (by omega))⟩
  · exact ⟨⟨S.bitDot_cbd hr2 (hmk T.K₁ T.K₂ (by omega)), S.bitDot_cbd hh2 (hmk _ _ (by omega))⟩,
      S.bitDot_cbd hf2 (hmk _ _ (by omega))⟩
  · have hp1 : (G p1).natAbs ≤ 2 ^ T.V0 := by
      have h := S.hp1
      have : (G p1).natAbs ≤ 2 ^ T.A := by
        have : G p1 ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast h.2
        omega
      exact this.trans (Nat.pow_le_pow_right (by norm_num) (by tomega))
    have hp2 : (G p2).natAbs ≤ 2 ^ T.V0 := by
      have h := S.hp2
      have : (G p2).natAbs ≤ 2 ^ T.A := by
        have : G p2 ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast h.2
        omega
      exact this.trans (Nat.pow_le_pow_right (by norm_num) (by tomega))
    have hP1 : (G (T.oT o)).natAbs ≤ 2 ^ T.V0 := by
      rw [S.P1_val]
      have b1 := S.bsum_bd (TermS.codeOf (T.lab (T.k1 Xn Yn r))) 0 T.K₁ (by omega)
      have b2 := S.bsum_bd (TermS.recIdx (2 ^ T.qQ) (2 ^ T.bB)
        (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k1 Xn Yn r)))
        (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k1 Xn Yn r)))
        (TermS.phOf (T.phG Xn Yn r) (T.lab (T.k1 Xn Yn r)))) T.K₁ T.K₂ (by omega)
      have b3 := S.bsum_bd (flagH (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k1 Xn Yn r))))
        (T.K₁ + T.K₂) T.Kh (by omega)
      have b4 := S.bsum_bd (flagRes T.bF (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r)
        (T.lab (T.k1 Xn Yn r)))) (T.K₁ + T.K₂ + T.Kh) T.bF (by omega)
      have := Int.natAbs_add_le (bsum G (TermS.codeOf (T.lab (T.k1 Xn Yn r))) 0 T.K₁ +
        bsum G (TermS.recIdx (2 ^ T.qQ) (2 ^ T.bB)
        (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k1 Xn Yn r)))
        (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k1 Xn Yn r)))
        (TermS.phOf (T.phG Xn Yn r) (T.lab (T.k1 Xn Yn r)))) T.K₁ T.K₂ +
        bsum G (flagH (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k1 Xn Yn r))))
        (T.K₁ + T.K₂) T.Kh)
        (bsum G (flagRes T.bF (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r)
        (T.lab (T.k1 Xn Yn r)))) (T.K₁ + T.K₂ + T.Kh) T.bF)
      have := Int.natAbs_add_le (bsum G (TermS.codeOf (T.lab (T.k1 Xn Yn r))) 0 T.K₁ +
        bsum G (TermS.recIdx (2 ^ T.qQ) (2 ^ T.bB)
        (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k1 Xn Yn r)))
        (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k1 Xn Yn r)))
        (TermS.phOf (T.phG Xn Yn r) (T.lab (T.k1 Xn Yn r)))) T.K₁ T.K₂)
        (bsum G (flagH (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k1 Xn Yn r))))
        (T.K₁ + T.K₂) T.Kh)
      have := Int.natAbs_add_le (bsum G (TermS.codeOf (T.lab (T.k1 Xn Yn r))) 0 T.K₁)
        (bsum G (TermS.recIdx (2 ^ T.qQ) (2 ^ T.bB)
        (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k1 Xn Yn r)))
        (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k1 Xn Yn r)))
        (TermS.phOf (T.phG Xn Yn r) (T.lab (T.k1 Xn Yn r)))) T.K₁ T.K₂)
      omega
    have hP2 : (G (T.oT o + 1)).natAbs ≤ 2 ^ T.V0 := by
      rw [S.P2_val]
      have b2 := S.bsum_bd (TermS.recIdx (2 ^ T.qQ) (2 ^ T.bB)
        (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r)))
        (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r)))
        (TermS.phOf (T.phG Xn Yn r) (T.lab (T.k2 r)))) T.K₁ T.K₂ (by omega)
      have b3 := S.bsum_bd (flagH (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r))))
        (T.K₁ + T.K₂) T.Kh (by omega)
      have b4 := S.bsum_bd (flagRes T.bF (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r)
        (T.lab (T.k2 r)))) (T.K₁ + T.K₂ + T.Kh) T.bF (by omega)
      have := Int.natAbs_add_le (bsum G (TermS.recIdx (2 ^ T.qQ) (2 ^ T.bB)
        (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r)))
        (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r)))
        (TermS.phOf (T.phG Xn Yn r) (T.lab (T.k2 r)))) T.K₁ T.K₂ +
        bsum G (flagH (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r)))) (T.K₁ + T.K₂) T.Kh)
        (bsum G (flagRes T.bF (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r)
        (T.lab (T.k2 r)))) (T.K₁ + T.K₂ + T.Kh) T.bF)
      have := Int.natAbs_add_le (bsum G (TermS.recIdx (2 ^ T.qQ) (2 ^ T.bB)
        (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r)))
        (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r)))
        (TermS.phOf (T.phG Xn Yn r) (T.lab (T.k2 r)))) T.K₁ T.K₂)
        (bsum G (flagH (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r)))) (T.K₁ + T.K₂) T.Kh)
      omega
    have h1 : (1 : ℤ).natAbs ≤ 2 ^ T.V0 := by simpa using Nat.one_le_two_pow
    have h0 : (0 : ℤ).natAbs ≤ 2 ^ T.V0 := by simp
    exact ⟨⟨CBd_geZ ⟨hp1, h0⟩, CBd_geZ ⟨h0, hp1⟩⟩,
      ⟨⟨⟨CBd_geZ ⟨hp2, h0⟩, CBd_geZ ⟨h0, hp2⟩⟩, hP1⟩, ⟨⟨CBd_geZ ⟨hp2, h1⟩, CBd_geZ ⟨h1, hp2⟩⟩, hP2⟩⟩⟩

theorem pow_lt_W {k : ℕ} (hk : k ≤ T.d + T.K₁ + T.K₂ + T.Kh + T.bF + 2) (c : ℕ) (hc : c ≤ 7) :
    k * 2 ^ (T.V0 * (c + 1)) < 2 ^ (T.W - 1) := by
  have hW := S.hWc
  calc k * 2 ^ (T.V0 * (c + 1)) < 2 ^ k * 2 ^ (T.V0 * (c + 1)) :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
    _ = 2 ^ (k + T.V0 * (c + 1)) := by rw [← pow_add]
    _ ≤ 2 ^ (T.W - 1) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem pre_magOK {u : ℕ} (hu : u < T.nPre) :
    (T.preE pr msrc o u).MagOK (fun v => (G v).natAbs) T.W := by
  have hV : 1 ≤ T.V0 := by tomega
  have hW := S.hWc
  have h41 : T.V0 * 41 < T.W - 1 := by omega
  rcases T.pre_shape (pr := pr) (o := o) (u := u) S.hmS with h | ⟨l, hl, hlen, hs⟩
  · exact magOK_crude hV _ (S.pre_cbd hu)
      (lt_of_le_of_lt (Nat.mul_le_mul_left T.V0 (show _ + 1 ≤ 41 by omega)) h41)
  · have hb := S.pre_cbd hu
    rw [hl] at hb ⊢
    exact magOK_sumE_crude hV (CBd_sumE_mem hb) hs (by nlinarith)
      (S.pow_lt_W (k := l.length) (by omega) 3 (by norm_num))

theorem bitDot_magOK {pv p K : ℕ} (hv : (G pv).natAbs ≤ 2 ^ T.V0)
    (hm : ∀ m < K, (G (p + m)).natAbs ≤ 2 ^ T.V0) (hK : K ≤ T.K₁ + T.K₂ + T.Kh + T.bF) :
    (bitDot pv p K).MagOK (fun v => (G v).natAbs) T.W ∧
      (bitDot pv p K).mag (fun v => (G v).natAbs) ≤ K * 2 ^ (T.V0 * (6 + 1)) := by
  have hV : 1 ≤ T.V0 := by tomega
  have hW := S.hWc
  have hb := S.bitDot_cbd hv hm
  have hs : ∀ e ∈ (List.range K).map (fun m => mul (bitE pv m) (var (p + m))), e.size ≤ 6 := by
    intro e he
    obtain ⟨m, _, rfl⟩ := List.mem_map.1 he
    simp [bitE, size]
  unfold bitDot at hb ⊢
  refine ⟨magOK_sumE_crude hV (CBd_sumE_mem hb) hs (by nlinarith)
    (by simpa using S.pow_lt_W (k := K) (by omega) 6 (by norm_num)), ?_⟩
  simpa using mag_sumE_crude hV (CBd_sumE_mem hb) hs

/-- **The terminal block is in range** at its inputs. -/
theorem allIn : ∀ ex ∈ T.Term pr p1 p2 msrc o, ex.AllIn T.W G := by
  intro ex he
  have hV : 1 ≤ T.V0 := by tomega
  have hW := S.hWc
  have hab : ∀ u, |G u| ≤ ((fun v => (G v).natAbs) u : ℤ) := fun u => by
    simp only [Int.natCast_natAbs, le_refl]
  simp only [Term, List.mem_append] at he
  rcases he with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h1
    exact allIn_of_magOK' hab (S.pre_magOK u.2)
  · exact AngC.AIn.allIn _ _ _ S.angIn1 (by have := S.hWang; omega) ex h2
  · exact AngC.AIn.allIn _ _ _ S.angIn2 (by have := S.hWang; omega) ex h3
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h4
    have h41 : T.V0 * 41 < T.W - 1 := by omega
    have : (T.rE o u).size ≤ 40 := by unfold rE recE; split_ifs <;> simp only [size] <;> omega
    exact allIn_crude hV (S.rE_cbd u.2)
      (lt_of_le_of_lt (Nat.mul_le_mul_left T.V0 (show _ + 1 ≤ 41 by omega)) h41)
  · exact S.gIn1.allIn ex h5
  · exact S.gIn2.allIn ex h6
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h7
    have hc := S.tE_cbd (p1 := p1) (p2 := p2) (o := o) u.2
    apply allIn_of_magOK' hab
    have hk1 := T.k1_le Xn Yn r
    have hk2 := T.k2_le r
    have hc1 : (G (o + T.oS1 + 2)).natAbs ≤ 2 ^ T.V0 := S.pre_bd' (by tomega) (by tomega)
    have hr1 : (G (T.oR o)).natAbs ≤ 2 ^ T.V0 := by
      rw [S.rec1_val]; exact S.cb (S.recIdx_bd hk1) (by tomega)
    have hr2 : (G (T.oR o + 1)).natAbs ≤ 2 ^ T.V0 := by
      rw [S.rec2_val]; exact S.cb (S.recIdx_bd hk2) (by tomega)
    have hm : ∀ {y : ℕ}, y ≤ T.qQ → ((y : ℕ) : ℤ).natAbs ≤ 2 ^ T.V0 := fun h => by
      rw [Int.natAbs_natCast]
      have h2 : T.qQ < 2 ^ T.qQ := Nat.lt_two_pow_self
      have h3 : 2 ^ T.qQ ≤ 2 ^ T.V0 := Nat.pow_le_pow_right (by norm_num) (by tomega)
      omega
    have hh1 : (G (GtC.pH T.qQ (T.oG1 o))).natAbs ≤ 2 ^ T.V0 := by
      rw [S.gIn1.h_val]; exact hm S.gIn1.flagH_le'
    have hh2 : (G (GtC.pH T.qQ (T.oG2 o))).natAbs ≤ 2 ^ T.V0 := by
      rw [S.gIn2.h_val]; exact hm S.gIn2.flagH_le'
    have hf1 : (G (GtC.pR T.qQ T.bF (T.oG1 o))).natAbs ≤ 2 ^ T.V0 := by
      rw [S.gIn1.fr_val]; exact S.cb (flagRes_lt _ _).le (by tomega)
    have hf2 : (G (GtC.pR T.qQ T.bF (T.oG2 o))).natAbs ≤ 2 ^ T.V0 := by
      rw [S.gIn2.fr_val]; exact S.cb (flagRes_lt _ _).le (by tomega)
    have hmk : ∀ p K, p + K ≤ T.K₁ + T.K₂ + T.Kh + T.bF → ∀ m < K, (G (p + m)).natAbs ≤ 2 ^ T.V0 :=
      fun p K h m hm => S.mask_bd (by omega)
    have hlt : ∀ x : ℕ, x ≤ (T.K₁ + T.K₂ + T.Kh + T.bF) * 2 ^ (T.V0 * (6 + 1)) → x < 2 ^ (T.W - 1) :=
      fun x hx => lt_of_le_of_lt hx (S.pow_lt_W (by omega) 6 (by norm_num))
    unfold tE
    split_ifs with h0 h1
    · obtain ⟨m1, b1⟩ := S.bitDot_magOK hc1 (hmk 0 T.K₁ (by omega)) (by omega)
      obtain ⟨m2, b2⟩ := S.bitDot_magOK hr1 (hmk T.K₁ T.K₂ (by omega)) (by omega)
      obtain ⟨m3, b3⟩ := S.bitDot_magOK hh1 (hmk (T.K₁ + T.K₂) T.Kh (by omega)) (by omega)
      obtain ⟨m4, b4⟩ := S.bitDot_magOK hf1 (hmk (T.K₁ + T.K₂ + T.Kh) T.bF (by omega)) (by omega)
      have e : (T.K₁ + T.K₂ + T.Kh + T.bF) * 2 ^ (T.V0 * (6 + 1)) =
          T.K₁ * 2 ^ (T.V0 * (6 + 1)) + T.K₂ * 2 ^ (T.V0 * (6 + 1)) +
            T.Kh * 2 ^ (T.V0 * (6 + 1)) + T.bF * 2 ^ (T.V0 * (6 + 1)) := by ring
      refine ⟨⟨⟨m1, m2, hlt _ ?_⟩, m3, hlt _ ?_⟩, m4, hlt _ ?_⟩
      · omega
      · try simp only [mag]
        omega
      · try simp only [mag]
        omega
    · obtain ⟨m2, b2⟩ := S.bitDot_magOK hr2 (hmk T.K₁ T.K₂ (by omega)) (by omega)
      obtain ⟨m3, b3⟩ := S.bitDot_magOK hh2 (hmk (T.K₁ + T.K₂) T.Kh (by omega)) (by omega)
      obtain ⟨m4, b4⟩ := S.bitDot_magOK hf2 (hmk (T.K₁ + T.K₂ + T.Kh) T.bF (by omega)) (by omega)
      have e : (T.K₁ + T.K₂ + T.Kh + T.bF) * 2 ^ (T.V0 * (6 + 1)) =
          T.K₁ * 2 ^ (T.V0 * (6 + 1)) + T.K₂ * 2 ^ (T.V0 * (6 + 1)) +
            T.Kh * 2 ^ (T.V0 * (6 + 1)) + T.bF * 2 ^ (T.V0 * (6 + 1)) := by ring
      refine ⟨⟨m2, m3, hlt _ ?_⟩, m4, hlt _ ?_⟩
      · omega
      · try simp only [mag]
        omega
    · have hsz := T.size_tE p1 p2 o u S.hd
      have : (T.tE p1 p2 o u).size ≤ 40 := by
        unfold tE; rw [ite_eq_right h0, ite_eq_right h1]; simp only [Prm.eqW, size, size_geZ]; omega
      have hc' := hc
      unfold tE at hc'
      rw [ite_eq_right h0, ite_eq_right h1] at hc'
      have h41 : T.V0 * 41 < T.W - 1 := by omega
      exact magOK_crude hV _ hc' (lt_of_le_of_lt (Nat.mul_le_mul_left T.V0
        (show _ + 1 ≤ 41 by norm_num [Prm.eqW, size, size_geZ])) h41)

end TIn

/-! ### Size -/

/-- **The size of the terminal block.** -/
theorem letsSize_Term {pr p1 p2 : ℕ} {msrc : ℕ → WExp} {o : ℕ} (hm : ∀ j, (msrc j).size ≤ 1)
    (hd : 1 ≤ T.d) :
    letsSize (T.Term pr p1 p2 msrc o) ≤ (T.nPre + 5) * T.S0 + 2 * ((3 * T.bB + 8) * (3 * T.bB + 20)) +
      2 * ((T.qQ + 7) * (3 * T.qQ + 7) + 15 * (T.qQ + 2 * T.bF + 12) +
        (3 * T.bF + 8) * (3 * T.bF + 20) + 2) := by
  unfold Term
  simp only [letsSize_append]
  have h1 := letsSize_ofFn_le (f := fun u : Fin T.nPre => T.preE pr msrc o u)
    fun u => T.size_preE hm
  have h2 := AngC.letsSize_Ang T.W T.prec T.bB (o + T.oS1 + 3) (o + T.oS1 + 4) (T.oA1 o)
  have h3 := AngC.letsSize_Ang T.W T.prec T.bB (o + T.oS2 + 2) (o + T.oS2 + 3) (T.oA2 o)
  have h4 := letsSize_ofFn_le (f := fun u : Fin 2 => T.rE o u) fun u => T.size_rE o u
  have h5 := GtC.letsSize_Gate T.W T.qQ T.bF (o + T.oS1 + 1) (T.oG1 o)
  have h6 := GtC.letsSize_Gate T.W T.qQ T.bF (o + T.oS2 + 1) (T.oG2 o)
  have h7 := letsSize_ofFn_le (f := fun u : Fin 3 => T.tE p1 p2 o u) fun u => T.size_tE p1 p2 o u hd
  have e : (T.nPre + 5) * T.S0 = T.nPre * T.S0 + 2 * T.S0 + 3 * T.S0 := by ring
  omega

end TPar

end TmC

end LinearQuerySynthesis
