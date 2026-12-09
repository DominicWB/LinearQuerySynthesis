/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.RowSpec
import LinearQuerySynthesis.FbCirc.FreqRange

/-!
# The row-word block

`RwC.RPar.Row pq pm pu pok o` computes the two row words of one level from the index `q` of the
encoder register (word `pq`) and the output of the frequency decoder block (the degree `m₀` at
`pm`, the memberships `u_i` at `pu + i`, the acceptance `ok` at `pok`):

* the register fields (`row_reg`): `m`, `a`, the offset `t`, the label word `N`;
* `c = Σ_i u_i`, `gd = ok [m ≥ 1] [m₀ = m]`, `x₂ = [N < X] N` and the indicators `[m = m']`;
* for every index `x ≤ X = k + s + L`: the prefix counts `C_x` of the selected labels and the
  floors `F_x = gd Σ_{m'} [m = m'] ⌊Q C_x / m'⌋ + (1 - gd) Q [x ≥ a + 1]`;
* for every `x < X`: `e_x = [F_x ≤ t < F_{x+1}]` and `d_x = [x = x₂]`;
* the label `X₁ = Σ e_x x`, the left ends and lengths of the two labels, the record indices
  `B (len + (Q + 1) left)`, two gate field blocks, and the two parities with the mask.
-/

namespace LinearQuerySynthesis

namespace RwC

open SLC SLC.WExp Exec FbC

/-- The parameters of a row-word block. -/
structure RPar where
  /-- The word size. -/
  W : ℕ
  /-- The labels: `Fin k ⊕ Fin s ⊕ Fin L`. -/
  k : ℕ
  s : ℕ
  L : ℕ
  /-- `Q = 2^qQ` offsets, `B` phase steps. -/
  qQ : ℕ
  B : ℕ
  /-- The fields of a complete word. -/
  K₁ : ℕ
  K₂ : ℕ
  Kh : ℕ
  bF : ℕ
  /-- The radices of the register fields. -/
  cWB : ℕ
  cWc : ℕ
  cMA : ℕ
  /-- The shift of the divisions. -/
  tD : ℕ

namespace RPar

variable (R : RPar)

abbrev Q : ℕ := 2 ^ R.qQ
abbrev X : ℕ := R.k + R.s + R.L
abbrev nA : ℕ := 15 + R.L
abbrev oB : ℕ := R.nA
abbrev oC : ℕ := R.oB + 2 * (R.X + 1)
abbrev oD : ℕ := R.oC + 2 * R.X
abbrev nPre : ℕ := R.oD + 9
abbrev oG1 (o : ℕ) : ℕ := o + R.nPre
abbrev oG2 (o : ℕ) : ℕ := R.oG1 o + GtC.nG R.qQ R.bF
abbrev oP (o : ℕ) : ℕ := R.oG2 o + GtC.nG R.qQ R.bF
abbrev nRow : ℕ := R.nPre + 2 * GtC.nG R.qQ R.bF + 2

/-- The positions of `C_x`, `F_x`, `e_x`, `d_x`. -/
abbrev pCc (o x : ℕ) : ℕ := o + R.oB + 2 * x
abbrev pFl (o x : ℕ) : ℕ := o + R.oB + 2 * x + 1
abbrev pEs (o x : ℕ) : ℕ := o + R.oC + 2 * x
abbrev pDs (o x : ℕ) : ℕ := o + R.oC + 2 * x + 1

/-- The selection of the label of index `x`: none of `κ`, the membership `u_{x-k}`, and the
first `m - c` dummy labels. -/
def selE (pu o x : ℕ) : WExp :=
  if x < R.k then cst 0
  else if x < R.k + R.s then var (pu + (x - R.k))
  else geZ R.W (sub (var (o + 12)) (cst ((x - (R.k + R.s) + 1 : ℕ) : ℤ)))

/-- `Σ_{m'} [m = m'] ⌊Q C_x / m'⌋`. -/
def FgE (o x : ℕ) : WExp :=
  sumE ((List.range R.L).map fun j =>
    mul (var (o + 15 + j)) (divE (mul (cst (R.Q : ℤ)) (var (R.pCc o x))) (j + 1) 0 R.tD))

/-- `Q [x ≥ a + 1]`. -/
def FbE (o x : ℕ) : WExp :=
  mul (cst (R.Q : ℤ)) (geZ R.W (sub (cst (x : ℤ)) (add (var (o + 6)) (cst 1))))

/-- The register fields and the scalars. -/
def aE (pq pm pu pok o : ℕ) : ℕ → WExp
  | 0 => divE (var pq) R.cWB 0 R.tD
  | 1 => sub (var pq) (mul (cst (R.cWB : ℤ)) (var (o + 0)))
  | 2 => divE (var (o + 0)) R.cWc 0 R.tD
  | 3 => divE (var (o + 2)) R.cMA 0 R.tD
  | 4 => sub (var (o + 2)) (mul (cst (R.cMA : ℤ)) (var (o + 3)))
  | 5 => divE (var (o + 4)) R.k 0 R.tD
  | 6 => sub (var (o + 4)) (mul (cst (R.k : ℤ)) (var (o + 5)))
  | 7 => sar (var (o + 1)) 1
  | 8 => sar (var (o + 7)) R.qQ
  | 9 => sub (var (o + 7)) (mul (cst (R.Q : ℤ)) (var (o + 8)))
  | 10 => sar (var (o + 8)) (R.K₂ + R.K₁)
  | 11 => sumE ((List.range R.s).map fun i => var (pu + i))
  | 12 => sub (var (o + 5)) (var (o + 11))
  | 13 => mul (var pok) (mul (geZ R.W (sub (var (o + 5)) (cst 1))) (Prm.eqW R.W (var pm) (var (o + 5))))
  | 14 => mul (geZ R.W (sub (cst ((R.X - 1 : ℕ) : ℤ)) (var (o + 10)))) (var (o + 10))
  | j + 15 => Prm.eqW R.W (var (o + 5)) (cst ((j + 1 : ℕ) : ℤ))

/-- The prefix counts and the floors. -/
def bE (pu o v : ℕ) : WExp :=
  if v % 2 = 0 then
    (if v / 2 = 0 then cst 0 else add (var (R.pCc o (v / 2 - 1))) (R.selE pu o (v / 2 - 1)))
  else
    add (mul (var (o + 13)) (R.FgE o (v / 2)))
      (mul (sub (cst 1) (var (o + 13))) (R.FbE o (v / 2)))

/-- The interval tests and the label tests. -/
def cE (o v : ℕ) : WExp :=
  if v % 2 = 0 then
    mul (geZ R.W (sub (var (o + 9)) (var (R.pFl o (v / 2)))))
      (geZ R.W (sub (sub (var (R.pFl o (v / 2 + 1))) (var (o + 9))) (cst 1)))
  else Prm.eqW R.W (var (o + 14)) (cst ((v / 2 : ℕ) : ℤ))

/-- The labels, left ends, lengths and record indices of the two words. -/
def dE (o j : ℕ) : WExp :=
  if j = 0 then sumE ((List.range R.X).map fun x => mul (var (R.pEs o x)) (cst (x : ℤ)))
  else if j = 1 then sumE ((List.range R.X).map fun x => mul (var (R.pEs o x)) (var (R.pFl o x)))
  else if j = 2 then
    sumE ((List.range R.X).map fun x => mul (var (R.pEs o x)) (var (R.pFl o (x + 1))))
  else if j = 3 then sub (var (o + R.oD + 2)) (var (o + R.oD + 1))
  else if j = 4 then sumE ((List.range R.X).map fun x => mul (var (R.pDs o x)) (var (R.pFl o x)))
  else if j = 5 then
    sumE ((List.range R.X).map fun x => mul (var (R.pDs o x)) (var (R.pFl o (x + 1))))
  else if j = 6 then sub (var (o + R.oD + 5)) (var (o + R.oD + 4))
  else if j = 7 then
    mul (cst (R.B : ℤ)) (add (var (o + R.oD + 3)) (mul (cst ((R.Q + 1 : ℕ) : ℤ)) (var (o + R.oD + 1))))
  else
    mul (cst (R.B : ℤ)) (add (var (o + R.oD + 6)) (mul (cst ((R.Q + 1 : ℕ) : ℤ)) (var (o + R.oD + 4))))

/-- The words before the gate blocks. -/
def preE (pq pm pu pok o u : ℕ) : WExp :=
  if u < R.nA then R.aE pq pm pu pok o u
  else if u < R.oC then R.bE pu o (u - R.oB)
  else if u < R.oD then R.cE o (u - R.oC)
  else R.dE o (u - R.oD)

/-- The parities of the two complete words with the mask (words `0, …`). -/
def parE (o u : ℕ) : WExp :=
  if u = 0 then
    add (add (add (TmC.TPar.bitDot (o + R.oD) 0 R.K₁) (TmC.TPar.bitDot (o + R.oD + 7) R.K₁ R.K₂))
      (TmC.TPar.bitDot (GtC.pH R.qQ (R.oG1 o)) (R.K₁ + R.K₂) R.Kh))
      (TmC.TPar.bitDot (GtC.pR R.qQ R.bF (R.oG1 o)) (R.K₁ + R.K₂ + R.Kh) R.bF)
  else
    add (add (TmC.TPar.bitDot (o + R.oD + 8) R.K₁ R.K₂)
      (TmC.TPar.bitDot (GtC.pH R.qQ (R.oG2 o)) (R.K₁ + R.K₂) R.Kh))
      (TmC.TPar.bitDot (GtC.pR R.qQ R.bF (R.oG2 o)) (R.K₁ + R.K₂ + R.Kh) R.bF)

/-- **The row-word block.** -/
def Row (pq pm pu pok o : ℕ) : List WExp :=
  List.ofFn (fun u : Fin R.nPre => R.preE pq pm pu pok o u) ++
    GtC.Gate R.W R.qQ R.bF (o + R.oD + 3) (R.oG1 o) ++
    GtC.Gate R.W R.qQ R.bF (o + R.oD + 6) (R.oG2 o) ++
    List.ofFn (fun u : Fin 2 => R.parE o u)

/-- `omega` after unfolding the layout of the row-word block. -/
macro "romega" : tactic => `(tactic| (try simp only [RPar.Q, RPar.X, RPar.nA, RPar.oB, RPar.oC,
  RPar.oD, RPar.nPre, RPar.oG1, RPar.oG2, RPar.oP, RPar.nRow, RPar.pCc, RPar.pFl, RPar.pEs,
  RPar.pDs, GtC.nG, GtC.n1, GtC.nC, GtC.Ks, GtC.pH, GtC.pR, AngC.nA, AngC.nS] at *) <;> omega)

theorem Row_length (pq pm pu pok o : ℕ) : (R.Row pq pm pu pok o).length = R.nRow := by
  simp only [Row, List.length_append, List.length_ofFn, GtC.Gate_length]
  romega

/-! ### Well-formedness -/

theorem eqW_vars {x y : WExp} {t : ℕ} (hx : x.VarsLt t) (hy : y.VarsLt t) :
    (Prm.eqW R.W x y).VarsLt t := ⟨⟨trivial, hx, hy⟩, trivial, hy, hx⟩

theorem vv {x t : ℕ} (h : x < t) : (var x).VarsLt t := h

section Vars

variable {pq pm pu pok o : ℕ} (hpq : pq < o) (hpm : pm < o) (hpu : pu + R.s ≤ o) (hpok : pok < o)
include hpq hpm hpu hpok

theorem aE_vars : ∀ {u : ℕ}, u < R.nA → (R.aE pq pm pu pok o u).VarsLt (o + u)
  | 0, _ => varsLt_divE (vv (by omega)) _ _ _
  | 1, _ => ⟨vv (by omega), trivial, vv (by omega)⟩
  | 2, _ => varsLt_divE (vv (by omega)) _ _ _
  | 3, _ => varsLt_divE (vv (by omega)) _ _ _
  | 4, _ => ⟨vv (by omega), trivial, vv (by omega)⟩
  | 5, _ => varsLt_divE (vv (by omega)) _ _ _
  | 6, _ => ⟨vv (by omega), trivial, vv (by omega)⟩
  | 7, _ => vv (by omega)
  | 8, _ => vv (by omega)
  | 9, _ => ⟨vv (by omega), trivial, vv (by omega)⟩
  | 10, _ => vv (by omega)
  | 11, _ => varsLt_sumE _ fun e he => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
      have := List.mem_range.1 hi
      exact vv (by omega)
  | 12, _ => ⟨vv (by omega), vv (by omega)⟩
  | 13, _ => ⟨vv (by omega), ⟨trivial, vv (by omega), trivial⟩,
      R.eqW_vars (vv (by omega)) (vv (by omega))⟩
  | 14, _ => ⟨⟨trivial, trivial, vv (by omega)⟩, vv (by omega)⟩
  | j + 15, _ => R.eqW_vars (vv (by omega)) trivial

omit hpq hpm hpok in
theorem selE_vars {x t : ℕ} (h : o + 12 < t) : (R.selE pu o x).VarsLt t := by
  unfold selE
  split_ifs with h1 h2
  · trivial
  · exact vv (by omega)
  · exact ⟨trivial, vv h, trivial⟩

omit hpq hpm hpok in
theorem bE_vars {v : ℕ} (hv : v < 2 * (R.X + 1)) :
    (R.bE pu o v).VarsLt (o + R.oB + v) := by
  have _ := hv  -- not needed by this proof; kept in the statement
  unfold bE
  split_ifs with h1 h2
  · trivial
  · exact ⟨vv (by romega), R.selE_vars hpu (by romega)⟩
  · have hFg : (R.FgE o (v / 2)).VarsLt (o + R.oB + v) := by
      refine varsLt_sumE _ fun e he => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
      have := List.mem_range.1 hj
      exact ⟨vv (by romega), ⟨⟨⟨trivial, vv (by romega)⟩, trivial⟩, trivial⟩, trivial⟩
    have hFb : (R.FbE o (v / 2)).VarsLt (o + R.oB + v) :=
      ⟨trivial, trivial, trivial, vv (by romega), trivial⟩
    exact ⟨⟨vv (by romega), hFg⟩, ⟨trivial, vv (by romega)⟩, hFb⟩

omit hpq hpm hpu hpok in
theorem cE_vars {v : ℕ} (hv : v < 2 * R.X) : (R.cE o v).VarsLt (o + R.oC + v) := by
  unfold cE
  split_ifs with h1
  · exact ⟨⟨trivial, vv (by romega), vv (by romega)⟩,
      ⟨trivial, ⟨vv (by romega), vv (by romega)⟩, trivial⟩⟩
  · exact R.eqW_vars (vv (by romega)) trivial

omit hpq hpm hpu hpok in
theorem dE_vars {j : ℕ} (hj : j < 9) : (R.dE o j).VarsLt (o + R.oD + j) := by
  have sv : ∀ (f : ℕ → ℕ) (g : ℕ → WExp), (∀ x < R.X, f x < o + R.oD ∧ (g x).VarsLt (o + R.oD)) →
      (sumE ((List.range R.X).map fun x => mul (var (f x)) (g x))).VarsLt (o + R.oD + j) := by
    intro f g h
    refine varsLt_sumE _ fun e he => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    have := h x (List.mem_range.1 hx)
    exact ⟨vv (by omega), VarsLt.mono (by omega) this.2⟩
  unfold dE
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7
  · exact sv _ _ fun x hx => ⟨by romega, trivial⟩
  · exact sv _ _ fun x hx => ⟨by romega, vv (by romega)⟩
  · exact sv _ _ fun x hx => ⟨by romega, vv (by romega)⟩
  · exact ⟨vv (by omega), vv (by omega)⟩
  · exact sv _ _ fun x hx => ⟨by romega, vv (by romega)⟩
  · exact sv _ _ fun x hx => ⟨by romega, vv (by romega)⟩
  · exact ⟨vv (by omega), vv (by omega)⟩
  · exact ⟨trivial, vv (by omega), trivial, vv (by omega)⟩
  · exact ⟨trivial, vv (by omega), trivial, vv (by omega)⟩

theorem preE_vars {u : ℕ} (hu : u < R.nPre) : (R.preE pq pm pu pok o u).VarsLt (o + u) := by
  unfold preE
  split_ifs with h1 h2 h3
  · exact R.aE_vars hpq hpm hpu hpok h1
  · exact VarsLt.mono (by romega) (R.bE_vars hpu (v := u - R.oB) (by romega))
  · exact VarsLt.mono (by romega) (R.cE_vars (o := o) (v := u - R.oC) (by romega))
  · exact VarsLt.mono (by romega) (R.dE_vars (o := o) (j := u - R.oD) (by romega))

omit hpq hpm hpu hpok in
theorem parE_vars (hmask : R.K₁ + R.K₂ + R.Kh + R.bF ≤ o) {u : ℕ} (hu : u < 2) :
    (R.parE o u).VarsLt (R.oP o + u) := by
  unfold parE
  split_ifs
  · simp only [VarsLt]
    refine ⟨⟨⟨TmC.TPar.bitDot_vars (by romega) (by romega),
      TmC.TPar.bitDot_vars (by romega) (by romega)⟩,
      TmC.TPar.bitDot_vars (by romega) (by romega)⟩, TmC.TPar.bitDot_vars (by romega) (by romega)⟩
  · simp only [VarsLt]
    refine ⟨⟨TmC.TPar.bitDot_vars (by romega) (by romega),
      TmC.TPar.bitDot_vars (by romega) (by romega)⟩, TmC.TPar.bitDot_vars (by romega) (by romega)⟩

/-- **The row-word block is a let-program.** -/
theorem Row_ok (hmask : R.K₁ + R.K₂ + R.Kh + R.bF ≤ o) (hbF : 1 ≤ R.bF) :
    LetsOK (R.Row pq pm pu pok o) o := by
  unfold Row
  refine LetsOK_append (LetsOK_append (LetsOK_append
    (letsOK_ofFn fun u => R.preE_vars hpq hpm hpu hpok u.2) ?_) ?_) ?_
  · rw [List.length_ofFn]
    exact FPar.letsOK_eq (GtC.Gate_ok _ _ _ (by romega) hbF) (by romega)
  · simp only [List.length_append, List.length_ofFn, GtC.Gate_length]
    exact FPar.letsOK_eq (GtC.Gate_ok _ _ _ (by romega) hbF) (by romega)
  · simp only [List.length_append, List.length_ofFn, GtC.Gate_length]
    exact FPar.letsOK_eq (letsOK_ofFn fun u => R.parE_vars hmask u.2) (by romega)

end Vars

/-! ### The values -/

/-- The inputs of a row-word block: a fixed point whose inputs hold the register index `q`, the
degree `m₀`, the memberships and the acceptance in `{0, 1}`, with the radices and the word size
large enough for the divisions and the comparisons. -/
structure RIn (pq pm pu pok o : ℕ) (G : ℕ → ℤ) (q m₀ Aq : ℕ) (uN : ℕ → ℕ) (okN : ℕ) : Prop where
  fix : IsFix (R.Row pq pm pu pok o) G o
  hq : G pq = (q : ℤ)
  hqA : q < 2 ^ Aq
  hm0 : G pm = (m₀ : ℤ)
  hm0A : m₀ < 2 ^ Aq
  hu : ∀ i < R.s, G (pu + i) = (uN i : ℤ) ∧ uN i ≤ 1
  hok : G pok = (okN : ℤ) ∧ okN ≤ 1
  hcWB : 0 < R.cWB ∧ R.cWB ≤ 2 ^ Aq
  hcWc : 0 < R.cWc ∧ R.cWc ≤ 2 ^ Aq
  hcMA : 0 < R.cMA ∧ R.cMA ≤ 2 ^ Aq
  hcMA' : R.cMA = (R.L + 1) * R.k
  hk : 0 < R.k
  hX : R.Q * (R.X + 1) + R.X + R.L + R.s ≤ 2 ^ Aq
  htD : 2 ^ Aq * 2 ^ Aq ≤ 2 ^ R.tD
  hW : Aq + 4 < R.W - 1
  hbF : 1 ≤ R.bF
  hWg : 3 * GtC.Ks R.qQ R.bF + (GtC.pF R.bF + 3) * (R.bF + 1) + 8 < R.W - 1

section Gen

variable {uN : ℕ → ℕ}

/-! #### The scalars -/

/-- The degree and the retained index of the register. -/
abbrev mN (R : RPar) (q : ℕ) : ℕ := q / R.cWB / R.cWc % R.cMA / R.k
abbrev aN (R : RPar) (q : ℕ) : ℕ := q / R.cWB / R.cWc % R.cMA % R.k
abbrev offN (R : RPar) (q : ℕ) : ℕ := q % R.cWB / 2 % R.Q
abbrev NN (R : RPar) (q : ℕ) : ℕ := q % R.cWB / 2 / R.Q / 2 ^ (R.K₂ + R.K₁)

/-- The number of distinct labels found. -/
def cN (R : RPar) (uN : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range R.s, uN i

/-- The good case of the row records. -/
def gdN (R : RPar) (q m₀ okN : ℕ) : ℕ := if okN = 1 ∧ 1 ≤ mN R q ∧ m₀ = mN R q then 1 else 0

/-- The label decoded from the label word. -/
def x2N (R : RPar) (q : ℕ) : ℕ := if NN R q ≤ R.X - 1 then NN R q else 0

/-- The selection of the label of index `x`. -/
def selN (R : RPar) (q : ℕ) (uN : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x < R.k then 0
  else if x < R.k + R.s then uN (x - R.k)
  else if ((x - (R.k + R.s) + 1 : ℕ) : ℤ) ≤ (mN R q : ℤ) - (cN R uN : ℤ) then 1 else 0

/-- The prefix counts. -/
def CN (R : RPar) (q : ℕ) (uN : ℕ → ℕ) (x : ℕ) : ℕ := ∑ i ∈ Finset.range x, selN R q uN i

/-- The floors. -/
def FN (R : RPar) (q m₀ okN : ℕ) (uN : ℕ → ℕ) (x : ℕ) : ℕ :=
  if gdN R q m₀ okN = 1 then R.Q * CN R q uN x / mN R q
  else if aN R q + 1 ≤ x then R.Q else 0

theorem mN_le (hcMA' : R.cMA = (R.L + 1) * R.k) (hk : 0 < R.k) (q : ℕ) : mN R q ≤ R.L := by
  unfold mN
  rw [hcMA']
  have h := Nat.mod_lt (q / R.cWB / R.cWc) (show 0 < (R.L + 1) * R.k by positivity)
  have := (Nat.div_lt_iff_lt_mul hk).2 h
  omega

theorem selN_le (hu : ∀ i < R.s, uN i ≤ 1) (q x : ℕ) : selN R q uN x ≤ 1 := by
  unfold selN; split_ifs with h1 h2 <;> try omega
  exact hu _ (by omega)

theorem CN_le (hu : ∀ i < R.s, uN i ≤ 1) (q x : ℕ) : CN R q uN x ≤ x := by
  unfold CN
  calc _ ≤ ∑ _i ∈ Finset.range x, 1 := Finset.sum_le_sum fun i _ => R.selN_le hu q i
    _ = x := by simp

theorem cN_le (hu : ∀ i < R.s, uN i ≤ 1) : cN R uN ≤ R.s := by
  unfold cN
  calc _ ≤ ∑ _i ∈ Finset.range R.s, 1 :=
        Finset.sum_le_sum fun i hi => hu i (Finset.mem_range.1 hi)
    _ = R.s := by simp

end Gen

namespace RIn

variable {R} {pq pm pu pok o : ℕ} {G : ℕ → ℤ} {q m₀ Aq : ℕ} {uN : ℕ → ℕ} {okN : ℕ}
variable (S : R.RIn pq pm pu pok o G q m₀ Aq uN okN)
include S

theorem fixPre : IsFix (List.ofFn fun u : Fin R.nPre => R.preE pq pm pu pok o u) G o :=
  S.fix.left.left.left

theorem atP {u : ℕ} (hu : u < R.nPre) : G (o + u) = (R.preE pq pm pu pok o u).eval G :=
  S.fixPre.ofFn ⟨u, hu⟩

theorem atA {u : ℕ} (hu : u < R.nA) : G (o + u) = (R.aE pq pm pu pok o u).eval G := by
  rw [S.atP (by romega), preE, ite_eq_left hu]

theorem atB {v : ℕ} (hv : v < 2 * (R.X + 1)) : G (o + R.oB + v) = (R.bE pu o v).eval G := by
  rw [show o + R.oB + v = o + (R.oB + v) by omega, S.atP (by romega), preE, ite_eq_right (by romega),
    ite_eq_left (by romega), show R.oB + v - R.oB = v by omega]

theorem atC {v : ℕ} (hv : v < 2 * R.X) : G (o + R.oC + v) = (R.cE o v).eval G := by
  rw [show o + R.oC + v = o + (R.oC + v) by omega, S.atP (by romega), preE, ite_eq_right (by romega),
    ite_eq_right (by romega), ite_eq_left (by romega), show R.oC + v - R.oC = v by omega]

theorem atD {j : ℕ} (hj : j < 9) : G (o + R.oD + j) = (R.dE o j).eval G := by
  rw [show o + R.oD + j = o + (R.oD + j) by omega, S.atP (by romega), preE, ite_eq_right (by romega),
    ite_eq_right (by romega), ite_eq_right (by romega), show R.oD + j - R.oD = j by omega]

omit S in
theorem pA : (1 : ℕ) ≤ 2 ^ Aq := Nat.one_le_two_pow

omit S in
theorem absN {a b : ℕ} (ha : a ≤ 2 ^ Aq) (hb : b ≤ 2 ^ Aq) : |(a : ℤ) - (b : ℤ)| ≤ 2 ^ (Aq + 2) := by
  have h1 : (a : ℤ) ≤ 2 ^ Aq := by exact_mod_cast ha
  have h2 : (b : ℤ) ≤ 2 ^ Aq := by exact_mod_cast hb
  have h3 : (2 : ℤ) ^ (Aq + 2) = 4 * 2 ^ Aq := by ring
  have h0 : (0 : ℤ) ≤ a := by positivity
  have h0' : (0 : ℤ) ≤ b := by positivity
  rw [abs_le]; constructor <;> linarith

/-- A division by a constant of a word holding a natural number below `2^{A_q}`. -/
theorem divN {u N m : ℕ} (hG : G u = (N : ℤ)) (hN : N < 2 ^ Aq) (hm : 0 < m) (hmA : m ≤ 2 ^ Aq) :
    (divE (var u) m 0 R.tD).eval G = ((N / m : ℕ) : ℤ) := by
  have ht : m * 2 ^ Aq ≤ 2 ^ R.tD := (Nat.mul_le_mul_right _ hmA).trans S.htD
  rw [eval_divE G (var u) (Q := Aq) hm (by simp [eval, hG]) (by simp [eval, hG]; exact_mod_cast hN) ht]
  simp only [eval, hG]
  push_cast; rfl

theorem inRq {x : ℤ} (h : |x| ≤ 2 ^ (Aq + 2)) : InRange R.W x := by
  have hW := S.hW
  have h1 : (2 : ℤ) ^ (Aq + 2) ≤ 2 ^ (R.W - 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e : (2 : ℤ) ^ (R.W - 1) = 4 * 2 ^ (R.W - 3) := by
    rw [show R.W - 1 = R.W - 3 + 2 by omega, pow_add]; ring
  have h0 : (0 : ℤ) < 2 ^ (R.W - 3) := by positivity
  rw [abs_le] at h
  constructor <;> linarith

theorem qB_val : G (o + 0) = ((q / R.cWB : ℕ) : ℤ) := by
  rw [S.atA (by romega)]; exact S.divN S.hq S.hqA S.hcWB.1 S.hcWB.2

theorem rB_val : G (o + 1) = ((q % R.cWB : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  show G pq - (R.cWB : ℤ) * G (o + 0) = _
  rw [S.hq, S.qB_val, Prm.sub_mul_div]

theorem q2_val : G (o + 2) = ((q / R.cWB / R.cWc : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  exact S.divN S.qB_val (lt_of_le_of_lt (Nat.div_le_self _ _) S.hqA) S.hcWc.1 S.hcWc.2

theorem q3_val : G (o + 3) = ((q / R.cWB / R.cWc / R.cMA : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  exact S.divN S.q2_val (lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)) S.hqA)
    S.hcMA.1 S.hcMA.2

theorem ma_val : G (o + 4) = ((q / R.cWB / R.cWc % R.cMA : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  show G (o + 2) - (R.cMA : ℤ) * G (o + 3) = _
  rw [S.q2_val, S.q3_val, Prm.sub_mul_div]

theorem QX : R.X + 1 ≤ R.Q * (R.X + 1) := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow

theorem kA : R.k ≤ 2 ^ Aq := by
  have h := S.hX
  have := S.QX
  simp only [RPar.X] at *; omega

theorem m_val : G (o + 5) = ((mN R q : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  exact S.divN S.ma_val (lt_of_lt_of_le (Nat.mod_lt _ S.hcMA.1) S.hcMA.2) S.hk S.kA

theorem a_val : G (o + 6) = ((aN R q : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  show G (o + 4) - (R.k : ℤ) * G (o + 5) = _
  rw [S.ma_val, S.m_val, Prm.sub_mul_div]

theorem s1_val : G (o + 7) = ((q % R.cWB / 2 : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  show G (o + 1) / 2 ^ 1 = _
  rw [S.rB_val, Prm.cast_div_pow]; rfl

theorem s2_val : G (o + 8) = ((q % R.cWB / 2 / R.Q : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  show G (o + 7) / 2 ^ R.qQ = _
  rw [S.s1_val, Prm.cast_div_pow]

theorem off_val : G (o + 9) = ((offN R q : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  show G (o + 7) - (R.Q : ℤ) * G (o + 8) = _
  rw [S.s1_val, S.s2_val, Prm.sub_mul_div]

theorem N_val : G (o + 10) = ((NN R q : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  show G (o + 8) / 2 ^ (R.K₂ + R.K₁) = _
  rw [S.s2_val, Prm.cast_div_pow]

theorem m_bd : mN R q < 2 ^ Aq :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le (Nat.mod_lt _ S.hcMA.1) S.hcMA.2)

theorem c_val : G (o + 11) = ((cN R uN : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  show (sumE ((List.range R.s).map fun i => var (pu + i))).eval G = _
  rw [eval_sumE, List.map_map, SelC.listSum_range, cN]
  push_cast
  exact Finset.sum_congr rfl fun i hi => (S.hu i (Finset.mem_range.1 hi)).1

theorem mc_val : G (o + 12) = (mN R q : ℤ) - (cN R uN : ℤ) := by
  rw [S.atA (by romega)]
  show G (o + 5) - G (o + 11) = _
  rw [S.m_val, S.c_val]

theorem gd_val : G (o + 13) = ((gdN R q m₀ okN : ℕ) : ℤ) := by
  have hm := S.m_bd
  have hm0 := S.hm0A
  have h1A : 1 ≤ 2 ^ Aq := Nat.one_le_two_pow
  rw [S.atA (by romega)]
  show G pok * ((geZ R.W (sub (var (o + 5)) (cst 1))).eval G *
    (Prm.eqW R.W (var pm) (var (o + 5))).eval G) = _
  have e1 : ((mN R q : ℕ) : ℤ) - 1 = ((mN R q : ℕ) : ℤ) - ((1 : ℕ) : ℤ) := by push_cast; rfl
  rw [FqC.geZ_eq (x := G (o + 5) - 1) rfl (S.inRq (by rw [S.m_val, e1]; exact absN hm.le h1A)),
    FqC.eqW_eq (x := G pm) (y := G (o + 5)) rfl rfl
      (S.inRq (by rw [S.m_val, S.hm0]; exact absN hm0.le hm.le))
      (S.inRq (by rw [S.m_val, S.hm0]; exact absN hm.le hm0.le)),
    (S.hok).1, S.m_val, S.hm0]
  unfold gdN
  have hok := S.hok.2
  generalize mN R q = mm
  by_cases h1 : okN = 1
  · by_cases h2 : 1 ≤ mm
    · have c1 : (0 : ℤ) ≤ (mm : ℤ) - 1 := by omega
      by_cases h3 : m₀ = mm
      · rw [ite_eq_left c1, ite_eq_left (show (m₀ : ℤ) = (mm : ℤ) by rw [h3]), ite_eq_left ⟨h1, h2, h3⟩, h1]
        norm_num
      · rw [ite_eq_left c1, ite_eq_right (show ¬ (m₀ : ℤ) = (mm : ℤ) by intro h; exact h3 (by exact_mod_cast h)),
          ite_eq_right (show ¬ (okN = 1 ∧ 1 ≤ mm ∧ m₀ = mm) by tauto)]
        simp
    · rw [ite_eq_right (show ¬ (0 : ℤ) ≤ (mm : ℤ) - 1 by omega),
        ite_eq_right (show ¬ (okN = 1 ∧ 1 ≤ mm ∧ m₀ = mm) by tauto)]
      simp
  · have : okN = 0 := by omega
    rw [ite_eq_right (show ¬ (okN = 1 ∧ 1 ≤ mm ∧ m₀ = mm) by tauto), this]
    simp

theorem x2_val : G (o + 14) = ((x2N R q : ℕ) : ℤ) := by
  have hN : NN R q < 2 ^ Aq := lt_of_le_of_lt (by
    unfold NN
    exact (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans
      (Nat.mod_le _ _)))) S.hqA
  have hX := S.hX
  have hQX := S.QX
  have hXA : R.X - 1 ≤ 2 ^ Aq := by omega
  rw [S.atA (by romega)]
  show (geZ R.W (sub (cst ((R.X - 1 : ℕ) : ℤ)) (var (o + 10)))).eval G * G (o + 10) = _
  rw [FqC.geZ_eq (x := ((R.X - 1 : ℕ) : ℤ) - G (o + 10)) rfl (S.inRq (by
      rw [S.N_val]; exact absN hXA hN.le)), S.N_val]
  unfold x2N
  generalize NN R q = nn
  by_cases h : nn ≤ R.X - 1
  · rw [ite_eq_left (by omega), ite_eq_left h]; ring
  · rw [ite_eq_right (by omega), ite_eq_right h]; simp

theorem ind_val {j : ℕ} (hj : j < R.L) : G (o + 15 + j) = if mN R q = j + 1 then 1 else 0 := by
  have hm := S.m_bd
  have hX := S.hX
  have hjA : j + 1 ≤ 2 ^ Aq := by omega
  rw [show o + 15 + j = o + (j + 15) by omega, S.atA (by romega)]
  show (Prm.eqW R.W (var (o + 5)) (cst ((j + 1 : ℕ) : ℤ))).eval G = _
  rw [FqC.eqW_eq (x := G (o + 5)) (y := ((j + 1 : ℕ) : ℤ)) rfl rfl
    (S.inRq (by rw [S.m_val]; exact absN hm.le hjA))
    (S.inRq (by rw [S.m_val]; exact absN hjA hm.le)), S.m_val]
  simp only [Nat.cast_inj]

/-! #### The prefix counts and the floors -/

theorem huN : ∀ i < R.s, uN i ≤ 1 := fun i hi => (S.hu i hi).2

theorem sel_val {x : ℕ} (hx : x ≤ R.X) : (R.selE pu o x).eval G = ((selN R q uN x : ℕ) : ℤ) := by
  unfold selE selN
  by_cases h1 : x < R.k
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  by_cases h2 : x < R.k + R.s
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
    exact (S.hu (x - R.k) (by omega)).1
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
  have hc := cN_le (R := R) S.huN
  have hm := S.m_bd
  have hX := S.hX
  have hQX := S.QX
  have hr : |G (o + 12) - ((x - (R.k + R.s) + 1 : ℕ) : ℤ)| ≤ 2 ^ (Aq + 2) := by
    rw [S.mc_val, abs_le]
    have h3 : ((x - (R.k + R.s) + 1 : ℕ) : ℤ) ≤ 2 ^ Aq := by
      have : x - (R.k + R.s) + 1 ≤ 2 ^ Aq := by omega
      exact_mod_cast this
    have h4 : ((cN R uN : ℕ) : ℤ) ≤ 2 ^ Aq := by
      have : cN R uN ≤ 2 ^ Aq := by omega
      exact_mod_cast this
    have h5 : ((mN R q : ℕ) : ℤ) < 2 ^ Aq := by exact_mod_cast hm
    have e : (2 : ℤ) ^ (Aq + 2) = 4 * 2 ^ Aq := by ring
    have h6 : (0 : ℤ) ≤ ((x - (R.k + R.s) + 1 : ℕ) : ℤ) := by positivity
    have h7 : (0 : ℤ) ≤ ((cN R uN : ℕ) : ℤ) := by positivity
    have h8 : (0 : ℤ) ≤ ((mN R q : ℕ) : ℤ) := by positivity
    constructor <;> linarith
  rw [FqC.geZ_eq (x := G (o + 12) - ((x - (R.k + R.s) + 1 : ℕ) : ℤ)) rfl (S.inRq hr), S.mc_val]
  by_cases h3 : ((x - (R.k + R.s) + 1 : ℕ) : ℤ) ≤ (mN R q : ℤ) - (cN R uN : ℤ)
  · rw [ite_eq_left (by linarith), ite_eq_left h3]; rfl
  · rw [ite_eq_right (by linarith), ite_eq_right h3]; rfl

theorem C_val : ∀ x ≤ R.X, G (R.pCc o x) = ((CN R q uN x : ℕ) : ℤ)
  | 0, _ => by
    have := S.atB (v := 0) (by romega)
    rw [show R.pCc o 0 = o + R.oB + 0 by romega, this]
    simp [bE, CN, eval]
  | x + 1, hx => by
    have := S.atB (v := 2 * (x + 1)) (by romega)
    rw [show R.pCc o (x + 1) = o + R.oB + 2 * (x + 1) from rfl, this, bE,
      ite_eq_left (by omega), ite_eq_right (by omega), show 2 * (x + 1) / 2 - 1 = x by omega]
    simp only [eval]
    rw [C_val x (by omega), S.sel_val (by omega), CN, CN, Finset.sum_range_succ]
    push_cast; ring

/-- A division by a constant of an expression holding a natural number below `2^{A_q}`. -/
theorem divEN {e : WExp} {N m : ℕ} (he : e.eval G = (N : ℤ)) (hN : N < 2 ^ Aq) (hm : 0 < m)
    (hmA : m ≤ 2 ^ Aq) : (divE e m 0 R.tD).eval G = ((N / m : ℕ) : ℤ) := by
  have ht : m * 2 ^ Aq ≤ 2 ^ R.tD := (Nat.mul_le_mul_right _ hmA).trans S.htD
  rw [eval_divE G e (Q := Aq) hm (by rw [he]; simp) (by rw [he]; simp; exact_mod_cast hN) ht, he]
  push_cast; rfl

theorem QC_lt {x : ℕ} (hx : x ≤ R.X) : R.Q * CN R q uN x < 2 ^ Aq := by
  have h1 := CN_le (R := R) S.huN q x
  have h2 : R.Q * CN R q uN x ≤ R.Q * R.X := Nat.mul_le_mul_left _ (h1.trans hx)
  have hX := S.hX
  have : R.Q * (R.X + 1) = R.Q * R.X + R.Q := by ring
  have hQ : 1 ≤ R.Q := Nat.one_le_two_pow
  omega

theorem Fg_val {x : ℕ} (hx : x ≤ R.X) :
    (R.FgE o x).eval G = if 1 ≤ mN R q then ((R.Q * CN R q uN x / mN R q : ℕ) : ℤ) else 0 := by
  have hmL := R.mN_le S.hcMA' S.hk q
  have hX := S.hX
  unfold FgE
  rw [eval_sumE, List.map_map, SelC.listSum_range]
  have e : ∀ j ∈ Finset.range R.L, ((fun e => e.eval G) ∘ fun j =>
      mul (var (o + 15 + j)) (divE (mul (cst (R.Q : ℤ)) (var (R.pCc o x))) (j + 1) 0 R.tD)) j =
      if mN R q = j + 1 then ((R.Q * CN R q uN x / (j + 1) : ℕ) : ℤ) else 0 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    simp only [Function.comp_apply, eval]
    rw [S.ind_val hj', S.divEN (N := R.Q * CN R q uN x)
      (by simp only [eval]; rw [S.C_val x hx]; push_cast; rfl) (S.QC_lt hx) (by omega) (by omega)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e]
  split_ifs with h
  · rw [Finset.sum_eq_single (mN R q - 1)]
    · rw [ite_eq_left (by omega), show mN R q - 1 + 1 = mN R q by omega]
    · intro j _ hne; rw [ite_eq_right (by omega)]
    · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

theorem Fb_val {x : ℕ} (hx : x ≤ R.X) :
    (R.FbE o x).eval G = if aN R q + 1 ≤ x then (R.Q : ℤ) else 0 := by
  have hX := S.hX
  have ha : aN R q < 2 ^ Aq := lt_of_lt_of_le (Nat.mod_lt _ S.hk) S.kA
  unfold FbE
  simp only [eval]
  rw [FqC.geZ_eq (x := (x : ℤ) - (G (o + 6) + 1)) rfl (S.inRq (by
      rw [S.a_val, show (x : ℤ) - ((aN R q : ℕ) + 1) = ((x : ℕ) : ℤ) - ((aN R q + 1 : ℕ) : ℤ) by
        push_cast; ring]
      exact absN (by omega) (by omega))), S.a_val]
  generalize aN R q = aa at *
  by_cases h : aa + 1 ≤ x
  · rw [ite_eq_left (by omega), ite_eq_left h]; ring
  · rw [ite_eq_right (by omega), ite_eq_right h]; ring

theorem gd01 : gdN R q m₀ okN = 0 ∨ gdN R q m₀ okN = 1 := by
  unfold gdN; split_ifs <;> simp

/-- **The floors.** -/
theorem F_val {x : ℕ} (hx : x ≤ R.X) : G (R.pFl o x) = ((FN R q m₀ okN uN x : ℕ) : ℤ) := by
  have := S.atB (v := 2 * x + 1) (by romega)
  rw [show R.pFl o x = o + R.oB + (2 * x + 1) by romega, this, bE, ite_eq_right (by omega),
    show (2 * x + 1) / 2 = x by omega]
  simp only [eval]
  rw [S.gd_val, S.Fg_val hx, S.Fb_val hx]
  unfold FN
  rcases S.gd01 with h | h
  · have e1 : (if gdN R q m₀ okN = 1 then R.Q * CN R q uN x / mN R q
        else if aN R q + 1 ≤ x then R.Q else 0) = (if aN R q + 1 ≤ x then R.Q else 0) := by
      rw [ite_eq_right (by omega)]
    rw [e1, h]
    split_ifs <;> simp
  · have h1 : 1 ≤ mN R q := by
      unfold gdN at h; split_ifs at h with hh
      · exact hh.2.1
    have e1 : (if gdN R q m₀ okN = 1 then R.Q * CN R q uN x / mN R q
        else if aN R q + 1 ≤ x then R.Q else 0) = R.Q * CN R q uN x / mN R q := ite_eq_left h
    rw [e1, h, ite_eq_left h1]
    simp

theorem FN_le {x : ℕ} (hx : x ≤ R.X) : FN R q m₀ okN uN x ≤ R.Q * R.X := by
  have hk := S.hk
  unfold FN
  split_ifs with h1 h2
  · calc R.Q * CN R q uN x / mN R q ≤ R.Q * CN R q uN x := Nat.div_le_self _ _
      _ ≤ R.Q * R.X := Nat.mul_le_mul_left _ ((CN_le (R := R) S.huN q x).trans hx)
  · exact Nat.le_mul_of_pos_right _ (by simp only [RPar.X]; omega)
  · exact Nat.zero_le _

/-! #### The interval tests and the two labels -/

theorem off_lt : offN R q < R.Q := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem QX_A : R.Q * R.X ≤ 2 ^ Aq := by
  have hX := S.hX
  have : R.Q * (R.X + 1) = R.Q * R.X + R.Q := by ring
  omega

theorem e_val {x : ℕ} (hx : x < R.X) :
    G (R.pEs o x) = if FN R q m₀ okN uN x ≤ offN R q ∧ offN R q < FN R q m₀ okN uN (x + 1)
      then 1 else 0 := by
  have h1 := S.FN_le hx.le
  have h2 := S.FN_le (x := x + 1) (by omega)
  have hQX := S.QX_A
  have hoff := S.off_lt
  have hQA : R.Q ≤ 2 ^ Aq := le_trans (Nat.le_mul_of_pos_right _ (by simp only [RPar.X]; have := S.hk; omega)) hQX
  have := S.atC (v := 2 * x) (by romega)
  rw [show R.pEs o x = o + R.oC + 2 * x from rfl, this, cE, ite_eq_left (by omega),
    show 2 * x / 2 = x by omega]
  simp only [eval]
  rw [FqC.geZ_eq (x := G (o + 9) - G (R.pFl o x)) rfl (S.inRq (by
      rw [S.off_val, S.F_val hx.le]; exact absN (by omega) (by omega))),
    FqC.geZ_eq (x := G (R.pFl o (x + 1)) - G (o + 9) - 1) rfl (S.inRq (by
      rw [S.off_val, S.F_val (by omega), abs_le]
      have hf : ((FN R q m₀ okN uN (x + 1) : ℕ) : ℤ) ≤ 2 ^ Aq := by exact_mod_cast (h2.trans hQX)
      have ho : ((offN R q : ℕ) : ℤ) < 2 ^ Aq := by exact_mod_cast (lt_of_lt_of_le hoff hQA)
      have e : (2 : ℤ) ^ (Aq + 2) = 4 * 2 ^ Aq := by ring
      have h0 : (0 : ℤ) ≤ ((FN R q m₀ okN uN (x + 1) : ℕ) : ℤ) := by positivity
      have h0' : (0 : ℤ) ≤ ((offN R q : ℕ) : ℤ) := by positivity
      constructor <;> linarith)),
    S.off_val, S.F_val hx.le, S.F_val (by omega)]
  generalize FN R q m₀ okN uN x = a at *
  generalize FN R q m₀ okN uN (x + 1) = c at *
  generalize offN R q = t at *
  by_cases h3 : a ≤ t
  · by_cases h4 : t < c
    · rw [ite_eq_left (show (0 : ℤ) ≤ (t : ℤ) - (a : ℤ) by omega),
        ite_eq_left (show (0 : ℤ) ≤ (c : ℤ) - (t : ℤ) - 1 by omega), ite_eq_left ⟨h3, h4⟩]; ring
    · rw [ite_eq_left (show (0 : ℤ) ≤ (t : ℤ) - (a : ℤ) by omega),
        ite_eq_right (show ¬ (0 : ℤ) ≤ (c : ℤ) - (t : ℤ) - 1 by omega),
        ite_eq_right (show ¬ (a ≤ t ∧ t < c) by tauto)]; ring
  · rw [ite_eq_right (show ¬ (0 : ℤ) ≤ (t : ℤ) - (a : ℤ) by omega),
      ite_eq_right (show ¬ (a ≤ t ∧ t < c) by tauto)]; ring

theorem x2_lt : x2N R q < R.X := by
  unfold x2N; split_ifs with h
  · have := S.hk; simp only [RPar.X] at *; omega
  · have := S.hk; simp only [RPar.X]; omega

theorem d_val {x : ℕ} (hx : x < R.X) : G (R.pDs o x) = if x2N R q = x then 1 else 0 := by
  have h2 := S.x2_lt
  have hX := S.hX
  have hQX := S.QX
  have := S.atC (v := 2 * x + 1) (by romega)
  rw [show R.pDs o x = o + R.oC + (2 * x + 1) by romega, this, cE, ite_eq_right (by omega),
    show (2 * x + 1) / 2 = x by omega]
  rw [FqC.eqW_eq (x := G (o + 14)) (y := ((x : ℕ) : ℤ)) rfl rfl
    (S.inRq (by rw [S.x2_val]; exact absN (by omega) (by omega)))
    (S.inRq (by rw [S.x2_val]; exact absN (by omega) (by omega))), S.x2_val]
  simp only [Nat.cast_inj]

/-- A sum over the labels selected by indicators. -/
theorem sum_sel {f : ℕ → ℤ} {g : ℕ → ℤ} {x₁ : ℕ} (hx₁ : x₁ < R.X)
    (hf : ∀ x < R.X, f x = if x = x₁ then 1 else 0) :
    ∑ x ∈ Finset.range R.X, f x * g x = g x₁ := by
  rw [Finset.sum_eq_single x₁]
  · rw [hf x₁ hx₁, ite_eq_left rfl, one_mul]
  · intro x hx hne; rw [hf x (Finset.mem_range.1 hx), ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hx₁) h

theorem dsum {g : ℕ → WExp} (pp : ℕ → ℕ) :
    (sumE ((List.range R.X).map fun x => mul (var (pp x)) (g x))).eval G =
      ∑ x ∈ Finset.range R.X, G (pp x) * (g x).eval G := by
  rw [eval_sumE, List.map_map, SelC.listSum_range]
  rfl

/-- **The first label**: the label whose interval holds the offset, its left end and right end. -/
theorem agg1 {x₁ : ℕ} (hx₁ : x₁ < R.X)
    (hsel : ∀ x < R.X, (FN R q m₀ okN uN x ≤ offN R q ∧ offN R q < FN R q m₀ okN uN (x + 1)) ↔
      x = x₁) :
    G (o + R.oD + 0) = (x₁ : ℤ) ∧ G (o + R.oD + 1) = (FN R q m₀ okN uN x₁ : ℤ) ∧
      G (o + R.oD + 2) = (FN R q m₀ okN uN (x₁ + 1) : ℤ) := by
  have he : ∀ x < R.X, G (R.pEs o x) = if x = x₁ then 1 else 0 := fun x hx => by
    rw [S.e_val hx]
    by_cases h : x = x₁
    · rw [ite_eq_left ((hsel x hx).2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((hsel x hx).1 h')), ite_eq_right h]
  refine ⟨?_, ?_, ?_⟩
  · rw [S.atD (by norm_num), dE, ite_eq_left rfl, S.dsum]
    exact S.sum_sel (g := fun x => (cst (x : ℤ)).eval G) hx₁ he
  · rw [S.atD (by norm_num), dE, ite_eq_right (by norm_num), ite_eq_left rfl, S.dsum]
    rw [S.sum_sel (g := fun x => (var (R.pFl o x)).eval G) hx₁ he]
    exact S.F_val hx₁.le
  · rw [S.atD (by norm_num), dE, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl, S.dsum]
    rw [S.sum_sel (g := fun x => (var (R.pFl o (x + 1))).eval G) hx₁ he]
    exact S.F_val (by omega)

/-- **The second label**: the label of the label word, its left end and right end. -/
theorem agg2 :
    G (o + R.oD + 4) = (FN R q m₀ okN uN (x2N R q) : ℤ) ∧
      G (o + R.oD + 5) = (FN R q m₀ okN uN (x2N R q + 1) : ℤ) := by
  have hx2 := S.x2_lt
  have hd : ∀ x < R.X, G (R.pDs o x) = if x = x2N R q then 1 else 0 := fun x hx => by
    rw [S.d_val hx]
    by_cases h : x = x2N R q
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h h'.symm), ite_eq_right h]
  refine ⟨?_, ?_⟩
  · rw [S.atD (by norm_num), dE, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), ite_eq_left rfl, S.dsum]
    rw [S.sum_sel (g := fun x => (var (R.pFl o x)).eval G) hx2 hd]
    exact S.F_val hx2.le
  · rw [S.atD (by norm_num), dE, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl, S.dsum]
    rw [S.sum_sel (g := fun x => (var (R.pFl o (x + 1))).eval G) hx2 hd]
    exact S.F_val (by omega)

theorem len1_val : G (o + R.oD + 3) = G (o + R.oD + 2) - G (o + R.oD + 1) := by
  rw [S.atD (by norm_num), dE, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_left rfl]
  rfl

theorem len2_val : G (o + R.oD + 6) = G (o + R.oD + 5) - G (o + R.oD + 4) := by
  rw [S.atD (by norm_num), dE]
  simp only [show (6 : ℕ) ≠ 0 by norm_num, show (6 : ℕ) ≠ 1 by norm_num, show (6 : ℕ) ≠ 2 by norm_num,
    show (6 : ℕ) ≠ 3 by norm_num, show (6 : ℕ) ≠ 4 by norm_num, show (6 : ℕ) ≠ 5 by norm_num,
    ite_false, ite_true]
  rfl

theorem rec1_val :
    G (o + R.oD + 7) = (R.B : ℤ) * (G (o + R.oD + 3) + ((R.Q + 1 : ℕ) : ℤ) * G (o + R.oD + 1)) := by
  rw [S.atD (by norm_num), dE]
  simp only [show (7 : ℕ) ≠ 0 by norm_num, show (7 : ℕ) ≠ 1 by norm_num, show (7 : ℕ) ≠ 2 by norm_num,
    show (7 : ℕ) ≠ 3 by norm_num, show (7 : ℕ) ≠ 4 by norm_num, show (7 : ℕ) ≠ 5 by norm_num,
    show (7 : ℕ) ≠ 6 by norm_num, ite_false, ite_true]
  rfl

theorem rec2_val :
    G (o + R.oD + 8) = (R.B : ℤ) * (G (o + R.oD + 6) + ((R.Q + 1 : ℕ) : ℤ) * G (o + R.oD + 4)) := by
  rw [S.atD (by norm_num), dE]
  simp only [show (8 : ℕ) ≠ 0 by norm_num, show (8 : ℕ) ≠ 1 by norm_num, show (8 : ℕ) ≠ 2 by norm_num,
    show (8 : ℕ) ≠ 3 by norm_num, show (8 : ℕ) ≠ 4 by norm_num, show (8 : ℕ) ≠ 5 by norm_num,
    show (8 : ℕ) ≠ 6 by norm_num, show (8 : ℕ) ≠ 7 by norm_num, ite_false]
  rfl

/-! #### The gate fields and the parities -/

theorem fixG1 : IsFix (GtC.Gate R.W R.qQ R.bF (o + R.oD + 3) (R.oG1 o)) G (R.oG1 o) := by
  have := S.fix.left.left.right
  simp only [List.length_ofFn] at this
  exact IsFix.congr_t this (by romega)

theorem fixG2 : IsFix (GtC.Gate R.W R.qQ R.bF (o + R.oD + 6) (R.oG2 o)) G (R.oG2 o) := by
  have := S.fix.left.right
  simp only [List.length_append, List.length_ofFn, GtC.Gate_length] at this
  exact IsFix.congr_t this (by romega)

theorem fixT : IsFix (List.ofFn fun u : Fin 2 => R.parE o u) G (R.oP o) := by
  have := S.fix.right
  simp only [List.length_append, List.length_ofFn, GtC.Gate_length] at this
  exact IsFix.congr_t this (by romega)

theorem gIn1 {d : ℕ} (hd : G (o + R.oD + 3) = (d : ℤ)) (hdQ : d ≤ 2 ^ R.qQ) :
    GtC.GIn R.W R.qQ R.bF (o + R.oD + 3) (R.oG1 o) G d :=
  ⟨S.fixG1, hd, hdQ, S.hbF, S.hWg⟩

theorem gIn2 {d : ℕ} (hd : G (o + R.oD + 6) = (d : ℤ)) (hdQ : d ≤ 2 ^ R.qQ) :
    GtC.GIn R.W R.qQ R.bF (o + R.oD + 6) (R.oG2 o) G d :=
  ⟨S.fixG2, hd, hdQ, S.hbF, S.hWg⟩

omit S in
theorem bitDot_val' {pv p K v : ℕ} (hv : G pv = (v : ℤ)) :
    (TmC.TPar.bitDot pv p K).eval G = TmC.TPar.bsum G v p K := by
  unfold TmC.TPar.bitDot TmC.TPar.bsum
  rw [eval_sumE, List.map_map, SelC.listSum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp, TmC.TPar.bitE, eval, hv]
  rw [Prm.cast_div_pow, Prm.cast_div_pow, pow_succ, ← Nat.div_div_eq_div_mul,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Prm.sub_mul_div]

/-- **The parity of the first word with the mask.** -/
theorem P1_val {v1 v2 v3 v4 : ℕ} (h1 : G (o + R.oD) = v1) (h2 : G (o + R.oD + 7) = v2)
    (h3 : G (GtC.pH R.qQ (R.oG1 o)) = v3) (h4 : G (GtC.pR R.qQ R.bF (R.oG1 o)) = v4) :
    G (R.oP o) = TmC.TPar.bsum G v1 0 R.K₁ + TmC.TPar.bsum G v2 R.K₁ R.K₂ +
      TmC.TPar.bsum G v3 (R.K₁ + R.K₂) R.Kh + TmC.TPar.bsum G v4 (R.K₁ + R.K₂ + R.Kh) R.bF := by
  have := S.fixT.ofFn ⟨0, by norm_num⟩
  simp only [Nat.add_zero] at this
  rw [this, parE, ite_eq_left rfl]
  simp only [eval]
  rw [bitDot_val' h1, bitDot_val' h2, bitDot_val' h3, bitDot_val' h4]

/-- **The parity of the second word with the mask.** -/
theorem P2_val {v2 v3 v4 : ℕ} (h2 : G (o + R.oD + 8) = v2)
    (h3 : G (GtC.pH R.qQ (R.oG2 o)) = v3) (h4 : G (GtC.pR R.qQ R.bF (R.oG2 o)) = v4) :
    G (R.oP o + 1) = TmC.TPar.bsum G v2 R.K₁ R.K₂ +
      TmC.TPar.bsum G v3 (R.K₁ + R.K₂) R.Kh + TmC.TPar.bsum G v4 (R.K₁ + R.K₂ + R.Kh) R.bF := by
  have := S.fixT.ofFn ⟨1, by norm_num⟩
  simp only at this
  rw [this, parE, ite_eq_right (by norm_num)]
  simp only [eval]
  rw [bitDot_val' h2, bitDot_val' h3, bitDot_val' h4]

/-- **The first row word**, from a label `x₁` whose interval holds the offset and floors at most
`Q`: the parity of the complete word of the label, its record index and its gate fields. -/
theorem row1_parity {x₁ : ℕ} (hx₁ : x₁ < R.X)
    (hsel : ∀ x < R.X, (FN R q m₀ okN uN x ≤ offN R q ∧ offN R q < FN R q m₀ okN uN (x + 1)) ↔
      x = x₁)
    (hQ : FN R q m₀ okN uN (x₁ + 1) ≤ R.Q) :
    G (R.oP o) =
      TmC.TPar.bsum G x₁ 0 R.K₁ +
      TmC.TPar.bsum G (TermS.recIdx R.Q R.B (FN R q m₀ okN uN x₁)
        (FN R q m₀ okN uN (x₁ + 1) - FN R q m₀ okN uN x₁) 0) R.K₁ R.K₂ +
      TmC.TPar.bsum G (flagH (FN R q m₀ okN uN (x₁ + 1) - FN R q m₀ okN uN x₁)) (R.K₁ + R.K₂) R.Kh +
      TmC.TPar.bsum G (flagRes R.bF (FN R q m₀ okN uN (x₁ + 1) - FN R q m₀ okN uN x₁))
        (R.K₁ + R.K₂ + R.Kh) R.bF := by
  obtain ⟨a1, a2, a3⟩ := S.agg1 hx₁ hsel
  have hle : FN R q m₀ okN uN x₁ ≤ FN R q m₀ okN uN (x₁ + 1) := by
    have := (hsel x₁ hx₁).2 rfl; omega
  have hd : G (o + R.oD + 3) = ((FN R q m₀ okN uN (x₁ + 1) - FN R q m₀ okN uN x₁ : ℕ) : ℤ) := by
    rw [S.len1_val, a2, a3]; push_cast [hle]; ring
  have G1 := S.gIn1 hd ((Nat.sub_le _ _).trans hQ)
  refine S.P1_val (by rw [← a1]; rfl) ?_ G1.h_val G1.fr_val
  rw [S.rec1_val, hd, a2]
  unfold TermS.recIdx
  push_cast; ring

/-- **The second row word**, for floors monotone at the decoded label and at most `Q`. -/
theorem row2_parity (hle : FN R q m₀ okN uN (x2N R q) ≤ FN R q m₀ okN uN (x2N R q + 1))
    (hQ : FN R q m₀ okN uN (x2N R q + 1) ≤ R.Q) :
    G (R.oP o + 1) =
      TmC.TPar.bsum G (TermS.recIdx R.Q R.B (FN R q m₀ okN uN (x2N R q))
        (FN R q m₀ okN uN (x2N R q + 1) - FN R q m₀ okN uN (x2N R q)) 0) R.K₁ R.K₂ +
      TmC.TPar.bsum G (flagH (FN R q m₀ okN uN (x2N R q + 1) - FN R q m₀ okN uN (x2N R q)))
        (R.K₁ + R.K₂) R.Kh +
      TmC.TPar.bsum G (flagRes R.bF (FN R q m₀ okN uN (x2N R q + 1) - FN R q m₀ okN uN (x2N R q)))
        (R.K₁ + R.K₂ + R.Kh) R.bF := by
  obtain ⟨b1, b2⟩ := S.agg2
  have hd : G (o + R.oD + 6) =
      ((FN R q m₀ okN uN (x2N R q + 1) - FN R q m₀ okN uN (x2N R q) : ℕ) : ℤ) := by
    rw [S.len2_val, b1, b2]; push_cast [hle]; ring
  have G2 := S.gIn2 hd ((Nat.sub_le _ _).trans hQ)
  refine S.P2_val ?_ G2.h_val G2.fr_val
  rw [S.rec2_val, hd, b1]
  unfold TermS.recIdx
  push_cast; ring

end RIn

end RPar

end RwC

end LinearQuerySynthesis
