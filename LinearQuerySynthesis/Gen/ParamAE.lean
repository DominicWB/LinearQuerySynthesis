/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.AERefl
import LinearQuerySynthesis.Gen.ParamPrim

/-!
# Counted generation: the parameters as expressions

Every closed-form number of the data `pd n p` is reflected (`ae%`, `aeL%`) into an expression over a short list of
*atoms*: `n`, `p`, the number of stages `J`, the prime `P`, the terminal dimension `d₀`, the level `i` and its
dimensions, the number of register values `cRTop`, the word sizes `W`, `E₁`, and the positions of the blocks. The
values of the expressions are the numbers by definition (`_val`, closed by `rfl`).

The stages, in the order of their computation:

* `mE` over `a0 = [n, p, J]`: the bound `2^n + L` of the prime search;
* `c0E`, `fE` over `aR`: the number of register values of the terminal and the factor of level `i`;
* `mbE` over `aM`: the static bound of the selection stage of level `i`;
* `e4E` over `aE`: the word-size parameter `eSum₄` (then `E₁ = size eSum₄`, `W₄ = 5 E₁ + 4`);
* `lenE` over `aN`: the lengths of the blocks of level `i`;
* the data of level `i` over `aV` (`fqE`, `rowE`, `selE`, `colE`, `selCE`, `chE`, `fpE`, `slE`, the table entries
  `tbE`, the numbers of the integer constants `zFE`, `zCE`);
* the data of the program over `aV … 0` (`decE`, `outE`, `termE`, `finE`, `gE`).
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC Prm HelpT GenD

namespace PrmC

set_option maxHeartbeats 40000000

variable (n p W E1 i : ℕ)

/-! ### The atoms -/

/-- The atoms of the bound of the prime. -/
def a0 : List ℕ := [n, p, J n]

/-- The atoms of the numbers of register values. -/
def aR : List ℕ := [n, p, J n, P n p, d₀ n, i, dimL n i, s n (i + 1)]

/-- The atoms of the static bounds. -/
def aM : List ℕ := [n, p, J n, P n p, d₀ n, i, dimL n i, s n (i + 1), dimL n (i + 1), s n (i + 2), cRTop n p]

/-- The sum of the static bounds of the selection stages. -/
abbrev mbS : ℕ := ∑ i ∈ Finset.range (J n), ((trF n p 0 0 i).P1.Mb + (trF n p 0 0 i).QB)

/-- The atoms of the word-size parameter. -/
def aE : List ℕ := [n, p, J n, P n p, d₀ n, s n 1, dimL n 1, s n 2, cRTop n p, mbS n p]

/-- The atoms of the lengths of the blocks. -/
def aN : List ℕ :=
  [n, p, J n, P n p, d₀ n, i, dimL n i, s n (i + 1), dimL n (i + 1), s n (i + 2), cRTop n p, W, E1]

/-- The atoms of the data of level `i` (and, at `i = 0`, of the program). -/
def aV : List ℕ :=
  [n, p, J n, P n p, d₀ n, i, dimL n i, s n (i + 1), dimL n (i + 1), s n (i + 2), cRTop n p, W, E1, cR n p i,
    oLv n p i, oCl n p i, bposF n p W E1 i, bLen n p W E1 (J n), oLv n p (J n), oCl n p (J n)]

/-! ### The stages before the data -/

/-- The bound of the prime search, `2^n + L`. -/
ae_def mE (n p : ℕ) : (a0 n p) ↦ (2 ^ n + L n p)

/-- The number of register values of the terminal. -/
ae_def c0E (n p : ℕ) : (aR n p 0) ↦ (cR n p 0)

/-- The factor of the number of register values of level `i + 1`. -/
ae_def fE (n p i : ℕ) : (aR n p i) ↦ (Enum.card (EncReg (M n p) (L n p) (s n (i + 1)) (Fin (dimR (d₀ n) (s n) i))
  (WcT (K₁ n p) (K₂ n p) (Q n p)) (Scr (K₁ n p) (K₂ n p) (Q n p))))

theorem cR_succ_eq : cR n p (i + 1) = fE.eval (aR n p i) * cR n p i := by rw [fE_val]; rfl

/-- The static bound of the selection stage of level `i`. -/
ae_def mbE (n p i : ℕ) : (aM n p i) ↦ ((trF n p 0 0 i).P1.Mb + (trF n p 0 0 i).QB)

/-- The sum of the static bounds and the word-size parameter, `eSum₄`. -/
ae_def e4E (n p : ℕ) : (aE n p) ↦ (eSum4 n p)

/-- The start of the blocks. -/
ae_def bSE (n p : ℕ) : (aM n p 0) ↦ (bStart n p)

/-- The lengths of the blocks of level `i`: its level block, its column block and its transition block. -/
aeL_def lenE (n p W E1 i : ℕ) : (aN n p W E1 i) ↦ [nLv n p i, nCB n p i, (trF n p W E1 i).o2]

/-! ### The data of a level -/

/-- The numbers of the frequency decoder. -/
aeL_def fqE (n p W E1 i : ℕ) : (aV n p W E1 i) ↦ ((lvd n p W E1 i).fq)

/-- The numbers of the row-word block. -/
aeL_def rowE (n p W E1 i : ℕ) : (aV n p W E1 i) ↦ ((lvd n p W E1 i).row)

/-- The numbers of the selection word. -/
aeL_def selE (n p W E1 i : ℕ) : (aV n p W E1 i) ↦ ((lvd n p W E1 i).sel)

/-- The numbers of the column-word block. -/
aeL_def colE (n p W E1 i : ℕ) : (aV n p W E1 i) ↦ ((lvd n p W E1 i).col)

/-- The numbers of the column selection word. -/
aeL_def selCE (n p W E1 i : ℕ) : (aV n p W E1 i) ↦ ((lvd n p W E1 i).selC)

/-- The numbers of the sources of the transition. -/
aeL_def chE (n p W E1 i : ℕ) : (aV n p W E1 i) ↦ ((lvd n p W E1 i).ch)

/-- The numbers of the transition. -/
aeL_def fpE (n p W E1 i : ℕ) : (aV n p W E1 i) ↦ ((lvd n p W E1 i).fp)

/-- The numbers of the first selection stage of the transition. -/
aeL_def slE (n p W E1 i : ℕ) : (aV n p W E1 i) ↦ ((lvd n p W E1 i).sl)

/-- The entries of level `i` of the tables of the decoder, the output block and the final words. -/
def tbL : List ℕ :=
  [DecT.mg n p (cR n p i), cE n p i, DecT.mg n p (cE n p i), DecT.mg n p (cLow n p i), dimL n (i + 1),
    (trF n p W E1 i).nIn0, (trF n p W E1 i).P1.nIn + (trF n p W E1 i).P1.n +
      (trF n p W E1 i).P1.s * (trF n p W E1 i).P1.SZ,
    bposF n p W E1 i, selP n p W E1 i, selP4 n p W E1 i]

/-- The table entries of level `i`. -/
aeL_def tbE (n p W E1 i : ℕ) : (aV n p W E1 i) ↦ (tbL n p W E1 i)

/-- The numbers of the integer constants of the transition: the phase bits, the root order, `2^{b_φ}`,
`2^{b_φ + b_S}`, and of the frequency tables: the number of labels, `L`, `P`. -/
def zFL : List ℕ :=
  [(trF n p W E1 i).bph, (trF n p W E1 i).K, 2 ^ (trF n p W E1 i).bph,
    2 ^ ((trF n p W E1 i).bph + (trF n p W E1 i).bS), s n (i + 1), L n p, P n p]

/-- The numbers of the integer constants of the transition. -/
aeL_def zFE (n p W E1 i : ℕ) : (aV n p W E1 i) ↦ (zFL n p W E1 i)

/-- The numbers of the integer constants of the column-word block. -/
def zCL : List ℕ :=
  [2 ^ (cP n p W i).eSc, 2 ^ (cP n p W i).qQ, (cP n p W i).k, (cP n p W i).d, (cP n p W i).D, 2 ^ (cP n p W i).bZ,
    (cP n p W i).bZ, (cP n p W i).K, 2 ^ (2 * (cP n p W i).bR), 2 ^ ((cP n p W i).qQ - (cP n p W i).eM)]

/-- The numbers of the integer constants of the column-word block. -/
aeL_def zCE (n p W E1 i : ℕ) : (aV n p W E1 i) ↦ (zCL n p W i)

/-! ### The data of the program -/

/-- The numbers of the decoder. -/
aeL_def decE (n p W E1 : ℕ) : (aV n p W E1 0) ↦ ((pdW n p W E1).dec)

/-- The numbers of the output block. -/
aeL_def outE (n p W E1 : ℕ) : (aV n p W E1 0) ↦ ((pdW n p W E1).out)

/-- The numbers of the terminal block. -/
aeL_def termE (n p W E1 : ℕ) : (aV n p W E1 0) ↦ ((pdW n p W E1).term)

/-- The numbers of the final words. -/
def finL : List ℕ := (pdW n p W E1).fin2 ++ (pdW n p W E1).fin3 ++ (pdW n p W E1).fin4

/-- The numbers of the final words. -/
aeL_def finE (n p W E1 : ℕ) : (aV n p W E1 0) ↦ (finL n p W E1)

/-- The global numbers: the width of the input, the start of the blocks, the position of the output word, the
lengths and precisions of the tables (`A_w`, `K_s`, the length of the column powers, the precision and the number of
the gate roots, the precision and the number of the angle roots, the shift and the length of the division
constants). -/
def gL : List ℕ :=
  [widthX n p, bStart n p, outPos4 n p W E1, Aw n p, GtC.Ks (qQ n p) (bF n p),
    max (GtC.Ks (qQ n p) (bF n p)) (AngC.nS (bB n p)), GtC.pF (bF n p), AngC.nS (bF n p), prec n p,
    AngC.nS (bB n p), tR n p, L n p]

/-- The global numbers. -/
aeL_def gE (n p W E1 : ℕ) : (aV n p W E1 0) ↦ (gL n p W E1)

end PrmC

end Gen

end LinearQuerySynthesis
