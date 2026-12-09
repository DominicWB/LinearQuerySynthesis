/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.ColCirc

/-!
# The values of the column-word block, I: the register fields and the numerics

Under `CIn` (a fixed point whose inputs hold the register index `q`, the padded index `ρ` and the
kind `κ`), with the scanned words holding the numerators of `W` (`RepW`) and the bit words the
bits of the exponents `c_j` (`RepB`):

* the register fields: the offset `tN q`, the label word `NN q`, `[ρ < k]`, `[k ≤ ρ < d]`,
  `[κ < 4]`, `[ρ = c]`, and the validity of the label word;
* `ds_val`, `cs_val`: the blocks `D`, `C` of the selected matrix `Vsel κ W` (`W` or `W†`);
* `z_val`: the phases `qpow b_Z (rootQ b_Z K) c_j` at scale `2^{b_Z}`;
* `x_val`: `X = D Z̃`;
* `u_val`, `g_val`: the path rows `pathRow` and the outputs `pathOut` of the evaluator, for
  `ρ = k + i`; `u_zero`, `g_zero`: zero otherwise.
-/

open scoped Matrix

namespace LinearQuerySynthesis

namespace ClC

open SLC SLC.WExp Exec FbC Matrix
open SelC.Par (cmulE)

namespace CPar

variable (C : CPar)

/-! ### The register fields -/

/-- The scratch index, the offset and the label word of the register `q`. -/
abbrev scN (q : ℕ) : ℕ := q / 2 ^ (C.eSc + 1) % 2 ^ C.eSc
abbrev tN (q : ℕ) : ℕ := C.scN q % C.Q
abbrev NN (q : ℕ) : ℕ := C.scN q / 2 ^ (C.qQ + C.K₂ + C.K₁)

/-- The label of the second word: `⌊N/2⌋` for a valid label word `N`, else the failure label. -/
def x2N (q : ℕ) : ℕ := if C.NN q < 2 * C.D ∧ C.NN q % 2 = 0 then C.NN q / 2 else C.D

/-- The selected matrix: `W` for the kinds below `4`, `W†` otherwise. -/
def Vsel (κ : ℕ) (Wm : Matrix (Fin C.k ⊕ Fin C.s) (Fin C.k ⊕ Fin C.s) QC) :
    Matrix (Fin C.k ⊕ Fin C.s) (Fin C.k ⊕ Fin C.s) QC :=
  if κ < 4 then Wm else Wmᴴ

/-- The scanned words hold the numerators of `W` at scale `2^{e_V}`. -/
def RepW (G : ℕ → ℤ) (pW : ℕ) (Wm : Matrix (Fin C.k ⊕ Fin C.s) (Fin C.k ⊕ Fin C.s) QC) : Prop :=
  ∀ p c : Fin (C.k + C.s), ∀ q < 2, ((G (C.wP pW p c q) : ℤ) : ℚ) =
    part q (Wm (finSumFinEquiv.symm p) (finSumFinEquiv.symm c)) * 2 ^ C.eV

/-- The bit words hold the bits of the exponents `c_j`. -/
def RepB (G : ℕ → ℤ) (pB : ℕ) (cz : ℕ → ℕ) : Prop :=
  ∀ j < C.s, ∀ i < C.K, G (C.bP pB j i) = ((cz j / 2 ^ i % 2 : ℕ) : ℤ)

/-- The phases `qpow b_Z (rootQ b_Z K) c_j`. -/
def Zd (cz : ℕ → ℕ) (j : Fin C.s) : QC := qpow C.bZ (rootQ C.bZ C.K) (cz j)

theorem part_star (q : ℕ) (x : QC) : part q (star x) = (if q = 0 then 1 else -1) * part q x := by
  unfold part; split_ifs <;> simp

theorem w_rr {G : ℕ → ℤ} {pW : ℕ} {Wm : Matrix (Fin C.k ⊕ Fin C.s) (Fin C.k ⊕ Fin C.s) QC}
    (hW : C.RepW G pW Wm) (j l : Fin C.s) {q : ℕ} (hq : q < 2) :
    ((G (C.wP pW (C.k + j) (C.k + l) q) : ℤ) : ℚ) = part q (Wm (Sum.inr j) (Sum.inr l)) * 2 ^ C.eV := by
  have hj : C.k + (j : ℕ) < C.k + C.s := by omega
  have hl : C.k + (l : ℕ) < C.k + C.s := by omega
  have h := hW ⟨C.k + j, hj⟩ ⟨C.k + l, hl⟩ q hq
  rw [fs_symm_natAdd j hj, fs_symm_natAdd l hl] at h
  exact h

theorem w_rl {G : ℕ → ℤ} {pW : ℕ} {Wm : Matrix (Fin C.k ⊕ Fin C.s) (Fin C.k ⊕ Fin C.s) QC}
    (hW : C.RepW G pW Wm) (j : Fin C.s) (a : Fin C.k) {q : ℕ} (hq : q < 2) :
    ((G (C.wP pW (C.k + j) a q) : ℤ) : ℚ) = part q (Wm (Sum.inr j) (Sum.inl a)) * 2 ^ C.eV := by
  have hj : C.k + (j : ℕ) < C.k + C.s := by omega
  have ha : (a : ℕ) < C.k + C.s := by omega
  have h := hW ⟨C.k + j, hj⟩ ⟨a, ha⟩ q hq
  rw [fs_symm_natAdd j hj, fs_symm_castAdd a ha] at h
  exact h

theorem w_lr {G : ℕ → ℤ} {pW : ℕ} {Wm : Matrix (Fin C.k ⊕ Fin C.s) (Fin C.k ⊕ Fin C.s) QC}
    (hW : C.RepW G pW Wm) (a : Fin C.k) (j : Fin C.s) {q : ℕ} (hq : q < 2) :
    ((G (C.wP pW a (C.k + j) q) : ℤ) : ℚ) = part q (Wm (Sum.inl a) (Sum.inr j)) * 2 ^ C.eV := by
  have hj : C.k + (j : ℕ) < C.k + C.s := by omega
  have ha : (a : ℕ) < C.k + C.s := by omega
  have h := hW ⟨a, ha⟩ ⟨C.k + j, hj⟩ q hq
  rw [fs_symm_castAdd a ha, fs_symm_natAdd j hj] at h
  exact h

theorem wre_eq : ((C.wre : ℤ) : ℚ) = (rootQ C.bZ C.K).re * 2 ^ C.bZ :=
  numQ_eq (rootQ_den C.bZ C.K).1

theorem wim_eq : ((C.wim : ℤ) : ℚ) = (rootQ C.bZ C.K).im * 2 ^ C.bZ :=
  numQ_eq (rootQ_den C.bZ C.K).2

/-- **One rounded row-matrix product**: the shift by `m` of `∑_l a_l b_l`, with `a_l` of scale
`S_a` and `b_l` of scale `S_b`, `S_a S_b = 2^{bb} 2^m`, is the numerator of the evaluator's
rounding `rnd_{bb}(∑_l P_l Q_l)` at scale `2^{bb}`. -/
theorem sum_rnd {G : ℕ → ℤ} {n q : ℕ} (hq : q < 2) {a b : ℕ → ℕ → ℕ} {P Q : Fin n → QC}
    {Sa Sb : ℚ} {bb m : ℕ}
    (ha : ∀ l : Fin n, ((G (a l 0) : ℤ) : ℚ) = (P l).re * Sa ∧ ((G (a l 1) : ℤ) : ℚ) = (P l).im * Sa)
    (hb : ∀ l : Fin n, ((G (b l 0) : ℤ) : ℚ) = (Q l).re * Sb ∧ ((G (b l 1) : ℤ) : ℚ) = (Q l).im * Sb)
    (hS : Sa * Sb = 2 ^ bb * 2 ^ m) :
    (((sar (sumE ((List.range n).map fun l =>
      cmulE q (var (a l 0)) (var (a l 1)) (var (b l 0)) (var (b l 1)))) m).eval G : ℤ) : ℚ) =
      part q (rndC bb (∑ l, P l * Q l)) * 2 ^ bb := by
  have hm : (0 : ℕ) < 2 ^ m := by positivity
  have hcast : ((2 ^ m : ℕ) : ℤ) = 2 ^ m := by push_cast; rfl
  have hsum : ∀ l : Fin n,
      (((cmulE q (var (a l 0)) (var (a l 1)) (var (b l 0)) (var (b l 1))).eval G : ℤ) : ℚ) =
        part q (P l * Q l) * (Sa * Sb) := fun l =>
    cmul_part hq (ha l).1 (ha l).2 (hb l).1 (hb l).2
  rw [part_rndC]
  simp only [eval]
  rw [← hcast]
  refine SelC.div_rnd hm ?_
  rw [eval_sumE, List.map_map, SelC.listSum_range, Finset.sum_range]
  push_cast
  simp only [Function.comp_apply]
  rw [Finset.sum_congr rfl (fun l _ => hsum l), ← Finset.sum_mul, part_sum, hS]
  ring

theorem sum_zero {G : ℕ → ℤ} {n q m : ℕ} {a b : ℕ → ℕ → ℕ} (ha : ∀ l < n, ∀ q' < 2, G (a l q') = 0) :
    (sar (sumE ((List.range n).map fun l =>
      cmulE q (var (a l 0)) (var (a l 1)) (var (b l 0)) (var (b l 1)))) m).eval G = 0 := by
  simp only [eval]
  rw [eval_sumE, List.map_map, SelC.listSum_range, Finset.sum_eq_zero, Int.zero_ediv]
  intro l hl
  have hl' := Finset.mem_range.1 hl
  simp only [Function.comp_apply, SelC.eval_cmulE, ha l hl' 0 (by norm_num),
    ha l hl' 1 (by norm_num)]
  split_ifs <;> ring

theorem pathRow_zero_get {s b : ℕ} (Zt X : QArr s s) (i j : Fin s) :
    (pathRow b Zt X i 0).get 0 j = Zt.get i j := by
  simp [pathRow]

theorem pathRow_succ_get {s b : ℕ} (Zt X : QArr s s) (i : Fin s) (h : ℕ) (j : Fin s) :
    (pathRow b Zt X i (h + 1)).get 0 j =
      rndC b (∑ l, (pathRow b Zt X i h).get 0 l * X.get l j) := by
  simp [pathRow, rndM, Matrix.mul_apply]

theorem pathOut_get {s k b : ℕ} (u : QArr 1 s) (Ct : QArr s k) (a : Fin k) :
    (pathOut b u Ct).get 0 a = rndC b (∑ l, u.get 0 l * Ct.get l a) := by
  simp [pathOut, rndM, Matrix.mul_apply]

/-- The scale of the path row `h`. -/
abbrev scU (h : ℕ) : ℕ := if h = 0 then C.bZ else C.bR

/-- **The inputs of a column-word block.** -/
structure CIn (pq pρ pκ pW pB o : ℕ) (G : ℕ → ℤ) (q ρ κ A : ℕ) : Prop where
  fix : IsFix (C.Col pq pρ pκ pW pB o) G o
  hq : G pq = (q : ℤ)
  hρ : G pρ = (ρ : ℤ)
  hκ : G pκ = (κ : ℤ)
  hqA : q < 2 ^ A
  hρA : ρ < 2 ^ A
  hκA : κ < 2 ^ A
  hk : 0 < C.k
  hDA : 2 * C.D + C.d + C.Q + 4 ≤ 2 ^ A
  hWA : A + 4 < C.W - 1

namespace CIn

variable {C} {pq pρ pκ pW pB o : ℕ} {G : ℕ → ℤ} {qr ρ κ A : ℕ}
variable (S : C.CIn pq pρ pκ pW pB o G qr ρ κ A)
include S

theorem fixPre : IsFix (List.ofFn fun u : Fin C.nPre => C.preE pq pρ pκ pW pB o u) G o :=
  S.fix.left.left.left.left.left.left

theorem atP {u : ℕ} (hu : u < C.nPre) : G (o + u) = (C.preE pq pρ pκ pW pB o u).eval G :=
  S.fixPre.ofFn ⟨u, hu⟩

theorem atA {u : ℕ} (hu : u < C.nA) : G (o + u) = (C.aE pq pρ pκ o u).eval G := by
  rw [S.atP (by comega), CPar.preE, ite_eq_left hu]

theorem atDs {v : ℕ} (hv : v < 2 * (C.s * C.s)) : G (o + C.oDs + v) = (C.dsE pW o v).eval G := by
  rw [show o + C.oDs + v = o + (C.oDs + v) by omega, S.atP (by comega), CPar.preE,
    ite_eq_right (by comega), ite_eq_left (by comega), show C.oDs + v - C.oDs = v by omega]

theorem atCs {v : ℕ} (hv : v < 2 * (C.s * C.k)) : G (o + C.oCs + v) = (C.csE pW o v).eval G := by
  rw [show o + C.oCs + v = o + (C.oCs + v) by omega, S.atP (by comega), CPar.preE,
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_left (by comega),
    show C.oCs + v - C.oCs = v by omega]

theorem atZ {v : ℕ} (hv : v < C.s * C.nZ) : G (o + C.oZ + v) = (C.zE pB o v).eval G := by
  rw [show o + C.oZ + v = o + (C.oZ + v) by omega, S.atP (by comega), CPar.preE,
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_left (by comega),
    show C.oZ + v - C.oZ = v by omega]

theorem atX {v : ℕ} (hv : v < 2 * (C.s * C.s)) : G (o + C.oX + v) = (C.xE o v).eval G := by
  rw [show o + C.oX + v = o + (C.oX + v) by omega, S.atP (by comega), CPar.preE,
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega),
    ite_eq_left (by comega), show C.oX + v - C.oX = v by omega]

theorem atU {v : ℕ} (hv : v < 2 * (C.L * C.s)) : G (o + C.oU + v) = (C.uE o v).eval G := by
  rw [show o + C.oU + v = o + (C.oU + v) by omega, S.atP (by comega), CPar.preE,
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega),
    ite_eq_right (by comega), ite_eq_left (by comega), show C.oU + v - C.oU = v by omega]

theorem atG {v : ℕ} (hv : v < 2 * (C.L * C.k)) : G (o + C.oG + v) = (C.gE o v).eval G := by
  rw [show o + C.oG + v = o + (C.oG + v) by omega, S.atP (by comega), CPar.preE,
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega),
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_left (by comega), show C.oG + v - C.oG = v by omega]

theorem atM {x : ℕ} (hx : x < C.D) : G (C.mP o x) = (C.mE o x).eval G := by
  rw [show C.mP o x = o + (C.oM + x) by comega, S.atP (by comega), CPar.preE,
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega),
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_left (by comega),
    show C.oM + x - C.oM = x by omega]

theorem atPs {x : ℕ} (hx : x < C.D + 1) : G (C.pP o x) = (C.pE o x).eval G := by
  rw [show C.pP o x = o + (C.oP + x) by comega, S.atP (by comega), CPar.preE,
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega),
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega),
    ite_eq_left (by comega), show C.oP + x - C.oP = x by omega]

theorem atF {x : ℕ} (hx : x < C.D + 1) : G (C.fP o x) = (C.fE o x).eval G := by
  rw [show C.fP o x = o + (C.oF + x) by comega, S.atP (by comega), CPar.preE,
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega),
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega),
    ite_eq_right (by comega), ite_eq_left (by comega), show C.oF + x - C.oF = x by omega]

theorem atE {x : ℕ} (hx : x < C.D + 1) : G (C.eP o x) = (C.eE o x).eval G := by
  rw [show C.eP o x = o + (C.oE + x) by comega, S.atP (by comega), CPar.preE,
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega),
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega),
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_left (by comega), show C.oE + x - C.oE = x by omega]

theorem atE2 {x : ℕ} (hx : x < C.D + 1) : G (C.e2P o x) = (C.e2E o x).eval G := by
  rw [show C.e2P o x = o + (C.oE2 + x) by comega, S.atP (by comega), CPar.preE,
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega),
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega),
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_left (by comega),
    show C.oE2 + x - C.oE2 = x by omega]

theorem atS {j : ℕ} (hj : j < 13) : G (C.sP o j) = (C.sE o j).eval G := by
  rw [show C.sP o j = o + (C.oS + j) by comega, S.atP (by comega), CPar.preE,
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega),
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega),
    ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega), ite_eq_right (by comega),
    show C.oS + j - C.oS = j by omega]

/-! #### The register fields -/

omit S in
theorem absN {a b : ℕ} (ha : a ≤ 2 ^ A) (hb : b ≤ 2 ^ A) : |(a : ℤ) - (b : ℤ)| ≤ 2 ^ (A + 2) := by
  have h1 : (a : ℤ) ≤ 2 ^ A := by exact_mod_cast ha
  have h2 : (b : ℤ) ≤ 2 ^ A := by exact_mod_cast hb
  have h3 : (2 : ℤ) ^ (A + 2) = 4 * 2 ^ A := by ring
  have h0 : (0 : ℤ) ≤ a := by positivity
  have h0' : (0 : ℤ) ≤ b := by positivity
  rw [abs_le]; constructor <;> linarith

theorem inRq {x : ℤ} (h : |x| ≤ 2 ^ (A + 2)) : InRange C.W x := by
  have hW := S.hWA
  have h1 : (2 : ℤ) ^ (A + 2) ≤ 2 ^ (C.W - 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e : (2 : ℤ) ^ (C.W - 1) = 4 * 2 ^ (C.W - 3) := by
    rw [show C.W - 1 = C.W - 3 + 2 by omega, pow_add]; ring
  have h0 : (0 : ℤ) < 2 ^ (C.W - 3) := by positivity
  rw [abs_le] at h
  constructor <;> linarith

theorem dA : C.d ≤ 2 ^ A := by have := S.hDA; omega

theorem kA : C.k ≤ 2 ^ A := by have := S.dA; have : C.d = C.k + C.s := rfl; omega

theorem DA : 2 * C.D ≤ 2 ^ A := by have := S.hDA; omega

theorem QA : C.Q ≤ 2 ^ A := by have := S.hDA; omega

theorem a0_val : G o = ((qr / 2 ^ (C.eSc + 1) : ℕ) : ℤ) := by
  have := S.atA (u := 0) (by comega)
  rw [Nat.add_zero] at this
  rw [this]
  show G pq / 2 ^ (C.eSc + 1) = _
  rw [S.hq, Prm.cast_div_pow]

theorem sc_val : G (o + 1) = ((C.scN qr : ℕ) : ℤ) := by
  rw [S.atA (by comega)]
  show G o - 2 ^ C.eSc * (G o / 2 ^ C.eSc) = _
  rw [S.a0_val, Prm.cast_div_pow, show ((2 : ℤ) ^ C.eSc) = ((2 ^ C.eSc : ℕ) : ℤ) by push_cast; rfl,
    Prm.sub_mul_div]

theorem t_val : G (o + 2) = ((C.tN qr : ℕ) : ℤ) := by
  rw [S.atA (by comega)]
  show G (o + 1) - 2 ^ C.qQ * (G (o + 1) / 2 ^ C.qQ) = _
  rw [S.sc_val, Prm.cast_div_pow, show ((2 : ℤ) ^ C.qQ) = ((2 ^ C.qQ : ℕ) : ℤ) by push_cast; rfl,
    Prm.sub_mul_div]

theorem N_val : G (o + 3) = ((C.NN qr : ℕ) : ℤ) := by
  rw [S.atA (by comega)]
  show G (o + 1) / 2 ^ (C.qQ + C.K₂ + C.K₁) = _
  rw [S.sc_val, Prm.cast_div_pow]

theorem tN_lt : C.tN qr < C.Q := Nat.mod_lt _ (by positivity)

theorem NN_le : C.NN qr ≤ 2 ^ A :=
  ((Nat.div_le_self _ _).trans ((Nat.mod_le _ _).trans (Nat.div_le_self _ _))).trans S.hqA.le

theorem kept_val : G (o + 4) = if ρ < C.k then 1 else 0 := by
  rw [S.atA (by comega)]
  show (geZ C.W (sub (cst ((C.k : ℤ) - 1)) (var pρ))).eval G = _
  have hk := S.hk
  have hD := S.hDA
  have e : (C.k : ℤ) - 1 - (ρ : ℤ) = ((C.k - 1 : ℕ) : ℤ) - (ρ : ℤ) := by omega
  have hkA := S.kA
  rw [FqC.geZ_eq (x := (C.k : ℤ) - 1 - ρ) (by simp only [eval, S.hρ])
    (S.inRq (by rw [e]; exact absN (by omega) S.hρA.le))]
  split_ifs <;> omega

theorem mid_val : G (o + 5) = if C.k ≤ ρ ∧ ρ < C.d then 1 else 0 := by
  rw [S.atA (by comega)]
  show (geZ C.W (sub (var pρ) (cst (C.k : ℤ)))).eval G *
    (geZ C.W (sub (cst ((C.d : ℤ) - 1)) (var pρ))).eval G = _
  have hk := S.hk
  have hD := S.hDA
  have hdk : C.d = C.k + C.s := rfl
  have e : ((C.d : ℕ) : ℤ) - 1 - (ρ : ℤ) = ((C.d - 1 : ℕ) : ℤ) - (ρ : ℤ) := by omega
  have hkA := S.kA
  have hdA := S.dA
  rw [FqC.geZ_eq (x := (ρ : ℤ) - C.k) (by simp only [eval, S.hρ])
      (S.inRq (absN S.hρA.le hkA)),
    FqC.geZ_eq (x := ((C.d : ℕ) : ℤ) - 1 - ρ) (by simp only [eval, S.hρ])
      (S.inRq (by rw [e]; exact absN (by omega) S.hρA.le))]
  split_ifs <;> omega

theorem sel_val : G (o + 6) = if κ < 4 then 1 else 0 := by
  rw [S.atA (by comega)]
  show (geZ C.W (sub (cst 3) (var pκ))).eval G = _
  have h3 : (3 : ℤ) = ((3 : ℕ) : ℤ) := by norm_num
  rw [FqC.geZ_eq (x := 3 - κ) (by simp only [eval, S.hκ])
    (S.inRq (by rw [h3]; exact absN (by have := S.hDA; omega) S.hκA.le))]
  split_ifs <;> omega

theorem Nh_val : G (o + 7) = ((C.NN qr / 2 : ℕ) : ℤ) := by
  rw [S.atA (by comega)]
  show G (o + 3) / 2 ^ 1 = _
  rw [S.N_val, Prm.cast_div_pow, pow_one]

theorem Np_val : G (o + 8) = ((C.NN qr % 2 : ℕ) : ℤ) := by
  rw [S.atA (by comega)]
  show G (o + 3) - 2 * G (o + 7) = _
  rw [S.N_val, S.Nh_val, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) by norm_num, Prm.sub_mul_div]

theorem ok2_val : G (o + 9) = if C.NN qr < 2 * C.D ∧ C.NN qr % 2 = 0 then 1 else 0 := by
  rw [S.atA (by comega)]
  show (geZ C.W (sub (cst (2 * (C.D : ℤ) - 1)) (var (o + 3)))).eval G * (1 - G (o + 8)) = _
  have hD := S.hDA
  have hk := S.hk
  have hD1 : 1 ≤ C.D := by
    simp only [CPar.D]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have e : 2 * (C.D : ℤ) - 1 - (C.NN qr : ℤ) = ((2 * C.D - 1 : ℕ) : ℤ) - (C.NN qr : ℤ) := by omega
  rw [FqC.geZ_eq (x := 2 * (C.D : ℤ) - 1 - C.NN qr) (by simp only [eval, S.N_val])
    (S.inRq (by rw [e]; exact absN (by omega) S.NN_le)), S.Np_val]
  have hp := Nat.mod_lt (C.NN qr) (show 0 < 2 by norm_num)
  by_cases c1 : C.NN qr < 2 * C.D
  · by_cases c2 : C.NN qr % 2 = 0
    · rw [ite_eq_left (by omega), ite_eq_left ⟨c1, c2⟩, c2]; norm_num
    · rw [ite_eq_left (by omega), ite_eq_right (by tauto), show C.NN qr % 2 = 1 by omega]; norm_num
  · rw [ite_eq_right (by omega), ite_eq_right (by tauto)]; norm_num

theorem eq_val {c : ℕ} (hc : c < C.d) : G (o + (10 + c)) = if ρ = c then 1 else 0 := by
  rw [S.atA (u := 10 + c) (by comega), show 10 + c = c + 10 by ring]
  show (Prm.eqW C.W (var pρ) (cst (c : ℤ))).eval G = _
  have hcA : c ≤ 2 ^ A := by have := S.dA; omega
  rw [FqC.eqW_eq (x := (ρ : ℤ)) (y := (c : ℤ)) (by simp only [eval, S.hρ]) rfl
    (S.inRq (absN S.hρA.le hcA)) (S.inRq (absN hcA S.hρA.le))]
  simp only [Nat.cast_inj]

/-! #### The selected matrix -/

variable {Wm : Matrix (Fin C.k ⊕ Fin C.s) (Fin C.k ⊕ Fin C.s) QC}

theorem mix_val {q : ℕ} (hq : q < 2) {x y : WExp} {a b : QC} {Sc : ℚ}
    (hx : ((x.eval G : ℤ) : ℚ) = part q a * Sc) (hy : ((y.eval G : ℤ) : ℚ) = part q b * Sc) :
    (((mixE o q x y).eval G : ℤ) : ℚ) = part q (if κ < 4 then a else star b) * Sc := by
  unfold mixE
  have hs := S.sel_val
  rcases two_cases hq with rfl | rfl
  · rw [ite_eq_left rfl]
    simp only [eval, hs]
    push_cast
    rw [hx, hy]
    split_ifs <;> simp [part_star]
  · rw [ite_eq_right (by norm_num)]
    simp only [eval, hs]
    push_cast
    rw [hx, hy]
    split_ifs <;> simp [part_star]

/-- **The block `D` of the selected matrix.** -/
theorem ds_val (hW : C.RepW G pW Wm) (j l : Fin C.s) {q : ℕ} (hq : q < 2) :
    ((G (C.dsP o j l q) : ℤ) : ℚ) = part q ((C.Vsel κ Wm).toBlocks₂₂ j l) * 2 ^ C.eV := by
  obtain ⟨d1, d2, d3⟩ := dec3 (a := (j : ℕ)) l.2 hq
  have hv : 2 * ((j : ℕ) * C.s + l) + q < 2 * (C.s * C.s) := by
    have := idx_lt j.2 l.2; omega
  rw [show C.dsP o j l q = o + C.oDs + (2 * ((j : ℕ) * C.s + l) + q) from rfl, S.atDs hv]
  unfold dsE
  rw [d1, d2, d3]
  rw [S.mix_val (x := var _) (y := var _) hq (C.w_rr hW j l hq) (C.w_rr hW l j hq)]
  unfold Vsel
  split_ifs <;> rfl

/-- **The block `C` of the selected matrix.** -/
theorem cs_val (hW : C.RepW G pW Wm) (j : Fin C.s) (a : Fin C.k) {q : ℕ} (hq : q < 2) :
    ((G (C.csP o j a q) : ℤ) : ℚ) = part q ((C.Vsel κ Wm).toBlocks₂₁ j a) * 2 ^ C.eV := by
  obtain ⟨d1, d2, d3⟩ := dec3 (a := (j : ℕ)) a.2 hq
  have hv : 2 * ((j : ℕ) * C.k + a) + q < 2 * (C.s * C.k) := by
    have := idx_lt j.2 a.2; omega
  rw [show C.csP o j a q = o + C.oCs + (2 * ((j : ℕ) * C.k + a) + q) from rfl, S.atCs hv]
  unfold csE
  rw [d1, d2, d3]
  rw [S.mix_val (x := var _) (y := var _) hq (C.w_rl hW j a hq) (C.w_lr hW a j hq)]
  unfold Vsel
  split_ifs <;> rfl

/-! #### The phases -/

theorem zs_at {j m f : ℕ} (hj : j < C.s) (hm : m < C.K) (hf : f < 6) :
    G (C.sZ o j m f) = (C.zStep pB o j m f).eval G := by
  have hnZ : C.nZ = 6 * C.K + 2 := rfl
  have hℓ : 2 + 6 * m + f < C.nZ := by omega
  have hv : j * C.nZ + (2 + 6 * m + f) < C.s * C.nZ := by
    have := idx_lt hj hℓ; omega
  rw [show C.sZ o j m f = o + C.oZ + (j * C.nZ + (2 + 6 * m + f)) by comega, S.atZ hv]
  have e1 : (j * C.nZ + (2 + 6 * m + f)) % C.nZ = 2 + 6 * m + f := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hℓ]
  have e2 : (j * C.nZ + (2 + 6 * m + f)) / C.nZ = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hℓ, zero_add]
  unfold zE
  rw [e1, ite_eq_right (by omega), ite_eq_right (by omega), e2,
    show (2 + 6 * m + f - 2) / 6 = m by omega, show (2 + 6 * m + f - 2) % 6 = f by omega]

theorem z_one {j : ℕ} (hj : j < C.s) : G (C.vZ o j 0 0) = C.one ∧ G (C.vZ o j 0 1) = 0 := by
  have hnZ : C.nZ = 6 * C.K + 2 := rfl
  have hv : ∀ ℓ < 2, j * C.nZ + ℓ < C.s * C.nZ := fun ℓ hℓ => by
    have := idx_lt hj (show ℓ < C.nZ by omega); omega
  have e1 : ∀ ℓ < 2, (j * C.nZ + ℓ) % C.nZ = ℓ := fun ℓ hℓ => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_⟩
  · rw [show C.vZ o j 0 0 = o + C.oZ + (j * C.nZ + 0) by comega, S.atZ (hv 0 (by norm_num))]
    unfold zE; rw [e1 0 (by norm_num), ite_eq_left rfl]; rfl
  · rw [show C.vZ o j 0 1 = o + C.oZ + (j * C.nZ + 1) by comega, S.atZ (hv 1 (by norm_num))]
    unfold zE; rw [e1 1 (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]; rfl

theorem z_step {j m : ℕ} (hj : j < C.s) (hm : m < C.K) :
    G (C.sZ o j m 0) = C.one + G (C.bP pB j (C.K - 1 - m)) * (C.wre - C.one) ∧
    G (C.sZ o j m 1) = G (C.bP pB j (C.K - 1 - m)) * C.wim ∧
    G (C.sZ o j m 2) = G (C.vZ o j m 0) * G (C.vZ o j m 0) - G (C.vZ o j m 1) * G (C.vZ o j m 1) ∧
    G (C.sZ o j m 3) = 2 * (G (C.vZ o j m 0) * G (C.vZ o j m 1)) ∧
    G (C.vZ o j (m + 1) 0) = (G (C.sZ o j m 2) * G (C.sZ o j m 0) -
      G (C.sZ o j m 3) * G (C.sZ o j m 1)) / 2 ^ (2 * C.bZ) ∧
    G (C.vZ o j (m + 1) 1) = (G (C.sZ o j m 2) * G (C.sZ o j m 1) +
      G (C.sZ o j m 3) * G (C.sZ o j m 0)) / 2 ^ (2 * C.bZ) := by
  have st : ∀ f < 6, G (C.sZ o j m f) = (C.zStep pB o j m f).eval G := fun f hf =>
    S.zs_at hj hm hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [st 0 (by norm_num)]; unfold zStep; rw [ite_eq_left rfl]; rfl
  · rw [st 1 (by norm_num)]; unfold zStep; rw [ite_eq_right (by norm_num), ite_eq_left rfl]; rfl
  · rw [st 2 (by norm_num)]; unfold zStep
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]; rfl
  · rw [st 3 (by norm_num)]; unfold zStep
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]; rfl
  · rw [show C.vZ o j (m + 1) 0 = C.sZ o j m 4 by comega, st 4 (by norm_num)]; unfold zStep
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_left rfl]; rfl
  · rw [show C.vZ o j (m + 1) 1 = C.sZ o j m 5 by comega, st 5 (by norm_num)]; unfold zStep
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num)]; rfl

/-- **The rounded powering from the top bit**, at scale `2^{b_Z}`. -/
theorem z_chain {cz : ℕ → ℕ} (hB : C.RepB G pB cz) {j : ℕ} (hj : j < C.s) :
    ∀ m ≤ C.K,
      ((G (C.vZ o j m 0) : ℤ) : ℚ) =
        (qpowTop C.bZ (rootQ C.bZ C.K) (cz j / 2 ^ (C.K - m)) m).re * 2 ^ C.bZ ∧
      ((G (C.vZ o j m 1) : ℤ) : ℚ) =
        (qpowTop C.bZ (rootQ C.bZ C.K) (cz j / 2 ^ (C.K - m)) m).im * 2 ^ C.bZ := by
  intro m hm
  induction m with
  | zero =>
    obtain ⟨h0, h1⟩ := S.z_one hj
    rw [h0, h1]
    simp [qpowTop, CPar.one]
  | succ m ih =>
    obtain ⟨a0, a1⟩ := ih (by omega)
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := S.z_step hj (m := m) (by omega)
    set c' := cz j / 2 ^ (C.K - (m + 1)) with hc'
    have hc2 : c' / 2 = cz j / 2 ^ (C.K - m) := by
      rw [hc', Nat.div_div_eq_div_mul, ← pow_succ]
      congr 2; omega
    have hbit : G (C.bP pB j (C.K - 1 - m)) = ((c' % 2 : ℕ) : ℤ) := by
      rw [hB j hj _ (by omega), hc', show C.K - 1 - m = C.K - (m + 1) by omega]
    set v := qpowTop C.bZ (rootQ C.bZ C.K) (c' / 2) m with hv
    rw [hc2] at hv
    rw [← hv] at a0 a1
    set M : QC := if c' % 2 = 1 then rootQ C.bZ C.K else 1 with hM
    have hMre : ((G (C.sZ o j m 0) : ℤ) : ℚ) = M.re * 2 ^ C.bZ := by
      rw [e0, hbit]
      rcases Nat.mod_two_eq_zero_or_one c' with h | h
      · rw [hM, ite_eq_right (by omega), h]; simp [CPar.one]
      · rw [hM, ite_eq_left h, h]; push_cast; rw [← C.wre_eq]; simp only [CPar.one]; push_cast; ring
    have hMim : ((G (C.sZ o j m 1) : ℤ) : ℚ) = M.im * 2 ^ C.bZ := by
      rw [e1, hbit]
      rcases Nat.mod_two_eq_zero_or_one c' with h | h
      · rw [hM, ite_eq_right (by omega), h]; simp
      · rw [hM, ite_eq_left h, h]; push_cast; rw [← C.wim_eq]; ring
    have hsq0 : ((G (C.sZ o j m 2) : ℤ) : ℚ) = (v * v).re * (2 ^ C.bZ * 2 ^ C.bZ) := by
      rw [e2]; push_cast; rw [a0, a1, QC.mul_re]; ring
    have hsq1 : ((G (C.sZ o j m 3) : ℤ) : ℚ) = (v * v).im * (2 ^ C.bZ * 2 ^ C.bZ) := by
      rw [e3]; push_cast; rw [a0, a1, QC.mul_im]; ring
    have hstep : qpowTop C.bZ (rootQ C.bZ C.K) (cz j / 2 ^ (C.K - (m + 1))) (m + 1) =
        rndC C.bZ (v * v * M) := by
      rw [qpowTop, ← hc', hv, hc2]
    have h2b : (0 : ℕ) < 2 ^ (2 * C.bZ) := by positivity
    have hcast : ((2 ^ (2 * C.bZ) : ℕ) : ℤ) = 2 ^ (2 * C.bZ) := by push_cast; rfl
    rw [hstep]
    refine ⟨?_, ?_⟩
    · rw [e4, ← hcast]
      refine SelC.div_rnd h2b ?_
      push_cast
      rw [hsq0, hsq1, hMre, hMim]
      simp only [QC.mul_re, QC.mul_im]
      ring
    · rw [e5, ← hcast]
      refine SelC.div_rnd h2b ?_
      push_cast
      rw [hsq0, hsq1, hMre, hMim]
      simp only [QC.mul_re, QC.mul_im]
      ring

/-- **The phases** `qpow b_Z (rootQ b_Z K) c_j` at scale `2^{b_Z}`. -/
theorem z_val {cz : ℕ → ℕ} (hB : C.RepB G pB cz) (hcz : ∀ j < C.s, cz j < 2 ^ C.K) (j : Fin C.s)
    {q : ℕ} (hq : q < 2) :
    ((G (C.vZ o j C.K q) : ℤ) : ℚ) = part q (C.Zd cz j) * 2 ^ C.bZ := by
  obtain ⟨h0, h1⟩ := S.z_chain hB j.2 C.K le_rfl
  rw [Nat.sub_self, pow_zero, Nat.div_one, ← qpow_eq_top _ _ _ _ (hcz j j.2)] at h0 h1
  rcases two_cases hq with rfl | rfl
  · exact h0
  · exact h1

/-! #### `X = D Z̃`, the path rows and the outputs -/

variable {cz : ℕ → ℕ}

/-- **`X = D Z̃`**: exact products at scale `2^{e_V + b_Z}`. -/
theorem x_val (hW : C.RepW G pW Wm) (hB : C.RepB G pB cz) (hcz : ∀ j < C.s, cz j < 2 ^ C.K)
    (j l : Fin C.s) {q : ℕ} (hq : q < 2) :
    ((G (C.xP o j l q) : ℤ) : ℚ) =
      part q (((C.Vsel κ Wm).toBlocks₂₂ * diagonal (C.Zd cz)) j l) * (2 ^ C.eV * 2 ^ C.bZ) := by
  obtain ⟨d1, d2, d3⟩ := dec3 (a := (j : ℕ)) l.2 hq
  have hv : 2 * ((j : ℕ) * C.s + l) + q < 2 * (C.s * C.s) := by have := idx_lt j.2 l.2; omega
  rw [show C.xP o j l q = o + C.oX + (2 * ((j : ℕ) * C.s + l) + q) from rfl, S.atX hv]
  unfold xE
  rw [d1, d2, d3, Matrix.mul_diagonal]
  exact cmul_part hq (S.ds_val hW j l (q := 0) (by norm_num)) (S.ds_val hW j l (q := 1) (by norm_num))
    (S.z_val hB hcz l (q := 0) (by norm_num)) (S.z_val hB hcz l (q := 1) (by norm_num))

/-- **The path rows** of the evaluator (`pathRow`) for `ρ = k + i`, at scale `2^{b_Z}` (`h = 0`)
or `2^{b_R}`. -/
theorem u_val (hW : C.RepW G pW Wm) (hB : C.RepB G pB cz) (hcz : ∀ j < C.s, cz j < 2 ^ C.K)
    (hbR : C.bR ≤ C.bZ) {Zt Xq : QArr C.s C.s} (hZt : Zt.get = diagonal (C.Zd cz))
    (hXq : Xq.get = (C.Vsel κ Wm).toBlocks₂₂ * diagonal (C.Zd cz)) (i : Fin C.s)
    (hρi : ρ = C.k + i) :
    ∀ h < C.L, ∀ (j : Fin C.s), ∀ q < 2,
      ((G (C.uP o h j q) : ℤ) : ℚ) = part q ((pathRow C.bR Zt Xq i h).get 0 j) * 2 ^ C.scU h := by
  intro h
  induction h with
  | zero =>
    intro hL j q hq
    obtain ⟨d1, d2, d3⟩ := dec3 (a := 0) j.2 hq
    have hv : 2 * (0 * C.s + j) + q < 2 * (C.L * C.s) := by
      have := idx_lt hL j.2; omega
    rw [show C.uP o 0 j q = o + C.oU + (2 * (0 * C.s + j) + q) from rfl, S.atU hv]
    unfold uE
    rw [d1, ite_eq_left rfl, d2, d3, pathRow_zero_get, hZt, diagonal_apply]
    simp only [eval]
    rw [show o + (10 + C.k + (j : ℕ)) = o + (10 + (C.k + j)) by ring, S.eq_val (by comega)]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left hρi, ite_eq_left rfl, one_mul, S.z_val hB hcz i hq]
      rfl
    · have : ρ ≠ C.k + j := fun h' => hij (Fin.ext (by omega))
      rw [ite_eq_right this, ite_eq_right hij]
      simp [part]
  | succ h ih =>
    intro hL j q hq
    obtain ⟨d1, d2, d3⟩ := dec3 (a := h + 1) j.2 hq
    have hv : 2 * ((h + 1) * C.s + j) + q < 2 * (C.L * C.s) := by
      have := idx_lt hL j.2; omega
    rw [show C.uP o (h + 1) j q = o + C.oU + (2 * ((h + 1) * C.s + j) + q) from rfl, S.atU hv]
    unfold uE
    rw [d1, ite_eq_right (by omega), d2, d3, show h + 1 - 1 = h by omega, pathRow_succ_get]
    refine sum_rnd hq (P := fun l => (pathRow C.bR Zt Xq i h).get 0 l) (Q := fun l => Xq.get l j)
      (Sa := 2 ^ C.scU h) (Sb := 2 ^ C.eV * 2 ^ C.bZ)
      (fun l => ⟨ih (by omega) l 0 (by norm_num), ih (by omega) l 1 (by norm_num)⟩)
      (fun l => ?_) ?_
    · rw [hXq]
      exact ⟨S.x_val hW hB hcz l j (q := 0) (by norm_num), S.x_val hW hB hcz l j (q := 1) (by norm_num)⟩
    · unfold scU shU
      split_ifs with h0
      · rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      · rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega

/-- **The outputs** of the evaluator (`pathOut`) for `ρ = k + i`, at scale `2^{b_R}`. -/
theorem g_val (hW : C.RepW G pW Wm) (hB : C.RepB G pB cz) (hcz : ∀ j < C.s, cz j < 2 ^ C.K)
    (hbR : C.bR ≤ C.bZ) {Zt Xq : QArr C.s C.s} (hZt : Zt.get = diagonal (C.Zd cz))
    (hXq : Xq.get = (C.Vsel κ Wm).toBlocks₂₂ * diagonal (C.Zd cz)) {Ct : QArr C.s C.k}
    (hCt : Ct.get = (C.Vsel κ Wm).toBlocks₂₁) (i : Fin C.s) (hρi : ρ = C.k + i)
    {h : ℕ} (hL : h < C.L) (a : Fin C.k) {q : ℕ} (hq : q < 2) :
    ((G (C.gP o h a q) : ℤ) : ℚ) =
      part q ((pathOut C.bR (pathRow C.bR Zt Xq i h) Ct).get 0 a) * 2 ^ C.bR := by
  obtain ⟨d1, d2, d3⟩ := dec3 (a := h) a.2 hq
  have hv : 2 * (h * C.k + a) + q < 2 * (C.L * C.k) := by
    have := idx_lt hL a.2; omega
  rw [show C.gP o h a q = o + C.oG + (2 * (h * C.k + a) + q) from rfl, S.atG hv]
  unfold gE
  rw [d1, d2, d3, pathOut_get]
  refine sum_rnd hq (P := fun l => (pathRow C.bR Zt Xq i h).get 0 l) (Q := fun l => Ct.get l a)
    (Sa := 2 ^ C.scU h) (Sb := 2 ^ C.eV)
    (fun l => ⟨S.u_val hW hB hcz hbR hZt hXq i hρi h hL l 0 (by norm_num),
      S.u_val hW hB hcz hbR hZt hXq i hρi h hL l 1 (by norm_num)⟩)
    (fun l => ?_) ?_
  · rw [hCt]
    exact ⟨S.cs_val hW l a (q := 0) (by norm_num), S.cs_val hW l a (q := 1) (by norm_num)⟩
  · unfold scU shG
    split_ifs with h0
    · rw [← pow_add, ← pow_add]; congr 1; omega
    · rfl

/-- Off the selected indices the path rows vanish. -/
theorem u_zero (hρ : ¬ (C.k ≤ ρ ∧ ρ < C.d)) :
    ∀ h < C.L, ∀ j < C.s, ∀ q < 2, G (C.uP o h j q) = 0 := by
  intro h
  induction h with
  | zero =>
    intro hL j hj q hq
    obtain ⟨d1, d2, d3⟩ := dec3 (a := 0) hj hq
    have hv : 2 * (0 * C.s + j) + q < 2 * (C.L * C.s) := by
      have := idx_lt hL hj; omega
    rw [show C.uP o 0 j q = o + C.oU + (2 * (0 * C.s + j) + q) from rfl, S.atU hv]
    unfold uE
    rw [d1, ite_eq_left rfl, d2]
    simp only [eval]
    rw [show o + (10 + C.k + j) = o + (10 + (C.k + j)) by ring, S.eq_val (by comega),
      ite_eq_right (by comega), zero_mul]
  | succ h ih =>
    intro hL j hj q hq
    obtain ⟨d1, d2, d3⟩ := dec3 (a := h + 1) hj hq
    have hv : 2 * ((h + 1) * C.s + j) + q < 2 * (C.L * C.s) := by
      have := idx_lt hL hj; omega
    rw [show C.uP o (h + 1) j q = o + C.oU + (2 * ((h + 1) * C.s + j) + q) from rfl, S.atU hv]
    unfold uE
    rw [d1, ite_eq_right (by omega), d2, d3]
    exact sum_zero (a := fun l q' => C.uP o (h + 1 - 1) l q')
      (fun l hl q' hq' => by rw [show h + 1 - 1 = h by omega]; exact ih (by omega) l hl q' hq')

theorem g_zero (hρ : ¬ (C.k ≤ ρ ∧ ρ < C.d)) {h a q : ℕ} (hL : h < C.L) (ha : a < C.k)
    (hq : q < 2) : G (C.gP o h a q) = 0 := by
  obtain ⟨d1, d2, d3⟩ := dec3 (a := h) ha hq
  have hv : 2 * (h * C.k + a) + q < 2 * (C.L * C.k) := by
    have := idx_lt hL ha; omega
  rw [show C.gP o h a q = o + C.oG + (2 * (h * C.k + a) + q) from rfl, S.atG hv]
  unfold gE
  rw [d1, d2, d3]
  exact sum_zero (a := fun l q' => C.uP o h l q') (fun l hl q' hq' => S.u_zero hρ h hL l hl q' hq')

end CIn

end CPar

end ClC

end LinearQuerySynthesis
