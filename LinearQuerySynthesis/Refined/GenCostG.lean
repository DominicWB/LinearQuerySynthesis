/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCostB
import LinearQuerySynthesis.Refined.GenAll

set_option autoImplicit false

/-!
# The cost of counted generation: the scales and the static bounds

With `T = Tb n p = 2000 (n + p + 1)`:

* every parameter of the refined construction that the counted generator computes from an arithmetic expression is
  at most `Mg = 2^{2000 T}`;
* the counted arithmetic runs at the word size `Zg = 12000 T + 16`, so that `431 Mg⁶ < 2^{Zg}`; an operation on such
  words costs `cg = cB Zg ≤ 2^32 T²`, an operation of the expressions `og ≤ 2^39 T³`.

This file proves the bounds of the atoms of every list of expressions of the refined generator (the terminal stage,
the levels of the column and of the erasure stage, and the rounds of the decoders), with the static facts (well
formed at degree 1, coefficients at most `2000`) by evaluation.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

variable (n p : ℕ)

/-! ### The scales -/

/-- The bound of the parameters. -/
abbrev Mg : ℕ := 2 ^ (2000 * Tb n p)

/-- The word size of the counted arithmetic. -/
abbrev Zg : ℕ := 12000 * Tb n p + 16

/-- The cost of an operation on words of `Zg` bits. -/
abbrev cg : ℕ := cB (Zg n p)

/-- The cost of an operation of the expressions (degree `1`, coefficient `2000`). -/
abbrev og : ℕ := opC (2000 * Tb n p + 2)

theorem one_le_T : 1 ≤ Tb n p := by have := Tb_ge n p; omega

theorem one_le_Mg : 1 ≤ Mg n p := Nat.one_le_two_pow

theorem one_le_Zg : 1 ≤ Zg n p := by unfold Zg; omega

theorem Mg_pow6 : 431 * Mg n p ^ 6 < 2 ^ Zg n p := by
  have e : Mg n p ^ 6 = 2 ^ (12000 * Tb n p) := by
    rw [Mg, ← pow_mul, show 2000 * Tb n p * 6 = 12000 * Tb n p by ring]
  have h9 : 2 ^ (12000 * Tb n p + 9) = 512 * 2 ^ (12000 * Tb n p) := by rw [pow_add]; ring
  have hp : 0 < 2 ^ (12000 * Tb n p) := by positivity
  rw [e]
  calc 431 * 2 ^ (12000 * Tb n p) < 2 ^ (12000 * Tb n p + 9) := by rw [h9]; omega
    _ ≤ 2 ^ Zg n p := Nat.pow_le_pow_right (by norm_num) (by unfold Zg; omega)

theorem lt_Zg {x : ℕ} (h : x ≤ 2 ^ (12000 * Tb n p)) : x < 2 ^ Zg n p :=
  lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by unfold Zg; omega))

theorem le_Mg {x K : ℕ} (hK : K ≤ 2000) (h : x ≤ 2 ^ (K * Tb n p)) : x ≤ Mg n p :=
  h.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hK))

theorem Mg_lt : Mg n p < 2 ^ Zg n p := lt_Zg n p (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem cg_le : cg n p ≤ 2 ^ 32 * Tb n p ^ 2 := by
  have hT := Tb_ge n p
  unfold cg cB Zg
  calc 4 * (2 * (12000 * Tb n p + 16) + 1) ^ 2 ≤ 4 * (24001 * Tb n p) ^ 2 := by gcongr; omega
    _ ≤ 2 ^ 32 * Tb n p ^ 2 := by ring_nf; omega

theorem og_le : og n p ≤ 2 ^ 39 * Tb n p ^ 3 := by
  have hT := Tb_ge n p
  have h := opC_le (Z := 2000 * Tb n p + 2) (c := 2001) (X := Tb n p) (by omega) (by omega)
  calc og n p ≤ 64 * 2001 ^ 3 * Tb n p ^ 3 := h
    _ ≤ 2 ^ 39 * Tb n p ^ 3 := Nat.mul_le_mul_right _ (by norm_num)

/-! ### Lists of expressions -/

/-- **The cost of a list of expressions** with atoms meeting their bounds, well formed at degree `1` with
coefficients at most `2000`. -/
theorem aeG_cost {as : List ℕ} {ca : List SB} (hA : AtomsOK (Tb n p) as ca) {es : List AE}
    (hw : wfL 1 ca es = true) (hm : mxL ca es ≤ 2000) : (evalLC as es).cost ≤ opsL es * og n p := by
  have h := evalLC_cost_le (one_le_T n p) hA (D := 1) (K := 2000) (by decide) es hw hm
  rwa [pow_one] at h

/-- **The values of a list of expressions are at most `Mg`.** -/
theorem aeG_le {as : List ℕ} {ca : List SB} (hA : AtomsOK (Tb n p) as ca) {es : List AE}
    (h : expK ca es ≤ 2000) (i : ℕ) : (es.map (eval as)).getD i 0 ≤ Mg n p :=
  le_of_expK (one_le_T n p) hA h (by norm_num) i

/-! ### Bounds of atoms -/

/-- A value at most `c T` with `c ≤ 2^T`. -/
theorem meets_lin {T v c : ℕ} (h : v ≤ c * T) (hc : c ≤ 2 ^ T) : Meets T v (c, 1, 2, 1) := by
  refine ⟨fun _ => by rw [pow_one]; exact h, fun _ => ?_⟩
  rw [pow_one]
  calc v ≤ c * T := h
    _ ≤ 2 ^ T * 2 ^ T := Nat.mul_le_mul hc Nat.lt_two_pow_self.le
    _ = 2 ^ (2 * T) := by rw [← pow_add]; ring_nf

/-- A value at most `c T²` with `c ≤ 2^T`. -/
theorem meets_sq {T v c : ℕ} (h : v ≤ c * T ^ 2) (hc : c ≤ 2 ^ T) : Meets T v (c, 2, 3, 1) := by
  refine ⟨fun _ => h, fun _ => ?_⟩
  rw [pow_one]
  exact h.trans (poly_le_exp hc)

theorem small_le_T {c : ℕ} (hc : c ≤ 2 ^ 20) : c ≤ 2 ^ Tb n p :=
  hc.trans (Nat.pow_le_pow_right (by norm_num) (by have := Tb_ge n p; omega))

theorem KMc_le : AddrC.KMc n p + 3 ≤ 19 * Tb n p := by
  obtain ⟨-, -, -, -, -, hK₁, -⟩ := GateX.env n p
  have h1 := AddrP.KW_le_Wh n p
  have h2 := (GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h3 := U_le_Tb n p
  unfold AddrC.KMc; omega

theorem KMr_le : AddrR.KMr n p + 3 ≤ 19 * Tb n p := by
  have := KMc_le n p
  unfold AddrC.KMc at this; unfold AddrR.KMr; omega

theorem L_le_T : L n p + 1 ≤ Tb n p := (Tb_facts n p).2.2.1

theorem m_le_T : fieldDeg n ≤ Tb n p := by
  have := (Tb_facts n p).1; unfold fieldDeg; omega

theorem J_le_T : J n ≤ Tb n p := by have := (Tb_facts n p).2.1; omega

/-! ### The terminal stage -/

theorem atomsT : AtomsOK (Tb n p) (aT n p) caT := by
  obtain ⟨hn, hJ, -⟩ := Tb_facts n p
  have hp : p ≤ Tb n p := by unfold Tb; omega
  refine atomsOK_cons (meets_T (by omega)) (atomsOK_cons (meets_T hp) (atomsOK_cons (meets_T (by omega)) ?_))
  exact atomsOK_cons (meets_255 (by have := d0_lt n; omega)) (atomsOK_cons (s_meets n p 1) atomsOK_nil)

/-! ### The levels of the column stage -/

theorem iBC_sum : ∀ i, AddrC.iB n p i = AddrC.KMc n p + 3 + ∑ l ∈ Finset.range i, AddrC.nB n p l
  | 0 => by simp [AddrC.iB]
  | i + 1 => by rw [AddrC.iB, iBC_sum i, Finset.sum_range_succ]; ring

theorem ocC_sum : ∀ i, AddrC.oc n p i = AddrC.nC n p + ∑ l ∈ Finset.range i, AddrC.nE n p l
  | 0 => by simp [AddrC.oc]
  | i + 1 => by rw [AddrC.oc, ocC_sum i, Finset.sum_range_succ]; ring

/-- The static bound of the number of input words of a level of the column stage. -/
abbrev sbNB : SB := (stL caM colNE).getD 0 nb

/-- The static bound of the number of entries of a level of the column stage. -/
abbrev sbNE : SB := (stL caM colNE).getD 1 nb

/-- The static bound of the first input word of a level of the column stage. -/
abbrev sbIB : SB := addB (19, 1, 2, 1) (mulB (1, 1, 1, 1) sbNB)

/-- The static bound of the first entry of a level of the column stage. -/
abbrev sbOC : SB := addB sbIB (mulB (1, 1, 1, 1) sbNE)

/-- The static bounds of the atoms of a level of the column stage. -/
def saC : List SB := caM ++ [sbIB, sbOC, (20736, 2, 3, 1)]

theorem nBC_meets {l : ℕ} (hl : l ≤ J n) : Meets (Tb n p) (AddrC.nB n p l) sbNB := by
  have h := atomsOK_map (one_le_T n p) (atomsMr n p hl) colNE 0
  simp only [colNE_val, List.getD_cons_zero] at h
  exact h

theorem nEC_meets {l : ℕ} (hl : l ≤ J n) : Meets (Tb n p) (AddrC.nE n p l) sbNE := by
  have h := atomsOK_map (one_le_T n p) (atomsMr n p hl) colNE 1
  simp only [colNE_val, List.getD_cons_zero, List.getD_cons_succ] at h
  exact h

theorem iBC_meets {i : ℕ} (hi : i ≤ J n) : Meets (Tb n p) (AddrC.iB n p i) sbIB := by
  have hT := one_le_T n p
  have h2 : (19 : ℕ) ≤ 2 ^ Tb n p := small_le_T n p (by norm_num)
  rw [iBC_sum]
  exact meets_addB hT (meets_lin (KMc_le n p) h2)
    (meets_sum hT (meets_T (by have := J_le_T n p; omega)) fun l hl => nBC_meets n p (by omega))

theorem ocC_meets {i : ℕ} (hi : i ≤ J n) : Meets (Tb n p) (AddrC.oc n p i) sbOC := by
  have hT := one_le_T n p
  rw [ocC_sum]
  exact meets_addB hT (iBC_meets n p le_rfl)
    (meets_sum hT (meets_T (by have := J_le_T n p; omega)) fun l hl => nEC_meets n p (by omega))

theorem WC_meets : Meets (Tb n p) (AddrC.WC n p) (20736, 2, 3, 1) := by
  have h := GateX.WC_le n p
  have hU := U_le_Tb n p
  refine meets_sq ?_ (small_le_T n p (by norm_num))
  calc AddrC.WC n p ≤ 256 * (GateX.U n p * GateX.U n p) := h
    _ ≤ 256 * ((9 * Tb n p) * (9 * Tb n p)) := by gcongr
    _ = 20736 * Tb n p ^ 2 := by ring

theorem atomsC {i : ℕ} (hi : i ≤ J n) : AtomsOK (Tb n p) (aC n p i) saC :=
  atomsOK_append (atomsMr n p hi) (atomsOK_cons (iBC_meets n p hi) (atomsOK_cons (ocC_meets n p hi)
    (atomsOK_cons (WC_meets n p) atomsOK_nil))) (by simp [aMr, caM, caR, ca0])

/-! ### The rounds and the levels of the erasure stage -/

/-- The static bounds of the atoms of a round of a decoder. -/
def saRd : List SB := caM ++ [(1, 1, 1, 1)]

theorem atomsRd {i j : ℕ} (hi : i ≤ J n) (hj : j ≤ Tb n p) : AtomsOK (Tb n p) (aMr n p i ++ [j]) saRd :=
  atomsOK_append (atomsMr n p hi) (atomsOK_single (meets_T hj)) (by simp [aMr, caM, caR, ca0])

/-- The static bound of the number of words of a round. -/
abbrev sbRd : SB := (stL saRd rdE).getD 1 nb

/-- The static bound of the base of the final block of a decoder. -/
abbrev sbORd : SB := mulB (1, 1, 1, 1) sbRd

theorem nRd_meets {i j : ℕ} (hi : i ≤ J n) (hj : j ≤ Tb n p) : Meets (Tb n p) ((dP0 n p i).nRd j) sbRd := by
  have h := atomsOK_map (one_le_T n p) (atomsRd n p hi hj) rdE 1
  simp only [rdE_val, List.getD_cons_zero, List.getD_cons_succ] at h
  exact h

theorem oRd_sum (D : DecC.DPar) : ∀ j, D.oRd j = ∑ t ∈ Finset.range j, D.nRd t
  | 0 => by simp [DecC.DPar.oRd]
  | j + 1 => by rw [DecC.DPar.oRd, oRd_sum D j, Finset.sum_range_succ]

theorem oRdL_meets {i : ℕ} (hi : i ≤ J n) : Meets (Tb n p) (oRdL n p i) sbORd := by
  have hT := one_le_T n p
  have hL := L_le_T n p
  unfold oRdL
  rw [oRd_sum]
  exact meets_sum hT (meets_T (show (dP0 n p i).L + 1 ≤ Tb n p from hL)) fun j hj =>
    nRd_meets n p hi (show j ≤ Tb n p by have : j < (dP0 n p i).L + 1 := hj; change j < L n p + 1 at this; omega)

theorem oRdLW_eq (i : ℕ) : oRdLW n p i = oRdL n p i := by
  unfold oRdLW oRdL
  exact oRd_W n p i (AddrR.WR n p) 0 _

/-- The static bounds of the atoms of the number of entries of a level of the erasure stage. -/
def saRN : List SB := caM ++ [sbORd]

theorem atomsRN {i : ℕ} (hi : i ≤ J n) : AtomsOK (Tb n p) (aMr n p i ++ [oRdL n p i]) saRN :=
  atomsOK_append (atomsMr n p hi) (atomsOK_single (oRdL_meets n p hi)) (by simp [aMr, caM, caR, ca0])

/-- The static bound of the number of entries of a level of the erasure stage. -/
abbrev sbNR : SB := (stL saRN rowNE).getD 0 nb

/-- The static bound of the number of input words of the erasure stage. -/
abbrev sbNIn : SB := addB (19, 1, 2, 1) (mulB (1, 1, 1, 1) (5, 2, 3, 1))

/-- The static bound of the first entry of a level of the erasure stage. -/
abbrev sbOR : SB := addB sbNIn (mulB (1, 1, 1, 1) sbNR)

/-- The static bounds of the atoms of a level of the erasure stage. -/
def saRw : List SB := caM ++ [sbOR, (20736, 2, 3, 1), sbORd, sbORd]

theorem nER_meets {l : ℕ} (hl : l ≤ J n) : Meets (Tb n p) (AddrR.nE n p l) sbNR := by
  have h := atomsOK_map (one_le_T n p) (atomsRN n p hl) rowNE 0
  simp only [rowNE_val, List.getD_cons_zero] at h
  exact h

theorem ocR_sum : ∀ i, AddrR.oc n p i = AddrR.nIn n p + ∑ l ∈ Finset.range i, AddrR.nE n p l
  | 0 => by simp [AddrR.oc]
  | i + 1 => by rw [AddrR.oc, ocR_sum i, Finset.sum_range_succ]; ring

theorem nInR_meets : Meets (Tb n p) (AddrR.nIn n p) sbNIn := by
  have hT := one_le_T n p
  have h2 : (19 : ℕ) ≤ 2 ^ Tb n p := small_le_T n p (by norm_num)
  have h5 : (5 : ℕ) ≤ 2 ^ Tb n p := small_le_T n p (by norm_num)
  have hL := L_le_T n p
  have hm := m_le_T n p
  have hB : AddrR.nB n p ≤ 5 * Tb n p ^ 2 := by
    have hLm : L n p * fieldDeg n ≤ Tb n p * Tb n p := Nat.mul_le_mul (by omega) hm
    have : 5 ≤ Tb n p * Tb n p := le_trans (by norm_num) (Nat.mul_le_mul (Tb_ge n p) (Tb_ge n p))
    unfold AddrR.nB AddrR.nZ; rw [sq]; omega
  show Meets (Tb n p) (AddrR.KMr n p + 3 + J n * AddrR.nB n p) sbNIn
  exact meets_addB hT (meets_lin (KMr_le n p) h2) (meets_mulB hT (meets_T (J_le_T n p)) (meets_sq hB h5))

theorem ocR_meets {i : ℕ} (hi : i ≤ J n) : Meets (Tb n p) (AddrR.oc n p i) sbOR := by
  have hT := one_le_T n p
  rw [ocR_sum]
  exact meets_addB hT (nInR_meets n p)
    (meets_sum hT (meets_T (by have := J_le_T n p; omega)) fun l hl => nER_meets n p (by omega))

theorem WR_meets : Meets (Tb n p) (AddrR.WR n p) (20736, 2, 3, 1) := by
  have h := GateX.WR_le n p
  have hU := U_le_Tb n p
  refine meets_sq ?_ (small_le_T n p (by norm_num))
  calc AddrR.WR n p ≤ 256 * (GateX.U n p * GateX.U n p) := h
    _ ≤ 256 * ((9 * Tb n p) * (9 * Tb n p)) := by gcongr
    _ = 20736 * Tb n p ^ 2 := by ring

theorem atomsRw {i : ℕ} (hi : i ≤ J n) : AtomsOK (Tb n p) (aRw n p i) saRw := by
  refine atomsOK_append (atomsMr n p hi) (atomsOK_cons (ocR_meets n p hi) (atomsOK_cons (WR_meets n p)
    (atomsOK_cons (oRdL_meets n p hi) (atomsOK_cons ?_ atomsOK_nil)))) (by simp [aMr, caM, caR, ca0])
  rw [oRdLW_eq]; exact oRdL_meets n p hi

/-! ### The static facts -/

set_option maxRecDepth 100000 in
theorem smallE_KG : expK ca0 smallE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem smallE_wfG : wfL 1 ca0 smallE = true := by decide
set_option maxRecDepth 100000 in
theorem smallE_mxG : mxL ca0 smallE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem shE_KG : expK ca0 shE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem shE_wfG : wfL 1 ca0 shE = true := by decide
set_option maxRecDepth 100000 in
theorem shE_mxG : mxL ca0 shE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem shE_opsG : opsL shE = 201 := by decide
set_option maxRecDepth 100000 in
theorem wcE_KG : expK ca0 wcE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem wcE_wfG : wfL 1 ca0 wcE = true := by decide
set_option maxRecDepth 100000 in
theorem wcE_mxG : mxL ca0 wcE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem wcE_opsG : opsL wcE = 804 := by decide
set_option maxRecDepth 100000 in
theorem rgE_KG : expK ca0 rgE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem rgE_wfG : wfL 1 ca0 rgE = true := by decide
set_option maxRecDepth 100000 in
theorem rgE_mxG : mxL ca0 rgE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem rgE_opsG : opsL rgE = 544 := by decide
set_option maxRecDepth 100000 in
theorem lvRE_KG : expK caM lvRE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem termPE_KG : expK caT termPE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem termPE_wfG : wfL 1 caT termPE = true := by decide
set_option maxRecDepth 100000 in
theorem termPE_mxG : mxL caT termPE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem termPE_opsG : opsL termPE = 536 := by decide
set_option maxRecDepth 100000 in
theorem termBE_KG : expK caT termBE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem termBE_wfG : wfL 1 caT termBE = true := by decide
set_option maxRecDepth 100000 in
theorem termBE_mxG : mxL caT termBE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem termBE_opsG : opsL termBE = 4644 := by decide
set_option maxRecDepth 100000 in
theorem termNE_KG : expK caT termNE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem termNE_wfG : wfL 1 caT termNE = true := by decide
set_option maxRecDepth 100000 in
theorem termNE_mxG : mxL caT termNE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem termNE_opsG : opsL termNE = 921 := by decide
set_option maxRecDepth 100000 in
theorem colNE_KG : expK caM colNE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem colNE_wfG : wfL 1 caM colNE = true := by decide
set_option maxRecDepth 100000 in
theorem colNE_mxG : mxL caM colNE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem colNE_opsG : opsL colNE = 204 := by decide
set_option maxRecDepth 100000 in
theorem colPE_KG : expK saC colPE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem colPE_wfG : wfL 1 saC colPE = true := by decide
set_option maxRecDepth 100000 in
theorem colPE_mxG : mxL saC colPE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem colPE_opsG : opsL colPE = 602 := by decide
set_option maxRecDepth 100000 in
theorem colBE_KG : expK saC colBE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem colBE_wfG : wfL 1 saC colBE = true := by decide
set_option maxRecDepth 100000 in
theorem colBE_mxG : mxL saC colBE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem colBE_opsG : opsL colBE = 3527 := by decide
set_option maxRecDepth 100000 in
theorem colZE_KG : expK saC colZE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem colZE_wfG : wfL 1 saC colZE = true := by decide
set_option maxRecDepth 100000 in
theorem colZE_mxG : mxL saC colZE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem colZE_opsG : opsL colZE = 416 := by decide
set_option maxRecDepth 100000 in
theorem rdE_KG : expK saRd rdE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem rdE_wfG : wfL 1 saRd rdE = true := by decide
set_option maxRecDepth 100000 in
theorem rdE_mxG : mxL saRd rdE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem rdE_opsG : opsL rdE = 246 := by decide
set_option maxRecDepth 100000 in
theorem rowNE_KG : expK saRN rowNE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem rowNE_wfG : wfL 1 saRN rowNE = true := by decide
set_option maxRecDepth 100000 in
theorem rowNE_mxG : mxL saRN rowNE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem rowNE_opsG : opsL rowNE = 140 := by decide
set_option maxRecDepth 100000 in
theorem rowPE_KG : expK saRw rowPE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem rowPE_wfG : wfL 1 saRw rowPE = true := by decide
set_option maxRecDepth 100000 in
theorem rowPE_mxG : mxL saRw rowPE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem rowPE_opsG : opsL rowPE = 678 := by decide
set_option maxRecDepth 100000 in
theorem rowBE_KG : expK saRw rowBE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem rowBE_wfG : wfL 1 saRw rowBE = true := by decide
set_option maxRecDepth 100000 in
theorem rowBE_mxG : mxL saRw rowBE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem rowBE_opsG : opsL rowBE = 2563 := by decide
set_option maxRecDepth 100000 in
theorem rowDE_KG : expK saRw rowDE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem rowDE_wfG : wfL 1 saRw rowDE = true := by decide
set_option maxRecDepth 100000 in
theorem rowDE_mxG : mxL saRw rowDE ≤ 2000 := by decide
set_option maxRecDepth 100000 in
theorem rowDE_opsG : opsL rowDE = 361 := by decide

end PrmC

end Gen

end LinearQuerySynthesis
