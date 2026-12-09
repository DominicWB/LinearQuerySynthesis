import LinearQuerySynthesis.Consistency.Generation.CampW9c.CoefAVal
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.ColBlkA

/-!
# The amplitude-coefficient block is a well-formed let-program

* **`CfA.CoefA_ok`**: every entry of `CfA.CoefA W q r Kh pd px py pm o` reads earlier words only,
  when `pd`, `px`, `py` and the mask words `pm, …, pm + K_h + K_F - 1` lie below `o`.
* **`CfA.CIn.allIn_pre`**: on its inputs every entry lies in the range of `W`-bit two's complement
  and the quotients and square roots meet their preconditions, for
  `4 r + 2 q + 2 E + 3 K_h + 12 < W - 1` (`|X|, |Y| ≤ 2^E`).
* **`CfA.CoefA_size`**: the block has at most `43 q + 7 K_h + 28 r + 226` instructions (no residue
  width: `CfB.Coef_size` has `43 q + 49 β + 7 K_h + 28 r + 232`).
-/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace CfA

open SLC SLC.WExp XC Exec CfB

/-! ### The variables read -/

section Vars

variable (W q r Kh : ℕ)

theorem phE_vars {px py o u : ℕ} (hx : px < o) (hy : py < o) (hu : u < 13) :
    (phE W q r px py o u).VarsLt (oP q o + u) := by
  have hoP : oP q o = o + (q + 13) := rfl
  interval_cases u <;> (simp only [phE, reduceIte, Nat.reduceEqDiff]; vlt)

/-- The value positions lie before the signs (for every field index). -/
theorem vPos_lt {o f : ℕ} : vPos q o f < os q o := by
  have hos : os q o = o + (q + 13) + 13 := rfl
  have hoP : oP q o = o + (q + 13) := rfl
  unfold vPos
  split_ifs <;> omega

theorem sgE_vars {o u : ℕ} (hu : u < 8) : (sgE W q o u).VarsLt (os q o + u) := by
  have hv := vPos_lt q (o := o) (f := u / 2)
  unfold sgE
  split_ifs with h0
  · exact geZ_vars W ⟨trivial, show vPos q o (u / 2) < os q o + u by omega⟩
  · exact ⟨show vPos q o (u / 2) < os q o + u by omega, trivial,
      show os q o + 2 * (u / 2) < os q o + u by omega,
      show vPos q o (u / 2) < os q o + u by omega⟩

theorem parE_vars {pm o : ℕ} (hm : pm + (Kh + CoefR.KF r) ≤ o) :
    (parE q r Kh pm o).VarsLt (pP q o) := by
  have hpP : pP q o = o + (q + 13) + 13 + 8 := rfl
  have hos : os q o = o + (q + 13) + 13 := rfl
  unfold parE
  refine ⟨sumF_varsLt _ _ fun i hi => ⟨bitE_varsLt (x := var (o + q + 1))
    (show o + q + 1 < pP q o by omega) _, show pm + i < pP q o by omega⟩,
    sumF_varsLt _ _ fun f hf => ⟨sumF_varsLt _ _ fun i hi =>
      ⟨bitE_varsLt (x := var (os q o + 2 * f + 1)) (show os q o + 2 * f + 1 < pP q o by omega) _,
        show pm + Kh + f * (r + 2) + i < pP q o by
          have : f * (r + 2) + i < CoefR.KF r := by
            unfold CoefR.KF CoefR.SW
            have : f * (r + 2) ≤ 3 * (r + 2) := Nat.mul_le_mul_right _ (by omega)
            omega
          omega⟩,
      show os q o + 2 * f < pP q o by omega,
      show pm + Kh + f * (r + 2) + (r + 1) < pP q o by
          have : f * (r + 2) + (r + 1) < CoefR.KF r := by
            unfold CoefR.KF CoefR.SW
            have : f * (r + 2) ≤ 3 * (r + 2) := Nat.mul_le_mul_right _ (by omega)
            omega
          omega⟩⟩

/-- **The amplitude-coefficient block reads earlier words only.** -/
theorem CoefA_ok {pd px py pm o : ℕ} (hd : pd < o) (hx : px < o) (hy : py < o)
    (hm : pm + (Kh + CoefR.KF r) ≤ o) : XLetsOK (CoefA W q r Kh pd px py pm o) o := by
  unfold CoefA
  refine xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨xLetsOK_append.2
    ⟨xLetsOK_ofFn.2 fun u => flE_vars W q r hd u.2, ?_⟩, ?_⟩, ?_⟩
  · rw [List.length_ofFn]
    refine xLetsOK_ofFn.2 fun u => ?_
    have := phE_vars W q r hx hy u.2
    rwa [show oP q o + (u : ℕ) = o + nF q + u from rfl] at this
  · simp only [List.length_append, List.length_ofFn]
    refine xLetsOK_ofFn.2 fun u => ?_
    have := sgE_vars W q (o := o) u.2
    rwa [show os q o + (u : ℕ) = o + (nF q + 13) + u by unfold os oP; omega] at this
  · simp only [List.length_append, List.length_ofFn]
    intro j hj
    simp only [List.length_singleton, Nat.lt_one_iff] at hj
    subst hj
    simp only [List.getElem_singleton]
    have := parE_vars q r Kh hm
    rwa [show pP q o = o + (nF q + 13 + 8) + 0 by unfold pP os oP; omega] at this

end Vars

/-! ### The ranges of the block -/

section Ranges

namespace CIn

variable {W q r Kh E : ℕ} {pd px py pm o : ℕ} {G : ℕ → ℤ} {d : ℕ} {X Y : ℤ}
  (S : CIn W q r Kh E pd px py pm o G d X Y)
include S

theorem hW' : 4 * r + 2 * q + 2 * E + 3 * Kh + 12 < W - 1 := S.hW

theorem bd_d : |G pd| ≤ 2 ^ q := by
  rw [S.hd, abs_of_nonneg (by positivity)]; exact_mod_cast S.hdQ

theorem bd_cmp {u : ℕ} (hu : u < q + 1) : |G (o + u)| ≤ 2 ^ 0 :=
  abs01 (by rw [S.cmp hu]; split_ifs <;> simp)

theorem bd_h : |G (o + q + 1)| ≤ 2 ^ q := by
  rw [S.h_val, abs_of_nonneg (by positivity)]
  have := S.flagH_le'
  have : q < 2 ^ q := Nat.lt_two_pow_self
  exact_mod_cast (show flagH d ≤ 2 ^ q by omega)

theorem bd_p2 : |G (o + q + 2)| ≤ 2 ^ q := by
  rw [S.p2_val, abs_of_nonneg (by positivity)]
  exact_mod_cast Nat.pow_le_pow_right (by norm_num) S.flagH_le'

theorem g01 : G (o + q + 3) = 0 ∨ G (o + q + 3) = 1 := by
  rw [S.g_val]; split_ifs <;> simp

theorem bd_g : |G (o + q + 3)| ≤ 2 ^ 0 := abs01 S.g01

theorem dv_ge : 1 ≤ G (o + q + 4) := by
  rw [S.dv_val]; split_ifs with h
  · have : (1 : ℤ) ≤ d := by exact_mod_cast h
    linarith
  · exact le_rfl

theorem bd_dv : |G (o + q + 4)| ≤ 2 ^ (q + 2) := by
  rw [abs_of_nonneg (by have := S.dv_ge; omega), S.dv_val]
  have hd : (d : ℤ) ≤ 2 ^ q := by exact_mod_cast S.hdQ
  have h1 : (1 : ℤ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  rw [pow_add]
  split_ifs <;> norm_num <;> linarith

theorem ns_nn : 0 ≤ G (o + q + 5) := by rw [S.ns_val]; positivity

theorem bd_ns : G (o + q + 5) ≤ 2 ^ (2 * r + q) := by
  rw [S.ns_val]
  have h : ((2 ^ flagH d : ℕ) : ℤ) ≤ 2 ^ q := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) S.flagH_le'
    exact_mod_cast this
  have e : (2 : ℤ) ^ (2 * r + q) = 4 ^ r * 2 ^ q := by rw [pow_add, pow_mul]; norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem q6_val : G (o + q + 6) = G (o + q + 5) / G (o + q + 4) := by
  have e := S.fixQ 6 (by norm_num)
  rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl] at e
  exact e

theorem q7_val : G (o + q + 7) = (Nat.sqrt (G (o + q + 6)).toNat : ℤ) := by
  have e := S.fixQ 7 (by norm_num)
  rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl] at e
  exact e

theorem q10_val : G (o + q + 10) = G (o + q + 9) / G (o + q + 4) := by
  have e := S.fixQ 10 (by norm_num)
  rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl] at e
  exact e

theorem q11_val : G (o + q + 11) = (Nat.sqrt (G (o + q + 10)).toNat : ℤ) := by
  have e := S.fixQ 11 (by norm_num)
  rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl] at e
  exact e



theorem bd_q6 : 0 ≤ G (o + q + 6) ∧ G (o + q + 6) ≤ 2 ^ (2 * r + q) := by
  rw [S.q6_val]
  obtain ⟨h1, h2⟩ := _root_.LinearQuerySynthesis.Refined.CfB.CIn.div_bd S.ns_nn S.dv_ge
  exact ⟨h1, h2.trans S.bd_ns⟩

theorem bd_q7 : 0 ≤ G (o + q + 7) ∧ G (o + q + 7) ≤ 2 ^ (2 * r + q) := by
  rw [S.q7_val]
  obtain ⟨h1, h2⟩ := _root_.LinearQuerySynthesis.Refined.CfB.CIn.sqrt_bd S.bd_q6.1
  exact ⟨h1, h2.trans S.bd_q6.2⟩

theorem nc_nn : 0 ≤ G (o + q + 9) ∧ G (o + q + 9) ≤ 2 ^ (2 * r + q + 2) := by
  rw [S.nc_val]
  have hq : (2 : ℤ) ^ (2 * r + q + 2) = 4 ^ r * (4 * 2 ^ q) := by
    rw [pow_add, pow_add, pow_mul]; norm_num; ring
  rw [hq]
  have h4 : (0 : ℤ) < 4 ^ r := by positivity
  split_ifs with h
  · have h1 := two_pow_flagH_lt h
    have hh : ((2 : ℤ) ^ flagH d) ≤ 4 * d := by exact_mod_cast (show 2 ^ flagH d ≤ 4 * d by omega)
    have hd : (d : ℤ) ≤ 2 ^ q := by exact_mod_cast S.hdQ
    have hp : (0 : ℤ) ≤ 2 ^ flagH d := by positivity
    constructor
    · exact mul_nonneg h4.le (by linarith)
    · exact mul_le_mul_of_nonneg_left (by linarith) h4.le
  · constructor
    · simp
    · simp only [mul_zero]; positivity

theorem bd_q10 : 0 ≤ G (o + q + 10) ∧ G (o + q + 10) ≤ 2 ^ (2 * r + q + 2) := by
  rw [S.q10_val]
  obtain ⟨h1, h2⟩ := _root_.LinearQuerySynthesis.Refined.CfB.CIn.div_bd S.nc_nn.1 S.dv_ge
  exact ⟨h1, h2.trans S.nc_nn.2⟩

theorem bd_q11 : 0 ≤ G (o + q + 11) ∧ G (o + q + 11) ≤ 2 ^ (2 * r + q + 2) := by
  rw [S.q11_val]
  obtain ⟨h1, h2⟩ := _root_.LinearQuerySynthesis.Refined.CfB.CIn.sqrt_bd S.bd_q10.1
  exact ⟨h1, h2.trans S.bd_q10.2⟩



/-- **The flag entries.** -/
theorem flE_ok {u : ℕ} (hu : u < nF q) :
    (flE W q r pd o u).AllIn W G ∧ (flE W q r pd o u).Pre G := by
  have hW := S.hW'
  have hn : nF q = q + 13 := rfl
  rcases (show u < q + 1 ∨ u = q + 1 ∨ u = q + 2 ∨ u = q + 3 ∨ u = q + 4 ∨ u = q + 5 ∨
      u = q + 6 ∨ u = q + 7 ∨ u = q + 8 ∨ u = q + 9 ∨ u = q + 10 ∨ u = q + 11 ∨ u = q + 12 by
    omega) with h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [flE, ite_eq_left h]
    exact ⟨(BV.gz (BV.sb (BV.sb (BV.vr S.bd_d) (BV.ct (k := 0) (by simp)))
      (BV.ct (abs_pow2 u)))).allIn (by omega), trivial⟩
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_left rfl]
    exact ⟨(BV.sm (m := 0) (k := 0) fun i hi => BV.vr (S.bd_cmp hi)).allIn (by omega), trivial⟩
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    exact ⟨(BV.ad (BV.ct (k := 0) (by simp)) (BV.sm (m := 0) (k := q) fun i hi =>
      (BV.ml (BV.vr (S.bd_cmp hi)) (BV.ct (abs_pow2 i))).mono (by omega))).allIn (by omega),
      trivial⟩
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    exact ⟨(BV.gz (BV.sb (BV.vr S.bd_d) (BV.ct (k := 0) (by simp)))).allIn (by omega), trivial⟩
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl]
    exact ⟨(BV.sb (BV.ad (BV.ml (BV.ct (k := 2) (by norm_num)) (BV.vr S.bd_d))
      (BV.ct (k := 0) (by simp))) (BV.vr (_root_.LinearQuerySynthesis.Refined.CfB.CIn.absm S.bd_g (Nat.zero_le q)))).allIn (by omega),
      trivial⟩
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl]
    exact ⟨(BV.ml (BV.ct (abs_pow4 r)) (BV.vr S.bd_p2)).allIn (by omega), trivial⟩
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    refine ⟨?_, S.ns_nn, S.dv_ge⟩
    show InRange W (G (o + q + 5) / G (o + q + 4))
    rw [← S.q6_val]
    exact inR2 (_root_.LinearQuerySynthesis.Refined.CfB.CIn.absb S.bd_q6) (by omega)
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    refine ⟨?_, S.bd_q6.1⟩
    show InRange W (Nat.sqrt (G (o + q + 6)).toNat : ℤ)
    rw [← S.q7_val]
    exact inR2 (_root_.LinearQuerySynthesis.Refined.CfB.CIn.absb S.bd_q7) (by omega)
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    exact ⟨(BV.ml (BV.vr (_root_.LinearQuerySynthesis.Refined.CfB.CIn.absm S.bd_g (Nat.zero_le (2 * r + q)))) (BV.vr (_root_.LinearQuerySynthesis.Refined.CfB.CIn.absb S.bd_q7))).allIn
      (by omega), trivial⟩
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl]
    exact ⟨(BV.ml (BV.ct (abs_pow4 r)) (BV.ml (BV.vr (_root_.LinearQuerySynthesis.Refined.CfB.CIn.absm S.bd_g (Nat.zero_le q)))
      (BV.sb (BV.ml (BV.ct (k := 2) (by norm_num)) (BV.vr S.bd_d)) (BV.vr S.bd_p2)))).allIn
      (by omega), trivial⟩
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    refine ⟨?_, S.nc_nn.1, S.dv_ge⟩
    show InRange W (G (o + q + 9) / G (o + q + 4))
    rw [← S.q10_val]
    exact inR2 (_root_.LinearQuerySynthesis.Refined.CfB.CIn.absb S.bd_q10) (by omega)
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    refine ⟨?_, S.bd_q10.1⟩
    show InRange W (Nat.sqrt (G (o + q + 10)).toNat : ℤ)
    rw [← S.q11_val]
    exact inR2 (_root_.LinearQuerySynthesis.Refined.CfB.CIn.absb S.bd_q11) (by omega)
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨(BV.ad (BV.ml (BV.vr (_root_.LinearQuerySynthesis.Refined.CfB.CIn.absm S.bd_g (Nat.zero_le (2 * r + q + 2))))
        (BV.vr (_root_.LinearQuerySynthesis.Refined.CfB.CIn.absb S.bd_q11)))
      (BV.ml (BV.sb (BV.ct (k := 0) (by simp)) (BV.vr (_root_.LinearQuerySynthesis.Refined.CfB.CIn.absm S.bd_g (Nat.zero_le _))))
        (BV.ct (abs_pow2 r)))).allIn (by omega), trivial⟩

/-! #### The phase words -/

theorem bd_x2 : 0 ≤ G (oP q o + 3) ∧ G (oP q o + 3) ≤ 2 ^ (2 * r + 2 * E) := by
  obtain ⟨a0, a1⟩ := mul_self_bd S.hXb
  rw [S.x2_val]
  have h4 : (4 : ℤ) ^ r = 2 ^ (2 * r) := by rw [pow_mul]; norm_num
  rw [h4, pow_add]
  exact ⟨mul_nonneg (by positivity) a0, mul_le_mul_of_nonneg_left a1 (by positivity)⟩

theorem bd_y2 : 0 ≤ G (oP q o + 8) ∧ G (oP q o + 8) ≤ 2 ^ (2 * r + 2 * E) := by
  obtain ⟨a0, a1⟩ := mul_self_bd S.hYb
  rw [S.y2_val]
  have h4 : (4 : ℤ) ^ r = 2 ^ (2 * r) := by rw [pow_mul]; norm_num
  rw [h4, pow_add]
  exact ⟨mul_nonneg (by positivity) a0, mul_le_mul_of_nonneg_left a1 (by positivity)⟩

theorem bd_qx : 0 ≤ G (oP q o + 4) ∧ G (oP q o + 4) ≤ 2 ^ (2 * r + 2 * E) := by
  rw [S.qx_raw]
  obtain ⟨h1, h2⟩ := _root_.LinearQuerySynthesis.Refined.CfB.CIn.div_bd S.bd_x2.1 S.bd_m.1
  exact ⟨h1, h2.trans S.bd_x2.2⟩

theorem bd_qy : 0 ≤ G (oP q o + 9) ∧ G (oP q o + 9) ≤ 2 ^ (2 * r + 2 * E) := by
  rw [S.qy_raw]
  obtain ⟨h1, h2⟩ := _root_.LinearQuerySynthesis.Refined.CfB.CIn.div_bd S.bd_y2.1 S.bd_m.1
  exact ⟨h1, h2.trans S.bd_y2.2⟩

theorem bd_sx : 0 ≤ G (oP q o + 5) ∧ G (oP q o + 5) ≤ 2 ^ r := by
  rw [S.sx_val]
  exact ⟨by positivity, by exact_mod_cast Coeffs.sqrtRatio_le r _ _ (Nat.le_add_right _ _)⟩

theorem bd_sy : 0 ≤ G (oP q o + 10) ∧ G (oP q o + 10) ≤ 2 ^ r := by
  rw [S.sy_val]
  exact ⟨by positivity, by exact_mod_cast Coeffs.sqrtRatio_le r _ _ (Nat.le_add_left _ _)⟩

theorem bd_sg : |G (oP q o + 6)| ≤ 2 ^ 0 := by
  rw [S.sgx_val]; unfold Coeffs.sgnI; split_ifs <;> simp

theorem bd_sgy : |G (oP q o + 11)| ≤ 2 ^ 0 := by
  rw [S.sgy_val]; unfold Coeffs.sgnI; split_ifs <;> simp

/-- **The phase entries.** -/
theorem phE_ok {u : ℕ} (hu : u < 13) :
    (phE W q r px py o u).AllIn W G ∧ (phE W q r px py o u).Pre G := by
  have hW := S.hW'
  have hn : |G (oP q o)| ≤ 2 ^ (2 * E + 1) := _root_.LinearQuerySynthesis.Refined.CfB.CIn.absb S.bd_n
  have hz : ∀ K : ℕ, |G (oP q o + 1)| ≤ 2 ^ K := fun K => _root_.LinearQuerySynthesis.Refined.CfB.CIn.absm (abs01 S.z01) (Nat.zero_le K)
  have hs : |G (oP q o + 6)| ≤ 2 ^ r := _root_.LinearQuerySynthesis.Refined.CfB.CIn.absm S.bd_sg (Nat.zero_le r)
  have hs' : |G (oP q o + 11)| ≤ 2 ^ r := _root_.LinearQuerySynthesis.Refined.CfB.CIn.absm S.bd_sgy (Nat.zero_le r)
  have h5 : |G (oP q o + 5)| ≤ 2 ^ r := _root_.LinearQuerySynthesis.Refined.CfB.CIn.absb S.bd_sx
  have h10 : |G (oP q o + 10)| ≤ 2 ^ r := _root_.LinearQuerySynthesis.Refined.CfB.CIn.absb S.bd_sy
  interval_cases u
  · simp only [phE, reduceIte, Nat.reduceEqDiff]
    exact ⟨(BV.ad (BV.ml (BV.vr S.bd_X) (BV.vr S.bd_X))
      (BV.ml (BV.vr S.bd_Y) (BV.vr S.bd_Y))).allIn (by omega), trivial⟩
  · simp only [phE, reduceIte, Nat.reduceEqDiff]
    exact ⟨(BV.gz (BV.sb (BV.ct (k := 0) (by simp)) (BV.vr hn))).allIn (by omega), trivial⟩
  · simp only [phE, reduceIte, Nat.reduceEqDiff]
    exact ⟨(BV.ad (BV.vr hn) (BV.vr (hz _))).allIn (by omega), trivial⟩
  · simp only [phE, reduceIte, Nat.reduceEqDiff]
    exact ⟨(BV.ml (BV.ct (abs_pow4 r)) (BV.ml (BV.vr S.bd_X) (BV.vr S.bd_X))).allIn
      (by omega), trivial⟩
  · simp only [phE, reduceIte, Nat.reduceEqDiff]
    refine ⟨?_, S.bd_x2.1, S.bd_m.1⟩
    show InRange W (G (oP q o + 3) / G (oP q o + 2))
    rw [← S.qx_raw]
    exact inR2 (_root_.LinearQuerySynthesis.Refined.CfB.CIn.absb S.bd_qx) (by omega)
  · simp only [phE, reduceIte, Nat.reduceEqDiff]
    refine ⟨?_, S.bd_qx.1⟩
    show InRange W (Nat.sqrt (G (oP q o + 4)).toNat : ℤ)
    rw [← S.sx_raw]
    exact inR2 h5 (by omega)
  · simp only [phE, reduceIte, Nat.reduceEqDiff]
    exact ⟨(BV.sb (BV.ct (k := 0) (by simp)) (BV.ml (BV.ct (k := 1) (by norm_num))
      (BV.gz (BV.sb (BV.ct (k := 0) (by simp)) (BV.vr S.bd_X))))).allIn (by omega), trivial⟩
  · simp only [phE, reduceIte, Nat.reduceEqDiff]
    exact ⟨(BV.ad (BV.ml (BV.sb (BV.ct (k := 0) (by simp)) (BV.vr (hz r)))
      (BV.ml (BV.vr hs) (BV.vr h5))) (BV.ml (BV.vr (hz r)) (BV.ct (abs_pow2 r)))).allIn
      (by omega), trivial⟩
  · simp only [phE, reduceIte, Nat.reduceEqDiff]
    exact ⟨(BV.ml (BV.ct (abs_pow4 r)) (BV.ml (BV.vr S.bd_Y) (BV.vr S.bd_Y))).allIn
      (by omega), trivial⟩
  · simp only [phE, reduceIte, Nat.reduceEqDiff]
    refine ⟨?_, S.bd_y2.1, S.bd_m.1⟩
    show InRange W (G (oP q o + 8) / G (oP q o + 2))
    rw [← S.qy_raw]
    exact inR2 (_root_.LinearQuerySynthesis.Refined.CfB.CIn.absb S.bd_qy) (by omega)
  · simp only [phE, reduceIte, Nat.reduceEqDiff]
    refine ⟨?_, S.bd_qy.1⟩
    show InRange W (Nat.sqrt (G (oP q o + 9)).toNat : ℤ)
    rw [← S.sy_raw]
    exact inR2 h10 (by omega)
  · simp only [phE, reduceIte, Nat.reduceEqDiff]
    exact ⟨(BV.sb (BV.ct (k := 0) (by simp)) (BV.ml (BV.ct (k := 1) (by norm_num))
      (BV.gz (BV.sb (BV.vr S.bd_Y) (BV.ct (k := 0) (by simp)))))).allIn (by omega), trivial⟩
  · simp only [phE, reduceIte, Nat.reduceEqDiff]
    exact ⟨(BV.ml (BV.sb (BV.ct (k := 0) (by simp)) (BV.vr (hz r)))
      (BV.ml (BV.vr hs') (BV.vr h10))).allIn (by omega), trivial⟩

/-! #### The sign and parity words -/

theorem bd_v {f : ℕ} (hf : f < 4) : |G (vPos q o f)| ≤ 2 ^ r := by
  rw [S.vPos_val hf, Int.abs_eq_natAbs]
  exact_mod_cast S.fV_bd hf

theorem bd_ng {f : ℕ} (hf : f < 4) : |G (os q o + 2 * f)| ≤ 2 ^ 0 :=
  abs01 (by rw [S.ng_val hf]; split_ifs <;> simp)

/-- **The sign entries.** -/
theorem sgE_ok {u : ℕ} (hu : u < 8) : (sgE W q o u).AllIn W G ∧ (sgE W q o u).Pre G := by
  have hW := S.hW'
  have hv := S.bd_v (f := u / 2) (by omega)
  unfold sgE
  split_ifs with h
  · exact ⟨(BV.gz (BV.sb (BV.ct (k := 0) (by simp)) (BV.vr hv))).allIn (by omega), trivial⟩
  · have hs := _root_.LinearQuerySynthesis.Refined.CfB.CIn.absm (S.bd_ng (f := u / 2) (by omega)) (Nat.zero_le r)
    exact ⟨(BV.sb (BV.vr hv) (BV.ml (BV.ct (k := 1) (by norm_num))
      (BV.ml (BV.vr hs) (BV.vr hv)))).allIn (by omega), trivial⟩

theorem bd_mask {j : ℕ} (hj : j < Kh + CoefR.KF r) {x : ℕ} (hx : x = pm + j) (K : ℕ) :
    |G x| ≤ 2 ^ K := by
  rw [hx]
  exact _root_.LinearQuerySynthesis.Refined.CfB.CIn.absm (abs01 (S.hm j hj)) (Nat.zero_le K)

/-- **The parity entry.** -/
theorem parE_ok : (parE q r Kh pm o).AllIn W G ∧ (parE q r Kh pm o).Pre G := by
  have hW := S.hW'
  have hKF : CoefR.KF r = 4 * (r + 2) := by unfold CoefR.KF CoefR.SW; ring
  have hh : |G (o + q + 1)| ≤ 2 ^ (Kh + r) := by
    rw [S.h_val, abs_of_nonneg (by positivity)]
    have h1 : flagH d < 2 ^ Kh := lt_of_le_of_lt S.flagH_le' S.hKh
    have h2 : 2 ^ Kh ≤ 2 ^ (Kh + r) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (show flagH d ≤ 2 ^ (Kh + r) by omega)
  refine ⟨?_, trivial⟩
  unfold parE
  refine (BV.ad (BV.sm (k := 2 * (Kh + r) + 2) fun i hi =>
      (BV.ml (BV.bt (BV.vr hh) i) (BV.vr (S.bd_mask (j := i) (by omega) rfl _))).mono (by omega))
    (BV.sm (k := 2 * (Kh + r) + r + 4) fun f hf => ?_)).allIn (by omega)
  have hf4 : f * (r + 2) ≤ 3 * (r + 2) := Nat.mul_le_mul_right _ (by omega)
  have hv : |G (os q o + 2 * f + 1)| ≤ 2 ^ (Kh + r) := by
    have := S.vPos_val (f := f) hf
    have hm := S.mag_val (f := f) hf
    rw [hm, Int.natCast_natAbs, abs_abs, ← this]
    exact _root_.LinearQuerySynthesis.Refined.CfB.CIn.absm (S.bd_v hf) (by omega)
  have hs : |G (os q o + 2 * f)| ≤ 2 ^ (Kh + r) := _root_.LinearQuerySynthesis.Refined.CfB.CIn.absm (S.bd_ng hf) (Nat.zero_le _)
  exact (BV.ad (BV.sm (k := 2 * (Kh + r) + 2) fun i hi =>
      (BV.ml (BV.bt (BV.vr hv) i)
        (BV.vr (S.bd_mask (j := Kh + f * (r + 2) + i) (by omega) (by ring) _))).mono (by omega))
    (BV.ml (BV.vr hs)
      (BV.vr (S.bd_mask (j := Kh + f * (r + 2) + (r + 1)) (by omega) (by ring) _)))).mono
    (by omega)

/-- **The ranges and preconditions of the amplitude-coefficient block.** -/
theorem allIn_pre : ∀ y ∈ CoefA W q r Kh pd px py pm o, y.AllIn W G ∧ y.Pre G := by
  intro y hy
  simp only [CoefA, List.mem_append, List.mem_ofFn, List.mem_singleton] at hy
  rcases hy with ((⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩) | rfl
  · exact S.flE_ok u.2
  · exact S.phE_ok u.2
  · exact S.sgE_ok u.2
  · exact S.parE_ok

end CIn

end Ranges

/-! ### The size of the block -/

section Size

variable (W q r Kh : ℕ)

theorem phE_sum (px py o : ℕ) : ∑ u : Fin 13, (phE W q r px py o u).size = 48 := by
  rw [Fin.sum_univ_eq_sum_range (fun u => (phE W q r px py o u).size)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, phE, reduceIte,
    Nat.reduceEqDiff, XE.size, WExp.size, geZ_size]

theorem sgE_size_le {o u : ℕ} : (sgE W q o u).size ≤ 5 := by
  unfold sgE
  split_ifs <;> simp only [XE.size, WExp.size, geZ_size] <;> omega

theorem parE_size (pm o : ℕ) : (parE q r Kh pm o).size = 7 * Kh + 28 * r + 47 := by
  simp only [parE, XE.size, WExp.size, sumF_size, bitE_size, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  ring

/-- **The size of the amplitude-coefficient block**: at most `43 q + 7 K_h + 28 r + 226`
instructions (independent of the residue width; `CfB.Coef_size` is `43 q + 49 β + 7 K_h + 28 r + 232`). -/
theorem CoefA_size (pd px py pm o : ℕ) :
    xletsSize (CoefA W q r Kh pd px py pm o) ≤ 43 * q + 7 * Kh + 28 * r + 226 := by
  unfold CoefA
  simp only [xletsSize_append, xletsSize_ofFn]
  have h1 : ∑ u : Fin (nF q), (flE W q r pd o u).size ≤ 43 * q + 91 := flE_sum W q r pd o
  have h2 := phE_sum W q r px py o
  have h4 : ∑ u : Fin 8, (sgE W q o u).size ≤ 8 * 5 := by
    calc _ ≤ ∑ _u : Fin 8, 5 := Finset.sum_le_sum fun u _ => sgE_size_le W q
      _ = _ := by simp
  have h5 : xletsSize [parE q r Kh pm o] = 7 * Kh + 28 * r + 47 := by
    simp only [xletsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      XE.size]
    exact parE_size q r Kh pm o
  omega

end Size

/-! ## Section definitions (`hW_WTA`, `hW_WWA`) -/

/-- **The terminal stage** `WireTA` meets `CIn.hW` for entries with `|X|, |Y| ≤ 2^{e_T + 1}`
(`TmC.TPar.TIn.xy1_bd`, `xy2_bd`). -/
theorem hW_WTA (n p r : ℕ) :
    4 * r + 2 * Prm.qQ n p + 2 * (WireT.eT n p + 1) + 3 * Prm.Kh n p + 12 <
      WireTA.WTA n p r - 1 := by
  unfold WireTA.WTA; omega

/-- **The column stage** `WireCA` meets `CIn.hW` for entries with `|X|, |Y| ≤ 2^{V_W + 1}`. -/
theorem hW_WWA (n p r : ℕ) :
    4 * r + 2 * Prm.qQ n p + 2 * (WireC.VW n p r + 1) + 3 * Prm.Kh n p + 12 <
      WireCA.WWA n p r - 1 := by
  unfold WireCA.WWA; omega

end CfA

end Refined

end LinearQuerySynthesis

