/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ChildBool
import LinearQuerySynthesis.Refined.BinExec

/-!
# The let-program of the phases of one stage

For `s` rows, a grid point given by `nZ` nonnegative words `z_t` and public coefficients `a j t`,
the program computes for every row `j` the exponent `c_j = (∑_t a_{jt} z_t) mod 2^K`, its `K`
bits, and the rounded powering `qpow b w c_j` of a root `w` with numerators `wr`, `wi` at scale
`2^b`, processed from the top bit (`Exec.qpowTop`), as the evaluator's `phaseQB` does.

* `phProg`: the program; `phProg_ok`: every entry reads earlier variables.
* `phV`: the intended values; **`phProg_fix`**: they are a fixed point.
* `phV_x`, `step_val`: the chain words are the numerators of `qpowTop b w (c_j / 2^{K-t}) t` (`phProg_fix`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace PhaseC

open SLC XC Exec

section Layout

variable (nZ s K : ℕ)

/-- The positions: exponents, bits and the chain of the powering. -/
def cI (j : ℕ) : ℕ := nZ + j
def bI (j i : ℕ) : ℕ := nZ + s + (j * K + i)
def xI (j t r : ℕ) : ℕ := nZ + s + s * K + (j * (2 * (K + 1)) + (2 * t + r))

/-- The number of entries. -/
def nPh : ℕ := s + s * K + s * (2 * (K + 1))

end Layout

section Entries

variable (nZ s K b : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ)

/-- `∑_t a_{jt} z_t`. -/
def sumA (j : ℕ) : WExp := ChildC.sumE (fun t => .mul (.cst (a j t)) (.var t)) nZ

/-- The exponent `(∑_t a_{jt} z_t) mod 2^K`. -/
def expE (j : ℕ) : WExp := .sub (sumA nZ a j) (.mul (.cst (2 ^ K)) (.sar (sumA nZ a j) K))

/-- Bit `i` of the exponent of row `j`. -/
def bitE (j i : ℕ) : WExp :=
  .sub (.sar (.var (cI nZ j)) i) (.mul (.cst 2) (.sar (.var (cI nZ j)) (i + 1)))

/-- One rounded step of the powering: `rnd_b(x² · (bit ? w : 1))`, part `r`. -/
def stepE (j t r : ℕ) : WExp :=
  .sar (if r = 0 then
      .sub (.mul (.sub (.mul (.var (xI nZ s K j t 0)) (.var (xI nZ s K j t 0)))
          (.mul (.var (xI nZ s K j t 1)) (.var (xI nZ s K j t 1))))
        (.add (.cst (2 ^ b)) (.mul (.var (bI nZ s K j (K - 1 - t))) (.cst (wr - 2 ^ b)))))
        (.mul (.mul (.cst 2) (.mul (.var (xI nZ s K j t 0)) (.var (xI nZ s K j t 1))))
          (.mul (.var (bI nZ s K j (K - 1 - t))) (.cst wi)))
    else
      .add (.mul (.sub (.mul (.var (xI nZ s K j t 0)) (.var (xI nZ s K j t 0)))
          (.mul (.var (xI nZ s K j t 1)) (.var (xI nZ s K j t 1))))
        (.mul (.var (bI nZ s K j (K - 1 - t))) (.cst wi)))
        (.mul (.mul (.cst 2) (.mul (.var (xI nZ s K j t 0)) (.var (xI nZ s K j t 1))))
          (.add (.cst (2 ^ b)) (.mul (.var (bI nZ s K j (K - 1 - t))) (.cst (wr - 2 ^ b))))))
    (2 * b)

/-- The entry of the chain at relative position `p`. -/
def xEnt (p : ℕ) : WExp :=
  if p % (2 * (K + 1)) / 2 = 0 then (if p % (2 * (K + 1)) % 2 = 0 then .cst (2 ^ b) else .cst 0)
  else stepE nZ s K b wr wi (p / (2 * (K + 1))) (p % (2 * (K + 1)) / 2 - 1)
    (p % (2 * (K + 1)) % 2)

/-- **The program of the phases.** -/
def phProg : List XE :=
  List.ofFn (fun j : Fin s => XE.e (expE nZ K a j)) ++
    (List.ofFn (fun p : Fin (s * K) => XE.e (bitE nZ (p / K) (p % K))) ++
      List.ofFn (fun p : Fin (s * (2 * (K + 1))) => XE.e (xEnt nZ s K b wr wi p)))

theorem phProg_length : (phProg nZ s K b a wr wi).length = nPh s K := by
  simp [phProg, nPh]; omega

end Entries

/-! ### Every entry reads earlier variables -/

section OK

variable {nZ s K b : ℕ} {a : ℕ → ℕ → ℕ} {wr wi : ℤ}

theorem sumA_varsLt (j : ℕ) : (sumA nZ a j).VarsLt nZ :=
  ChildC.varsLt_sumE _ fun _t ht => ⟨trivial, ht⟩

theorem xI_lt {j t r : ℕ} (hj : j < s) (ht : t ≤ K) (hr : r < 2) :
    xI nZ s K j t r < nZ + nPh s K := by
  have : 2 * t + r < 2 * (K + 1) := by omega
  have := CholC.lt_block hj this
  unfold xI nPh; omega

theorem phProg_ok : XLetsOK (phProg nZ s K b a wr wi) nZ := by
  unfold phProg
  refine xLetsOK_append.2 ⟨xLetsOK_ofFn_of_lt fun j => ?_, xLetsOK_append.2 ⟨?_, ?_⟩⟩
  · show WExp.VarsLt _ _
    exact ⟨sumA_varsLt _, trivial, sumA_varsLt _⟩
  · simp only [List.length_ofFn]
    refine xLetsOK_ofFn_of_lt fun p => ?_
    have hp := p.2
    have hK : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
    have hj : (p : ℕ) / K < s := Nat.div_lt_of_lt_mul (hp.trans_eq (Nat.mul_comm s K))
    show WExp.VarsLt _ _
    have h : cI nZ ((p : ℕ) / K) < nZ + s := by unfold cI; omega
    exact ⟨h, trivial, h⟩
  · simp only [List.length_ofFn]
    rw [xLetsOK_ofFn]
    intro p
    have hp := p.2
    have hK1 : 0 < 2 * (K + 1) := by omega
    have hj : (p : ℕ) / (2 * (K + 1)) < s :=
      Nat.div_lt_of_lt_mul (hp.trans_eq (Nat.mul_comm s _))
    have hq : (p : ℕ) % (2 * (K + 1)) < 2 * (K + 1) := Nat.mod_lt _ hK1
    have hpe : (p : ℕ) = (p : ℕ) / (2 * (K + 1)) * (2 * (K + 1)) + (p : ℕ) % (2 * (K + 1)) := by
      have := Nat.div_add_mod (p : ℕ) (2 * (K + 1)); linarith [Nat.mul_comm (2 * (K + 1)) ((p : ℕ) / (2 * (K + 1)))]
    show WExp.VarsLt _ _
    unfold xEnt
    split_ifs with h0 h1
    · trivial
    · trivial
    · -- a step: reads the previous chain words and a bit
      set j := (p : ℕ) / (2 * (K + 1))
      set q := (p : ℕ) % (2 * (K + 1))
      have ht : q / 2 - 1 < K := by omega
      have hx0 : xI nZ s K j (q / 2 - 1) 0 < nZ + s + s * K + p := by
        unfold xI; omega
      have hx1 : xI nZ s K j (q / 2 - 1) 1 < nZ + s + s * K + p := by
        unfold xI; omega
      have hb : bI nZ s K j (K - 1 - (q / 2 - 1)) < nZ + s + s * K + p := by
        have := CholC.lt_block hj (show K - 1 - (q / 2 - 1) < K by omega)
        unfold bI; omega
      unfold stepE
      split_ifs
      · exact ⟨⟨⟨⟨hx0, hx0⟩, ⟨hx1, hx1⟩⟩, trivial, hb, trivial⟩, ⟨trivial, hx0, hx1⟩, hb, trivial⟩
      · exact ⟨⟨⟨⟨hx0, hx0⟩, ⟨hx1, hx1⟩⟩, hb, trivial⟩, ⟨trivial, hx0, hx1⟩, trivial, hb, trivial⟩

end OK

/-! ### The intended values -/

section Values

variable (nZ s K b : ℕ) (a : ℕ → ℕ → ℕ) (w : QC) (zv : ℕ → ℤ)

/-- The exponent of row `j`. -/
def cV (j : ℕ) : ℤ := (∑ t ∈ Finset.range nZ, (a j t : ℤ) * zv t) % 2 ^ K

/-- Bit `i` of the exponent of row `j`. -/
def bV (j i : ℕ) : ℤ := cV nZ K a zv j / 2 ^ i % 2

/-- The numerators of the powering after `t` steps from the top bit. -/
def xV (j t r : ℕ) : ℤ :=
  if r = 0 then numQ b (qpowTop b w ((cV nZ K a zv j).toNat / 2 ^ (K - t)) t).re
  else numQ b (qpowTop b w ((cV nZ K a zv j).toNat / 2 ^ (K - t)) t).im

/-- **The values of the phase program.** -/
def phV (u : ℕ) : ℤ :=
  if u < nZ then zv u
  else if u < nZ + s then cV nZ K a zv (u - nZ)
  else if u < nZ + s + s * K then bV nZ K a zv ((u - nZ - s) / K) ((u - nZ - s) % K)
  else xV nZ K b a w zv ((u - nZ - s - s * K) / (2 * (K + 1)))
    ((u - nZ - s - s * K) % (2 * (K + 1)) / 2) ((u - nZ - s - s * K) % (2 * (K + 1)) % 2)

end Values

section Lookup

variable {nZ s K b : ℕ} {a : ℕ → ℕ → ℕ} {w : QC} {zv : ℕ → ℤ}

theorem phV_z {t : ℕ} (ht : t < nZ) : phV nZ s K b a w zv t = zv t := by
  rw [phV, ite_eq_left ht]

theorem phV_c {j : ℕ} (hj : j < s) : phV nZ s K b a w zv (cI nZ j) = cV nZ K a zv j := by
  rw [phV, cI, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem phV_b {j i : ℕ} (hj : j < s) (hi : i < K) :
    phV nZ s K b a w zv (bI nZ s K j i) = bV nZ K a zv j i := by
  have h1 := CholC.lt_block hj hi
  rw [phV, bI, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show nZ + s + (j * K + i) - nZ - s = j * K + i by omega, (CholC.div_mod_block hi).1,
    (CholC.div_mod_block hi).2]

theorem phV_x {j t r : ℕ} (hj : j < s) (ht : t ≤ K) (hr : r < 2) :
    phV nZ s K b a w zv (xI nZ s K j t r) = xV nZ K b a w zv j t r := by
  have hq : 2 * t + r < 2 * (K + 1) := by omega
  rw [phV, xI, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show nZ + s + s * K + (j * (2 * (K + 1)) + (2 * t + r)) - nZ - s - s * K =
      j * (2 * (K + 1)) + (2 * t + r) by omega, (CholC.div_mod_block hq).1,
    (CholC.div_mod_block hq).2]
  congr 1 <;> omega

end Lookup

/-! ### The values are a fixed point -/

section Fix

variable {nZ s K b : ℕ} {a : ℕ → ℕ → ℕ} {w : QC} {zv : ℕ → ℤ} {wr wi : ℤ}

theorem eval_sumA (j : ℕ) :
    (sumA nZ a j).eval (phV nZ s K b a w zv) = ∑ t ∈ Finset.range nZ, (a j t : ℤ) * zv t := by
  rw [sumA, ChildC.eval_sumE]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [WExp.eval]
  rw [phV_z (Finset.mem_range.1 ht)]

theorem cV_nonneg (j : ℕ) : 0 ≤ cV nZ K a zv j := Int.emod_nonneg _ (by positivity)

theorem cV_lt (j : ℕ) : cV nZ K a zv j < 2 ^ K := Int.emod_lt_of_pos _ (by positivity)

theorem bV_eq (j i : ℕ) :
    bV nZ K a zv j i = (((cV nZ K a zv j).toNat / 2 ^ i % 2 : ℕ) : ℤ) := by
  have h0 := cV_nonneg (nZ := nZ) (K := K) (a := a) (zv := zv) j
  rw [bV]
  conv_lhs => rw [← Int.toNat_of_nonneg h0]
  push_cast
  rfl

theorem den_qpowTop (w : QC) (c : ℕ) : ∀ t, DenC (2 ^ b) (qpowTop b w c t)
  | 0 => DenC.one _
  | _ + 1 => DenC.rnd b _

/-- **One step of the powering chain.** -/
theorem step_val (hw : w = ⟨(wr : ℚ) / 2 ^ b, (wi : ℚ) / 2 ^ b⟩) {j t r : ℕ} (hj : j < s)
    (ht : t < K) (hr : r < 2) :
    xV nZ K b a w zv j (t + 1) r = (stepE nZ s K b wr wi j t r).eval (phV nZ s K b a w zv) := by
  set c := (cV nZ K a zv j).toNat with hc
  set v := qpowTop b w (c / 2 ^ (K - t)) t with hv
  have hv0 : ((phV nZ s K b a w zv (xI nZ s K j t 0) : ℤ) : ℚ) = v.re * 2 ^ b := by
    rw [phV_x hj ht.le (by norm_num)]
    simp only [xV, ite_true]
    exact numQ_eq (den_qpowTop w _ t).1
  have hv1 : ((phV nZ s K b a w zv (xI nZ s K j t 1) : ℤ) : ℚ) = v.im * 2 ^ b := by
    rw [phV_x hj ht.le (by norm_num)]
    simp only [xV, one_ne_zero, ite_false]
    exact numQ_eq (den_qpowTop w _ t).2
  set c' := c / 2 ^ (K - (t + 1)) with hc'
  have hc2 : c' / 2 = c / 2 ^ (K - t) := by
    rw [hc', Nat.div_div_eq_div_mul, ← pow_succ]
    congr 2; omega
  have hbit : phV nZ s K b a w zv (bI nZ s K j (K - 1 - t)) = ((c' % 2 : ℕ) : ℤ) := by
    rw [phV_b hj (by omega), bV_eq, hc', show K - 1 - t = K - (t + 1) by omega]
  set M : QC := if c' % 2 = 1 then w else 1 with hM
  have hMre : (((2 : ℤ) ^ b + ((c' % 2 : ℕ) : ℤ) * (wr - 2 ^ b) : ℤ) : ℚ) = M.re * 2 ^ b := by
    rcases Nat.mod_two_eq_zero_or_one c' with h | h
    · rw [hM, ite_eq_right (by omega), h]; simp
    · rw [hM, ite_eq_left h, h, hw]; push_cast; field_simp; ring
  have hMim : ((((c' % 2 : ℕ) : ℤ) * wi : ℤ) : ℚ) = M.im * 2 ^ b := by
    rcases Nat.mod_two_eq_zero_or_one c' with h | h
    · rw [hM, ite_eq_right (by omega), h]; simp
    · rw [hM, ite_eq_left h, h, hw]; push_cast; field_simp
  have hnew : qpowTop b w (c / 2 ^ (K - (t + 1))) (t + 1) = rndC b (v * v * M) := by
    rw [qpowTop, ← hc', hc2]
  have h2b : (0 : ℕ) < 2 ^ (2 * b) := by positivity
  have hcast : ((2 ^ (2 * b) : ℕ) : ℤ) = 2 ^ (2 * b) := by push_cast; rfl
  have key : ∀ (y : ℤ) (qq : ℚ), (y : ℚ) = qq * 2 ^ b * (2 ^ (2 * b) : ℕ) →
      y / 2 ^ (2 * b) = numQ b (rndQ b qq) := by
    intro y qq hy
    have h1 := SelC.div_rnd h2b hy
    rw [hcast] at h1
    have h2 : ((numQ b (rndQ b qq) : ℤ) : ℚ) = rndQ b qq * 2 ^ b := numQ_eq (den_rndQ b qq)
    exact_mod_cast h1.trans h2.symm
  push_cast at hMre hMim
  rw [xV, ← hc, hnew]
  interval_cases r
  · simp only [ite_true, stepE, WExp.eval, rndC]
    rw [hbit]
    symm
    apply key
    push_cast
    rw [hv0, hv1, hMre, hMim]
    simp only [QC.mul_re, QC.mul_im]
    ring
  · simp only [one_ne_zero, ite_false, stepE, WExp.eval, rndC]
    rw [hbit]
    symm
    apply key
    push_cast
    rw [hv0, hv1, hMre, hMim]
    simp only [QC.mul_re, QC.mul_im]
    ring

/-- **The values are a fixed point of the phase program**, for a root with numerators `wr`, `wi`
at scale `2^b`. -/
theorem phProg_fix (hw : w = ⟨(wr : ℚ) / 2 ^ b, (wi : ℚ) / 2 ^ b⟩) :
    XIsFix (phProg nZ s K b a wr wi) (phV nZ s K b a w zv) nZ := by
  unfold phProg
  refine xIsFix_append.2 ⟨xIsFix_ofFn.2 fun j => ?_, xIsFix_append.2 ⟨?_, ?_⟩⟩
  · -- exponents
    rw [show nZ + (j : ℕ) = cI nZ j from rfl, phV_c j.2]
    show _ = WExp.eval _ _
    simp only [expE, WExp.eval, eval_sumA, cV]
    rw [Int.emod_def]
  · -- bits
    simp only [List.length_ofFn]
    refine xIsFix_ofFn.2 fun p => ?_
    have hp := p.2
    have hK : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
    have hj : (p : ℕ) / K < s := Nat.div_lt_of_lt_mul (hp.trans_eq (Nat.mul_comm s K))
    have hi : (p : ℕ) % K < K := Nat.mod_lt _ hK
    have e : nZ + s + (p : ℕ) = bI nZ s K ((p : ℕ) / K) ((p : ℕ) % K) := by
      unfold bI; have := Nat.div_add_mod (p : ℕ) K; rw [Nat.mul_comm] at this; omega
    rw [e, phV_b hj hi]
    show _ = WExp.eval _ _
    simp only [bitE, WExp.eval]
    rw [phV_c hj, bV, pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity), Int.emod_def]
  · -- the chain
    simp only [List.length_ofFn]
    refine xIsFix_ofFn.2 fun p => ?_
    have hp := p.2
    have hK1 : 0 < 2 * (K + 1) := by omega
    set j := (p : ℕ) / (2 * (K + 1)) with hjdef
    set q := (p : ℕ) % (2 * (K + 1)) with hqdef
    have hj : j < s := Nat.div_lt_of_lt_mul (hp.trans_eq (Nat.mul_comm s _))
    have hq : q < 2 * (K + 1) := Nat.mod_lt _ hK1
    have hpe : nZ + s + s * K + (p : ℕ) = xI nZ s K j (q / 2) (q % 2) := by
      have e1 := Nat.div_add_mod q 2
      have e2 := Nat.div_add_mod (p : ℕ) (2 * (K + 1))
      rw [← hjdef, ← hqdef] at e2
      unfold xI
      rw [e1, Nat.mul_comm j]
      omega
    rw [hpe, phV_x hj (by omega) (Nat.mod_lt _ (by norm_num))]
    show _ = WExp.eval _ (xEnt nZ s K b wr wi p)
    unfold xEnt
    rw [← hjdef, ← hqdef]
    split_ifs with h0 h1
    · simp only [WExp.eval, xV, h0, h1, ite_true, qpowTop, QC.one_re]
      simp only [numQ, one_mul]
      rw [show ((2 : ℚ) ^ b) = ((2 ^ b : ℤ) : ℚ) by push_cast; rfl, Int.floor_intCast]
    · have h1' : q % 2 = 1 := by omega
      simp only [WExp.eval, xV, h0, h1', show (1 : ℕ) ≠ 0 by norm_num, ite_false, qpowTop,
        QC.one_im]
      simp [numQ]
    · have h1 : 1 ≤ q / 2 := Nat.pos_of_ne_zero h0
      have ht : q / 2 - 1 < K := by
        have : q / 2 < K + 1 := Nat.div_lt_of_lt_mul hq
        omega
      have := step_val (nZ := nZ) (a := a) (zv := zv) hw hj ht (Nat.mod_lt q (by norm_num : 0 < 2))
      rwa [show q / 2 - 1 + 1 = q / 2 by omega] at this

end Fix

/-! ### Bounds and ranges -/

section Ranges

variable {nZ s K b w' : ℕ} {a : ℕ → ℕ → ℕ} {w : QC} {zv : ℕ → ℤ} {wr wi : ℤ}

theorem abs_mul_le' {x y X Y : ℤ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- The modulus of the rounded powers. -/
theorem qpowTop_norm_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ε₀ : ℝ} (hwz : ‖QC.toC w - ζ‖ ≤ ε₀)
    (hε₀ : ε₀ ≤ 1 / 16) (hK : (4 : ℝ) ^ K * (ε₀ + 2 * (1 / 2) ^ b) ≤ 1 / 8) {t c : ℕ}
    (ht : t ≤ K) (hc : c < 2 ^ t) : ‖QC.toC (qpowTop b w c t)‖ ≤ 9 / 8 := by
  have hm : (4 : ℝ) ^ t * (ε₀ + 2 * (1 / 2) ^ b) ≤ 1 / 8 := by
    have h1 : (4 : ℝ) ^ t ≤ 4 ^ K := pow_le_pow_right₀ (by norm_num) ht
    have h2 : (0 : ℝ) ≤ ε₀ + 2 * (1 / 2) ^ b := by
      have := (norm_nonneg _).trans hwz; positivity
    nlinarith
  have h := qpow_err b hζ hwz hε₀ t hm c hc
  rw [qpow_eq_top b w t c hc] at h
  have hz : ‖ζ ^ c‖ = 1 := by rw [norm_pow, hζ, one_pow]
  have h4 : (1 : ℝ) ≤ 4 ^ t := one_le_pow₀ (by norm_num)
  have := norm_sub_norm_le (QC.toC (qpowTop b w c t)) (ζ ^ c)
  have h0 : (0 : ℝ) ≤ ε₀ + 2 * (1 / 2) ^ b := by have := (norm_nonneg _).trans hwz; positivity
  nlinarith

/-- `|⌊q 2^b⌋| ≤ 2^{b+1}` for `|q| ≤ 9/8` and `b ≥ 3`. -/
theorem numQ_le {q : ℚ} (hq : |(q : ℝ)| ≤ 9 / 8) (hb : 3 ≤ b) : |numQ b q| ≤ 2 ^ (b + 1) := by
  have h1 := ChildC.abs_floor_le ((q : ℝ) * 2 ^ b)
  have hfl : ((⌊(q : ℝ) * 2 ^ b⌋ : ℤ)) = numQ b q := by
    unfold numQ
    rw [← Rat.floor_cast (α := ℝ)]
    push_cast; rfl
  rw [hfl] at h1
  have h8 : (8 : ℝ) ≤ 2 ^ b := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hb
  have h2 : |(q : ℝ) * 2 ^ b| ≤ 9 / 8 * 2 ^ b := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ b)]
    exact mul_le_mul_of_nonneg_right hq (by positivity)
  have h3 : ((|numQ b q| : ℤ) : ℝ) ≤ 2 ^ (b + 1) := by
    push_cast
    rw [pow_succ]; linarith
  exact_mod_cast h3

end Ranges

section StepRange

variable {nZ s K b W : ℕ} {wr wi : ℤ}

theorem pow_facts (b : ℕ) :
    (2 : ℤ) ^ (b + 1) * 2 ^ (b + 1) = 2 ^ (2 * b + 2) ∧
    (2 : ℤ) ^ (2 * b + 2) + 2 ^ (2 * b + 2) = 2 ^ (2 * b + 3) ∧
    (2 : ℤ) ^ b + 2 ^ (b + 1) ≤ 2 ^ (b + 2) ∧
    (2 : ℤ) ^ b + 2 ^ (b + 2) ≤ 2 ^ (b + 3) ∧
    (2 : ℤ) ^ (2 * b + 3) * 2 ^ (b + 3) = 2 ^ (3 * b + 6) ∧
    (2 : ℤ) ^ (2 * b + 3) * 2 ^ (b + 1) = 2 ^ (3 * b + 4) ∧
    (2 : ℤ) ^ (3 * b + 6) + 2 ^ (3 * b + 4) ≤ 2 ^ (3 * b + 7) ∧
    (2 : ℤ) * 2 ^ (2 * b + 2) = 2 ^ (2 * b + 3) := by
  have e1 : (2 : ℤ) ^ (b + 1) * 2 ^ (b + 1) = 2 ^ (2 * b + 2) := by
    rw [← pow_add]; congr 1; omega
  have e2 : (2 : ℤ) ^ (2 * b + 2) + 2 ^ (2 * b + 2) = 2 ^ (2 * b + 3) := by
    rw [show 2 * b + 3 = (2 * b + 2) + 1 by omega, pow_succ]; ring
  have e5 : (2 : ℤ) ^ (2 * b + 3) * 2 ^ (b + 3) = 2 ^ (3 * b + 6) := by
    rw [← pow_add]; congr 1; omega
  have e6 : (2 : ℤ) ^ (2 * b + 3) * 2 ^ (b + 1) = 2 ^ (3 * b + 4) := by
    rw [← pow_add]; congr 1; omega
  have e8 : (2 : ℤ) * 2 ^ (2 * b + 2) = 2 ^ (2 * b + 3) := by
    rw [show 2 * b + 3 = (2 * b + 2) + 1 by omega, pow_succ]; ring
  have hb0 : (0 : ℤ) ≤ 2 ^ b := by positivity
  have f1 : (2 : ℤ) ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
  have f2 : (2 : ℤ) ^ (b + 2) = 4 * 2 ^ b := by rw [pow_add]; ring
  have f3 : (2 : ℤ) ^ (b + 3) = 8 * 2 ^ b := by rw [pow_add]; ring
  have g0 : (0 : ℤ) ≤ 2 ^ (3 * b + 4) := by positivity
  have g1 : (2 : ℤ) ^ (3 * b + 7) = 8 * 2 ^ (3 * b + 4) := by
    rw [show 3 * b + 7 = (3 * b + 4) + 3 by omega, pow_add]; ring
  have g2 : (2 : ℤ) ^ (3 * b + 6) = 4 * 2 ^ (3 * b + 4) := by
    rw [show 3 * b + 6 = (3 * b + 4) + 2 by omega, pow_add]; ring
  exact ⟨e1, e2, by linarith, by linarith, e5, e6, by linarith, e8⟩

/-- **The ranges of a step of the powering**, for previous words at most `2^{b+1}`, a bit, and a
root with numerators at most `2^{b+1}`: every node is at most `2^{3b+7}`. -/
theorem stepE_allIn {v : ℕ → ℤ} {j t r : ℕ} {T : ℤ}
    (h0 : |v (xI nZ s K j t 0)| ≤ 2 ^ (b + 1)) (h1 : |v (xI nZ s K j t 1)| ≤ 2 ^ (b + 1))
    (hbit : 0 ≤ v (bI nZ s K j (K - 1 - t)) ∧ v (bI nZ s K j (K - 1 - t)) ≤ 1)
    (hwr : |wr| ≤ 2 ^ (b + 1)) (hwi : |wi| ≤ 2 ^ (b + 1)) (hT : (2 : ℤ) ^ (3 * b + 7) ≤ T)
    (hTW : T < 2 ^ (W - 1)) :
    (stepE nZ s K b wr wi j t r).AllIn W v := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := pow_facts b
  have hb0 : (0 : ℤ) ≤ 2 ^ b := by positivity
  have le7 : ∀ k ≤ 3 * b + 7, (2 : ℤ) ^ k ≤ T := fun k hk =>
    le_trans (pow_le_pow_right₀ (by norm_num) hk) hT
  have R : ∀ {x : ℤ} {k : ℕ}, |x| ≤ 2 ^ k → k ≤ 3 * b + 7 → InRange W x := fun hx hk =>
    ChildC.inR (hx.trans (le7 _ hk)) hTW
  set xr := v (xI nZ s K j t 0)
  set xi := v (xI nZ s K j t 1)
  set β := v (bI nZ s K j (K - 1 - t))
  have hβ : |β| ≤ 1 := abs_le.2 ⟨by linarith [hbit.1], hbit.2⟩
  have a1 : |xr * xr| ≤ 2 ^ (2 * b + 2) := by rw [← p1]; exact abs_mul_le' h0 h0
  have a2 : |xi * xi| ≤ 2 ^ (2 * b + 2) := by rw [← p1]; exact abs_mul_le' h1 h1
  have a3 : |xr * xi| ≤ 2 ^ (2 * b + 2) := by rw [← p1]; exact abs_mul_le' h0 h1
  have sqr : |xr * xr - xi * xi| ≤ 2 ^ (2 * b + 3) := by
    rw [← p2]; exact (abs_sub _ _).trans (add_le_add a1 a2)
  have sqi : |2 * (xr * xi)| ≤ 2 ^ (2 * b + 3) := by
    rw [← p8]; exact abs_mul_le' (by norm_num) a3
  have cwr : |wr - 2 ^ b| ≤ 2 ^ (b + 2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (by positivity : (0 : ℤ) < 2 ^ b)]; linarith
  have d1 : |β * (wr - 2 ^ b)| ≤ 2 ^ (b + 2) := by
    have := abs_mul_le' hβ cwr; linarith
  have mre : |2 ^ b + β * (wr - 2 ^ b)| ≤ 2 ^ (b + 3) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by positivity : (0 : ℤ) < 2 ^ b)]; linarith
  have mim : |β * wi| ≤ 2 ^ (b + 1) := by have := abs_mul_le' hβ hwi; linarith
  have q1 : |(xr * xr - xi * xi) * (2 ^ b + β * (wr - 2 ^ b))| ≤ 2 ^ (3 * b + 6) := by
    rw [← p5]; exact abs_mul_le' sqr mre
  have q2 : |2 * (xr * xi) * (β * wi)| ≤ 2 ^ (3 * b + 4) := by rw [← p6]; exact abs_mul_le' sqi mim
  have q3 : |(xr * xr - xi * xi) * (β * wi)| ≤ 2 ^ (3 * b + 4) := by
    rw [← p6]; exact abs_mul_le' sqr mim
  have q4 : |2 * (xr * xi) * (2 ^ b + β * (wr - 2 ^ b))| ≤ 2 ^ (3 * b + 6) := by
    rw [← p5]; exact abs_mul_le' sqi mre
  have s1 : |(xr * xr - xi * xi) * (2 ^ b + β * (wr - 2 ^ b)) - 2 * (xr * xi) * (β * wi)| ≤
      2 ^ (3 * b + 7) := (abs_sub _ _).trans ((add_le_add q1 q2).trans p7)
  have s2 : |(xr * xr - xi * xi) * (β * wi) + 2 * (xr * xi) * (2 ^ b + β * (wr - 2 ^ b))| ≤
      2 ^ (3 * b + 7) := (abs_add_le _ _).trans ((add_le_add q3 q4).trans (by linarith))
  have hb1 : (2 : ℤ) ^ b ≤ 2 ^ (b + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have cb : |(2 : ℤ) ^ b| ≤ 2 ^ (b + 1) := by rw [abs_of_pos (by positivity)]; exact hb1
  have c2 : |(2 : ℤ)| ≤ 2 ^ 1 := by norm_num
  have hβ0 : |β| ≤ 2 ^ 0 := by simpa using hβ
  have t1 : |((xr * xr - xi * xi) * (2 ^ b + β * (wr - 2 ^ b)) - 2 * (xr * xi) * (β * wi)) /
      2 ^ (2 * b)| ≤ 2 ^ (3 * b + 7) := (Int.abs_ediv_le_abs _ _).trans s1
  have t2 : |((xr * xr - xi * xi) * (β * wi) + 2 * (xr * xi) * (2 ^ b + β * (wr - 2 ^ b))) /
      2 ^ (2 * b)| ≤ 2 ^ (3 * b + 7) := (Int.abs_ediv_le_abs _ _).trans s2
  have Rb0 := R h0 (show b + 1 ≤ 3 * b + 7 by omega)
  have Rb1 := R h1 (show b + 1 ≤ 3 * b + 7 by omega)
  have Ra1 := R a1 (show 2 * b + 2 ≤ 3 * b + 7 by omega)
  have Ra2 := R a2 (show 2 * b + 2 ≤ 3 * b + 7 by omega)
  have Ra3 := R a3 (show 2 * b + 2 ≤ 3 * b + 7 by omega)
  have Rsqr := R sqr (show 2 * b + 3 ≤ 3 * b + 7 by omega)
  have Rsqi := R sqi (show 2 * b + 3 ≤ 3 * b + 7 by omega)
  have Rcwr := R cwr (show b + 2 ≤ 3 * b + 7 by omega)
  have Rd1 := R d1 (show b + 2 ≤ 3 * b + 7 by omega)
  have Rmre := R mre (show b + 3 ≤ 3 * b + 7 by omega)
  have Rmim := R mim (show b + 1 ≤ 3 * b + 7 by omega)
  have Rq1 := R q1 (show 3 * b + 6 ≤ 3 * b + 7 by omega)
  have Rq2 := R q2 (show 3 * b + 4 ≤ 3 * b + 7 by omega)
  have Rq3 := R q3 (show 3 * b + 4 ≤ 3 * b + 7 by omega)
  have Rq4 := R q4 (show 3 * b + 6 ≤ 3 * b + 7 by omega)
  have Rs1 := R s1 le_rfl
  have Rs2 := R s2 le_rfl
  have Rt1 := R t1 le_rfl
  have Rt2 := R t2 le_rfl
  have Rcb := R cb (show b + 1 ≤ 3 * b + 7 by omega)
  have Rc2 := R c2 (show 1 ≤ 3 * b + 7 by omega)
  have Rβ := R hβ0 (show 0 ≤ 3 * b + 7 by omega)
  have Rwi := R hwi (show b + 1 ≤ 3 * b + 7 by omega)
  unfold stepE
  split_ifs
  · exact ⟨⟨⟨⟨⟨Rb0, Rb0, Ra1⟩, ⟨Rb1, Rb1, Ra2⟩, Rsqr⟩, ⟨Rcb, ⟨Rβ, Rcwr, Rd1⟩, Rmre⟩, Rq1⟩,
      ⟨⟨Rc2, ⟨Rb0, Rb1, Ra3⟩, Rsqi⟩, ⟨Rβ, Rwi, Rmim⟩, Rq2⟩, Rs1⟩, Rt1⟩
  · exact ⟨⟨⟨⟨⟨Rb0, Rb0, Ra1⟩, ⟨Rb1, Rb1, Ra2⟩, Rsqr⟩, ⟨Rβ, Rwi, Rmim⟩, Rq3⟩,
      ⟨⟨Rc2, ⟨Rb0, Rb1, Ra3⟩, Rsqi⟩, ⟨Rcb, ⟨Rβ, Rcwr, Rd1⟩, Rmre⟩, Rq4⟩, Rs2⟩, Rt2⟩

end StepRange

/-! ### The circuit of the phases -/

section Circuit

variable {nZ s K b W : ℕ} {a : ℕ → ℕ → ℕ} {w : QC} {zv : ℕ → ℤ} {wr wi : ℤ}

/-- The bound on every value of the phase program. -/
def Tph (nZ K b : ℕ) : ℤ := ((nZ : ℤ) + 1) * 2 ^ (2 * K + 3 * b + 8)

theorem le_Tph {k : ℕ} (hk : k ≤ 2 * K + 3 * b + 8) : (2 : ℤ) ^ k ≤ Tph nZ K b := by
  unfold Tph
  have h1 : (2 : ℤ) ^ k ≤ 2 ^ (2 * K + 3 * b + 8) := pow_le_pow_right₀ (by norm_num) hk
  have h2 : (0 : ℤ) ≤ 2 ^ (2 * K + 3 * b + 8) := by positivity
  have h3 : (0 : ℤ) ≤ nZ := Nat.cast_nonneg _
  nlinarith

theorem four_pow_eq (K : ℕ) : (4 : ℤ) ^ K = 2 ^ (2 * K) := by
  rw [pow_mul]; norm_num

theorem nZ4_le_Tph : (nZ : ℤ) * 4 ^ K ≤ Tph nZ K b := by
  unfold Tph
  rw [four_pow_eq]
  have h1 : (2 : ℤ) ^ (2 * K) ≤ 2 ^ (2 * K + 3 * b + 8) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (0 : ℤ) ≤ nZ := Nat.cast_nonneg _
  have h2 : (0 : ℤ) ≤ 2 ^ (2 * K) := by positivity
  nlinarith

variable (hTW : Tph nZ K b < 2 ^ (W - 1))
include hTW

theorem RT {x : ℤ} {k : ℕ} (hx : |x| ≤ 2 ^ k) (hk : k ≤ 2 * K + 3 * b + 8) : InRange W x :=
  ChildC.inR (hx.trans (le_Tph hk)) hTW

theorem sumA_allIn {j : ℕ} (hz : ∀ t < nZ, 0 ≤ zv t ∧ zv t < 2 ^ K) (ha : ∀ t, a j t < 2 ^ K) :
    (sumA nZ a j).AllIn W (phV nZ s K b a w zv) ∧
      0 ≤ (sumA nZ a j).eval (phV nZ s K b a w zv) ∧
      |(sumA nZ a j).eval (phV nZ s K b a w zv)| ≤ nZ * 4 ^ K := by
  have hpos : 0 ≤ (sumA nZ a j).eval (phV nZ s K b a w zv) := by
    rw [eval_sumA]
    exact Finset.sum_nonneg fun t ht => mul_nonneg (by positivity) (hz t (Finset.mem_range.1 ht)).1
  have hterm : ∀ t < nZ, (WExp.mul (.cst (a j t : ℤ)) (.var t)).AllIn W (phV nZ s K b a w zv) ∧
      |(WExp.mul (.cst (a j t : ℤ)) (.var t)).eval (phV nZ s K b a w zv)| ≤ 4 ^ K := by
    intro t ht
    have h1 : |((a j t : ℕ) : ℤ)| ≤ 2 ^ K := by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (ha t).le
    have h2 : |phV nZ s K b a w zv t| ≤ 2 ^ K := by
      rw [phV_z ht, abs_of_nonneg (hz t ht).1]; exact (hz t ht).2.le
    have h3 : |((a j t : ℕ) : ℤ) * phV nZ s K b a w zv t| ≤ 2 ^ (2 * K) := by
      have := abs_mul_le' h1 h2
      rwa [← pow_add, show K + K = 2 * K by omega] at this
    simp only [WExp.AllIn, WExp.eval]
    refine ⟨⟨RT hTW h1 (by omega), RT hTW h2 (by omega), RT hTW h3 (by omega)⟩, ?_⟩
    rw [four_pow_eq]; exact h3
  have h4 : (0 : ℤ) ≤ 4 ^ K := by positivity
  have := ChildC.allIn_sumB (W := W) (n := nZ) h4 hterm nZ4_le_Tph hTW
  exact ⟨this.1, hpos, this.2⟩

theorem expE_allIn {j : ℕ} (hz : ∀ t < nZ, 0 ≤ zv t ∧ zv t < 2 ^ K) (ha : ∀ t, a j t < 2 ^ K) :
    (expE nZ K a j).AllIn W (phV nZ s K b a w zv) := by
  obtain ⟨hA, hS0, hSb⟩ := sumA_allIn (j := j) hTW hz ha
  set S := (sumA nZ a j).eval (phV nZ s K b a w zv) with hS
  have hTn := nZ4_le_Tph (nZ := nZ) (K := K) (b := b)
  have hpk : (0 : ℤ) < 2 ^ K := by positivity
  have q0 : 0 ≤ S / 2 ^ K := Int.ediv_nonneg hS0 hpk.le
  have q1 : |S / 2 ^ K| ≤ (nZ : ℤ) * 4 ^ K := (Int.abs_ediv_le_abs _ _).trans hSb
  have q2 : 2 ^ K * (S / 2 ^ K) ≤ S := Int.mul_ediv_self_le hpk.ne'
  have q3 : |2 ^ K * (S / 2 ^ K)| ≤ (nZ : ℤ) * 4 ^ K := by
    rw [abs_of_nonneg (by positivity)]; exact q2.trans ((le_abs_self S).trans hSb)
  have q4 : |S - 2 ^ K * (S / 2 ^ K)| ≤ 2 ^ K := by
    rw [← Int.emod_def, abs_of_nonneg (Int.emod_nonneg _ hpk.ne')]
    exact (Int.emod_lt_of_pos _ hpk).le
  have hK : |(2 : ℤ) ^ K| ≤ 2 ^ K := by rw [abs_of_pos hpk]
  have I1 : ∀ {x : ℤ}, |x| ≤ (nZ : ℤ) * 4 ^ K → InRange W x := fun hx =>
    ChildC.inR (hx.trans hTn) hTW
  simp only [expE, WExp.AllIn, WExp.eval]
  exact ⟨hA, ⟨RT hTW hK (by omega), ⟨hA, I1 q1⟩, I1 q3⟩, RT hTW q4 (by omega)⟩

theorem bitE_allIn {j i : ℕ} (hj : j < s) :
    (bitE nZ j i).AllIn W (phV nZ s K b a w zv) := by
  have hc := phV_c (nZ := nZ) (K := K) (b := b) (a := a) (w := w) (zv := zv) hj
  have c0 := cV_nonneg (nZ := nZ) (K := K) (a := a) (zv := zv) j
  have c1 := cV_lt (nZ := nZ) (K := K) (a := a) (zv := zv) j
  set c := cV nZ K a zv j
  have hpk : (0 : ℤ) < 2 ^ K := by positivity
  have hcb : |phV nZ s K b a w zv (cI nZ j)| ≤ 2 ^ K := by rw [hc, abs_of_nonneg c0]; exact c1.le
  have d1 : |phV nZ s K b a w zv (cI nZ j) / 2 ^ i| ≤ 2 ^ K := (Int.abs_ediv_le_abs _ _).trans hcb
  have d2 : |phV nZ s K b a w zv (cI nZ j) / 2 ^ (i + 1)| ≤ 2 ^ K :=
    (Int.abs_ediv_le_abs _ _).trans hcb
  have d3 : |2 * (phV nZ s K b a w zv (cI nZ j) / 2 ^ (i + 1))| ≤ 2 ^ (K + 1) := by
    have := abs_mul_le' (show |(2 : ℤ)| ≤ 2 ^ 1 by norm_num) d2
    rwa [← pow_add, Nat.add_comm 1 K] at this
  have d4 : |phV nZ s K b a w zv (cI nZ j) / 2 ^ i -
      2 * (phV nZ s K b a w zv (cI nZ j) / 2 ^ (i + 1))| ≤ 2 ^ 1 := by
    rw [hc, pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity), ← Int.emod_def,
      abs_of_nonneg (Int.emod_nonneg _ (by norm_num))]
    have := Int.emod_lt_of_pos (c / 2 ^ i) (by norm_num : (0 : ℤ) < 2)
    norm_num; omega
  have c2 : |(2 : ℤ)| ≤ 2 ^ 1 := by norm_num
  simp only [bitE, WExp.AllIn, WExp.eval]
  exact ⟨⟨RT hTW hcb (by omega), RT hTW d1 (by omega)⟩, ⟨RT hTW c2 (by omega),
    ⟨RT hTW hcb (by omega), RT hTW d2 (by omega)⟩, RT hTW d3 (by omega)⟩, RT hTW d4 (by omega)⟩

end Circuit

section Circuit2

variable {nZ s K b W : ℕ} {a : ℕ → ℕ → ℕ} {w : QC} {zv : ℕ → ℤ} {wr wi : ℤ}

theorem cV_toNat_lt (j : ℕ) : (cV nZ K a zv j).toNat < 2 ^ K := by
  have h0 := cV_nonneg (nZ := nZ) (K := K) (a := a) (zv := zv) j
  have h1 := cV_lt (nZ := nZ) (K := K) (a := a) (zv := zv) j
  have : ((cV nZ K a zv j).toNat : ℤ) < 2 ^ K := by rw [Int.toNat_of_nonneg h0]; exact h1
  exact_mod_cast this

/-- The hypotheses of `Exec.qpow_err` for the root `w`. -/
structure RootOK (K b : ℕ) (w : QC) where
  ζ : ℂ
  hζ : ‖ζ‖ = 1
  ε₀ : ℝ
  hwz : ‖QC.toC w - ζ‖ ≤ ε₀
  hε₀ : ε₀ ≤ 1 / 16
  hK : (4 : ℝ) ^ K * (ε₀ + 2 * (1 / 2) ^ b) ≤ 1 / 8

theorem xV_le (R : RootOK K b w) (hb3 : 3 ≤ b) {j t r : ℕ} (ht : t ≤ K) :
    |xV nZ K b a w zv j t r| ≤ 2 ^ (b + 1) := by
  have hc := cV_toNat_lt (nZ := nZ) (K := K) (a := a) (zv := zv) j
  have hlt : (cV nZ K a zv j).toNat / 2 ^ (K - t) < 2 ^ t := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show t + (K - t) = K by omega]
    exact hc
  have hn := qpowTop_norm_le R.hζ R.hwz R.hε₀ R.hK ht hlt
  set x := qpowTop b w ((cV nZ K a zv j).toNat / 2 ^ (K - t)) t
  unfold xV
  split_ifs
  · refine numQ_le ?_ hb3
    have := Complex.abs_re_le_norm (QC.toC x)
    rw [QC.toC_re] at this; linarith
  · refine numQ_le ?_ hb3
    have := Complex.abs_im_le_norm (QC.toC x)
    rw [QC.toC_im] at this; linarith

theorem root_num_le (R : RootOK K b w) (hw : w = ⟨(wr : ℚ) / 2 ^ b, (wi : ℚ) / 2 ^ b⟩) :
    |wr| ≤ 2 ^ (b + 1) ∧ |wi| ≤ 2 ^ (b + 1) := by
  have hn : ‖QC.toC w‖ ≤ 17 / 16 := by
    have := norm_sub_norm_le (QC.toC w) R.ζ
    have := R.hwz
    have := R.hε₀
    rw [R.hζ] at *; linarith
  have hp : (0 : ℝ) < 2 ^ b := by positivity
  have key : ∀ (n : ℤ) (y : ℝ), y = (n : ℝ) / 2 ^ b → |y| ≤ 17 / 16 → |n| ≤ 2 ^ (b + 1) := by
    intro n y hy h
    rw [hy, abs_div, abs_of_pos hp, div_le_iff₀ hp] at h
    have : ((|n| : ℤ) : ℝ) ≤ 2 ^ (b + 1) := by push_cast; rw [pow_succ]; nlinarith
    exact_mod_cast this
  constructor
  · refine key wr (QC.toC w).re ?_ ((Complex.abs_re_le_norm _).trans hn)
    rw [hw]; simp
  · refine key wi (QC.toC w).im ?_ ((Complex.abs_im_le_norm _).trans hn)
    rw [hw]; simp

/-- The circuit of the phases. -/
def phCirc (nZ s K b : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ) (W : ℕ) : List Gt :=
  xwcirc W nZ (xletsProg nZ (phProg nZ s K b a wr wi))

/-- The output word of variable `u`. -/
def phOut (nZ s K b : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ) (W u : ℕ) : List ℕ :=
  xwout W nZ (xletsProg nZ (phProg nZ s K b a wr wi))
    (xletsReg nZ (phProg nZ s K b a wr wi) u)

/-- **Every entry of the phase program is in range** at the intended values. -/
theorem phProg_allIn (R : RootOK K b w) (hw : w = ⟨(wr : ℚ) / 2 ^ b, (wi : ℚ) / 2 ^ b⟩)
    (hb3 : 3 ≤ b) (hz : ∀ t < nZ, 0 ≤ zv t ∧ zv t < 2 ^ K) (ha : ∀ j t, a j t < 2 ^ K)
    (hTW : Tph nZ K b < 2 ^ (W - 1)) :
    ∀ y ∈ phProg nZ s K b a wr wi, y.AllIn W (phV nZ s K b a w zv) ∧
      y.Pre (phV nZ s K b a w zv) := by
  obtain ⟨hwr, hwi⟩ := root_num_le R hw
  intro y hy
  simp only [phProg, List.mem_append] at hy
  rcases hy with hy | hy | hy
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
    exact ⟨expE_allIn hTW hz (ha j), trivial⟩
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
    have hp := p.2
    have hK : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
    exact ⟨bitE_allIn hTW (Nat.div_lt_of_lt_mul (hp.trans_eq (Nat.mul_comm s K))), trivial⟩
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
    refine ⟨?_, trivial⟩
    have hp := p.2
    have hK1 : 0 < 2 * (K + 1) := by omega
    set j := (p : ℕ) / (2 * (K + 1)) with hjdef
    set q := (p : ℕ) % (2 * (K + 1)) with hqdef
    have hj : j < s := Nat.div_lt_of_lt_mul (hp.trans_eq (Nat.mul_comm s _))
    have hq : q < 2 * (K + 1) := Nat.mod_lt _ hK1
    show WExp.AllIn _ _ (xEnt nZ s K b wr wi p)
    unfold xEnt
    rw [← hjdef, ← hqdef]
    split_ifs with h0 h1
    · exact RT hTW (show |(2 : ℤ) ^ b| ≤ 2 ^ b by rw [abs_of_pos (by positivity)]) (by omega)
    · exact RT hTW (show |(0 : ℤ)| ≤ 2 ^ 0 by norm_num) (by omega)
    · have h1q : 1 ≤ q / 2 := Nat.pos_of_ne_zero h0
      have hqK : q / 2 < K + 1 := Nat.div_lt_of_lt_mul hq
      have hbit : 0 ≤ phV nZ s K b a w zv (bI nZ s K j (K - 1 - (q / 2 - 1))) ∧
          phV nZ s K b a w zv (bI nZ s K j (K - 1 - (q / 2 - 1))) ≤ 1 := by
        rw [phV_b hj (by omega), bV_eq]
        have := Nat.mod_lt ((cV nZ K a zv j).toNat / 2 ^ (K - 1 - (q / 2 - 1))) (by norm_num :
          0 < 2)
        constructor
        · positivity
        · have : (cV nZ K a zv j).toNat / 2 ^ (K - 1 - (q / 2 - 1)) % 2 ≤ 1 := by omega
          exact_mod_cast this
      refine stepE_allIn (W := W) ?_ ?_ hbit hwr hwi (le_Tph (by omega)) hTW
      · rw [phV_x hj (by omega) (by norm_num)]; exact xV_le R hb3 (by omega)
      · rw [phV_x hj (by omega) (by norm_num)]; exact xV_le R hb3 (by omega)

/-- **The Boolean circuit of the phases.** For nonnegative grid words `z_t < 2^K`, coefficients
`a_{jt} < 2^K`, a root `w` with numerators `wr`, `wi` at scale `2^b ≥ 8` satisfying the hypotheses
of `qpow_err`, and a word length with `(nZ + 1)·2^{2K+3b+8} < 2^{W-1}`, the circuit is well formed,
has at most `2 + 32W²·size` gates, and the final chain words of row `j` hold the numerators of
`qpow b w c_j` at scale `2^b`, `c_j = (∑_t a_{jt} z_t) mod 2^K`. -/
theorem ph_circuit (R : RootOK K b w) (hw : w = ⟨(wr : ℚ) / 2 ^ b, (wi : ℚ) / 2 ^ b⟩)
    (hb3 : 3 ≤ b) (hz : ∀ t < nZ, 0 ≤ zv t ∧ zv t < 2 ^ K) (ha : ∀ j t, a j t < 2 ^ K)
    (hTW : Tph nZ K b < 2 ^ (W - 1)) :
    WF (nZ * W) (phCirc nZ s K b a wr wi W) ∧
      (phCirc nZ s K b a wr wi W).length ≤ 2 + 32 * W ^ 2 * xletsSize (phProg nZ s K b a wr wi) ∧
      ∀ j < s,
        Holds (run (inBits W nZ zv) (nZ * W) (phCirc nZ s K b a wr wi W))
          (phOut nZ s K b a wr wi W (xI nZ s K j K 0)) W
          (numQ b (qpow b w (cV nZ K a zv j).toNat).re) ∧
        Holds (run (inBits W nZ zv) (nZ * W) (phCirc nZ s K b a wr wi W))
          (phOut nZ s K b a wr wi W (xI nZ s K j K 1)) W
          (numQ b (qpow b w (cV nZ K a zv j).toNat).im) := by
  obtain ⟨hwr, hwi⟩ := root_num_le R hw
  have hfix := phProg_fix (nZ := nZ) (s := s) (K := K) (b := b) (a := a) (w := w) (zv := zv) hw
  have hx : ∀ u < nZ, zv u = phV nZ s K b a w zv u := fun u hu => (phV_z hu).symm
  have hin : ∀ u < nZ, InRange W (phV nZ s K b a w zv u) := fun u hu => by
    rw [phV_z hu]
    exact RT hTW (show |zv u| ≤ 2 ^ K by rw [abs_of_nonneg (hz u hu).1]; exact (hz u hu).2.le)
      (by omega)
  have hall := phProg_allIn (s := s) R hw hb3 hz ha hTW
  have hW1 : 1 ≤ W := by
    by_contra hW
    have hW0 : W = 0 := by omega
    subst hW0
    have h8 := le_Tph (nZ := nZ) (K := K) (b := b) (show 8 ≤ 2 * K + 3 * b + 8 by omega)
    norm_num at hTW h8
    linarith
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW1 phProg_ok hx hin hfix hall
  refine ⟨c1, c3, fun j hj => ⟨?_, ?_⟩⟩
  · have hlt : xI nZ s K j K 0 < nZ + (phProg nZ s K b a wr wi).length := by
      rw [phProg_length]; exact xI_lt hj le_rfl (by norm_num)
    have := c2 _ hlt
    rwa [phV_x hj le_rfl (by norm_num), xV, ite_eq_left rfl, Nat.sub_self, pow_zero, Nat.div_one,
      ← qpow_eq_top b w K _ (cV_toNat_lt j)] at this
  · have hlt : xI nZ s K j K 1 < nZ + (phProg nZ s K b a wr wi).length := by
      rw [phProg_length]; exact xI_lt hj le_rfl (by norm_num)
    have := c2 _ hlt
    rwa [phV_x hj le_rfl (by norm_num), xV, ite_eq_right one_ne_zero, Nat.sub_self, pow_zero,
      Nat.div_one, ← qpow_eq_top b w K _ (cV_toNat_lt j)] at this

end Circuit2

/-! ### The phases of the binary grid -/

section Binary

variable {L m : ℕ}

theorem dec_lt {t : ℕ} (h : t < L * m) : t / m < L := Nat.div_lt_of_lt_mul (h.trans_eq (Nat.mul_comm L m))

theorem dec_mod {t : ℕ} (h : t < L * m) : t % m < m :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))

/-- The words of a grid point: `z₀`, then `z_{u,h}` at position `1 + u·m + h`. -/
def gridWord (z : BGrid L m) (t : ℕ) : ℤ :=
  if t = 0 then (z.1.val : ℤ)
  else if h : t - 1 < L * m then ((z.2 ⟨(t - 1) / m, dec_lt h⟩ ⟨(t - 1) % m, dec_mod h⟩).val : ℤ)
  else 0

/-- The coefficients of the exponent of a frequency `w`. -/
def gridCoef (w : BGrid L m) (t : ℕ) : ℕ :=
  if t = 0 then w.1.val
  else if h : t - 1 < L * m then
    (w.2 ⟨(t - 1) / m, dec_lt h⟩ ⟨(t - 1) % m, dec_mod h⟩).val *
      2 ^ (estar L - eu L ((t - 1) / m + 1))
  else 0

theorem gridWord_bound (z : BGrid L m) {t : ℕ} :
    0 ≤ gridWord z t ∧ gridWord z t < 2 ^ estar L := by
  unfold gridWord
  split_ifs with h0 h1
  · exact ⟨by positivity, by exact_mod_cast ZMod.val_lt z.1⟩
  · refine ⟨by positivity, ?_⟩
    have h2 := ZMod.val_lt (z.2 ⟨(t - 1) / m, dec_lt h1⟩ ⟨(t - 1) % m, dec_mod h1⟩)
    have h3 : 2 ^ eu L ((t - 1) / m + 1) ≤ 2 ^ estar L :=
      Nat.pow_le_pow_right (by norm_num) (Bin.eu_le_estar (Nat.le_add_left _ _) (dec_lt h1))
    exact_mod_cast lt_of_lt_of_le h2 h3
  · exact ⟨le_rfl, by positivity⟩

theorem gridCoef_lt (w : BGrid L m) (t : ℕ) : gridCoef w t < 2 ^ estar L := by
  unfold gridCoef
  split_ifs with h0 h1
  · exact ZMod.val_lt w.1
  · have hu := dec_lt h1
    have he := Bin.eu_le_estar (L := L) (u := (t - 1) / m + 1) (Nat.le_add_left _ _) hu
    have h2 := ZMod.val_lt (w.2 ⟨(t - 1) / m, hu⟩ ⟨(t - 1) % m, dec_mod h1⟩)
    calc (w.2 ⟨(t - 1) / m, hu⟩ ⟨(t - 1) % m, dec_mod h1⟩).val *
          2 ^ (estar L - eu L ((t - 1) / m + 1))
        < 2 ^ eu L ((t - 1) / m + 1) * 2 ^ (estar L - eu L ((t - 1) / m + 1)) :=
          Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      _ = 2 ^ estar L := by rw [← pow_add]; congr 1; omega
  · exact Nat.pos_of_ne_zero (by positivity)

/-- The sum over the words of a grid point. -/
theorem sum_grid (g : ℕ → ℤ) :
    ∑ t ∈ Finset.range (1 + L * m), g t =
      g 0 + ∑ u : Fin L, ∑ h : Fin m, g (1 + ((u : ℕ) * m + h)) := by
  rw [Nat.add_comm 1, Finset.sum_range_succ', Finset.sum_range, add_comm]
  congr 1
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun h _ => ?_
  congr 1
  simp only [finProdFinEquiv_apply_val]
  ring

theorem coef_word (w z : BGrid L m) (u : Fin L) (h : Fin m) :
    (gridCoef w (1 + ((u : ℕ) * m + h)) : ℤ) * gridWord z (1 + ((u : ℕ) * m + h)) =
      ((w.2 u h).val * 2 ^ (estar L - eu L (u + 1)) * (z.2 u h).val : ℕ) := by
  have hlt : (u : ℕ) * m + h < L * m := CholC.lt_block u.2 h.2
  have hd := CholC.div_mod_block (j := (u : ℕ)) h.2
  have e1 : 1 + ((u : ℕ) * m + h) - 1 = (u : ℕ) * m + h := by omega
  have hlt' : 1 + ((u : ℕ) * m + h) - 1 < L * m := by omega
  unfold gridCoef gridWord
  rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left hlt', dite_eq_left hlt']
  have hu : (⟨(1 + ((u : ℕ) * m + h) - 1) / m, dec_lt hlt'⟩ : Fin L) = u :=
    Fin.ext (by simp only; rw [e1]; exact hd.1)
  have hh : (⟨(1 + ((u : ℕ) * m + h) - 1) % m, dec_mod hlt'⟩ : Fin m) = h :=
    Fin.ext (by simp only; rw [e1]; exact hd.2)
  rw [hu, hh, e1, hd.1]
  push_cast; ring

/-- **The exponent of a phase of the binary grid** is the program's exponent. -/
theorem cV_grid (w z : BGrid L m) (j : ℕ) :
    cV (1 + L * m) (estar L) (fun _ t => gridCoef w t) (gridWord z) j = ((Bin.pairB w z).val : ℤ) := by
  set K := estar L
  set N : ℕ := w.1.val * z.1.val + ∑ u : Fin L, ∑ h : Fin m,
    (w.2 u h).val * 2 ^ (K - eu L (u + 1)) * (z.2 u h).val with hN
  have hsum : ∑ t ∈ Finset.range (1 + L * m), (gridCoef w t : ℤ) * gridWord z t = (N : ℤ) := by
    rw [sum_grid]
    simp only [coef_word]
    simp only [gridCoef, gridWord, ite_true, hN]
    push_cast; rfl
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  have hpair : Bin.pairB w z = (N : ZMod (2 ^ K)) := by
    rw [hN, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_sum]
    unfold Bin.pairB
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have he : eu L (u + 1) ≤ K := Bin.eu_le_estar (by omega) (by omega)
    rw [ZMod.val_mul, ZMod.natCast_eq_natCast_iff']
    have e2 : 2 ^ eu L (u + 1) * 2 ^ (K - eu L (u + 1)) = 2 ^ K := by
      rw [← pow_add]; congr 1; omega
    set x := (w.2 u h).val * (z.2 u h).val with hx
    have e3 : (w.2 u h).val * 2 ^ (K - eu L (u + 1)) * (z.2 u h).val =
        x % 2 ^ eu L (u + 1) * 2 ^ (K - eu L (u + 1)) + 2 ^ K * (x / 2 ^ eu L (u + 1)) := by
      calc (w.2 u h).val * 2 ^ (K - eu L (u + 1)) * (z.2 u h).val = x * 2 ^ (K - eu L (u + 1)) := by
            rw [hx]; ring
        _ = (x % 2 ^ eu L (u + 1) + 2 ^ eu L (u + 1) * (x / 2 ^ eu L (u + 1))) *
            2 ^ (K - eu L (u + 1)) := by rw [Nat.mod_add_div]
        _ = x % 2 ^ eu L (u + 1) * 2 ^ (K - eu L (u + 1)) +
            (2 ^ eu L (u + 1) * 2 ^ (K - eu L (u + 1))) * (x / 2 ^ eu L (u + 1)) := by ring
        _ = _ := by rw [e2]
    rw [e3, Nat.add_mul_mod_self_left]
  rw [cV, hsum, hpair, ZMod.val_natCast]
  push_cast; rfl

end Binary

section BinaryCircuit

variable {L m : ℕ} {𝔽 : Type*} [Field 𝔽] {s : ℕ}

/-- The coefficients of the phases of a code on the binary grid. -/
def codeCoef (Kc : Bin.Code 𝔽 s m) (j t : ℕ) : ℕ :=
  if h : j < s then gridCoef (freqB (L := L) Kc.coord Kc.α ⟨j, h⟩) t else 0

/-- The numerators of the half-angle root. -/
def rootRe (b K : ℕ) : ℤ := numQ b (rootQ b K).re
def rootIm (b K : ℕ) : ℤ := numQ b (rootQ b K).im

theorem rootQ_num (b K : ℕ) :
    rootQ b K = ⟨(rootRe b K : ℚ) / 2 ^ b, (rootIm b K : ℚ) / 2 ^ b⟩ := by
  have h1 := numQ_eq (rootQ_den b K).1
  have h2 := numQ_eq (rootQ_den b K).2
  apply QC.ext
  · rw [rootRe, h1]; field_simp
  · rw [rootIm, h2]; field_simp

/-- The root of the binary grid satisfies the hypotheses of `qpow_err`. -/
noncomputable def rootOK {b K : ℕ} (hb : 9 ≤ b) (hK : (4 : ℝ) ^ K * (30 * (1 / 2) ^ b) ≤ 1 / 8) :
    RootOK K b (rootQ b K) where
  ζ := Complex.exp (2 * Real.pi * Complex.I / 2 ^ K)
  hζ := by
    rw [show (2 * Real.pi * Complex.I / 2 ^ K : ℂ) = ((2 * Real.pi / 2 ^ K : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  ε₀ := 28 * (1 / 2) ^ b
  hwz := rootQ_err (by omega) K
  hε₀ := by
    have : (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ 9 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
    norm_num at this ⊢; linarith
  hK := by
    have e : (28 * (1 / 2 : ℝ) ^ b + 2 * (1 / 2) ^ b) = 30 * (1 / 2) ^ b := by ring
    rw [e]; exact hK

/-- **The phases of the binary grid as a Boolean circuit**: on the words of a grid point `z`, the
phase circuit with the coefficients of the code and the half-angle root holds the numerators of the
diagonal of the evaluator's phase matrix `phaseQB b Kc z` at scale `2^b`. -/
theorem phB_circuit (b W : ℕ) (Kc : Bin.Code 𝔽 s m) (z : BGrid L m) (hb : 9 ≤ b)
    (hK : (4 : ℝ) ^ estar L * (30 * (1 / 2) ^ b) ≤ 1 / 8)
    (hTW : Tph (1 + L * m) (estar L) b < 2 ^ (W - 1)) :
    WF ((1 + L * m) * W) (phCirc (1 + L * m) s (estar L) b (codeCoef (L := L) Kc)
        (rootRe b (estar L)) (rootIm b (estar L)) W) ∧
      (phCirc (1 + L * m) s (estar L) b (codeCoef (L := L) Kc) (rootRe b (estar L))
        (rootIm b (estar L)) W).length ≤
        2 + 32 * W ^ 2 * xletsSize (phProg (1 + L * m) s (estar L) b (codeCoef (L := L) Kc)
          (rootRe b (estar L)) (rootIm b (estar L))) ∧
      ∀ j : Fin s,
        Holds (run (inBits W (1 + L * m) (gridWord z)) ((1 + L * m) * W)
            (phCirc (1 + L * m) s (estar L) b (codeCoef (L := L) Kc) (rootRe b (estar L))
              (rootIm b (estar L)) W))
          (phOut (1 + L * m) s (estar L) b (codeCoef (L := L) Kc) (rootRe b (estar L))
            (rootIm b (estar L)) W (xI (1 + L * m) s (estar L) j (estar L) 0)) W
          (numQ b ((Bin.phaseQB b Kc z).get j j).re) ∧
        Holds (run (inBits W (1 + L * m) (gridWord z)) ((1 + L * m) * W)
            (phCirc (1 + L * m) s (estar L) b (codeCoef (L := L) Kc) (rootRe b (estar L))
              (rootIm b (estar L)) W))
          (phOut (1 + L * m) s (estar L) b (codeCoef (L := L) Kc) (rootRe b (estar L))
            (rootIm b (estar L)) W (xI (1 + L * m) s (estar L) j (estar L) 1)) W
          (numQ b ((Bin.phaseQB b Kc z).get j j).im) := by
  obtain ⟨c1, c2, c3⟩ := ph_circuit (s := s) (a := codeCoef (L := L) Kc) (zv := gridWord z)
    (rootOK hb hK) (rootQ_num b (estar L)) (by omega)
    (fun t _ => gridWord_bound z) (fun j t => by
      unfold codeCoef; split_ifs
      · exact gridCoef_lt _ t
      · positivity) hTW
  refine ⟨c1, c2, fun j => ?_⟩
  have hc : (cV (1 + L * m) (estar L) (codeCoef (L := L) Kc) (gridWord z) j).toNat =
      (Bin.pairB (freqB (L := L) Kc.coord Kc.α j) z).val := by
    have e : cV (1 + L * m) (estar L) (codeCoef (L := L) Kc) (gridWord z) j =
        cV (1 + L * m) (estar L) (fun _ t => gridCoef (freqB (L := L) Kc.coord Kc.α j) t)
          (gridWord z) j := by
      simp only [cV, codeCoef, dite_eq_left j.2, Fin.eta]
    rw [e, cV_grid, Int.toNat_natCast]
  have hdiag : (Bin.phaseQB b Kc z).get j j =
      qpow b (rootQ b (estar L)) (Bin.pairB (freqB (L := L) Kc.coord Kc.α j) z).val := by
    simp [Bin.phaseQB]
  obtain ⟨h1, h2⟩ := c3 j j.2
  rw [hc, ← hdiag] at h1 h2
  exact ⟨h1, h2⟩

end BinaryCircuit

end PhaseC

end Refined

end LinearQuerySynthesis
