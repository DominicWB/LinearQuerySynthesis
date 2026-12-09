/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.CoefBlk
import LinearQuerySynthesis.Refined.XCompose
import LinearQuerySynthesis.Refined.SelRange

/-!
# The coefficient block is a well-formed let-program

* **`CfB.Coef_ok`**: every entry of `Coef W q r β Kh wr wi pd pk pm o` reads earlier words only,
  when the inputs `pd`, `pk` and the mask words `pm, …, pm + K_h + K_F - 1` lie below `o`.
* **`CfB.CIn.allIn_pre`**: on its inputs every entry lies in the range of `W`-bit two's complement
  and the quotients and square roots meet their preconditions.
* **`CfB.Coef_size`**: the block has at most `43 q + 49 β + 7 K_h + 28 r + 232` instructions.
-/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace CfB

open SLC SLC.WExp XC Exec

/-! ### The variables read -/

section Vars

variable (W q r β Kh : ℕ) (wr wi : ℤ)

theorem geZ_vars {t : ℕ} {e : WExp} (h : e.VarsLt t) : (geZ W e).VarsLt t := by
  unfold geZ; exact ⟨trivial, h⟩

/-- The variables of an entry, by unfolding. -/
macro "vlt" : tactic => `(tactic| (simp only [XE.VarsLt, WExp.VarsLt, geZ, minE, maxE, bitE,
  and_true, true_and, and_self] <;> (repeat' apply And.intro) <;> omega))

theorem flE_vars {pd o u : ℕ} (hd : pd < o) (hu : u < nF q) :
    (flE W q r pd o u).VarsLt (o + u) := by
  have hn : nF q = q + 13 := rfl
  rcases (show u < q + 1 ∨ u = q + 1 ∨ u = q + 2 ∨ u = q + 3 ∨ u = q + 4 ∨ u = q + 5 ∨
      u = q + 6 ∨ u = q + 7 ∨ u = q + 8 ∨ u = q + 9 ∨ u = q + 10 ∨ u = q + 11 ∨ u = q + 12 by
    omega) with h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [flE, ite_eq_left h]; vlt
  · rw [flE, ite_eq_right (by omega), ite_eq_left h]
    simp only [XE.VarsLt]
    exact sumF_varsLt _ _ fun i hi => by show o + i < o + u; omega
  · rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
    simp only [XE.VarsLt]
    exact ⟨trivial, sumF_varsLt _ _ fun i hi => by
      show o + i < o + u ∧ True; exact ⟨by omega, trivial⟩⟩
  · rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]; vlt
  · rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
    vlt
  · rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left h]; vlt
  · rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
    exact ⟨show o + q + 5 < o + u by omega, show o + q + 4 < o + u by omega⟩
  · rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
    exact show o + q + 6 < o + u by omega
  · rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]; vlt
  · rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left h]; vlt
  · rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
    exact ⟨show o + q + 9 < o + u by omega, show o + q + 4 < o + u by omega⟩
  · rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
    exact show o + q + 10 < o + u by omega
  · rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; vlt

theorem aRe_vars {o t : ℕ} : (aRe q r β o t).VarsLt (oL q o + 7 * t) := by
  unfold aRe
  split_ifs with h
  · trivial
  · show oL q o + 7 * t - 2 < oL q o + 7 * t; omega

theorem aIm_vars {o t : ℕ} : (aIm q o t).VarsLt (oL q o + 7 * t) := by
  unfold aIm
  split_ifs with h
  · trivial
  · show oL q o + 7 * t - 1 < oL q o + 7 * t; omega

theorem lpE_vars {pk o t e : ℕ} (hk : pk < o) (he : e < 7) :
    (lpE q r β wr wi pk o t e).VarsLt (oL q o + 7 * t + e) := by
  have hoL : oL q o = o + (q + 13) := rfl
  have hR := WExp.VarsLt.mono (Nat.le_add_right _ e) (aRe_vars q r β (o := o) (t := t))
  have hI := WExp.VarsLt.mono (Nat.le_add_right _ e) (aIm_vars q (o := o) (t := t))
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 by omega) with
    h | h | h | h | h | h | h <;> subst h
  · rw [lpE, ite_eq_left rfl]
    exact bitE_varsLt (x := var pk) (show pk < oL q o + 7 * t + 0 by omega) _
  · rw [lpE, ite_eq_right (by omega), ite_eq_left rfl]; exact ⟨⟨hR, hR⟩, ⟨hI, hI⟩⟩
  · rw [lpE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; exact ⟨trivial, hR, hI⟩
  · rw [lpE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; vlt
  · rw [lpE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl]; vlt
  · rw [lpE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl]; vlt
  · rw [lpE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]; vlt

theorem minE_vars {px t : ℕ} (h : px < t) (N : ℤ) : (minE W px N).VarsLt t :=
  ⟨h, geZ_vars W ⟨h, trivial⟩, ⟨h, trivial⟩⟩

theorem maxE_vars {px t : ℕ} (h : px < t) (N : ℤ) : (maxE W px N).VarsLt t :=
  ⟨h, geZ_vars W ⟨trivial, h⟩, ⟨trivial, h⟩⟩

theorem rdE_vars {o u : ℕ} (hu : u < 6) : (rdE W q r β o u).VarsLt (pe q β o + u) := by
  have hpe : pe q β o = oL q o + 7 * β := rfl
  have hR := WExp.VarsLt.mono (show oL q o + 7 * β ≤ pe q β o + u by omega)
    (aRe_vars q r β (o := o) (t := β))
  have hI := WExp.VarsLt.mono (show oL q o + 7 * β ≤ pe q β o + u by omega)
    (aIm_vars q (o := o) (t := β))
  unfold rdE
  split_ifs with h0 h1 h2 h3 h4
  · exact ⟨hR, trivial⟩
  · exact minE_vars W (by omega) _
  · exact maxE_vars W (by omega) _
  · exact ⟨⟨trivial, hI⟩, trivial⟩
  · exact minE_vars W (by omega) _
  · exact maxE_vars W (by omega) _

theorem vPos_lt {o f : ℕ} (hf : f < 4) : vPos q β o f < os q β o := by
  have _ := hf  -- not needed by this proof; kept in the statement
  have hos : os q β o = o + (q + 13) + 7 * β + 6 := rfl
  have hpe : pe q β o = o + (q + 13) + 7 * β := rfl
  unfold vPos
  split_ifs <;> omega

theorem sgE_vars {o u : ℕ} (hu : u < 8) : (sgE W q β o u).VarsLt (os q β o + u) := by
  have hos : os q β o = pe q β o + 6 := rfl
  have hv := vPos_lt q β (o := o) (show u / 2 < 4 by omega)
  unfold sgE
  split_ifs with h0
  · exact geZ_vars W ⟨trivial, show vPos q β o (u / 2) < os q β o + u by omega⟩
  · exact ⟨show vPos q β o (u / 2) < os q β o + u by omega, trivial,
      show os q β o + 2 * (u / 2) < os q β o + u by omega,
      show vPos q β o (u / 2) < os q β o + u by omega⟩

theorem parE_vars {pm o : ℕ} (hm : pm + (Kh + CoefR.KF r) ≤ o) :
    (parE q r β Kh pm o).VarsLt (pP q β o) := by
  have hpP : pP q β o = o + (q + 13) + 7 * β + 6 + 8 := rfl
  have hos : os q β o = o + (q + 13) + 7 * β + 6 := rfl
  unfold parE
  refine ⟨sumF_varsLt _ _ fun i hi => ⟨bitE_varsLt (x := var (o + q + 1)) (show o + q + 1 < pP q β o by omega) _,
    show pm + i < pP q β o by omega⟩, sumF_varsLt _ _ fun f hf => ⟨sumF_varsLt _ _ fun i hi =>
      ⟨bitE_varsLt (x := var (os q β o + 2 * f + 1)) (show os q β o + 2 * f + 1 < pP q β o by omega) _,
        show pm + Kh + f * (r + 2) + i < pP q β o by
          have : f * (r + 2) + i < CoefR.KF r := by
            unfold CoefR.KF CoefR.SW
            have : f * (r + 2) ≤ 3 * (r + 2) := Nat.mul_le_mul_right _ (by omega)
            omega
          omega⟩,
      show os q β o + 2 * f < pP q β o by omega,
      show pm + Kh + f * (r + 2) + (r + 1) < pP q β o by
          have : f * (r + 2) + (r + 1) < CoefR.KF r := by
            unfold CoefR.KF CoefR.SW
            have : f * (r + 2) ≤ 3 * (r + 2) := Nat.mul_le_mul_right _ (by omega)
            omega
          omega⟩⟩

/-- **The coefficient block reads earlier words only.** -/
theorem Coef_ok {pd pk pm o : ℕ} (hd : pd < o) (hk : pk < o)
    (hm : pm + (Kh + CoefR.KF r) ≤ o) : XLetsOK (Coef W q r β Kh wr wi pd pk pm o) o := by
  unfold Coef
  refine xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨xLetsOK_append.2
    ⟨xLetsOK_ofFn.2 fun u => flE_vars W q r hd u.2, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [List.length_ofFn]
    refine xLetsOK_ofFn.2 fun u => ?_
    have := lpE_vars q r β wr wi (o := o) (t := u / 7) hk (Nat.mod_lt u (by norm_num))
    have e : oL q o + 7 * (u / 7) + u % 7 = o + nF q + (u : ℕ) := by
      have := Nat.div_add_mod (u : ℕ) 7
      unfold oL; omega
    rw [e] at this
    exact this
  · simp only [List.length_append, List.length_ofFn]
    refine xLetsOK_ofFn.2 fun u => ?_
    have := rdE_vars W q r β (o := o) u.2
    rwa [show pe q β o + (u : ℕ) = o + (nF q + 7 * β) + u by unfold pe oL; omega] at this
  · simp only [List.length_append, List.length_ofFn]
    refine xLetsOK_ofFn.2 fun u => ?_
    have := sgE_vars W q β (o := o) u.2
    rwa [show os q β o + (u : ℕ) = o + (nF q + 7 * β + 6) + u by unfold os pe oL; omega] at this
  · simp only [List.length_append, List.length_ofFn]
    intro j hj
    simp only [List.length_singleton, Nat.lt_one_iff] at hj
    subst hj
    simp only [List.getElem_singleton]
    have := parE_vars q r β Kh hm
    rwa [show pP q β o = o + (nF q + 7 * β + 6 + 8) + 0 by unfold pP os pe oL; omega] at this

end Vars

/-! ### Static bounds with powers of two -/

section BVs

/-- `e` reads only variables of size at most `2^m`, and its static bound at `2^m` is at most
`2^k`. -/
def BV (G : ℕ → ℤ) (m : ℕ) (e : WExp) (k : ℕ) : Prop :=
  SelC.VarsB (fun u => |G u| ≤ 2 ^ m) e ∧ SelC.bndE (2 ^ m) e ≤ 2 ^ k

namespace BV

variable {G : ℕ → ℤ} {m : ℕ}

theorem pos (e : WExp) : 0 ≤ SelC.bndE ((2 : ℤ) ^ m) e :=
  le_trans zero_le_one (SelC.one_le_bndE (one_le_pow₀ (by norm_num)) e)

theorem allIn {W : ℕ} {e : WExp} {k : ℕ} (h : BV G m e k) (hk : k < W - 1) : e.AllIn W G :=
  SelC.allIn_of_bnd (one_le_pow₀ (by norm_num)) e h.1
    (lt_of_le_of_lt h.2 (pow_lt_pow_right₀ (by norm_num) hk))

theorem mono {e : WExp} {k k' : ℕ} (h : BV G m e k) (hk : k ≤ k') : BV G m e k' :=
  ⟨h.1, h.2.trans (pow_le_pow_right₀ (by norm_num) hk)⟩

theorem vr {u : ℕ} (hu : |G u| ≤ 2 ^ m) : BV G m (.var u) m := ⟨hu, le_rfl⟩

theorem ct {c : ℤ} {k : ℕ} (h : |c| ≤ 2 ^ k) : BV G m (.cst c) k :=
  ⟨trivial, max_le h (one_le_pow₀ (by norm_num))⟩

theorem ad {a b : WExp} {i j : ℕ} (ha : BV G m a i) (hb : BV G m b j) :
    BV G m (.add a b) (max i j + 1) :=
  ⟨⟨ha.1, hb.1⟩, by
    show SelC.bndE _ a + SelC.bndE _ b ≤ (2 : ℤ) ^ (max i j + 1)
    have h1 : (2 : ℤ) ^ i ≤ 2 ^ max i j := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
    have h2 : (2 : ℤ) ^ j ≤ 2 ^ max i j := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    rw [pow_succ]
    linarith [ha.2, hb.2]⟩

theorem sb {a b : WExp} {i j : ℕ} (ha : BV G m a i) (hb : BV G m b j) :
    BV G m (.sub a b) (max i j + 1) :=
  ⟨⟨ha.1, hb.1⟩, by
    show SelC.bndE _ a + SelC.bndE _ b ≤ (2 : ℤ) ^ (max i j + 1)
    have h1 : (2 : ℤ) ^ i ≤ 2 ^ max i j := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
    have h2 : (2 : ℤ) ^ j ≤ 2 ^ max i j := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    rw [pow_succ]
    linarith [ha.2, hb.2]⟩

theorem ml {a b : WExp} {i j : ℕ} (ha : BV G m a i) (hb : BV G m b j) :
    BV G m (.mul a b) (i + j) :=
  ⟨⟨ha.1, hb.1⟩, by
    show SelC.bndE _ a * SelC.bndE _ b ≤ (2 : ℤ) ^ (i + j)
    rw [pow_add]
    exact mul_le_mul ha.2 hb.2 (pos b) (by positivity)⟩

theorem sr {a : WExp} {k : ℕ} (ha : BV G m a k) (c : ℕ) : BV G m (.sar a c) k := ⟨ha.1, ha.2⟩

theorem gz {W : ℕ} {a : WExp} {k : ℕ} (ha : BV G m a k) : BV G m (geZ W a) (max 0 k + 1) :=
  ad (ct (k := 0) (by simp)) (sr ha _)

theorem sm : ∀ {n : ℕ} {f : ℕ → WExp} {k : ℕ}, (∀ i < n, BV G m (f i) k) →
    BV G m (XC.sumF n f) (k + n)
  | 0, _, k, _ => ct (k := k + 0) (by simp)
  | n + 1, f, k, h => (ad (sm (n := n) fun i hi => h i (by omega)) (h n (by omega))).mono
      (by omega)

theorem bt {x : WExp} {k : ℕ} (hx : BV G m x k) (b : ℕ) :
    BV G m (XC.bitE x b) (max k (1 + k) + 1) :=
  sb (sr hx b) (ml (ct (k := 1) (by norm_num)) (sr hx (b + 1)))

end BV

theorem abs_pow2 (k : ℕ) : |(2 : ℤ) ^ k| ≤ 2 ^ k := le_of_eq (abs_of_pos (by positivity))

theorem abs_pow4 (r : ℕ) : |(4 : ℤ) ^ r| ≤ 2 ^ (2 * r) := by
  rw [abs_of_pos (by positivity), pow_mul]; norm_num

theorem inR2 {W : ℕ} {x : ℤ} {K : ℕ} (h : |x| ≤ 2 ^ K) (hK : K < W - 1) : InRange W x := by
  have h2 := pow_lt_pow_right₀ (show (1 : ℤ) < 2 by norm_num) hK
  constructor
  · have := neg_abs_le x; linarith
  · have := le_abs_self x; linarith

theorem abs01 {x : ℤ} (h : x = 0 ∨ x = 1) : |x| ≤ 2 ^ 0 := by
  rcases h with rfl | rfl <;> simp

end BVs

/-! ### The ranges of the block -/

section Ranges

namespace CIn

variable {W q r β Kh : ℕ} {wr wi : ℤ} {pd pk pm o : ℕ} {G : ℕ → ℤ} {d k : ℕ}
  (S : CIn W q r β Kh wr wi pd pk pm o G d k)
include S

theorem hW' : 4 * bP r β + 2 * r + 3 * q + 3 * Kh + 60 < W - 1 := S.hW

theorem bP_ge : r + 10 ≤ bP r β := by unfold bP CoefR.phPrec; omega

omit S in
theorem bP_eq : bP r β = r + 2 * β + 10 := by unfold bP CoefR.phPrec; ring

/-- The root of the block is at most `2` in each coordinate. -/
theorem wr_bd : |wr| ≤ 2 ^ (bP r β + 1) ∧ |wi| ≤ 2 ^ (bP r β + 1) := by
  have hb : 7 ≤ bP r β := by have := S.bP_ge; omega
  have herr := rootQ_err hb β
  have hz : ‖Complex.exp (2 * Real.pi * Complex.I / 2 ^ β)‖ = 1 := by
    have : 2 * Real.pi * Complex.I / 2 ^ β = ((2 * Real.pi / 2 ^ β : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have h7 : (1 / 2 : ℝ) ^ bP r β ≤ (1 / 2) ^ 7 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
  have hn : ‖QC.toC (rootQ (bP r β) β)‖ ≤ 2 := by
    have := norm_add_le (QC.toC (rootQ (bP r β) β) - Complex.exp (2 * Real.pi * Complex.I / 2 ^ β))
      (Complex.exp (2 * Real.pi * Complex.I / 2 ^ β))
    rw [sub_add_cancel, hz] at this
    norm_num at h7
    linarith
  have h2 : (0 : ℝ) < 2 ^ bP r β := by positivity
  have key : ∀ w : ℤ, |(((w : ℚ) / 2 ^ bP r β : ℚ) : ℝ)| ≤ 2 → |w| ≤ 2 ^ (bP r β + 1) := by
    intro w hw
    push_cast at hw
    rw [abs_div, abs_of_pos h2, div_le_iff₀ h2] at hw
    have : ((|w| : ℤ) : ℝ) ≤ ((2 ^ (bP r β + 1) : ℤ) : ℝ) := by
      push_cast; rw [pow_succ]; linarith
    exact_mod_cast this
  refine ⟨key wr ?_, key wi ?_⟩
  · have := Complex.abs_re_le_norm (QC.toC (rootQ (bP r β) β))
    rw [QC.toC_re, S.hw.1] at this
    exact this.trans hn
  · have := Complex.abs_im_le_norm (QC.toC (rootQ (bP r β) β))
    rw [QC.toC_im, S.hw.2] at this
    exact this.trans hn

/-! #### The flag words -/

theorem bd_d : |G pd| ≤ 2 ^ q := by
  rw [S.hd, abs_of_nonneg (by positivity)]; exact_mod_cast S.hdQ

theorem bd_k : |G pk| ≤ 2 ^ β := by
  rw [S.hk, abs_of_nonneg (by positivity)]; exact_mod_cast S.hkB.le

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

omit S in
theorem div_bd {a b : ℤ} (ha : 0 ≤ a) (hb : 1 ≤ b) : 0 ≤ a / b ∧ a / b ≤ a :=
  ⟨Int.ediv_nonneg ha (by omega), Int.ediv_le_self _ ha⟩

omit S in
theorem sqrt_bd {a : ℤ} (ha : 0 ≤ a) : 0 ≤ (Nat.sqrt a.toNat : ℤ) ∧ (Nat.sqrt a.toNat : ℤ) ≤ a := by
  refine ⟨by positivity, ?_⟩
  have h1 : Nat.sqrt a.toNat ≤ a.toNat := Nat.sqrt_le_self _
  have h2 : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha
  calc (Nat.sqrt a.toNat : ℤ) ≤ (a.toNat : ℤ) := by exact_mod_cast h1
    _ = a := h2

theorem bd_q6 : 0 ≤ G (o + q + 6) ∧ G (o + q + 6) ≤ 2 ^ (2 * r + q) := by
  rw [S.q6_val]
  obtain ⟨h1, h2⟩ := div_bd S.ns_nn S.dv_ge
  exact ⟨h1, h2.trans S.bd_ns⟩

theorem bd_q7 : 0 ≤ G (o + q + 7) ∧ G (o + q + 7) ≤ 2 ^ (2 * r + q) := by
  rw [S.q7_val]
  obtain ⟨h1, h2⟩ := sqrt_bd S.bd_q6.1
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
  obtain ⟨h1, h2⟩ := div_bd S.nc_nn.1 S.dv_ge
  exact ⟨h1, h2.trans S.nc_nn.2⟩

theorem bd_q11 : 0 ≤ G (o + q + 11) ∧ G (o + q + 11) ≤ 2 ^ (2 * r + q + 2) := by
  rw [S.q11_val]
  obtain ⟨h1, h2⟩ := sqrt_bd S.bd_q10.1
  exact ⟨h1, h2.trans S.bd_q10.2⟩

omit S in
theorem absb {x : ℤ} {K : ℕ} (h : 0 ≤ x ∧ x ≤ 2 ^ K) : |x| ≤ 2 ^ K := by
  rw [abs_of_nonneg h.1]; exact h.2

omit S in
theorem absm {x : ℤ} {K K' : ℕ} (h : |x| ≤ 2 ^ K) (hK : K ≤ K') : |x| ≤ 2 ^ K' :=
  h.trans (pow_le_pow_right₀ (by norm_num) hK)

/-- **The flag entries.** -/
theorem flE_ok {u : ℕ} (hu : u < nF q) :
    (flE W q r pd o u).AllIn W G ∧ (flE W q r pd o u).Pre G := by
  have hW := S.hW'
  have hbr := S.bP_ge
  have hbe := bP_eq (r := r) (β := β)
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
      (BV.ct (k := 0) (by simp))) (BV.vr (absm S.bd_g (Nat.zero_le q)))).allIn (by omega),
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
    exact inR2 (absb S.bd_q6) (by omega)
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    refine ⟨?_, S.bd_q6.1⟩
    show InRange W (Nat.sqrt (G (o + q + 6)).toNat : ℤ)
    rw [← S.q7_val]
    exact inR2 (absb S.bd_q7) (by omega)
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    exact ⟨(BV.ml (BV.vr (absm S.bd_g (Nat.zero_le (2 * r + q)))) (BV.vr (absb S.bd_q7))).allIn
      (by omega), trivial⟩
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl]
    exact ⟨(BV.ml (BV.ct (abs_pow4 r)) (BV.ml (BV.vr (absm S.bd_g (Nat.zero_le q)))
      (BV.sb (BV.ml (BV.ct (k := 2) (by norm_num)) (BV.vr S.bd_d)) (BV.vr S.bd_p2)))).allIn
      (by omega), trivial⟩
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    refine ⟨?_, S.nc_nn.1, S.dv_ge⟩
    show InRange W (G (o + q + 9) / G (o + q + 4))
    rw [← S.q10_val]
    exact inR2 (absb S.bd_q10) (by omega)
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    refine ⟨?_, S.bd_q10.1⟩
    show InRange W (Nat.sqrt (G (o + q + 10)).toNat : ℤ)
    rw [← S.q11_val]
    exact inR2 (absb S.bd_q11) (by omega)
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨(BV.ad (BV.ml (BV.vr (absm S.bd_g (Nat.zero_le (2 * r + q + 2))))
        (BV.vr (absb S.bd_q11)))
      (BV.ml (BV.sb (BV.ct (k := 0) (by simp)) (BV.vr (absm S.bd_g (Nat.zero_le _))))
        (BV.ct (abs_pow2 r)))).allIn (by omega), trivial⟩

/-! #### The powering, rounding, sign and parity words -/

theorem aR_bd {t : ℕ} (ht : t ≤ β) : |(aRe q r β o t).eval G| ≤ 2 ^ (bP r β + 1) := by
  rw [(S.loop_val t ht).1]
  exact zR_bd r β (lt_of_le_of_lt (Nat.div_le_self _ _) S.hkB)

theorem aI_bd {t : ℕ} (ht : t ≤ β) : |(aIm q o t).eval G| ≤ 2 ^ (bP r β + 1) := by
  rw [(S.loop_val t ht).2]
  exact zI_bd r β (lt_of_le_of_lt (Nat.div_le_self _ _) S.hkB)

theorem bvR {t : ℕ} (ht : t ≤ β) {m : ℕ} (hm : bP r β + 1 ≤ m) : BV G m (aRe q r β o t) m := by
  by_cases h0 : t = 0
  · have e : aRe q r β o t = cst (2 ^ bP r β) := by unfold aRe; rw [ite_eq_left h0]
    rw [e]
    exact BV.ct ((abs_pow2 _).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  · have e : aRe q r β o t = var (oL q o + 7 * t - 2) := by unfold aRe; rw [ite_eq_right h0]
    have hb := S.aR_bd ht
    rw [e] at hb ⊢
    exact BV.vr (absm hb hm)

theorem bvI {t : ℕ} (ht : t ≤ β) {m : ℕ} (hm : bP r β + 1 ≤ m) : BV G m (aIm q o t) m := by
  by_cases h0 : t = 0
  · have e : aIm q o t = cst 0 := by unfold aIm; rw [ite_eq_left h0]
    rw [e]
    exact BV.ct (by simp)
  · have e : aIm q o t = var (oL q o + 7 * t - 1) := by unfold aIm; rw [ite_eq_right h0]
    have hb := S.aI_bd ht
    rw [e] at hb ⊢
    exact BV.vr (absm hb hm)

theorem bit01 {t : ℕ} (ht : t < β) : |G (oL q o + 7 * t)| ≤ 2 ^ 0 := by
  rw [S.kb_val ht]
  apply abs01
  rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ (β - 1 - t)) with h | h <;> rw [h] <;> simp

omit S in
theorem sq_bd {a b : ℤ} {B : ℤ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |a * a - b * b| ≤ 2 * (B * B) ∧ |2 * (a * b)| ≤ 2 * (B * B) := by
  have h0 : 0 ≤ B := (abs_nonneg a).trans ha
  have haa : |a| * |a| ≤ B * B := mul_le_mul ha ha (abs_nonneg _) h0
  have hbb : |b| * |b| ≤ B * B := mul_le_mul hb hb (abs_nonneg _) h0
  have hab : |a| * |b| ≤ B * B := mul_le_mul ha hb (abs_nonneg _) h0
  constructor
  · calc |a * a - b * b| ≤ |a * a| + |b * b| := abs_sub _ _
      _ = |a| * |a| + |b| * |b| := by rw [abs_mul, abs_mul]
      _ ≤ 2 * (B * B) := by linarith
  · rw [abs_mul, abs_mul]; norm_num; linarith

theorem bd_lp {t : ℕ} (ht : t < β) :
    |G (oL q o + 7 * t + 1)| ≤ 2 ^ (2 * bP r β + 3) ∧
      |G (oL q o + 7 * t + 2)| ≤ 2 ^ (2 * bP r β + 3) ∧
      |G (oL q o + 7 * t + 3)| ≤ 2 ^ (bP r β + 1) ∧ |G (oL q o + 7 * t + 4)| ≤ 2 ^ (bP r β + 1) := by
  have h1 := S.fixL t 1 ht (by norm_num)
  have h2 := S.fixL t 2 ht (by norm_num)
  have h3 := S.fixL t 3 ht (by norm_num)
  have h4 := S.fixL t 4 ht (by norm_num)
  rw [lpE, ite_eq_right (by norm_num), ite_eq_left rfl] at h1
  rw [lpE, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl] at h2
  rw [lpE, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl] at h3
  rw [lpE, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_left rfl] at h4
  simp only [XE.eval, eval] at h1 h2 h3 h4
  have e : (2 : ℤ) ^ (2 * bP r β + 3) = 2 * (2 ^ (bP r β + 1) * 2 ^ (bP r β + 1)) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  obtain ⟨s1, s2⟩ := sq_bd (S.aR_bd ht.le) (S.aI_bd ht.le)
  have hbit := S.bit01 ht
  have hb01 : G (oL q o + 7 * t) = 0 ∨ G (oL q o + 7 * t) = 1 := by
    rw [S.kb_val ht]
    rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ (β - 1 - t)) with h | h <;> rw [h] <;> simp
  obtain ⟨hwr, hwi⟩ := S.wr_bd
  have hp : (2 : ℤ) ^ bP r β ≤ 2 ^ (bP r β + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨by rw [h1, e]; exact s1, by rw [h2, e]; exact s2, ?_, ?_⟩
  · rw [h3]
    rcases hb01 with h | h <;> rw [h] <;>
      simp only [zero_mul, one_mul, sub_zero, sub_self, zero_add, add_zero]
    · rw [abs_of_pos (by positivity)]; exact hp
    · exact hwr
  · rw [h4]
    rcases hb01 with h | h <;> rw [h] <;> simp only [zero_mul, one_mul]
    · simp
    · exact hwi

/-- **The powering entries.** -/
theorem lpE_ok {t e : ℕ} (ht : t < β) (he : e < 7) :
    (lpE q r β wr wi pk o t e).AllIn W G ∧ (lpE q r β wr wi pk o t e).Pre G := by
  have hW := S.hW'
  have hbr := S.bP_ge
  have hbe := bP_eq (r := r) (β := β)
  obtain ⟨b1, b2, b3, b4⟩ := S.bd_lp ht
  obtain ⟨hwr, hwi⟩ := S.wr_bd
  have hbit := S.bit01 ht
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 by omega) with
    h | h | h | h | h | h | h <;> subst h
  · rw [lpE, ite_eq_left rfl]
    exact ⟨(BV.bt (BV.vr S.bd_k) _).allIn (by omega), trivial⟩
  · rw [lpE, ite_eq_right (by omega), ite_eq_left rfl]
    exact ⟨(BV.sb (BV.ml (S.bvR ht.le le_rfl) (S.bvR ht.le le_rfl))
      (BV.ml (S.bvI ht.le le_rfl) (S.bvI ht.le le_rfl))).allIn (by omega), trivial⟩
  · rw [lpE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    exact ⟨(BV.ml (BV.ct (k := 1) (by norm_num))
      (BV.ml (S.bvR ht.le le_rfl) (S.bvI ht.le le_rfl))).allIn (by omega), trivial⟩
  · rw [lpE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    exact ⟨(BV.ad (BV.ml (BV.vr hbit) (BV.ct hwr))
      (BV.ml (BV.sb (BV.ct (k := 0) (by simp)) (BV.vr hbit)) (BV.ct (abs_pow2 _)))).allIn
      (by omega), trivial⟩
  · rw [lpE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl]
    exact ⟨(BV.ml (BV.vr hbit) (BV.ct hwi)).allIn (by omega), trivial⟩
  · rw [lpE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl]
    exact ⟨(BV.sr (BV.sb (BV.ml (BV.vr b1) (BV.vr (absm b3 (by omega))))
      (BV.ml (BV.vr b2) (BV.vr (absm b4 (by omega))))) _).allIn (by omega), trivial⟩
  · rw [lpE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨(BV.sr (BV.ad (BV.ml (BV.vr b1) (BV.vr (absm b4 (by omega))))
      (BV.ml (BV.vr b2) (BV.vr (absm b3 (by omega))))) _).allIn (by omega), trivial⟩

theorem bd_xr : |G (pe q β o)| ≤ 2 ^ (r + 2) := by
  rw [S.xr_val]; exact round_bd (zR_bd r β S.hkB)

theorem bd_xi : |G (pe q β o + 3)| ≤ 2 ^ (r + 2) := by
  rw [S.xi_val]
  exact round_bd (by rw [zero_sub, abs_neg]; exact zI_bd r β S.hkB)

theorem min_bd {x : ℤ} (hx : |x| ≤ 2 ^ (r + 2)) : |min x (2 ^ r)| ≤ 2 ^ (r + 2) := by
  have hp : (2 : ℤ) ^ r ≤ 2 ^ (r + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h0 : (0 : ℤ) ≤ 2 ^ r := by positivity
  rw [abs_le] at hx ⊢
  constructor
  · rcases le_total x (2 ^ r) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · exact (min_le_right _ _).trans hp

theorem inR_min {x : ℤ} (hx : |x| ≤ 2 ^ (r + 2)) : InRange W (x - 2 ^ r) := by
  have hW := S.hW'
  have hbr := S.bP_ge
  have hbe := bP_eq (r := r) (β := β)
  refine inR2 (K := r + 3) ?_ (by omega)
  have hp : (2 : ℤ) ^ r ≤ 2 ^ (r + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e : (2 : ℤ) ^ (r + 3) = 2 * 2 ^ (r + 2) := by rw [pow_succ]; ring
  have h0 : (0 : ℤ) ≤ 2 ^ r := by positivity
  rw [abs_le] at hx ⊢
  constructor <;> linarith

theorem m1_val : G (pe q β o + 1) = min (G (pe q β o)) (2 ^ r) := by
  have h1 := S.fixR 1 (by norm_num)
  rw [rdE, ite_eq_right (by norm_num), ite_eq_left rfl] at h1
  simp only [XE.eval] at h1
  rw [h1, minE_eval (S.inR_min S.bd_xr)]

theorem m4_val : G (pe q β o + 4) = min (G (pe q β o + 3)) (2 ^ r) := by
  have h1 := S.fixR 4 (by norm_num)
  rw [rdE, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_left rfl] at h1
  simp only [XE.eval] at h1
  rw [h1, minE_eval (S.inR_min S.bd_xi)]

theorem bv_minE {px : ℕ} (hx : |G px| ≤ 2 ^ (r + 2)) :
    BV G (r + 2) (minE W px (2 ^ r)) (2 * r + 8) :=
  (BV.sb (BV.vr hx) (BV.ml (BV.gz (BV.sb (BV.vr hx) (BV.ct (abs_pow2 r))))
    (BV.sb (BV.vr hx) (BV.ct (abs_pow2 r))))).mono (by omega)

theorem bv_maxE {px : ℕ} (hx : |G px| ≤ 2 ^ (r + 2)) :
    BV G (r + 2) (maxE W px (2 ^ r)) (2 * r + 8) :=
  (BV.ad (BV.vr hx) (BV.ml (BV.gz (BV.sb (BV.ct (k := r) (by rw [abs_neg]; exact abs_pow2 r))
    (BV.vr hx))) (BV.sb (BV.ct (k := r) (by rw [abs_neg]; exact abs_pow2 r)) (BV.vr hx)))).mono
    (by omega)

/-- **The rounding entries.** -/
theorem rdE_ok {u : ℕ} (hu : u < 6) : (rdE W q r β o u).AllIn W G ∧ (rdE W q r β o u).Pre G := by
  have hW := S.hW'
  have hbr := S.bP_ge
  have hbe := bP_eq (r := r) (β := β)
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 by omega) with
    h | h | h | h | h | h <;> subst h
  · rw [rdE, ite_eq_left rfl]
    exact ⟨(BV.sr (BV.ad (S.bvR le_rfl le_rfl) (BV.ct (abs_pow2 _))) _).allIn (by omega), trivial⟩
  · rw [rdE, ite_eq_right (by omega), ite_eq_left rfl]
    exact ⟨(S.bv_minE S.bd_xr).allIn (by omega), trivial⟩
  · rw [rdE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    exact ⟨(S.bv_maxE (by rw [S.m1_val]; exact S.min_bd S.bd_xr)).allIn (by omega), trivial⟩
  · rw [rdE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    exact ⟨(BV.sr (BV.ad (BV.sb (BV.ct (k := 0) (by simp)) (S.bvI le_rfl le_rfl))
      (BV.ct (abs_pow2 _))) _).allIn (by omega), trivial⟩
  · rw [rdE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl]
    exact ⟨(S.bv_minE S.bd_xi).allIn (by omega), trivial⟩
  · rw [rdE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact ⟨(S.bv_maxE (by rw [S.m4_val]; exact S.min_bd S.bd_xi)).allIn (by omega), trivial⟩

theorem bd_v {f : ℕ} (hf : f < 4) : |G (vPos q β o f)| ≤ 2 ^ r := by
  rw [S.vPos_val hf, Int.abs_eq_natAbs]
  exact_mod_cast S.fV_bd hf

theorem bd_ng {f : ℕ} (hf : f < 4) : |G (os q β o + 2 * f)| ≤ 2 ^ 0 :=
  abs01 (by rw [S.ng_val hf]; split_ifs <;> simp)

/-- **The sign entries.** -/
theorem sgE_ok {u : ℕ} (hu : u < 8) : (sgE W q β o u).AllIn W G ∧ (sgE W q β o u).Pre G := by
  have hW := S.hW'
  have hbr := S.bP_ge
  have hbe := bP_eq (r := r) (β := β)
  have hv := S.bd_v (f := u / 2) (by omega)
  unfold sgE
  split_ifs with h
  · exact ⟨(BV.gz (BV.sb (BV.ct (k := 0) (by simp)) (BV.vr hv))).allIn (by omega), trivial⟩
  · have hs := absm (S.bd_ng (f := u / 2) (by omega)) (Nat.zero_le r)
    exact ⟨(BV.sb (BV.vr hv) (BV.ml (BV.ct (k := 1) (by norm_num))
      (BV.ml (BV.vr hs) (BV.vr hv)))).allIn (by omega), trivial⟩

theorem bd_mask {j : ℕ} (hj : j < Kh + CoefR.KF r) {x : ℕ} (hx : x = pm + j) (K : ℕ) :
    |G x| ≤ 2 ^ K := by
  rw [hx]
  exact absm (abs01 (S.hm j hj)) (Nat.zero_le K)

/-- **The parity entry.** -/
theorem parE_ok : (parE q r β Kh pm o).AllIn W G ∧ (parE q r β Kh pm o).Pre G := by
  have hW := S.hW'
  have hbr := S.bP_ge
  have hbe := bP_eq (r := r) (β := β)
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
  have hv : |G (os q β o + 2 * f + 1)| ≤ 2 ^ (Kh + r) := by
    have := S.vPos_val (f := f) hf
    have hm := S.mag_val (f := f) hf
    rw [hm, Int.natCast_natAbs, abs_abs, ← this]
    exact absm (S.bd_v hf) (by omega)
  have hs : |G (os q β o + 2 * f)| ≤ 2 ^ (Kh + r) := absm (S.bd_ng hf) (Nat.zero_le _)
  exact (BV.ad (BV.sm (k := 2 * (Kh + r) + 2) fun i hi =>
      (BV.ml (BV.bt (BV.vr hv) i)
        (BV.vr (S.bd_mask (j := Kh + f * (r + 2) + i) (by omega) (by ring) _))).mono (by omega))
    (BV.ml (BV.vr hs)
      (BV.vr (S.bd_mask (j := Kh + f * (r + 2) + (r + 1)) (by omega) (by ring) _)))).mono
    (by omega)

/-- **The ranges and preconditions of the coefficient block.** -/
theorem allIn_pre : ∀ y ∈ Coef W q r β Kh wr wi pd pk pm o, y.AllIn W G ∧ y.Pre G := by
  intro y hy
  simp only [Coef, List.mem_append, List.mem_ofFn, List.mem_singleton] at hy
  rcases hy with (((⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩) | ⟨u, rfl⟩) | rfl
  · exact S.flE_ok u.2
  · exact S.lpE_ok (by have := u.2; exact Nat.div_lt_of_lt_mul (by linarith))
      (Nat.mod_lt _ (by norm_num))
  · exact S.rdE_ok u.2
  · exact S.sgE_ok u.2
  · exact S.parE_ok

end CIn

end Ranges

/-! ### The size of the block -/

section Size

variable (W q r β Kh : ℕ) (wr wi : ℤ)

theorem geZ_size (e : WExp) : (geZ W e).size = e.size + 3 := by
  simp only [geZ, WExp.size]; ring

theorem flE_size_lt {pd o u : ℕ} (hu : u < q + 1) : (flE W q r pd o u).size = 7 := by
  rw [flE, ite_eq_left hu]
  simp only [XE.size, geZ_size, WExp.size]

theorem flE_size_le {pd o u : ℕ} (hu : u < nF q) : (flE W q r pd o u).size ≤ 3 * q + 7 := by
  have hn : nF q = q + 13 := rfl
  rcases (show u < q + 1 ∨ u = q + 1 ∨ u = q + 2 ∨ q + 3 ≤ u by omega) with h | h | h | h
  · rw [flE_size_lt W q r h]; omega
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_left rfl]
    simp only [XE.size, sumF_size, WExp.size, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  · subst h
    rw [flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    simp only [XE.size, sumF_size, WExp.size, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  · unfold flE
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    split_ifs <;> simp only [XE.size, geZ_size, WExp.size] <;> omega

theorem flE_sum (pd o : ℕ) : ∑ u : Fin (nF q), (flE W q r pd o u).size ≤ 43 * q + 91 := by
  rw [Fin.sum_univ_eq_sum_range (fun u => (flE W q r pd o u).size),
    show nF q = (q + 1) + 12 from rfl, Finset.sum_range_add]
  have h1 : ∑ u ∈ Finset.range (q + 1), (flE W q r pd o u).size =
      ∑ _u ∈ Finset.range (q + 1), 7 :=
    Finset.sum_congr rfl fun u hu => flE_size_lt W q r (Finset.mem_range.1 hu)
  have h2 : ∑ j ∈ Finset.range 12, (flE W q r pd o (q + 1 + j)).size ≤
      ∑ _j ∈ Finset.range 12, (3 * q + 7) :=
    Finset.sum_le_sum fun j hj => flE_size_le W q r (by
      simp only [Finset.mem_range] at hj; show q + 1 + j < q + 13; omega)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1 h2
  omega

theorem aRe_size {o t : ℕ} : (aRe q r β o t).size ≤ 1 := by
  unfold aRe; split_ifs <;> simp [WExp.size]

theorem aIm_size {o t : ℕ} : (aIm q o t).size ≤ 1 := by
  unfold aIm; split_ifs <;> simp [WExp.size]

theorem lpE_size_le {pk o t e : ℕ} : (lpE q r β wr wi pk o t e).size ≤ 7 := by
  have h1 := aRe_size q r β (o := o) (t := t)
  have h2 := aIm_size q (o := o) (t := t)
  unfold lpE
  split_ifs <;> simp only [XE.size, WExp.size, bitE_size] <;> omega

theorem rdE_size_le {o u : ℕ} : (rdE W q r β o u).size ≤ 9 := by
  have h1 := aRe_size q r β (o := o) (t := β)
  have h2 := aIm_size q (o := o) (t := β)
  unfold rdE
  split_ifs <;> simp only [XE.size, WExp.size, minE, maxE, geZ_size] <;> omega

theorem sgE_size_le {o u : ℕ} : (sgE W q β o u).size ≤ 5 := by
  unfold sgE
  split_ifs <;> simp only [XE.size, WExp.size, geZ_size] <;> omega

theorem parE_size (pm o : ℕ) : (parE q r β Kh pm o).size = 7 * Kh + 28 * r + 47 := by
  simp only [parE, XE.size, WExp.size, sumF_size, bitE_size, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  ring

/-- **The size of the coefficient block.** -/
theorem Coef_size (pd pk pm o : ℕ) :
    xletsSize (Coef W q r β Kh wr wi pd pk pm o) ≤ 43 * q + 49 * β + 7 * Kh + 28 * r + 232 := by
  unfold Coef
  simp only [xletsSize_append, xletsSize_ofFn]
  have h1 := flE_sum W q r pd o
  have h2 : ∑ u : Fin (7 * β), (lpE q r β wr wi pk o (u / 7) (u % 7)).size ≤ 7 * β * 7 := by
    calc _ ≤ ∑ _u : Fin (7 * β), 7 := Finset.sum_le_sum fun u _ => lpE_size_le q r β wr wi
      _ = _ := by simp
  have h3 : ∑ u : Fin 6, (rdE W q r β o u).size ≤ 6 * 9 := by
    calc _ ≤ ∑ _u : Fin 6, 9 := Finset.sum_le_sum fun u _ => rdE_size_le W q r β
      _ = _ := by simp
  have h4 : ∑ u : Fin 8, (sgE W q β o u).size ≤ 8 * 5 := by
    calc _ ≤ ∑ _u : Fin 8, 5 := Finset.sum_le_sum fun u _ => sgE_size_le W q β
      _ = _ := by simp
  have h5 : xletsSize [parE q r β Kh pm o] = 7 * Kh + 28 * r + 47 := by
    simp only [xletsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      XE.size]
    exact parE_size q r β Kh pm o
  omega

end Size

end CfB

end Refined

end LinearQuerySynthesis
