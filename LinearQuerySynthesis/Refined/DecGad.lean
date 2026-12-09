/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.DecProg
import LinearQuerySynthesis.Refined.GFBits
import LinearQuerySynthesis.Refined.SelFix

set_option autoImplicit false

/-!
# The gadgets of the decoder program: their values

* `eqE_val`: the equality indicator of values in `[0, X]`, `X² < 2^{W-1}`;
* `selX_val`: the selection by a bit; `dvE_val`: the test `x ≡ 0 (mod 2^e)`;
* `mulE_val`, `addMulE_val`: the bits of `a b` and of `a + b c` over `𝔽_{2^m}`, when the constants
  are the multiplication table of the field (`FOK`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

open SLC SLC.WExp XC

/-- **The equality indicator** of values in `[0, X]`. -/
theorem eqE_val {W : ℕ} {x y : WExp} {v : ℕ → ℤ} {X : ℤ} (hx0 : 0 ≤ x.eval v)
    (hxX : x.eval v ≤ X) (hy0 : 0 ≤ y.eval v) (hyX : y.eval v ≤ X) (hXW : X * X < 2 ^ (W - 1)) :
    (eqE W x y).eval v = if x.eval v = y.eval v then 1 else 0 := by
  have hd : (x.eval v - y.eval v) * (y.eval v - x.eval v) = -((x.eval v - y.eval v) ^ 2) := by ring
  have hsq : (x.eval v - y.eval v) ^ 2 ≤ X * X := by nlinarith
  have hsar : (x.eval v - y.eval v) * (y.eval v - x.eval v) / 2 ^ (W - 1) =
      if x.eval v = y.eval v then 0 else -1 := by
    rw [SelC.sign_div (by rw [hd]; nlinarith) (by rw [hd]; nlinarith), hd]
    by_cases h : x.eval v = y.eval v
    · rw [ite_eq_left h, ite_eq_left (by rw [h]; simp)]
    · have h1 : 0 < (x.eval v - y.eval v) ^ 2 := by
        have : x.eval v - y.eval v ≠ 0 := sub_ne_zero.2 h
        positivity
      rw [ite_eq_right h, ite_eq_right (by linarith)]
  simp only [eqE, WExp.eval]
  rw [hsar]; split_ifs <;> ring

theorem ite01 (P : Prop) [Decidable P] : (if P then (1 : ℤ) else 0) = 0 ∨ (if P then (1 : ℤ) else 0) = 1 := by
  split_ifs <;> simp

/-- **The selection by a bit.** -/
theorem selX_val {f a b : WExp} {v : ℕ → ℤ} (hf : f.eval v = 0 ∨ f.eval v = 1) :
    (DPar.selX f a b).eval v = if f.eval v = 1 then a.eval v else b.eval v := by
  simp only [DPar.selX, WExp.eval]
  rcases hf with h | h <;> rw [h] <;> simp

/-- **The selection by an indicator.** -/
theorem selX_ite {f a b : WExp} {v : ℕ → ℤ} {P : Prop} [Decidable P]
    (hf : f.eval v = if P then 1 else 0) :
    (DPar.selX f a b).eval v = if P then a.eval v else b.eval v := by
  simp only [DPar.selX, WExp.eval]
  rw [hf]; split_ifs <;> ring

namespace DPar

variable (D : DPar)

/-- **The divisibility test** `[x ≡ 0 (mod 2^e)]` of a value `x ≥ 0`. -/
theorem dvE_val {x : WExp} {v : ℕ → ℤ} {e : ℕ} (hx : 0 ≤ x.eval v) (he : (2 : ℤ) ^ e * 2 ^ e < 2 ^ (D.W - 1)) :
    (D.dvE x e).eval v = if x.eval v % 2 ^ e = 0 then 1 else 0 := by
  have _ := hx  -- not needed by this proof; kept in the statement
  have hp : (0 : ℤ) < 2 ^ e := by positivity
  have hr : x.eval v - 2 ^ e * (x.eval v / 2 ^ e) = x.eval v % 2 ^ e := by
    have := Int.emod_add_ediv_mul (x.eval v) (2 ^ e); linarith
  unfold dvE
  rw [eqE_val (X := 2 ^ e) (by simp only [WExp.eval]; rw [hr]; exact Int.emod_nonneg _ hp.ne')
    (by simp only [WExp.eval]; rw [hr]; exact (Int.emod_lt_of_pos _ hp).le) (by simp [WExp.eval])
    (by simp [WExp.eval]) he]
  simp only [WExp.eval, hr]

/-- The connection of the constants with the field `𝔽_{2^m}` of `n`. -/
structure FOK (n : ℕ) : Prop where
  hm : D.m = fieldDeg n
  hrt : ∀ u v h, D.rt u v h = GFB.rt n u v h

variable {D} {n : ℕ}

theorem sum_rt (hD : D.FOK n) {G : ℕ → ℤ} {pa pb : ℕ → ℕ} {a b : Fld n}
    (ha : ∀ u < D.m, G (pa u) = GFB.bz n a u) (hb : ∀ v < D.m, G (pb v) = GFB.bz n b v) (h : ℕ) :
    (sumF D.m fun u => sumF D.m fun v => mul (mul (cst (D.rt u v h)) (var (pa u))) (var (pb v))).eval G =
      ∑ u ∈ Finset.range (fieldDeg n), ∑ v ∈ Finset.range (fieldDeg n),
        GFB.bz n a u * GFB.bz n b v * GFB.rt n u v h := by
  rw [sumF_eval, ← hD.hm]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [sumF_eval]
  refine Finset.sum_congr rfl fun v hv => ?_
  simp only [WExp.eval]
  rw [ha u (Finset.mem_range.1 hu), hb v (Finset.mem_range.1 hv), hD.hrt]
  ring

/-- **The bits of a product.** -/
theorem mulE_val (hD : D.FOK n) {G : ℕ → ℤ} {pa pb : ℕ → ℕ} {a b : Fld n}
    (ha : ∀ u < D.m, G (pa u) = GFB.bz n a u) (hb : ∀ v < D.m, G (pb v) = GFB.bz n b v) (h : ℕ) :
    (D.mulE pa pb h).eval G = GFB.bz n (a * b) h := by
  unfold mulE
  rw [bitE_val, sum_rt hD ha hb, GFB.bz_mul]
  simp

/-- **The bits of `a + b c`.** -/
theorem addMulE_val (hD : D.FOK n) {G : ℕ → ℤ} {pa : ℕ} {pb pc : ℕ → ℕ} {a b c : Fld n} {h : ℕ}
    (ha : G pa = GFB.bz n a h)
    (hb : ∀ u < D.m, G (pb u) = GFB.bz n b u) (hc : ∀ v < D.m, G (pc v) = GFB.bz n c v) :
    (D.addMulE pa pb pc h).eval G = GFB.bz n (a + b * c) h := by
  unfold addMulE
  rw [bitE_val]
  simp only [WExp.eval]
  rw [sum_rt hD hb hc, ha, GFB.bz_add, GFB.bz_mul]
  simp

end DPar

end DecC

end Refined

end LinearQuerySynthesis
