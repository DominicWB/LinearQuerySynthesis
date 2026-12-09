/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.LinBlk

/-!
# The mask flip as a let-program with a linear number of gates

The flip of the offset bits below the width `h` reads the `Kh` bits of `h` and the `q` offset bits
as one-bit words. It builds the **thermometer** `T[j] = [j < h]` by doubling,
`T_{k+1}[j] = h_k ∨ T_k[j]` and `T_{k+1}[2^k + j] = h_k ∧ T_k[j]` for `j < 2^k`, then writes
`v_j ⊕ T[j]`. On words of `3` bits it uses at most `3 + 48 · 2^Kh + 78 q` gates.

* `thProg`, `lxorProg`, `lxorO`;
* **`lxorProg_spec`**: the values are in range, the low variables are unchanged and the output
  variable of offset bit `j` holds `v_j ⊕ [j < h]`;
* `lletsCost_lxorProg`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace LX

open SLC

/-! ### Bit operations -/

/-- `a ∨ b` of two bits: `⌊(a + b + 1) / 2⌋`. -/
def orE (a b : WExp) : WExp := .sar (.add (.add a b) (.cst 1)) 1

/-- `a ∧ b` of two bits: `⌊(a + b) / 2⌋`. -/
def andE (a b : WExp) : WExp := .sar (.add a b) 1

/-- `a ⊕ b` of two bits: `(a + b) - 2 ⌊(a + b) / 2⌋`. -/
def xorE (a b : WExp) : WExp := .sub (.add a b) (.add (.sar (.add a b) 1) (.sar (.add a b) 1))

/-- A bit, as an integer. -/
def IsBit (x : ℤ) : Prop := x = 0 ∨ x = 1

theorem isBit_ite (p : Prop) [Decidable p] : IsBit (if p then 1 else 0) := by
  unfold IsBit; split_ifs <;> simp

theorem inRange3 {x : ℤ} : InRange 3 x ↔ -4 ≤ x ∧ x < 4 := by
  simp only [InRange]; norm_num

theorem orE_eval (v : ℕ → ℤ) (a b : ℕ) {x y : ℤ} (ha : v a = x) (hb : v b = y) (hx : IsBit x)
    (hy : IsBit y) : (orE (.var a) (.var b)).eval v = if x = 1 ∨ y = 1 then 1 else 0 := by
  simp only [orE, WExp.eval, ha, hb]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

theorem andE_eval (v : ℕ → ℤ) (a b : ℕ) {x y : ℤ} (ha : v a = x) (hb : v b = y) (hx : IsBit x)
    (hy : IsBit y) : (andE (.var a) (.var b)).eval v = if x = 1 ∧ y = 1 then 1 else 0 := by
  simp only [andE, WExp.eval, ha, hb]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

theorem xorE_eval (v : ℕ → ℤ) (a b : ℕ) {x y : ℤ} (ha : v a = x) (hb : v b = y) (hx : IsBit x)
    (hy : IsBit y) : (xorE (.var a) (.var b)).eval v = if y = 1 then 1 - x else x := by
  simp only [xorE, WExp.eval, ha, hb]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

theorem orE_allIn (v : ℕ → ℤ) (a b : ℕ) (hx : IsBit (v a)) (hy : IsBit (v b)) :
    (orE (.var a) (.var b)).AllIn 3 v := by
  simp only [orE, WExp.AllIn, WExp.eval, inRange3]
  rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> rw [h1, h2] <;> norm_num

theorem andE_allIn (v : ℕ → ℤ) (a b : ℕ) (hx : IsBit (v a)) (hy : IsBit (v b)) :
    (andE (.var a) (.var b)).AllIn 3 v := by
  simp only [andE, WExp.AllIn, WExp.eval, inRange3]
  rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> rw [h1, h2] <;> norm_num

theorem xorE_allIn (v : ℕ → ℤ) (a b : ℕ) (hx : IsBit (v a)) (hy : IsBit (v b)) :
    (xorE (.var a) (.var b)).AllIn 3 v := by
  simp only [xorE, WExp.AllIn, WExp.eval, inRange3]
  rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-! ### The thermometer -/

/-- The entries `h_k ∨ T_k[j]` of level `k + 1`, `T_k[j]` at `t + (2^k - 1) + j`. -/
def thOr (t k : ℕ) (j : Fin (2 ^ k)) : LE := .e (orE (.var k) (.var (t + (2 ^ k - 1) + j)))

/-- The entries `h_k ∧ T_k[j]` of level `k + 1`. -/
def thAnd (t k : ℕ) (j : Fin (2 ^ k)) : LE := .e (andE (.var k) (.var (t + (2 ^ k - 1) + j)))

/-- Level `k + 1` of the thermometer. -/
def thLevel (t k : ℕ) : List LE := List.ofFn (thOr t k) ++ List.ofFn (thAnd t k)

/-- **The thermometer program** of levels `0, …, k` from the variable `t`. -/
def thProg (t : ℕ) : ℕ → List LE
  | 0 => [.e (.cst 0)]
  | k + 1 => thProg t k ++ thLevel t k

theorem thProg_length (t k : ℕ) : (thProg t k).length = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [thProg, thLevel, List.length_append, List.length_ofFn, ih]
    have := Nat.two_pow_pos k
    rw [pow_succ 2 (k + 1), pow_succ 2 k]
    omega

theorem thOr_varsLt {t k : ℕ} (hk : k < t) (j : Fin (2 ^ k)) :
    (thOr t k j).VarsLt (t + (2 ^ (k + 1) - 1)) := by
  have := j.2
  have := Nat.two_pow_pos k
  rw [pow_succ]
  simp only [thOr, orE, LE.VarsLt, WExp.VarsLt, and_true]
  omega

theorem thAnd_varsLt {t k : ℕ} (hk : k < t) (j : Fin (2 ^ k)) :
    (thAnd t k j).VarsLt (t + (2 ^ (k + 1) - 1) + 2 ^ k) := by
  have := j.2
  have := Nat.two_pow_pos k
  rw [pow_succ]
  simp only [thAnd, andE, LE.VarsLt, WExp.VarsLt]
  omega

theorem thProg_ok {t K : ℕ} (hK : K ≤ t) : ∀ k ≤ K, LLetsOK (thProg t k) t
  | 0, _ => lletsOK_cons (by simp [LE.VarsLt, WExp.VarsLt]) (lletsOK_nil _)
  | k + 1, hk => by
    refine LLetsOK_append (thProg_ok hK k (by omega)) ?_
    rw [thProg_length]
    refine LLetsOK_append (LLetsOK_ofFn _ _ (thOr_varsLt (by omega))) ?_
    rw [List.length_ofFn]
    exact LLetsOK_ofFn _ _ (thAnd_varsLt (by omega))

/-- **The thermometer**: below `t` the variables are unchanged; `T_k[j] = [j < h mod 2^k]`. -/
theorem thProg_spec {t K h : ℕ} (hK : K ≤ t) {v : ℕ → ℤ}
    (hv : ∀ i < K, v i = ((h / 2 ^ i % 2 : ℕ) : ℤ)) :
    ∀ k ≤ K, (∀ u < t, lletsEval (thProg t k) v t u = v u) ∧
      (∀ j < 2 ^ k, lletsEval (thProg t k) v t (t + (2 ^ k - 1) + j) =
        if j < h % 2 ^ k then 1 else 0) ∧ LLetsIn 3 (thProg t k) v t
  | 0, _ => by
    refine ⟨fun u hu => ?_, fun j hj => ?_, ?_⟩
    · simp only [thProg, lletsEval]
      exact Function.update_of_ne (by omega) _ _
    · have hj0 : j = 0 := by simpa using hj
      subst hj0
      simp only [thProg, lletsEval, pow_zero, Nat.sub_self, add_zero, Function.update_self,
        Nat.mod_one, lt_self_iff_false, ↓reduceIte]
      rfl
    · exact ⟨by simp [LE.AllIn, WExp.AllIn, InRange], trivial⟩
  | k + 1, hk => by
    obtain ⟨ih1, ih2, ih3⟩ := thProg_spec hK hv k (by omega)
    obtain ⟨E, hE⟩ : ∃ E, lletsEval (thProg t k) v t = E := ⟨_, rfl⟩
    rw [hE] at ih1 ih2
    have hp := Nat.two_pow_pos k
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    obtain ⟨s, hs⟩ : ∃ s, t + (2 ^ (k + 1) - 1) = s := ⟨_, rfl⟩
    have hlen : (thProg t k).length = 2 ^ (k + 1) - 1 := thProg_length t k
    have hor : ∀ j, (thOr t k j).VarsLt s := fun j => hs ▸ thOr_varsLt (by omega) j
    have hand : ∀ j, (thAnd t k j).VarsLt (s + 2 ^ k) := fun j => hs ▸ thAnd_varsLt (by omega) j
    obtain ⟨O, hO⟩ : ∃ O, lletsEval (List.ofFn (thOr t k)) E s = O := ⟨_, rfl⟩
    have hev : ∀ w : ℕ, lletsEval (thProg t (k + 1)) v t w =
        lletsEval (List.ofFn (thAnd t k)) O (s + 2 ^ k) w := by
      intro w
      simp only [thProg, thLevel]
      rw [lletsEval_append, lletsEval_append, hlen, List.length_ofFn, hE, hs, hO]
    have hhk : v k = ((h / 2 ^ k % 2 : ℕ) : ℤ) := hv k (by omega)
    have hEk : E k = v k := ih1 k (by omega)
    have hk01 := Nat.mod_two_eq_zero_or_one (h / 2 ^ k)
    have hbk : IsBit (E k) := by
      rw [hEk, hhk]; rcases hk01 with h' | h' <;> rw [h'] <;> simp [IsBit]
    have hT : ∀ j < 2 ^ k, IsBit (E (t + (2 ^ k - 1) + j)) := fun j hj => by
      rw [ih2 j hj]; exact isBit_ite _
    have hmod : h % 2 ^ (k + 1) = h % 2 ^ k + 2 ^ k * (h / 2 ^ k % 2) := Nat.mod_pow_succ
    have hmlt : h % 2 ^ k < 2 ^ k := Nat.mod_lt _ hp
    have hOlt : ∀ u < s, O u = E u := fun u hu => by rw [← hO]; exact lletsEval_lt _ _ _ hu
    have hOat : ∀ j (hj : j < 2 ^ k), O (s + j) = (thOr t k ⟨j, hj⟩).eval E := fun j hj => by
      rw [← hO]; exact lletsEval_ofFn_at _ _ _ hor ⟨j, hj⟩
    have hFlt : ∀ u < s + 2 ^ k, lletsEval (thProg t (k + 1)) v t u = O u := fun u hu => by
      rw [hev]; exact lletsEval_lt _ _ _ hu
    have hFat : ∀ j (hj : j < 2 ^ k), lletsEval (thProg t (k + 1)) v t (s + 2 ^ k + j) =
        (thAnd t k ⟨j, hj⟩).eval O := fun j hj => by
      rw [hev]; exact lletsEval_ofFn_at _ _ _ hand ⟨j, hj⟩
    refine ⟨fun u hu => ?_, fun j hj => ?_, ?_⟩
    · rw [hFlt u (by omega), hOlt u (by omega)]
      exact ih1 u hu
    · rw [hs]
      by_cases hjk : j < 2 ^ k
      · rw [hFlt _ (by omega), hOat j hjk]
        simp only [thOr]
        rw [LE.eval, orE_eval E k _ rfl rfl hbk (hT j hjk), hEk, hhk, ih2 j hjk]
        generalize h % 2 ^ (k + 1) = M1 at hmod ⊢
        generalize h % 2 ^ k = M0 at hmod hmlt ⊢
        rcases hk01 with h' | h' <;> rw [h'] at hmod ⊢ <;> push_cast <;>
          simp only [false_or, true_or, ↓reduceIte] <;>
          generalize 2 ^ k = P at hmod hmlt hjk ⊢ <;> split_ifs <;> omega
      · obtain ⟨j', rfl⟩ : ∃ j', j = 2 ^ k + j' := ⟨j - 2 ^ k, by omega⟩
        have hj' : j' < 2 ^ k := by omega
        rw [← Nat.add_assoc, hFat j' hj']
        simp only [thAnd]
        have e1 : O k = E k := hOlt k (by omega)
        have e2 : O (t + (2 ^ k - 1) + j') = E (t + (2 ^ k - 1) + j') := hOlt _ (by omega)
        rw [LE.eval, andE_eval O k _ e1 e2 hbk (hT j' hj'), hEk, hhk, ih2 j' hj']
        generalize h % 2 ^ (k + 1) = M1 at hmod ⊢
        generalize h % 2 ^ k = M0 at hmod hmlt ⊢
        rcases hk01 with h' | h' <;> rw [h'] at hmod ⊢ <;> push_cast <;>
          simp only [false_and, true_and, ↓reduceIte] <;>
          generalize 2 ^ k = P at hmod hmlt hj' ⊢ <;> split_ifs <;> omega
    · simp only [thProg, thLevel]
      refine LLetsIn_append 3 _ _ _ _ ih3 ?_
      rw [hlen, hE, hs]
      refine LLetsIn_append 3 _ _ _ _ (LLetsIn_ofFn 3 _ _ _ hor fun j => ?_) ?_
      · exact orE_allIn E k _ hbk (hT j j.2)
      · rw [List.length_ofFn, hO]
        refine LLetsIn_ofFn 3 _ _ _ hand fun j => ?_
        have e1 : O k = E k := hOlt k (by omega)
        have e2 : O (t + (2 ^ k - 1) + j) = E (t + (2 ^ k - 1) + j) := hOlt _ (by omega)
        refine andE_allIn O k _ ?_ ?_
        · rw [e1]; exact hbk
        · rw [e2]; exact hT j j.2

/-! ### The mask-flip program -/

/-- The entries `v_j ⊕ T[j]`. -/
def lxorX (Kh q : ℕ) (j : Fin q) : LE :=
  .e (xorE (.var (Kh + j)) (.var (Kh + q + (2 ^ Kh - 1) + j)))

/-- **The mask-flip program** on the `Kh` width bits and the `q` offset bits. -/
def lxorProg (Kh q : ℕ) : List LE := thProg (Kh + q) Kh ++ List.ofFn (lxorX Kh q)

/-- The outputs: the width bits unchanged, the flipped offset bits. -/
def lxorO (Kh q : ℕ) (i : Fin ((Kh + q) * 1)) : ℕ × ℕ :=
  if (i : ℕ) < Kh then ((i : ℕ), 0) else (Kh + q + (2 ^ (Kh + 1) - 1) + ((i : ℕ) - Kh), 0)

theorem lxorX_varsLt {Kh q : ℕ} (hq : q ≤ 2 ^ Kh) (j : Fin q) :
    (lxorX Kh q j).VarsLt (Kh + q + (2 ^ (Kh + 1) - 1)) := by
  have := j.2
  have := Nat.two_pow_pos Kh
  rw [pow_succ]
  simp only [lxorX, xorE, LE.VarsLt, WExp.VarsLt, and_self]
  omega

theorem lxorProg_ok {Kh q : ℕ} (hq : q ≤ 2 ^ Kh) : LLetsOK (lxorProg Kh q) (Kh + q) := by
  refine LLetsOK_append (thProg_ok (by omega) Kh le_rfl) ?_
  rw [thProg_length]
  exact LLetsOK_ofFn _ _ (lxorX_varsLt hq)

theorem lxorProg_length (Kh q : ℕ) : (lxorProg Kh q).length = 2 ^ (Kh + 1) - 1 + q := by
  simp [lxorProg, thProg_length]

/-- **The mask-flip program**: the values are in range, the variables below `Kh + q` are
unchanged, the output variable of offset bit `j` holds `v_j ⊕ [j < h]`. -/
theorem lxorProg_spec {Kh q h : ℕ} (hq : q ≤ 2 ^ Kh) (hh : h < 2 ^ Kh) {v : ℕ → ℤ}
    (hv : ∀ i < Kh, v i = ((h / 2 ^ i % 2 : ℕ) : ℤ)) (hb : ∀ j < q, IsBit (v (Kh + j))) :
    LLetsIn 3 (lxorProg Kh q) v (Kh + q) ∧
      (∀ u < Kh + q, lletsEval (lxorProg Kh q) v (Kh + q) u = v u) ∧
      ∀ j < q, lletsEval (lxorProg Kh q) v (Kh + q) (Kh + q + (2 ^ (Kh + 1) - 1) + j) =
        if j < h then 1 - v (Kh + j) else v (Kh + j) := by
  obtain ⟨t1, t2, t3⟩ := thProg_spec (t := Kh + q) (K := Kh) (h := h) (by omega) hv Kh le_rfl
  set E := lletsEval (thProg (Kh + q) Kh) v (Kh + q) with hE
  have hmod : h % 2 ^ Kh = h := Nat.mod_eq_of_lt hh
  have hev : ∀ w, lletsEval (lxorProg Kh q) v (Kh + q) w =
      lletsEval (List.ofFn (lxorX Kh q)) E (Kh + q + (2 ^ (Kh + 1) - 1)) w := fun w => by
    rw [lxorProg, lletsEval_append, thProg_length]
  have hx := lxorX_varsLt (Kh := Kh) hq
  refine ⟨?_, fun u hu => ?_, fun j hj => ?_⟩
  · refine LLetsIn_append 3 _ _ _ _ t3 ?_
    rw [thProg_length, ← hE]
    refine LLetsIn_ofFn 3 _ _ _ hx fun j => ?_
    refine xorE_allIn E _ _ ?_ ?_
    · rw [t1 _ (by omega)]; exact hb j j.2
    · rw [t2 j (by omega), hmod]; exact isBit_ite _
  · rw [hev, lletsEval_lt _ _ _ (by omega)]
    exact t1 u hu
  · rw [hev, show Kh + q + (2 ^ (Kh + 1) - 1) + j =
      Kh + q + (2 ^ (Kh + 1) - 1) + ((⟨j, hj⟩ : Fin q) : ℕ) from rfl, lletsEval_ofFn_at _ _ _ hx]
    simp only [lxorX]
    rw [LE.eval, xorE_eval E _ _ (t1 _ (by omega)) (t2 j (by omega)) (hb j hj) (isBit_ite _),
      hmod]
    split_ifs <;> simp_all

/-! ### Gates -/

theorem lletsCost_thProg (W t : ℕ) : ∀ k, lletsCost W (thProg t k) + 16 * W = W + 16 * W * 2 ^ k
  | 0 => by simp [thProg, lletsCost, LE.cost, wcostE]
  | k + 1 => by
    have ih := lletsCost_thProg W t k
    simp only [thProg, thLevel, lletsCost_append]
    rw [lletsCost_ofFn_const W _ (c := 11 * W) (fun j => by simp [thOr, orE, LE.cost, wcostE]; ring),
      lletsCost_ofFn_const W _ (c := 5 * W) (fun j => by simp [thAnd, andE, LE.cost, wcostE]),
      pow_succ]
    nlinarith

theorem lletsCost_lxorProg (W Kh q : ℕ) :
    lletsCost W (lxorProg Kh q) ≤ W + 16 * W * 2 ^ Kh + 26 * W * q := by
  have h := lletsCost_thProg W (Kh + q) Kh
  rw [lxorProg, lletsCost_append, lletsCost_ofFn_const W _ (c := 26 * W)
    (fun j => by simp [lxorX, xorE, LE.cost, wcostE]; ring)]
  nlinarith

end LX

end Refined

end LinearQuerySynthesis
