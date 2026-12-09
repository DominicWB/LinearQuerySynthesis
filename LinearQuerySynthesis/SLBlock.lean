/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.SLExpr

/-!
# Blocks, static bounds and arithmetic gadgets of let-programs

Tools for writing a stage of the classical oracle as a let-program (`SLExpr.lean`) and for proving
it correct.

* **Blocks.** A block is a list of expressions that read only variables defined before it
  (`BlkOK`). After a block the values are given in closed form (`letsEval_block`: variable `t + j`
  holds the value of expression `j` on the earlier values), so a program written as a sequence of
  blocks is evaluated block by block (`letsEval_append`). The range condition of `letCirc_spec`
  splits in the same way (`LetsIn_append`, `LetsIn_block`).
* **Static bounds.** `WExp.mag B e` bounds `|e|` from bounds `B u` on the variables
  (`abs_eval_le`); if every node's bound is below `2^(W-1)` (`MagOK`), every subexpression value
  lies in the range of `W`-bit two's complement (`allIn_of_magOK`). A stage proves a bound for each
  stored variable from the analysis of the evaluator and checks its expressions statically.
* **Gadgets.** `sumE` (a sum), `geZ` (the bit `[x ≥ 0]` as `1 + ⌊x / 2^(W-1)⌋`), and `divE` (the
  floor of a quotient by a constant `m`: an offset, the multiplier `⌈2^t/m⌉` and a shift by `t`;
  `magic_div`, `eval_divE`).
-/

namespace LinearQuerySynthesis

namespace SLC

namespace WExp

theorem VarsLt.mono {t t' : ℕ} (h : t ≤ t') : ∀ {e : WExp}, e.VarsLt t → e.VarsLt t'
  | var u, hv => by simp only [VarsLt] at hv ⊢; omega
  | cst _, _ => trivial
  | add _ _, hv => ⟨VarsLt.mono h hv.1, VarsLt.mono h hv.2⟩
  | sub _ _, hv => ⟨VarsLt.mono h hv.1, VarsLt.mono h hv.2⟩
  | mul _ _, hv => ⟨VarsLt.mono h hv.1, VarsLt.mono h hv.2⟩
  | sar a _, hv => VarsLt.mono (e := a) h hv

/-! ### Static bounds -/

/-- A static bound on the absolute value of an expression, from bounds `B u` on the variables. -/
def mag (B : ℕ → ℕ) : WExp → ℕ
  | var u => B u
  | cst c => c.natAbs
  | add a b => a.mag B + b.mag B
  | sub a b => a.mag B + b.mag B
  | mul a b => a.mag B * b.mag B
  | sar a _ => a.mag B

/-- Every node's static bound is below `2^(W-1)`. -/
def MagOK (B : ℕ → ℕ) (W : ℕ) : WExp → Prop
  | var u => B u < 2 ^ (W - 1)
  | cst c => c.natAbs < 2 ^ (W - 1)
  | add a b => a.MagOK B W ∧ b.MagOK B W ∧ a.mag B + b.mag B < 2 ^ (W - 1)
  | sub a b => a.MagOK B W ∧ b.MagOK B W ∧ a.mag B + b.mag B < 2 ^ (W - 1)
  | mul a b => a.MagOK B W ∧ b.MagOK B W ∧ a.mag B * b.mag B < 2 ^ (W - 1)
  | sar a _ => a.MagOK B W

theorem mag_lt_of_magOK {B : ℕ → ℕ} {W : ℕ} : ∀ {e : WExp}, e.MagOK B W → e.mag B < 2 ^ (W - 1)
  | var _, h => h
  | cst _, h => h
  | add _ _, h => h.2.2
  | sub _ _, h => h.2.2
  | mul _ _, h => h.2.2
  | sar a _, h => mag_lt_of_magOK (e := a) h

theorem abs_eval_le {t : ℕ} {B : ℕ → ℕ} {v : ℕ → ℤ} (hv : ∀ u < t, |v u| ≤ B u) :
    ∀ {e : WExp}, e.VarsLt t → |e.eval v| ≤ e.mag B
  | var u, h => hv u h
  | cst c, _ => by
    simp only [eval, mag]
    rw [Int.abs_eq_natAbs]
  | add a b, h => by
    simp only [eval, mag]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (abs_eval_le hv h.1) (abs_eval_le hv h.2))
  | sub a b, h => by
    simp only [eval, mag]
    push_cast
    exact (abs_sub _ _).trans (add_le_add (abs_eval_le hv h.1) (abs_eval_le hv h.2))
  | mul a b, h => by
    simp only [eval, mag]
    push_cast
    rw [abs_mul]
    exact mul_le_mul (abs_eval_le hv h.1) (abs_eval_le hv h.2) (abs_nonneg _) (by positivity)
  | sar a c, h => by
    simp only [eval, mag]
    exact (Int.abs_ediv_le_abs _ _).trans (abs_eval_le (e := a) hv h)

theorem inRange_of_abs {W : ℕ} {x : ℤ} {m : ℕ} (h : |x| ≤ m) (hm : m < 2 ^ (W - 1)) :
    InRange W x := by
  have h1 := abs_le.1 h
  have h2 : (m : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hm
  exact ⟨by linarith, by linarith⟩

theorem allIn_of_magOK {t W : ℕ} {B : ℕ → ℕ} {v : ℕ → ℤ} (hv : ∀ u < t, |v u| ≤ B u) :
    ∀ {e : WExp}, e.VarsLt t → e.MagOK B W → e.AllIn W v
  | var u, h, hm => inRange_of_abs (hv u h) hm
  | cst c, _, hm => inRange_of_abs (by rw [Int.abs_eq_natAbs]) hm
  | add a b, h, hm => ⟨allIn_of_magOK hv h.1 hm.1, allIn_of_magOK hv h.2 hm.2.1,
      inRange_of_abs (abs_eval_le hv (e := add a b) h) hm.2.2⟩
  | sub a b, h, hm => ⟨allIn_of_magOK hv h.1 hm.1, allIn_of_magOK hv h.2 hm.2.1,
      inRange_of_abs (abs_eval_le hv (e := sub a b) h) hm.2.2⟩
  | mul a b, h, hm => ⟨allIn_of_magOK hv h.1 hm.1, allIn_of_magOK hv h.2 hm.2.1,
      inRange_of_abs (abs_eval_le hv (e := mul a b) h) hm.2.2⟩
  | sar a c, h, hm => ⟨allIn_of_magOK (e := a) hv h hm,
      inRange_of_abs (abs_eval_le hv (e := sar a c) h) (mag_lt_of_magOK (e := a) hm)⟩

/-! ### Sums -/

/-- The sum of a list of expressions. -/
def sumE : List WExp → WExp
  | [] => cst 0
  | e :: es => add e (sumE es)

theorem eval_sumE (v : ℕ → ℤ) : ∀ l : List WExp, (sumE l).eval v = (l.map fun e => e.eval v).sum
  | [] => rfl
  | e :: es => by simp only [sumE, eval, eval_sumE v es, List.map_cons, List.sum_cons]

theorem varsLt_sumE {t : ℕ} : ∀ l : List WExp, (∀ e ∈ l, e.VarsLt t) → (sumE l).VarsLt t
  | [], _ => trivial
  | e :: es, h => ⟨h e List.mem_cons_self, varsLt_sumE es fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem mag_sumE (B : ℕ → ℕ) : ∀ l : List WExp, (sumE l).mag B = (l.map fun e => e.mag B).sum
  | [] => rfl
  | e :: es => by simp only [sumE, mag, mag_sumE B es, List.map_cons, List.sum_cons]

theorem magOK_sumE {B : ℕ → ℕ} {W : ℕ} : ∀ l : List WExp, (∀ e ∈ l, e.MagOK B W) →
    (l.map fun e => e.mag B).sum < 2 ^ (W - 1) → (sumE l).MagOK B W
  | [], _, _ => by simp only [sumE, MagOK, Int.natAbs_zero]; positivity
  | e :: es, h, hs => by
    simp only [List.map_cons, List.sum_cons] at hs
    refine ⟨h e List.mem_cons_self, magOK_sumE es (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (by omega), ?_⟩
    rw [mag_sumE]
    exact hs

theorem size_sumE : ∀ l : List WExp, (sumE l).size = (l.map fun e => e.size + 1).sum + 1
  | [] => rfl
  | e :: es => by simp only [sumE, size, size_sumE es, List.map_cons, List.sum_cons]; omega

/-! ### Comparison with zero -/

/-- The bit `[x ≥ 0]` of a value in range: `1 + ⌊x / 2^(W-1)⌋`. -/
def geZ (W : ℕ) (e : WExp) : WExp := add (cst 1) (sar e (W - 1))

theorem geZ_val {W : ℕ} {x : ℤ} (hx : InRange W x) :
    1 + x / 2 ^ (W - 1) = if 0 ≤ x then 1 else 0 := by
  obtain ⟨h1, h2⟩ := hx
  have hP : (0 : ℤ) < 2 ^ (W - 1) := by positivity
  split_ifs with h
  · rw [Int.ediv_eq_zero_of_lt h h2]; ring
  · push Not at h
    have e := Int.mul_ediv_add_emod x (2 ^ (W - 1))
    have r0 := Int.emod_nonneg x hP.ne'
    have r1 := Int.emod_lt_of_pos x hP
    set q := x / 2 ^ (W - 1)
    set r := x % 2 ^ (W - 1)
    have hq1 : q < 0 := by
      by_contra hc
      push Not at hc
      nlinarith
    have hq2 : -1 ≤ q := by
      by_contra hc
      push Not at hc
      have : q ≤ -2 := by omega
      nlinarith
    omega

theorem eval_geZ {W : ℕ} (v : ℕ → ℤ) (e : WExp) (hx : InRange W (e.eval v)) :
    (geZ W e).eval v = if 0 ≤ e.eval v then 1 else 0 := by
  simp only [geZ, eval]
  exact geZ_val hx

theorem varsLt_geZ {W t : ℕ} {e : WExp} (h : e.VarsLt t) : (geZ W e).VarsLt t := ⟨trivial, h⟩

theorem magOK_geZ {B : ℕ → ℕ} {W : ℕ} {e : WExp} (h : e.MagOK B W)
    (h1 : 1 + e.mag B < 2 ^ (W - 1)) : (geZ W e).MagOK B W := by
  refine ⟨?_, h, ?_⟩
  · show (1 : ℤ).natAbs < 2 ^ (W - 1)
    simp only [Int.natAbs_one]; omega
  · show (1 : ℤ).natAbs + e.mag B < 2 ^ (W - 1)
    simpa using h1

theorem size_geZ (W : ℕ) (e : WExp) : (geZ W e).size = e.size + 3 := by
  simp only [geZ, size]; omega

/-! ### Division by a constant -/

/-- **The magic multiplier**: for `0 ≤ N < 2^Q` and `m 2^Q ≤ 2^t`,
`⌊N ⌈2^t/m⌉ / 2^t⌋ = ⌊N / m⌋`. -/
theorem magic_div {N m Q t : ℕ} (hm : 0 < m) (hN : N < 2 ^ Q) (ht : m * 2 ^ Q ≤ 2 ^ t) :
    N * ((2 ^ t + m - 1) / m) / 2 ^ t = N / m := by
  set g := (2 ^ t + m - 1) / m with hg
  have hT : 0 < 2 ^ t := by positivity
  have hgm1 : g * m ≤ 2 ^ t + m - 1 := Nat.div_mul_le_self _ _
  have hgm2 : 2 ^ t + m - 1 < g * m + m := Nat.lt_div_mul_add hm
  set gm := g * m with hgm
  have hlo : 2 ^ t ≤ gm := by omega
  have hhi : gm ≤ 2 ^ t + (m - 1) := by omega
  set q := N / m with hq
  set r := N % m with hr
  have hNqr : m * q + r = N := Nat.div_add_mod N m
  have hrm : r < m := Nat.mod_lt N hm
  apply Nat.div_eq_of_lt_le
  · calc q * 2 ^ t ≤ q * gm := Nat.mul_le_mul_left _ hlo
      _ = (m * q) * g := by rw [hgm]; ring
      _ ≤ N * g := Nat.mul_le_mul_right _ (by omega)
  · apply Nat.lt_of_mul_lt_mul_right (a := m)
    have h1 : N * g * m = N * gm := by rw [hgm]; ring
    have h2 : N * gm ≤ N * 2 ^ t + N * (m - 1) := by
      calc N * gm ≤ N * (2 ^ t + (m - 1)) := Nat.mul_le_mul_left _ hhi
        _ = N * 2 ^ t + N * (m - 1) := by ring
    have h3 : N * (m - 1) < 2 ^ t := by
      calc N * (m - 1) ≤ N * m := Nat.mul_le_mul_left _ (by omega)
        _ < 2 ^ Q * m := Nat.mul_lt_mul_of_pos_right hN hm
        _ = m * 2 ^ Q := by ring
        _ ≤ 2 ^ t := ht
    have h4 : (q + 1) * 2 ^ t * m = N * 2 ^ t + (m - r) * 2 ^ t := by
      have e1 : (q + 1) * 2 ^ t * m = (m * q + m) * 2 ^ t := by ring
      rw [e1]
      have e2 : m * q + m = N + (m - r) := by omega
      rw [e2]; ring
    have h5 : 2 ^ t ≤ (m - r) * 2 ^ t := Nat.le_mul_of_pos_left _ (by omega)
    rw [h1, h4]
    omega

/-- `⌊x / m⌋` by an offset `o m`, the multiplier `⌈2^t/m⌉` and a shift by `t`. -/
def divE (e : WExp) (m o t : ℕ) : WExp :=
  sub (sar (mul (add e (cst ((o * m : ℕ) : ℤ))) (cst (((2 ^ t + m - 1) / m : ℕ) : ℤ))) t)
    (cst (o : ℤ))

theorem eval_divE (v : ℕ → ℤ) (e : WExp) {m o Q t : ℕ} (hm : 0 < m)
    (h0 : 0 ≤ e.eval v + (o * m : ℕ)) (hQ : e.eval v + (o * m : ℕ) < 2 ^ Q)
    (ht : m * 2 ^ Q ≤ 2 ^ t) : (divE e m o t).eval v = e.eval v / m := by
  simp only [divE, eval]
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hN]
  have hNQ : N < 2 ^ Q := by
    have : (N : ℤ) < 2 ^ Q := by rw [← hN]; exact hQ
    exact_mod_cast this
  have hmag := magic_div hm hNQ ht
  have e1 : (N : ℤ) * (((2 ^ t + m - 1) / m : ℕ) : ℤ) / 2 ^ t = ((N / m : ℕ) : ℤ) := by
    rw [← hmag]; push_cast; rfl
  rw [e1]
  have e2 : ((N / m : ℕ) : ℤ) = (N : ℤ) / m := by push_cast; rfl
  rw [e2, ← hN]
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show e.eval v + ((o * m : ℕ) : ℤ) = e.eval v + (o : ℤ) * m by push_cast; ring,
    Int.add_mul_ediv_right _ _ hm']
  ring

theorem varsLt_divE {t : ℕ} {e : WExp} (h : e.VarsLt t) (m o s : ℕ) : (divE e m o s).VarsLt t :=
  ⟨⟨⟨h, trivial⟩, trivial⟩, trivial⟩

theorem size_divE (e : WExp) (m o t : ℕ) : (divE e m o t).size = e.size + 7 := by
  simp only [divE, size]

end WExp

/-! ### Appending let-programs; blocks -/

open WExp

theorem letsEval_append : ∀ (l₁ l₂ : List WExp) (v : ℕ → ℤ) (t : ℕ),
    letsEval (l₁ ++ l₂) v t = letsEval l₂ (letsEval l₁ v t) (t + l₁.length)
  | [], l₂, v, t => by simp [letsEval]
  | e :: l₁, l₂, v, t => by
    rw [List.cons_append, letsEval, letsEval, letsEval_append l₁ l₂ _ (t + 1)]
    simp only [List.length_cons]
    congr 1
    omega

theorem LetsIn_append (W : ℕ) : ∀ (l₁ l₂ : List WExp) (v : ℕ → ℤ) (t : ℕ),
    LetsIn W (l₁ ++ l₂) v t ↔ LetsIn W l₁ v t ∧ LetsIn W l₂ (letsEval l₁ v t) (t + l₁.length)
  | [], l₂, v, t => by simp [LetsIn, letsEval]
  | e :: l₁, l₂, v, t => by
    rw [List.cons_append, LetsIn, LetsIn, LetsIn_append W l₁ l₂ _ (t + 1), letsEval]
    simp only [List.length_cons]
    rw [show t + 1 + l₁.length = t + (l₁.length + 1) by omega]
    tauto

theorem LetsOK_append {l₁ l₂ : List WExp} {t : ℕ} (h₁ : LetsOK l₁ t)
    (h₂ : LetsOK l₂ (t + l₁.length)) : LetsOK (l₁ ++ l₂) t := by
  intro j hj
  by_cases hj1 : j < l₁.length
  · rw [List.getElem_append_left hj1]
    exact h₁ j hj1
  · rw [List.getElem_append_right (by omega)]
    have := h₂ (j - l₁.length) (by simp at hj; omega)
    rwa [show t + l₁.length + (j - l₁.length) = t + j by omega] at this

theorem letsSize_append (l₁ l₂ : List WExp) : letsSize (l₁ ++ l₂) = letsSize l₁ + letsSize l₂ := by
  simp [letsSize]

/-- A block reads only the variables below its first variable `t`. -/
def BlkOK (blk : List WExp) (t : ℕ) : Prop := ∀ e ∈ blk, e.VarsLt t

theorem BlkOK.letsOK {blk : List WExp} {t : ℕ} (h : BlkOK blk t) : LetsOK blk t :=
  fun j hj => VarsLt.mono (by omega) (h _ (List.getElem_mem hj))

/-- The values after a block: variable `t + j` holds the value of expression `j`. -/
def bEnv (v : ℕ → ℤ) (t : ℕ) (blk : List WExp) (u : ℕ) : ℤ :=
  if h : t ≤ u ∧ u < t + blk.length then (blk[u - t]'(by omega)).eval v else v u

theorem bEnv_lt (v : ℕ → ℤ) (t : ℕ) (blk : List WExp) {u : ℕ} (hu : u < t) :
    bEnv v t blk u = v u := by
  rw [bEnv, dite_eq_right_iff.2 (fun h => absurd h (by omega))]

theorem bEnv_ge (v : ℕ → ℤ) (t : ℕ) (blk : List WExp) {u : ℕ} (hu : t + blk.length ≤ u) :
    bEnv v t blk u = v u := by
  rw [bEnv, dite_eq_right_iff.2 (fun h => absurd h (by omega))]

theorem bEnv_at (v : ℕ → ℤ) (t : ℕ) (blk : List WExp) (j : ℕ) (hj : j < blk.length) :
    bEnv v t blk (t + j) = (blk[j]).eval v := by
  have h : t ≤ t + j ∧ t + j < t + blk.length := by omega
  rw [bEnv, dite_eq_left_of_eq_true (eq_true h)]
  congr 2
  omega

/-- **The values after a block** are given in closed form. -/
theorem letsEval_block : ∀ (blk : List WExp) (v : ℕ → ℤ) (t : ℕ), BlkOK blk t →
    letsEval blk v t = bEnv v t blk
  | [], v, t, _ => by
    funext u
    simp [letsEval, bEnv]
  | e :: es, v, t, h => by
    have he : e.VarsLt t := h e List.mem_cons_self
    have hes : BlkOK es (t + 1) := fun x hx => VarsLt.mono (by omega)
      (h x (List.mem_cons_of_mem _ hx))
    rw [letsEval, letsEval_block es _ (t + 1) hes]
    funext u
    by_cases hut : u = t
    · subst hut
      rw [bEnv_lt _ _ _ (by omega), Function.update_self]
      have h0 := bEnv_at v u (e :: es) 0 (by simp)
      rw [add_zero] at h0
      rw [h0]
      simp
    by_cases hlt : u < t
    · rw [bEnv_lt _ _ _ (by omega), Function.update_of_ne hut, bEnv_lt _ _ _ hlt]
    by_cases hge : t + 1 + es.length ≤ u
    · rw [bEnv_ge _ _ _ hge, Function.update_of_ne hut, bEnv_ge _ _ _ (by simp; omega)]
    · obtain ⟨j, rfl⟩ : ∃ j, u = t + 1 + j := ⟨u - (t + 1), by omega⟩
      have hj : j < es.length := by omega
      rw [bEnv_at _ _ _ j hj]
      rw [show t + 1 + j = t + (j + 1) by omega, bEnv_at v t (e :: es) (j + 1) (by simp; omega)]
      simp only [List.getElem_cons_succ]
      refine eval_congr (h _ (List.mem_cons_of_mem _ (List.getElem_mem hj))) fun w hw => ?_
      rw [Function.update_of_ne (by omega)]

/-- **The range condition of a block**: every expression in range on the earlier values. -/
theorem LetsIn_block (W : ℕ) : ∀ (blk : List WExp) (v : ℕ → ℤ) (t : ℕ), BlkOK blk t →
    (∀ e ∈ blk, e.AllIn W v) → LetsIn W blk v t
  | [], _, _, _, _ => trivial
  | e :: es, v, t, h, ha => by
    have he : e.VarsLt t := h e List.mem_cons_self
    refine ⟨ha e List.mem_cons_self, LetsIn_block W es _ (t + 1)
      (fun x hx => VarsLt.mono (by omega) (h x (List.mem_cons_of_mem _ hx))) fun x hx => ?_⟩
    have hx' := h x (List.mem_cons_of_mem _ hx)
    exact allIn_congr hx' (fun w hw => (Function.update_of_ne (by omega) _ _).symm)
      (ha x (List.mem_cons_of_mem _ hx))

/-- The size of a block is the sum of the sizes of its expressions. -/
theorem letsSize_eq (blk : List WExp) : letsSize blk = (blk.map WExp.size).sum := rfl

/-! ### The final values of a let-program -/

theorem letsEval_ge : ∀ (es : List WExp) (v : ℕ → ℤ) (t : ℕ) {u : ℕ}, t + es.length ≤ u →
    letsEval es v t u = v u
  | [], _, _, _, _ => rfl
  | e :: es, v, t, u, hu => by
    simp only [List.length_cons] at hu
    rw [letsEval, letsEval_ge es _ _ (by omega), Function.update_of_ne (by omega)]

/-- **Every variable holds the value of its expression on the final values**: in a let-program
whose expressions read only earlier variables, the final values are a fixed point. -/
theorem letsEval_fix : ∀ (es : List WExp) (v : ℕ → ℤ) (t : ℕ), LetsOK es t →
    ∀ (j : ℕ) (hj : j < es.length), letsEval es v t (t + j) = (es[j]).eval (letsEval es v t)
  | [], _, _, _, j, hj => absurd hj (by simp)
  | e :: es, v, t, hok, j, hj => by
    obtain ⟨he, hes⟩ := hok.cons
    cases j with
    | zero =>
      simp only [add_zero, List.getElem_cons_zero]
      rw [letsEval_cons]
      exact eval_congr he fun u hu => (letsEval_lt _ _ _ hu).symm
    | succ j =>
      simp only [List.getElem_cons_succ]
      have hj' : j < es.length := by simp at hj; omega
      have := letsEval_fix es (Function.update v t (e.eval v)) (t + 1) hes j hj'
      rw [show t + (j + 1) = t + 1 + j by omega, letsEval, this]

/-- **The range condition on the final values.** -/
theorem LetsIn_of_fix (W : ℕ) : ∀ (es : List WExp) (v : ℕ → ℤ) (t : ℕ), LetsOK es t →
    (∀ (j : ℕ) (hj : j < es.length), (es[j]).AllIn W (letsEval es v t)) → LetsIn W es v t
  | [], _, _, _, _ => trivial
  | e :: es, v, t, hok, h => by
    obtain ⟨he, hes⟩ := hok.cons
    refine ⟨?_, LetsIn_of_fix W es _ (t + 1) hes fun j hj => ?_⟩
    · have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      exact allIn_congr he (fun u hu => letsEval_lt _ _ _ hu) h0
    · have := h (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      exact this

end SLC

end LinearQuerySynthesis
