/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenFirst
import LinearQuerySynthesis.Refined.GFBits
import LinearQuerySynthesis.Refined.DecRnd
import LinearQuerySynthesis.Gen.ParamPrim

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: arithmetic in `𝔽_{2^m}`

The counted computations behind the field `Fld n = GF (modulus n)` of the refined construction.

* `xorN`: the bitwise exclusive or of two numbers, charged `cN a b` like an addition (a linear-time bit
  operation, so the quadratic charge of the model of `Gen.Basic` is an over-estimate).
* `pmulL`, `pmodC`: the carry-less product and the schoolbook reduction (`GF2.pmul`, `GF2.pmod`).
* `mulGC`, `gpowL`: the product and the powers of residues (`GF2.GF`).
* `irrTestC`, `findIrrC`: the irreducibility test by trial division and the search of the modulus
  (`GF2.irrTest`, `GF2.findIrr`).

Every computation comes with its value (`_val`) and a bound on its cost (`_cost_le`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenS

namespace FieldC

open Exec Gen GF2

/-! ### Exclusive or -/

/-- **The bitwise exclusive or**, charged like an addition. -/
def xorN (a b : ℕ) : Cnt ℕ := ⟨a ^^^ b, cN a b⟩

@[simp] theorem xorN_val (a b : ℕ) : (xorN a b).val = a ^^^ b := rfl
@[simp] theorem xorN_cost (a b : ℕ) : (xorN a b).cost = cN a b := rfl

/-! ### The carry-less product -/

/-- **The carry-less product** `GF2.pmul a b`, with fuel. -/
def pmulL : ℕ → ℕ → ℕ → Cnt ℕ
  | 0, _, _ => pure 0
  | f + 1, a, b => do
    let z ← eqN b 0
    if z then pure 0 else do
      let r ← modN b 2
      let o ← eqN r 1
      let a2 ← addN a a
      let b2 ← divN b 2
      let rest ← pmulL f a2 b2
      xorN (if o then a else 0) rest

theorem pmul_zero (a : ℕ) : pmul a 0 = 0 := by rw [pmul]; simp

theorem pmul_ne_zero {a b : ℕ} (hb : b ≠ 0) :
    pmul a b = (if b % 2 = 1 then a else 0) ^^^ pmul (a + a) (b / 2) := by
  rw [pmul, dite_eq_right hb, Nat.shiftLeft_eq, pow_one, Nat.mul_two]

theorem pmulL_val : ∀ f a b, b.size ≤ f → (pmulL f a b).val = pmul a b
  | 0, a, b, h => by
    have hb : b = 0 := Nat.size_eq_zero.1 (by omega)
    subst hb; simp [pmulL, pmul_zero]
  | f + 1, a, b, h => by
    by_cases hb : b = 0
    · subst hb; simp [pmulL, pmul_zero]
    · have e := Gen.size_eq_div_two hb
      simp only [pmulL, val_bind, eqN_val, hb, decide_false, Bool.false_eq_true, ↓reduceIte, modN_val,
        addN_val, divN_val, xorN_val, decide_eq_true_eq]
      rw [pmulL_val f (a + a) (b / 2) (by omega), pmul_ne_zero hb]

theorem pmul_lt : ∀ a b, pmul a b < 2 ^ (a.size + b.size)
  | a, b => by
    by_cases hb : b = 0
    · subst hb; rw [pmul_zero]; positivity
    · have e := Gen.size_eq_div_two hb
      rw [pmul_ne_zero hb]
      have ih := pmul_lt (a + a) (b / 2)
      have h2 : (a + a).size ≤ a.size + 1 := Nat.size_le.2 (by
        have := Nat.lt_size_self a; rw [pow_succ]; omega)
      have hk : (a + a).size + (b / 2).size ≤ a.size + b.size := by omega
      apply Nat.xor_lt_two_pow
      · split_ifs
        · exact lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right (by norm_num) (by omega))
        · positivity
      · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by norm_num) hk)
termination_by _ b => b
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by norm_num)

theorem pmulL_cost_le {Z : ℕ} : ∀ f a b, b.size ≤ f → a.size + b.size + 2 ≤ Z →
    (pmulL f a b).cost ≤ (b.size + 1) * (6 * cB Z)
  | 0, a, b, _, _ => by simp [pmulL]
  | f + 1, a, b, hf, hZ => by
    have hb2 : (2 : ℕ) < 2 ^ Z := by
      calc (2 : ℕ) < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbZ : b < 2 ^ Z := lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by norm_num) (by omega))
    by_cases hb : b = 0
    · subst hb
      simp only [pmulL, cost_bind, eqN_cost, eqN_val, decide_true, ↓reduceIte, cost_pure, add_zero]
      have := cN_le_cB (a := 0) (b := 0) (Z := Z) (by positivity) (by positivity)
      nlinarith
    · have e := Gen.size_eq_div_two hb
      have haZ : a + a < 2 ^ Z := by
        have := Nat.lt_size_self a
        calc a + a < 2 ^ (a.size + 1) := by rw [pow_succ]; omega
          _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : (a + a).size ≤ a.size + 1 := Nat.size_le.2 (by
        have := Nat.lt_size_self a; rw [pow_succ]; omega)
      have ih := pmulL_cost_le (Z := Z) f (a + a) (b / 2) (by omega) (by omega)
      have hrest : (pmulL f (a + a) (b / 2)).val < 2 ^ Z := by
        rw [pmulL_val f _ _ (by omega)]
        exact lt_of_lt_of_le (pmul_lt _ _) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hite : (if b % 2 = 1 then a else 0) < 2 ^ Z := by split_ifs <;> omega
      simp only [pmulL, cost_bind, eqN_cost, eqN_val, hb, decide_false, Bool.false_eq_true, ↓reduceIte,
        modN_cost, modN_val, addN_cost, addN_val, divN_cost, divN_val, xorN_cost, decide_eq_true_eq]
      have c1 := cN_le_cB hbZ (show (0 : ℕ) < 2 ^ Z by positivity)
      have c2 := cN_le_cB hbZ hb2
      have c3 := cN_le_cB (show b % 2 < 2 ^ Z by omega) (show (1 : ℕ) < 2 ^ Z by omega)
      have c4 := cN_le_cB (show a < 2 ^ Z by omega) (show a < 2 ^ Z by omega)
      have c5 := cN_le_cB hite hrest
      rw [e] at ⊢
      nlinarith

/-! ### The reduction -/

/-- **The schoolbook reduction** `GF2.pmodAux f fuel a`, the size `fs` of `f` given. -/
def pmodAuxL (f fs : ℕ) : ℕ → ℕ → Cnt ℕ
  | 0, a => pure a
  | fuel + 1, a => do
    let as ← sizeC a
    let t ← ltN as fs
    if t then pure a else do
      let d ← subN as fs
      let p ← pw2C d
      let sh ← mulN f p
      let a' ← xorN a sh
      pmodAuxL f fs fuel a'

theorem pmodAuxL_val (f : ℕ) : ∀ fuel a, (pmodAuxL f f.size fuel a).val = pmodAux f fuel a
  | 0, a => rfl
  | fuel + 1, a => by
    rw [pmodAux]
    by_cases h : a.size < f.size
    · simp only [pmodAuxL, val_bind, sizeC_val, ltN_val, h, decide_true, ↓reduceIte, val_pure]
    · simp only [pmodAuxL, val_bind, sizeC_val, ltN_val, h, decide_false, Bool.false_eq_true,
        ↓reduceIte, subN_val, pw2C_val, mulN_val, xorN_val]
      rw [pmodAuxL_val f fuel, pmodStep, Nat.shiftLeft_eq]

/-- **The reduction** `GF2.pmod a f`. -/
def pmodC (a f : ℕ) : Cnt ℕ := do
  let fs ← sizeC f
  let as ← sizeC a
  pmodAuxL f fs as a

theorem pmodC_val (a f : ℕ) : (pmodC a f).val = pmod a f := by
  simp only [pmodC, val_bind, sizeC_val, pmodAuxL_val, pmod]

/-! ### Residues -/

/-- **The product of two residues** modulo `f` (`fs = f.size`, `pw = 2^{f.size - 1}`). -/
def mulGC (f fs pw x y : ℕ) : Cnt ℕ := do
  let ys ← sizeC y
  let pr ← pmulL ys x y
  let ps ← sizeC pr
  let r ← pmodAuxL f fs ps pr
  modN r pw

theorem mulGC_val {f : ℕ} (x y : GF f) :
    (mulGC f f.size (2 ^ (f.size - 1)) x.val y.val).val = (x * y).val := by
  simp only [mulGC, val_bind, sizeC_val, pmulL_val _ _ _ le_rfl, pmodAuxL_val, modN_val, GF.mul_val,
    pmod]

/-- **A power of a residue**, by squaring and multiplying, with fuel. -/
def gpowL (f fs pw : ℕ) : ℕ → ℕ → ℕ → Cnt ℕ
  | 0, _, _ => modN 1 pw
  | fuel + 1, x, k => do
    let z ← eqN k 0
    if z then modN 1 pw else do
      let xx ← mulGC f fs pw x x
      let h ← divN k 2
      let r ← modN k 2
      let o ← eqN r 1
      let rest ← gpowL f fs pw fuel xx h
      if o then mulGC f fs pw x rest else pure rest

theorem one_val' {f : ℕ} : (1 : GF f).val = 1 % 2 ^ (f.size - 1) := rfl

theorem gpow_eq {f : ℕ} (x : GF f) (k : ℕ) : GF.gpow x k =
    if k = 0 then 1 else if k % 2 = 1 then x * GF.gpow (x * x) (k / 2) else GF.gpow (x * x) (k / 2) := by
  rw [GF.gpow.eq_1 x k]
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk]

theorem gpowL_val {f : ℕ} : ∀ fuel (x : GF f) k, k.size ≤ fuel →
    (gpowL f f.size (2 ^ (f.size - 1)) fuel x.val k).val = (GF.gpow x k).val
  | 0, x, k, h => by
    have hk : k = 0 := Nat.size_eq_zero.1 (by omega)
    subst hk
    simp only [gpowL, modN_val]
    rw [gpow_eq, ite_eq_left rfl]
    rfl
  | fuel + 1, x, k, h => by
    by_cases hk : k = 0
    · subst hk
      simp only [gpowL, val_bind, eqN_val, decide_true, ↓reduceIte, modN_val]
      rw [gpow_eq, ite_eq_left rfl]
      rfl
    · have e := Gen.size_eq_div_two hk
      have ih := gpowL_val fuel (x * x) (k / 2) (by omega)
      rw [← mulGC_val] at ih
      rw [gpow_eq x k, ite_eq_right hk]
      by_cases h1 : k % 2 = 1
      · simp only [gpowL, val_bind, eqN_val, hk, decide_false, Bool.false_eq_true, ↓reduceIte, divN_val,
          modN_val, h1, decide_true, ih]
        rw [← mulGC_val]
      · simp only [gpowL, val_bind, eqN_val, hk, decide_false, Bool.false_eq_true, ↓reduceIte, divN_val,
          modN_val, h1, ih, val_pure]

/-! ### The modulus -/

/-- **The conjunction** of the tests `p g`, `g ∈ [i, i + k)`. -/
def allC (p : ℕ → Cnt Bool) : ℕ → ℕ → Cnt Bool
  | _, 0 => pure true
  | i, k + 1 => do
    let b ← p i
    let i' ← addN i 1
    let rest ← allC p i' k
    pure (b && rest)

theorem allC_val (p : ℕ → Cnt Bool) : ∀ i k, (allC p i k).val = (List.range' i k).all fun g => (p g).val
  | _, 0 => rfl
  | i, k + 1 => by
    simp only [allC, val_bind, addN_val, val_pure, allC_val p (i + 1) k, List.range'_succ, List.all_cons]

/-- **The first `t ∈ [i, i + k)` that passes** the test `p`. -/
def findC (p : ℕ → Cnt Bool) : ℕ → ℕ → Cnt (Option ℕ)
  | _, 0 => pure none
  | i, k + 1 => do
    let b ← p i
    if b then pure (some i) else do
      let i' ← addN i 1
      findC p i' k

theorem findC_val (p : ℕ → Cnt Bool) :
    ∀ i k, (findC p i k).val = (List.range' i k).find? fun t => (p t).val
  | _, 0 => rfl
  | i, k + 1 => by
    rw [List.range'_succ, List.find?_cons]
    simp only [findC, val_bind]
    cases (p i).val
    · simp only [Bool.false_eq_true, ↓reduceIte, val_bind, addN_val, findC_val p (i + 1) k]
    · rfl

/-- One test of the trial division: `g < 2` or `g` does not divide `f`. -/
def tdivC (f g : ℕ) : Cnt Bool := do
  let t ← ltN g 2
  if t then pure true else do
    let r ← pmodC f g
    let z ← eqN r 0
    pure (!z)

/-- **The irreducibility test** `GF2.irrTest f`, by trial division. -/
def irrTestC (f : ℕ) : Cnt Bool := do
  let fs ← sizeC f
  let d ← subN fs 1
  let h ← divN d 2
  let e ← addN h 1
  let B ← pw2C e
  allC (tdivC f) 0 B

theorem irrTestC_val (f : ℕ) : (irrTestC f).val = irrTest f := by
  simp only [irrTestC, val_bind, sizeC_val, subN_val, divN_val, addN_val, pw2C_val, allC_val, irrTest,
    ← List.range_eq_range']
  congr 1
  funext g
  simp only [tdivC, val_bind, ltN_val]
  by_cases hg : g < 2
  · simp [hg]
  · simp [hg, pmodC_val]

/-- **The modulus**: `GF2.findIrr d`, the first irreducible `2^d + t`, `t < 2^d`. -/
def findIrrC (d : ℕ) : Cnt ℕ := do
  let P ← pw2C d
  let o ← findC (fun t => do
    let x ← addN P t
    irrTestC x) 0 P
  match o with
  | some t => addN P t
  | none => pure P

theorem findIrrC_val (d : ℕ) : (findIrrC d).val = findIrr d := by
  simp only [findIrrC, val_bind, pw2C_val, findC_val, addN_val, irrTestC_val, ← List.range_eq_range',
    findIrr]
  cases (List.range (2 ^ d)).find? (fun t => irrTest (2 ^ d + t)) <;> rfl

/-! ### The costs -/

section Cost

variable {Z : ℕ}

theorem lt_two_pow_of_size_le {a k : ℕ} (h : a.size ≤ k) : a < 2 ^ k := Nat.size_le.1 h

theorem mul_cB_le {a b : ℕ} (h : a ≤ b) : a * cB Z ≤ b * cB Z := Nat.mul_le_mul_right _ h

theorem pmodAuxL_cost_le {f : ℕ} (hf : f ≠ 0) (hfZ : f < 2 ^ Z) (hZ : 2 ≤ Z) :
    ∀ fuel a, a < 2 ^ Z → (pmodAuxL f f.size fuel a).cost ≤ (fuel + 1) * ((4 * Z + 6) * cB Z)
  | 0, a, _ => by simp [pmodAuxL]
  | fuel + 1, a, ha => by
    have hsa : a.size ≤ Z := Nat.size_le.2 ha
    have hsf : f.size ≤ Z := Nat.size_le.2 hfZ
    have hZp : Z < 2 ^ Z := Nat.lt_two_pow_self
    have c0 := sizeC_cost_le hZ ha
    have c1 := cN_le_cB (show a.size < 2 ^ Z by omega) (show f.size < 2 ^ Z by omega)
    by_cases h : a.size < f.size
    · simp only [pmodAuxL, cost_bind, sizeC_val, ltN_cost, ltN_val, h, decide_true,
        ↓reduceIte, cost_pure, add_zero]
      have : (3 * Z + 1) * cB Z + cB Z ≤ (fuel + 1 + 1) * ((4 * Z + 6) * cB Z) := by nlinarith
      omega
    · have hle : f.size ≤ a.size := by omega
      have hd : a.size - f.size + 1 ≤ Z := by
        have := Nat.pos_of_ne_zero (fun h0 => hf (Nat.size_eq_zero.1 h0)); omega
      have hsh : f * 2 ^ (a.size - f.size) < 2 ^ a.size := by
        have := Nat.lt_size_self f
        calc f * 2 ^ (a.size - f.size) < 2 ^ f.size * 2 ^ (a.size - f.size) :=
              Nat.mul_lt_mul_of_pos_right this (by positivity)
          _ = 2 ^ a.size := by rw [← pow_add]; congr 1; omega
      have hshZ : f * 2 ^ (a.size - f.size) < 2 ^ Z :=
        lt_of_lt_of_le hsh (Nat.pow_le_pow_right (by norm_num) hsa)
      have hstep : pmodStep f a < 2 ^ Z := by
        have := size_pmodStep hf hle
        exact lt_two_pow_of_size_le (by omega)
      have c2 := cN_le_cB (show a.size < 2 ^ Z by omega) (show f.size < 2 ^ Z by omega)
      have c3 := pw2C_cost_le (a.size - f.size)
      have c3' : (a.size - f.size) * cB (a.size - f.size + 1) ≤ Z * cB Z :=
        Nat.mul_le_mul (by omega) (cB_mono hd)
      have c4 := cN_le_cB hfZ (show 2 ^ (a.size - f.size) < 2 ^ Z from
        Nat.pow_lt_pow_right (by norm_num) (by omega))
      have c5 := cN_le_cB ha hshZ
      have ih := pmodAuxL_cost_le hf hfZ hZ fuel (a ^^^ f * 2 ^ (a.size - f.size)) (by
        rw [← Nat.shiftLeft_eq]; exact hstep)
      simp only [pmodAuxL, cost_bind, sizeC_val, ltN_cost, ltN_val, h, decide_false,
        Bool.false_eq_true, ↓reduceIte, subN_cost, subN_val, pw2C_val, mulN_cost, mulN_val, xorN_cost,
        xorN_val]
      rw [show (fuel + 1 + 1) * ((4 * Z + 6) * cB Z) =
        (fuel + 1) * ((4 * Z + 6) * cB Z) + (4 * Z + 6) * cB Z by ring]
      nlinarith

theorem pmodC_cost_le {a f : ℕ} (hf : f ≠ 0) (hfZ : f < 2 ^ Z) (ha : a < 2 ^ Z) (hZ : 2 ≤ Z) :
    (pmodC a f).cost ≤ (Z + 3) * ((4 * Z + 6) * cB Z) := by
  have c1 := sizeC_cost_le hZ hfZ
  have c2 := sizeC_cost_le hZ ha
  have c3 := pmodAuxL_cost_le hf hfZ hZ a.size a ha
  have hsa : a.size ≤ Z := Nat.size_le.2 ha
  simp only [pmodC, cost_bind, sizeC_val]
  have : (a.size + 1) * ((4 * Z + 6) * cB Z) ≤ (Z + 1) * ((4 * Z + 6) * cB Z) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- The residues of `f`: below `2^{f.size - 1}`. -/
theorem mulGC_cost_le {f x y : ℕ} (hf : f ≠ 0) (hx : x < 2 ^ (f.size - 1)) (hy : y < 2 ^ (f.size - 1))
    (hZ : 2 * f.size + 2 ≤ Z) :
    (mulGC f f.size (2 ^ (f.size - 1)) x y).cost ≤ 8 * (Z + 2) ^ 2 * cB Z := by
  have hZ2 : 2 ≤ Z := by omega
  have hsx : x.size ≤ f.size - 1 := Nat.size_le.2 hx
  have hsy : y.size ≤ f.size - 1 := Nat.size_le.2 hy
  have hfZ : f < 2 ^ Z := lt_of_lt_of_le (Nat.lt_size_self f) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hyZ : y < 2 ^ Z := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpr : pmul x y < 2 ^ Z := lt_of_lt_of_le (pmul_lt x y) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hprs : (pmul x y).size ≤ Z := Nat.size_le.2 hpr
  have c1 := sizeC_cost_le hZ2 hyZ
  have c2 := pmulL_cost_le (Z := Z) y.size x y le_rfl (by omega)
  have c3 := sizeC_cost_le hZ2 hpr
  have c4 := pmodAuxL_cost_le hf hfZ hZ2 (pmul x y).size (pmul x y) hpr
  have hr : pmodAux f (pmul x y).size (pmul x y) < 2 ^ Z := by
    have := pmodAux_size hf (pmul x y).size (pmul x y) le_rfl
    exact lt_two_pow_of_size_le (by omega)
  have c5 := cN_le_cB hr (show 2 ^ (f.size - 1) < 2 ^ Z from Nat.pow_lt_pow_right (by norm_num) (by omega))
  simp only [mulGC, cost_bind, sizeC_val, pmulL_val _ _ _ le_rfl, pmodAuxL_val, modN_cost]
  have h2 : (y.size + 1) * (6 * cB Z) ≤ (Z + 1) * (6 * cB Z) := Nat.mul_le_mul_right _ (by omega)
  have h4 : ((pmul x y).size + 1) * ((4 * Z + 6) * cB Z) ≤ (Z + 1) * ((4 * Z + 6) * cB Z) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem gpowL_cost_le {f : ℕ} (hf : f ≠ 0) (hZ : 2 * f.size + 2 ≤ Z) :
    ∀ fuel (x : GF f) k, k.size ≤ fuel → k < 2 ^ Z →
      (gpowL f f.size (2 ^ (f.size - 1)) fuel x.val k).cost ≤
        (fuel + 1) * ((16 * (Z + 2) ^ 2 + 4) * cB Z)
  | 0, x, k, _, _ => by
    simp only [gpowL, modN_cost]
    have := cN_le_cB (show (1 : ℕ) < 2 ^ Z from Nat.one_lt_two_pow (by omega))
      (show 2 ^ (f.size - 1) < 2 ^ Z from Nat.pow_lt_pow_right (by norm_num) (by omega))
    nlinarith
  | fuel + 1, x, k, hk, hkZ => by
    have h1 : (1 : ℕ) < 2 ^ Z := Nat.one_lt_two_pow (by omega)
    have h2 : (2 : ℕ) < 2 ^ Z := by
      calc (2 : ℕ) < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpw : 2 ^ (f.size - 1) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    by_cases hk0 : k = 0
    · subst hk0
      simp only [gpowL, cost_bind, eqN_cost, eqN_val, decide_true, ↓reduceIte, modN_cost]
      have c1 := cN_le_cB (show (0 : ℕ) < 2 ^ Z by positivity) (show (0 : ℕ) < 2 ^ Z by positivity)
      have c2 := cN_le_cB h1 hpw
      have hA := mul_cB_le (Z := Z) (show 2 ≤ (fuel + 1 + 1) * (16 * (Z + 2) ^ 2 + 4) by nlinarith)
      rw [mul_assoc] at hA
      omega
    · have e := Gen.size_eq_div_two hk0
      have cxx := mulGC_cost_le hf x.isLt x.isLt hZ
      have ih := gpowL_cost_le hf hZ fuel (x * x) (k / 2) (by omega) (by omega)
      rw [← mulGC_val] at ih
      have hrest := gpowL_val fuel (x * x) (k / 2) (by omega)
      rw [← mulGC_val] at hrest
      have cx2 := mulGC_cost_le hf x.isLt (show (GF.gpow (x * x) (k / 2)).val < 2 ^ (f.size - 1) from
        (GF.gpow (x * x) (k / 2)).isLt) hZ
      have c1 := cN_le_cB hkZ (show (0 : ℕ) < 2 ^ Z by positivity)
      have c2 := cN_le_cB hkZ h2
      have c3 := cN_le_cB (show k % 2 < 2 ^ Z by omega) h1
      simp only [gpowL, cost_bind, eqN_cost, eqN_val, hk0, decide_false, Bool.false_eq_true,
        ↓reduceIte, divN_cost, divN_val, modN_cost, modN_val, hrest]
      rw [show (fuel + 1 + 1) * ((16 * (Z + 2) ^ 2 + 4) * cB Z) =
        (fuel + 1) * ((16 * (Z + 2) ^ 2 + 4) * cB Z) + (16 * (Z + 2) ^ 2 + 4) * cB Z by ring]
      have hA := mul_cB_le (Z := Z) (show 16 * (Z + 2) ^ 2 + 4 ≥ 8 * (Z + 2) ^ 2 + 8 * (Z + 2) ^ 2 + 4 by
        nlinarith)
      split_ifs
      · nlinarith
      · simp only [cost_pure, add_zero]
        nlinarith

theorem allC_cost_le {p : ℕ → Cnt Bool} {C : ℕ} :
    ∀ i k, i + k < 2 ^ Z → (∀ g < i + k, (p g).cost ≤ C * cB Z) →
      (allC p i k).cost ≤ k * ((C + 1) * cB Z)
  | _, 0, _, _ => by simp [allC]
  | i, k + 1, h, hp => by
    have c1 := cN_le_cB (show i < 2 ^ Z by omega) (show (1 : ℕ) < 2 ^ Z by omega)
    have ih := allC_cost_le (p := p) (C := C) (i + 1) k (by omega) (fun g hg => hp g (by omega))
    simp only [allC, cost_bind, addN_cost, addN_val, cost_pure, add_zero]
    have := hp i (by omega)
    rw [Nat.succ_mul]
    nlinarith

theorem findC_cost_le {p : ℕ → Cnt Bool} {C : ℕ} :
    ∀ i k, i + k < 2 ^ Z → (∀ g < i + k, (p g).cost ≤ C * cB Z) →
      (findC p i k).cost ≤ k * ((C + 1) * cB Z)
  | _, 0, _, _ => by simp [findC]
  | i, k + 1, h, hp => by
    have c1 := cN_le_cB (show i < 2 ^ Z by omega) (show (1 : ℕ) < 2 ^ Z by omega)
    have ih := findC_cost_le (p := p) (C := C) (i + 1) k (by omega) (fun g hg => hp g (by omega))
    have := hp i (by omega)
    simp only [findC, cost_bind]
    split_ifs
    · simp only [cost_pure, add_zero]; rw [Nat.succ_mul]; nlinarith
    · simp only [cost_bind, addN_cost, addN_val]; rw [Nat.succ_mul]; nlinarith

theorem tdivC_cost_le {f g : ℕ} (hf : f < 2 ^ Z) (hg : g < 2 ^ Z) (hZ : 2 ≤ Z) :
    (tdivC f g).cost ≤ ((Z + 3) * (4 * Z + 6) + 2) * cB Z := by
  have h2 : (2 : ℕ) < 2 ^ Z := by
    calc (2 : ℕ) < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  have c1 := cN_le_cB hg h2
  by_cases hg2 : g < 2
  · simp only [tdivC, cost_bind, ltN_cost, ltN_val, hg2, decide_true, ↓reduceIte, cost_pure, add_zero]
    have := mul_cB_le (Z := Z) (show 1 ≤ (Z + 3) * (4 * Z + 6) + 2 by nlinarith)
    omega
  · have c2 := pmodC_cost_le (a := f) (f := g) (by omega) hg hf hZ
    have hr : pmod f g < 2 ^ Z := by
      have hs := pmodAux_size (show g ≠ 0 by omega) f.size f le_rfl
      have hgs : g.size ≤ Z := Nat.size_le.2 hg
      show pmodAux g f.size f < 2 ^ Z
      exact lt_two_pow_of_size_le (by omega)
    have c3 := cN_le_cB hr (show (0 : ℕ) < 2 ^ Z by positivity)
    simp only [tdivC, cost_bind, ltN_cost, ltN_val, hg2, decide_false, Bool.false_eq_true, ↓reduceIte,
      eqN_cost, pmodC_val, cost_pure, add_zero]
    nlinarith

theorem irrTestC_cost_le {f : ℕ} (hf : f < 2 ^ Z) (hZ : 2 ≤ Z) (he : (f.size - 1) / 2 + 2 ≤ Z) :
    (irrTestC f).cost ≤
      (4 * Z + 4 + 2 ^ ((f.size - 1) / 2 + 1) * ((Z + 3) * (4 * Z + 6) + 3)) * cB Z := by
  have hsf : f.size ≤ Z := Nat.size_le.2 hf
  have hZp : Z < 2 ^ Z := Nat.lt_two_pow_self
  set e := (f.size - 1) / 2 + 1 with he'
  have hB : 2 ^ e < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have c0 := sizeC_cost_le hZ hf
  have c1 := cN_le_cB (show f.size < 2 ^ Z by omega) (show (1 : ℕ) < 2 ^ Z by omega)
  have c2 := cN_le_cB (show f.size - 1 < 2 ^ Z by omega) (show (2 : ℕ) < 2 ^ Z by
    calc (2 : ℕ) < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ)
  have c3 := cN_le_cB (show (f.size - 1) / 2 < 2 ^ Z by omega) (show (1 : ℕ) < 2 ^ Z by omega)
  have c4 := pw2C_cost_le e
  have c4' : e * cB (e + 1) ≤ Z * cB Z := Nat.mul_le_mul (by omega) (cB_mono (by omega))
  have c5 := allC_cost_le (p := tdivC f) (C := (Z + 3) * (4 * Z + 6) + 2) 0 (2 ^ e) (by omega)
    (fun g hg => tdivC_cost_le hf (by omega) hZ)
  simp only [irrTestC, cost_bind, sizeC_val, subN_cost, subN_val, divN_cost, divN_val, addN_cost,
    addN_val, pw2C_val]
  rw [← he'] at *
  have e1 : (4 * Z + 4 + 2 ^ e * ((Z + 3) * (4 * Z + 6) + 3)) * cB Z =
      (3 * Z + 1) * cB Z + cB Z + cB Z + cB Z + Z * cB Z + 2 ^ e * ((Z + 3) * (4 * Z + 6) + 2 + 1) * cB Z := by
    ring
  rw [e1]
  have e2 : 2 ^ e * (((Z + 3) * (4 * Z + 6) + 2 + 1) * cB Z) =
      2 ^ e * ((Z + 3) * (4 * Z + 6) + 2 + 1) * cB Z := by ring
  omega

/-- **The cost of the search of the modulus**: at most `(5 · 4^{d+1} (Z + 3)² + Z + 1) cB Z`. -/
theorem findIrrC_cost_le {d : ℕ} (hZ : 2 * d + 8 ≤ Z) :
    (findIrrC d).cost ≤ (5 * 4 ^ (d + 1) * (Z + 3) ^ 2 + Z + 1) * cB Z := by
  have hZ2 : 2 ≤ Z := by omega
  have hP : 2 ^ d + 2 ^ d < 2 ^ Z := by
    have : 2 ^ (d + 1) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this; omega
  -- the cost of one test
  have htest : ∀ t < 0 + 2 ^ d, (do let x ← addN (2 ^ d) t; irrTestC x : Cnt Bool).cost ≤
      (4 * Z + 5 + 2 ^ (d / 2 + 1) * ((Z + 3) * (4 * Z + 6) + 3)) * cB Z := by
    intro t ht
    have hft : 2 ^ d + t < 2 ^ Z := by omega
    have hs : (2 ^ d + t).size = d + 1 := GF2.size_two_pow_add (by omega)
    have c1 := cN_le_cB (show 2 ^ d < 2 ^ Z by omega) (show t < 2 ^ Z by omega)
    have c2 := irrTestC_cost_le hft hZ2 (by rw [hs]; omega)
    rw [hs, show d + 1 - 1 = d by omega] at c2
    simp only [cost_bind, addN_cost, addN_val]
    nlinarith
  have c0 := pw2C_cost_le d
  have c0' : d * cB (d + 1) ≤ Z * cB Z := Nat.mul_le_mul (by omega) (cB_mono (by omega))
  have hd0 : 0 < 2 ^ d := by positivity
  have c1 := findC_cost_le (p := fun t => do let x ← addN (2 ^ d) t; irrTestC x) 0 (2 ^ d) (by omega) htest
  have hpow : 2 ^ d * 2 ^ (d / 2 + 1) ≤ 2 * 4 ^ d := by
    rw [← pow_add, show (4 : ℕ) ^ d = 2 ^ (2 * d) by rw [pow_mul]; norm_num, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow' : 2 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by norm_num) d
  have hq : (Z + 3) * (4 * Z + 6) + 3 + (4 * Z + 6) ≤ 5 * (Z + 3) ^ 2 := by nlinarith
  have hmain : 2 ^ d * ((4 * Z + 5 + 2 ^ (d / 2 + 1) * ((Z + 3) * (4 * Z + 6) + 3)) + 1) ≤
      5 * 4 ^ (d + 1) * (Z + 3) ^ 2 := by
    have h1 := Nat.mul_le_mul_right ((Z + 3) * (4 * Z + 6) + 3) hpow
    have h2 := Nat.mul_le_mul_right (4 * Z + 6) hpow'
    have e1 : 2 ^ d * ((4 * Z + 5 + 2 ^ (d / 2 + 1) * ((Z + 3) * (4 * Z + 6) + 3)) + 1) =
        2 ^ d * (4 * Z + 6) + 2 ^ d * 2 ^ (d / 2 + 1) * ((Z + 3) * (4 * Z + 6) + 3) := by ring
    have e2 : 5 * 4 ^ (d + 1) * (Z + 3) ^ 2 = 4 * (4 ^ d * (5 * (Z + 3) ^ 2)) := by ring
    have h3 := Nat.mul_le_mul_left (4 ^ d) hq
    rw [e1, e2]
    nlinarith
  have hm := mul_cB_le (Z := Z) hmain
  simp only [findIrrC, cost_bind, pw2C_val]
  rw [findC_val]
  split
  · rename_i t ht
    have ht' : t < 2 ^ d := by
      have := List.mem_of_find?_eq_some ht
      simpa using this
    have c2 := cN_le_cB (show 2 ^ d < 2 ^ Z by omega) (show t < 2 ^ Z by omega)
    simp only [addN_cost]
    rw [← Nat.mul_assoc] at c1
    nlinarith
  · simp only [cost_pure, add_zero]
    rw [← Nat.mul_assoc] at c1
    nlinarith

end Cost

end FieldC

end GenS

end Refined

end LinearQuerySynthesis
