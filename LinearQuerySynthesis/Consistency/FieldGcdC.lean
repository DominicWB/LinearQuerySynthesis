/-
The counted definitions `pgcdAuxC`, `pgcdC`, `sqStepC`, `gcdLoopC`, `gcdTestC`, `findIrrGC` and the
three target statements are those of `Consistency.FieldGcd`, unchanged. The cost proof follows
`Refined/GenParA.lean` (`pmodC_cost_le`, `pmulL_cost_le`, `findC_cost_le`, `findIrrC_cost_le`).
-/
import LinearQuerySynthesis.Consistency.FieldGcd
import LinearQuerySynthesis.Refined.GenParA

/-! # Appendix H.5: the counted gcd search -/

namespace LinearQuerySynthesis

namespace Refined

namespace GenS

namespace FieldC

open Exec Gen GF2

/-!  ### The counted gcd test and its cost -/

/-- Euclid's algorithm, counted. -/
def pgcdAuxC : ℕ → ℕ → ℕ → Cnt ℕ
  | 0, a, _ => pure a
  | fuel + 1, a, b => do
    let z ← eqN b 0
    if z then pure a else do
      let r ← pmodC a b
      pgcdAuxC fuel b r

/-- **The gcd of two bit vectors** `GF2.pgcd a b`, counted. -/
def pgcdC (a b : ℕ) : Cnt ℕ := do
  let bs ← sizeC b
  let fu ← addN bs 1
  pgcdAuxC fu a b

/-- One squaring modulo `f`, counted. -/
def sqStepC (f x : ℕ) : Cnt ℕ := do
  let xs ← sizeC x
  let pr ← pmulL xs x x
  pmodC pr f

/-- The loop of the gcd test, counted. -/
def gcdLoopC (f : ℕ) : ℕ → Cnt (ℕ × Bool)
  | 0 => do
    let x ← pmodC 2 f
    pure (x, true)
  | i + 1 => do
    let st ← gcdLoopC f i
    let x ← sqStepC f st.1
    let y ← xorN x 2
    let g ← pgcdC f y
    let o ← eqN g 1
    pure (x, st.2 && o)

/-- **The gcd irreducibility test** `GF2.gcdTest f`, counted. -/
def gcdTestC (f : ℕ) : Cnt Bool := do
  let fs ← sizeC f
  let d ← subN fs 1
  let h ← divN d 2
  let st ← gcdLoopC f h
  pure st.2

/-- **The modulus by the gcd test**, counted (the shape of `findIrrC`). -/
def findIrrGC (d : ℕ) : Cnt ℕ := do
  let P ← pw2C d
  let o ← findC (fun t => do
    let x ← addN P t
    gcdTestC x) 0 P
  match o with
  | some t => addN P t
  | none => pure P

/-! ### Values -/

theorem pgcdAuxC_val : ∀ fuel a b, (pgcdAuxC fuel a b).val = pgcdAux fuel a b
  | 0, _, _ => rfl
  | fuel + 1, a, b => by
    by_cases hb : b = 0
    · subst hb
      simp [pgcdAuxC, pgcdAux]
    · simp only [pgcdAuxC, pgcdAux, val_bind, eqN_val, hb, decide_false, Bool.false_eq_true,
        ↓reduceIte, pmodC_val]
      exact pgcdAuxC_val fuel b (pmod a b)

theorem pgcdC_val (a b : ℕ) : (pgcdC a b).val = pgcd a b := by
  simp only [pgcdC, val_bind, sizeC_val, addN_val, pgcdAuxC_val, pgcd]

theorem sqStepC_val (f x : ℕ) : (sqStepC f x).val = sqStep f x := by
  simp only [sqStepC, val_bind, sizeC_val, pmulL_val _ _ _ le_rfl, pmodC_val, sqStep]

theorem gcdLoopC_val (f : ℕ) : ∀ i, (gcdLoopC f i).val = gcdLoop f i
  | 0 => by simp only [gcdLoopC, val_bind, pmodC_val, val_pure, gcdLoop]
  | i + 1 => by
    simp only [gcdLoopC, val_bind, val_pure, gcdLoopC_val f i, sqStepC_val, xorN_val, pgcdC_val,
      eqN_val, gcdLoop]

theorem gcdTestC_val (f : ℕ) : (gcdTestC f).val = gcdTest f := by
  simp only [gcdTestC, val_bind, sizeC_val, subN_val, divN_val, gcdLoopC_val, val_pure, gcdTest]

/-- The counted search returns the first bit vector passing the gcd test. -/
theorem findIrrGC_val_findIrrG (d : ℕ) : (findIrrGC d).val = findIrrG d := by
  simp only [findIrrGC, val_bind, pw2C_val, findC_val, addN_val, gcdTestC_val,
    ← List.range_eq_range', findIrrG]
  cases (List.range (2 ^ d)).find? (fun t => gcdTest (2 ^ d + t)) <;> rfl

/-- The counted search returns the modulus `GF2.findIrr d` of the package. -/
theorem findIrrGC_val (d : ℕ) : (findIrrGC d).val = findIrr d := by
  rw [findIrrGC_val_findIrrG, findIrrG_eq]

/-! ### Costs -/

section Cost

variable {Z : ℕ}

theorem pmod_lt_two_pow_of_lt {a b : ℕ} (hb : b ≠ 0) (hbZ : b < 2 ^ Z) : pmod a b < 2 ^ Z := by
  have h1 := (pmod_spec hb a).1
  have h2 : b.size ≤ Z := Nat.size_le.2 hbZ
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- Every number Euclid's algorithm meets stays below `2^Z`. -/
theorem pgcdAux_lt : ∀ fuel a b, a < 2 ^ Z → b < 2 ^ Z → pgcdAux fuel a b < 2 ^ Z
  | 0, _, _, ha, _ => ha
  | fuel + 1, a, b, ha, hb => by
    by_cases hb0 : b = 0
    · subst hb0
      simpa [pgcdAux] using ha
    · simp only [pgcdAux, hb0, ↓reduceIte]
      exact pgcdAux_lt fuel b (pmod a b) hb (pmod_lt_two_pow_of_lt hb0 hb)

theorem pgcdAuxC_cost_le (hZ : 2 ≤ Z) : ∀ fuel a b, a < 2 ^ Z → b < 2 ^ Z →
    (pgcdAuxC fuel a b).cost ≤ fuel * (((Z + 3) * (4 * Z + 6) + 1) * cB Z)
  | 0, _, _, _, _ => by simp [pgcdAuxC]
  | fuel + 1, a, b, ha, hb => by
    have c1 := cN_le_cB hb (show (0 : ℕ) < 2 ^ Z by positivity)
    by_cases hb0 : b = 0
    · have hA : cB Z ≤ (fuel + 1) * (((Z + 3) * (4 * Z + 6) + 1) * cB Z) :=
        calc cB Z = 1 * (1 * cB Z) := by ring
          _ ≤ (fuel + 1) * (((Z + 3) * (4 * Z + 6) + 1) * cB Z) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
      subst hb0
      simp only [pgcdAuxC, cost_bind, eqN_cost, eqN_val, decide_true, ↓reduceIte, cost_pure,
        add_zero]
      exact c1.trans hA
    · have c2 := pmodC_cost_le (a := a) (f := b) hb0 hb ha hZ
      have ih := pgcdAuxC_cost_le hZ fuel b (pmod a b) hb (pmod_lt_two_pow_of_lt hb0 hb)
      simp only [pgcdAuxC, cost_bind, eqN_cost, eqN_val, hb0, decide_false, Bool.false_eq_true,
        ↓reduceIte, pmodC_val]
      rw [Nat.succ_mul]
      nlinarith

theorem pgcdC_cost_le (hZ : 2 ≤ Z) {a b : ℕ} (ha : a < 2 ^ Z) (hb : b < 2 ^ Z) :
    (pgcdC a b).cost ≤
      (3 * Z + 2) * cB Z + (b.size + 1) * (((Z + 3) * (4 * Z + 6) + 1) * cB Z) := by
  have c1 := sizeC_cost_le hZ hb
  have hbs : b.size ≤ Z := Nat.size_le.2 hb
  have hZp : Z < 2 ^ Z := Nat.lt_two_pow_self
  have c2 := cN_le_cB (show b.size < 2 ^ Z by omega)
    (show (1 : ℕ) < 2 ^ Z from Nat.one_lt_two_pow (by omega))
  have c3 := pgcdAuxC_cost_le hZ (b.size + 1) a b ha hb
  simp only [pgcdC, cost_bind, sizeC_val, addN_cost, addN_val]
  nlinarith

theorem sqStepC_cost_le {f x : ℕ} (hf : f ≠ 0) (hx : x < 2 ^ (f.size - 1))
    (hZ : 2 * f.size + 2 ≤ Z) :
    (sqStepC f x).cost ≤
      (3 * Z + 1) * cB Z + (Z + 1) * (6 * cB Z) + (Z + 3) * ((4 * Z + 6) * cB Z) := by
  have hZ2 : 2 ≤ Z := by omega
  have hsx : x.size ≤ f.size - 1 := Nat.size_le.2 hx
  have hfZ : f < 2 ^ Z :=
    lt_of_lt_of_le (Nat.lt_size_self f) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hxZ : x < 2 ^ Z := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpr : pmul x x < 2 ^ Z :=
    lt_of_lt_of_le (pmul_lt x x) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have c1 := sizeC_cost_le hZ2 hxZ
  have c2 := pmulL_cost_le (Z := Z) x.size x x le_rfl (by omega)
  have c3 := pmodC_cost_le (a := pmul x x) hf hfZ hpr hZ2
  have h2 : (x.size + 1) * (6 * cB Z) ≤ (Z + 1) * (6 * cB Z) := Nat.mul_le_mul_right _ (by omega)
  simp only [sqStepC, cost_bind, sizeC_val, pmulL_val _ _ _ le_rfl]
  nlinarith

theorem gcdLoop_fst_lt {f : ℕ} (hf : f ≠ 0) : ∀ i, (gcdLoop f i).1 < 2 ^ (f.size - 1)
  | 0 => by
    simp only [gcdLoop]
    exact (pmod_spec hf 2).1
  | i + 1 => by
    simp only [gcdLoop, sqStep]
    exact (pmod_spec hf _).1

/-- One round of the loop: a squaring, an exclusive or, a gcd and a test. -/
theorem gcdStep_cost_le {f x : ℕ} (hf : f ≠ 0) (hx : x < 2 ^ (f.size - 1))
    (hZ : 2 * f.size + 6 ≤ Z) :
    (sqStepC f x).cost + cN (sqStep f x) 2 + (pgcdC f (sqStep f x ^^^ 2)).cost +
        cN (pgcd f (sqStep f x ^^^ 2)) 1 ≤
      (12 * Z + 11 + (Z + 3) * (4 * Z + 6) + (f.size + 2) * ((Z + 3) * (4 * Z + 6) + 1)) *
        cB Z := by
  have hZ2 : 2 ≤ Z := by omega
  have hfs : 0 < f.size := Nat.pos_of_ne_zero (fun h => hf (Nat.size_eq_zero.1 h))
  have hfZ : f < 2 ^ Z :=
    lt_of_lt_of_le (Nat.lt_size_self f) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2Z : (2 : ℕ) < 2 ^ Z :=
    lt_of_lt_of_le (by norm_num : (2 : ℕ) < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hZ2)
  have c1 := sqStepC_cost_le (Z := Z) hf hx (by omega)
  have hx' : sqStep f x < 2 ^ (f.size - 1) := (pmod_spec hf (pmul x x)).1
  have hx'Z : sqStep f x < 2 ^ Z :=
    lt_of_lt_of_le hx' (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hy : sqStep f x ^^^ 2 < 2 ^ (f.size + 1) := Nat.xor_lt_two_pow
    (lt_of_lt_of_le hx' (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (lt_of_lt_of_le (by norm_num : (2 : ℕ) < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hys : (sqStep f x ^^^ 2).size ≤ f.size + 1 := Nat.size_le.2 hy
  have hyZ : sqStep f x ^^^ 2 < 2 ^ Z :=
    lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega))
  have c2 := cN_le_cB hx'Z h2Z
  have c3 := pgcdC_cost_le hZ2 hfZ hyZ
  have c3' : ((sqStep f x ^^^ 2).size + 1) * (((Z + 3) * (4 * Z + 6) + 1) * cB Z) ≤
      (f.size + 2) * (((Z + 3) * (4 * Z + 6) + 1) * cB Z) := Nat.mul_le_mul_right _ (by omega)
  have hg : pgcd f (sqStep f x ^^^ 2) < 2 ^ Z := pgcdAux_lt _ _ _ hfZ hyZ
  have c4 := cN_le_cB hg (Nat.one_lt_two_pow (by omega) : (1 : ℕ) < 2 ^ Z)
  nlinarith

theorem gcdLoopC_cost_le {f : ℕ} (hf : f ≠ 0) (hZ : 2 * f.size + 6 ≤ Z) : ∀ i,
    (gcdLoopC f i).cost ≤ (Z + 3) * ((4 * Z + 6) * cB Z) +
      i * ((12 * Z + 11 + (Z + 3) * (4 * Z + 6) + (f.size + 2) * ((Z + 3) * (4 * Z + 6) + 1)) *
        cB Z)
  | 0 => by
    have hZ2 : 2 ≤ Z := by omega
    have hfZ : f < 2 ^ Z :=
      lt_of_lt_of_le (Nat.lt_size_self f) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2Z : (2 : ℕ) < 2 ^ Z :=
      lt_of_lt_of_le (by norm_num : (2 : ℕ) < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hZ2)
    have c := pmodC_cost_le (a := 2) hf hfZ h2Z hZ2
    simp only [gcdLoopC, cost_bind, cost_pure, add_zero, zero_mul]
    exact c
  | i + 1 => by
    have ih := gcdLoopC_cost_le hf hZ i
    have c := gcdStep_cost_le (Z := Z) hf (gcdLoop_fst_lt hf i) hZ
    simp only [gcdLoopC, cost_bind, cost_pure, add_zero, gcdLoopC_val, sqStepC_val, xorN_cost,
      xorN_val, pgcdC_val, eqN_cost]
    nlinarith

/-- The polynomial inequality behind `gcdTestC_cost_le`. -/
theorem gcdTest_budget {s h : ℕ} (hhs : 2 * h + 1 ≤ s) (hsZ : 2 * s + 6 ≤ Z) :
    3 * Z + 3 + (Z + 3) * (4 * Z + 6) +
        h * (12 * Z + 11 + (Z + 3) * (4 * Z + 6) + (s + 2) * ((Z + 3) * (4 * Z + 6) + 1)) ≤
      (Z + 3) ^ 4 := by
  have hW : (Z + 3) * (4 * Z + 6) + 1 ≤ 4 * (Z + 3) ^ 2 := by nlinarith
  have hA : 2 * (s + 3) ≤ Z := by omega
  have h4 : 4 * h ≤ Z := by omega
  have hS : 2 * (12 * Z + 11 + (Z + 3) * (4 * Z + 6) + (s + 2) * ((Z + 3) * (4 * Z + 6) + 1)) ≤
      24 * Z + 22 + Z * (4 * (Z + 3) ^ 2) := by
    have := Nat.mul_le_mul hA hW
    nlinarith
  have hhS : 4 * h * (2 * (12 * Z + 11 + (Z + 3) * (4 * Z + 6) +
      (s + 2) * ((Z + 3) * (4 * Z + 6) + 1))) ≤ Z * (24 * Z + 22 + Z * (4 * (Z + 3) ^ 2)) :=
    Nat.mul_le_mul h4 hS
  have hP : 24 * Z + 24 + 8 * ((Z + 3) * (4 * Z + 6)) + Z * (24 * Z + 22 + Z * (4 * (Z + 3) ^ 2)) ≤
      8 * (Z + 3) ^ 4 := by
    nlinarith [Nat.zero_le (Z ^ 4), Nat.zero_le (Z ^ 3), Nat.zero_le (Z ^ 2), Nat.zero_le Z]
  nlinarith

theorem gcdTestC_cost_le {f : ℕ} (hf : f ≠ 0) (hZ : 2 * f.size + 6 ≤ Z) :
    (gcdTestC f).cost ≤ (Z + 3) ^ 4 * cB Z := by
  have hZ2 : 2 ≤ Z := by omega
  have hfs : 0 < f.size := Nat.pos_of_ne_zero (fun h => hf (Nat.size_eq_zero.1 h))
  have hfZ : f < 2 ^ Z :=
    lt_of_lt_of_le (Nat.lt_size_self f) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hZp : Z < 2 ^ Z := Nat.lt_two_pow_self
  have h2Z : (2 : ℕ) < 2 ^ Z :=
    lt_of_lt_of_le (by norm_num : (2 : ℕ) < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hZ2)
  have c0 := sizeC_cost_le hZ2 hfZ
  have c1 := cN_le_cB (show f.size < 2 ^ Z by omega)
    (show (1 : ℕ) < 2 ^ Z from Nat.one_lt_two_pow (by omega))
  have c2 := cN_le_cB (show f.size - 1 < 2 ^ Z by omega) h2Z
  have c3 := gcdLoopC_cost_le hf hZ ((f.size - 1) / 2)
  have key := Nat.mul_le_mul_right (cB Z)
    (gcdTest_budget (Z := Z) (s := f.size) (h := (f.size - 1) / 2) (by omega) hZ)
  simp only [gcdTestC, cost_bind, sizeC_val, subN_cost, subN_val, divN_cost, divN_val, cost_pure,
    add_zero]
  nlinarith

/-- **Appendix H.5, “Decoding at the requested depth”: "Each gcd uses at most `m + 1` divisions of polynomials of degree at most `m`, so
`O(2^m (m+1)^4) = O(N(n+1)^4)` bit operations suffice."**  In the model of `Gen.Basic` (each
operation on words below `2^Z` is charged `c_B(Z)`), with `Z ≥ 2d + 8` as in `findIrrC_cost_le`:
at most `2·2^d (Z+3)^4 + Z + 1` charged operations, against `5·4^{d+1}(Z+3)^2 + Z + 1` for trial
division. -/
theorem findIrrGC_cost_le {d Z : ℕ} (hZ : 2 * d + 8 ≤ Z) :
    (findIrrGC d).cost ≤ (2 * 2 ^ d * (Z + 3) ^ 4 + Z + 1) * cB Z := by
  have hZ2 : 2 ≤ Z := by omega
  have hP : 2 ^ d + 2 ^ d < 2 ^ Z := by
    have : 2 ^ (d + 1) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this; omega
  -- the cost of one candidate
  have htest : ∀ t < 0 + 2 ^ d, (do let x ← addN (2 ^ d) t; gcdTestC x : Cnt Bool).cost ≤
      ((Z + 3) ^ 4 + 1) * cB Z := by
    intro t ht
    have hs : (2 ^ d + t).size = d + 1 := GF2.size_two_pow_add (by omega)
    have c1 := cN_le_cB (show 2 ^ d < 2 ^ Z by omega) (show t < 2 ^ Z by omega)
    have c2 := gcdTestC_cost_le (Z := Z) (f := 2 ^ d + t) (by positivity) (by rw [hs]; omega)
    simp only [cost_bind, addN_cost, addN_val]
    nlinarith
  have c0 := pw2C_cost_le d
  have c0' : d * cB (d + 1) ≤ Z * cB Z := Nat.mul_le_mul (by omega) (cB_mono (by omega))
  have hd0 : 0 < 2 ^ d := by positivity
  have c1 := findC_cost_le (p := fun t => do let x ← addN (2 ^ d) t; gcdTestC x) 0 (2 ^ d)
    (by omega) htest
  have h81 : 2 ≤ (Z + 3) ^ 4 := by
    have := Nat.pow_le_pow_left (show 3 ≤ Z + 3 by omega) 4
    norm_num at this
    omega
  have hm : 2 ^ d * ((Z + 3) ^ 4 + 1 + 1) ≤ 2 * 2 ^ d * (Z + 3) ^ 4 := by
    have := Nat.mul_le_mul_left (2 ^ d) h81
    nlinarith
  have hm' := Nat.mul_le_mul_right (cB Z) hm
  simp only [findIrrGC, cost_bind, pw2C_val]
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
