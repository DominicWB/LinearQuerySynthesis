/-
The counted test `gcdTestC` (imported unchanged from `Consistency.FieldGcdC`) recomputes the bit length by
halving at every reduction step (`pmodC`), so one division costs `O(Z²)` charged operations and the
search `O(N(n+1)^6)`. Here both the reduction of the squaring (`redD`) and Euclid's algorithm
(`egcdD`) carry the power of two of the current top position and spend at most five, respectively
ten, charged operations per degree position: `O(m)` per squaring and per gcd, `O(m²)` per
candidate, `O(2^m m²)` charged operations in all, each charged `c_B(Z) = O(m²)`.

* `egcdD_val`: the counted Euclid computes `GF2.pgcd` exactly (both have the same common divisors,
 and over `𝔽₂` a gcd is unique).
* `redD_sq`: the counted reduction of the square computes `GF2.sqStep`.
* `gcdTestD_val`, `findIrrGD_val`: the new test and search compute `GF2.gcdTest` and `GF2.findIrr`;
 `gcdTestD_val_eq`, `findIrrGD_val_eq`: the same values as `gcdTestC`, `findIrrGC`.
* `findIrrGD_cost_le`: at most `(9·2^d (Z+3)² + Z + 1)·c_B(Z)` at `Z ≥ 2d + 8`, the shape of
 `findIrrC_cost_le` with `4^{d+1}` replaced by `2^d`; corollaries give the bounds of
 `findIrrC_cost_le` and of `findIrrGC_cost_le` for the new search.
-/
import LinearQuerySynthesis.Consistency.FieldGcdC

/-! # Appendix H.5, Eq. (H.33): the counted gcd search with degree tracking, O(N(n+1)^4) -/

namespace LinearQuerySynthesis

namespace Refined

namespace GenS

namespace FieldC

open Exec Gen GF2 Polynomial

/-! ### Uniqueness of the remainder and of the gcd -/

/-- The remainder modulo `f` is the only bit vector below `2^{deg f}` in the class of `a`. -/
theorem pmod_unique {f a r : ℕ} (hf : f ≠ 0) (hr : r < 2 ^ (f.size - 1))
    (hd : toPoly f ∣ toPoly a + toPoly r) : r = pmod a f := by
  obtain ⟨hlt, hdvd⟩ := pmod_spec hf a
  have h1 : toPoly f ∣ toPoly (r ^^^ pmod a f) := by
    rw [toPoly_xor, show toPoly r + toPoly (pmod a f) =
      (toPoly a + toPoly r) + (toPoly a + toPoly (pmod a f)) by
        rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]]
    exact dvd_add hd hdvd
  have h2 : toPoly (r ^^^ pmod a f) = 0 := by
    by_contra hne
    have hdeg : (toPoly (r ^^^ pmod a f)).degree < (toPoly f).degree := by
      rw [degree_eq_natDegree (toPoly_ne_zero hf), natDegree_toPoly hf]
      exact degree_toPoly_lt (Nat.xor_lt_two_pow hr hlt)
    exact hne (eq_zero_of_dvd_of_degree_lt h1 hdeg)
  rw [toPoly_xor, CharTwo.add_eq_zero] at h2
  exact toPoly_injective h2

/-- `g` has exactly the common divisors of `a` and `b` (as polynomials over `𝔽₂`). -/
def ComDiv (a b g : ℕ) : Prop := ∀ p : (ZMod 2)[X], p ∣ toPoly g ↔ p ∣ toPoly a ∧ p ∣ toPoly b

/-- Over `𝔽₂` the bit vector with the common divisors of `a` and `b` is unique (every nonzero
polynomial is monic). -/
theorem ComDiv.unique {a b g g' : ℕ} (h : ComDiv a b g) (h' : ComDiv a b g') : g = g' := by
  have h1 : toPoly g ∣ toPoly g' := (h' _).2 ((h _).1 dvd_rfl)
  have h2 : toPoly g' ∣ toPoly g := (h _).2 ((h' _).1 dvd_rfl)
  by_cases hg : g = 0
  · subst hg
    rw [toPoly_zero, zero_dvd_iff] at h1
    exact toPoly_injective (by rw [toPoly_zero, h1])
  · have hg' : g' ≠ 0 := by
      rintro rfl
      rw [toPoly_zero, zero_dvd_iff] at h2
      exact toPoly_ne_zero hg h2
    exact toPoly_injective (eq_of_monic_of_associated (monic_toPoly hg) (monic_toPoly hg')
      (associated_of_dvd_dvd h1 h2))

theorem toPoly_mul_two_pow (b k : ℕ) : toPoly (b * 2 ^ k) = X ^ k * toPoly b := by
  rw [← Nat.shiftLeft_eq, toPoly_shiftLeft]

theorem ComDiv.of_xor_left {a b g k : ℕ} (h : ComDiv (a ^^^ b * 2 ^ k) b g) : ComDiv a b g := by
  intro p
  rw [h p, toPoly_xor, toPoly_mul_two_pow]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(dvd_add_left (dvd_mul_of_dvd_right h2 _)).1 h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨dvd_add h1 (dvd_mul_of_dvd_right h2 _), h2⟩

theorem ComDiv.of_xor_right {a b g k : ℕ} (h : ComDiv a (b ^^^ a * 2 ^ k) g) : ComDiv a b g := by
  intro p
  rw [h p, toPoly_xor, toPoly_mul_two_pow]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (dvd_add_left (dvd_mul_of_dvd_right h1 _)).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, dvd_add h2 (dvd_mul_of_dvd_right h1 _)⟩

theorem ComDiv.zero_left (b : ℕ) : ComDiv 0 b b := fun p => by simp

theorem ComDiv.zero_right (a : ℕ) : ComDiv a 0 a := fun p => by simp

/-- Euclid's algorithm `GF2.pgcdAux` keeps the common divisors. -/
theorem pgcdAux_comDiv : ∀ fuel a b, b.size + 1 ≤ fuel → ComDiv a b (pgcdAux fuel a b)
  | 0, a, b, h => by omega
  | fuel + 1, a, b, h => by
    by_cases hb : b = 0
    · subst hb
      simp only [pgcdAux, ↓reduceIte]
      exact ComDiv.zero_right a
    · have hs := pmod_size_lt (a := a) hb
      simp only [pgcdAux, hb, ↓reduceIte]
      have ih := pgcdAux_comDiv fuel b (pmod a b) (by omega)
      obtain ⟨q, hq⟩ := (pmod_spec hb a).2
      intro p
      rw [ih p]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        have h3 : p ∣ toPoly a + toPoly (pmod a b) := by
          rw [hq]; exact dvd_mul_of_dvd_left h1 q
        exact (dvd_add_left h2).1 h3
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        have h3 : p ∣ toPoly a + toPoly (pmod a b) := by
          rw [hq]; exact dvd_mul_of_dvd_left h2 q
        exact (dvd_add_right h1).1 h3

/-- **`GF2.pgcd a b` has exactly the common divisors of `a` and `b`.** -/
theorem pgcd_comDiv (a b : ℕ) : ComDiv a b (pgcd a b) := pgcdAux_comDiv _ a b le_rfl

/-- Clearing a top bit: if the top bits of `a` and `b` sit at `k` and `j ≤ k`, the copy of `b`
shifted under the top of `a` clears it (a step of the schoolbook division). -/
theorem xor_shift_lt {a b j k : ℕ} (hjk : j ≤ k) (ha1 : 2 ^ k ≤ a) (ha2 : a < 2 ^ (k + 1))
    (hb1 : 2 ^ j ≤ b) (hb2 : b < 2 ^ (j + 1)) : a ^^^ b * 2 ^ (k - j) < 2 ^ k := by
  have hsa : a.size = k + 1 := le_antisymm (Nat.size_le.2 ha2) (Nat.lt_size.2 ha1)
  have hsb : b.size = j + 1 := le_antisymm (Nat.size_le.2 hb2) (Nat.lt_size.2 hb1)
  have hb0 : b ≠ 0 := by have := Nat.one_le_two_pow (n := j); omega
  have h := size_pmodStep hb0 (by omega : b.size ≤ a.size)
  rw [pmodStep, Nat.shiftLeft_eq, hsa, hsb, Nat.add_sub_add_right] at h
  exact Nat.size_le.1 (by omega)

theorem dvd_chain {p a b c : (ZMod 2)[X]} (h1 : p ∣ a + b) (h2 : p ∣ b + c) : p ∣ a + c := by
  have := dvd_add h1 h2
  rwa [add_assoc, ← add_assoc b, CharTwo.add_self_eq_zero, zero_add] at this

/-! ### The reduction modulo `f`, one position per step -/

/-- **The schoolbook reduction modulo `f`, tracking the degree.**  `T = 2^j` bounds the current
remainder and `S = 2^{j - size f}` is the shift of `f` under position `j - 1`; each position costs at
most five operations (two halvings, a comparison, a product and an exclusive or). -/
def redD (f : ℕ) : ℕ → ℕ → ℕ → ℕ → Cnt ℕ
  | 0, a, _, _ => pure a
  | n + 1, a, T, S => do
    let T' ← divN T 2
    let S' ← divN S 2
    let t ← ltN a T'
    if t then redD f n a T' S' else do
      let sh ← mulN f S
      let a' ← xorN a sh
      redD f n a' T' S'

/-- One step of `redD`. -/
def redStepD (f a T S : ℕ) : ℕ := if a < T / 2 then a else a ^^^ f * S

theorem redD_succ_val (f n a T S : ℕ) :
    (redD f (n + 1) a T S).val = (redD f n (redStepD f a T S) (T / 2) (S / 2)).val := by
  unfold redStepD
  by_cases h : a < T / 2
  · simp only [redD, val_bind, divN_val, ltN_val, h, decide_true, ↓reduceIte]
  · simp only [redD, val_bind, divN_val, ltN_val, h, decide_false, Bool.false_eq_true, ↓reduceIte,
      mulN_val, xorN_val]

theorem redD_succ_cost (f n a T S : ℕ) :
    (redD f (n + 1) a T S).cost = cN T 2 + cN S 2 + cN a (T / 2) +
      (if a < T / 2 then 0 else cN f S + cN a (f * S)) +
      (redD f n (redStepD f a T S) (T / 2) (S / 2)).cost := by
  unfold redStepD
  by_cases h : a < T / 2
  · simp only [redD, cost_bind, divN_cost, divN_val, ltN_cost, ltN_val, h, decide_true, ↓reduceIte]
    omega
  · simp only [redD, cost_bind, divN_cost, divN_val, ltN_cost, ltN_val, h, decide_false,
      Bool.false_eq_true, ↓reduceIte, mulN_cost, mulN_val, xorN_cost, xorN_val]
    omega

theorem redStepD_spec {f a n : ℕ} (hf : f ≠ 0) (ha : a < 2 ^ (n + f.size)) :
    redStepD f a (2 ^ (n + f.size)) (2 ^ n) < 2 ^ (n + f.size - 1) ∧
      toPoly f ∣ toPoly a + toPoly (redStepD f a (2 ^ (n + f.size)) (2 ^ n)) := by
  have hfs : 0 < f.size := Nat.pos_of_ne_zero (fun h => hf (Nat.size_eq_zero.1 h))
  have e : 2 ^ (n + f.size) / 2 = 2 ^ (n + f.size - 1) := by
    have : 2 ^ (n + f.size) = 2 ^ (n + f.size - 1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    rw [this, Nat.mul_div_cancel _ (by norm_num)]
  unfold redStepD
  rw [e]
  by_cases h : a < 2 ^ (n + f.size - 1)
  · rw [ite_eq_left h]
    exact ⟨h, by rw [CharTwo.add_self_eq_zero]; exact dvd_zero _⟩
  · rw [ite_eq_right h]
    refine ⟨?_, ?_⟩
    · have := xor_shift_lt (a := a) (b := f) (j := f.size - 1) (k := n + f.size - 1) (by omega)
        (not_lt.1 h) (by rw [Nat.sub_add_cancel (by omega)]; exact ha) (Nat.lt_size.1 (by omega))
        (by rw [Nat.sub_add_cancel hfs]; exact Nat.lt_size_self f)
      rwa [show n + f.size - 1 - (f.size - 1) = n by omega] at this
    · rw [toPoly_xor, toPoly_mul_two_pow, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      exact dvd_mul_left _ _

/-- `n + 1` positions from `n + size f - 1` down to `size f - 1`: the result is reduced and in the
class of `a`. -/
theorem redD_spec {f : ℕ} (hf : f ≠ 0) : ∀ n a, a < 2 ^ (n + f.size) →
    (redD f (n + 1) a (2 ^ (n + f.size)) (2 ^ n)).val < 2 ^ (f.size - 1) ∧
      toPoly f ∣ toPoly a + toPoly (redD f (n + 1) a (2 ^ (n + f.size)) (2 ^ n)).val
  | 0, a, ha => by
    obtain ⟨h1, h2⟩ := redStepD_spec (n := 0) hf ha
    rw [show 0 + f.size - 1 = f.size - 1 by omega] at h1
    rw [redD_succ_val]
    simp only [redD, val_pure]
    exact ⟨h1, h2⟩
  | n + 1, a, ha => by
    obtain ⟨h1, h2⟩ := redStepD_spec (n := n + 1) hf ha
    have eT : 2 ^ (n + 1 + f.size) / 2 = 2 ^ (n + f.size) := by
      rw [show n + 1 + f.size = n + f.size + 1 by ring, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    have eS : 2 ^ (n + 1) / 2 = 2 ^ n := by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    rw [show n + 1 + f.size - 1 = n + f.size by omega] at h1
    obtain ⟨h3, h4⟩ := redD_spec hf n _ h1
    rw [redD_succ_val, eT, eS]
    exact ⟨h3, dvd_chain h2 h4⟩

/-- **The reduction computes `GF2.pmod`.** -/
theorem redD_val {f n a : ℕ} (hf : f ≠ 0) (ha : a < 2 ^ (n + f.size)) :
    (redD f (n + 1) a (2 ^ (n + f.size)) (2 ^ n)).val = pmod a f :=
  pmod_unique hf (redD_spec hf n a ha).1 (redD_spec hf n a ha).2

/-! ### Euclid's algorithm, one position per step -/

/-- **Euclid's algorithm on bit vectors, tracking the degrees.**  `A = 2^{ka}` and `B = 2^{kb}` bound
`a` and `b`; each step lowers `ka + kb` by one with at most ten operations: a top position is empty
(its bound is halved), or the polynomial of the larger degree is reduced by the other one shifted
under its top bit (one position of one division of Euclid's algorithm).  `ka = 0` or `kb = 0` means
`a = 0` or `b = 0`, and the other one is the gcd. -/
def egcdD : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt ℕ
  | 0, a, _, _, _ => pure a
  | n + 1, a, b, A, B => do
    let za ← eqN A 1
    if za then pure b else do
      let zb ← eqN B 1
      if zb then pure a else do
        let A' ← divN A 2
        let B' ← divN B 2
        let ta ← ltN a A'
        if ta then egcdD n a b A' B else do
          let tb ← ltN b B'
          if tb then egcdD n a b A B' else do
            let c ← ltN A B
            if c then do
              let q ← divN B A
              let s ← mulN a q
              let b' ← xorN b s
              egcdD n a b' A B'
            else do
              let q ← divN A B
              let s ← mulN b q
              let a' ← xorN a s
              egcdD n a' b A' B

theorem egcdD_comDiv : ∀ n a b ka kb, a < 2 ^ ka → b < 2 ^ kb → ka + kb < n →
    ComDiv a b (egcdD n a b (2 ^ ka) (2 ^ kb)).val
  | 0, _, _, _, _, _, _, h => by omega
  | n + 1, a, b, 0, kb, ha, hb, h => by
    have ha0 : a = 0 := by simpa using ha
    subst ha0
    simp only [egcdD, val_bind, eqN_val, pow_zero, decide_true, ↓reduceIte, val_pure]
    exact ComDiv.zero_left b
  | n + 1, a, b, ka + 1, 0, ha, hb, h => by
    have hb0 : b = 0 := by simpa using hb
    subst hb0
    have hA : (2 : ℕ) ^ (ka + 1) ≠ 1 := (Nat.one_lt_two_pow (by omega)).ne'
    simp only [egcdD, val_bind, eqN_val, hA, decide_false, Bool.false_eq_true, ↓reduceIte, pow_zero,
      decide_true, val_pure]
    exact ComDiv.zero_right a
  | n + 1, a, b, ka + 1, kb + 1, ha, hb, h => by
    have hA : (2 : ℕ) ^ (ka + 1) ≠ 1 := (Nat.one_lt_two_pow (by omega)).ne'
    have hB : (2 : ℕ) ^ (kb + 1) ≠ 1 := (Nat.one_lt_two_pow (by omega)).ne'
    have eA : 2 ^ (ka + 1) / 2 = 2 ^ ka := by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    have eB : 2 ^ (kb + 1) / 2 = 2 ^ kb := by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    simp only [egcdD, val_bind, eqN_val, hA, hB, decide_false, Bool.false_eq_true, ↓reduceIte,
      divN_val, eA, eB, ltN_val]
    by_cases ha' : a < 2 ^ ka
    · simp only [ha', decide_true, ↓reduceIte]
      exact egcdD_comDiv n a b ka (kb + 1) ha' hb (by omega)
    · simp only [ha', decide_false, Bool.false_eq_true, ↓reduceIte, val_bind, ltN_val]
      by_cases hb' : b < 2 ^ kb
      · simp only [hb', decide_true, ↓reduceIte]
        exact egcdD_comDiv n a b (ka + 1) kb ha hb' (by omega)
      · simp only [hb', decide_false, Bool.false_eq_true, ↓reduceIte, val_bind, ltN_val]
        by_cases hc : ka < kb
        · have hc' : (2 : ℕ) ^ (ka + 1) < 2 ^ (kb + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
          have eq : 2 ^ (kb + 1) / 2 ^ (ka + 1) = 2 ^ (kb - ka) := by
            rw [Nat.pow_div (by omega) (by norm_num), Nat.add_sub_add_right]
          simp only [hc', decide_true, ↓reduceIte, val_bind, divN_val, mulN_val, xorN_val, eq]
          have hlt := xor_shift_lt (a := b) (b := a) (j := ka) (k := kb) (by omega) (not_lt.1 hb')
            hb (not_lt.1 ha') ha
          exact (egcdD_comDiv n a (b ^^^ a * 2 ^ (kb - ka)) (ka + 1) kb ha hlt (by omega)).of_xor_right
        · have hc' : ¬ (2 : ℕ) ^ (ka + 1) < 2 ^ (kb + 1) := by
            rw [Nat.pow_lt_pow_iff_right (by norm_num)]; omega
          have eq : 2 ^ (ka + 1) / 2 ^ (kb + 1) = 2 ^ (ka - kb) := by
            rw [Nat.pow_div (by omega) (by norm_num), Nat.add_sub_add_right]
          simp only [hc', decide_false, Bool.false_eq_true, ↓reduceIte, val_bind, divN_val, mulN_val,
            xorN_val, eq]
          have hlt := xor_shift_lt (a := a) (b := b) (j := kb) (k := ka) (by omega) (not_lt.1 ha')
            ha (not_lt.1 hb') hb
          exact (egcdD_comDiv n (a ^^^ b * 2 ^ (ka - kb)) b ka (kb + 1) hlt hb (by omega)).of_xor_left

/-- **The counted Euclid computes `GF2.pgcd` exactly.** -/
theorem egcdD_val {n a b ka kb : ℕ} (ha : a < 2 ^ ka) (hb : b < 2 ^ kb) (h : ka + kb < n) :
    (egcdD n a b (2 ^ ka) (2 ^ kb)).val = pgcd a b :=
  (egcdD_comDiv n a b ka kb ha hb h).unique (pgcd_comDiv a b)

/-! ### The gcd test and the search, tracking the degree -/

/-- The loop of the gcd test `GF2.gcdLoop`, with the squaring reduced by `redD` and the gcd by
`egcdD` (`d = deg f`, `P = 2^{size f}`, `T = P²`, `F₁ = size f + 1`, `F₂ = 2 size f + 1`). -/
def gcdLoopD (f d P T F₁ F₂ : ℕ) : ℕ → Cnt (ℕ × Bool)
  | 0 => do
    let x ← pmodC 2 f
    pure (x, true)
  | i + 1 => do
    let st ← gcdLoopD f d P T F₁ F₂ i
    let pr ← pmulL d st.1 st.1
    let x ← redD f F₁ pr T P
    let y ← xorN x 2
    let g ← egcdD F₂ f y P P
    let o ← eqN g 1
    pure (x, st.2 && o)

/-- **The gcd irreducibility test** `GF2.gcdTest f`, counted with degree tracking. -/
def gcdTestD (f : ℕ) : Cnt Bool := do
  let fs ← sizeC f
  let d ← subN fs 1
  let h ← divN d 2
  let P ← pw2C fs
  let T ← mulN P P
  let F₁ ← addN fs 1
  let F₂ ← addN fs F₁
  let st ← gcdLoopD f d P T F₁ F₂ h
  pure st.2

/-- **The modulus by the gcd test**, counted with degree tracking (the shape of `findIrrC`). -/
def findIrrGD (d : ℕ) : Cnt ℕ := do
  let P ← pw2C d
  let o ← findC (fun t => do
    let x ← addN P t
    gcdTestD x) 0 P
  match o with
  | some t => addN P t
  | none => pure P

/-- The squaring of a residue, reduced by `redD`, is `GF2.sqStep`. -/
theorem redD_sq {f x : ℕ} (hf : f ≠ 0) (hx : x < 2 ^ (f.size - 1)) :
    (redD f (f.size + 1) (pmul x x) (2 ^ f.size * 2 ^ f.size) (2 ^ f.size)).val = sqStep f x := by
  have hsx : x.size ≤ f.size - 1 := Nat.size_le.2 hx
  have hpr : pmul x x < 2 ^ (f.size + f.size) :=
    lt_of_lt_of_le (pmul_lt x x) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [← pow_add, sqStep]
  exact redD_val hf hpr

theorem sqStep_xor_two_lt {f x : ℕ} (hf : f ≠ 0) (h3 : 3 ≤ f.size) :
    sqStep f x ^^^ 2 < 2 ^ f.size :=
  Nat.xor_lt_two_pow
    (lt_of_lt_of_le ((pmod_spec hf (pmul x x)).1) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (lt_of_lt_of_le (by norm_num : (2 : ℕ) < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem gcdLoopD_val {f : ℕ} (hf : f ≠ 0) (h3 : 3 ≤ f.size) : ∀ i,
    (gcdLoopD f (f.size - 1) (2 ^ f.size) (2 ^ f.size * 2 ^ f.size) (f.size + 1)
      (f.size + (f.size + 1)) i).val = gcdLoop f i
  | 0 => by simp only [gcdLoopD, val_bind, pmodC_val, val_pure, gcdLoop]
  | i + 1 => by
    have hx := gcdLoop_fst_lt hf i
    have hsx : (gcdLoop f i).1.size ≤ f.size - 1 := Nat.size_le.2 hx
    have hg := egcdD_val (n := f.size + (f.size + 1)) (Nat.lt_size_self f)
      (sqStep_xor_two_lt (x := (gcdLoop f i).1) hf h3) (by omega)
    simp only [gcdLoopD, val_bind, gcdLoopD_val hf h3 i, pmulL_val _ _ _ hsx, redD_sq hf hx,
      xorN_val, hg, eqN_val, val_pure, gcdLoop]

/-- **The counted test computes `GF2.gcdTest`.** -/
theorem gcdTestD_val (f : ℕ) : (gcdTestD f).val = gcdTest f := by
  simp only [gcdTestD, val_bind, sizeC_val, subN_val, divN_val, pw2C_val, mulN_val, addN_val,
    val_pure, gcdTest]
  by_cases h3 : 3 ≤ f.size
  · have hf : f ≠ 0 := by rintro rfl; simp at h3
    rw [gcdLoopD_val hf h3]
  · rw [show (f.size - 1) / 2 = 0 by omega]
    simp only [gcdLoopD, val_bind, pmodC_val, val_pure, gcdLoop]

/--  The new counted test has the value of `gcdTestC`. -/
theorem gcdTestD_val_eq (f : ℕ) : (gcdTestD f).val = (gcdTestC f).val := by
  rw [gcdTestD_val, gcdTestC_val]

theorem findIrrGD_val_findIrrG (d : ℕ) : (findIrrGD d).val = findIrrG d := by
  simp only [findIrrGD, val_bind, pw2C_val, findC_val, addN_val, gcdTestD_val,
    ← List.range_eq_range', findIrrG]
  cases (List.range (2 ^ d)).find? (fun t => gcdTest (2 ^ d + t)) <;> rfl

/-- **The counted search returns the modulus `GF2.findIrr d` of the package.** -/
theorem findIrrGD_val (d : ℕ) : (findIrrGD d).val = findIrr d := by
  rw [findIrrGD_val_findIrrG, findIrrG_eq]

/--  The new counted search has the value of `findIrrGC`. -/
theorem findIrrGD_val_eq (d : ℕ) : (findIrrGD d).val = (findIrrGC d).val := by
  rw [findIrrGD_val, findIrrGC_val]

/-! ### Costs -/

section Cost

variable {Z : ℕ}

/-- The operations of one step of `redD`: at most five. -/
theorem redD_step_cost_le {f a n : ℕ} (hf : f ≠ 0) (ha : a < 2 ^ (n + f.size))
    (hZ : n + f.size < Z) :
    cN (2 ^ (n + f.size)) 2 + cN (2 ^ n) 2 + cN a (2 ^ (n + f.size) / 2) +
        (if a < 2 ^ (n + f.size) / 2 then 0 else cN f (2 ^ n) + cN a (f * 2 ^ n)) ≤
      5 * cB Z := by
  have hfs : 0 < f.size := Nat.pos_of_ne_zero (fun h => hf (Nat.size_eq_zero.1 h))
  have pT : 2 ^ (n + f.size) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) hZ
  have p2 : (2 : ℕ) < 2 ^ Z :=
    lt_of_lt_of_le (by norm_num : (2 : ℕ) < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have pS : 2 ^ n < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have pa : a < 2 ^ Z := lt_trans ha pT
  have pT2 : 2 ^ (n + f.size) / 2 < 2 ^ Z := lt_of_le_of_lt (Nat.div_le_self _ _) pT
  have pf : f < 2 ^ Z := lt_of_lt_of_le (Nat.lt_size_self f)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have pfS : f * 2 ^ n < 2 ^ Z := by
    calc f * 2 ^ n < 2 ^ f.size * 2 ^ n := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self f)
          (by positivity)
      _ = 2 ^ (n + f.size) := by rw [← pow_add, add_comm]
      _ < 2 ^ Z := pT
  have c1 := cN_le_cB pT p2
  have c2 := cN_le_cB pS p2
  have c3 := cN_le_cB pa pT2
  have c4 := cN_le_cB pf pS
  have c5 := cN_le_cB pa pfS
  split_ifs <;> omega

/-- **The reduction costs five operations per position.** -/
theorem redD_cost_le {f : ℕ} (hf : f ≠ 0) : ∀ n a, a < 2 ^ (n + f.size) → n + f.size < Z →
    (redD f (n + 1) a (2 ^ (n + f.size)) (2 ^ n)).cost ≤ (n + 1) * (5 * cB Z)
  | 0, a, ha, hZ => by
    have c := redD_step_cost_le hf ha hZ
    rw [redD_succ_cost]
    simp only [redD, cost_pure, add_zero]
    linarith
  | n + 1, a, ha, hZ => by
    have c := redD_step_cost_le hf ha hZ
    obtain ⟨h1, -⟩ := redStepD_spec (n := n + 1) hf ha
    have eT : 2 ^ (n + 1 + f.size) / 2 = 2 ^ (n + f.size) := by
      rw [show n + 1 + f.size = n + f.size + 1 by ring, pow_succ,
        Nat.mul_div_cancel _ (by norm_num)]
    have eS : 2 ^ (n + 1) / 2 = 2 ^ n := by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    rw [show n + 1 + f.size - 1 = n + f.size by omega] at h1
    have ih := redD_cost_le hf n _ h1 (by omega)
    rw [redD_succ_cost, eT, eS]
    rw [eT] at c
    linarith

/-- **Euclid's algorithm costs ten operations per position.** -/
theorem egcdD_cost_le : ∀ n a b ka kb, a < 2 ^ ka → b < 2 ^ kb → ka < Z → kb < Z →
    (egcdD n a b (2 ^ ka) (2 ^ kb)).cost ≤ (ka + kb + 1) * (10 * cB Z)
  | 0, _, _, _, _, _, _, _, _ => by simp [egcdD]
  | n + 1, a, b, 0, kb, ha, hb, hka, hkb => by
    have p1 : (1 : ℕ) < 2 ^ Z := Nat.one_lt_two_pow (by omega)
    have c1 := cN_le_cB p1 p1
    simp only [egcdD, cost_bind, eqN_cost, eqN_val, pow_zero, decide_true, ↓reduceIte, cost_pure,
      add_zero]
    linarith [Nat.zero_le (kb * cB Z)]
  | n + 1, a, b, ka + 1, 0, ha, hb, hka, hkb => by
    have p1 : (1 : ℕ) < 2 ^ Z := Nat.one_lt_two_pow (by omega)
    have pA : 2 ^ (ka + 1) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) hka
    have hA : (2 : ℕ) ^ (ka + 1) ≠ 1 := (Nat.one_lt_two_pow (by omega)).ne'
    have c1 := cN_le_cB pA p1
    have c2 := cN_le_cB p1 p1
    simp only [egcdD, cost_bind, eqN_cost, eqN_val, hA, decide_false, Bool.false_eq_true,
      ↓reduceIte, pow_zero, decide_true, cost_pure, add_zero]
    linarith [Nat.zero_le (ka * cB Z)]
  | n + 1, a, b, ka + 1, kb + 1, ha, hb, hka, hkb => by
    have hZ2 : 2 ≤ Z := by omega
    have p1 : (1 : ℕ) < 2 ^ Z := Nat.one_lt_two_pow (by omega)
    have p2 : (2 : ℕ) < 2 ^ Z :=
      lt_of_lt_of_le (by norm_num : (2 : ℕ) < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hZ2)
    have pA : 2 ^ (ka + 1) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) hka
    have pB : 2 ^ (kb + 1) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) hkb
    have pA' : 2 ^ ka < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have pB' : 2 ^ kb < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have pa : a < 2 ^ Z := lt_trans ha pA
    have pb : b < 2 ^ Z := lt_trans hb pB
    have hA : (2 : ℕ) ^ (ka + 1) ≠ 1 := (Nat.one_lt_two_pow (by omega)).ne'
    have hB : (2 : ℕ) ^ (kb + 1) ≠ 1 := (Nat.one_lt_two_pow (by omega)).ne'
    have eA : 2 ^ (ka + 1) / 2 = 2 ^ ka := by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    have eB : 2 ^ (kb + 1) / 2 = 2 ^ kb := by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    have c1 := cN_le_cB pA p1
    have c2 := cN_le_cB pB p1
    have c3 := cN_le_cB pA p2
    have c4 := cN_le_cB pB p2
    have c5 := cN_le_cB pa pA'
    have c6 := cN_le_cB pb pB'
    have c7 := cN_le_cB pA pB
    have c8 := cN_le_cB pB pA
    simp only [egcdD, cost_bind, eqN_cost, eqN_val, hA, hB, decide_false, Bool.false_eq_true,
      ↓reduceIte, divN_cost, divN_val, eA, eB, ltN_cost, ltN_val]
    by_cases ha' : a < 2 ^ ka
    · have ih := egcdD_cost_le n a b ka (kb + 1) ha' hb (by omega) hkb
      simp only [ha', decide_true, ↓reduceIte]
      linarith
    · simp only [ha', decide_false, Bool.false_eq_true, ↓reduceIte, cost_bind, ltN_cost, ltN_val]
      by_cases hb' : b < 2 ^ kb
      · have ih := egcdD_cost_le n a b (ka + 1) kb ha hb' hka (by omega)
        simp only [hb', decide_true, ↓reduceIte]
        linarith
      · simp only [hb', decide_false, Bool.false_eq_true, ↓reduceIte, cost_bind, ltN_cost, ltN_val]
        by_cases hc : ka < kb
        · have hc' : (2 : ℕ) ^ (ka + 1) < 2 ^ (kb + 1) :=
            Nat.pow_lt_pow_right (by norm_num) (by omega)
          have eq : 2 ^ (kb + 1) / 2 ^ (ka + 1) = 2 ^ (kb - ka) := by
            rw [Nat.pow_div (by omega) (by norm_num), Nat.add_sub_add_right]
          have pq : 2 ^ (kb - ka) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
          have ps : a * 2 ^ (kb - ka) < 2 ^ Z := by
            calc a * 2 ^ (kb - ka) < 2 ^ (ka + 1) * 2 ^ (kb - ka) :=
                  Nat.mul_lt_mul_of_pos_right ha (by positivity)
              _ = 2 ^ (kb + 1) := by rw [← pow_add]; congr 1; omega
              _ < 2 ^ Z := pB
          have c9 := cN_le_cB pa pq
          have c10 := cN_le_cB pb ps
          have hlt := xor_shift_lt (a := b) (b := a) (j := ka) (k := kb) (by omega) (not_lt.1 hb')
            hb (not_lt.1 ha') ha
          have ih := egcdD_cost_le n a (b ^^^ a * 2 ^ (kb - ka)) (ka + 1) kb ha hlt hka (by omega)
          simp only [hc', decide_true, ↓reduceIte, cost_bind, divN_cost, divN_val, mulN_cost,
            mulN_val, xorN_cost, xorN_val, eq]
          linarith
        · have hc' : ¬ (2 : ℕ) ^ (ka + 1) < 2 ^ (kb + 1) := by
            rw [Nat.pow_lt_pow_iff_right (by norm_num)]; omega
          have eq : 2 ^ (ka + 1) / 2 ^ (kb + 1) = 2 ^ (ka - kb) := by
            rw [Nat.pow_div (by omega) (by norm_num), Nat.add_sub_add_right]
          have pq : 2 ^ (ka - kb) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
          have ps : b * 2 ^ (ka - kb) < 2 ^ Z := by
            calc b * 2 ^ (ka - kb) < 2 ^ (kb + 1) * 2 ^ (ka - kb) :=
                  Nat.mul_lt_mul_of_pos_right hb (by positivity)
              _ = 2 ^ (ka + 1) := by rw [← pow_add]; congr 1; omega
              _ < 2 ^ Z := pA
          have c9 := cN_le_cB pb pq
          have c10 := cN_le_cB pa ps
          have hlt := xor_shift_lt (a := a) (b := b) (j := kb) (k := ka) (by omega) (not_lt.1 ha')
            ha (not_lt.1 hb') hb
          have ih := egcdD_cost_le n (a ^^^ b * 2 ^ (ka - kb)) b ka (kb + 1) hlt hb (by omega) hkb
          simp only [hc', decide_false, Bool.false_eq_true, ↓reduceIte, cost_bind, divN_cost,
            divN_val, mulN_cost, mulN_val, xorN_cost, xorN_val, eq]
          linarith

/-- One round of the loop: a squaring with its reduction, an exclusive or, a gcd and a test, at
most `31 size f + 17` operations. -/
theorem roundD_cost_le {f x : ℕ} (hf : f ≠ 0) (h3 : 3 ≤ f.size) (hx : x < 2 ^ (f.size - 1))
    (hZ : 2 * f.size + 6 ≤ Z) :
    (pmulL (f.size - 1) x x).cost +
        (redD f (f.size + 1) (pmul x x) (2 ^ f.size * 2 ^ f.size) (2 ^ f.size)).cost +
        cN (sqStep f x) 2 +
        (egcdD (f.size + (f.size + 1)) f (sqStep f x ^^^ 2) (2 ^ f.size) (2 ^ f.size)).cost +
        cN (pgcd f (sqStep f x ^^^ 2)) 1 ≤
      (31 * f.size + 17) * cB Z := by
  have hZ2 : 2 ≤ Z := by omega
  have p1 : (1 : ℕ) < 2 ^ Z := Nat.one_lt_two_pow (by omega)
  have p2 : (2 : ℕ) < 2 ^ Z :=
    lt_of_lt_of_le (by norm_num : (2 : ℕ) < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hZ2)
  have hsx : x.size ≤ f.size - 1 := Nat.size_le.2 hx
  have c1 := pmulL_cost_le (Z := Z) (f.size - 1) x x hsx (by omega)
  have c1' : (x.size + 1) * (6 * cB Z) ≤ f.size * (6 * cB Z) := Nat.mul_le_mul_right _ (by omega)
  have hpr : pmul x x < 2 ^ (f.size + f.size) :=
    lt_of_lt_of_le (pmul_lt x x) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have c2 := redD_cost_le (Z := Z) hf f.size (pmul x x) hpr (by omega)
  have hfP : f < 2 ^ f.size := Nat.lt_size_self f
  have hy := sqStep_xor_two_lt (x := x) hf h3
  have c3 := egcdD_cost_le (Z := Z) (f.size + (f.size + 1)) f (sqStep f x ^^^ 2) f.size f.size hfP
    hy (by omega) (by omega)
  have hsq : sqStep f x < 2 ^ Z :=
    lt_of_lt_of_le ((pmod_spec hf (pmul x x)).1) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have c4 := cN_le_cB hsq p2
  have hfZ : f < 2 ^ Z := lt_of_lt_of_le hfP (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hyZ : sqStep f x ^^^ 2 < 2 ^ Z :=
    lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hg : pgcd f (sqStep f x ^^^ 2) < 2 ^ Z := pgcdAux_lt _ _ _ hfZ hyZ
  have c5 := cN_le_cB hg p1
  rw [← pow_add]
  linarith

theorem gcdLoopD_cost_le {f : ℕ} (hf : f ≠ 0) (h3 : 3 ≤ f.size) (hZ : 2 * f.size + 6 ≤ Z) : ∀ i,
    (gcdLoopD f (f.size - 1) (2 ^ f.size) (2 ^ f.size * 2 ^ f.size) (f.size + 1)
      (f.size + (f.size + 1)) i).cost ≤
      (Z + 3) * ((4 * Z + 6) * cB Z) + i * ((31 * f.size + 17) * cB Z)
  | 0 => by
    have hZ2 : 2 ≤ Z := by omega
    have hfZ : f < 2 ^ Z :=
      lt_of_lt_of_le (Nat.lt_size_self f) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2Z : (2 : ℕ) < 2 ^ Z :=
      lt_of_lt_of_le (by norm_num : (2 : ℕ) < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hZ2)
    have c := pmodC_cost_le (a := 2) hf hfZ h2Z hZ2
    simp only [gcdLoopD, cost_bind, cost_pure, add_zero, zero_mul]
    exact c
  | i + 1 => by
    have ih := gcdLoopD_cost_le hf h3 hZ i
    have hx := gcdLoop_fst_lt hf i
    have hsx : (gcdLoop f i).1.size ≤ f.size - 1 := Nat.size_le.2 hx
    have c := roundD_cost_le (Z := Z) hf h3 hx hZ
    have hg := egcdD_val (n := f.size + (f.size + 1)) (Nat.lt_size_self f)
      (sqStep_xor_two_lt (x := (gcdLoop f i).1) hf h3) (by omega)
    simp only [gcdLoopD, cost_bind, cost_pure, add_zero, gcdLoopD_val hf h3 i, pmulL_val _ _ _ hsx,
      redD_sq hf hx, xorN_cost, xorN_val, hg, eqN_cost]
    linarith

/-- The polynomial inequality behind `gcdTestD_cost_le`. -/
theorem gcdTestD_budget {s h : ℕ} (hhs : 2 * h + 1 ≤ s) (hsZ : 2 * s + 6 ≤ Z) :
    4 * Z + 6 + (Z + 3) * (4 * Z + 6) + h * (31 * s + 17) ≤ 8 * (Z + 3) ^ 2 := by
  have h4 : 4 * h ≤ Z := by omega
  have hS : 2 * (31 * s + 17) ≤ 31 * Z := by omega
  have := Nat.mul_le_mul h4 hS
  nlinarith [Nat.zero_le (Z * Z)]

/--  **One candidate: `O((Z+3)²)` operations**, against `(Z+3)⁴` for `gcdTestC_cost_le`. -/
theorem gcdTestD_cost_le {f : ℕ} (hf : f ≠ 0) (hZ : 2 * f.size + 6 ≤ Z) :
    (gcdTestD f).cost ≤ 8 * (Z + 3) ^ 2 * cB Z := by
  have hZ2 : 2 ≤ Z := by omega
  have hfs : 0 < f.size := Nat.pos_of_ne_zero (fun h => hf (Nat.size_eq_zero.1 h))
  have hfZ : f < 2 ^ Z :=
    lt_of_lt_of_le (Nat.lt_size_self f) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hZp : Z < 2 ^ Z := Nat.lt_two_pow_self
  have p1 : (1 : ℕ) < 2 ^ Z := Nat.one_lt_two_pow (by omega)
  have p2 : (2 : ℕ) < 2 ^ Z :=
    lt_of_lt_of_le (by norm_num : (2 : ℕ) < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hZ2)
  have hP : 2 ^ f.size < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have c0 := sizeC_cost_le hZ2 hfZ
  have c1 := cN_le_cB (show f.size < 2 ^ Z by omega) p1
  have c2 := cN_le_cB (show f.size - 1 < 2 ^ Z by omega) p2
  have c3 := pw2C_cost_le f.size
  have c3' : f.size * cB (f.size + 1) ≤ Z * cB Z := Nat.mul_le_mul (by omega) (cB_mono (by omega))
  have c4 := cN_le_cB hP hP
  have c5 := cN_le_cB (show f.size < 2 ^ Z by omega) p1
  have c6 := cN_le_cB (show f.size < 2 ^ Z by omega) (show f.size + 1 < 2 ^ Z by omega)
  simp only [gcdTestD, cost_bind, sizeC_val, subN_cost, subN_val, divN_cost, divN_val, pw2C_val,
    mulN_cost, mulN_val, addN_cost, addN_val, cost_pure, add_zero]
  by_cases h3 : 3 ≤ f.size
  · have c7 := gcdLoopD_cost_le hf h3 hZ ((f.size - 1) / 2)
    have key := Nat.mul_le_mul_right (cB Z)
      (gcdTestD_budget (Z := Z) (s := f.size) (h := (f.size - 1) / 2) (by omega) hZ)
    linarith
  · rw [show (f.size - 1) / 2 = 0 by omega]
    have c7 := pmodC_cost_le (a := 2) hf hfZ p2 hZ2
    have key := Nat.mul_le_mul_right (cB Z)
      (gcdTestD_budget (Z := Z) (s := f.size) (h := 0) (by omega) hZ)
    simp only [gcdLoopD, cost_bind, cost_pure, add_zero]
    linarith

/-- **Irreducible-polynomial search: "Each gcd uses at most `m + 1` divisions of polynomials of degree at most `m`, so
`O(2^m (m+1)^4) = O(N(n+1)^4)` bit operations suffice."**  In the model of `Gen.Basic`, with
`Z ≥ 2d + 8` as in `findIrrC_cost_le`: at most `9·2^d (Z+3)² + Z + 1` operations, each charged
`c_B(Z) = 4(2Z+1)²`; read in the units of `findIrrC_cost_le` (`(Z+3)² c_B(Z)` as `(n+1)⁴`), this is
`O(N(n+1)⁴)`. -/
theorem findIrrGD_cost_le {d : ℕ} (hZ : 2 * d + 8 ≤ Z) :
    (findIrrGD d).cost ≤ (9 * 2 ^ d * (Z + 3) ^ 2 + Z + 1) * cB Z := by
  have hZ2 : 2 ≤ Z := by omega
  have hP : 2 ^ d + 2 ^ d < 2 ^ Z := by
    have : 2 ^ (d + 1) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this; omega
  -- the cost of one candidate
  have htest : ∀ t < 0 + 2 ^ d, (do let x ← addN (2 ^ d) t; gcdTestD x : Cnt Bool).cost ≤
      (8 * (Z + 3) ^ 2 + 1) * cB Z := by
    intro t ht
    have hs : (2 ^ d + t).size = d + 1 := GF2.size_two_pow_add (by omega)
    have c1 := cN_le_cB (show 2 ^ d < 2 ^ Z by omega) (show t < 2 ^ Z by omega)
    have c2 := gcdTestD_cost_le (Z := Z) (f := 2 ^ d + t) (by positivity) (by rw [hs]; omega)
    simp only [cost_bind, addN_cost, addN_val]
    nlinarith
  have c0 := pw2C_cost_le d
  have c0' : d * cB (d + 1) ≤ Z * cB Z := Nat.mul_le_mul (by omega) (cB_mono (by omega))
  have hd0 : 0 < 2 ^ d := by positivity
  have c1 := findC_cost_le (p := fun t => do let x ← addN (2 ^ d) t; gcdTestD x) 0 (2 ^ d)
    (by omega) htest
  have h9 : 2 ≤ (Z + 3) ^ 2 := by nlinarith
  have hm : 2 ^ d * (8 * (Z + 3) ^ 2 + 1 + 1) ≤ 9 * 2 ^ d * (Z + 3) ^ 2 := by
    have := Nat.mul_le_mul_left (2 ^ d) h9
    nlinarith
  have hm' := Nat.mul_le_mul_right (cB Z) hm
  simp only [findIrrGD, cost_bind, pw2C_val]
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

/-- The new search also satisfies the bound `findIrrC_cost_le` proves for trial division, so it can
replace `findIrrC` without changing a consumer's statement. -/
theorem findIrrGD_cost_le_findIrrC {d : ℕ} (hZ : 2 * d + 8 ≤ Z) :
    (findIrrGD d).cost ≤ (5 * 4 ^ (d + 1) * (Z + 3) ^ 2 + Z + 1) * cB Z := by
  refine (findIrrGD_cost_le hZ).trans (Nat.mul_le_mul_right _ ?_)
  have h1 : 2 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by norm_num) d
  have h2 : 9 * 2 ^ d * (Z + 3) ^ 2 ≤ 5 * 4 ^ (d + 1) * (Z + 3) ^ 2 :=
    calc 9 * 2 ^ d * (Z + 3) ^ 2 = 9 * (2 ^ d * (Z + 3) ^ 2) := by ring
      _ ≤ 20 * (4 ^ d * (Z + 3) ^ 2) :=
        Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_right _ h1)
      _ = 5 * 4 ^ (d + 1) * (Z + 3) ^ 2 := by ring
  omega

/--  The new search also satisfies the bound `findIrrGC_cost_le`. -/
theorem findIrrGD_cost_le_findIrrGC {d : ℕ} (hZ : 2 * d + 8 ≤ Z) :
    (findIrrGD d).cost ≤ (2 * 2 ^ d * (Z + 3) ^ 4 + Z + 1) * cB Z := by
  refine (findIrrGD_cost_le hZ).trans (Nat.mul_le_mul_right _ ?_)
  have h9 : 9 ≤ (Z + 3) ^ 2 := by nlinarith
  have h := Nat.mul_le_mul_left (2 * 2 ^ d * (Z + 3) ^ 2) h9
  have e : 2 * 2 ^ d * (Z + 3) ^ 4 = 2 * 2 ^ d * (Z + 3) ^ 2 * (Z + 3) ^ 2 := by ring
  rw [e]
  nlinarith

end Cost

end FieldC

end GenS

end Refined

end LinearQuerySynthesis
