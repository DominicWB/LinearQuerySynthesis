/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.SLWord

/-!
# Integer division and integer square root as straight-line Boolean circuits

The fixed-point Cholesky solve of Appendix H.5 divides accumulated dot products by the pivots and
takes integer square roots. Both are restoring algorithms with one comparison and one conditional
subtraction per output bit, so `O(b)` gates per bit and `O(b²)` gates per operation.

* `udivG k as bs`: **restoring division** of the word `as` by the `n`-bit word `bs`: the negated
  divisor, the constants `1` and `0`, then one step per dividend bit from the top. A step forms
  `2R + a` and adds the negated divisor with carry one; the carry is the quotient bit
  `[2R + a ≥ B]`, and a multiplexer keeps `2R + a - B` or `2R + a`. **`udiv_spec`**: for `B ≥ 1`
  the quotient word holds `⌊A / B⌋`; `n + 2 + |as|(8n + 5)` gates.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace XC

open SLC

/-! ### Helpers for the multiplexer and the adder -/

theorem muxW_WF : ∀ (k c : ℕ) (as bs : List ℕ), as.length = bs.length → Below k as →
    Below k bs → c < k → WF k (muxW k c as bs)
  | k, c, a :: as, b :: bs, hl, ha, hb, hc => by
    have ha0 : a < k := ha a List.mem_cons_self
    have hb0 : b < k := hb b List.mem_cons_self
    have has : Below k as := fun i hi => ha i (List.mem_cons_of_mem _ hi)
    have hbs : Below k bs := fun i hi => hb i (List.mem_cons_of_mem _ hi)
    have hwf : WF k [Gt.xor a b, Gt.and c k, Gt.xor b (k + 1)] := by
      intro j hj
      match j, hj with
      | 0, _ => show (a < k + 0 ∧ b < k + 0); omega
      | 1, _ => show (c < k + 1 ∧ k < k + 1); omega
      | 2, _ => show (b < k + 2 ∧ k + 1 < k + 2); omega
      | n + 3, h => exact absurd h (by simp)
    have ih := muxW_WF (k + 3) c as bs (by simpa using hl) (has.mono (by omega))
      (hbs.mono (by omega)) (by omega)
    simp only [muxW]
    exact WF_append hwf ih
  | _, _, [], _, _, _, _, _ => fun j hj => by simp [muxW] at hj
  | _, _, _ :: _, [], _, _, _, _ => fun j hj => by simp [muxW] at hj

theorem muxOut_length : ∀ (k : ℕ) (as bs : List ℕ), as.length = bs.length →
    (muxOut k as bs).length = as.length
  | k, _ :: as, _ :: bs, h => by
    simp only [muxOut, List.length_cons]
    rw [muxOut_length (k + 3) as bs (by simpa using h)]
  | _, [], _, _ => by simp [muxOut]
  | _, _ :: _, [], h => by simp at h

theorem muxOut_bound : ∀ (k : ℕ) (as bs : List ℕ), ∀ i ∈ muxOut k as bs,
    k ≤ i ∧ i < k + 3 * as.length
  | k, _ :: as, _ :: bs, i, hi => by
    simp only [muxOut, List.mem_cons] at hi
    rcases hi with h | h
    · simp only [List.length_cons]; omega
    · have := muxOut_bound (k + 3) as bs i h
      simp only [List.length_cons]; omega
  | _, [], _, i, hi => by simp [muxOut] at hi
  | _, _ :: _, [], i, hi => by simp [muxOut] at hi

theorem zmod2_eq_one_of_val {x : ZMod 2} (h : x.val = 1) : x = 1 := by
  revert x h; decide

theorem zmod2_ne_one_of_val {x : ZMod 2} (h : x.val = 0) : x ≠ 1 := by
  revert x h; decide

theorem numW_replicate_zero (w : ℕ → ZMod 2) {z : ℕ} (hz : w z = 0) (n : ℕ) :
    numW w (List.replicate n z) = 0 := by
  have := numW_replicate w z n
  rw [hz] at this
  simpa using this

/-! ### One step of restoring division -/

/-- The adder of a division step: `2R + a` plus the negated divisor extended by a one bit, with
carry one, that is `2R + a + 2^{n+1} - B`. -/
def stepA (k a one : ℕ) (rs nbs : List ℕ) : List Gt := addW k (a :: rs) (nbs ++ [one]) one

/-- The carry of the step adder: the quotient bit `[2R + a ≥ B]`. -/
def stepC (k a one : ℕ) (rs nbs : List ℕ) : ℕ := addCarry k (a :: rs) (nbs ++ [one]) one

/-- The sum of the step adder. -/
def stepS (k a one : ℕ) (rs nbs : List ℕ) : List ℕ := addSum k (a :: rs) (nbs ++ [one]) one

/-- **A step of restoring division** at the first free wire `k`: the remainder word `rs`, the
next dividend wire `a`, the negated divisor `nbs` and the constant-one wire `one`. -/
def stepG (k a one : ℕ) (rs nbs : List ℕ) : List Gt :=
  stepA k a one rs nbs ++ muxW (k + 5 * (rs.length + 1)) (stepC k a one rs nbs)
    ((stepS k a one rs nbs).take rs.length) ((a :: rs).take rs.length)

/-- The new remainder word of a step. -/
def stepR (k a one : ℕ) (rs nbs : List ℕ) : List ℕ :=
  muxOut (k + 5 * (rs.length + 1)) ((stepS k a one rs nbs).take rs.length)
    ((a :: rs).take rs.length)

theorem stepG_length {k a one : ℕ} {rs nbs : List ℕ} (hl : nbs.length = rs.length) :
    (stepG k a one rs nbs).length = 8 * rs.length + 5 := by
  have hlen1 : (a :: rs).length = (nbs ++ [one]).length := by simp [hl]
  have hS : (stepS k a one rs nbs).length = rs.length + 1 := by
    rw [stepS, addSum_length _ _ _ _ hlen1]; simp
  rw [stepG, List.length_append, stepA, addW_length _ _ _ _ hlen1,
    muxW_length _ _ _ _ (by rw [List.length_take, List.length_take, hS]; simp)]
  simp only [List.length_cons, List.length_take, hS]
  omega

theorem stepR_length {k a one : ℕ} {rs nbs : List ℕ} (hl : nbs.length = rs.length) :
    (stepR k a one rs nbs).length = rs.length := by
  have hlen1 : (a :: rs).length = (nbs ++ [one]).length := by simp [hl]
  have hS : (stepS k a one rs nbs).length = rs.length + 1 := by
    rw [stepS, addSum_length _ _ _ _ hlen1]; simp
  rw [stepR, muxOut_length _ _ _ (by rw [List.length_take, List.length_take, hS]; simp)]
  simp [hS]

/-- **A step of restoring division.** With the remainder `r < B` on `rs` and the negated divisor
on `nbs` (`¬B + B + 1 = 2^n`), the carry is `[B ≤ 2r + a]` and the new remainder word holds
`2r + a - B` or `2r + a`. -/
theorem step_spec (w : ℕ → ZMod 2) {k a one : ℕ} {rs nbs : List ℕ} {B r : ℕ}
    (hl : nbs.length = rs.length) (ha : a < k) (hone : one < k) (hrs : Below k rs)
    (hnbs : Below k nbs) (hw1 : w one = 1)
    (hnb : numW w nbs + B + 1 = 2 ^ rs.length) (hr : numW w rs = r) (hrB : r < B) :
    WF k (stepG k a one rs nbs) ∧
      stepC k a one rs nbs < k + (stepG k a one rs nbs).length ∧
      Below (k + (stepG k a one rs nbs).length) (stepR k a one rs nbs) ∧
      (run w k (stepG k a one rs nbs) (stepC k a one rs nbs)).val =
        (if B ≤ 2 * r + (w a).val then 1 else 0) ∧
      numW (run w k (stepG k a one rs nbs)) (stepR k a one rs nbs) =
        (if B ≤ 2 * r + (w a).val then 2 * r + (w a).val - B else 2 * r + (w a).val) := by
  have hlen1 : (a :: rs).length = (nbs ++ [one]).length := by simp [hl]
  have hbar : Below k (a :: rs) := by
    intro i hi
    rcases List.mem_cons.1 hi with h | h
    · rw [h]; exact ha
    · exact hrs i h
  have hbnb : Below k (nbs ++ [one]) := by
    intro i hi
    rcases List.mem_append.1 hi with h | h
    · exact hnbs i h
    · rw [List.mem_singleton.1 h]; exact hone
  have hS : (stepS k a one rs nbs).length = rs.length + 1 := by
    rw [stepS, addSum_length _ _ _ _ hlen1]; simp
  set w1 := run w k (stepA k a one rs nbs) with hw1def
  have hA := addW_spec w k (a :: rs) (nbs ++ [one]) one hlen1 hbar hbnb hone
  rw [← stepA, ← hw1def, ← stepS, ← stepC] at hA
  have hnum1 : numW w (a :: rs) = (w a).val + 2 * r := by rw [numW, hr]
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have hnum2 : numW w (nbs ++ [one]) = numW w nbs + 2 ^ rs.length := by
    rw [numW_append, hl]; simp only [numW, hw1, hval1]; ring
  rw [hnum1, hnum2, hw1, List.length_cons] at hA
  rw [hval1] at hA
  set S := numW w1 (stepS k a one rs nbs) with hSdef
  set C := (w1 (stepC k a one rs nbs)).val with hCdef
  have hSlt : S < 2 ^ (rs.length + 1) := by
    have := numW_lt w1 (stepS k a one rs nbs); rwa [hS] at this
  have hC2 : C < 2 := ZMod.val_lt _
  have hα : (w a).val < 2 := ZMod.val_lt _
  have hBn : B < 2 ^ rs.length := by omega
  have hpow : 2 ^ (rs.length + 1) = 2 * 2 ^ rs.length := by rw [pow_succ]; ring
  -- the two cases of the comparison
  have hcase : (B ≤ 2 * r + (w a).val → C = 1 ∧ S = 2 * r + (w a).val - B) ∧
      (¬ B ≤ 2 * r + (w a).val → C = 0) := by
    constructor
    · intro hle
      have hC1 : C = 1 := by
        by_contra h
        have h0 : C = 0 := by omega
        rw [h0] at hA; omega
      refine ⟨hC1, ?_⟩
      rw [hC1] at hA; omega
    · intro hlt
      by_contra h
      have h1 : C = 1 := by omega
      rw [h1] at hA; omega
  -- the multiplexer
  set k' := k + 5 * (rs.length + 1) with hk'
  have hlenA : (stepA k a one rs nbs).length = 5 * (rs.length + 1) := by
    rw [stepA, addW_length _ _ _ _ hlen1]; simp
  have hrun : run w k (stepG k a one rs nbs) = run w1 k' (muxW k' (stepC k a one rs nbs)
      ((stepS k a one rs nbs).take rs.length) ((a :: rs).take rs.length)) := by
    rw [stepG, run_append, ← hw1def, hlenA]
  have hCk : stepC k a one rs nbs < k' := by
    rcases addCarry_mem k (a :: rs) (nbs ++ [one]) one with h | h
    · rw [stepC, h]; omega
    · rw [stepC]; rw [addW_length _ _ _ _ hlen1] at h; simp at h; omega
  have hSb : Below k' ((stepS k a one rs nbs).take rs.length) := by
    intro i hi
    have := addSum_lt k (a :: rs) (nbs ++ [one]) one hlen1 i (List.mem_of_mem_take hi)
    simp at this; omega
  have hab : Below k' ((a :: rs).take rs.length) := fun i hi => by
    have := hbar i (List.mem_of_mem_take hi); omega
  have hlt1 : ((stepS k a one rs nbs).take rs.length).length =
      ((a :: rs).take rs.length).length := by
    rw [List.length_take, List.length_take, hS]; simp
  have hmux := muxW_spec w1 k' (stepC k a one rs nbs) ((stepS k a one rs nbs).take rs.length)
    ((a :: rs).take rs.length) hlt1 hSb hab hCk
  have hglen : (stepG k a one rs nbs).length = 8 * rs.length + 5 := stepG_length hl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [stepG]
    refine WF_append (addW_WF _ _ _ _ hbar hbnb hone) ?_
    rw [hlenA]
    exact muxW_WF _ _ _ _ hlt1 hSb hab hCk
  · rw [hglen]; omega
  · intro i hi
    rw [hglen]
    have := muxOut_bound k' _ _ i hi
    rw [List.length_take, hS] at this
    have : min rs.length (rs.length + 1) = rs.length := by omega
    omega
  · rw [hrun, run_lt _ _ _ hCk, ← hCdef]
    by_cases hle : B ≤ 2 * r + (w a).val
    · rw [ite_eq_left hle]; exact (hcase.1 hle).1
    · rw [ite_eq_right hle]; exact hcase.2 hle
  · rw [hrun, stepR, hmux, numW_take, numW_take]
    have hab0 : numW w1 (a :: rs) = numW w (a :: rs) := numW_run w _ hbar
    rw [hab0, hnum1]
    by_cases hle : B ≤ 2 * r + (w a).val
    · obtain ⟨hC1, hS1⟩ := hcase.1 hle
      have : w1 (stepC k a one rs nbs) = 1 := zmod2_eq_one_of_val hC1
      rw [ite_eq_left this, ite_eq_left hle, ← hSdef, hS1]
      exact Nat.mod_eq_of_lt (by omega)
    · have hC0 := hcase.2 hle
      have : w1 (stepC k a one rs nbs) ≠ 1 := zmod2_ne_one_of_val hC0
      rw [ite_eq_right this, ite_eq_right hle]
      rw [Nat.mod_eq_of_lt (by omega)]
      ring

/-! ### The division loop -/

/-- The value of a list of wires read from the most significant end, after the prefix `N`. -/
def msbV (w : ℕ → ZMod 2) : List ℕ → ℕ → ℕ
  | [], N => N
  | a :: as, N => msbV w as (2 * N + (w a).val)

theorem msbV_congr {w w' : ℕ → ZMod 2} : ∀ {as : List ℕ}, (∀ i ∈ as, w i = w' i) →
    ∀ N, msbV w as N = msbV w' as N
  | [], _, _ => rfl
  | a :: as, h, N => by
    simp only [msbV]
    rw [h a List.mem_cons_self]
    exact msbV_congr (fun i hi => h i (List.mem_cons_of_mem _ hi)) _

theorem msbV_append (w : ℕ → ZMod 2) : ∀ (l₁ l₂ : List ℕ) (N : ℕ),
    msbV w (l₁ ++ l₂) N = msbV w l₂ (msbV w l₁ N)
  | [], _, _ => rfl
  | a :: l₁, l₂, N => by simp only [List.cons_append, msbV]; exact msbV_append w l₁ l₂ _

theorem msbV_reverse (w : ℕ → ZMod 2) : ∀ as : List ℕ, msbV w as.reverse 0 = numW w as
  | [] => rfl
  | a :: as => by
    rw [List.reverse_cons, msbV_append, msbV_reverse w as]
    simp only [msbV, numW]
    ring

/-- The gates of the division loop over the dividend wires from the top. -/
def loopG : ℕ → ℕ → List ℕ → List ℕ → List ℕ → List Gt
  | _, _, _, _, [] => []
  | k, one, nbs, rs, a :: as =>
    stepG k a one rs nbs ++ loopG (k + (8 * rs.length + 5)) one nbs (stepR k a one rs nbs) as

/-- The quotient wires of the division loop, least significant first. -/
def loopQ : ℕ → ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ
  | _, _, _, _, qs, [] => qs
  | k, one, nbs, rs, qs, a :: as =>
    loopQ (k + (8 * rs.length + 5)) one nbs (stepR k a one rs nbs) (stepC k a one rs nbs :: qs) as

theorem div_step_both {N B α : ℕ} (hB : 0 < B) (hα : α < 2) :
    (2 * N + α) / B = (if B ≤ 2 * (N % B) + α then 1 else 0) + 2 * (N / B) ∧
      (2 * N + α) % B =
        (if B ≤ 2 * (N % B) + α then 2 * (N % B) + α - B else 2 * (N % B) + α) := by
  have hm := Nat.mod_lt N hB
  have hd := Nat.div_add_mod N B
  set q := N / B
  set r := N % B
  rw [Nat.div_mod_unique hB]
  split_ifs with h
  · have e : B * (1 + 2 * q) = 2 * (B * q) + B := by ring
    rw [e]; omega
  · have e : B * (0 + 2 * q) = 2 * (B * q) := by ring
    rw [e]; omega

/-- **The division loop.** If the remainder word holds `N mod B` and the quotient word `⌊N/B⌋`,
then after the steps on `as` (read from the top) they hold the remainder and the quotient of
`N 2^{|as|} + as`. -/
theorem loop_spec {one : ℕ} {nbs : List ℕ} {B : ℕ} (hB : 1 ≤ B) :
    ∀ (as : List ℕ) (w : ℕ → ZMod 2) (k : ℕ) (rs qs : List ℕ) (N : ℕ),
    nbs.length = rs.length → one < k → Below k as → Below k rs → Below k qs → Below k nbs →
    w one = 1 → numW w nbs + B + 1 = 2 ^ rs.length →
    numW w rs = N % B → numW w qs = N / B →
    WF k (loopG k one nbs rs as) ∧
      (loopG k one nbs rs as).length = as.length * (8 * rs.length + 5) ∧
      Below (k + (loopG k one nbs rs as).length) (loopQ k one nbs rs qs as) ∧
      (loopQ k one nbs rs qs as).length = qs.length + as.length ∧
      numW (run w k (loopG k one nbs rs as)) (loopQ k one nbs rs qs as) = msbV w as N / B
  | [], w, k, rs, qs, N, _, _, _, _, hqs, _, _, _, _, hq => by
    refine ⟨fun j hj => by simp [loopG] at hj, by simp [loopG], ?_, by simp [loopQ], ?_⟩
    · simpa [loopG, loopQ] using hqs
    · simp [loopG, loopQ, run, msbV, hq]
  | a :: as, w, k, rs, qs, N, hl, hone, has, hrs, hqs, hnbs, hw1, hnb, hr, hq => by
    have ha : a < k := has a List.mem_cons_self
    have has' : Below k as := fun i hi => has i (List.mem_cons_of_mem _ hi)
    obtain ⟨s1, s2, s3, s4, s5⟩ := step_spec w hl ha hone hrs hnbs hw1 hnb hr
      (by rw [← hr]; exact hr ▸ Nat.mod_lt N (by omega))
    have hglen : (stepG k a one rs nbs).length = 8 * rs.length + 5 := stepG_length hl
    set w' := run w k (stepG k a one rs nbs) with hw'
    set k' := k + (8 * rs.length + 5) with hk'
    have hRlen : (stepR k a one rs nbs).length = rs.length := stepR_length hl
    have hα : (w a).val < 2 := ZMod.val_lt _
    have hB0 : 0 < B := by omega
    -- the state after the step
    have hqs' : Below k' (stepC k a one rs nbs :: qs) := by
      intro i hi
      rcases List.mem_cons.1 hi with h | h
      · rw [h]; rw [hglen] at s2; omega
      · have := hqs i h; omega
    have hnb' : numW w' nbs + B + 1 = 2 ^ (stepR k a one rs nbs).length := by
      rw [hRlen, hw', numW_run w _ hnbs]; exact hnb
    have hr' : numW w' (stepR k a one rs nbs) = (2 * N + (w a).val) % B := by
      rw [hw', s5, (div_step_both hB0 hα).2]
    have hq' : numW w' (stepC k a one rs nbs :: qs) = (2 * N + (w a).val) / B := by
      rw [numW, hw', s4, numW_run w _ hqs, hq]
      exact (div_step_both hB0 hα).1.symm
    have hw1' : w' one = 1 := by rw [hw', run_lt _ _ _ hone, hw1]
    obtain ⟨i1, i2, i3, i4, i5⟩ := loop_spec hB as w' k' (stepR k a one rs nbs)
      (stepC k a one rs nbs :: qs) (2 * N + (w a).val) (by rw [hRlen, hl]) (by omega)
      (has'.mono (by omega)) (by rw [hglen] at s3; exact s3) hqs' (hnbs.mono (by omega)) hw1' hnb'
      hr' hq'
    rw [hRlen] at i2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [loopG]
      exact WF_append s1 (by rw [hglen]; exact i1)
    · simp only [loopG, List.length_append, hglen, List.length_cons]
      rw [← hk', i2]; ring
    · simp only [loopG, loopQ, List.length_append, hglen]
      rw [← hk']
      intro i hi
      have := i3 i hi
      omega
    · simp only [loopQ]
      rw [← hk', i4]; simp only [List.length_cons]; omega
    · simp only [loopG, loopQ]
      rw [run_append, ← hw', hglen, ← hk', i5]
      simp only [msbV]
      rw [msbV_congr (w := w') (w' := w) (fun i hi => by
        rw [hw', run_lt _ _ _ (has' i hi)])]

/-! ### The division circuit -/

/-- **Restoring division** of the word `as` by the `n`-bit word `bs` (`n = |bs|`) at the first free
wire `k`: the negated divisor on `k, …, k + n - 1`, the constants `1` on `k + n` and `0` on
`k + n + 1`, then one step per dividend wire from the top, the remainder starting at zero. -/
def udivG (k : ℕ) (as bs : List ℕ) : List Gt :=
  notW k bs ++ [.const 1, .const 0] ++
    loopG (k + bs.length + 2) (k + bs.length) (List.range' k bs.length)
      (List.replicate bs.length (k + bs.length + 1)) as.reverse

/-- The quotient wires of `udivG`, least significant first. -/
def udivQ (k : ℕ) (as bs : List ℕ) : List ℕ :=
  loopQ (k + bs.length + 2) (k + bs.length) (List.range' k bs.length)
    (List.replicate bs.length (k + bs.length + 1)) [] as.reverse

/-- **The division circuit.** For words on wires below `k` with divisor `B ≥ 1`, the quotient word
holds `⌊A / B⌋`; it has `|as|` wires and the circuit has `n + 2 + |as|(8n + 5)` gates. -/
theorem udiv_spec (w : ℕ → ZMod 2) {k : ℕ} {as bs : List ℕ} (has : Below k as) (hbs : Below k bs)
    (hB : 1 ≤ numW w bs) :
    WF k (udivG k as bs) ∧
      (udivG k as bs).length = bs.length + 2 + as.length * (8 * bs.length + 5) ∧
      Below (k + (udivG k as bs).length) (udivQ k as bs) ∧
      (udivQ k as bs).length = as.length ∧
      numW (run w k (udivG k as bs)) (udivQ k as bs) = numW w as / numW w bs := by
  set w0 := run w k (notW k bs ++ [.const 1, .const 0]) with hw0
  have hpre_len : (notW k bs ++ [Gt.const 1, Gt.const 0]).length = bs.length + 2 := by
    simp [notW_length]
  have hnot := notW_spec w k bs hbs
  have hw0n : numW w0 (List.range' k bs.length) =
      numW (run w k (notW k bs)) (List.range' k bs.length) := by
    rw [hw0, run_append, notW_length]
    exact numW_run _ _ (below_range' k bs.length)
  have hw0one : w0 (k + bs.length) = 1 := by
    rw [hw0, run_append, notW_length, run_cons_self]; rfl
  have hw0zero : w0 (k + bs.length + 1) = 0 := by
    rw [hw0, run_append, notW_length, run_cons, run_cons_self]; rfl
  have hnb : numW w0 (List.range' k bs.length) + numW w bs + 1 =
      2 ^ (List.replicate bs.length (k + bs.length + 1)).length := by
    rw [hw0n, List.length_replicate]; exact hnot
  have hr0 : numW w0 (List.replicate bs.length (k + bs.length + 1)) = 0 % numW w bs := by
    rw [numW_replicate_zero w0 hw0zero, Nat.zero_mod]
  have hq0 : numW w0 [] = 0 / numW w bs := by simp [numW]
  have hasr : Below (k + bs.length + 2) as.reverse := fun i hi => by
    have := has i (List.mem_reverse.1 hi); omega
  have hrep : Below (k + bs.length + 2) (List.replicate bs.length (k + bs.length + 1)) :=
    fun i hi => by rw [List.eq_of_mem_replicate hi]; omega
  obtain ⟨l1, l2, l3, l4, l5⟩ := loop_spec hB as.reverse w0 (k + bs.length + 2)
    (List.replicate bs.length (k + bs.length + 1)) [] 0 (by simp) (by omega) hasr hrep
    (fun i hi => by simp at hi) ((below_range' k bs.length).mono (by omega)) hw0one hnb hr0 hq0
  have hrun : run w k (udivG k as bs) = run w0 (k + bs.length + 2) (loopG (k + bs.length + 2)
      (k + bs.length) (List.range' k bs.length) (List.replicate bs.length (k + bs.length + 1))
      as.reverse) := by
    rw [udivG, run_append, ← hw0, hpre_len, ← Nat.add_assoc]
  rw [List.length_replicate, List.length_reverse] at l2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [udivG]
    refine WF_append (WF_append (notW_WF k bs hbs) (fun j hj => ?_)) ?_
    · match j, hj with
      | 0, _ => trivial
      | 1, _ => trivial
    · rw [hpre_len, ← Nat.add_assoc]; exact l1
  · rw [udivG, List.length_append, hpre_len, l2]
  · intro i hi
    have := l3 i hi
    rw [udivG, List.length_append, hpre_len]
    omega
  · rw [udivQ, l4]; simp
  · rw [hrun, udivQ, l5, msbV_congr (w := w0) (w' := w) (fun i hi => by
      rw [hw0, run_lt _ _ _ (has i (List.mem_reverse.1 hi))]), msbV_reverse]

/-! ### Integer square root -/

/-- **One digit of the integer square root**: if `Q = ⌊√P⌋` and `R = P - Q²`, then
`⌊√(4P + d)⌋ = 2Q + c` and `4P + d - ⌊√(4P + d)⌋² = 4R + d - c(4Q + 1)` with `c = [4Q + 1 ≤ 4R + d]`. -/
theorem sqrt_step {P d : ℕ} (hd : d < 4) :
    Nat.sqrt (4 * P + d) =
        (if 4 * Nat.sqrt P + 1 ≤ 4 * (P - Nat.sqrt P ^ 2) + d then 1 else 0) + 2 * Nat.sqrt P ∧
      4 * P + d - Nat.sqrt (4 * P + d) ^ 2 =
        (if 4 * Nat.sqrt P + 1 ≤ 4 * (P - Nat.sqrt P ^ 2) + d
          then 4 * (P - Nat.sqrt P ^ 2) + d - (4 * Nat.sqrt P + 1)
          else 4 * (P - Nat.sqrt P ^ 2) + d) := by
  have h1 := Nat.sqrt_le' P
  have h2 : P < (Nat.sqrt P + 1) ^ 2 := Nat.lt_succ_sqrt' P
  set Q := Nat.sqrt P with hQ
  have hR : P - Q ^ 2 + Q ^ 2 = P := Nat.sub_add_cancel h1
  set R := P - Q ^ 2 with hRdef
  have hR2 : R ≤ 2 * Q := by nlinarith
  split_ifs with hc
  · have hs : Nat.sqrt (4 * P + d) = 1 + 2 * Q := by
      symm; rw [Nat.eq_sqrt']; constructor <;> nlinarith
    refine ⟨hs, ?_⟩
    rw [hs]
    have e : (1 + 2 * Q) ^ 2 = 4 * Q ^ 2 + (4 * Q + 1) := by ring
    rw [e]; omega
  · have hs : Nat.sqrt (4 * P + d) = 0 + 2 * Q := by
      symm; rw [Nat.eq_sqrt']; constructor <;> nlinarith
    refine ⟨hs, ?_⟩
    rw [hs]
    have e : (0 + 2 * Q) ^ 2 = 4 * Q ^ 2 := by ring
    rw [e]; omega

/-- The pairs of a word, least significant first; the last pair of an odd word is padded by the
wire `z`. -/
def pairsOf (z : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [a] => [(a, z)]
  | a :: b :: as => (a, b) :: pairsOf z as

/-- The value of a list of pairs, least significant first. -/
def pval (w : ℕ → ZMod 2) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => ((w p.1).val + 2 * (w p.2).val) + 4 * pval w ps

theorem pval_pairsOf (w : ℕ → ZMod 2) {z : ℕ} (hz : w z = 0) :
    ∀ as : List ℕ, pval w (pairsOf z as) = numW w as
  | [] => rfl
  | [a] => by simp [pairsOf, pval, numW, hz]
  | a :: b :: as => by
    simp only [pairsOf, pval, numW]
    rw [pval_pairsOf w hz as]; ring

theorem pairsOf_length (z : ℕ) : ∀ as : List ℕ, (pairsOf z as).length = (as.length + 1) / 2
  | [] => rfl
  | [_] => by simp [pairsOf]
  | a :: b :: as => by simp only [pairsOf, List.length_cons, pairsOf_length z as]; omega

theorem pairsOf_mem (z : ℕ) : ∀ (as : List ℕ), ∀ p ∈ pairsOf z as, p.1 ∈ as ∧ (p.2 ∈ as ∨ p.2 = z)
  | [], p, hp => by simp [pairsOf] at hp
  | [a], p, hp => by simp [pairsOf] at hp; subst hp; simp
  | a :: b :: as, p, hp => by
    simp only [pairsOf, List.mem_cons] at hp
    rcases hp with h | h
    · subst h; simp
    · obtain ⟨h1, h2⟩ := pairsOf_mem z as p h
      refine ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1), ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2))
      · exact Or.inr h2

/-- The value of a list of pairs read from the most significant end, after the prefix `N`. -/
def msb4 (w : ℕ → ZMod 2) : List (ℕ × ℕ) → ℕ → ℕ
  | [], N => N
  | p :: ps, N => msb4 w ps (4 * N + ((w p.1).val + 2 * (w p.2).val))

theorem msb4_append (w : ℕ → ZMod 2) : ∀ (l₁ l₂ : List (ℕ × ℕ)) (N : ℕ),
    msb4 w (l₁ ++ l₂) N = msb4 w l₂ (msb4 w l₁ N)
  | [], _, _ => rfl
  | p :: l₁, l₂, N => by simp only [List.cons_append, msb4]; exact msb4_append w l₁ l₂ _

theorem msb4_reverse (w : ℕ → ZMod 2) : ∀ ps : List (ℕ × ℕ), msb4 w ps.reverse 0 = pval w ps
  | [] => rfl
  | p :: ps => by
    rw [List.reverse_cons, msb4_append, msb4_reverse w ps]
    simp only [msb4, pval]
    ring

theorem msb4_congr {w w' : ℕ → ZMod 2} : ∀ {ps : List (ℕ × ℕ)},
    (∀ p ∈ ps, w p.1 = w' p.1 ∧ w p.2 = w' p.2) → ∀ N, msb4 w ps N = msb4 w' ps N
  | [], _, _ => rfl
  | p :: ps, h, N => by
    simp only [msb4]
    rw [(h p List.mem_cons_self).1, (h p List.mem_cons_self).2]
    exact msb4_congr (fun q hq => h q (List.mem_cons_of_mem _ hq)) _

/-- The word `4Q + 1` of a square-root step, padded with zeros to the width `|rs| + 2`. -/
def sqT (one zr : ℕ) (rs qs : List ℕ) : List ℕ :=
  one :: zr :: (qs ++ List.replicate (rs.length - qs.length) zr)

/-- The carry of the step adder: the root digit `[4Q + 1 ≤ 4R + d]`. -/
def sqC (k lo hi one : ℕ) (rs : List ℕ) : ℕ :=
  addCarry (k + (rs.length + 2)) (lo :: hi :: rs) (List.range' k (rs.length + 2)) one

/-- The sum of the step adder, `4R + d - (4Q + 1)` modulo `2^{|rs|+2}`. -/
def sqS (k lo hi one : ℕ) (rs : List ℕ) : List ℕ :=
  addSum (k + (rs.length + 2)) (lo :: hi :: rs) (List.range' k (rs.length + 2)) one

/-- **A step of the square root** at the first free wire `k`, with the next two dividend wires
`lo, hi`: the negation of `4Q + 1`, the adder of `4R + d` and that negation with carry one, and the
multiplexer choosing the new remainder. -/
def sqStepG (k lo hi one zr : ℕ) (rs qs : List ℕ) : List Gt :=
  notW k (sqT one zr rs qs) ++
    (addW (k + (rs.length + 2)) (lo :: hi :: rs) (List.range' k (rs.length + 2)) one ++
      muxW (k + (rs.length + 2) + 5 * (rs.length + 2)) (sqC k lo hi one rs)
        ((sqS k lo hi one rs).take rs.length) ((lo :: hi :: rs).take rs.length))

/-- The new remainder word of a square-root step. -/
def sqStepR (k lo hi one : ℕ) (rs : List ℕ) : List ℕ :=
  muxOut (k + (rs.length + 2) + 5 * (rs.length + 2)) ((sqS k lo hi one rs).take rs.length)
    ((lo :: hi :: rs).take rs.length)

/-- The new root word: the digit, then the old root shifted up (its top wire dropped). -/
def sqStepQ (k lo hi one : ℕ) (rs qs : List ℕ) : List ℕ := sqC k lo hi one rs :: qs.dropLast

/-- **A step of the square root.** -/
theorem sq_step_spec (w : ℕ → ZMod 2) {k lo hi one zr : ℕ} {rs qs : List ℕ} {R Q : ℕ}
    (hlo : lo < k) (hhi : hi < k) (hone : one < k) (hzero : zr < k) (hrs : Below k rs)
    (hqs : Below k qs) (hw1 : w one = 1) (hw0 : w zr = 0) (hql : qs.length ≤ rs.length)
    (hq1 : 1 ≤ qs.length) (hR : numW w rs = R) (hQ : numW w qs = Q) (hRQ : R ≤ 2 * Q)
    (hQw : 4 * Q + 3 ≤ 2 ^ rs.length) (hQq : Q < 2 ^ (qs.length - 1)) :
    WF k (sqStepG k lo hi one zr rs qs) ∧
      (sqStepG k lo hi one zr rs qs).length = 9 * rs.length + 12 ∧
      Below (k + (sqStepG k lo hi one zr rs qs).length) (sqStepR k lo hi one rs) ∧
      Below (k + (sqStepG k lo hi one zr rs qs).length) (sqStepQ k lo hi one rs qs) ∧
      (sqStepR k lo hi one rs).length = rs.length ∧
      (sqStepQ k lo hi one rs qs).length = qs.length ∧
      numW (run w k (sqStepG k lo hi one zr rs qs)) (sqStepQ k lo hi one rs qs) =
        (if 4 * Q + 1 ≤ 4 * R + ((w lo).val + 2 * (w hi).val) then 1 else 0) + 2 * Q ∧
      numW (run w k (sqStepG k lo hi one zr rs qs)) (sqStepR k lo hi one rs) =
        (if 4 * Q + 1 ≤ 4 * R + ((w lo).val + 2 * (w hi).val)
          then 4 * R + ((w lo).val + 2 * (w hi).val) - (4 * Q + 1)
          else 4 * R + ((w lo).val + 2 * (w hi).val)) := by
  set d := (w lo).val + 2 * (w hi).val with hd
  have hlo2 : (w lo).val < 2 := ZMod.val_lt _
  have hhi2 : (w hi).val < 2 := ZMod.val_lt _
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  -- the word 4Q + 1
  have hTlen : (sqT one zr rs qs).length = rs.length + 2 := by simp [sqT]; omega
  have hTb : Below k (sqT one zr rs qs) := by
    intro i hi
    simp only [sqT, List.mem_cons, List.mem_append] at hi
    rcases hi with h | h | h | h
    · rw [h]; exact hone
    · rw [h]; exact hzero
    · exact hqs i h
    · rw [List.eq_of_mem_replicate h]; exact hzero
  have hTval : numW w (sqT one zr rs qs) = 4 * Q + 1 := by
    simp only [sqT, numW, numW_append, hw1, hw0, hval1, hval0, hQ,
      numW_replicate_zero w hw0]
    ring
  set w1 := run w k (notW k (sqT one zr rs qs)) with hw1def
  have hnot := notW_spec w k (sqT one zr rs qs) hTb
  rw [← hw1def, hTlen, hTval] at hnot
  set k1 := k + (rs.length + 2) with hk1
  have hXb : Below k1 (lo :: hi :: rs) := by
    intro i hi'
    simp only [List.mem_cons] at hi'
    rcases hi' with h | h | h
    · rw [h]; omega
    · rw [h]; omega
    · have := hrs i h; omega
  have hXk : Below k (lo :: hi :: rs) := by
    intro i hi'
    simp only [List.mem_cons] at hi'
    rcases hi' with h | h | h
    · rw [h]; exact hlo
    · rw [h]; exact hhi
    · exact hrs i h
  have hXval : numW w1 (lo :: hi :: rs) = 4 * R + d := by
    rw [numW_run w _ hXk]; simp only [numW, hR, hd]; ring
  have hXlen : (lo :: hi :: rs).length = (List.range' k (rs.length + 2)).length := by simp
  have hrb : Below k1 (List.range' k (rs.length + 2)) := below_range' k (rs.length + 2)
  set w2 := run w1 k1 (addW k1 (lo :: hi :: rs) (List.range' k (rs.length + 2)) one) with hw2def
  have hA := addW_spec w1 k1 (lo :: hi :: rs) (List.range' k (rs.length + 2)) one hXlen hXb hrb
    (by omega)
  rw [← hw2def, hXval, show w1 one = 1 by rw [hw1def, run_lt _ _ _ hone, hw1], hval1] at hA
  simp only [List.length_cons] at hA
  rw [← sqS, ← sqC] at hA
  set S := numW w2 (sqS k lo hi one rs) with hSdef
  set C := (w2 (sqC k lo hi one rs)).val with hCdef
  have hSlen : (sqS k lo hi one rs).length = rs.length + 2 := by
    rw [sqS, addSum_length _ _ _ _ hXlen]; simp
  have hSlt : S < 2 ^ (rs.length + 2) := by
    have := numW_lt w2 (sqS k lo hi one rs); rwa [hSlen] at this
  have hC2 : C < 2 := ZMod.val_lt _
  have hp2 : 2 ^ (rs.length + 2) = 4 * 2 ^ rs.length := by rw [pow_add]; ring
  have hd4 : d < 4 := by omega
  have hcase : (4 * Q + 1 ≤ 4 * R + d → C = 1 ∧ S = 4 * R + d - (4 * Q + 1)) ∧
      (¬ 4 * Q + 1 ≤ 4 * R + d → C = 0) := by
    constructor
    · intro hle
      have hC1 : C = 1 := by
        by_contra h
        have h0 : C = 0 := by omega
        rw [h0] at hA; omega
      refine ⟨hC1, ?_⟩
      rw [hC1] at hA; omega
    · intro hlt
      by_contra h
      have h1 : C = 1 := by omega
      rw [h1] at hA; omega
  set k2 := k1 + 5 * (rs.length + 2) with hk2
  have hlenA : (addW k1 (lo :: hi :: rs) (List.range' k (rs.length + 2)) one).length =
      5 * (rs.length + 2) := by rw [addW_length _ _ _ _ hXlen]; simp
  have hrun : run w k (sqStepG k lo hi one zr rs qs) = run w2 k2 (muxW k2 (sqC k lo hi one rs)
      ((sqS k lo hi one rs).take rs.length) ((lo :: hi :: rs).take rs.length)) := by
    rw [sqStepG, run_append, ← hw1def, notW_length, hTlen, run_append, ← hk1, ← hw2def, hlenA]
  have hCk : sqC k lo hi one rs < k2 := by
    rcases addCarry_mem k1 (lo :: hi :: rs) (List.range' k (rs.length + 2)) one with h | h
    · rw [sqC, ← hk1, h]; omega
    · rw [sqC, ← hk1]; rw [addW_length _ _ _ _ hXlen] at h; simp at h; omega
  have hSb : Below k2 ((sqS k lo hi one rs).take rs.length) := by
    intro i hi'
    have := addSum_lt k1 (lo :: hi :: rs) (List.range' k (rs.length + 2)) one hXlen i
      (List.mem_of_mem_take hi')
    simp at this; omega
  have hab : Below k2 ((lo :: hi :: rs).take rs.length) := fun i hi' => by
    have := hXb i (List.mem_of_mem_take hi'); omega
  have hlt1 : ((sqS k lo hi one rs).take rs.length).length =
      ((lo :: hi :: rs).take rs.length).length := by
    rw [List.length_take, List.length_take, hSlen]; simp only [List.length_cons]
  have hmux := muxW_spec w2 k2 (sqC k lo hi one rs) ((sqS k lo hi one rs).take rs.length)
    ((lo :: hi :: rs).take rs.length) hlt1 hSb hab hCk
  have hglen : (sqStepG k lo hi one zr rs qs).length = 9 * rs.length + 12 := by
    rw [sqStepG, List.length_append, List.length_append, notW_length, hTlen, hlenA,
      muxW_length _ _ _ _ hlt1, List.length_take, hSlen]
    have : min rs.length (rs.length + 2) = rs.length := by omega
    rw [this]; ring
  have hRlen : (sqStepR k lo hi one rs).length = rs.length := by
    rw [sqStepR, ← hk1, ← hk2, muxOut_length _ _ _ hlt1, List.length_take, hSlen]; omega
  refine ⟨?_, hglen, ?_, ?_, hRlen, ?_, ?_, ?_⟩
  · rw [sqStepG]
    refine WF_append (notW_WF k _ hTb) ?_
    rw [notW_length, hTlen, ← hk1]
    refine WF_append (addW_WF _ _ _ _ hXb hrb (by omega)) ?_
    rw [hlenA, ← hk2]
    exact muxW_WF _ _ _ _ hlt1 hSb hab hCk
  · intro i hi'
    rw [hglen]
    rw [sqStepR, ← hk1, ← hk2] at hi'
    have := muxOut_bound k2 _ _ i hi'
    rw [List.length_take, hSlen] at this
    have : min rs.length (rs.length + 2) = rs.length := by omega
    omega
  · intro i hi'
    rw [hglen]
    rcases List.mem_cons.1 hi' with h | h
    · rw [h]; omega
    · have := hqs i (List.mem_of_mem_dropLast h); omega
  · simp [sqStepQ]; omega
  · rw [hrun, sqStepQ, numW, run_lt _ _ _ hCk, ← hCdef]
    have hdl : numW (run w2 k2 (muxW k2 (sqC k lo hi one rs) ((sqS k lo hi one rs).take rs.length)
        ((lo :: hi :: rs).take rs.length))) qs.dropLast = Q := by
      rw [numW_run w2 _ (fun i hi' => by have := hqs i (List.mem_of_mem_dropLast hi'); omega),
        hw2def, numW_run w1 _ (fun i hi' => by have := hqs i (List.mem_of_mem_dropLast hi'); omega),
        hw1def, numW_run w _ (fun i hi' => hqs i (List.mem_of_mem_dropLast hi')),
        List.dropLast_eq_take, numW_take, hQ]
      exact Nat.mod_eq_of_lt hQq
    rw [hdl]
    by_cases hle : 4 * Q + 1 ≤ 4 * R + d
    · rw [ite_eq_left hle]; rw [(hcase.1 hle).1]
    · rw [ite_eq_right hle]; rw [hcase.2 hle]
  · rw [hrun, sqStepR, ← hk1, ← hk2, hmux, numW_take, numW_take]
    have hab0 : numW w2 (lo :: hi :: rs) = 4 * R + d := by
      rw [hw2def, numW_run w1 _ hXb, hXval]
    rw [hab0]
    by_cases hle : 4 * Q + 1 ≤ 4 * R + d
    · obtain ⟨hC1, hS1⟩ := hcase.1 hle
      have : w2 (sqC k lo hi one rs) = 1 := zmod2_eq_one_of_val hC1
      rw [ite_eq_left this, ite_eq_left hle, ← hSdef, hS1]
      exact Nat.mod_eq_of_lt (by omega)
    · have hC0 := hcase.2 hle
      have : w2 (sqC k lo hi one rs) ≠ 1 := zmod2_ne_one_of_val hC0
      rw [ite_eq_right this, ite_eq_right hle]
      exact Nat.mod_eq_of_lt (by omega)

/-- The gates of the square-root loop over the pairs from the top. -/
def sqLoopG : ℕ → ℕ → ℕ → List ℕ → List ℕ → List (ℕ × ℕ) → List Gt
  | _, _, _, _, _, [] => []
  | k, one, zr, rs, qs, p :: ps =>
    sqStepG k p.1 p.2 one zr rs qs ++
      sqLoopG (k + (9 * rs.length + 12)) one zr (sqStepR k p.1 p.2 one rs)
        (sqStepQ k p.1 p.2 one rs qs) ps

/-- The root wires of the square-root loop. -/
def sqLoopQ : ℕ → ℕ → ℕ → List ℕ → List ℕ → List (ℕ × ℕ) → List ℕ
  | _, _, _, _, qs, [] => qs
  | k, one, zr, rs, qs, p :: ps =>
    sqLoopQ (k + (9 * rs.length + 12)) one zr (sqStepR k p.1 p.2 one rs)
      (sqStepQ k p.1 p.2 one rs qs) ps

theorem two_pow_sq (s : ℕ) : (2 ^ s) ^ 2 = 4 ^ s := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- **The square-root loop.** If the root word holds `⌊√P⌋` and the remainder word
`P - ⌊√P⌋²` with `P < 4^s`, then after the steps on the remaining pairs (`s + |ps|` the width of the
root word) the root word holds the square root of the whole number. -/
theorem sq_loop_spec {one zr : ℕ} : ∀ (ps : List (ℕ × ℕ)) (w : ℕ → ZMod 2) (k : ℕ)
    (rs qs : List ℕ) (P s : ℕ),
    one < k → zr < k → (∀ p ∈ ps, p.1 < k ∧ p.2 < k) → Below k rs → Below k qs →
    w one = 1 → w zr = 0 → rs.length = qs.length + 1 → s + ps.length = qs.length →
    P < 4 ^ s → numW w qs = Nat.sqrt P → numW w rs = P - Nat.sqrt P ^ 2 →
    WF k (sqLoopG k one zr rs qs ps) ∧
      (sqLoopG k one zr rs qs ps).length = ps.length * (9 * rs.length + 12) ∧
      Below (k + (sqLoopG k one zr rs qs ps).length) (sqLoopQ k one zr rs qs ps) ∧
      (sqLoopQ k one zr rs qs ps).length = qs.length ∧
      numW (run w k (sqLoopG k one zr rs qs ps)) (sqLoopQ k one zr rs qs ps) =
        Nat.sqrt (msb4 w ps P)
  | [], w, k, rs, qs, P, s, _, _, _, _, hqs, _, _, _, _, _, hq, _ => by
    refine ⟨fun j hj => by simp [sqLoopG] at hj, by simp [sqLoopG], ?_, by simp [sqLoopQ], ?_⟩
    · simpa [sqLoopG, sqLoopQ] using hqs
    · simp [sqLoopG, sqLoopQ, run, msb4, hq]
  | p :: ps, w, k, rs, qs, P, s, hone, hzero, hps, hrs, hqs, hw1, hw0, hlen, hs, hP, hq, hr => by
    obtain ⟨hp1, hp2⟩ := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, q.1 < k ∧ q.2 < k := fun q hq' => hps q (List.mem_cons_of_mem _ hq')
    simp only [List.length_cons] at hs
    set Q := Nat.sqrt P with hQdef
    have h1 := Nat.sqrt_le' P
    have h2 : P < (Nat.sqrt P + 1) ^ 2 := Nat.lt_succ_sqrt' P
    rw [← hQdef] at h1 h2
    have hRQ : P - Q ^ 2 ≤ 2 * Q := by
      have := Nat.sub_add_cancel h1; nlinarith
    have hQs : Q < 2 ^ s := by rw [hQdef, Nat.sqrt_lt', two_pow_sq]; exact hP
    have hsq : 2 ^ s ≤ 2 ^ (qs.length - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hQq : Q < 2 ^ (qs.length - 1) := lt_of_lt_of_le hQs hsq
    have hpw : 4 * 2 ^ (qs.length - 1) = 2 ^ rs.length := by
      rw [hlen, show qs.length + 1 = (qs.length - 1) + 2 by omega, pow_add]; ring
    have hQw : 4 * Q + 3 ≤ 2 ^ rs.length := by omega
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := sq_step_spec w hp1 hp2 hone hzero hrs hqs hw1 hw0
      (by omega) (by omega) hr hq hRQ hQw hQq
    set w' := run w k (sqStepG k p.1 p.2 one zr rs qs) with hw'
    set k' := k + (9 * rs.length + 12) with hk'
    have hd4 : (w p.1).val + 2 * (w p.2).val < 4 := by
      have := ZMod.val_lt (w p.1); have := ZMod.val_lt (w p.2); omega
    obtain ⟨t1, t2⟩ := sqrt_step (P := P) hd4
    rw [← hQdef] at t1 t2
    have hq' : numW w' (sqStepQ k p.1 p.2 one rs qs) =
        Nat.sqrt (4 * P + ((w p.1).val + 2 * (w p.2).val)) := by rw [hw', s7, t1]
    have hr' : numW w' (sqStepR k p.1 p.2 one rs) =
        4 * P + ((w p.1).val + 2 * (w p.2).val) -
          Nat.sqrt (4 * P + ((w p.1).val + 2 * (w p.2).val)) ^ 2 := by rw [hw', s8, t2]
    have hP' : 4 * P + ((w p.1).val + 2 * (w p.2).val) < 4 ^ (s + 1) := by
      rw [pow_succ]; omega
    obtain ⟨i1, i2, i3, i4, i5⟩ := sq_loop_spec (one := one) (zr := zr) ps w' k'
      (sqStepR k p.1 p.2 one rs)
      (sqStepQ k p.1 p.2 one rs qs) (4 * P + ((w p.1).val + 2 * (w p.2).val)) (s + 1)
      (by omega) (by omega) (fun q hq' => by have := hps' q hq'; omega)
      (by rw [s2] at s3; exact s3) (by rw [s2] at s4; exact s4)
      (by rw [hw', run_lt _ _ _ hone, hw1]) (by rw [hw', run_lt _ _ _ hzero, hw0])
      (by rw [s5, s6, hlen]) (by rw [s6]; omega) hP' hq' hr'
    rw [s5] at i2
    rw [s6] at i4
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [sqLoopG]
      exact WF_append s1 (by rw [s2]; exact i1)
    · simp only [sqLoopG, List.length_append, s2, List.length_cons]
      rw [← hk', i2]; ring
    · simp only [sqLoopG, sqLoopQ, List.length_append, s2]
      rw [← hk']
      intro i hi
      have := i3 i hi
      omega
    · simp only [sqLoopQ]
      rw [← hk', i4]
    · simp only [sqLoopG, sqLoopQ]
      rw [run_append, ← hw', s2, ← hk', i5]
      simp only [msb4]
      rw [msb4_congr (w := w') (w' := w) (fun q hq' => by
        have := hps' q hq'
        exact ⟨by rw [hw', run_lt _ _ _ this.1], by rw [hw', run_lt _ _ _ this.2]⟩)]

/-! ### The square-root circuit -/

/-- **The integer square root** of the word `as` at the first free wire `k`: the constants `1` on
`k` and `0` on `k + 1`, then one step per pair of wires from the top, with a root word of
`m = ⌈|as|/2⌉` wires and a remainder word of `m + 1` wires, both starting at zero. -/
def usqrtG (k : ℕ) (as : List ℕ) : List Gt :=
  [.const 1, .const 0] ++
    sqLoopG (k + 2) k (k + 1) (List.replicate ((as.length + 1) / 2 + 1) (k + 1))
      (List.replicate ((as.length + 1) / 2) (k + 1)) (pairsOf (k + 1) as).reverse

/-- The root wires of `usqrtG`, least significant first. -/
def usqrtQ (k : ℕ) (as : List ℕ) : List ℕ :=
  sqLoopQ (k + 2) k (k + 1) (List.replicate ((as.length + 1) / 2 + 1) (k + 1))
    (List.replicate ((as.length + 1) / 2) (k + 1)) (pairsOf (k + 1) as).reverse

/-- **The square-root circuit.** For a word on wires below `k`, the root word holds `⌊√A⌋`; it has
`m = ⌈|as|/2⌉` wires and the circuit has `2 + m(9m + 21)` gates. -/
theorem usqrt_spec (w : ℕ → ZMod 2) {k : ℕ} {as : List ℕ} (has : Below k as) :
    WF k (usqrtG k as) ∧
      (usqrtG k as).length = 2 + (as.length + 1) / 2 * (9 * ((as.length + 1) / 2) + 21) ∧
      Below (k + (usqrtG k as).length) (usqrtQ k as) ∧
      (usqrtQ k as).length = (as.length + 1) / 2 ∧
      numW (run w k (usqrtG k as)) (usqrtQ k as) = Nat.sqrt (numW w as) := by
  set m := (as.length + 1) / 2 with hm
  set w0 := run w k [.const 1, .const 0] with hw0
  have hw0one : w0 k = 1 := by rw [hw0, run_cons_self]; rfl
  have hw0zero : w0 (k + 1) = 0 := by rw [hw0, run_cons, run_cons_self]; rfl
  have hps : ∀ p ∈ (pairsOf (k + 1) as).reverse, p.1 < k + 2 ∧ p.2 < k + 2 := by
    intro p hp
    obtain ⟨h1, h2⟩ := pairsOf_mem (k + 1) as p (List.mem_reverse.1 hp)
    refine ⟨by have := has _ h1; omega, ?_⟩
    rcases h2 with h2 | h2
    · have := has _ h2; omega
    · omega
  have hrep : ∀ n, Below (k + 2) (List.replicate n (k + 1)) := fun n i hi => by
    rw [List.eq_of_mem_replicate hi]; omega
  obtain ⟨l1, l2, l3, l4, l5⟩ := sq_loop_spec (pairsOf (k + 1) as).reverse w0 (k + 2)
    (List.replicate (m + 1) (k + 1)) (List.replicate m (k + 1)) 0 0 (by omega) (by omega) hps
    (hrep _) (hrep _) hw0one hw0zero (by simp) (by simp [pairsOf_length, hm]) (by norm_num)
    (by rw [numW_replicate_zero w0 hw0zero]; simp)
    (by rw [numW_replicate_zero w0 hw0zero]; simp)
  rw [List.length_replicate, List.length_reverse, pairsOf_length, ← hm] at l2
  rw [List.length_replicate] at l4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [usqrtG, ← hm]
    refine WF_append (fun j hj => ?_) l1
    match j, hj with
    | 0, _ => trivial
    | 1, _ => trivial
  · rw [usqrtG, ← hm, List.length_append, l2]; simp only [List.length_cons, List.length_nil]; ring
  · intro i hi
    rw [usqrtQ, ← hm] at hi
    have := l3 i hi
    rw [usqrtG, ← hm, List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega
  · rw [usqrtQ, ← hm, l4]
  · rw [usqrtG, usqrtQ, ← hm, run_append, ← hw0]
    simp only [List.length_cons, List.length_nil]
    rw [l5]
    congr 1
    rw [msb4_reverse, pval_pairsOf w0 hw0zero, numW_run w _ has]

end XC

end Refined

end LinearQuerySynthesis
