import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G5Prog

set_option autoImplicit false

/-!
* `horner_eq`: `g` Horner steps on the base-`L` digits of `i < L^g`, least significant first, give
  `V r^g + wordRank r (unrank letters 0 g i)` (the public word of `PublicWalk.unrank`, its first letter
  the least significant base-`r` digit);
* `encCode_natBits`: the bits written for `natBits K V` are `V / 2^t % 2`, `t < K`;
* `seedsAt_lt`, `seedsAt_ge`, `flatten_getD`: the seeds of depth `j` on the flattened tape;
* `tblL_getD`: the public table;
* `letter_eq`: the letters of `SampledCodes.alphabet`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SampleTwin

/-! ### Letters -/

/-- The size of the alphabet of `m` qubits. -/
def alen (m : ℕ) : ℕ := if m < 2 then 1 else 11 * (m - 1)

theorem alphabet_length (m : ℕ) : (SampledCodes.alphabet m).length = alen m := by
  unfold SampledCodes.alphabet alen
  split_ifs <;> simp

theorem alen_pos (m : ℕ) : 0 < alen m := by
  unfold alen; split_ifs <;> omega

/-- The letter of digit `d`. -/
def letter (m d : ℕ) : ℕ := (SampledCodes.alphabet m)[d]?.getD 0

theorem letter_eq (m d : ℕ) (hd : d < alen m) :
    letter m d = if m < 2 then 0 else SampledCodes.slot d := by
  unfold letter SampledCodes.alphabet
  by_cases h : m < 2
  · have hd0 : d = 0 := by unfold alen at hd; rw [ite_eq_left h] at hd; omega
    subst hd0; simp [h]
  · unfold alen at hd; rw [ite_eq_right h] at hd
    simp [h, hd]

theorem slot_lt (m d : ℕ) (hd : d < 11 * (m - 1)) : SampledCodes.slot d < GateFields.radix m := by
  unfold SampledCodes.slot GateFields.radix
  have : d / 11 < m - 1 := by omega
  split_ifs <;> omega

theorem letter_lt (m d : ℕ) (hd : d < alen m) : letter m d < GateFields.radix m := by
  rw [letter_eq m d hd]
  split_ifs with h
  · unfold GateFields.radix; omega
  · unfold alen at hd; rw [ite_eq_right h] at hd; exact slot_lt m d hd

/-! ### Horner steps -/

/-- `g` Horner steps: digit `i % L` (least significant first), `V ← V r + f digit`. -/
def hornerV (L r : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, V => V
  | g + 1, i, V => hornerV L r f g (i / L) (V * r + f (i % L))

theorem unrank_snoc (letters : List ℕ) (hL : 0 < letters.length) : ∀ (g i : ℕ),
    i < letters.length ^ (g + 1) →
    PublicWalk.unrank letters 0 (g + 1) i =
      PublicWalk.unrank letters 0 g (i / letters.length) ++ [letters[i % letters.length]?.getD 0]
  | 0, i, hi => by
    simp only [PublicWalk.unrank, pow_zero, Nat.div_one, List.nil_append]
    rw [Nat.mod_eq_of_lt (by simpa using hi)]
  | g + 1, i, hi => by
    have hL' : 0 < letters.length ^ (g + 1) := by positivity
    have e1 : i % letters.length ^ (g + 1) / letters.length = i / letters.length % letters.length ^ g := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have e2 : i % letters.length ^ (g + 1) % letters.length = i % letters.length := by
      rw [pow_succ', Nat.mod_mul_right_mod]
    have e3 : i / letters.length ^ (g + 1) = i / letters.length / letters.length ^ g := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    conv_lhs => rw [PublicWalk.unrank]
    rw [unrank_snoc letters hL g _ (Nat.mod_lt _ hL'), e1, e2]
    conv_rhs => rw [PublicWalk.unrank]
    simp only [e3, List.cons_append]

theorem wordRank_snoc (r : ℕ) : ∀ (xs : List ℕ) (y : ℕ),
    Screen.wordRank r (xs ++ [y]) = Screen.wordRank r xs + r ^ xs.length * y
  | [], y => by simp [Screen.wordRank]
  | x :: xs, y => by
    simp only [List.cons_append, Screen.wordRank, wordRank_snoc r xs y, List.length_cons, pow_succ]
    ring

theorem horner_eq (letters : List ℕ) (hL : 0 < letters.length) (r : ℕ) : ∀ (g i V : ℕ),
    i < letters.length ^ g →
    hornerV letters.length r (fun d => letters[d]?.getD 0) g i V =
      V * r ^ g + Screen.wordRank r (PublicWalk.unrank letters 0 g i)
  | 0, i, V, _ => by simp [hornerV, PublicWalk.unrank, Screen.wordRank]
  | g + 1, i, V, hi => by
    have hi' : i / letters.length < letters.length ^ g := by
      rw [Nat.div_lt_iff_lt_mul hL, ← pow_succ]; exact hi
    rw [hornerV, horner_eq letters hL r g _ _ hi', unrank_snoc letters hL g i hi, wordRank_snoc,
      PublicWalk.unrank_length]
    ring

/-- The Horner value is below `r^g` when the letters are below `r` and `V = 0`. -/
theorem hornerV_lt (L r : ℕ) (f : ℕ → ℕ) (hf : ∀ d < L, f d < r) (hL : 0 < L) : ∀ (g i V : ℕ),
    V < r ^ 0 * (V + 1) → hornerV L r f g i V < r ^ g * (V + 1)
  | 0, i, V, _ => by simp [hornerV]
  | g + 1, i, V, _ => by
    have h1 := hornerV_lt L r f hf hL g (i / L) (V * r + f (i % L)) (by simp)
    rw [hornerV]
    have h2 : f (i % L) < r := hf _ (Nat.mod_lt _ hL)
    calc hornerV L r f g (i / L) (V * r + f (i % L)) < r ^ g * (V * r + f (i % L) + 1) := h1
      _ ≤ r ^ g * (V * r + r) := Nat.mul_le_mul_left _ (by omega)
      _ = r ^ (g + 1) * (V + 1) := by ring

/-! ### Bits -/

theorem encCode_natBits (K V : ℕ) :
    encCode (natBits K V) = (List.range K).map fun t => ((V / 2 ^ t % 2 : ℕ) : ℤ) := by
  apply List.ext_getElem
  · simp [encCode]
  · intro n h1 h2
    simp only [encCode, List.getElem_map, List.getElem_finRange, List.getElem_range, natBits_eq_fast,
      natBitsFast, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (V / 2 ^ n) with h | h
    · simp [h]
    · simp [h]; rfl

/-! ### The tape -/

theorem seedsAt_ge : ∀ (tape : Pipeline.SeedPrefix) (j : ℕ), tape.length ≤ j →
    SampledCodeBank.seedsAt tape j = []
  | [], _, _ => rfl
  | xs :: p, j, h => by
    simp only [List.length_cons] at h
    rw [SampledCodeBank.seedsAt, ite_eq_right (by omega), seedsAt_ge p j (by omega)]

theorem seedsAt_lt : ∀ (tape : Pipeline.SeedPrefix) (j : ℕ), j < tape.length →
    SampledCodeBank.seedsAt tape j = tape.getD (tape.length - 1 - j) []
  | [], _, h => absurd h (by simp)
  | xs :: p, j, h => by
    simp only [List.length_cons] at h
    rw [SampledCodeBank.seedsAt]
    by_cases hj : j = p.length
    · rw [ite_eq_left hj]; simp [hj]
    · rw [ite_eq_right hj, seedsAt_lt p j (by omega)]
      simp only [List.length_cons]
      rw [show p.length + 1 - 1 - j = (p.length - 1 - j) + 1 by omega]
      simp

theorem flatten_length (R : ℕ) : ∀ (tape : List (List ℕ)), (∀ w ∈ tape, w.length = R) →
    tape.flatten.length = tape.length * R
  | [], _ => by simp
  | w :: p, h => by
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      h w (by simp), flatten_length R p (fun v hv => h v (by simp [hv]))]
    ring

theorem flatten_getD (R : ℕ) : ∀ (tape : List (List ℕ)), (∀ w ∈ tape, w.length = R) →
    ∀ q s, q < tape.length → s < R → tape.flatten.getD (q * R + s) 0 = (tape.getD q []).getD s 0
  | [], _, q, s, hq, _ => absurd hq (by simp)
  | w :: p, h, q, s, hq, hs => by
    have hw : w.length = R := h w (by simp)
    simp only [List.flatten_cons]
    cases q with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getD_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    | succ q =>
      simp only [List.length_cons] at hq
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hw]; nlinarith),
        ← List.getD_eq_getElem?_getD, hw, show (q + 1) * R + s - R = q * R + s by
          rw [Nat.succ_mul]; omega,
        flatten_getD R p (fun v hv => h v (by simp [hv])) q s (by omega) hs]
      simp

/-! ### The public table -/

/-- The public table as a list of naturals. -/
def tblL (J : ℕ) (ms gs : ℕ → ℕ) : List ℕ := (List.range J).flatMap fun i => [ms i, gs i]

theorem tblL_length (J : ℕ) (ms gs : ℕ → ℕ) : (tblL J ms gs).length = 2 * J := by
  induction J with
  | zero => simp [tblL]
  | succ J ih =>
    simp only [tblL, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    simp [ih]; ring

theorem tblL_getD (J : ℕ) (ms gs : ℕ → ℕ) (i : ℕ) (hi : i < J) :
    (tblL J ms gs).getD (2 * i) 0 = ms i ∧ (tblL J ms gs).getD (2 * i + 1) 0 = gs i := by
  induction J with
  | zero => omega
  | succ J ih =>
    have hl := tblL_length J ms gs
    simp only [tblL, List.range_succ, List.flatMap_append] at hl ⊢
    by_cases h : i < J
    · obtain ⟨a, b⟩ := ih h
      simp only [tblL] at a b
      refine ⟨?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, a]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, b]
    · have : i = J := by omega
      subst this
      refine ⟨?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [hl]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        simp [hl, show 2 * i + 1 - 2 * i = 1 by omega]

end SampleTwin

end RandomSubcubic

end LinearQuerySynthesis
