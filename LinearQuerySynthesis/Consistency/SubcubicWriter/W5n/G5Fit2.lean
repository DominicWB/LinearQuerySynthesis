import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G5Fit1

set_option autoImplicit false

/-! Supporting definitions and lemmas (`seedBody_fits_iff`, `seedLoop_fits`, `sm_cases`, `slot_sm_lt`, `radix_pos`, `presentP2_fits`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SampleTwin

open IBC IBC.LP TW5 G5Iter

theorem seedBody_fits_iff (Z : ℕ) (env : List ℤ) (hl : env.length = 20) (Bq M g L r s K base : ℕ)
    (hb : env.getD 5 0 = (base : ℤ)) (h19 : env.getD 19 0 = (Bq : ℤ)) (h17 : env.getD 17 0 = (M : ℤ))
    (h1 : env.getD 1 0 = (g : ℤ)) (h11 : env.getD 11 0 = (L : ℤ)) (h14 : env.getD 14 0 = (r : ℤ))
    (h7 : env.getD 7 0 = (s : ℤ)) (h3 : env.getD 3 0 = (K : ℤ)) (c : ℕ) (m' : Mem) :
    seedBody.Fits Z (env ++ [(c : ℤ)]) m' ↔
      (((base + c : ℕ) : ℤ)).natAbs < 2 ^ Z ∧ seedStep.Fits Z (sArgs Bq M g L r s K (base + c)) m' := by
  simp only [seedBody, av, LProg.Fits, Op.app, ev_var]
  rw [getD_snoc_of_lt (by omega), hb, getD_snoc_of_eq (by omega), add_cast,
    fits_call (by simp [hl]) (by simp) (by simp [Atom.WS])]
  simp only [argVals, List.map_cons, List.map_nil, ev_var]
  rw [getD_snoc2_lt (by omega), getD_snoc2_lt (by omega), getD_snoc2_lt (by omega), getD_snoc2_lt (by omega),
    getD_snoc2_lt (by omega), getD_snoc2_lt (by omega), getD_snoc2_lt (by omega),
    getD_snoc_of_eq (by simp [hl]), h19, h17, h1, h11, h14, h7, h3]
  rfl

theorem seedLoop_fits (Z : ℕ) (env : List ℤ) (hl : env.length = 20) (Bq M g L r s K base R : ℕ) (hs : s ≤ 1)
    (hL : 0 < L) (hr : 1 ≤ r) (hsl : ∀ d < L, s * SampledCodes.slot d < r) (hR : env.getD 2 0 = (R : ℤ))
    (hb : env.getD 5 0 = (base : ℤ)) (h19 : env.getD 19 0 = (Bq : ℤ)) (h17 : env.getD 17 0 = (M : ℤ))
    (h1 : env.getD 1 0 = (g : ℤ)) (h11 : env.getD 11 0 = (L : ℤ)) (h14 : env.getD 14 0 = (r : ℤ))
    (h7 : env.getD 7 0 = (s : ℤ)) (h3 : env.getD 3 0 = (K : ℤ)) (seeds : ℕ → ℕ) (b Hp : List ℤ)
    (hseed : ∀ c < R, base + c < Hp.length ∧ Hp.getD (base + c) 0 = ((seeds c : ℕ) : ℤ))
    (hsv : ∀ c < R, seeds c < 2 ^ Z) (hlen : Hp.length + R * (2 + 2 * g + K) + 2 < 2 ^ Z)
    (hbl : b.length + R * K < 2 ^ Z) (hrg : r ^ g < 2 ^ Z) (hZ : 16 ≤ 2 ^ Z) :
    seedLoop.Fits Z env ⟨b, Hp⟩ := by
  simp only [seedLoop, av, LProg.Fits, ev_var, hR, Int.toNat_natCast]
  obtain ⟨-, -, a3⟩ := iter_inv (fun c m' => seedBody.run (env ++ [(c : ℤ)]) m')
    (fun c m' => seedBody.Fits Z (env ++ [(c : ℤ)]) m')
    (fun c m' => ∃ X, m'.heap = Hp ++ X ∧ X.length = c * (2 + 2 * g + K) ∧ m'.buf.length = b.length + c * K)
    (fun c => bitsOf K (seedVal Bq M g L r s (seeds c))) R
    (fun c m' hc hP => by
      rcases m' with ⟨bf, hq⟩
      obtain ⟨X, hX, hXl, hbf⟩ := hP
      simp only at hX hbf
      have hrd : hq.getD (base + c) 0 = ((seeds c : ℕ) : ℤ) := by
        rw [hX, getD_append_lt (hseed c hc).1]; exact (hseed c hc).2
      have hql : hq.length = Hp.length + c * (2 + 2 * g + K) := by rw [hX, List.length_append, hXl]
      obtain ⟨H', hH', he⟩ := seedStep_run Bq M g L r s K (base + c) (seeds c) hs hL hq bf hrd
      have hrun := seedBody_run env hl Bq M g L r s K base hb h19 h17 h1 h11 h14 h7 h3 c ⟨bf, hq⟩
      have hcR : c * (2 + 2 * g + K) + (2 + 2 * g + K) ≤ R * (2 + 2 * g + K) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
      have hcK : c * K + K ≤ R * K := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
      refine ⟨?_, ?_, ?_⟩
      · rw [hrun, he]
      · rw [hrun, he]
        obtain ⟨t, ht⟩ := run_hprefix seedStep (sArgs Bq M g L r s K (base + c)) ⟨bf, hq⟩
        rw [he] at ht
        simp only at ht
        refine ⟨X ++ t, by rw [ht, hX, List.append_assoc], ?_, ?_⟩
        · have := congrArg List.length ht
          simp only [List.length_append] at this
          rw [List.length_append, hXl]; rw [hH', hql] at this
          rw [show (c + 1) * (2 + 2 * g + K) = c * (2 + 2 * g + K) + (2 + 2 * g + K) by ring]; omega
        · simp only [List.length_append, bitsOf, List.length_map, List.length_range, hbf]
          rw [show (c + 1) * K = c * K + K by ring]; omega
      · rw [seedBody_fits_iff Z env hl Bq M g L r s K base hb h19 h17 h1 h11 h14 h7 h3]
        refine ⟨by simp; have := (hseed c hc).1; omega, ?_⟩
        exact seedStep_fits Z Bq M g L r s K (base + c) (seeds c) hs hL hr hsl hq bf hrd
          (by rw [hX]; simp; have := (hseed c hc).1; omega) (hsv c hc) (by omega) (by omega) hrg hZ)
    R 0 ⟨b, Hp⟩ (by omega) ⟨[], by simp⟩
  exact a3

theorem sm_cases (m : ℕ) : (m < 2 ∧ sm m = 0) ∨ (2 ≤ m ∧ sm m = 1) := by
  unfold sm; by_cases h : m < 2
  · left; simp [h]
  · right; simp [h]; omega

theorem slot_sm_lt (m d : ℕ) (hd : d < alen m) : sm m * SampledCodes.slot d < GateFields.radix m := by
  have := letter_lt m d hd
  rw [letter_eq m d hd] at this
  unfold sm
  split_ifs at this ⊢ with h
  · simpa using this
  · simpa using this

theorem radix_pos (m : ℕ) : 1 ≤ GateFields.radix m := by unfold GateFields.radix; omega

theorem presentP2_fits (Z m g R K P₂ base : ℕ) (seeds : ℕ → ℕ) (Hh b : List ℤ)
    (hseed : ∀ c < R, base + c < Hh.length ∧ Hh.getD (base + c) 0 = ((seeds c : ℕ) : ℤ))
    (hsv : ∀ c < R, seeds c < 2 ^ Z) (hm : 11 * m + 16 < 2 ^ Z) (hLg : alen m ^ g < 2 ^ Z)
    (hrg : GateFields.radix m ^ g < 2 ^ Z) (hP₂ : P₂ < 2 ^ Z)
    (hlen : Hh.length + g + 1 + R * (2 + 2 * g + K) + 2 < 2 ^ Z) (hbl : b.length + 1 + R * K < 2 ^ Z)
    (hZ : 16 ≤ 2 ^ Z) :
    presentP2.Fits Z (pArgs m g R K P₂ base) ⟨b, Hh⟩ := by
  have hal : 1 ≤ alen m := alen_pos m
  have hpow : ∀ j ≤ g, alen m ^ j < 2 ^ Z := fun j hj =>
    lt_of_le_of_lt (Nat.pow_le_pow_right hal hj) hLg
  have hdiv : P₂ / alen m ^ g * alen m ^ g ≤ P₂ := Nat.div_mul_le_self _ _
  have hdiv' : P₂ / alen m ^ g ≤ P₂ := Nat.div_le_self _ _
  have hMl : alen m ^ g ≤ alen m ^ g := le_refl _
  have hal' : alen m ≤ 11 * m + 1 := by unfold alen; split_ifs <;> omega
  have hrl : GateFields.radix m ≤ 9 * m + 1 := by unfold GateFields.radix; omega
  rw [presentP2_eq]
  simp only [pArgs, av, al, LProg.Fits, LProg.run, Op.app, ev_var, ev_lit, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ, sm_int, alen_int', radix_int']
  rw [fits_call (by simp) (by simp) (by simp [Atom.WS]), run_call (by simp) (by simp) (by simp [Atom.WS])]
  simp only [argVals, List.map_cons, List.map_nil, ev_var, List.getD_cons_zero, List.getD_cons_succ]
  rw [powP_run]
  dsimp only
  simp only [top_range_map]
  simp only [div_cast, mul_cast, Int.natAbs_natCast, List.length_append, List.length_map, List.length_range]
  have hc : ((m : ℤ) < 2) ↔ m < 2 := by omega
  have hrp := radix_pos m
  rcases sm_cases m with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h2, hc, h1, ↓reduceIte] <;>
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    powP_fits Z (alen m) g Hh _ (by omega) hpow, by omega, by omega, by omega, by omega, ?_⟩ <;>
  apply seedLoop_fits Z _ (by simp) (P₂ / alen m ^ g * alen m ^ g) (alen m ^ g) g (alen m)
    (GateFields.radix m) (sm m) K base R (sm_le m) (alen_pos m) (radix_pos m) (slot_sm_lt m)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [h2]) (by simp) seeds _ _
    (fun c hc => ⟨by simp; have := (hseed c hc).1; omega,
      by rw [getD_append_lt (hseed c hc).1]; exact (hseed c hc).2⟩)
    hsv (by simp; omega) (by simp; omega) hrg hZ

theorem levelStep_fits (Z J K R t aT aW P₂ i m g : ℕ) (hi : i < J) (seeds : ℕ → ℕ) (Hh b : List ℤ)
    (hm : Hh.getD (aW + 2 * i) 0 = (m : ℤ)) (hg : Hh.getD (aW + 2 * i + 1) 0 = (g : ℤ))
    (haddr : aW + 2 * i + 1 < Hh.length)
    (hseed : J - i - 1 < t → ∀ c < R, aT + (t - 1 - (J - i - 1)) * R + c < Hh.length ∧
      Hh.getD (aT + (t - 1 - (J - i - 1)) * R + c) 0 = ((seeds c : ℕ) : ℤ))
    (hbase : J - i - 1 < t → aT + (t - 1 - (J - i - 1)) * R ≤ Hh.length)
    (hsv : ∀ c < R, seeds c < 2 ^ Z) (hmZ : 11 * m + 16 < 2 ^ Z) (hLg : alen m ^ g < 2 ^ Z)
    (hrg : GateFields.radix m ^ g < 2 ^ Z) (hP₂ : P₂ < 2 ^ Z)
    (hlen : Hh.length + g + 1 + R * (2 + 2 * g + K) + 2 < 2 ^ Z) (hbl : b.length + 1 + R * K < 2 ^ Z)
    (hJ : J < 2 ^ Z) (ht : t < 2 ^ Z) (hZ : 16 ≤ 2 ^ Z) :
    levelStep.Fits Z (lArgs J K R t aT aW P₂ i) ⟨b, Hh⟩ := by
  have hj : ((J : ℤ) - (i : ℤ) - 1) = ((J - i - 1 : ℕ) : ℤ) := by omega
  simp only [levelStep, lArgs, av, al, LProg.Fits, Op.app, ev_var, ev_lit, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ, idx_cast, idx_cast1, hm, hg, hj, Nat.cast_lt]
  by_cases h : J - i - 1 < t
  · have ht' : ((t : ℤ) - 1 - ((J - i - 1 : ℕ) : ℤ)) = ((t - 1 - (J - i - 1) : ℕ) : ℤ) := by omega
    have hb := hbase h
    simp only [h, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, ht', mul_cast, add_cast]
    rw [fits_call (by simp) (by simp) (by simp [Atom.WS])]
    simp only [argVals, List.map_cons, List.map_nil, ev_var, List.getD_cons_zero, List.getD_cons_succ,
      Int.natAbs_natCast]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, presentP2_fits Z m g R K P₂ _ seeds Hh b (hseed h) hsv hmZ hLg hrg hP₂ hlen hbl hZ⟩
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end SampleTwin

end RandomSubcubic

end LinearQuerySynthesis
