import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.Defs

set_option autoImplicit false

/-!
* `stage_mul`: a multiplication stage on the low `N` bits of `X` (least significant first) with carry
  `s` writes the low `N` bits of `s + β X`.
* `stage_div`: a division stage on the low `N` bits of `X` (most significant first) with remainder
  `r < μ` writes the low `N` bits of `(r 2^N + X mod 2^N) / μ`.
* `btabS_eq`: the bit table computed by the stages is the bit table of the three division constants.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

theorem bitsL_succ (N X : ℕ) : bitsL (N + 1) X = ((X % 2 : ℕ) : ℤ) :: bitsL N (X / 2) := by
  simp only [bitsL, List.range_succ_eq_map, List.map_cons, List.map_map, pow_zero, Nat.div_one]
  congr 1
  apply List.map_congr_left; intro p _
  simp only [Function.comp_apply, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]

theorem bitsM_succ (N X : ℕ) : bitsM (N + 1) X = ((X / 2 ^ N % 2 : ℕ) : ℤ) :: bitsM N X := by
  apply List.ext_getElem (by simp [bitsM])
  intro i h1 h2
  cases i with
  | zero => simp [bitsM]
  | succ i =>
    simp only [bitsM, List.length_cons, List.length_map, List.length_range] at h1 h2
    simp only [bitsM, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
    rw [show N + 1 - 1 - (i + 1) = N - 1 - i by omega]

theorem bitsL_mod (N X : ℕ) : bitsL N (X % 2 ^ N) = bitsL N X := by
  simp only [bitsL]
  apply List.map_congr_left; intro p hp
  have := List.mem_range.mp hp
  congr 1
  exact mod_bit' X N p this
where
  mod_bit' (c W s : ℕ) (hs : s < W) : c % 2 ^ W / 2 ^ s % 2 = c / 2 ^ s % 2 := by
    have hW : 2 ^ W = 2 ^ s * 2 ^ (W - s) := by rw [← pow_add]; congr 1; omega
    rw [hW, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]

theorem bitsM_mod (N X : ℕ) : bitsM N (X % 2 ^ N) = bitsM N X := by
  simp only [bitsM]
  apply List.map_congr_left; intro p hp
  have := List.mem_range.mp hp
  congr 1
  exact bitsL_mod.mod_bit' X N (N - 1 - p) (by omega)

theorem bitsM_reverse : ∀ (N X : ℕ), (bitsM N X).reverse = bitsL N X
  | 0, _ => rfl
  | N + 1, X => by
    rw [bitsM_succ, List.reverse_cons, bitsM_reverse N X]
    have : bitsL (N + 1) X = bitsL N X ++ [((X / 2 ^ N % 2 : ℕ) : ℤ)] := by
      simp [bitsL, List.range_succ]
    rw [this]

theorem length_stage (f : ℤ → ℤ → ℤ × ℤ) : ∀ (s : ℤ) (A : List ℤ), (stage f s A).length = A.length
  | _, [] => rfl
  | s, a :: A => by simp [stage, length_stage f _ A]

/-- **A multiplication stage.** -/
theorem stage_mul (β : ℕ) : ∀ (N s X : ℕ),
    (stage (stepMul β) (s : ℤ) (bitsL N X)).map Prod.fst = bitsL N (s + β * X)
  | 0, _, _ => rfl
  | N + 1, s, X => by
    rw [bitsL_succ, bitsL_succ]
    have hf : stepMul β (s : ℤ) ((X % 2 : ℕ) : ℤ) =
        ((((s + β * (X % 2)) % 2 : ℕ) : ℤ), (((s + β * (X % 2)) / 2 : ℕ) : ℤ)) := by
      simp only [stepMul, stepG, IBC.Op.app]
      rw [show (1 * (s : ℤ) + (β : ℤ) * ((X % 2 : ℕ) : ℤ)) = (((s + β * (X % 2)) : ℕ) : ℤ) by push_cast; ring]
      exact Prod.ext (by norm_cast) (by norm_cast)
    simp only [stage, List.map_cons, hf]
    rw [stage_mul β N]
    have hX : X = X % 2 + 2 * (X / 2) := (Nat.mod_add_div X 2).symm
    congr 2
    · conv_rhs => rw [hX]
      rw [show s + β * (X % 2 + 2 * (X / 2)) = (s + β * (X % 2)) + 2 * (β * (X / 2)) by ring,
        Nat.add_mul_mod_self_left]
    · conv_rhs => rw [hX]
      rw [show s + β * (X % 2 + 2 * (X / 2)) = (s + β * (X % 2)) + 2 * (β * (X / 2)) by ring,
        Nat.add_mul_div_left _ _ (by norm_num)]

theorem iter_mul (β N X : ℕ) : ∀ n : ℕ, iterStage (stepMul β) 0 n (bitsL N X) = bitsL N (β ^ n * X)
  | 0 => by simp [iterStage]
  | n + 1 => by
    rw [iterStage, iter_mul β N X n, show ((0 : ℤ)) = ((0 : ℕ) : ℤ) from rfl, stage_mul]
    congr 1; ring

/-- **A division stage.** -/
theorem stage_div (μ : ℕ) (hμ : 0 < μ) : ∀ (N r X : ℕ), r < μ →
    (stage (stepDiv μ) (r : ℤ) (bitsM N X)).map Prod.fst = bitsM N ((r * 2 ^ N + X % 2 ^ N) / μ)
  | 0, _, _, _ => rfl
  | N + 1, r, X, hr => by
    rw [bitsM_succ]
    set a := X / 2 ^ N % 2 with ha
    have ha2 : a < 2 := Nat.mod_lt _ (by norm_num)
    set v := 2 * r + a with hv
    have hf : stepDiv μ (r : ℤ) ((a : ℕ) : ℤ) = (((v / μ : ℕ) : ℤ), ((v % μ : ℕ) : ℤ)) := by
      simp only [stepDiv, stepG, IBC.Op.app]
      rw [show 2 * (r : ℤ) + 1 * ((a : ℕ) : ℤ) = ((v : ℕ) : ℤ) by rw [hv]; push_cast; ring]
      exact Prod.ext (by norm_cast) (by norm_cast)
    simp only [stage, List.map_cons, hf]
    rw [stage_div μ hμ N (v % μ) X (Nat.mod_lt _ hμ)]
    -- the quotient
    set Y' := X % 2 ^ N with hY'
    have hY : X % 2 ^ (N + 1) = a * 2 ^ N + Y' := by
      rw [pow_succ]
      have h1 := Nat.div_add_mod (X % (2 ^ N * 2)) (2 ^ N)
      rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at h1
      have h2 : 2 ^ N * a + Y' = X % (2 ^ N * 2) := by rw [ha, hY']; exact h1
      linarith
    have hY'lt : Y' < 2 ^ N := Nat.mod_lt _ (by positivity)
    have hvm : v = v / μ * μ + v % μ := (Nat.div_add_mod' v μ).symm
    have hrm : v % μ < μ := Nat.mod_lt _ hμ
    have hsmall : (v % μ * 2 ^ N + Y') / μ < 2 ^ N := by
      rw [Nat.div_lt_iff_lt_mul hμ]
      calc v % μ * 2 ^ N + Y' < v % μ * 2 ^ N + 2 ^ N := by omega
        _ = (v % μ + 1) * 2 ^ N := by ring
        _ ≤ μ * 2 ^ N := Nat.mul_le_mul_right _ hrm
        _ = 2 ^ N * μ := by ring
    have hQ : (r * 2 ^ (N + 1) + X % 2 ^ (N + 1)) / μ = v / μ * 2 ^ N + (v % μ * 2 ^ N + Y') / μ := by
      rw [hY, show r * 2 ^ (N + 1) + (a * 2 ^ N + Y') = v * 2 ^ N + Y' by rw [hv, pow_succ]; ring]
      conv_lhs => rw [hvm]
      rw [show (v / μ * μ + v % μ) * 2 ^ N + Y' = (v % μ * 2 ^ N + Y') + μ * (v / μ * 2 ^ N) by ring,
        Nat.add_mul_div_left _ _ hμ]
      ring
    have hvq : v / μ < 2 := by
      rw [Nat.div_lt_iff_lt_mul hμ]; omega
    rw [bitsM_succ, hQ]
    have e : v / μ * 2 ^ N + (v % μ * 2 ^ N + Y') / μ = (v % μ * 2 ^ N + Y') / μ + v / μ * 2 ^ N := by ring
    congr 1
    · congr 1
      rw [e, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hsmall, Nat.zero_add,
        Nat.mod_eq_of_lt hvq]
    · rw [← bitsM_mod N (v / μ * 2 ^ N + (v % μ * 2 ^ N + Y') / μ), e, Nat.mul_comm (v / μ),
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]

theorem iter_div (μ N : ℕ) (hμ : 0 < μ) (X : ℕ) (hX : X < 2 ^ N) : ∀ n : ℕ,
    iterStage (stepDiv μ) 0 n (bitsM N X) = bitsM N (X / μ ^ n)
  | 0 => by simp [iterStage]
  | n + 1 => by
    rw [iterStage, iter_div μ N hμ X hX n, show ((0 : ℤ)) = ((0 : ℕ) : ℤ) from rfl,
      stage_div μ hμ N 0 _ hμ, Nat.zero_mul, Nat.zero_add,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hX), Nat.div_div_eq_div_mul, pow_succ]

theorem bitsL_getD (N X s : ℕ) (hs : s < N) : (bitsL N X).getD s 0 = ((X / 2 ^ s % 2 : ℕ) : ℤ) := by
  simp [bitsL, List.getD_eq_getElem?_getD, hs]

theorem div_pow_zero {X s d : ℕ} (hX : X < 2 ^ d) (hs : d ≤ s) : X / 2 ^ s % 2 = 0 := by
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num) hs))]

/-- **The bit table from the stages** is the bit table of the three constants. -/
theorem btabS_eq (W d den σ : ℕ) (hden : 0 < den) (hD : den ^ σ < 2 ^ d) :
    btabS W d den σ = (btab W d (den ^ σ)).map (fun x : ℕ => (x : ℤ)) := by
  have hDb : Dbits d den σ = bitsL d (den ^ σ) := by
    rw [Dbits, show ((den : ℕ) : ℤ) = ((den : ℕ) : ℤ) from rfl, iter_mul, Nat.mul_one]
  have hDp : 0 < den ^ σ := pow_pos hden σ
  have hF : Fbits (5 * d) den σ = bitsM (5 * d + 1) ((2 ^ (5 * d) - 1) / den ^ σ) :=
    iter_div den _ hden _ (by have := Nat.one_le_two_pow (n := 5 * d); rw [pow_succ]; omega) σ
  have hc2eq : c2 d (den ^ σ) = (2 ^ (5 * d) - 1) / den ^ σ + 1 := by
    rw [c2]
    have := Nat.one_le_two_pow (n := 5 * d)
    rw [show 2 ^ (5 * d) + den ^ σ - 1 = (2 ^ (5 * d) - 1) + den ^ σ * 1 by omega,
      Nat.add_mul_div_left _ _ hDp]
  have hI : Ibits (5 * d) den σ = bitsL (5 * d + 1) (c2 d (den ^ σ)) := by
    rw [Ibits, hF, bitsM_reverse, show ((1 : ℤ)) = ((1 : ℕ) : ℤ) from rfl, stage_mul, Nat.one_mul, hc2eq]
    congr 1; omega
  have hc2 : c2 d (den ^ σ) < 2 ^ (5 * d + 1) := by
    rw [hc2eq, pow_succ]
    have := Nat.one_le_two_pow (n := 5 * d)
    have := Nat.div_le_self (2 ^ (5 * d) - 1) (den ^ σ)
    omega
  simp only [btabS, btab, List.map_append, List.map_map]
  congr 1
  congr 1
  · apply List.map_congr_left; intro s _
    simp only [Function.comp_apply, c1]
    have key : d ≤ s → 2 ^ d * den ^ σ / 2 ^ s = den ^ σ / 2 ^ (s - d) := fun hs => by
      rw [show 2 ^ s = 2 ^ d * 2 ^ (s - d) by rw [← pow_add]; congr 1; omega,
        Nat.mul_div_mul_left _ _ (by positivity)]
    split_ifs with h
    · rw [hDb, bitsL_getD _ _ _ (by omega), key h.1]
    · by_cases hs : s < d
      · have e : 2 ^ d = 2 ^ s * 2 * 2 ^ (d - s - 1) := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        rw [e, show 2 ^ s * 2 * 2 ^ (d - s - 1) * den ^ σ = 2 ^ s * (2 * (2 ^ (d - s - 1) * den ^ σ)) by ring,
          Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_right]
        simp
      · rw [key (by omega), div_pow_zero hD (by omega)]
        simp
  · apply List.map_congr_left; intro s _
    simp only [Function.comp_apply]
    split_ifs with h
    · rw [hI, bitsL_getD _ _ _ h]
    · rw [div_pow_zero hc2 (by omega)]; simp
  · apply List.map_congr_left; intro s _
    simp only [Function.comp_apply, c3]
    split_ifs with h
    · subst h; simp
    · by_cases hs : s < d
      · rw [Nat.pow_div (by omega) (by norm_num), show d - s = (d - s - 1) + 1 by omega, pow_succ,
          Nat.mul_mod_left]
        simp
      · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
        simp

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis
