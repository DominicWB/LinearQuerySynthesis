import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.G1dSub

set_option autoImplicit false

/-!
The patch bits `wbits W es` of the address division (`SignedDivision.divExpr d m 0`) and of the
address kernel (`AddressKernel.program d m m 1`) are the low `W` bits of the constants `2^d m`,
`K = ⌊(2^(5d) + m - 1)/m⌋`, `2^d` (and `m`, `1`, `0`). This file gives them in the form the twins
compute them bit-serially, with every intermediate value at most `2m + 2`:

* `cbits_shift`: the bits of `2^s x` are `s` zeros followed by the bits of `x` (repeated halving);
* `cbits_K`: for `m ≥ 1`, `K = ⌊(2^L - 1)/m⌋ + 1`; the quotient bits come from the long division of
  `L` ones by `m` (`qb`, remainders `Gs < m`), the `+ 1` from a carry pass (`crr`); `m = 0` gives `0`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace DivZ

open SLC

/-! ## Bits of naturals -/

theorem cbits_nat (W n : ℕ) : cbits W (n : ℤ) = (List.range W).map fun t => n / 2 ^ t % 2 := by
  unfold cbits
  refine List.map_congr_left (fun t ht => ?_)
  rw [List.mem_range] at ht
  have h1 : ((n : ℤ) % 2 ^ W).toNat = n % 2 ^ W := by
    have : ((n : ℤ) % 2 ^ W) = ((n % 2 ^ W : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.toNat_natCast]
  rw [h1]
  have hW : 2 ^ W = 2 ^ t * 2 ^ (W - t) := by rw [← pow_add]; congr 1; omega
  rw [hW, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 2 (by omega)

/-- The bits below `W` of `2^s x` (`s ≤ W`): `s` zeros, then the low `W - s` bits of `x`. -/
def shB (x s W : ℕ) : List ℕ :=
  (List.range s).map (fun _ => 0) ++ (List.range (W - s)).map (fun t => x / 2 ^ t % 2)

theorem cbits_shift (x s W : ℕ) (h : s ≤ W) : cbits W ((2 ^ s * x : ℕ) : ℤ) = shB x s W := by
  rw [cbits_nat]
  obtain ⟨e, rfl⟩ : ∃ e, W = s + e := ⟨W - s, by omega⟩
  rw [List.range_add, List.map_append, List.map_map, shB, Nat.add_sub_cancel_left]
  congr 1
  · refine List.map_congr_left (fun t ht => ?_)
    rw [List.mem_range] at ht
    have e1 : 2 ^ s * x = 2 ^ t * (2 ^ (s - t) * x) := by
      rw [← Nat.mul_assoc, ← pow_add]; congr 2; omega
    rw [e1, Nat.mul_div_cancel_left _ (by positivity)]
    obtain ⟨k, hk⟩ : ∃ k, s - t = k + 1 := ⟨s - t - 1, by omega⟩
    rw [hk, pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_mod_right]
  · refine List.map_congr_left (fun t _ => ?_)
    simp only [Function.comp]
    rw [pow_add, Nat.mul_div_mul_left _ _ (by positivity)]

/-! ## Long division of `2^L - 1` -/

/-- The remainder of `2^j - 1` modulo `m`. -/
def Gs (m j : ℕ) : ℕ := (2 ^ j - 1) % m

/-- The quotient bit of step `j` of the long division of `L` ones by `m`. -/
def qb (m j : ℕ) : ℕ := if m ≤ 2 * Gs m j + 1 then 1 else 0

theorem qb_le (m j : ℕ) : qb m j ≤ 1 := by unfold qb; split_ifs <;> omega

theorem Gs_zero (m : ℕ) : Gs m 0 = 0 := by simp [Gs]

theorem Gs_lt (m j : ℕ) (hm : 0 < m) : Gs m j < m := Nat.mod_lt _ hm

theorem ld_step (m j : ℕ) (hm : 0 < m) :
    (2 ^ (j + 1) - 1) / m = 2 * ((2 ^ j - 1) / m) + qb m j ∧ Gs m (j + 1) = 2 * Gs m j + 1 - m * qb m j := by
  have e : 2 ^ (j + 1) - 1 = 2 * (2 ^ j - 1) + 1 := by
    have := Nat.one_le_two_pow (n := j); rw [pow_succ]; omega
  have hd := Nat.div_add_mod (2 ^ j - 1) m
  have hr := Nat.mod_lt (2 ^ j - 1) hm
  unfold qb Gs
  rw [e]
  generalize 2 ^ j - 1 = a at hd hr ⊢
  generalize hQ : a / m = Q at hd ⊢
  generalize hR : a % m = R at hd hr ⊢
  split_ifs with hc
  · obtain ⟨k1, k2⟩ := (Nat.div_mod_unique (a := 2 * a + 1) (d := 2 * Q + 1) (c := 2 * R + 1 - m * 1) hm).2
      ⟨by
        have h1 : m * (2 * Q + 1) = 2 * (m * Q) + m := by ring
        rw [h1, Nat.mul_one]; generalize m * Q = P at hd ⊢; omega, by omega⟩
    exact ⟨k1, k2⟩
  · obtain ⟨k1, k2⟩ := (Nat.div_mod_unique (a := 2 * a + 1) (d := 2 * Q + 0) (c := 2 * R + 1 - m * 0) hm).2
      ⟨by
        have h1 : m * (2 * Q + 0) = 2 * (m * Q) := by ring
        rw [h1, Nat.mul_zero]; generalize m * Q = P at hd ⊢; omega, by omega⟩
    exact ⟨k1, k2⟩

theorem allones_div (L t : ℕ) (h : t ≤ L) : (2 ^ L - 1) / 2 ^ t = 2 ^ (L - t) - 1 := by
  have e : 2 ^ L = 2 ^ t * 2 ^ (L - t) := by rw [← pow_add]; congr 1; omega
  have hP := Nat.one_le_two_pow (n := t)
  have hQ := Nat.one_le_two_pow (n := L - t)
  rw [e]
  generalize 2 ^ t = P at *
  generalize 2 ^ (L - t) = Q at *
  have hPQ : P ≤ P * Q := Nat.le_mul_of_pos_right P hQ
  refine ((Nat.div_mod_unique (a := P * Q - 1) (b := P) (d := Q - 1) (c := P - 1) (by omega)).2
    ⟨?_, by omega⟩).1
  rw [Nat.mul_sub_one]; omega

/-- The quotient bits of `⌊(2^L - 1)/m⌋`, low bit first: bit `t < L` is `qb m (L - 1 - t)`. -/
theorem qbit (m L t : ℕ) (hm : 0 < m) (ht : t < L) : (2 ^ L - 1) / m / 2 ^ t % 2 = qb m (L - 1 - t) := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul, allones_div L t ht.le]
  have e : L - t = (L - 1 - t) + 1 := by omega
  rw [e, (ld_step m _ hm).1]
  have := qb_le m (L - 1 - t)
  omega

theorem qbit_hi (m L t : ℕ) (ht : L ≤ t) : (2 ^ L - 1) / m / 2 ^ t = 0 := by
  apply Nat.div_eq_of_lt
  have h1 := Nat.one_le_two_pow (n := L)
  calc (2 ^ L - 1) / m ≤ 2 ^ L - 1 := Nat.div_le_self _ _
    _ < 2 ^ L := by omega
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht

/-- **The quotient table** written by the long division: a `0`, then the quotient bits of the steps
`0, …, L - 1` (high bit first). Entry `L - t` (truncated) is bit `t` of `⌊(2^L - 1)/m⌋`. -/
def tblQ (m L : ℕ) : List ℕ := 0 :: (List.range L).map (qb m)

theorem tblQ_get (m L t : ℕ) (hm : 0 < m) : (tblQ m L).getD (L - t) 0 = (2 ^ L - 1) / m / 2 ^ t % 2 := by
  rcases Nat.lt_or_ge t L with ht | ht
  · rw [qbit m L t hm ht]
    obtain ⟨k, hk⟩ : ∃ k, L - t = k + 1 := ⟨L - t - 1, by omega⟩
    rw [hk, tblQ, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    congr 1; omega
  · rw [qbit_hi m L t ht, show L - t = 0 by omega]; rfl

/-! ## The carry pass -/

/-- The carry into bit `t` of `N + c₀`, given the bits `b` of `N`. -/
def crr (b : ℕ → ℕ) (c0 : ℕ) : ℕ → ℕ
  | 0 => c0
  | t + 1 => (b t + crr b c0 t) / 2

theorem crr_le (b : ℕ → ℕ) (hb : ∀ t, b t ≤ 1) (c0 : ℕ) (h : c0 ≤ 1) : ∀ t, crr b c0 t ≤ 1
  | 0 => h
  | t + 1 => by have := crr_le b hb c0 h t; have := hb t; simp only [crr]; omega

theorem add_carry (N c0 : ℕ) (b : ℕ → ℕ) (hb : ∀ t, b t = N / 2 ^ t % 2) :
    ∀ t, (N + c0) / 2 ^ t = N / 2 ^ t + crr b c0 t
  | 0 => by simp [crr]
  | t + 1 => by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, add_carry N c0 b hb t, ← Nat.div_div_eq_div_mul]
    simp only [crr, hb t]
    generalize N / 2 ^ t = y
    omega

theorem add_carry_bit (N c0 : ℕ) (b : ℕ → ℕ) (hb : ∀ t, b t = N / 2 ^ t % 2) (t : ℕ) :
    (N + c0) / 2 ^ t % 2 = (b t + crr b c0 t) % 2 := by
  rw [add_carry N c0 b hb t, hb t]
  generalize N / 2 ^ t = y
  omega

/-! ## The constant `K` -/

theorem K_eq (m L : ℕ) (hm : 0 < m) : (2 ^ L + m - 1) / m = (2 ^ L - 1) / m + 1 := by
  have : 2 ^ L + m - 1 = (2 ^ L - 1) + m := by have := Nat.one_le_two_pow (n := L); omega
  rw [this, Nat.add_div_right _ hm]

/-- The table bit read by the carry pass at bit `t`. -/
def tb (m L t : ℕ) : ℕ := (tblQ m L).getD (L - t) 0

/-- **The bits of `K` below `W`**: zero for `m = 0`, otherwise the carry pass over the table. -/
def kB (m L W : ℕ) : List ℕ :=
  if m = 0 then (List.range W).map (fun _ => 0)
  else (List.range W).map (fun t => (tb m L t + crr (tb m L) 1 t) % 2)

theorem cbits_K (m L W : ℕ) : cbits W (((2 ^ L + m - 1) / m : ℕ) : ℤ) = kB m L W := by
  rw [cbits_nat, kB]
  split_ifs with hm
  · subst hm; simp
  · have hm' : 0 < m := Nat.pos_of_ne_zero hm
    refine List.map_congr_left (fun t _ => ?_)
    rw [K_eq m L hm']
    exact add_carry_bit _ 1 (tb m L) (fun t => tblQ_get m L t hm') t

/-! ## The patch bits of the two let-programs -/

theorem csts_divExpr (d m : ℕ) :
    csts (SignedDivision.divExpr d m 0) =
      [((2 ^ d * m : ℕ) : ℤ), (((2 ^ (5 * d) + m - 1) / m : ℕ) : ℤ), ((2 ^ d * 1 : ℕ) : ℤ)] := by
  simp [csts, SignedDivision.divExpr, WExp.divE]

/-- The bits of the three constants of one division, below `W = width d`. -/
def dB (d m : ℕ) : List ℕ :=
  shB m d (SignedDivision.width d) ++ kB m (5 * d) (SignedDivision.width d) ++
    shB 1 d (SignedDivision.width d)

theorem d_le_width (d : ℕ) : d ≤ SignedDivision.width d := by unfold SignedDivision.width; omega

theorem flat_divExpr (d m : ℕ) :
    (csts (SignedDivision.divExpr d m 0)).flatMap (cbits (SignedDivision.width d)) = dB d m := by
  rw [csts_divExpr, dB]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [cbits_shift _ _ _ (d_le_width d), cbits_K, cbits_shift _ _ _ (d_le_width d)]

theorem wbits_quot (d m : ℕ) :
    wbits (SignedDivision.width d) [SignedDivision.divExpr d m 0] = [0, 1] ++ dB d m := by
  simp only [wbits, List.flatMap_cons, List.flatMap_nil, List.append_nil, flat_divExpr]

theorem wbits_rem (d m : ℕ) :
    wbits (SignedDivision.width d) (AddressKernel.program d m m 1) =
      [0, 1] ++ (dB d m ++ (dB d m ++ (shB m 0 (SignedDivision.width d) ++
        (shB 1 0 (SignedDivision.width d) ++ shB 0 0 (SignedDivision.width d))))) := by
  have h0 := Nat.zero_le (SignedDivision.width d)
  have e1 : csts (.sub (.var 0) (.mul (.var 2) (.cst (m : ℤ)))) = [((2 ^ 0 * m : ℕ) : ℤ)] := by
    simp [csts]
  have e2 : csts (WExp.geZ (SignedDivision.width d) (.sub (.cst ((1 - 1 : ℕ) : ℤ)) (.var 1))) =
      [((2 ^ 0 * 1 : ℕ) : ℤ), ((2 ^ 0 * 0 : ℕ) : ℤ)] := by
    simp [csts, WExp.geZ]
  simp only [wbits, AddressKernel.program, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    flat_divExpr, e1, e2, cbits_shift _ _ _ h0]

end DivZ

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
