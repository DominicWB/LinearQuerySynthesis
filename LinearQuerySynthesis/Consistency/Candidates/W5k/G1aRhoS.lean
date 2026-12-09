import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aRhoP
set_option autoImplicit false

/-!
Block `u` (`u = 0`: all zeros; `u ≥ 1`: round `u`) is `[0]`, then per bit `p < b + 3` the pass-1 cells
`A_p, rsh_p, diff_p, bout_p` (minuend bit, shifted root bit, difference bit, borrow out), then per bit
the pass-2 cells `rem_p, r_p` (the new remainder and root bits).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

/-! ## Bits of the round numbers -/

theorem bit4 (x d p : ℕ) (hd : d < 4) :
    (4 * x + d) / 2 ^ p % 2 = if p = 0 then d % 2 else if p = 1 then d / 2 else x / 2 ^ (p - 2) % 2 := by
  rcases Nat.lt_or_ge p 2 with hp | hp
  · interval_cases p <;> simp <;> omega
  · obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
    simp only [show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
    rw [show (2 : ℕ) ^ (k + 2) = 4 * 2 ^ k by rw [pow_add]; ring, ← Nat.div_div_eq_div_mul,
      show (4 * x + d) / 4 = x by omega]

theorem bit2 (x c p : ℕ) (hc : c < 2) :
    (2 * x + c) / 2 ^ p % 2 = if p = 0 then c else x / 2 ^ (p - 1) % 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp; omega
  · obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    simp only [show k + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
    rw [show (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k by rw [pow_succ]; ring, ← Nat.div_div_eq_div_mul,
      show (2 * x + c) / 2 = x by omega]

/-- Bit `p` of the minuend. -/
def aB (b u p : ℕ) : ℕ := AU b u / 2 ^ p % 2

/-- Bit `p` of the subtrahend. -/
def bB (b u p : ℕ) : ℕ := BU b u / 2 ^ p % 2

/-- Bit `p - 1` of the previous root. -/
def rshB (b u p : ℕ) : ℕ := if p = 0 then 0 else rrU b (u - 1) / 2 ^ (p - 1) % 2

theorem aB_eq (b u p : ℕ) (hu : 1 ≤ u) :
    aB b u p = if p = 0 then 0 else if p = 1 then (if u = 1 then 1 else 0) else remU b (u - 1) / 2 ^ (p - 2) % 2 := by
  unfold aB AU
  simp only [show u ≠ 0 by omega, ↓reduceIte]
  rw [bit4 _ _ _ (by unfold dU; split_ifs <;> omega)]
  unfold dU; split_ifs <;> simp_all

theorem bB_eq (b u p : ℕ) (hu : 1 ≤ u) :
    bB b u p = if p = 0 then 1 else if p = 1 then 0 else rrU b (u - 1) / 2 ^ (p - 2) % 2 := by
  unfold bB BU
  simp only [show u ≠ 0 by omega, ↓reduceIte]
  rw [bit4 _ _ _ (by norm_num)]

theorem rr_bit (b u p : ℕ) (hu : 1 ≤ u) (hub : u ≤ b) :
    rrU b u / 2 ^ p % 2 = if p = 0 then cU b u else rrU b (u - 1) / 2 ^ (p - 1) % 2 := by
  rw [(round_step b u hu hub).1, bit2 _ _ _ (by unfold cU; split_ifs <;> omega)]

theorem AU_lt (b u : ℕ) (hub : u ≤ b) : AU b u < 2 ^ (b + 3) := by
  unfold AU; split_ifs with h
  · positivity
  · have h1 := rem_le b (u - 1)
    have h2 := rrU_lt b (u - 1) (by omega)
    have h3 : 2 ^ (u - 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : (2 : ℕ) ^ (b + 3) = 8 * 2 ^ b := by rw [pow_add]; ring
    have hd : dU u ≤ 2 := by unfold dU; split_ifs <;> omega
    omega

theorem BU_lt (b u : ℕ) (hub : u ≤ b) : BU b u < 2 ^ (b + 3) := by
  unfold BU; split_ifs with h
  · positivity
  · have h2 := rrU_lt b (u - 1) (by omega)
    have h3 : 2 ^ (u - 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : (2 : ℕ) ^ (b + 3) = 8 * 2 ^ b := by rw [pow_add]; ring
    omega

theorem rem_bit (b u p : ℕ) (hu : 1 ≤ u) (hub : u ≤ b) :
    remU b u / 2 ^ p % 2 =
      if cU b u = 1 then (aB b u p + bB b u p + binF (AU b u) (BU b u) p) % 2 else aB b u p := by
  rw [(round_step b u hu hub).2]
  unfold cU aB bB
  split_ifs with h1 h2 h2
  · rw [one_mul, sub_bit _ _ _ h1]
  · simp at h2
  · simp at h2
  · rw [zero_mul, Nat.sub_zero]

theorem cU_eq (b u : ℕ) (hub : u ≤ b) : cU b u = 1 - binF (AU b u) (BU b u) (b + 3) := by
  rw [binF_top _ _ _ (AU_lt b u hub) (BU_lt b u hub)]
  unfold cU; split_ifs <;> rfl

/-! ## The stream -/

/-- The pass-1 cells of round `u` at bit `p`. -/
def p1 (b u p : ℕ) : List ℤ :=
  [(aB b u p : ℤ), (rshB b u p : ℤ), (((aB b u p + bB b u p + binF (AU b u) (BU b u) p) % 2 : ℕ) : ℤ),
    (binF (AU b u) (BU b u) (p + 1) : ℤ)]

/-- The pass-2 cells of round `u` at bit `p`. -/
def p2 (b u p : ℕ) : List ℤ := [((remU b u / 2 ^ p % 2 : ℕ) : ℤ), ((rrU b u / 2 ^ p % 2 : ℕ) : ℤ)]

/-- Block `u`. -/
def blkR (b u : ℕ) : List ℤ := [0] ++ ((List.range (b + 3)).flatMap (p1 b u) ++ (List.range (b + 3)).flatMap (p2 b u))

/-- Blocks `0, …, u - 1`. -/
def strR (b u : ℕ) : List ℤ := (List.range u).flatMap (blkR b)

/-- During pass 1 of round `u`, after `p` bits. -/
def S1 (b u p : ℕ) : List ℤ := strR b u ++ ([0] ++ (List.range p).flatMap (p1 b u))

/-- During pass 2 of round `u`, after `p` bits. -/
def S2 (b u p : ℕ) : List ℤ :=
  strR b u ++ ([0] ++ ((List.range (b + 3)).flatMap (p1 b u) ++ (List.range p).flatMap (p2 b u)))

theorem p1s_length (b u p : ℕ) : ((List.range p).flatMap (p1 b u)).length = p * 4 :=
  flatMap_range_length _ 4 p (fun _ _ => rfl)

theorem p2s_length (b u p : ℕ) : ((List.range p).flatMap (p2 b u)).length = p * 2 :=
  flatMap_range_length _ 2 p (fun _ _ => rfl)

theorem blkR_length (b u : ℕ) : (blkR b u).length = (b + 3) * 6 + 1 := by
  rw [blkR, List.length_append, List.length_append, p1s_length, p2s_length]; simp; ring

theorem strR_length (b u : ℕ) : (strR b u).length = u * ((b + 3) * 6 + 1) :=
  flatMap_range_length _ _ u (fun j _ => blkR_length b j)

theorem S1_length (b u p : ℕ) : (S1 b u p).length = u * ((b + 3) * 6 + 1) + 1 + 4 * p := by
  rw [S1, List.length_append, strR_length, List.length_append, p1s_length]; simp; ring

theorem S2_length (b u p : ℕ) : (S2 b u p).length = u * ((b + 3) * 6 + 1) + 1 + 4 * (b + 3) + 2 * p := by
  rw [S2, List.length_append, strR_length, List.length_append, List.length_append, p1s_length,
    p2s_length]; simp; ring

theorem S1_zero (b u : ℕ) : S1 b u 0 = strR b u ++ [0] := by simp [S1]

theorem S1_succ (b u p : ℕ) : S1 b u (p + 1) = S1 b u p ++ p1 b u p := by
  simp [S1, List.range_succ, List.flatMap_append]

theorem S2_zero (b u : ℕ) : S2 b u 0 = S1 b u (b + 3) := by simp [S2, S1]

theorem S2_succ (b u p : ℕ) : S2 b u (p + 1) = S2 b u p ++ p2 b u p := by
  simp [S2, List.range_succ, List.flatMap_append]

theorem S2_end (b u : ℕ) : S2 b u (b + 3) = strR b (u + 1) := by
  simp [S2, strR, blkR, List.range_succ, List.flatMap_append]

/-- A pass-2 cell of block `u - 1`. -/
theorem strR_p2 (b u q f : ℕ) (hu : 1 ≤ u) (hq : q < b + 3) (hf : f < 2) :
    (strR b u).getD ((u - 1) * ((b + 3) * 6 + 1) + (1 + 4 * (b + 3) + 2 * q + f)) 0 =
      (p2 b (u - 1) q).getD f 0 := by
  rw [strR, flatMap_range_getD _ _ 0 u (fun j _ => blkR_length b j) (u - 1) _ (by omega) (by omega), blkR,
    List.singleton_append, show 1 + 4 * (b + 3) + 2 * q + f = (4 * (b + 3) + (q * 2 + f)) + 1 by ring,
    List.getD_cons_succ,
    show 4 * (b + 3) = ((List.range (b + 3)).flatMap (p1 b (u - 1))).length by rw [p1s_length]; ring,
    getD_app_len, flatMap_range_getD _ 2 0 (b + 3) (fun _ _ => rfl) q f hq hf]

/-- A pass-1 cell of the current block, during pass 2. -/
theorem S2_p1 (b u p q f : ℕ) (hq : q < b + 3) (hf : f < 4) :
    (S2 b u p).getD (u * ((b + 3) * 6 + 1) + (1 + 4 * q + f)) 0 = (p1 b u q).getD f 0 := by
  rw [S2, ← strR_length, getD_app_len, List.singleton_append,
    show 1 + 4 * q + f = (q * 4 + f) + 1 by ring, List.getD_cons_succ,
    List.getD_append _ _ _ _ (by rw [p1s_length]; nlinarith),
    flatMap_range_getD _ 4 0 (b + 3) (fun _ _ => rfl) q f hq hf]

/-- The borrow into bit `p`, during pass 1 (the last cell pushed). -/
theorem S1_bin (b u p : ℕ) :
    (S1 b u p).getD (u * ((b + 3) * 6 + 1) + 4 * p) 0 = (binF (AU b u) (BU b u) p : ℤ) := by
  rw [S1, ← strR_length, getD_app_len]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [binF, Nat.mod_one]
  · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [show 4 * (p' + 1) = (p' * 4 + 3) + 1 by ring, List.singleton_append, List.getD_cons_succ,
      flatMap_range_getD _ 4 0 (p' + 1) (fun _ _ => rfl) p' 3 (by omega) (by norm_num)]
    rfl

/-- A pass-2 cell of block `u - 1` read during round `u`. -/
theorem S1_prev (b u p q f : ℕ) (hu : 1 ≤ u) (hq : q < b + 3) (hf : f < 2) :
    (S1 b u p).getD ((u - 1) * ((b + 3) * 6 + 1) + (1 + 4 * (b + 3) + 2 * q + f)) 0 = (p2 b (u - 1) q).getD f 0 := by
  have hlt : (u - 1) * ((b + 3) * 6 + 1) + (1 + 4 * (b + 3) + 2 * q + f) < (strR b u).length := by
    rw [strR_length]
    have : u * ((b + 3) * 6 + 1) = (u - 1) * ((b + 3) * 6 + 1) + ((b + 3) * 6 + 1) := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
  rw [S1, List.getD_append _ _ _ _ hlt, strR_p2 b u q f hu hq hf]


end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
