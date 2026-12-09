import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhPure

set_option autoImplicit false

/-!
* `bit_mod`, `pow_bit`, `cbits_nat`, `cbits_pow`, `cbits_sub` (two's complement `c - 2^b` bit by bit
  with a borrow flag `x mod 2^t < 2^b`);
* the capped powers `min (2^u) M` (`tab_succ`, `tab_le`, `tab_bit`, `cnt_succ`) and
  `clog_eq_size`;
* `cf_eq`, `cbits_cf`: the coefficients of the phase program;
* `acc_*`: `m^t mod P` by repeated addition; `carry_*`: `m^t mod 2^K` bit-serially.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PhT

open SLC Refined Refined.PhaseC

/-! ## Bits -/

theorem bit_mod (n : ℕ) {W t : ℕ} (ht : t < W) : n % 2 ^ W / 2 ^ t % 2 = n / 2 ^ t % 2 := by
  obtain ⟨c, hc⟩ : 2 ∣ 2 ^ (W - t) := dvd_pow_self 2 (by omega)
  have hW : 2 ^ W = 2 ^ t * (2 * c) := by rw [← hc, ← pow_add]; congr 1; omega
  have hn := Nat.mod_add_div n (2 ^ W)
  set r := n % 2 ^ W
  set q := n / 2 ^ W
  have hn' : n = r + 2 ^ t * (2 * (c * q)) := by rw [← hn, hW]; ring
  rw [hn', Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

theorem pow_bit (k u : ℕ) : 2 ^ k / 2 ^ u % 2 = if u = k then 1 else 0 := by
  rcases lt_trichotomy u k with h | h | h
  · rw [ite_eq_right (by omega), Nat.pow_div (by omega) (by norm_num)]
    obtain ⟨c, hc⟩ : 2 ∣ 2 ^ (k - u) := dvd_pow_self 2 (by omega)
    rw [hc]; simp
  · subst h; simp
  · rw [ite_eq_right (by omega), Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)]

theorem cbits_nat (W c : ℕ) (hc : c < 2 ^ W) :
    cbits W (c : ℤ) = (List.range W).map fun t => c / 2 ^ t % 2 := by
  unfold cbits
  have : ((c : ℤ) % 2 ^ W).toNat = c := by
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hc)]; simp
  simp only [this]

theorem cbits_zero (W : ℕ) : cbits W 0 = (List.range W).map fun _ => 0 := by
  have := cbits_nat W 0 (by positivity)
  simpa using this

theorem cbits_pow (W k : ℕ) (hk : k < W) :
    cbits W (2 ^ k) = (List.range W).map fun t => if t = k then 1 else 0 := by
  have := cbits_nat W (2 ^ k) (Nat.pow_lt_pow_right (by norm_num) hk)
  push_cast at this
  rw [this]
  exact List.map_congr_left fun t _ => pow_bit k t

theorem cbits_two (W : ℕ) (hW : 2 ≤ W) : cbits W 2 = (List.range W).map fun t => if t = 1 then 1 else 0 := by
  have := cbits_pow W 1 (by omega)
  simpa using this

/-- The low bits of `c`, as one natural number. -/
def low (W : ℕ) (c : ℤ) : ℕ := (c % 2 ^ W).toNat

theorem cbits_low (W : ℕ) (c : ℤ) : cbits W c = (List.range W).map fun t => low W c / 2 ^ t % 2 := rfl

theorem sub_bit (x : ℕ) {W b t : ℕ} (hb : b < W) (ht : t < W) :
    (x + 2 ^ W - 2 ^ b) / 2 ^ t % 2 = (x / 2 ^ t % 2 + if b ≤ t ∧ x % 2 ^ t < 2 ^ b then 1 else 0) % 2 := by
  have hT : 0 < 2 ^ t := by positivity
  have hx := Nat.mod_add_div x (2 ^ t)
  have hr : x % 2 ^ t < 2 ^ t := Nat.mod_lt _ hT
  have hW : 2 ^ W = 2 ^ t * (2 * 2 ^ (W - t - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have he : 1 ≤ 2 ^ (W - t - 1) := Nat.one_le_two_pow
  rcases Nat.lt_or_ge t b with htb | htb
  · have hB : 2 ^ b = 2 ^ t * (2 * 2 ^ (b - t - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hde : 2 ^ (b - t - 1) ≤ 2 ^ (W - t - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcond : ¬ (b ≤ t ∧ x % 2 ^ t < 2 ^ b) := by omega
    rw [ite_eq_right hcond, hB, hW]
    generalize 2 ^ (W - t - 1) = e at he hde ⊢
    generalize 2 ^ (b - t - 1) = d at hde ⊢
    generalize x % 2 ^ t = r at hx hr ⊢
    generalize x / 2 ^ t = q at hx ⊢
    generalize 2 ^ t = T at hT hx hr ⊢
    subst hx
    have hmul : T * (q + 2 * e - 2 * d) + T * (2 * d) = T * q + T * (2 * e) := by
      rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
    have hN : r + T * q + T * (2 * e) - T * (2 * d) = r + T * (q + 2 * e - 2 * d) := by omega
    rw [hN, Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt hr, Nat.zero_add]
    omega
  · have hBT : 2 ^ b ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) htb
    rw [hW]
    generalize 2 ^ (W - t - 1) = e at he ⊢
    generalize 2 ^ b = B at hBT ⊢
    generalize x % 2 ^ t = r at hx hr ⊢
    generalize x / 2 ^ t = q at hx ⊢
    generalize 2 ^ t = T at hT hx hr hBT ⊢
    subst hx
    rcases Nat.lt_or_ge r B with hrb | hrb
    · have hmul : T * (q + 2 * e - 1) + T = T * q + T * (2 * e) := by
        rw [← Nat.mul_add_one, ← Nat.mul_add]; congr 1; omega
      have hN : r + T * q + T * (2 * e) - B = (T + r - B) + T * (q + 2 * e - 1) := by omega
      rw [hN, Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt (by omega), Nat.zero_add, ite_eq_left ⟨htb, hrb⟩]
      omega
    · have hN : r + T * q + T * (2 * e) - B = (r - B) + T * (q + 2 * e) := by rw [Nat.mul_add]; omega
      rw [hN, Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt (by omega), Nat.zero_add, ite_eq_right (by omega)]
      omega

theorem low_sub (W b : ℕ) (c : ℤ) (hb : b < W) :
    low W (c - 2 ^ b) = (low W c + 2 ^ W - 2 ^ b) % 2 ^ W := by
  have hbW : (2 : ℕ) ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hb.le
  have hX0 : 0 ≤ c % 2 ^ W := Int.emod_nonneg _ (by positivity)
  have hl : ((low W c : ℕ) : ℤ) = c % 2 ^ W := Int.toNat_of_nonneg hX0
  have key : (c - 2 ^ b) % 2 ^ W = (((low W c + 2 ^ W - 2 ^ b) % 2 ^ W : ℕ) : ℤ) := by
    rw [Int.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, hl]
    push_cast
    have := Int.mul_ediv_add_emod c (2 ^ W)
    rw [show c - 2 ^ b = (c % 2 ^ W + 2 ^ W - 2 ^ b) + 2 ^ W * (c / 2 ^ W - 1) by linarith,
      Int.add_mul_emod_self_left]
  unfold low at *
  rw [key, Int.toNat_natCast]

theorem cbits_sub (W b : ℕ) (c : ℤ) (hb : b < W) :
    cbits W (c - 2 ^ b) = (List.range W).map fun t =>
      (low W c / 2 ^ t % 2 + if b ≤ t ∧ low W c % 2 ^ t < 2 ^ b then 1 else 0) % 2 := by
  rw [cbits_low]
  refine List.map_congr_left fun t ht => ?_
  have ht' : t < W := List.mem_range.mp ht
  rw [low_sub W b c hb, bit_mod _ ht', sub_bit _ hb ht']

/-- The borrow flag of `c - 2^b` before bit `t`. -/
theorem borrow_succ (x b t : ℕ) :
    (x % 2 ^ (t + 1) < 2 ^ b) ↔ (t < b ∨ (x / 2 ^ t % 2 = 0 ∧ x % 2 ^ t < 2 ^ b)) := by
  have hm : x % 2 ^ (t + 1) = x % 2 ^ t + 2 ^ t * (x / 2 ^ t % 2) := Nat.mod_pow_succ
  have hlt : x % 2 ^ t < 2 ^ t := Nat.mod_lt _ (by positivity)
  have hb2 : x / 2 ^ t % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rcases Nat.lt_or_ge t b with h | h
  · have : 2 ^ (t + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h
    have := Nat.mod_lt x (show 0 < 2 ^ (t + 1) by positivity)
    constructor
    · intro _; exact Or.inl h
    · intro _; omega
  · have : 2 ^ b ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) h
    rw [hm]
    interval_cases hv : x / 2 ^ t % 2 <;> constructor <;> intro hh <;> omega

/-! ## Capped powers of two -/

theorem tab_succ (M u : ℕ) : min (2 * min (2 ^ u) M) M = min (2 ^ (u + 1)) M := by
  rw [pow_succ]; omega

theorem tab_le {M n : ℕ} (hn : n < M) (u : ℕ) : min (2 ^ u) M ≤ n ↔ u < n.size := by
  rw [Nat.lt_size]; omega

theorem tab_bit {M y : ℕ} (hy : y < M) (u : ℕ) :
    (if min (2 ^ u) M ≤ y then y / min (2 ^ u) M % 2 else 0) = y / 2 ^ u % 2 := by
  by_cases h : 2 ^ u ≤ M
  · rw [min_eq_left h]
    split_ifs with h2
    · rfl
    · rw [Nat.div_eq_of_lt (by omega)]
  · rw [min_eq_right (by omega), ite_eq_right (by omega), Nat.div_eq_of_lt (by omega)]

theorem cnt_succ {M n : ℕ} (hn : n < M) (u : ℕ) :
    min u n.size + (if min (2 ^ u) M ≤ n then 1 else 0) = min (u + 1) n.size := by
  by_cases h : u < n.size
  · rw [ite_eq_left ((tab_le hn u).2 h)]; omega
  · rw [ite_eq_right (fun h' => h ((tab_le hn u).1 h'))]; omega

theorem size_le_self (n : ℕ) : n.size ≤ n := by
  rw [Nat.size_le]; exact Nat.lt_two_pow_self

theorem clog_eq_size (s : ℕ) : Nat.clog 2 s = (s - 1).size := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have := Nat.lt_size_self (s - 1)
    omega
  · rw [Nat.size_le]
    have := Nat.le_pow_clog (by norm_num : 1 < 2) s
    have := Nat.one_le_two_pow (n := Nat.clog 2 s)
    omega

/-! ## The coefficients -/

theorem cf_eq (K L s P j t : ℕ) (hj : j < s) (ht : t < L + 1) :
    WiredPhaseGrid.cf K L s P j t = if t = 0 then 1 % 2 ^ K else (j + 1) ^ t % P % 2 ^ K := by
  unfold WiredPhaseGrid.cf WiredPhaseGrid.data
  rw [dite_eq_left hj, dite_eq_left ht]
  rcases t with _ | l
  · rw [ite_eq_left rfl]
    exact ZMod.val_one_eq_one_mod _
  · rw [ite_eq_right (Nat.succ_ne_zero l),
      show (⟨l + 1, ht⟩ : Fin (L + 1)) = Fin.succ ⟨l, by omega⟩ from rfl, Fin.cases_succ]
    simp only [freqVec]
    rw [ZMod.val_natCast]

theorem cf_lt (K L s P j t : ℕ) : WiredPhaseGrid.cf K L s P j t < 2 ^ K := WiredPhaseGrid.cf_lt K L s P j t

theorem cbits_cf (W K L s P j t : ℕ) (hK : K < W) :
    cbits W (WiredPhaseGrid.cf K L s P j t) =
      (List.range W).map fun u => if u < K then WiredPhaseGrid.cf K L s P j t / 2 ^ u % 2 else 0 := by
  have hc := cf_lt K L s P j t
  rw [cbits_nat W _ (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hK.le))]
  refine List.map_congr_left fun u _ => ?_
  split_ifs with h
  · rfl
  · rw [Nat.div_eq_of_lt (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem one_bit {K u : ℕ} (hu : u < K) : 1 % 2 ^ K / 2 ^ u % 2 = if u = 0 then 1 else 0 := by
  have : 1 % 2 ^ K = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  rw [this]
  rcases u with _ | u
  · simp
  · rw [ite_eq_right (by omega), Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]

/-! ## `m^t mod P` by repeated addition -/

theorem divmod_add {m t k : ℕ} (hk : k < m) : (t * m + k) / m = t ∧ (t * m + k) % m = k := by
  have hm : 0 < m := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hk, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

/-- Cell `i` of the accumulation (`i = t m + k`): `(k+1) (m^t mod P) mod P`. -/
def accC (m P i : ℕ) : ℕ := (i % m + 1) * (m ^ (i / m) % P) % P

/-- Entry `j` of the table `[1 mod P] ++ cells`. -/
def accT (m P j : ℕ) : ℕ := if j = 0 then 1 % P else accC m P (j - 1)

theorem accT_base (m P t : ℕ) (hm : 0 < m) : accT m P (t * m) = m ^ t % P := by
  unfold accT
  rcases t with _ | t
  · simp
  · rw [ite_eq_right (by positivity)]
    have : (t + 1) * m - 1 = t * m + (m - 1) := by rw [Nat.succ_mul]; omega
    unfold accC
    rw [this, (divmod_add (show m - 1 < m by omega)).1, (divmod_add (show m - 1 < m by omega)).2,
      Nat.sub_add_cancel hm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ, Nat.mul_comm]

theorem accT_prev (m P i : ℕ) (hm : 0 < m) (hk : i % m ≠ 0) : accT m P i = (i % m) * (m ^ (i / m) % P) % P := by
  unfold accT
  have hi : i ≠ 0 := fun h => hk (by subst h; simp)
  rw [ite_eq_right hi]
  have hd := Nat.div_add_mod i m
  have : i - 1 = i / m * m + (i % m - 1) := by rw [Nat.mul_comm]; omega
  unfold accC
  rw [this, (divmod_add (show i % m - 1 < m by have := Nat.mod_lt i hm; omega)).1,
    (divmod_add (show i % m - 1 < m by have := Nat.mod_lt i hm; omega)).2, Nat.sub_add_cancel (by omega)]

theorem accC_step (m P i : ℕ) (hm : 0 < m) :
    accC m P i = ((if i % m = 0 then 0 else accT m P i) + accT m P (i / m * m)) % P := by
  rw [accT_base m P _ hm]
  unfold accC
  split_ifs with h
  · rw [h]; simp
  · rw [accT_prev m P i hm h, Nat.mod_add_mod, Nat.add_one_mul]

/-! ## `m^t mod 2^K` bit-serially -/

/-- The word `m^t mod 2^K`. -/
def vW (m K t : ℕ) : ℕ := m ^ t % 2 ^ K

/-- The carry into bit `u` of `m · vW t`. -/
def cyW (m K t u : ℕ) : ℕ := m * (vW m K t % 2 ^ u) / 2 ^ u

theorem carry_step (m x u : ℕ) :
    (m * (x / 2 ^ u % 2) + m * (x % 2 ^ u) / 2 ^ u) % 2 = m * x / 2 ^ u % 2 ∧
      (m * (x / 2 ^ u % 2) + m * (x % 2 ^ u) / 2 ^ u) / 2 = m * (x % 2 ^ (u + 1)) / 2 ^ (u + 1) := by
  have hu : 0 < 2 ^ u := by positivity
  have hm : x % 2 ^ (u + 1) = x % 2 ^ u + 2 ^ u * (x / 2 ^ u % 2) := Nat.mod_pow_succ
  have key : m * (x % 2 ^ (u + 1)) / 2 ^ u = m * (x / 2 ^ u % 2) + m * (x % 2 ^ u) / 2 ^ u := by
    rw [hm, Nat.mul_add, show m * (2 ^ u * (x / 2 ^ u % 2)) = 2 ^ u * (m * (x / 2 ^ u % 2)) by ring,
      Nat.add_mul_div_left _ _ hu, Nat.add_comm]
  refine ⟨?_, ?_⟩
  · rw [← key]
    have hx := Nat.mod_add_div x (2 ^ (u + 1))
    conv_rhs => rw [← hx]
    rw [Nat.mul_add, show m * (2 ^ (u + 1) * (x / 2 ^ (u + 1))) = 2 ^ u * (2 * (m * (x / 2 ^ (u + 1)))) by
      rw [pow_succ]; ring, Nat.add_mul_div_left _ _ hu, Nat.add_mul_mod_self_left]
  · rw [← key, Nat.div_div_eq_div_mul, ← pow_succ]

theorem vW_succ_bit {m K t u : ℕ} (hu : u < K) : vW m K (t + 1) / 2 ^ u % 2 = m * vW m K t / 2 ^ u % 2 := by
  unfold vW
  rw [bit_mod _ hu, ← bit_mod (m * (m ^ t % 2 ^ K)) hu, Nat.mul_mod_mod, bit_mod _ hu, pow_succ, Nat.mul_comm]

theorem carry_cell {m K t u : ℕ} (hu : u < K) :
    (m * (vW m K t / 2 ^ u % 2) + cyW m K t u) % 2 = vW m K (t + 1) / 2 ^ u % 2 ∧
      (m * (vW m K t / 2 ^ u % 2) + cyW m K t u) / 2 = cyW m K t (u + 1) := by
  obtain ⟨h1, h2⟩ := carry_step m (vW m K t) u
  exact ⟨by rw [vW_succ_bit hu]; exact h1, h2⟩

theorem cyW_zero (m K t : ℕ) : cyW m K t 0 = 0 := by simp [cyW, Nat.mod_one]

theorem vW_zero_bit {m K u : ℕ} (hu : u < K) : vW m K 0 / 2 ^ u % 2 = if u = 0 then 1 else 0 := by
  unfold vW; rw [pow_zero]; exact one_bit hu

end PhT

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
