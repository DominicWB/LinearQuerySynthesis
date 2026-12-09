import LinearQuerySynthesis.Consistency.UniformQGen.TW6.AbGen

set_option autoImplicit false

/-!
* `cnt_clog`: `#{i < K: 2^i < x} = Nat.clog 2 x` when `x ≤ 2^K`.
* `cnt_J`: `#{k < 180 n: scheduleNext^[k] (2^n) ≥ 256} = Prm.J n`.
* `sqI_*`: the bit-by-bit square root keeps `r² ≤ N < (r + 2^{B+1-i})²` and ends in `Nat.sqrt N`.
* `hN`, `halfAngle_hN`: `Exec.halfAngle b k = (C_k / 2^b, S_k / 2^b)` for the integer chain
  `C' = Nat.sqrt ((2^b + C) 2^{b-1})`, `S' = S 2^b / (2 C')`, with `C, S ≤ 2^b` (`hN_bd`).
* `rnd_div64`: `rnd r (C / 2^{r+6}) = (C + 32) / 64`; `encAB_abE`: the encoded coefficients.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW6

open Exec Gen

/-! ### Counting -/

/-- `f 0 + … + f (K - 1)`. -/
def cntL (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | K + 1 => cntL f K + f K

theorem itS_cnt (f : ℕ → ℤ) : ∀ K : ℕ, itS (fun i s => s + f i) 0 K 0 = cntL f K
  | 0 => rfl
  | K + 1 => by rw [itS_succ, itS_cnt f K, Nat.zero_add]; rfl

theorem cntL_lt (c : ℕ) : ∀ K : ℕ, cntL (fun i => if i < c then 1 else 0) K = ((min K c : ℕ) : ℤ)
  | 0 => by simp [cntL]
  | K + 1 => by
    rw [cntL, cntL_lt c K, Nat.min_def, Nat.min_def]
    by_cases h : K < c
    · simp only [h, ite_true]
      split_ifs <;> push_cast <;> omega
    · simp only [h, ite_false]
      split_ifs <;> push_cast <;> omega

theorem cnt_clog {x K : ℕ} (hx : x ≤ 2 ^ K) :
    cntL (fun i => if (2 : ℤ) ^ i < (x : ℤ) then 1 else 0) K = (Nat.clog 2 x : ℤ) := by
  have e : (fun i : ℕ => if (2 : ℤ) ^ i < (x : ℤ) then (1 : ℤ) else 0) =
      fun i => if i < Nat.clog 2 x then 1 else 0 := by
    funext i
    have h1 : (2 : ℤ) ^ i < (x : ℤ) ↔ i < Nat.clog 2 x := by
      rw [Nat.lt_clog_iff_pow_lt (by norm_num)]
      exact_mod_cast Iff.rfl
    simp only [h1]
  rw [e, cntL_lt]
  have := Nat.clog_le_of_le_pow hx
  congr 1
  omega

/-! ### The schedule -/

/-- The schedule step on integers (`schStepP`). -/
def schZ (x : ℤ) : ℤ := x - (if 256 ≤ x then 1 else 0) * (x / 128)

theorem schZ_cast (d : ℕ) : schZ (d : ℤ) = ((scheduleNext d : ℕ) : ℤ) := by
  unfold schZ scheduleNext
  by_cases h : 256 ≤ d
  · have h' : (256 : ℤ) ≤ d := by exact_mod_cast h
    simp only [h', h, ite_true]
    have : d / 128 ≤ d := Nat.div_le_self d 128
    push_cast [this]
    ring
  · have h' : ¬ (256 : ℤ) ≤ d := by exact_mod_cast h
    simp only [h', h, ite_false]
    ring

theorem schZ_iter (d : ℕ) : ∀ k : ℕ, schZ^[k] (d : ℤ) = ((scheduleNext^[k] d : ℕ) : ℤ)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', schZ_iter d k, schZ_cast, Function.iterate_succ_apply' scheduleNext]

theorem sched_fix {d : ℕ} (hd : d < 256) (t : ℕ) : scheduleNext^[t] d = d :=
  Function.iterate_fixed (by simp [scheduleNext]; omega) t

theorem J_le (n : ℕ) : Prm.J n ≤ 180 * n := Nat.find_min' _ (schedule_reaches n)

theorem sched_ge_iff (n k : ℕ) : 256 ≤ scheduleNext^[k] (2 ^ n) ↔ k < Prm.J n := by
  unfold Prm.J
  constructor
  · intro h
    by_contra hk
    push Not at hk
    have hJ := Nat.find_spec (Prm.schedule_exists n)
    have e : scheduleNext^[k] (2 ^ n) = scheduleNext^[Nat.find (Prm.schedule_exists n)] (2 ^ n) := by
      rw [show k = (k - Nat.find (Prm.schedule_exists n)) + Nat.find (Prm.schedule_exists n) by omega,
        Function.iterate_add_apply]
      exact sched_fix hJ _
    omega
  · intro hk
    have := Nat.find_min (Prm.schedule_exists n) hk
    omega

theorem cnt_J (n : ℕ) :
    cntL (fun k => if (256 : ℤ) ≤ ((scheduleNext^[k] (2 ^ n) : ℕ) : ℤ) then 1 else 0) (180 * n) =
      (Prm.J n : ℤ) := by
  have e : (fun k : ℕ => if (256 : ℤ) ≤ ((scheduleNext^[k] (2 ^ n) : ℕ) : ℤ) then (1 : ℤ) else 0) =
      fun k => if k < Prm.J n then 1 else 0 := by
    funext k
    have h1 : (256 : ℤ) ≤ ((scheduleNext^[k] (2 ^ n) : ℕ) : ℤ) ↔ k < Prm.J n := by
      rw [← sched_ge_iff]
      exact_mod_cast Iff.rfl
    simp only [h1]
  rw [e, cntL_lt]
  have := J_le n
  congr 1
  omega

/-! ### The square root, bit by bit -/

/-- One step of the root (bits `B, B - 1, …`). -/
def sqG (N : ℤ) (B : ℕ) (i : ℕ) (r : ℤ) : ℤ :=
  r + (if (r + 2 ^ (B - i)) * (r + 2 ^ (B - i)) ≤ N then 1 else 0) * 2 ^ (B - i)

/-- The invariant of the root. -/
def sqI (N : ℤ) (B : ℕ) (i : ℕ) (r : ℤ) : Prop :=
  0 ≤ r ∧ r * r ≤ N ∧ N < (r + 2 ^ (B + 1 - i)) * (r + 2 ^ (B + 1 - i))

theorem sqI_zero {N : ℤ} (h0 : 0 ≤ N) {B : ℕ} (hN : N < 4 ^ (B + 1)) : sqI N B 0 0 := by
  refine ⟨le_rfl, by simpa using h0, ?_⟩
  have : (4 : ℤ) ^ (B + 1) = 2 ^ (B + 1) * 2 ^ (B + 1) := by
    rw [← mul_pow]; norm_num
  simpa [this] using hN

theorem sqI_step {N : ℤ} {B i : ℕ} (hi : i < B + 1) {r : ℤ} (h : sqI N B i r) :
    sqI N B (i + 1) (sqG N B i r) := by
  obtain ⟨h0, h1, h2⟩ := h
  have e1 : (2 : ℤ) ^ (B + 1 - i) = 2 * 2 ^ (B - i) := by
    rw [show B + 1 - i = (B - i) + 1 by omega, pow_succ]; ring
  have e2 : B + 1 - (i + 1) = B - i := by omega
  rw [e1] at h2
  unfold sqG
  rw [sqI, e2]
  have hP : (0 : ℤ) < 2 ^ (B - i) := by positivity
  generalize (2 : ℤ) ^ (B - i) = P at hP h2 ⊢
  split_ifs with hc
  · refine ⟨?_, by linarith, ?_⟩
    · nlinarith
    · nlinarith
  · push Not at hc
    exact ⟨by linarith, by linarith, by linarith⟩

theorem sqI_pos {N : ℤ} {B i : ℕ} {r : ℤ} (h : sqI N B i r) : 0 ≤ r := h.1

/-- The root is below `2^{B+1}` when `N < 4^{B+1}`. -/
theorem sqI_lt {N : ℤ} {B i : ℕ} {r : ℤ} (h : sqI N B i r) (hN : N < 4 ^ (B + 1)) : r < 2 ^ (B + 1) := by
  obtain ⟨h0, h1, -⟩ := h
  have : (4 : ℤ) ^ (B + 1) = 2 ^ (B + 1) * 2 ^ (B + 1) := by
    rw [← mul_pow]; norm_num
  rw [this] at hN
  have hQ : (0 : ℤ) < 2 ^ (B + 1) := by positivity
  generalize (2 : ℤ) ^ (B + 1) = Q at hQ hN ⊢
  nlinarith

theorem sqI_fin {Nn B : ℕ} {r : ℤ} (h : sqI (Nn : ℤ) B (B + 1) r) : r = (Nat.sqrt Nn : ℤ) := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [Nat.sub_self, pow_zero] at h2
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  congr 1
  apply Nat.eq_sqrt.2
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

theorem itS_sqrt {Nn B : ℕ} (hN : (Nn : ℤ) < 4 ^ (B + 1)) :
    itS (sqG (Nn : ℤ) B) 0 (B + 1) 0 = (Nat.sqrt Nn : ℤ) := by
  have key : ∀ k, k ≤ B + 1 → sqI (Nn : ℤ) B k (itS (sqG (Nn : ℤ) B) 0 k 0) := by
    intro k
    induction k with
    | zero => intro _; exact sqI_zero (by positivity) hN
    | succ k ih =>
      intro hk
      rw [itS_succ, Nat.zero_add]
      exact sqI_step (by omega) (ih (by omega))
  exact sqI_fin (key (B + 1) le_rfl)

/-! ### The half-angle chain on integers -/

/-- One step: `C' = Nat.sqrt ((2^b + C) 2^{b-1})`, `S' = S 2^b / (2 C')`. -/
def hStep (b : ℕ) (q : ℕ × ℕ) : ℕ × ℕ :=
  (Nat.sqrt ((2 ^ b + q.1) * 2 ^ (b - 1)), q.2 * 2 ^ b / (Nat.sqrt ((2 ^ b + q.1) * 2 ^ (b - 1)) * 2))

/-- **The half-angle chain at `b` bits, scaled by `2^b`.** -/
def hN (b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 2 ^ b)
  | k + 1 => hStep b (hN b k)

theorem hStep_bd {b : ℕ} (hb : 1 ≤ b) {q : ℕ × ℕ} (h1 : q.1 ≤ 2 ^ b) (h2 : q.2 ≤ 2 ^ b) :
    2 ^ (b - 1) ≤ (hStep b q).1 ∧ (hStep b q).1 ≤ 2 ^ b ∧ (hStep b q).2 ≤ q.2 := by
  have eP : 2 ^ b = 2 * 2 ^ (b - 1) := by
    rw [← pow_succ']; congr 1; omega
  unfold hStep
  obtain ⟨C, S⟩ := q
  simp only at h1 h2 ⊢
  generalize 2 ^ (b - 1) = H at eP ⊢
  generalize 2 ^ b = P at eP h1 h2 ⊢
  subst eP
  have hlo : H ≤ Nat.sqrt ((2 * H + C) * H) := by
    rw [Nat.le_sqrt]; nlinarith
  have hhi : Nat.sqrt ((2 * H + C) * H) ≤ 2 * H := by
    exact Nat.lt_succ_iff.1 (Nat.sqrt_lt'.2 (by nlinarith))
  refine ⟨hlo, hhi, ?_⟩
  rcases Nat.eq_zero_or_pos H with hH | hH
  · subst hH; simp
  calc S * (2 * H) / (Nat.sqrt ((2 * H + C) * H) * 2) ≤ S * (2 * H) / (H * 2) :=
        Nat.div_le_div_left (by omega) (by positivity)
    _ = S := by rw [show H * 2 = 2 * H by ring]; exact Nat.mul_div_cancel S (by omega)

theorem hN_bd {b : ℕ} (hb : 1 ≤ b) : ∀ k, (hN b k).1 ≤ 2 ^ b ∧ (hN b k).2 ≤ 2 ^ b
  | 0 => by simp [hN]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := hN_bd hb k
    obtain ⟨-, h3, h4⟩ := hStep_bd hb h1 h2
    exact ⟨h3, h4.trans h2⟩

theorem hN_pos {b : ℕ} (hb : 1 ≤ b) (k : ℕ) : 2 ^ (b - 1) ≤ (hN b (k + 1)).1 := by
  obtain ⟨h1, h2⟩ := hN_bd hb k
  exact (hStep_bd hb h1 h2).1

theorem halfAngle_hN {b : ℕ} (hb : 1 ≤ b) :
    ∀ k, Exec.halfAngle b k = (((hN b k).1 : ℚ) / 2 ^ b, ((hN b k).2 : ℚ) / 2 ^ b)
  | 0 => by
    simp [Exec.halfAngle, hN]
  | k + 1 => by
    have ih := halfAngle_hN hb k
    obtain ⟨h1, h2⟩ := hN_bd hb k
    have hpos := hN_pos hb k
    simp only [Exec.halfAngle, ih]
    show (Exec.qsqrt b ((1 + ((hN b k).1 : ℚ) / 2 ^ b) / 2), Exec.rndQ b (((hN b k).2 : ℚ) / 2 ^ b /
      (2 * Exec.qsqrt b ((1 + ((hN b k).1 : ℚ) / 2 ^ b) / 2)))) = _
    have eP : (2 : ℚ) ^ b = 2 * 2 ^ (b - 1) := by
      rw [← pow_succ']; congr 1; omega
    have eN : (2 : ℕ) ^ b = 2 * 2 ^ (b - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hq : Exec.qsqrt b ((1 + ((hN b k).1 : ℚ) / 2 ^ b) / 2) =
        ((hN b (k + 1)).1 : ℚ) / 2 ^ b := by
      unfold Exec.qsqrt
      congr 2
      show _ = Nat.sqrt ((2 ^ b + (hN b k).1) * 2 ^ (b - 1))
      congr 1
      have e4 : ((1 + ((hN b k).1 : ℚ) / 2 ^ b) / 2 * 4 ^ b) =
          (((2 ^ b + (hN b k).1) * 2 ^ (b - 1) : ℕ) : ℚ) := by
        rw [show (4 : ℚ) ^ b = 2 ^ b * 2 ^ b by rw [← mul_pow]; norm_num]
        push_cast
        rw [eP]
        field_simp
      rw [e4, Nat.floor_natCast]
    rw [hq]
    congr 1
    set c := (hN b (k + 1)).1 with hc
    have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hpos
    unfold Exec.rndQ
    have e5 : ((hN b k).2 : ℚ) / 2 ^ b / (2 * ((c : ℚ) / 2 ^ b)) * 2 ^ b =
        ((((hN b k).2 * 2 ^ b : ℕ) : ℤ) : ℚ) / ((c * 2 : ℕ) : ℚ) := by
      have : (0 : ℚ) < c := by exact_mod_cast hc0
      push_cast
      field_simp
    rw [e5, Rat.floor_intCast_div_natCast, ← Int.natCast_div]
    show _ = (((hStep b (hN b k)).2 : ℕ) : ℚ) / 2 ^ b
    rfl

/-! ### Rounding and the encoded coefficients -/

theorem rnd_div64 (r C : ℕ) : Refined.RS.GenA2.rnd r ((C : ℚ) / 2 ^ (r + 6)) = (((C + 32) / 64 : ℕ) : ℤ) := by
  unfold Refined.RS.GenA2.rnd
  rw [round_eq]
  have e : (2 : ℚ) ^ r * ((C : ℚ) / 2 ^ (r + 6)) + 1 / 2 = (((C + 32 : ℕ) : ℤ) : ℚ) / ((64 : ℕ) : ℚ) := by
    rw [pow_add]
    push_cast
    field_simp
    ring
  rw [e, Rat.floor_intCast_div_natCast, ← Int.natCast_div]

/-- The pair written for the chain index `k` at precision `r`. -/
def abPair (r k : ℕ) : List ℤ :=
  [((((hN (r + 6) k).1 + 32) / 64 : ℕ) : ℤ), 0 - ((((hN (r + 6) k).2 + 32) / 64 : ℕ) : ℤ)]

theorem encAB_abE (r E : ℕ) :
    encAB (Refined.RS.GenA2.abE r E) = (List.range E).flatMap fun j => abPair r (E - 1 - j) := by
  unfold encAB
  have e : (fun j : Fin E => [(Refined.RS.GenA2.abE r E j).1, (Refined.RS.GenA2.abE r E j).2]) =
      fun j : Fin E => abPair r (E - 1 - (j : ℕ)) := by
    funext j
    simp only [Refined.RS.GenA2.abE, abPair, halfAngle_hN (by omega : 1 ≤ r + 6), rnd_div64]
    ring_nf
  rw [e, ← List.map_coe_finRange_eq_range, List.flatMap_map]

end TW6

end LP

end IBC

end LinearQuerySynthesis
