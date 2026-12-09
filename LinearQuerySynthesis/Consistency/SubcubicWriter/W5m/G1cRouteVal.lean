import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cRouteProg
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cGatherVal

set_option autoImplicit false

/-! Supporting definitions and lemmas (`coord_inm_val`, `coord_symm_eq`, `word_one`, `word_zero`, `pow_div_mod`, `digit_pow`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP SLC ComplexWireChain ComplexFeedback ComplexFeedbackRoute

theorem coord_inm_val {d s : ℕ} (j : Fin s) : ((coord d s (.inl (.inr j)) : Fin (side d s)) : ℕ) = d + j := by
  show ((finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr j))) : Fin (d + s + d)) : ℕ) = d + j
  simp

theorem coord_symm_eq {d s : ℕ} (x : Fin (side d s)) :
    (coord d s).symm x =
      if h0 : (x : ℕ) < d then .inl (.inl ⟨x, h0⟩)
      else if h1 : (x : ℕ) < d + s then .inl (.inr ⟨x - d, by omega⟩)
      else .inr ⟨x - (d + s), by have := x.isLt; simp only [side] at this; omega⟩ := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  split_ifs with h0 h1
  · rw [coord_inl_val]
  · rw [coord_inm_val]; simp; omega
  · rw [coord_inr_val]; simp; omega

theorem word_one (e : ℕ) : DyadicM10b.word e 1 = 2 ^ e := by
  rw [DyadicM10b.word, one_mul, show (2 : ℚ) ^ e = ((2 ^ e : ℕ) : ℚ) by push_cast; rfl, Int.floor_natCast]
  push_cast; rfl

theorem word_zero (e : ℕ) : DyadicM10b.word e 0 = 0 := by
  simp [DyadicM10b.word]

theorem pow_div_mod (e t : ℕ) : 2 ^ e / 2 ^ t % 2 = if t = e then 1 else 0 := by
  rcases lt_trichotomy t e with h | h | h
  · rw [Nat.pow_div h.le (by norm_num), ite_eq_right (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, e - t = k + 1 := ⟨e - t - 1, by omega⟩
    rw [hk, pow_succ]; simp
  · subst h; simp
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h), ite_eq_right (by omega)]

theorem digit_pow (W e t : ℕ) (ht : t < W) :
    digit W (2 ^ e) t = if t = e then 1 else 0 := by
  unfold digit
  by_cases he : e < W
  · have h1 : ((2 : ℤ) ^ e % 2 ^ W) = 2 ^ e :=
      Int.emod_eq_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) he)
    rw [h1, show ((2 : ℤ) ^ e).toNat = 2 ^ e by
      rw [show (2 : ℤ) ^ e = ((2 ^ e : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast], pow_div_mod]
    split_ifs <;> norm_num
  · have h1 : ((2 : ℤ) ^ e % 2 ^ W) = 0 := by
      apply Int.emod_eq_zero_of_dvd
      exact pow_dvd_pow 2 (by omega)
    rw [h1, ite_eq_right (by omega)]
    simp

/-- **The constant wires**: wire `t < W` of `const b` is `o` exactly at `t = e` on the diagonal blocks. -/
theorem const_wire (W e z o : ℕ) (r c b : Bool) (t : ℕ) (ht : t < W) :
    (if digit W (component e r c (if b then 1 else 0)) t = 0 then z else o) =
      if b = true ∧ r = c ∧ t = e then o else z := by
  unfold component
  have hd0 : digit W 0 t = 0 := by simp [digit]
  cases b
  · by_cases hrc : r = c
    · simp [hrc, word_zero, hd0]
    · cases r <;> cases c <;> simp_all [word_zero]
  · by_cases hrc : r = c
    · simp only [hrc, ↓reduceIte]
      rw [show (1 : Exec.QC).re = 1 from rfl, word_one, digit_pow W e t ht]
      split_ifs <;> simp_all
    · cases r <;> cases c <;> simp_all [word_zero]

theorem port_part {n m : ℕ} (X : Port (n + n) (m + m)) (r c : Bool) (i : Fin n) (j : Fin m) (t : ℕ) :
    X (part r i) (part c j) t = extPort X ((if r then 1 else 0) * n + i) ((if c then 1 else 0) * m + j) t := by
  have h1 : (if r then 1 else 0) * n + (i : ℕ) < n + n := by have := i.isLt; split <;> omega
  have h2 : (if c then 1 else 0) * m + (j : ℕ) < m + m := by have := j.isLt; split <;> omega
  unfold extPort
  rw [dite_eq_left ⟨h1, h2⟩]
  congr 1 <;> apply Fin.ext <;> rw [part_val]
  · cases r <;> simp
  · cases c <;> simp

section RouteV

variable {d s : ℕ} (R : Ports d s) (W e z o : ℕ)

/-- Half and offset of a coordinate `I < 2 side`. -/
def rN (d s I : ℕ) : ℕ := if d + s + d ≤ I then 1 else 0
def i0N (d s I : ℕ) : ℕ := I - (if d + s + d ≤ I then d + s + d else 0)

/-- Index within its block of a coordinate `x < side`. -/
def iiN (d s x : ℕ) : ℕ := if x < d then x else if x < d + s then x - d else x - (d + s)

/-- **Wire `t` of entry `(I, J)` of `route … gSite`**, in the order of the program's branches. -/
def gV (I J t : ℕ) : ℕ :=
  if i0N d s I < d ∧ d + s ≤ i0N d s J then
    extPort R.A (rN d s I * d + iiN d s (i0N d s I)) (rN d s J * d + iiN d s (i0N d s J)) t
  else if i0N d s I < d ∧ d ≤ i0N d s J ∧ i0N d s J < d + s then
    extPort R.B (rN d s I * d + iiN d s (i0N d s I)) (rN d s J * s + iiN d s (i0N d s J)) t
  else if d ≤ i0N d s I ∧ i0N d s I < d + s ∧ d + s ≤ i0N d s J then
    extPort R.C (rN d s I * s + iiN d s (i0N d s I)) (rN d s J * d + iiN d s (i0N d s J)) t
  else if d ≤ i0N d s I ∧ i0N d s I < d + s ∧ d ≤ i0N d s J ∧ i0N d s J < d + s then
    extPort R.D (rN d s I * s + iiN d s (i0N d s I)) (rN d s J * s + iiN d s (i0N d s J)) t
  else if d + s ≤ i0N d s I ∧ d + s ≤ i0N d s J ∧ iiN d s (i0N d s I) = iiN d s (i0N d s J) ∧
      rN d s I = rN d s J ∧ t = e then o else z

/-- **Wire `t` of entry `(I, J)` of `route … pSite`.** -/
def pV (I J t : ℕ) : ℕ :=
  if d ≤ i0N d s I ∧ i0N d s I < d + s ∧ d ≤ i0N d s J ∧ i0N d s J < d + s then
    extPort R.Z (rN d s I * s + iiN d s (i0N d s I)) (rN d s J * s + iiN d s (i0N d s J)) t
  else if ((i0N d s I < d ∧ i0N d s J < d) ∨ (d + s ≤ i0N d s I ∧ d + s ≤ i0N d s J)) ∧
      iiN d s (i0N d s I) = iiN d s (i0N d s J) ∧ rN d s I = rN d s J ∧ t = e then o else z

theorem i0N_lt (I : ℕ) (hI : I < side d s + side d s) : i0N d s I < side d s := by
  unfold i0N side at *; split_ifs <;> omega

theorem ix_eq (I : ℕ) (hI : I < side d s + side d s) :
    ix (⟨I, hI⟩ : Fin (side d s + side d s)) = ⟨i0N d s I, i0N_lt I hI⟩ := by
  apply Fin.ext; rw [(flag_ix _).2]; rfl

theorem flag_eq (I : ℕ) (hI : I < side d s + side d s) :
    flag (⟨I, hI⟩ : Fin (side d s + side d s)) = decide (d + s + d ≤ I) := (flag_ix _).1

theorem rN_bool (I : ℕ) : (if decide (d + s + d ≤ I) = true then 1 else 0) = rN d s I := by
  unfold rN; split_ifs <;> simp_all

theorem rN_iff (I J : ℕ) : (decide (d + s + d ≤ I) = decide (d + s + d ≤ J)) ↔ rN d s I = rN d s J := by
  unfold rN; by_cases h1 : d + s + d ≤ I <;> by_cases h2 : d + s + d ≤ J <;> simp [h1, h2]

theorem rN_iff2 (I J : ℕ) : (d + s + d ≤ I ↔ d + s + d ≤ J) ↔ rN d s I = rN d s J := by
  unfold rN; by_cases h1 : d + s + d ≤ I <;> by_cases h2 : d + s + d ≤ J <;> simp [h1, h2]

theorem routeG_val (I J t : ℕ) (hI : I < side d s + side d s) (hJ : J < side d s + side d s) (ht : t < W) :
    extPort (route R W e z o gSite) I J t = gV R e z o I J t := by
  unfold extPort
  rw [dite_eq_left ⟨hI, hJ⟩]
  unfold route
  rw [ix_eq I hI, ix_eq J hJ, flag_eq I hI, flag_eq J hJ, coord_symm_eq, coord_symm_eq]
  have hx := i0N_lt I hI
  have hy := i0N_lt J hJ
  simp only [side] at hx hy
  unfold gV
  by_cases a0 : i0N d s I < d <;> by_cases a1 : i0N d s I < d + s <;> by_cases b0 : i0N d s J < d <;>
    by_cases b1 : i0N d s J < d + s
  all_goals simp only [a0, a1, b0, b1, dite_true, dite_false, gSite, wire, port_part, rN_bool, iiN,
    ite_true, ite_false]
  all_goals (try rw [const_wire W e z o _ _ _ t ht])
  all_goals (try simp only [not_lt] at a0 a1 b0 b1)
  all_goals simp_all [rN_iff2, Fin.ext_iff]
  all_goals first | omega | (split_ifs <;> first | rfl | omega)

theorem routeP_val (I J t : ℕ) (hI : I < side d s + side d s) (hJ : J < side d s + side d s) (ht : t < W) :
    extPort (route R W e z o pSite) I J t = pV R e z o I J t := by
  unfold extPort
  rw [dite_eq_left ⟨hI, hJ⟩]
  unfold route
  rw [ix_eq I hI, ix_eq J hJ, flag_eq I hI, flag_eq J hJ, coord_symm_eq, coord_symm_eq]
  have hx := i0N_lt I hI
  have hy := i0N_lt J hJ
  simp only [side] at hx hy
  unfold pV
  by_cases a0 : i0N d s I < d <;> by_cases a1 : i0N d s I < d + s <;> by_cases b0 : i0N d s J < d <;>
    by_cases b1 : i0N d s J < d + s
  all_goals simp only [a0, a1, b0, b1, dite_true, dite_false, pSite, wire, port_part, rN_bool, iiN,
    ite_true, ite_false]
  all_goals (try rw [const_wire W e z o _ _ _ t ht])
  all_goals (try simp only [not_lt] at a0 a1 b0 b1)
  all_goals simp_all [rN_iff2, Fin.ext_iff]
  all_goals first | omega | (split_ifs <;> first | rfl | omega)

end RouteV

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
