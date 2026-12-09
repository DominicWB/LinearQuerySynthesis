/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Mag

/-!
# A crude static bound

If every variable of an expression `e` has static bound at most `2^V` and every constant is at most
`2^V` (`CBd B V e`, `V ≥ 1`), then every node of `e` has static bound at most `2^{V(|e| + 1)}`
(`mag_le_crude`), so the static check passes as soon as `V (|e| + 1) < W - 1` (`MO_crude`).
-/

namespace LinearQuerySynthesis

namespace SLC

namespace WExp

/-- Every variable and every constant of the expression is at most `2^V`. -/
def CBd (B : ℕ → ℕ) (V : ℕ) : WExp → Prop
  | var u => B u ≤ 2 ^ V
  | cst c => c.natAbs ≤ 2 ^ V
  | add a b => a.CBd B V ∧ b.CBd B V
  | sub a b => a.CBd B V ∧ b.CBd B V
  | mul a b => a.CBd B V ∧ b.CBd B V
  | sar a _ => a.CBd B V

variable {B : ℕ → ℕ} {V : ℕ}

theorem two_add_le {x y : ℕ} (hV : 1 ≤ V) (a b : ℕ) (ha : x ≤ 2 ^ (V * (a + 1)))
    (hb : y ≤ 2 ^ (V * (b + 1))) : x + y ≤ 2 ^ (V * (a + b + 1 + 1)) := by
  have h1 : 2 ^ (V * (a + 1)) ≤ 2 ^ (V * (a + b + 1 + 1) - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by
      have : V * (a + 1) + V * b + V = V * (a + b + 1 + 1) := by ring
      have : V * b + V ≥ 1 := by nlinarith
      omega)
  have h2 : 2 ^ (V * (b + 1)) ≤ 2 ^ (V * (a + b + 1 + 1) - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by
      have : V * (b + 1) + V * a + V = V * (a + b + 1 + 1) := by ring
      have : V * a + V ≥ 1 := by nlinarith
      omega)
  have e : 2 ^ (V * (a + b + 1 + 1)) = 2 * 2 ^ (V * (a + b + 1 + 1) - 1) := by
    rw [← pow_succ']
    congr 1
    have : V * (a + b + 1 + 1) ≥ 1 := by nlinarith
    omega
  omega

/-- **The crude bound**: every node is at most `2^{V(|e| + 1)}`. -/
theorem mag_le_crude (hV : 1 ≤ V) (e : WExp) (h : e.CBd B V) : e.mag B ≤ 2 ^ (V * (e.size + 1)) := by
  induction e with
  | var u =>
    simp only [mag, size, CBd] at h ⊢
    simpa using h
  | cst c =>
    simp only [mag, size, CBd] at h ⊢
    exact h.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  | add a b iha ihb =>
    simp only [mag, size, CBd] at h ⊢
    exact two_add_le hV _ _ (iha h.1) (ihb h.2)
  | sub a b iha ihb =>
    simp only [mag, size, CBd] at h ⊢
    exact two_add_le hV _ _ (iha h.1) (ihb h.2)
  | mul a b iha ihb =>
    simp only [mag, size, CBd] at h ⊢
    calc a.mag B * b.mag B ≤ 2 ^ (V * (a.size + 1)) * 2 ^ (V * (b.size + 1)) :=
          Nat.mul_le_mul (iha h.1) (ihb h.2)
      _ = 2 ^ (V * (a.size + b.size + 1 + 1)) := by rw [← pow_add]; ring_nf
  | sar a c iha =>
    simp only [mag, size, CBd] at h ⊢
    exact (iha h).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))

theorem magOK_crude {W : ℕ} (hV : 1 ≤ V) (e : WExp) (h : e.CBd B V)
    (hW : V * (e.size + 1) < W - 1) : e.MagOK B W := by
  induction e with
  | var u =>
    simp only [MagOK, CBd, size] at h hW ⊢
    exact lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by omega))
  | cst c =>
    simp only [MagOK, CBd, size] at h hW ⊢
    exact lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by nlinarith))
  | add a b iha ihb =>
    have hm := mag_le_crude (B := B) hV (add a b) h
    simp only [MagOK, CBd, size, mag] at h hW hm ⊢
    have hs : V * (a.size + 1) < W - 1 := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hW
    have hs' : V * (b.size + 1) < W - 1 := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hW
    exact ⟨iha h.1 hs, ihb h.2 hs', lt_of_le_of_lt hm (Nat.pow_lt_pow_right (by norm_num) hW)⟩
  | sub a b iha ihb =>
    have hm := mag_le_crude (B := B) hV (sub a b) h
    simp only [MagOK, CBd, size, mag] at h hW hm ⊢
    have hs : V * (a.size + 1) < W - 1 := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hW
    have hs' : V * (b.size + 1) < W - 1 := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hW
    exact ⟨iha h.1 hs, ihb h.2 hs', lt_of_le_of_lt hm (Nat.pow_lt_pow_right (by norm_num) hW)⟩
  | mul a b iha ihb =>
    have hm := mag_le_crude (B := B) hV (mul a b) h
    simp only [MagOK, CBd, size, mag] at h hW hm ⊢
    have hs : V * (a.size + 1) < W - 1 := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hW
    have hs' : V * (b.size + 1) < W - 1 := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hW
    exact ⟨iha h.1 hs, ihb h.2 hs', lt_of_le_of_lt hm (Nat.pow_lt_pow_right (by norm_num) hW)⟩
  | sar a c iha =>
    simp only [MagOK, CBd, size] at h hW ⊢
    exact iha h (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hW)

/-- **The crude static check.** -/
theorem MO_crude {W : ℕ} {e : WExp} (hV : 1 ≤ V) (h : e.CBd B V) (hW : V * (e.size + 1) < W - 1) :
    MO B W e (2 ^ (V * (e.size + 1))) :=
  ⟨magOK_crude hV e h hW, mag_le_crude hV e h⟩

/-- The crude static check gives the range condition. -/
theorem allIn_crude {W : ℕ} {G : ℕ → ℤ} {e : WExp} (hV : 1 ≤ V)
    (h : e.CBd (fun u => (G u).natAbs) V) (hW : V * (e.size + 1) < W - 1) : e.AllIn W G :=
  allIn_of_MO (MO_crude hV h hW)

/-! ### The bound on composite expressions -/

theorem CBd_sumE : ∀ {l : List WExp}, (∀ e ∈ l, e.CBd B V) → (sumE l).CBd B V
  | [], _ => by show (0 : ℤ).natAbs ≤ 2 ^ V; simp
  | e :: es, h => ⟨h e List.mem_cons_self, CBd_sumE fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem CBd_geZ {W : ℕ} {e : WExp} (h : e.CBd B V) : (geZ W e).CBd B V := by
  refine ⟨?_, h⟩
  show (1 : ℤ).natAbs ≤ 2 ^ V
  simpa using Nat.one_le_two_pow

theorem CBd_mono {V' : ℕ} (hV : V ≤ V') (e : WExp) (h : e.CBd B V) : e.CBd B V' := by
  induction e with
  | var _ => exact (show _ ≤ _ from h).trans (Nat.pow_le_pow_right (by norm_num) hV)
  | cst _ => exact (show _ ≤ _ from h).trans (Nat.pow_le_pow_right (by norm_num) hV)
  | add _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | sub _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | mul _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | sar _ _ iha => exact iha h

theorem CBd_cst {c : ℤ} (h : c.natAbs ≤ 2 ^ V) : (cst c).CBd B V := h

theorem CBd_var {u : ℕ} (h : B u ≤ 2 ^ V) : (var u).CBd B V := h

theorem CBd_sumE_mem : ∀ {l : List WExp}, (sumE l).CBd B V → ∀ e ∈ l, e.CBd B V
  | [], _, _, he => absurd he (by simp)
  | e :: es, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact CBd_sumE_mem h.2 x hx

theorem mag_sumE_crude {l : List WExp} {c : ℕ} (hV : 1 ≤ V) (hb : ∀ e ∈ l, e.CBd B V)
    (hs : ∀ e ∈ l, e.size ≤ c) : (sumE l).mag B ≤ l.length * 2 ^ (V * (c + 1)) := by
  rw [mag_sumE]
  have := List.sum_le_length_nsmul (l.map fun e => e.mag B) (2 ^ (V * (c + 1))) (fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact (mag_le_crude hV e (hb e he)).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by have := hs e he; omega))))
  simpa using this

/-- **The crude check of a sum of small terms.** -/
theorem magOK_sumE_crude {W : ℕ} {l : List WExp} {c : ℕ} (hV : 1 ≤ V) (hb : ∀ e ∈ l, e.CBd B V)
    (hs : ∀ e ∈ l, e.size ≤ c) (hW1 : V * (c + 1) < W - 1)
    (hW2 : l.length * 2 ^ (V * (c + 1)) < 2 ^ (W - 1)) : (sumE l).MagOK B W := by
  refine magOK_sumE l (fun e he => magOK_crude hV e (hb e he)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by have := hs e he; omega)) hW1)) ?_
  have := mag_sumE_crude hV hb hs
  rw [mag_sumE] at this
  exact lt_of_le_of_lt this hW2

end WExp

end SLC

end LinearQuerySynthesis
