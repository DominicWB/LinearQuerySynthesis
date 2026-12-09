/-
Arithmetic precision bounds for Eq. (H.23).

With the preparation error of the reference paid twice in the complete circuit, the block error is
  2^{-(p+1)}/8 + (32 L_26 + 4096 J) 2^{-r} + (53 d₀ + 2 e_*)·8·2^{-r}
(the term `J·24·2 e_*·8·2^{-r}` of `refined_wire_compiled_ref` replaced by `2 e_*·8·2^{-r}`).

* **`err_twice_le`**: this is at most `2^{-p}/8` for every `r ≥ p + 95 + ⌈log₂(J + e_* + 2)⌉`.
* **`err_twice_le_H23`**: the same for `r ≥ p + ⌈log₂(C (J + e_* + 2))⌉ + C` with `C = 95`, the
  literal form of Eq. (H.23) with `E = e_*`.
* `prec_H23_le_rCh`, `err_twice_le_ch`: the precision `rCh` of the channel theorems is at least
  the precision of `err_twice_le`, so the bound holds at `rCh` (the form of `err_le_ch`).
* `err_twice_le_old`: for `1 ≤ J` the twice-paid error is at most the error of
  `refined_wire_compiled_ref`.

These are real-number arithmetic bounds; the circuit-level twice-paid reference theorem
(`refined_wire_compiled_ref_twice`) and full precision-range channel endpoint are proved in `RefTwiceEndpoint.lean`.
-/
import LinearQuerySynthesis.Refined.ChanW

/-!
# Eq. (H.23): the arithmetic of the coefficient precision

* `Refined.RS.err_twice_le`, `err_twice_le_H23`: with the reference preparation paid twice, the block
  error is at most `2^{-p}/8` for `r ≥ p + ⌈log₂(95 (J + e_* + 2))⌉ + 95`, the form of Eq. (H.23).
* Scope: arithmetic bounds only; the circuit-level twice-paid block error and the full `rH23` channel
  endpoint (`refined_wire_sharp_channel_H23`) are proved in `Consistency/RefTwiceEndpoint.lean`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Bin

/-- **The coefficient precision of Eq. (H.23)**, with explicit constants: with the reference
preparation paid twice, the block error is at most `2^{-p}/8` for
`r ≥ p + 95 + ⌈log₂(J + e_* + 2)⌉`. -/
theorem err_twice_le (n p r : ℕ)
    (hr : p + 95 + Nat.clog 2 (Prm.J n + estar (Prm.L n p) + 2) ≤ r) :
    (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
      (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) + 2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))) ≤
      (1 / 2 : ℝ) ^ p / 8 := by
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = Prm.J n + estar (Prm.L n p) + 2 := ⟨_, rfl⟩
  rw [← hMdef] at hr
  have hdn : Prm.d₀ n ≤ 255 := Nat.lt_succ_iff.1 (Prm.ok n p).hd0'
  have hpow : 2 ^ (p + 95) * M ≤ 2 ^ r := by
    have h1 : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num) M
    calc 2 ^ (p + 95) * M ≤ 2 ^ (p + 95) * 2 ^ Nat.clog 2 M := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (p + 95 + Nat.clog 2 M) := by ring
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hpowR : (2 : ℝ) ^ p * 2 ^ 95 * (M : ℝ) ≤ 2 ^ r := by
    have := hpow
    rw [pow_add] at this
    exact_mod_cast this
  have hL := ampLip_26_le
  have hd : (Prm.d₀ n : ℝ) ≤ 255 := by exact_mod_cast hdn
  have hJ0 : (0 : ℝ) ≤ Prm.J n := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ estar (Prm.L n p) := Nat.cast_nonneg _
  have hMR : (M : ℝ) = (Prm.J n : ℝ) + estar (Prm.L n p) + 2 := by
    rw [hMdef]; push_cast; ring
  have hC : 32 * ampLip 26 + 4096 * (Prm.J n : ℝ) + 424 * Prm.d₀ n +
      16 * estar (Prm.L n p) ≤ 2 ^ 91 * (M : ℝ) := by
    have h85 : (32 : ℝ) * 2 ^ 85 = 2 ^ 90 := by norm_num
    have hbig : (108120 : ℝ) ≤ 2 ^ 90 := by norm_num
    have h4096 : (4096 : ℝ) ≤ 2 ^ 91 := by norm_num
    have h16 : (16 : ℝ) ≤ 2 ^ 91 := by norm_num
    have h91 : (2 : ℝ) ^ 91 * 2 = 2 ^ 90 + 2 ^ 90 + 2 ^ 90 + 2 ^ 90 := by norm_num
    have e1 : 4096 * (Prm.J n : ℝ) ≤ 2 ^ 91 * Prm.J n := mul_le_mul_of_nonneg_right h4096 hJ0
    have e2 : 16 * (estar (Prm.L n p) : ℝ) ≤ 2 ^ 91 * estar (Prm.L n p) :=
      mul_le_mul_of_nonneg_right h16 he0
    have e3 : (2 : ℝ) ^ 91 * (M : ℝ) =
        2 ^ 91 * Prm.J n + 2 ^ 91 * estar (Prm.L n p) + 2 ^ 91 * 2 := by rw [hMR]; ring
    have h090 : (0 : ℝ) ≤ 2 ^ 90 := by positivity
    linarith
  set x : ℝ := 1 / 2 ^ r with hx
  have hx0 : 0 ≤ x := by positivity
  have hxR : x * 2 ^ r = 1 := by rw [hx]; field_simp
  have hy : (1 / 2 : ℝ) ^ p * 2 ^ p = 1 := by rw [← mul_pow]; norm_num
  have hp0 : 0 < (2 : ℝ) ^ p := by positivity
  have hw : x * (M : ℝ) * 2 ^ 95 ≤ (1 / 2 : ℝ) ^ p := by
    have h1 : x * ((2 : ℝ) ^ p * 2 ^ 95 * (M : ℝ)) ≤ 1 := by
      calc x * ((2 : ℝ) ^ p * 2 ^ 95 * (M : ℝ)) ≤ x * 2 ^ r :=
            mul_le_mul_of_nonneg_left hpowR hx0
        _ = 1 := hxR
    have h2 : (x * (M : ℝ) * 2 ^ 95) * 2 ^ p ≤ (1 / 2 : ℝ) ^ p * 2 ^ p := by
      rw [hy]
      calc (x * (M : ℝ) * 2 ^ 95) * 2 ^ p = x * ((2 : ℝ) ^ p * 2 ^ 95 * (M : ℝ)) := by ring
        _ ≤ 1 := h1
    exact le_of_mul_le_mul_right h2 hp0
  have hsplit : (1 / 2 : ℝ) ^ (p + 1) / 8 = (1 / 2 : ℝ) ^ p / 16 := by
    rw [pow_succ]; ring
  rw [hsplit]
  have hCx : (32 * ampLip 26 + 4096 * (Prm.J n : ℝ)) * x + (53 * (Prm.d₀ n * (8 * x)) +
      2 * (estar (Prm.L n p) * (8 * x))) ≤ 2 ^ 91 * (M : ℝ) * x := by
    have : (32 * ampLip 26 + 4096 * (Prm.J n : ℝ)) * x + (53 * (Prm.d₀ n * (8 * x)) +
        2 * (estar (Prm.L n p) * (8 * x))) =
        (32 * ampLip 26 + 4096 * (Prm.J n : ℝ) + 424 * Prm.d₀ n +
          16 * estar (Prm.L n p)) * x := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hC hx0
  have hfin : 2 ^ 91 * (M : ℝ) * x = (x * (M : ℝ) * 2 ^ 95) / 16 := by ring
  linarith

/-- **Eq. (H.23) literally**, `r = p + ⌈log₂(C (J + E + 2))⌉ + C` with `E = e_*` and the absolute
constant `C = 95` (or any larger `r`). -/
theorem err_twice_le_H23 (n p r : ℕ)
    (hr : p + Nat.clog 2 (95 * (Prm.J n + estar (Prm.L n p) + 2)) + 95 ≤ r) :
    (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
      (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) + 2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))) ≤
      (1 / 2 : ℝ) ^ p / 8 := by
  refine err_twice_le n p r (le_trans ?_ hr)
  have h : Nat.clog 2 (Prm.J n + estar (Prm.L n p) + 2) ≤
      Nat.clog 2 (95 * (Prm.J n + estar (Prm.L n p) + 2)) :=
    Nat.clog_mono_right 2 (by omega)
  omega

/-- **The precision of the channel theorems is at least the precision of Eq. (H.23).** -/
theorem prec_H23_le_rCh (n p : ℕ) :
    p + 95 + Nat.clog 2 (Prm.J n + estar (Prm.L n p) + 2) ≤ rCh n p := by
  obtain ⟨U, hUdef⟩ : ∃ U : ℕ, U = 16384 * (n + p + 1) := ⟨_, rfl⟩
  have hUe : GateX.U n p = U := hUdef ▸ rfl
  have hJn : Prm.J n ≤ U := by rw [← hUe]; exact (GateX.env n p).2.2.2.1
  have hen : estar (Prm.L n p) ≤ U := by
    rw [← hUe]; exact (GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hU1 : 1 ≤ U := by omega
  have h1 : U ≤ 2 ^ Nat.clog 2 U := Nat.le_pow_clog (by norm_num) U
  have h2 : Nat.clog 2 (Prm.J n + estar (Prm.L n p) + 2) ≤ Nat.clog 2 U + 2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    omega
  show p + 95 + Nat.clog 2 (Prm.J n + estar (Prm.L n p) + 2) ≤
    p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1))
  rw [← hUdef]
  omega

/-- The twice-paid error at the precision of the channel theorems, in the form of `err_le_ch`. -/
theorem err_twice_le_ch (n p r : ℕ) (hr : rCh n p ≤ r) :
    (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
      (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) + 2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))) ≤
      (1 / 2 : ℝ) ^ p / 8 :=
  err_twice_le n p r ((prec_H23_le_rCh n p).trans hr)

/-- **The twice-paid error is at most the error of `refined_wire_compiled_ref`** when there is at
least one stage. -/
theorem err_twice_le_old (n p r : ℕ) (hJ : 1 ≤ Prm.J n) :
    (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
      (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) + 2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))) ≤
    (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
      (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
        Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  have hJR : (1 : ℝ) ≤ Prm.J n := by exact_mod_cast hJ
  have hg : (0 : ℝ) ≤ 2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r))) := by positivity
  have h1 : 2 * ((estar (Prm.L n p) : ℝ) * (8 * (1 / 2 ^ r))) ≤
      Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r))))) := by
    nlinarith
  linarith

end RS

end Refined

end LinearQuerySynthesis
