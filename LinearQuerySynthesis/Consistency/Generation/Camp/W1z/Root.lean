import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.Tab
import LinearQuerySynthesis.Exec.ChildCost

set_option autoImplicit false

/-!
The package's half-angle chain `Exec.halfAngle b` works in `ℚ` with denominators `2^b`. Its numerators follow
an integer recursion **`haZ b`**: from `(0, 2^b)`, one step is
`C = ⌊√((2^b + P) 2^{b-1})⌋` and `(P, S) ↦ (C, ⌊S 2^b / (2C)⌋)` (**`haZ_eq`**, `b ≥ 1`). Hence
`rootRe b K = (haZ b (K - 2)).1` and `rootIm b K = (haZ b (K - 2)).2` for `K ≥ 2` (**`root_eq`**), with
`P ≤ 2^b` (**`haZ_le`**) and `S ≤ 2^{b+1}` for `b ≥ 7` (from the package's `halfAngle_bd`).

**`rootBd`**: the phase root of a level is at most `2 ^ Zae` (the bits `q` are below `Zae`, since `2^q` is
number `52` of the level).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1z

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-- **The half-angle chain in integers.** -/
def haZ (b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 2 ^ b)
  | m + 1 =>
    (Nat.sqrt ((2 ^ b + (haZ b m).1) * 2 ^ (b - 1)),
      (haZ b m).2 * 2 ^ b / (2 * Nat.sqrt ((2 ^ b + (haZ b m).1) * 2 ^ (b - 1))))

theorem haZ_eq {b : ℕ} (hb : 1 ≤ b) : ∀ m, halfAngle b m =
    ((((haZ b m).1 : ℕ) : ℚ) / 2 ^ b, (((haZ b m).2 : ℕ) : ℚ) / 2 ^ b)
  | 0 => by
    simp only [halfAngle, haZ, Nat.cast_zero, zero_div, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_self (by positivity)]
  | m + 1 => by
    have ih := haZ_eq hb m
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    simp only [halfAngle, ih, haZ, Nat.add_sub_cancel]
    set P := (haZ (b' + 1) m).1 with hP
    set S := (haZ (b' + 1) m).2 with hS
    have hq : qsqrt (b' + 1) ((1 + (P : ℚ) / 2 ^ (b' + 1)) / 2) =
        ((Nat.sqrt ((2 ^ (b' + 1) + P) * 2 ^ b') : ℕ) : ℚ) / 2 ^ (b' + 1) := by
      unfold qsqrt
      have e : (1 + (P : ℚ) / 2 ^ (b' + 1)) / 2 * 4 ^ (b' + 1) = (((2 ^ (b' + 1) + P) * 2 ^ b' : ℕ) : ℚ) := by
        push_cast
        rw [show (4 : ℚ) ^ (b' + 1) = 2 ^ (b' + 1) * 2 ^ (b' + 1) by rw [← mul_pow]; norm_num]
        field_simp
        ring
      rw [e, Nat.floor_natCast]
    rw [hq]
    set C := Nat.sqrt ((2 ^ (b' + 1) + P) * 2 ^ b') with hC
    refine Prod.ext rfl ?_
    show rndQ (b' + 1) ((S : ℚ) / 2 ^ (b' + 1) / (2 * ((C : ℚ) / 2 ^ (b' + 1)))) = _
    unfold rndQ
    have e2 : (S : ℚ) / 2 ^ (b' + 1) / (2 * ((C : ℚ) / 2 ^ (b' + 1))) * 2 ^ (b' + 1) =
        ((S * 2 ^ (b' + 1) : ℕ) : ℚ) / ((2 * C : ℕ) : ℚ) := by
      rcases Nat.eq_zero_or_pos C with h | h
      · rw [h]; simp
      · have hC0 : (C : ℚ) ≠ 0 := by positivity
        push_cast; field_simp
    rw [e2, Rat.floor_natCast_div_natCast]
    congr 1

theorem root_eq {b K : ℕ} (hb : 1 ≤ b) (hK : 2 ≤ K) :
    PhaseC.rootRe b K = ((haZ b (K - 2)).1 : ℤ) ∧ PhaseC.rootIm b K = ((haZ b (K - 2)).2 : ℤ) := by
  have hr : rootQ b K = ⟨(halfAngle b (K - 2)).1, (halfAngle b (K - 2)).2⟩ := by
    unfold rootQ; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold PhaseC.rootRe PhaseC.rootIm
  rw [hr, haZ_eq hb]
  simp only [numQ]
  have h2 : (2 : ℚ) ^ b ≠ 0 := by positivity
  constructor
  · rw [div_mul_cancel₀ _ h2, Int.floor_natCast]
  · rw [div_mul_cancel₀ _ h2, Int.floor_natCast]

theorem haZ_le {b : ℕ} (hb : 1 ≤ b) : ∀ m, (haZ b m).1 ≤ 2 ^ b
  | 0 => Nat.zero_le _
  | m + 1 => by
    have ih := haZ_le hb m
    show Nat.sqrt ((2 ^ b + (haZ b m).1) * 2 ^ (b - 1)) ≤ 2 ^ b
    have e : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ']; congr 1; omega
    have h1 : (2 ^ b + (haZ b m).1) * 2 ^ (b - 1) ≤ 2 ^ b * 2 ^ b := by
      calc (2 ^ b + (haZ b m).1) * 2 ^ (b - 1) ≤ (2 * 2 ^ b) * 2 ^ (b - 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ b * 2 ^ b := by rw [e]; ring
    calc Nat.sqrt ((2 ^ b + (haZ b m).1) * 2 ^ (b - 1)) ≤ Nat.sqrt (2 ^ b * 2 ^ b) := Nat.sqrt_le_sqrt h1
      _ = 2 ^ b := Nat.sqrt_eq _

theorem haZ_ge (b m : ℕ) :
    2 ^ b * 2 ^ (b - 1) ≤ (2 ^ b + (haZ b m).1) * 2 ^ (b - 1) :=
  Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem haZ_two {b : ℕ} (hb : 7 ≤ b) (m : ℕ) : (haZ b m).2 ≤ 2 ^ (b + 1) := by
  have h := (halfAngle_bd hb m).2.2
  rw [haZ_eq (by omega)] at h
  simp only at h
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  have h3 : (((haZ b m).2 : ℚ) / 2 ^ b : ℚ) ≤ 2 := by
    have := (abs_le.1 h).2
    exact_mod_cast this
  have h4 : ((haZ b m).2 : ℚ) ≤ 2 * 2 ^ b := by
    rwa [div_le_iff₀ (by positivity)] at h3
  have h5 : ((haZ b m).2 : ℚ) ≤ ((2 ^ (b + 1) : ℕ) : ℚ) := by
    push_cast; rw [pow_succ]; linarith
  exact_mod_cast h5

/-! ### The bound of the phase root -/

theorem Vl_52 (n p i : ℕ) : (Vl n p i).getD 52 0 = 2 ^ qB n p i := by
  unfold Vl; rw [PrmC.lvRE_val]; rfl

theorem qB_ge (n p i : ℕ) : 11 ≤ qB n p i := by unfold qB Exec.phaseBits; omega

theorem estar_ge (n p : ℕ) : 2 ≤ estar (Prm.L n p) := by
  have hL := PrmC.one_le_L n p
  unfold estar
  calc 2 = Nat.clog 2 3 := by decide
    _ ≤ Nat.clog 2 (2 * Prm.L n p + 1) := Nat.clog_mono_right _ (by omega)

theorem qB_lt (n p i : ℕ) (hi : i < Prm.J n) : qB n p i < Zae n p := by
  have h := Vl_lt (n := n) (p := p) hi.le 52
  rw [Vl_52] at h
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h

/-- **The phase root is at most `2 ^ Zae`.** -/
theorem rootBd : RootBd := by
  intro n p i hi
  have hq := qB_lt n p i hi
  have hq7 : 7 ≤ qB n p i := by have := qB_ge n p i; omega
  obtain ⟨e1, e2⟩ := root_eq (b := qB n p i) (by omega) (estar_ge n p)
  have h1 := haZ_le (b := qB n p i) (by omega) (estar (Prm.L n p) - 2)
  have h2 := haZ_two hq7 (estar (Prm.L n p) - 2)
  have h3 : 2 ^ (qB n p i + 1) ≤ 2 ^ Zae n p := Nat.pow_le_pow_right (by norm_num) hq
  have h4 : 2 ^ qB n p i ≤ 2 ^ (qB n p i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨?_, ?_⟩
  · show (PhaseC.rootRe (qB n p i) (estar (Prm.L n p))).natAbs ≤ _
    rw [e1, Int.natAbs_natCast]; omega
  · show (PhaseC.rootIm (qB n p i) (estar (Prm.L n p))).natAbs ≤ _
    rw [e2, Int.natAbs_natCast]; omega

end W1z

end IBC

end LinearQuerySynthesis

