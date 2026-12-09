/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PrepStd
import LinearQuerySynthesis.Exec.QC

/-!
# Executable records: interval lengths from rational masses (Corollary D.2)

The evaluator computes the records of a preparation from rational masses: in a scan order `xs` of
the labels, the label at position `i` gets the interval length `⌊Q c_{i+1}⌋ - ⌊Q c_i⌋`, where `c_i`
is the mass of the first `i` labels (`lensQ`). With masses summing to `1`:

* `sum_lensQ`: the lengths sum to `Q`;
* `lensQ_err`: each length is within `2/Q` of its mass, `|d_x/Q - m_x| ≤ 2/Q`;
* `lensQ_eq_zero`: a label of mass `0` gets an empty interval.

**`recAmp_err`** (Corollary D.2 with approximate phases): for a unit vector `v`, records whose lengths
satisfy these three facts for the masses `‖v_x‖²` and whose phase residues are within `θ` of the
phases of `v` prepare `v` within `θ + √(2D₀/Q)`. Any scan order works, and the phases need not be
the rounded ones.
-/

open scoped BigOperators

namespace LinearQuerySynthesis

namespace Exec

section Lens

variable {X : Type*} [DecidableEq X]

/-- The interval lengths for masses `m` in the scan order, with running mass `acc`: the head label
gets `⌊Q (acc + m)⌋ - ⌊Q acc⌋`. -/
def lensAux (Q : ℕ) (m : X → ℚ) : List X → ℚ → X → ℕ
  | [], _, _ => 0
  | y :: ys, acc, x => if x = y then ⌊(Q : ℚ) * (acc + m y)⌋₊ - ⌊(Q : ℚ) * acc⌋₊
      else lensAux Q m ys (acc + m y) x

/-- **The interval lengths** of the labels in the scan order `xs` for the masses `m`. -/
def lensQ (Q : ℕ) (m : X → ℚ) (xs : List X) : X → ℕ := lensAux Q m xs 0

variable {Q : ℕ} {m : X → ℚ}

theorem lensAux_not_mem {ys : List X} {acc : ℚ} {x : X} (hx : x ∉ ys) : lensAux Q m ys acc x = 0 := by
  induction ys generalizing acc with
  | nil => rfl
  | cons y ys ih =>
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    simp only [lensAux, hxy, ite_false]
    exact ih fun h => hx (List.mem_cons_of_mem _ h)

theorem lensAux_pos {ys : List X} (hnd : ys.Nodup) (hm : ∀ y ∈ ys, 0 ≤ m y) {acc : ℚ}
    (hacc : 0 ≤ acc) {x : X} (hx : x ∈ ys) :
    ∃ c, acc ≤ c ∧ lensAux Q m ys acc x = ⌊(Q : ℚ) * (c + m x)⌋₊ - ⌊(Q : ℚ) * c⌋₊ := by
  induction ys generalizing acc with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    by_cases hxy : x = y
    · subst hxy
      exact ⟨acc, le_rfl, by simp only [lensAux, ite_true]⟩
    · have hx' : x ∈ ys := (List.mem_cons.1 hx).resolve_left hxy
      have hmy : 0 ≤ m y := hm y List.mem_cons_self
      obtain ⟨c, hc, he⟩ := ih hnd.2 (fun z hz => hm z (List.mem_cons_of_mem _ hz))
        (add_nonneg hacc hmy) hx'
      refine ⟨c, by linarith, ?_⟩
      simp only [lensAux, hxy, ite_false]
      exact he

theorem floor_mono_add {Q : ℕ} {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ⌊(Q : ℚ) * a⌋₊ ≤ ⌊(Q : ℚ) * (a + b)⌋₊ := by
  have _ := ha  -- not needed by this proof; kept in the statement
  exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Q))

theorem sum_lensAux {ys : List X} (hnd : ys.Nodup) (hm : ∀ y ∈ ys, 0 ≤ m y) {acc : ℚ}
    (hacc : 0 ≤ acc) :
    (ys.map (lensAux Q m ys acc)).sum = ⌊(Q : ℚ) * (acc + (ys.map m).sum)⌋₊ - ⌊(Q : ℚ) * acc⌋₊ := by
  induction ys generalizing acc with
  | nil => simp
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    have hmy : 0 ≤ m y := hm y List.mem_cons_self
    have hm' : ∀ z ∈ ys, 0 ≤ m z := fun z hz => hm z (List.mem_cons_of_mem _ hz)
    have hcongr : ys.map (lensAux Q m (y :: ys) acc) = ys.map (lensAux Q m ys (acc + m y)) := by
      refine List.map_congr_left fun z hz => ?_
      have hzy : z ≠ y := fun h => hnd.1 (h ▸ hz)
      simp only [lensAux, hzy, ite_false]
    have hsum0 : 0 ≤ (ys.map m).sum := List.sum_nonneg fun a ha => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha; exact hm' z hz
    rw [List.map_cons, List.sum_cons, hcongr, ih hnd.2 hm' (add_nonneg hacc hmy)]
    simp only [lensAux, ite_true, List.map_cons, List.sum_cons]
    have h1 := floor_mono_add (Q := Q) hacc hmy
    have h2 := floor_mono_add (Q := Q) (add_nonneg hacc hmy) hsum0
    rw [show acc + (m y + (ys.map m).sum) = acc + m y + (ys.map m).sum by ring]
    omega

variable [Fintype X]

/-- The lengths sum to `Q` when the masses are nonnegative and sum to `1` over a scan order of all
labels. -/
theorem sum_lensQ {xs : List X} (hnd : xs.Nodup) (hall : ∀ x, x ∈ xs) (hm : ∀ x, 0 ≤ m x)
    (h1 : (xs.map m).sum = 1) : ∑ x, lensQ Q m xs x = Q := by
  have e : ∑ x, lensQ Q m xs x = (xs.map (lensQ Q m xs)).sum := by
    rw [← List.sum_toFinset _ hnd]
    congr 1
    ext x; simp [hall x]
  rw [e, lensQ, sum_lensAux hnd (fun y _ => hm y) le_rfl, h1]
  simp

/-- Each length is within `2/Q` of its mass. -/
theorem lensQ_err {xs : List X} (hnd : xs.Nodup) (hall : ∀ x, x ∈ xs) (hm : ∀ x, 0 ≤ m x)
    (hQ : 0 < Q) (x : X) : |((lensQ Q m xs x : ℕ) : ℝ) / Q - (m x : ℝ)| ≤ 2 / Q := by
  obtain ⟨c, hc, he⟩ := lensAux_pos (Q := Q) hnd (fun y _ => hm y) le_rfl (hall x)
  rw [lensQ, he]
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hc0 : (0 : ℚ) ≤ c := hc
  have hmx := hm x
  have hmono := floor_mono_add (Q := Q) hc0 hmx
  rw [Nat.cast_sub hmono]
  have hA0 : (0 : ℚ) ≤ (Q : ℚ) * (c + m x) := mul_nonneg (Nat.cast_nonneg Q) (by linarith)
  have hB0 : (0 : ℚ) ≤ (Q : ℚ) * c := mul_nonneg (Nat.cast_nonneg Q) hc0
  have a1 : ((⌊(Q : ℚ) * (c + m x)⌋₊ : ℕ) : ℚ) ≤ (Q : ℚ) * (c + m x) := Nat.floor_le hA0
  have a2 : (Q : ℚ) * (c + m x) < ⌊(Q : ℚ) * (c + m x)⌋₊ + 1 := Nat.lt_floor_add_one _
  have b1 : ((⌊(Q : ℚ) * c⌋₊ : ℕ) : ℚ) ≤ (Q : ℚ) * c := Nat.floor_le hB0
  have b2 : (Q : ℚ) * c < ⌊(Q : ℚ) * c⌋₊ + 1 := Nat.lt_floor_add_one _
  have a1' : ((⌊(Q : ℚ) * (c + m x)⌋₊ : ℕ) : ℝ) ≤ (Q : ℝ) * ((c : ℝ) + (m x : ℝ)) := by
    exact_mod_cast a1
  have a2' : (Q : ℝ) * ((c : ℝ) + (m x : ℝ)) < ⌊(Q : ℚ) * (c + m x)⌋₊ + 1 := by exact_mod_cast a2
  have b1' : ((⌊(Q : ℚ) * c⌋₊ : ℕ) : ℝ) ≤ (Q : ℝ) * (c : ℝ) := by exact_mod_cast b1
  have b2' : (Q : ℝ) * (c : ℝ) < ⌊(Q : ℚ) * c⌋₊ + 1 := by exact_mod_cast b2
  have key : |((⌊(Q : ℚ) * (c + m x)⌋₊ : ℕ) : ℝ) - ((⌊(Q : ℚ) * c⌋₊ : ℕ) : ℝ) - Q * (m x : ℝ)| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have e : (((⌊(Q : ℚ) * (c + m x)⌋₊ : ℕ) : ℝ) - ((⌊(Q : ℚ) * c⌋₊ : ℕ) : ℝ)) / Q - (m x : ℝ) =
      (((⌊(Q : ℚ) * (c + m x)⌋₊ : ℕ) : ℝ) - ((⌊(Q : ℚ) * c⌋₊ : ℕ) : ℝ) - Q * (m x : ℝ)) / Q := by
    field_simp
  rw [e, abs_div, abs_of_pos hQ', div_le_div_iff_of_pos_right hQ']
  exact key

/-- A label of mass `0` gets an empty interval. -/
theorem lensQ_eq_zero {xs : List X} (hnd : xs.Nodup) (hall : ∀ x, x ∈ xs) (hm : ∀ x, 0 ≤ m x)
    {x : X} (hx : m x = 0) : lensQ Q m xs x = 0 := by
  obtain ⟨c, -, he⟩ := lensAux_pos (Q := Q) hnd (fun y _ => hm y) le_rfl (hall x)
  rw [lensQ, he, hx, add_zero, Nat.sub_self]

end Lens

section Accuracy

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Corollary D.2 with approximate phases**: for a unit vector `v`, valid lengths
within `2/Q` of the masses `‖v_x‖²`, empty intervals for zero amplitudes, and phase residues within
`θ` of the phases of `v`, the records prepare `v` within `θ + √(2D₀/Q)` in `ℓ²`. -/
theorem recAmp_err {v : X → ℂ} (hv : ∑ x, ‖v x‖ ^ 2 = 1) {Q B : ℕ} [NeZero Q] {r : Recs X}
    (hsum : ∑ x, r.len x = Q) (hlen : ∀ x, |(r.len x : ℝ) / Q - ‖v x‖ ^ 2| ≤ 2 / Q)
    (hzero : ∀ x, v x = 0 → r.len x = 0) {θ : ℝ} (hθ : 0 ≤ θ)
    (hph : ∀ x, v x ≠ 0 → ‖binPhase B (r.ph x) - v x / ((‖v x‖ : ℝ) : ℂ)‖ ≤ θ) :
    ∑ x, ‖recAmp Q B r x - v x‖ ^ 2 ≤ (θ + Real.sqrt (2 * Fintype.card X / Q)) ^ 2 := by
  have _ := hv  -- not needed by this proof; kept in the statement
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  set sx : X → ℝ := fun x => Real.sqrt ((r.len x : ℝ) / Q) with hsx
  set a : X → ℝ := fun x => θ * sx x
  set b : X → ℝ := fun x => |sx x - ‖v x‖|
  have hpt : ∀ x, ‖recAmp Q B r x - v x‖ ≤ a x + b x := by
    intro x
    by_cases h0 : v x = 0
    · have hl : r.len x = 0 := hzero x h0
      simp only [recAmp, h0, Nat.cast_zero, zero_div, Real.sqrt_zero, Complex.ofReal_zero,
        mul_zero, sub_zero, norm_zero, a, b, sx, hl, Nat.cast_zero, zero_div, Real.sqrt_zero,
        mul_zero, norm_zero, sub_zero, abs_zero, add_zero, le_refl]
    · have hn : (0 : ℝ) < ‖v x‖ := norm_pos_iff.2 h0
      set u : ℂ := v x / ((‖v x‖ : ℝ) : ℂ) with hu
      have hu1 : ‖u‖ = 1 := by
        rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, div_self hn.ne']
      have hv' : v x = u * ((‖v x‖ : ℝ) : ℂ) := by
        rw [hu, div_mul_cancel₀]; exact_mod_cast hn.ne'
      have e : recAmp Q B r x - v x =
          (binPhase B (r.ph x) - u) * (sx x : ℂ) + u * (((sx x - ‖v x‖ : ℝ)) : ℂ) := by
        rw [recAmp]
        conv_lhs => arg 2; rw [hv']
        simp only [sx]
        push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hph x h0) (Real.sqrt_nonneg _)
      · rw [norm_mul, hu1, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsq : ∀ x, ‖recAmp Q B r x - v x‖ ^ 2 ≤ (a x + b x) ^ 2 := fun x =>
    pow_le_pow_left₀ (norm_nonneg _) (hpt x) 2
  have hS : ∑ x, sx x ^ 2 = 1 := by
    simp only [sx]
    rw [Finset.sum_congr rfl fun x _ => Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hQ'.le),
      ← Finset.sum_div, ← Nat.cast_sum, hsum, div_self hQ'.ne']
  have hA : ∑ x, a x ^ 2 = θ ^ 2 := by
    simp only [a, mul_pow, ← Finset.mul_sum, hS, mul_one]
  have hBsum : ∑ x, b x ^ 2 ≤ 2 * Fintype.card X / Q := by
    have hterm : ∀ x, b x ^ 2 ≤ 2 / Q := by
      intro x
      simp only [b, sq_abs]
      have := sqrt_sub_sq_le (div_nonneg (Nat.cast_nonneg (r.len x)) hQ'.le) (sq_nonneg ‖v x‖)
      rw [Real.sqrt_sq (norm_nonneg _)] at this
      exact this.trans (hlen x)
    calc ∑ x, b x ^ 2 ≤ ∑ _x : X, 2 / (Q : ℝ) := Finset.sum_le_sum fun x _ => hterm x
      _ = 2 * Fintype.card X / Q := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc ∑ x, ‖recAmp Q B r x - v x‖ ^ 2 ≤ ∑ x, (a x + b x) ^ 2 :=
        Finset.sum_le_sum fun x _ => hsq x
    _ ≤ (Real.sqrt (∑ x, a x ^ 2) + Real.sqrt (∑ x, b x ^ 2)) ^ 2 :=
        sum_sq_add_le _ a b (fun x => by positivity) (fun x => abs_nonneg _)
    _ ≤ (θ + Real.sqrt (2 * Fintype.card X / Q)) ^ 2 := by
        rw [hA, Real.sqrt_sq hθ]
        have h1 : Real.sqrt (∑ x, b x ^ 2) ≤ Real.sqrt (2 * Fintype.card X / Q) :=
          Real.sqrt_le_sqrt hBsum
        have h2 : 0 ≤ Real.sqrt (∑ x, b x ^ 2) := Real.sqrt_nonneg _
        nlinarith

end Accuracy

end Exec

end LinearQuerySynthesis
