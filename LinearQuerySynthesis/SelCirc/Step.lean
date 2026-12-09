/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.SelCirc.Values

/-!
# The values of the stage program: the scores, the test and the first hit

Continuing `Values.lean`: `R̃²` (`rep_r2`), `b̃` (`val_b`) and the two quadratic forms of every row
(`val_q`), as scaled exact numerators; the accept bit is the evaluator's test, by the comparison
of integers `4(b̃ q₁ + q₂) < 3 b̃` after clearing denominators (`test_iff`, with `b̃ > 0` from
`apxScore_bt_pos`); the first-hit bits mark the row returned by `List.find?` (`first_hit`,
`find?_getD`).

**`step`**: if before step `j < s` the used bits are those of `selRows j`, then the step marks
the row `selStep` returns (at its scan position `r₀`), writes `r₀` into its index variable, and
the used bits after it are those of `selRows (j + 1)`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace SelC

open SLC SLC.WExp Exec Matrix
open SelC.Par (cmulE prodE dlt gramTerm wTerm)

/-! ### The first hit -/

theorem find?_getD {α : Type*} (p : α → Bool) (d : α) : ∀ (l : List α) (r : ℕ), r < l.length →
    p (l.getD r d) = true → (∀ r' < r, p (l.getD r' d) = false) → l.find? p = some (l.getD r d)
  | [], r, hr, _, _ => absurd hr (by simp)
  | x :: xs, 0, _, h1, _ => by
    simp only [List.getD_cons_zero] at h1 ⊢
    simp [h1]
  | x :: xs, r + 1, hr, h1, h2 => by
    have hx : p x = false := by have := h2 0 (by omega); simpa using this
    rw [List.find?_cons, hx]
    simp only [List.getD_cons_succ] at h1 ⊢
    exact find?_getD p d xs r (by simp at hr; omega) h1
      (fun r' hr' => by have := h2 (r' + 1) (by omega); simpa using this)

/-- **The first-hit bits**: `h_r = acc_r [∑_{r' < r} acc_{r'} = 0]` marks the first raised flag. -/
theorem first_hit {n : ℕ} {acc h : ℕ → ℤ} (hacc : ∀ r < n, acc r = 0 ∨ acc r = 1)
    (hh : ∀ r < n, h r = acc r * (if 0 ≤ -(∑ r' ∈ Finset.range r, acc r') then 1 else 0))
    {r0 : ℕ} (hr0 : r0 < n) (h1 : acc r0 = 1) (h2 : ∀ r < r0, acc r = 0) :
    ∀ r < n, h r = if r = r0 then 1 else 0 := by
  intro r hr
  rw [hh r hr]
  rcases lt_trichotomy r r0 with hlt | rfl | hgt
  · rw [h2 r hlt, zero_mul, ite_eq_right (by omega)]
  · have hs : ∑ r' ∈ Finset.range r, acc r' = 0 :=
      Finset.sum_eq_zero fun r' hr' => h2 r' (Finset.mem_range.1 hr')
    rw [hs, h1]
    simp
  · have hnn : ∀ r' ∈ Finset.range r, 0 ≤ acc r' := fun r' hr' => by
      rcases hacc r' (by simp at hr'; omega) with h | h <;> omega
    have hs : 1 ≤ ∑ r' ∈ Finset.range r, acc r' := by
      calc (1 : ℤ) = acc r0 := h1.symm
        _ ≤ ∑ r' ∈ Finset.range r, acc r' := Finset.single_le_sum hnn (Finset.mem_range.2 hgt)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]

/-! ### The test without division -/

/-- **The accept test** on the scaled numerators `B = b̃ 2^b`, `Q₁ = q₁ 2^b D_X²`,
`Q₂ = q₂ 2^{2b} D_X²`: `3 D_X² 2^b B - 4(B Q₁ + Q₂) - 1 ≥ 0` iff `q₁ + q₂ / b̃ < 3/4`. -/
theorem test_iff {B Q1 Q2 : ℤ} {bt q1 q2 : ℚ} {DX b : ℕ} (hDX : 0 < DX) (hbt : 0 < bt)
    (hB : (B : ℚ) = bt * 2 ^ b) (h1 : (Q1 : ℚ) = q1 * (2 ^ b * (DX * DX)))
    (h2 : (Q2 : ℚ) = q2 * (2 ^ b * 2 ^ b * (DX * DX))) :
    0 ≤ ((3 * (DX * DX) * 2 ^ b : ℕ) : ℤ) * B - 4 * (B * Q1 + Q2) - 1 ↔ q1 + q2 / bt < 3 / 4 := by
  rw [score_lt_iff hbt]
  have hpos : (0 : ℚ) < 2 ^ b * 2 ^ b * (DX * DX) := by positivity
  have e1 : 0 ≤ ((3 * (DX * DX) * 2 ^ b : ℕ) : ℤ) * B - 4 * (B * Q1 + Q2) - 1 ↔
      4 * (B * Q1 + Q2) < ((3 * (DX * DX) * 2 ^ b : ℕ) : ℤ) * B := by omega
  rw [e1, ← Int.cast_lt (R := ℚ)]
  push_cast
  rw [hB, h1, h2]
  constructor
  · intro h
    have : 4 * (bt * q1 + q2) * (2 ^ b * 2 ^ b * (DX * DX)) <
        3 * bt * (2 ^ b * 2 ^ b * (DX * DX)) := by linarith
    exact lt_of_mul_lt_mul_right this hpos.le
  · intro h
    have := mul_lt_mul_of_pos_right h hpos
    linarith

namespace Par

variable (P : Par)

/-! ### `R̃²`, `b̃` and the quadratic forms -/

theorem rep_r2 (hK : 1 ≤ P.K) (x : ℕ → ℤ) {j : ℕ} (hj : j < P.s)
    {Rt : Matrix (Fin P.s) (Fin P.s) QC} (hR : Rep (P.V x) (P.nI j 1 P.K 1) (2 ^ P.b) Rt) :
    Rep (P.V x) (P.r2I j) (2 ^ P.b * 2 ^ P.b) (Rt * Rt) := by
  intro a c
  rw [P.V_r2 x hK hj a.2 c.2 (by norm_num), P.V_r2 x hK hj a.2 c.2 (by norm_num)]
  exact rep_prod hR hR a c

theorem val_b (hK : 1 ≤ P.K) (x : ℕ → ℤ) {j : ℕ} (hj : j < P.s)
    {At Rt : Matrix (Fin P.s) (Fin P.s) QC} (hA : Rep (P.V x) (P.nI j 0 P.K 1) (2 ^ P.b) At)
    (hR : Rep (P.V x) (P.nI j 1 P.K 1) (2 ^ P.b) Rt) :
    ((P.V x (P.bI j) : ℤ) : ℚ) = (trQ At - trQ Rt) * 2 ^ P.b := by
  rw [P.V_b x hK hj]
  simp only [bE, eval, eval_sumE, List.map_map]
  rw [listSum_range, listSum_range, Finset.sum_range, Finset.sum_range]
  push_cast
  simp only [trQ, re_finsum, Function.comp]
  rw [sub_mul, Finset.sum_mul, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_
  · exact (hA a a).1
  · exact (hR a a).1

section Frame

variable {ρ : Type*} [DecidableEq ρ] {X : Matrix ρ (Fin P.s) QC} {rows : List ρ} {dflt : ρ}

omit [DecidableEq ρ] in
/-- The vector `M v̄` of row `r` for the matrix of form `z`. -/
theorem val_w (hK : 1 ≤ P.K) (x : ℕ → ℤ) {j z r : ℕ} (hj : j < P.s) (hz : z < 2) (hr : r < P.n)
    (a : Fin P.s) {p : ℕ} (hp : p < 2) : P.V x (P.wI j z r a p) = ∑ c : Fin P.s,
      (if p = 0 then P.V x (P.mOf j z a c 0) * x (P.xI r c 0) + P.V x (P.mOf j z a c 1) * x (P.xI r c 1)
        else P.V x (P.mOf j z a c 1) * x (P.xI r c 0) - P.V x (P.mOf j z a c 0) * x (P.xI r c 1)) := by
  have hval : ∀ (c : Fin P.s) (q : ℕ), q < 2 → P.V x (P.xI r c q) = x (P.xI r c q) :=
    fun c q hq => P.V_in x (P.xI_lt hr c.2 hq)
  rw [P.V_w x hK hj hz hr a.2 hp]
  simp only [wE, eval_sumE, List.map_map]
  rw [listSum_range, Finset.sum_range]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Function.comp]
  unfold wTerm
  split_ifs <;> simp only [eval, hval c 0 (by norm_num), hval c 1 (by norm_num)]

/-- The frame inputs are at most `D_X`. -/
theorem frame_bound [Fintype ρ] (hX : ‖cm X‖ ≤ 1) {x : ℕ → ℤ} (hx : P.FrameIn X rows dflt x) {r : ℕ}
    (hr : r < P.n) (a : Fin P.s) {p : ℕ} (hp : p < 2) : |x (P.xI r a p)| ≤ P.DX := by
  have h1 : ‖QC.toC (X (rows.getD r dflt) a)‖ ≤ 1 :=
    (norm_apply_le_norm (cm X) (rows.getD r dflt) a).trans hX
  obtain ⟨g1, g2⟩ := hx r hr a
  have hre : |((X (rows.getD r dflt) a).re : ℝ)| ≤ 1 := (Complex.abs_re_le_norm _).trans h1
  have him : |((X (rows.getD r dflt) a).im : ℝ)| ≤ 1 := (Complex.abs_im_le_norm _).trans h1
  have hD : (0 : ℝ) ≤ P.DX := by positivity
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · have e : ((x (P.xI r a 0) : ℤ) : ℝ) = ((X (rows.getD r dflt) a).re : ℝ) * P.DX := by
      exact_mod_cast g1
    have : |((x (P.xI r a 0) : ℤ) : ℝ)| ≤ P.DX := by
      rw [e, abs_mul, abs_of_nonneg hD]; nlinarith [abs_nonneg ((X (rows.getD r dflt) a).re : ℝ)]
    exact_mod_cast this
  · have e : ((x (P.xI r a 1) : ℤ) : ℝ) = ((X (rows.getD r dflt) a).im : ℝ) * P.DX := by
      exact_mod_cast g2
    have : |((x (P.xI r a 1) : ℤ) : ℝ)| ≤ P.DX := by
      rw [e, abs_mul, abs_of_nonneg hD]; nlinarith [abs_nonneg ((X (rows.getD r dflt) a).im : ℝ)]
    exact_mod_cast this

/-- The Gram block is at most `2 d D_X²`. -/
theorem bound_t [Fintype ρ] (hK : 1 ≤ P.K) (hX : ‖cm X‖ ≤ 1) {x : ℕ → ℤ} (hx : P.FrameIn X rows dflt x)
    {j : ℕ} (hj : j < P.s) (hu : ∀ r < P.n, |P.V x (P.uIn j r)| ≤ 1) {a c p : ℕ} (ha : a < P.s)
    (hc : c < P.s) (hp : p < 2) : |P.V x (P.tI j a c p)| ≤ 2 * P.n * (P.DX * P.DX) := by
  rw [P.V_t x hK hj ha hc hp, eval_tE]
  have hterm : ∀ r ∈ Finset.range P.n, |P.V x (P.uIn j r) *
      (if p = 0 then P.V x (P.xI r a 0) * P.V x (P.xI r c 0) + P.V x (P.xI r a 1) * P.V x (P.xI r c 1)
        else P.V x (P.xI r a 0) * P.V x (P.xI r c 1) - P.V x (P.xI r a 1) * P.V x (P.xI r c 0))| ≤
      2 * (P.DX * P.DX) := by
    intro r hr
    have hr' := Finset.mem_range.1 hr
    have hv : ∀ (a' : ℕ) (q : ℕ), a' < P.s → q < 2 → |P.V x (P.xI r a' q)| ≤ P.DX := by
      intro a' q ha' hq
      rw [P.V_in x (P.xI_lt hr' ha' hq)]
      exact frame_bound P hX hx hr' ⟨a', ha'⟩ hq
    have h1 := hv a 0 ha (by norm_num)
    have h2 := hv a 1 ha (by norm_num)
    have h3 := hv c 0 hc (by norm_num)
    have h4 := hv c 1 hc (by norm_num)
    have hD : (0 : ℤ) ≤ P.DX := by positivity
    have m1 := abs_mul (P.V x (P.xI r a 0)) (P.V x (P.xI r c 0))
    have m2 := abs_mul (P.V x (P.xI r a 1)) (P.V x (P.xI r c 1))
    have m3 := abs_mul (P.V x (P.xI r a 0)) (P.V x (P.xI r c 1))
    have m4 := abs_mul (P.V x (P.xI r a 1)) (P.V x (P.xI r c 0))
    have k1 : |P.V x (P.xI r a 0)| * |P.V x (P.xI r c 0)| ≤ P.DX * P.DX :=
      mul_le_mul h1 h3 (abs_nonneg _) hD
    have k2 : |P.V x (P.xI r a 1)| * |P.V x (P.xI r c 1)| ≤ P.DX * P.DX :=
      mul_le_mul h2 h4 (abs_nonneg _) hD
    have k3 : |P.V x (P.xI r a 0)| * |P.V x (P.xI r c 1)| ≤ P.DX * P.DX :=
      mul_le_mul h1 h4 (abs_nonneg _) hD
    have k4 : |P.V x (P.xI r a 1)| * |P.V x (P.xI r c 0)| ≤ P.DX * P.DX :=
      mul_le_mul h2 h3 (abs_nonneg _) hD
    rw [abs_mul]
    have hg : |(if p = 0 then P.V x (P.xI r a 0) * P.V x (P.xI r c 0) +
        P.V x (P.xI r a 1) * P.V x (P.xI r c 1) else P.V x (P.xI r a 0) * P.V x (P.xI r c 1) -
        P.V x (P.xI r a 1) * P.V x (P.xI r c 0))| ≤ 2 * (P.DX * P.DX) := by
      split_ifs
      · have := abs_add_le (P.V x (P.xI r a 0) * P.V x (P.xI r c 0))
          (P.V x (P.xI r a 1) * P.V x (P.xI r c 1))
        linarith
      · have := abs_sub (P.V x (P.xI r a 0) * P.V x (P.xI r c 1))
          (P.V x (P.xI r a 1) * P.V x (P.xI r c 0))
        linarith
    calc |P.V x (P.uIn j r)| * _ ≤ 1 * (2 * (P.DX * P.DX)) :=
          mul_le_mul (hu r hr') hg (abs_nonneg _) (by norm_num)
      _ = 2 * (P.DX * P.DX) := one_mul _
  calc _ ≤ ∑ r ∈ Finset.range P.n, |P.V x (P.uIn j r) * _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range P.n, 2 * ((P.DX : ℤ) * P.DX) := Finset.sum_le_sum hterm
    _ = _ := by simp; ring

omit [DecidableEq ρ] in
/-- **The quadratic form of a row**: `v M v†` for `v = X_{row r}` and the matrix `M` of form `z`,
scaled by `L_M D_X²`. -/
theorem val_q (hK : 1 ≤ P.K) {x : ℕ → ℤ} (hx : P.FrameIn X rows dflt x) {j z r : ℕ}
    (hj : j < P.s) (hz : z < 2) (hr : r < P.n) {M : Matrix (Fin P.s) (Fin P.s) QC} {LM : ℚ}
    (hM : Rep (P.V x) (P.mOf j z) LM M) :
    ((P.V x (P.qI j z r) : ℤ) : ℚ) = quadQ (X (rows.getD r dflt)) M * (LM * (P.DX * P.DX)) := by
  have hval : ∀ (a : Fin P.s) (q : ℕ), q < 2 → P.V x (P.xI r a q) = x (P.xI r a q) :=
    fun a q hq => P.V_in x (P.xI_lt hr a.2 hq)
  have hw : ∀ (a : Fin P.s) (p : ℕ), p < 2 → P.V x (P.wI j z r a p) = ∑ c : Fin P.s,
      (if p = 0 then P.V x (P.mOf j z a c 0) * x (P.xI r c 0) + P.V x (P.mOf j z a c 1) * x (P.xI r c 1)
        else P.V x (P.mOf j z a c 1) * x (P.xI r c 0) - P.V x (P.mOf j z a c 0) * x (P.xI r c 1)) := by
    intro a p hp
    rw [P.V_w x hK hj hz hr a.2 hp]
    simp only [wE, eval_sumE, List.map_map]
    rw [listSum_range, Finset.sum_range]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Function.comp]
    unfold wTerm
    split_ifs <;> simp only [eval, hval c 0 (by norm_num), hval c 1 (by norm_num)]
  rw [P.V_q x hK hj hz hr]
  simp only [qE, eval_sumE, List.map_map]
  rw [listSum_range, Finset.sum_range]
  simp only [Function.comp, eval]
  simp only [hval _ 0 (by norm_num), hval _ 1 (by norm_num), hw _ 0 (by norm_num),
    hw _ 1 (by norm_num), ite_true, show (1 : ℕ) ≠ 0 by norm_num, ite_false]
  unfold quadQ
  rw [re_finsum, Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [re_finsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨g1, g2⟩ := hx r hr a
  obtain ⟨g3, g4⟩ := hx r hr c
  obtain ⟨m1, m2⟩ := hM a c
  rw [g1, g2, g3, g4, m1, m2]
  simp only [QC.mul_re, QC.mul_im, QC.star_re, QC.star_im]
  ring

end Frame

/-! ### Lists -/

theorem getD_inj {α : Type*} {l : List α} (hl : l.Nodup) (d : α) {r r' : ℕ} (hr : r < l.length)
    (hr' : r' < l.length) : l.getD r d = l.getD r' d ↔ r = r' := by
  rw [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hr']
  exact hl.getElem_inj_iff

theorem exists_getD {α : Type*} {l : List α} {i : α} (h : i ∈ l) (d : α) :
    ∃ r < l.length, l.getD r d = i := by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem h
  exact ⟨r, hr, List.getD_eq_getElem _ _ hr⟩

/-- The range of the test value, from bounds on `b̃`, `q₁`, `q₂`. -/
theorem test_range {B Q1 Q2 : ℤ} {s κ δ β W : ℕ} (hs : 1 ≤ s) (hκ : 1 ≤ κ)
    (hB : |B| ≤ 2 * s * κ * β) (h1 : |Q1| ≤ κ * δ * β) (h2 : |Q2| ≤ κ ^ 2 * δ * β * β)
    (hW : 18 * s * κ ^ 2 * δ * β * β + 1 < 2 ^ (W - 1)) :
    InRange W (((3 * δ * β : ℕ) : ℤ) * B - 4 * (B * Q1 + Q2) - 1) := by
  apply WExp.inRange_of_abs (m := 18 * s * κ ^ 2 * δ * β * β + 1) _ hW
  have hA : |((3 * δ * β : ℕ) : ℤ) * B| ≤ (3 * δ * β : ℕ) * (2 * s * κ * β) := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  have hBQ : |B * Q1| ≤ (2 * s * κ * β) * (κ * δ * β) := by
    rw [abs_mul]
    exact mul_le_mul hB h1 (abs_nonneg _) (by positivity)
  have htot : |((3 * δ * β : ℕ) : ℤ) * B - 4 * (B * Q1 + Q2) - 1| ≤
      (3 * δ * β : ℕ) * (2 * s * κ * β) + 4 * ((2 * s * κ * β) * (κ * δ * β) + κ ^ 2 * δ * β * β)
        + 1 := by
    have e1 := abs_sub (((3 * δ * β : ℕ) : ℤ) * B - 4 * (B * Q1 + Q2)) 1
    have e2 := abs_sub (((3 * δ * β : ℕ) : ℤ) * B) (4 * (B * Q1 + Q2))
    have e3 : |4 * (B * Q1 + Q2)| ≤ 4 * (|B * Q1| + |Q2|) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4)]
      have := abs_add_le (B * Q1) Q2
      linarith
    simp only [abs_one] at e1
    linarith
  refine htot.trans ?_
  push_cast
  have hs' : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have hκ' : (1 : ℤ) ≤ κ := by exact_mod_cast hκ
  have hδ : (0 : ℤ) ≤ δ := by positivity
  have hβ : (0 : ℤ) ≤ β := by positivity
  have hm : (0 : ℤ) ≤ κ * δ * β * β := by positivity
  have hk2 : (κ : ℤ) ≤ κ ^ 2 := by nlinarith
  have hsk : (κ : ℤ) * δ * β * β * s ≤ κ ^ 2 * δ * β * β * s := by
    have := mul_le_mul_of_nonneg_right hk2 (show (0 : ℤ) ≤ δ * β * β * s by positivity)
    nlinarith
  have hk2s : (κ : ℤ) ^ 2 * δ * β * β ≤ κ ^ 2 * δ * β * β * s := by
    have : (0 : ℤ) ≤ κ ^ 2 * δ * β * β := by positivity
    nlinarith
  nlinarith

/-- **A bound on every value of a step**, the sum of the bounds of its blocks. -/
def G : ℕ := 2 * P.n * (P.DX * P.DX) + 2 * (2 ^ P.K + 1) * 2 ^ P.b +
  (2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b) + 2 * P.s * (2 ^ P.K + 1) * 2 ^ P.b +
  P.s * 2 * ((2 ^ P.K + 1) * 2 ^ P.b) * P.DX +
  P.s * 2 * ((2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b)) * P.DX +
  (2 ^ P.K + 1) * (2 ^ P.b * (P.DX * P.DX)) +
  (2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b * (P.DX * P.DX)) + P.n + 1

theorem int_bound_of_rep {V : ℕ → ℤ} {s : ℕ} {ix : ℕ → ℕ → ℕ → ℕ} {Lq : ℚ} {L : ℕ}
    {M : Matrix (Fin s) (Fin s) QC} (h : Rep V ix Lq M) (hL : Lq = L) {c : ℕ}
    (hM : ‖cm M‖ ≤ c) (a b : Fin s) {p : ℕ} (hp : p < 2) : |V (ix a b p)| ≤ c * L := by
  rw [hL] at h
  obtain ⟨g1, g2⟩ := abs_le_of_rep h (by positivity) hM a b
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · exact_mod_cast g1
  · exact_mod_cast g2

/-- The vector `M v̄` is at most `2 s c L_M D_X` for entries of `M` at most `c L_M`. -/
theorem bound_w {s : ℕ} {m0 m1 x0 x1 : Fin s → ℤ} {e D : ℕ}
    (hm0 : ∀ c, |m0 c| ≤ e) (hm1 : ∀ c, |m1 c| ≤ e) (hx0 : ∀ c, |x0 c| ≤ D) (hx1 : ∀ c, |x1 c| ≤ D)
    (p : ℕ) : |∑ c : Fin s, (if p = 0 then m0 c * x0 c + m1 c * x1 c else m1 c * x0 c - m0 c * x1 c)|
      ≤ s * 2 * e * D := by
  have hterm : ∀ c ∈ (Finset.univ : Finset (Fin s)), |(if p = 0 then m0 c * x0 c + m1 c * x1 c
      else m1 c * x0 c - m0 c * x1 c)| ≤ 2 * e * D := by
    intro c _
    have k1 : |m0 c * x0 c| ≤ e * D := by
      rw [abs_mul]; exact mul_le_mul (hm0 c) (hx0 c) (abs_nonneg _) (by positivity)
    have k2 : |m1 c * x1 c| ≤ e * D := by
      rw [abs_mul]; exact mul_le_mul (hm1 c) (hx1 c) (abs_nonneg _) (by positivity)
    have k3 : |m1 c * x0 c| ≤ e * D := by
      rw [abs_mul]; exact mul_le_mul (hm1 c) (hx0 c) (abs_nonneg _) (by positivity)
    have k4 : |m0 c * x1 c| ≤ e * D := by
      rw [abs_mul]; exact mul_le_mul (hm0 c) (hx1 c) (abs_nonneg _) (by positivity)
    split_ifs
    · have := abs_add_le (m0 c * x0 c) (m1 c * x1 c); linarith
    · have := abs_sub (m1 c * x0 c) (m0 c * x1 c); linarith
  calc _ ≤ ∑ c : Fin s, |(if p = 0 then m0 c * x0 c + m1 c * x1 c else m1 c * x0 c - m0 c * x1 c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : Fin s, (2 * (e : ℤ) * D) := Finset.sum_le_sum hterm
    _ = _ := by simp; ring

/-! ### One greedy step -/

section Stage

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

/-- **The hypotheses of a stage circuit**: a contraction frame with `128 s ≤ d`, a scan order
listing every row once, the evaluator's precision (`K = selDbl d`, `b = selBits d`), a positive
frame denominator, and word sizes for the constant divisions (`E₁`) and the tests (`W`). -/
structure Valid (X : Matrix ρ (Fin P.s) QC) (rows : List ρ) : Prop where
  hX : ‖cm X‖ ≤ 1
  hs1 : 1 ≤ P.s
  h128 : 128 * P.s ≤ P.n
  hcard : Fintype.card ρ = P.n
  hrl : rows.length = P.n
  hnd : rows.Nodup
  hall : ∀ i, i ∈ rows
  hK : P.K = selDbl P.n
  hb : P.b = selBits P.n
  hDX : 0 < P.DX
  hE1 : 2 * (P.L * P.L) * 2 ^ P.b < 2 ^ P.E1
  hWt : 18 * P.s * (2 ^ P.K + 1) ^ 2 * (P.DX * P.DX) * 2 ^ P.b * 2 ^ P.b + 1 < 2 ^ (P.W - 1)
  hWn : P.n < 2 ^ (P.W - 1)

variable {P} {X : Matrix ρ (Fin P.s) QC} {rows : List ρ} {dflt : ρ}

set_option maxHeartbeats 1000000 in
/-- **One greedy step of the circuit is the evaluator's step.** If before step `j < s` the used
bits are those of `selRows j`, the step marks the scan position `r₀` of the row that `selStep`
returns, writes `r₀` into its index variable, and leaves the used bits of `selRows (j + 1)`. -/
theorem step (hv : P.Valid X rows) {x : ℕ → ℤ} (hx : P.FrameIn X rows dflt x) {j : ℕ}
    (hj : j < P.s)
    (hu : ∀ r < P.n, P.V x (P.uIn j r) =
      if rows.getD r dflt ∈ selRows X rows dflt P.n j then 1 else 0) :
    ∃ r0 < P.n, rows.getD r0 dflt = selStep X rows dflt P.n (selRows X rows dflt P.n j) ∧
      P.V x (P.idxI j) = r0 ∧ (∀ r < P.n, P.V x (P.hI j r) = if r = r0 then 1 else 0) ∧
      (∀ r < P.n, P.V x (P.uIn (j + 1) r) =
        if rows.getD r dflt ∈ selRows X rows dflt P.n (j + 1) then 1 else 0) ∧
      (∀ o < P.SZ, |P.V x (P.sb j + o)| ≤ P.G) := by
  obtain ⟨hX, hs1, h128, hcard, hrl, hnd, hall, hKd, hbd, hDX, hE1, hWt, hWn⟩ := hv
  have hn2 : 2 ≤ P.n := by omega
  have hK : 1 ≤ P.K := by rw [hKd]; exact (selDbl_facts hn2).1
  have hsucc : selRows X rows dflt P.n (j + 1) =
      selRows X rows dflt P.n j ++ [selStep X rows dflt P.n (selRows X rows dflt P.n j)] := rfl
  have hspec := selRows_spec hX hs1 (by rw [hcard]; exact h128) hall dflt j hj.le
  rw [hcard] at hspec
  obtain ⟨hInd, hIlen, hinv⟩ := hspec
  have hbt := apxScore_bt_pos hs1 (by rw [hcard]; omega) hInd (by rw [hIlen]; exact hj) hinv
  have hex := exists_pass hX hs1 (by rw [hcard]; exact h128) hInd (by rw [hIlen]; exact hj) hinv
  have hsp := step_spectral hs1 (by rw [hcard]; omega) hInd (by rw [hIlen]; exact hj) hinv
  rw [hcard, ← hbd, ← hKd] at hbt hex
  rw [hcard, hIlen] at hsp
  rw [hsucc]
  generalize hIdef : selRows X rows dflt P.n j = I at hu hInd hIlen hinv hbt hex hsp ⊢
  have hsub : ∀ i ∈ I, i ∈ rows := fun i _ => hall i
  -- the Gram matrix and the barrier matrices
  have hT := P.rep_t hK hx hrl hnd hj hInd hsub hu
  have hn0 : 0 < P.n := by omega
  have hE0 := P.rep_e hK x hj (z := 0) (by norm_num) hn0 hT
  have hE1' := P.rep_e hK x hj (z := 1) (by norm_num) hn0 hT
  have hu0 : P.uq j 0 = (4 * P.s + 4 * j) / P.n := by simp [Par.uq]
  have hu1 : P.uq j 1 = (4 * P.s + 4 * j) / P.n + 4 / P.n := by simp [Par.uq]
  rw [hu0] at hE0
  rw [hu1] at hE1'
  obtain ⟨⟨hlo0, hup0⟩, ⟨hlo1, hup1⟩⟩ := hsp
  have hd4 : (4 : ℝ) ≤ P.n := by exact_mod_cast (by omega : 4 ≤ P.n)
  have hEn0 := norm_one_sub_le hd4 hlo0 hup0
  have hEn1 := norm_one_sub_le hd4 hlo1 hup1
  -- the Neumann chains
  have hL : 0 < P.L := by unfold Par.L; have := hDX; positivity
  have hc0 := P.rep_n hK x hj (z := 0) (by norm_num) hE0 hEn0 hL hE1 P.K hK le_rfl
  have hc1 := P.rep_n hK x hj (z := 1) (by norm_num) hE1' hEn1 hL hE1 P.K hK le_rfl
  set At := (neuDouble P.b (1 - (scalarQ ((4 * P.s + 4 * j) / P.n) - (gramQ X I).get)) P.K).2.get
    with hAt
  set Rt := (neuDouble P.b (1 - (scalarQ ((4 * P.s + 4 * j) / P.n + 4 / P.n) - (gramQ X I).get))
    P.K).2.get with hRt
  have hR2 := P.rep_r2 hK x hj hc1.2
  have hB := P.val_b hK x hj hc0.2 hc1.2
  have hm0 : P.mOf j 0 = P.nI j 1 P.K 1 := by simp [Par.mOf]
  have hm1 : P.mOf j 1 = P.r2I j := by simp [Par.mOf]
  have hq0 : ∀ r < P.n, ((P.V x (P.qI j 0 r) : ℤ) : ℚ) =
      quadQ (X (rows.getD r dflt)) Rt * (2 ^ P.b * (P.DX * P.DX)) :=
    fun r hr => P.val_q hK hx hj (by norm_num) hr (by rw [hm0]; exact hc1.2)
  have hq1 : ∀ r < P.n, ((P.V x (P.qI j 1 r) : ℤ) : ℚ) =
      quadQ (X (rows.getD r dflt)) (Rt * Rt) * (2 ^ P.b * 2 ^ P.b * (P.DX * P.DX)) :=
    fun r hr => P.val_q hK hx hj (by norm_num) hr (by rw [hm1]; exact hR2)
  -- the evaluator's data of the step
  set D := scoreData X P.n P.b P.K I with hD
  have hDRt : D.Rt.get = Rt := by simp [hD, scoreData, neuInv, hIlen, hRt]
  have hDR2 : D.R2.get = Rt * Rt := by simp [hD, scoreData, neuInv, hIlen, hRt]
  have hDbt : D.bt = trQ At - trQ Rt := by simp [hD, scoreData, neuInv, hIlen, hRt, hAt]
  have hbt0 : (0 : ℚ) < D.bt := by
    have : (0 : ℝ) < 2 / P.n := by positivity
    exact_mod_cast this.trans_le hbt
  -- the norms of the inverses
  obtain ⟨-, hε⟩ := sel_params (d := P.n) (s := P.s) (by omega) (by omega)
  rw [← hKd, ← hbd] at hε
  have h6 : (6 : ℝ) ^ P.K * ((P.s + P.s) * (1 / 2) ^ P.b) ≤ 1 := by
    have hexp : 0 ≤ (P.n : ℝ) / 4 * Real.exp (-4 * (2 ^ P.K : ℕ) / P.n) := by positivity
    have h16 : 1 / (16 * (P.n : ℝ) ^ 5) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (P.n : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ P.n))
      linarith
    linarith
  have hnA := (neu_norm_le hEn0 h6).2
  have hnR := (neu_norm_le hEn1 h6).2
  rw [← hAt] at hnA
  rw [← hRt] at hnR
  have hnRR : ‖cm (Rt * Rt)‖ ≤ (2 ^ P.K + 1) ^ 2 := by
    rw [cm_mul, sq]
    exact (norm_mul_le' _ _).trans (mul_le_mul hnR hnR (norm_nonneg _) (by positivity))
  -- the bounds of the test
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 2 ^ P.K + 1 := ⟨_, rfl⟩
  have hκR : ((κ : ℕ) : ℝ) = 2 ^ P.K + 1 := by rw [hκ]; push_cast; ring
  rw [← hκ] at hWt
  have hbtB : |P.V x (P.bI j)| ≤ ((2 * P.s * κ : ℕ) : ℤ) * ((2 ^ P.b : ℕ) : ℤ) := by
    have hq : |trQ At - trQ Rt| ≤ ((2 * P.s * κ : ℕ) : ℚ) := by
      have h1 : |((trQ At : ℚ) : ℝ)| ≤ P.s * (2 ^ P.K + 1) := by
        rw [trQ_cast]
        refine (abs_rtr_le _).trans ?_
        rw [Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left hnA (by positivity)
      have h2 : |((trQ Rt : ℚ) : ℝ)| ≤ P.s * (2 ^ P.K + 1) := by
        rw [trQ_cast]
        refine (abs_rtr_le _).trans ?_
        rw [Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left hnR (by positivity)
      have h3 : |((trQ At - trQ Rt : ℚ) : ℝ)| ≤ ((2 * P.s * κ : ℕ) : ℝ) := by
        push_cast
        rw [hκR]
        calc |((trQ At : ℚ) : ℝ) - ((trQ Rt : ℚ) : ℝ)|
            ≤ |((trQ At : ℚ) : ℝ)| + |((trQ Rt : ℚ) : ℝ)| := abs_sub _ _
          _ ≤ P.s * (2 ^ P.K + 1) + P.s * (2 ^ P.K + 1) := add_le_add h1 h2
          _ = 2 * P.s * (2 ^ P.K + 1) := by ring
      exact_mod_cast h3
    exact abs_int_le_of_eq (by rw [hB]; push_cast; ring) hq
  have hQ1B : ∀ r < P.n, |P.V x (P.qI j 0 r)| ≤ (κ : ℤ) * ((2 ^ P.b * (P.DX * P.DX) : ℕ) : ℤ) := by
    intro r hr
    have hq : |quadQ (X (rows.getD r dflt)) Rt| ≤ (κ : ℚ) := by
      have : |((quadQ (X (rows.getD r dflt)) Rt : ℚ) : ℝ)| ≤ (κ : ℝ) := by
        rw [quadQ_cast, hκR]
        exact (abs_rowQuad_le hX _ _).trans hnR
      exact_mod_cast this
    exact abs_int_le_of_eq (by rw [hq0 r hr]; push_cast; ring) hq
  have hQ2B : ∀ r < P.n, |P.V x (P.qI j 1 r)| ≤
      ((κ ^ 2 : ℕ) : ℤ) * ((2 ^ P.b * 2 ^ P.b * (P.DX * P.DX) : ℕ) : ℤ) := by
    intro r hr
    have hq : |quadQ (X (rows.getD r dflt)) (Rt * Rt)| ≤ ((κ ^ 2 : ℕ) : ℚ) := by
      have : |((quadQ (X (rows.getD r dflt)) (Rt * Rt) : ℚ) : ℝ)| ≤ ((κ ^ 2 : ℕ) : ℝ) := by
        rw [quadQ_cast]
        push_cast
        rw [hκR]
        exact (abs_rowQuad_le hX _ _).trans hnRR
      exact_mod_cast this
    exact abs_int_le_of_eq (by rw [hq1 r hr]; push_cast; ring) hq
  have hrange : ∀ r < P.n, InRange P.W (((3 * (P.DX * P.DX) * 2 ^ P.b : ℕ) : ℤ) * P.V x (P.bI j) -
      4 * (P.V x (P.bI j) * P.V x (P.qI j 0 r) + P.V x (P.qI j 1 r)) - 1) := by
    intro r hr
    have h1 := hQ1B r hr
    have h2 := hQ2B r hr
    have hκ1 : 1 ≤ κ := by rw [hκ]; exact Nat.le_add_left _ _
    have := test_range (B := P.V x (P.bI j)) (Q1 := P.V x (P.qI j 0 r)) (Q2 := P.V x (P.qI j 1 r))
      (s := P.s) (κ := κ) (δ := P.DX * P.DX) (β := 2 ^ P.b) (W := P.W) hs1 hκ1
      (by push_cast at hbtB ⊢; linarith) (by push_cast at h1 ⊢; linarith)
      (by push_cast at h2 ⊢; linarith) hWt
    exact this
  -- the accept bits
  set pred : ρ → Bool := fun i => !(I.contains i) && decide (apxScore D (X i) < 3 / 4) with hpred
  have hacc : ∀ r < P.n, P.V x (P.accI j r) = if pred (rows.getD r dflt) = true then 1 else 0 := by
    intro r hr
    have hbq : ((P.V x (P.bI j) : ℤ) : ℚ) = D.bt * 2 ^ P.b := by rw [hB, hDbt]
    have hq0' : ((P.V x (P.qI j 0 r) : ℤ) : ℚ) =
        quadQ (X (rows.getD r dflt)) D.Rt.get * (2 ^ P.b * (P.DX * P.DX)) := by rw [hq0 r hr, hDRt]
    have hq1' : ((P.V x (P.qI j 1 r) : ℤ) : ℚ) =
        quadQ (X (rows.getD r dflt)) D.R2.get * (2 ^ P.b * 2 ^ P.b * (P.DX * P.DX)) := by
      rw [hq1 r hr, hDR2]
    have hiff := test_iff hDX hbt0 hbq hq0' hq1'
    rw [P.V_acc x hK hj hr]
    simp only [Par.accE, Par.testE, geZ, eval]
    rw [geZ_val (hrange r hr), hu r hr]
    have hsc : apxScore D (X (rows.getD r dflt)) = quadQ (X (rows.getD r dflt)) D.Rt.get +
        quadQ (X (rows.getD r dflt)) D.R2.get / D.bt := rfl
    by_cases hin : rows.getD r dflt ∈ I
    · have hct : I.contains (rows.getD r dflt) = true := List.contains_iff_mem.2 hin
      have : pred (rows.getD r dflt) = false := by
        simp only [hpred, hct, Bool.not_true, Bool.false_and]
      rw [ite_eq_left hin, this]
      simp
    · have hcf : I.contains (rows.getD r dflt) = false := by
        cases h : I.contains (rows.getD r dflt)
        · rfl
        · exact absurd (List.contains_iff_mem.1 h) hin
      have hp : pred (rows.getD r dflt) = true ↔ apxScore D (X (rows.getD r dflt)) < 3 / 4 := by
        simp only [hpred, hcf, Bool.not_false, Bool.true_and, decide_eq_true_eq]
      rw [ite_eq_right hin, hsc] at *
      by_cases ht : 0 ≤ ((3 * (P.DX * P.DX) * 2 ^ P.b : ℕ) : ℤ) * P.V x (P.bI j) -
          4 * (P.V x (P.bI j) * P.V x (P.qI j 0 r) + P.V x (P.qI j 1 r)) - 1
      · rw [ite_eq_left ht, ite_eq_left (hp.2 (hiff.1 ht))]
        ring
      · rw [ite_eq_right ht, ite_eq_right (fun h => ht (hiff.2 (hp.1 h)))]
        ring
  have hacc01 : ∀ r < P.n, P.V x (P.accI j r) = 0 ∨ P.V x (P.accI j r) = 1 := by
    intro r hr
    rw [hacc r hr]
    split_ifs <;> simp
  -- the first-hit bits
  have hh : ∀ r < P.n, P.V x (P.hI j r) = P.V x (P.accI j r) *
      (if 0 ≤ -(∑ r' ∈ Finset.range r, P.V x (P.accI j r')) then 1 else 0) := by
    intro r hr
    have hs0 : 0 ≤ ∑ r' ∈ Finset.range r, P.V x (P.accI j r') :=
      Finset.sum_nonneg fun r' hr' => by
        rcases hacc01 r' (by simp at hr'; omega) with h | h <;> omega
    have hsr : ∑ r' ∈ Finset.range r, P.V x (P.accI j r') ≤ r := by
      calc _ ≤ ∑ r' ∈ Finset.range r, (1 : ℤ) := Finset.sum_le_sum fun r' hr' => by
            rcases hacc01 r' (by simp at hr'; omega) with h | h <;> omega
        _ = r := by simp
    have hin : InRange P.W (0 - ∑ r' ∈ Finset.range r, P.V x (P.accI j r')) := by
      apply WExp.inRange_of_abs (m := P.n) _ hWn
      rw [zero_sub, abs_neg, abs_of_nonneg hs0]
      have : (r : ℤ) ≤ P.n := by exact_mod_cast hr.le
      linarith
    rw [P.V_h x hK hj hr]
    simp only [Par.hE, geZ, eval, eval_sumE, List.map_map, Function.comp_def]
    rw [listSum_range, geZ_val hin, zero_sub]
  -- the row returned by the scan
  obtain ⟨i₀, hi₀I, hi₀⟩ := hex
  obtain ⟨r₁, hr₁, hr₁i⟩ := exists_getD (hall i₀) dflt
  rw [hrl] at hr₁
  have hP : ∃ r, r < P.n ∧ pred (rows.getD r dflt) = true :=
    ⟨r₁, hr₁, by rw [hr₁i]; simp [hpred, hi₀I, hi₀]⟩
  classical
  obtain ⟨r0, hr0n, hr0p, hmin⟩ : ∃ r0, r0 < P.n ∧ pred (rows.getD r0 dflt) = true ∧
      ∀ r < r0, pred (rows.getD r dflt) = false := by
    refine ⟨Nat.find hP, (Nat.find_spec hP).1, (Nat.find_spec hP).2, fun r hr => ?_⟩
    have := Nat.find_min hP hr
    have hfs := (Nat.find_spec hP).1
    simp only [not_and] at this
    cases h : pred (rows.getD r dflt)
    · rfl
    · exact absurd h (this (by omega))
  have hfind : rows.find? pred = some (rows.getD r0 dflt) :=
    find?_getD pred dflt rows _ (by rw [hrl]; exact hr0n) hr0p hmin
  have hhit := first_hit hacc01 hh hr0n (by rw [hacc _ hr0n, ite_eq_left hr0p])
    (fun r hr => by rw [hacc r (by omega), ite_eq_right (by rw [hmin r hr]; simp)])
  have hsel : selStep X rows dflt P.n I = rows.getD r0 dflt := by
    unfold selStep
    rw [← hbd, ← hKd]
    show (match rows.find? pred with | some i => i | none => dflt) = _
    rw [hfind]
  have hr0I : rows.getD r0 dflt ∉ I := by
    intro hin
    have hct : I.contains (rows.getD r0 dflt) = true := List.contains_iff_mem.2 hin
    have : pred (rows.getD r0 dflt) = false := by
      simp only [hpred, hct, Bool.not_true, Bool.false_and]
    rw [this] at hr0p
    exact absurd hr0p (by decide)
  rw [hsel]
  have hidx : P.V x (P.idxI j) = r0 := by
    rw [P.V_idx x hK hj]
    simp only [Par.idxE, eval_sumE, List.map_map, Function.comp_def, eval]
    rw [listSum_range, Finset.sum_eq_single r0]
    · rw [hhit _ hr0n, ite_eq_left rfl, mul_one]
    · intro r hr hne
      rw [hhit r (Finset.mem_range.1 hr), ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 hr0n) h
  have hused : ∀ r < P.n, P.V x (P.uIn (j + 1) r) =
      if rows.getD r dflt ∈ I ++ [rows.getD r0 dflt] then 1 else 0 := by
    intro r hr
    rw [P.V_uSucc x hK hj hr, hu r hr, hhit r hr]
    by_cases hrr : r = r0
    · rw [hrr, ite_eq_right hr0I, ite_eq_left rfl,
        ite_eq_left (List.mem_append_right _ (List.mem_singleton_self _))]
      ring
    · have hne : rows.getD r dflt ≠ rows.getD r0 dflt := fun h =>
        hrr ((getD_inj hnd dflt (by rw [hrl]; exact hr) (by rw [hrl]; exact hr0n)).1 h)
      have hmem : rows.getD r dflt ∈ I ++ [rows.getD r0 dflt] ↔ rows.getD r dflt ∈ I := by
        rw [List.mem_append, List.mem_singleton]
        exact ⟨fun h => h.resolve_right hne, Or.inl⟩
      rw [ite_eq_right hrr, add_zero]
      by_cases hin : rows.getD r dflt ∈ I
      · rw [ite_eq_left hin, ite_eq_left (hmem.2 hin)]
      · rw [ite_eq_right hin, ite_eq_right (fun h => hin (hmem.1 h))]
  refine ⟨r0, hr0n, rfl, hidx, hhit, hused, ?_⟩
  -- the bounds of every value of the step
  have hGt : 2 * P.n * (P.DX * P.DX) ≤ P.G := by unfold G; omega
  have hGL : P.L ≤ P.G := by
    have : P.n * (P.DX * P.DX) ≤ 2 * P.n * (P.DX * P.DX) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
    unfold Par.L; omega
  have hGn : (2 ^ P.K + 1) * 2 ^ P.b ≤ P.G := by
    have : (2 ^ P.K + 1) * 2 ^ P.b ≤ 2 * (2 ^ P.K + 1) * 2 ^ P.b := by
      rw [mul_assoc 2]; exact Nat.le_mul_of_pos_left _ (by norm_num)
    unfold G; omega
  have hG1 : 1 ≤ P.G := by unfold G; omega
  have hGn' : P.n ≤ P.G := by unfold G; omega
  have hused01 : ∀ r < P.n, |P.V x (P.uIn j r)| ≤ 1 := fun r hr => by
    rw [hu r hr]; split_ifs <;> simp
  have hxb : ∀ (r : ℕ) (a : Fin P.s) (q : ℕ), r < P.n → q < 2 → |x (P.xI r a q)| ≤ P.DX :=
    fun r a q hr hq => frame_bound P hX hx hr a hq
  -- the norms of all doublings
  have hnorm : ∀ z < 2, ∀ k, 1 ≤ k → k ≤ P.K → ∀ w < 2, ∀ (a c : Fin P.s) (p : ℕ), p < 2 →
      |P.V x (P.nI j z k w a c p)| ≤ (2 ^ P.K + 1) * 2 ^ P.b := by
    intro z hz k hk1 hk w hw a c p hp
    have h6k : (6 : ℝ) ^ k * ((P.s + P.s) * (1 / 2) ^ P.b) ≤ 1 := by
      have : (6 : ℝ) ^ k ≤ 6 ^ P.K := pow_le_pow_right₀ (by norm_num) hk
      have h0 : (0 : ℝ) ≤ (P.s + P.s) * (1 / 2) ^ P.b := by positivity
      nlinarith
    have h2k : (2 : ℝ) ^ k + 1 ≤ ((2 ^ P.K + 1 : ℕ) : ℝ) := by
      push_cast
      have : (2 : ℝ) ^ k ≤ 2 ^ P.K := pow_le_pow_right₀ (by norm_num) hk
      linarith
    have h2K : (2 : ℝ) ≤ ((2 ^ P.K + 1 : ℕ) : ℝ) := by
      push_cast
      have : (1 : ℝ) ≤ 2 ^ P.K := one_le_pow₀ (by norm_num)
      linarith
    rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
    · obtain ⟨hn1, hn2⟩ := neu_norm_le hEn0 h6k
      obtain ⟨hr1, hr2⟩ := P.rep_n hK x hj (z := 0) (by norm_num) hE0 hEn0 hL hE1 k hk1 hk
      rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl
      · have := int_bound_of_rep hr1 (L := 2 ^ P.b) (by push_cast; ring)
          (c := 2 ^ P.K + 1) (hn1.trans h2K) a c hp
        exact_mod_cast this
      · have := int_bound_of_rep hr2 (L := 2 ^ P.b) (by push_cast; ring)
          (c := 2 ^ P.K + 1) (hn2.trans h2k) a c hp
        exact_mod_cast this
    · obtain ⟨hn1, hn2⟩ := neu_norm_le hEn1 h6k
      obtain ⟨hr1, hr2⟩ := P.rep_n hK x hj (z := 1) (by norm_num) hE1' hEn1 hL hE1 k hk1 hk
      rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl
      · have := int_bound_of_rep hr1 (L := 2 ^ P.b) (by push_cast; ring)
          (c := 2 ^ P.K + 1) (hn1.trans h2K) a c hp
        exact_mod_cast this
      · have := int_bound_of_rep hr2 (L := 2 ^ P.b) (by push_cast; ring)
          (c := 2 ^ P.K + 1) (hn2.trans h2k) a c hp
        exact_mod_cast this
  -- the matrices of the quadratic forms
  have hmb : ∀ z < 2, ∀ (a c : Fin P.s) (p : ℕ), p < 2 → |P.V x (P.mOf j z a c p)| ≤
      (if z = 0 then (2 ^ P.K + 1) * 2 ^ P.b else (2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b) : ℕ) := by
    intro z hz a c p hp
    rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
    · rw [hm0, ite_eq_left rfl]
      exact hnorm 1 (by norm_num) P.K hK le_rfl 1 (by norm_num) a c p hp
    · rw [hm1, ite_eq_right (by norm_num)]
      have := int_bound_of_rep hR2 (L := 2 ^ P.b * 2 ^ P.b) (by push_cast; ring)
        (c := (2 ^ P.K + 1) ^ 2) (by push_cast; exact hnRR) a c hp
      exact_mod_cast this
  intro o ho
  refine P.stepE_cases (fun o _ => |P.V x (P.sb j + o)| ≤ (P.G : ℤ)) j ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ o ho
  · intro a c p ha hc hp
    have := P.bound_t hK hX hx hj hused01 ha hc hp
    exact this.trans (by exact_mod_cast hGt)
  · intro z a c p hz ha hc hp
    rw [show P.sb j + ((1 + z) * P.q2 + mI P.s a c p) = P.eI j z a c p by unfold Par.eI; omega]
    have hEz : Rep (P.V x) (P.eI j z) (P.L : ℚ) (1 - (scalarQ (P.uq j z) - (gramQ X I).get)) :=
      P.rep_e hK x hj hz hn0 hT
    have hEzn : ‖cm (1 - (scalarQ (P.uq j z) - (gramQ X I).get))‖ ≤ ((1 : ℕ) : ℝ) := by
      rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
      · rw [hu0]; exact_mod_cast hEn0
      · rw [hu1]; exact_mod_cast hEn1
    have := int_bound_of_rep hEz rfl hEzn ⟨a, ha⟩ ⟨c, hc⟩ hp
    simp only [Nat.cast_one, one_mul] at this
    exact this.trans (by exact_mod_cast hGL)
  · intro z k w a c p hz hk1 hk hw ha hc hp
    rw [show P.sb j + (P.oNA + z * (2 * (P.K * P.q2)) + (k - 1) * (2 * P.q2) + w * P.q2 +
      mI P.s a c p) = P.nI j z k w a c p by unfold Par.nI; omega]
    exact (hnorm z hz k hk1 hk w hw ⟨a, ha⟩ ⟨c, hc⟩ p hp).trans (by exact_mod_cast hGn)
  · intro a c p ha hc hp
    rw [show P.sb j + (P.oR2 + mI P.s a c p) = P.r2I j a c p by unfold Par.r2I; omega]
    have := hmb 1 (by norm_num) ⟨a, ha⟩ ⟨c, hc⟩ p hp
    rw [hm1, ite_eq_right (by norm_num)] at this
    have g : (2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b) ≤ P.G := by unfold G; omega
    exact this.trans (by exact_mod_cast g)
  · have g : 2 * P.s * (2 ^ P.K + 1) * 2 ^ P.b ≤ P.G := by unfold G; omega
    refine hbtB.trans ?_
    rw [hκ, ← Nat.cast_mul]; exact_mod_cast g
  · intro z r a p hz hr ha hp
    rw [show P.sb j + ((if z = 0 then P.oW1 else P.oW2) + mI P.s r a p) = P.wI j z r a p by
      unfold Par.wI; omega]
    rw [P.val_w hK x hj hz hr ⟨a, ha⟩ hp]
    have hb := bound_w (s := P.s) (D := P.DX) (p := p)
      (e := if z = 0 then (2 ^ P.K + 1) * 2 ^ P.b else (2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b))
      (m0 := fun c : Fin P.s => P.V x (P.mOf j z a c 0))
      (m1 := fun c : Fin P.s => P.V x (P.mOf j z a c 1))
      (x0 := fun c => x (P.xI r c 0)) (x1 := fun c => x (P.xI r c 1))
      (fun c => hmb z hz ⟨a, ha⟩ c 0 (by norm_num)) (fun c => hmb z hz ⟨a, ha⟩ c 1 (by norm_num))
      (fun c => hxb r c 0 hr (by norm_num)) (fun c => hxb r c 1 hr (by norm_num))
    refine hb.trans ?_
    have g0 : P.s * 2 * ((2 ^ P.K + 1) * 2 ^ P.b) * P.DX ≤ P.G := by unfold G; omega
    have g1 : P.s * 2 * ((2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b)) * P.DX ≤ P.G := by
      unfold G; omega
    rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
    · rw [ite_eq_left rfl]; exact_mod_cast g0
    · rw [ite_eq_right (show (1 : ℕ) ≠ 0 by norm_num)]; exact_mod_cast g1
  · intro z r hz hr
    rw [show P.sb j + ((if z = 0 then P.oQ1 else P.oQ2) + r) = P.qI j z r by unfold Par.qI; omega]
    have g0 : (2 ^ P.K + 1) * (2 ^ P.b * (P.DX * P.DX)) ≤ P.G := by unfold G; omega
    have g1 : (2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b * (P.DX * P.DX)) ≤ P.G := by
      unfold G; omega
    rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
    · refine (hQ1B r hr).trans ?_
      rw [hκ, ← Nat.cast_mul]; exact_mod_cast g0
    · refine (hQ2B r hr).trans ?_
      rw [hκ, ← Nat.cast_mul]; exact_mod_cast g1
  · intro r hr
    rw [show P.sb j + (P.oAcc + r) = P.accI j r by unfold Par.accI; omega]
    rcases hacc01 r hr with h | h
    · rw [h]; simp
    · rw [h]; simpa using hG1
  · intro r hr
    rw [show P.sb j + (P.oH + r) = P.hI j r by unfold Par.hI; omega, hhit r hr]
    split_ifs
    · simpa using hG1
    · simp
  · rw [show P.sb j + P.oIdx = P.idxI j by unfold Par.idxI; omega, hidx]
    simp only [Nat.abs_cast]
    exact_mod_cast hr0n.le.trans hGn'
  · intro r hr
    have e : P.sb j + (P.oU + r) = P.uIn (j + 1) r := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := P.offs_facts
      unfold Par.uIn Par.sb; rw [Nat.succ_mul]; omega
    rw [e, hused r hr]
    split_ifs
    · simpa using hG1
    · simp

end Stage

end Par

end SelC

end LinearQuerySynthesis
