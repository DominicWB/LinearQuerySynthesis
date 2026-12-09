/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.GatePrep

/-!
# Two-level unitaries and an explicit uniform-row unitary

The terminal of the construction erases a uniform row state with a fixed unitary whose first
column is `|u⟩ = d^{-1/2} ∑_{k<d} |k⟩`. The matrix-level construction took a Householder
completion (`uRowGate`, by `Classical.choose`); for the elementary-gate version it is replaced by
an explicit product of two-level rotations (Givens rotations), each a rotation by a fixed angle on
two consecutive labels.

* `twoLevel i j A`: the `2 × 2` unitary `A` on the pair `(i, j)` (`i ↔ false`, `j ↔ true`) and the
  identity elsewhere; `twoLevel_mem`, `twoLevel_mul_ket_i`, `twoLevel_mul_ket_other`.
* `givensU d L k`: the product of the rotations on `(k', k' + 1)` for `k' < k` with the angles
  `cos(θ/2) = (d - k')^{-1/2}`; **`givensU_col`**: its first column is the uniform state on the
  first `k + 1` labels with the remaining mass on label `k + 1`.
* **`uRowGateE`**, `uRowGateE_mem`, **`uRowGateE_col`**: the explicit unitary with first column
  `uRow d L`.
* `attGateE`, `attGateE_mem`, `attGateE_ff`: the explicit attenuation rotation `R_y(2 arccos a)`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

open Matrix

section TwoLevel

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The two-level unitary** acting as `A` on the pair `(i, j)` (`i ↔ false`, `j ↔ true`) and as the
identity on every other basis state. -/
noncomputable def twoLevel (i j : X) (A : Matrix Bool Bool ℂ) : Matrix X X ℂ :=
  Matrix.of fun a b =>
    if (a = i ∨ a = j) ∧ (b = i ∨ b = j) then A (decide (a = j)) (decide (b = j))
    else if a = b then 1 else 0

/-- The pair as an embedding of `Bool`. -/
def pairEmb (i j : X) (hij : i ≠ j) : Bool ↪ X where
  toFun c := if c then j else i
  inj' c c' h := by
    cases c <;> cases c' <;> simp_all [Ne.symm hij]

@[simp] theorem pairEmb_false (i j : X) (hij : i ≠ j) : pairEmb i j hij false = i := rfl

@[simp] theorem pairEmb_true (i j : X) (hij : i ≠ j) : pairEmb i j hij true = j := rfl

theorem twoLevel_apply_pair (i j : X) (hij : i ≠ j) (A : Matrix Bool Bool ℂ) (c c' : Bool) :
    twoLevel i j A (pairEmb i j hij c) (pairEmb i j hij c') = A c c' := by
  cases c <;> cases c' <;> simp [twoLevel, Ne.symm hij, hij]

theorem twoLevel_apply_left_out (i j : X) (A : Matrix Bool Bool ℂ) {a : X} (ha : ¬ (a = i ∨ a = j))
    (b : X) : twoLevel i j A a b = if a = b then 1 else 0 := by
  simp [twoLevel, ha]

theorem twoLevel_apply_right_out (i j : X) (A : Matrix Bool Bool ℂ) (a : X) {b : X}
    (hb : ¬ (b = i ∨ b = j)) : twoLevel i j A a b = if a = b then 1 else 0 := by
  simp [twoLevel, hb]

/-- **The two-level unitary of a unitary is unitary.** -/
theorem twoLevel_mem (i j : X) (hij : i ≠ j) {A : Matrix Bool Bool ℂ}
    (hA : A ∈ unitaryGroup Bool ℂ) : twoLevel i j A ∈ unitaryGroup X ℂ := by
  rw [mem_unitaryGroup_iff']
  have hA' : star A * A = 1 := (mem_unitaryGroup_iff'.1 hA)
  ext a b
  rw [star_eq_conjTranspose, Matrix.mul_apply]
  -- split the sum into the pair and the rest
  have hsplit : ∀ f : X → ℂ, ∑ k, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    ring
  rw [hsplit]
  have hrest : ∀ k ∈ (Finset.univ.erase i).erase j, ¬ (k = i ∨ k = j) := by
    intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    tauto
  by_cases ha : a = i ∨ a = j <;> by_cases hb : b = i ∨ b = j
  · -- both in the pair
    have hr : ∑ k ∈ (Finset.univ.erase i).erase j, (twoLevel i j A)ᴴ a k * twoLevel i j A k b = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [conjTranspose_apply, twoLevel_apply_left_out i j A (hrest k hk),
          twoLevel_apply_left_out i j A (hrest k hk)]
        have hka : k ≠ a := fun h => hrest k hk (h ▸ ha)
        simp [hka]
    rw [hr, add_zero]
    have hAe : ∀ c c' : Bool, (star A * A) c c' = if c = c' then 1 else 0 := fun c c' => by
      rw [hA', Matrix.one_apply]
    obtain ⟨ca, rfl⟩ : ∃ ca, a = pairEmb i j hij ca := by
      rcases ha with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨cb, rfl⟩ : ∃ cb, b = pairEmb i j hij cb := by
      rcases hb with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    have hTi : ∀ c, twoLevel i j A i (pairEmb i j hij c) = A false c := fun c =>
      twoLevel_apply_pair i j hij A false c
    have hTj : ∀ c, twoLevel i j A j (pairEmb i j hij c) = A true c := fun c =>
      twoLevel_apply_pair i j hij A true c
    have h := hAe ca cb
    rw [Matrix.mul_apply, Fintype.sum_bool] at h
    simp only [conjTranspose_apply, hTi, hTj]
    simp only [Matrix.star_apply] at h
    have hinj : (pairEmb i j hij ca = pairEmb i j hij cb) ↔ (ca = cb) :=
      (pairEmb i j hij).injective.eq_iff
    rw [Matrix.one_apply]
    simp only [hinj]
    rw [← h]
    ring
  · -- a in the pair, b outside
    have h1 : (twoLevel i j A)ᴴ a i * twoLevel i j A i b = 0 := by
      rw [twoLevel_apply_right_out i j A i hb]
      have : i ≠ b := fun h => hb (Or.inl h.symm)
      simp [this]
    have h2 : (twoLevel i j A)ᴴ a j * twoLevel i j A j b = 0 := by
      rw [twoLevel_apply_right_out i j A j hb]
      have : j ≠ b := fun h => hb (Or.inr h.symm)
      simp [this]
    have hr : ∑ k ∈ (Finset.univ.erase i).erase j, (twoLevel i j A)ᴴ a k * twoLevel i j A k b = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [conjTranspose_apply, twoLevel_apply_left_out i j A (hrest k hk)]
        have hka : k ≠ a := fun h => hrest k hk (h ▸ ha)
        simp [hka]
    rw [h1, h2, hr, Matrix.one_apply]
    have : a ≠ b := fun h => hb (h ▸ ha)
    simp [this]
  · -- a outside, b in the pair
    have h1 : (twoLevel i j A)ᴴ a i * twoLevel i j A i b = 0 := by
      rw [conjTranspose_apply, twoLevel_apply_right_out i j A i ha]
      have : i ≠ a := fun h => ha (Or.inl h.symm)
      simp [this]
    have h2 : (twoLevel i j A)ᴴ a j * twoLevel i j A j b = 0 := by
      rw [conjTranspose_apply, twoLevel_apply_right_out i j A j ha]
      have : j ≠ a := fun h => ha (Or.inr h.symm)
      simp [this]
    have hr : ∑ k ∈ (Finset.univ.erase i).erase j, (twoLevel i j A)ᴴ a k * twoLevel i j A k b = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [twoLevel_apply_left_out i j A (hrest k hk) b]
        have hkb : k ≠ b := fun h => hrest k hk (h ▸ hb)
        simp [hkb]
    rw [h1, h2, hr, Matrix.one_apply]
    have : a ≠ b := fun h => ha (h ▸ hb)
    simp [this]
  · -- both outside
    have h1 : (twoLevel i j A)ᴴ a i * twoLevel i j A i b = 0 := by
      rw [twoLevel_apply_right_out i j A i hb]
      have : i ≠ b := fun h => hb (Or.inl h.symm)
      simp [this]
    have h2 : (twoLevel i j A)ᴴ a j * twoLevel i j A j b = 0 := by
      rw [twoLevel_apply_right_out i j A j hb]
      have : j ≠ b := fun h => hb (Or.inr h.symm)
      simp [this]
    rw [h1, h2, zero_add, zero_add]
    have hmem : ∀ c, ¬ (c = i ∨ c = j) → c ∈ (Finset.univ.erase i).erase j := by
      intro c hc
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      tauto
    rw [Finset.sum_eq_single a]
    · rw [conjTranspose_apply, twoLevel_apply_left_out i j A ha, twoLevel_apply_left_out i j A ha,
        Matrix.one_apply]
      simp
    · intro k hk hka
      rw [conjTranspose_apply, twoLevel_apply_left_out i j A (hrest k hk)]
      simp [hka]
    · intro h; exact absurd (hmem a ha) h

theorem twoLevel_mul_ket_i (i j : X) (hij : i ≠ j) (A : Matrix Bool Bool ℂ) :
    twoLevel i j A * ket i = A false false • ket i + A true false • ket j := by
  ext a u
  rw [mul_ket_apply']
  simp only [Matrix.add_apply, Matrix.smul_apply, ket, Matrix.of_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  by_cases hai : a = i
  · subst hai; simp [twoLevel, hij]
  · by_cases haj : a = j
    · subst haj; simp [twoLevel, hai, hij]
    · simp [twoLevel, hai, haj]

theorem twoLevel_mul_ket_other (i j : X) (A : Matrix Bool Bool ℂ) {c : X}
    (hc : ¬ (c = i ∨ c = j)) : twoLevel i j A * ket c = ket c := by
  ext a u
  rw [mul_ket_apply', twoLevel_apply_right_out i j A a hc]
  simp [ket]

end TwoLevel

section Givens

variable (d L : ℕ) [NeZero d]

/-- The angle of the `k`-th Givens rotation: `cos(θ_k/2) = (d - k)^{-1/2}` (`θ_k = 0` past the
last label). -/
noncomputable def givensAngle (k : ℕ) : ℝ := 2 * Real.arccos (Real.sqrt (1 / (d - k : ℝ)))

/-- The labels of the index register `Fin d ⊕ Fin L` in order (`k` for `k < d`). -/
def labelK (k : ℕ) : Fin d ⊕ Fin L := Sum.inl (Fin.ofNat d k)

/-- **The Givens product** `R_{k-1} ⋯ R_0`, `R_k` the rotation by `θ_k` on the labels
`(k, k + 1)`. -/
noncomputable def givensU : ℕ → Matrix (Fin d ⊕ Fin L) (Fin d ⊕ Fin L) ℂ
  | 0 => 1
  | k + 1 => twoLevel (labelK d L k) (labelK d L (k + 1)) (ryM (givensAngle d k)) * givensU k

omit [NeZero d] in
theorem cos_half_givens {k : ℕ} (hk : k < d) :
    Real.cos (givensAngle d k / 2) = Real.sqrt (1 / (d - k : ℝ)) := by
  have hdk : (0 : ℝ) < d - k := by
    have : (k : ℝ) < d := by exact_mod_cast hk
    linarith
  have h0 : 0 ≤ Real.sqrt (1 / (d - k : ℝ)) := Real.sqrt_nonneg _
  have h1 : Real.sqrt (1 / (d - k : ℝ)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    rw [div_le_one hdk]
    have : (1 : ℝ) ≤ d - k := by
      have : k + 1 ≤ d := hk
      have h' : ((k : ℝ) + 1) ≤ d := by exact_mod_cast this
      linarith
    linarith
  rw [givensAngle, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact Real.cos_arccos (by linarith) h1

omit [NeZero d] in
theorem sin_half_givens {k : ℕ} (hk : k < d) :
    Real.sin (givensAngle d k / 2) = Real.sqrt ((d - k - 1 : ℝ) / (d - k)) := by
  have hdk : (0 : ℝ) < d - k := by
    have : (k : ℝ) < d := by exact_mod_cast hk
    linarith
  have hc := cos_half_givens d hk
  have hs : 0 ≤ Real.sin (givensAngle d k / 2) := by
    rw [givensAngle, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sin_arccos]
    exact Real.sqrt_nonneg _
  have h2 : Real.sin (givensAngle d k / 2) ^ 2 = (d - k - 1 : ℝ) / (d - k) := by
    have := Real.sin_sq_add_cos_sq (givensAngle d k / 2)
    rw [hc, Real.sq_sqrt (by positivity)] at this
    field_simp at this ⊢
    linarith
  rw [← h2, Real.sqrt_sq hs]

theorem labelK_injective {m m' : ℕ} (hm : m < d) (hm' : m' < d)
    (h : labelK d L m = labelK d L m') : m = m' := by
  simp only [labelK, Sum.inl.injEq] at h
  have := congrArg Fin.val h
  simp only [Fin.val_ofNat] at this
  rwa [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hm'] at this

theorem labelK_ne {m m' : ℕ} (hm : m < d) (hm' : m' < d) (h : m ≠ m') :
    labelK d L m ≠ labelK d L m' := fun e => h (labelK_injective d L hm hm' e)

/-- **The first column of the Givens product**: for `k < d`, the uniform amplitude `d^{-1/2}` on
the labels `m < k` and the remaining mass `√((d - k)/d)` on label `k`. -/
theorem givensU_col {k : ℕ} (hk : k < d) :
    givensU d L k * ket (labelK d L 0) =
      ∑ m : Fin k, ((Real.sqrt d : ℝ) : ℂ)⁻¹ • ket (labelK d L m) +
        ((Real.sqrt ((d - k : ℝ) / d) : ℝ) : ℂ) • ket (labelK d L k) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  induction k with
  | zero =>
    simp only [givensU, Matrix.one_mul, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
      Nat.cast_zero, sub_zero, div_self hd0.ne', Real.sqrt_one, Complex.ofReal_one, one_smul]
  | succ k ih =>
    have hk' : k < d := by omega
    have hdk : (0 : ℝ) < d - k := by
      have : (k : ℝ) < d := by exact_mod_cast hk'
      linarith
    rw [givensU, Matrix.mul_assoc, ih hk', Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul,
      twoLevel_mul_ket_i _ _ (labelK_ne d L hk' hk (by omega))]
    have hother : ∀ m : Fin k, twoLevel (labelK d L k) (labelK d L (k + 1))
        (ryM (givensAngle d k)) * (((Real.sqrt d : ℝ) : ℂ)⁻¹ • ket (labelK d L m)) =
        ((Real.sqrt d : ℝ) : ℂ)⁻¹ • ket (labelK d L m) := by
      intro m
      rw [Matrix.mul_smul, twoLevel_mul_ket_other]
      rintro (h | h)
      · exact absurd (labelK_injective d L (by omega) hk' h) (by omega)
      · exact absurd (labelK_injective d L (by omega) hk h) (by omega)
    simp only [hother]
    -- the entries of the rotation
    have hc : ryM (givensAngle d k) false false = ((Real.sqrt (1 / (d - k : ℝ)) : ℝ) : ℂ) := by
      simp [ryM, cos_half_givens d hk']
    have hs : ryM (givensAngle d k) true false =
        ((Real.sqrt ((d - k - 1 : ℝ) / (d - k)) : ℝ) : ℂ) := by
      simp [ryM, sin_half_givens d hk']
    rw [hc, hs, smul_add, smul_smul, smul_smul, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have e1 : ((Real.sqrt ((d - k : ℝ) / d) : ℝ) : ℂ) * ((Real.sqrt (1 / (d - k : ℝ)) : ℝ) : ℂ) =
        ((Real.sqrt d : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), ← Complex.ofReal_inv,
        ← Real.sqrt_inv]
      congr 2
      field_simp
    have e2 : ((Real.sqrt ((d - k : ℝ) / d) : ℝ) : ℂ) *
        ((Real.sqrt ((d - k - 1 : ℝ) / (d - k)) : ℝ) : ℂ) =
        ((Real.sqrt ((d - (k + 1 : ℕ) : ℝ) / d) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
      congr 2
      push_cast
      field_simp
      ring
    rw [e1, e2]
    abel

/-- **The explicit uniform-row unitary**: the Givens product with first column `uRow d L`. -/
noncomputable def uRowGateE : Matrix (Fin d ⊕ Fin L) (Fin d ⊕ Fin L) ℂ := givensU d L (d - 1)

theorem givensU_mem (k : ℕ) (hk : k < d) : givensU d L k ∈ unitaryGroup (Fin d ⊕ Fin L) ℂ := by
  induction k with
  | zero => exact Submonoid.one_mem _
  | succ k ih =>
    exact Submonoid.mul_mem _ (twoLevel_mem _ _ (labelK_ne d L (by omega) hk (by omega))
      (ryM_mem _)) (ih (by omega))

theorem uRowGateE_mem : uRowGateE d L ∈ unitaryGroup (Fin d ⊕ Fin L) ℂ :=
  givensU_mem d L (d - 1) (by have := NeZero.pos d; omega)

theorem uRowGateE_col : uRowGateE d L * ket (Sum.inl (0 : Fin d) : Fin d ⊕ Fin L) = uRow d L := by
  have hd := NeZero.pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : (Sum.inl (0 : Fin d) : Fin d ⊕ Fin L) = labelK d L 0 := by
    simp [labelK]
  rw [h0, uRowGateE, givensU_col d L (by omega : d - 1 < d)]
  have hlast : ((Real.sqrt ((d - (d - 1 : ℕ) : ℝ) / d) : ℝ) : ℂ) = ((Real.sqrt d : ℝ) : ℂ)⁻¹ := by
    have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [this, show (d : ℝ) - (d - 1) = 1 by ring, ← Complex.ofReal_inv, ← Real.sqrt_inv, one_div]
  rw [hlast]
  set c : ℂ := ((Real.sqrt d : ℝ) : ℂ)⁻¹ with hc
  have hsum : ∑ m : Fin (d - 1), c • ket (labelK d L m) + c • ket (labelK d L (d - 1)) =
      ∑ m ∈ Finset.range d, c • ket (labelK d L m) := by
    rw [Fin.sum_univ_eq_sum_range (fun m => c • ket (labelK d L m)) (d - 1)]
    have hr : Finset.range d = Finset.range ((d - 1) + 1) := by congr 1; omega
    rw [hr, Finset.sum_range_succ]
  rw [hsum]
  ext x u
  rcases x with x | x
  · simp only [Matrix.sum_apply, Matrix.smul_apply, ket, Matrix.of_apply, smul_eq_mul, uRow]
    rw [Finset.sum_eq_single (x : ℕ)]
    · have : (Sum.inl x : Fin d ⊕ Fin L) = labelK d L x := by
        simp only [labelK, Sum.inl.injEq]
        exact Fin.ext (by simp)
      rw [← this]; simp [hc]
    · intro m hm hmx
      have hm' : m < d := Finset.mem_range.1 hm
      have : (Sum.inl x : Fin d ⊕ Fin L) ≠ labelK d L m := by
        intro h
        have h2 : (Sum.inl x : Fin d ⊕ Fin L) = labelK d L x := by
          simp only [labelK, Sum.inl.injEq]
          exact Fin.ext (by simp)
        exact hmx (labelK_injective d L hm' x.2 (h.symm.trans h2))
      simp [this]
    · intro h; exact absurd (Finset.mem_range.2 x.2) h
  · simp only [Matrix.sum_apply, Matrix.smul_apply, ket, Matrix.of_apply, smul_eq_mul, uRow,
      labelK, reduceCtorEq, ite_false, mul_zero, Finset.sum_const_zero]

/-- **The explicit attenuation rotation** `R_y(2 arccos a)`: `|0⟩ ↦ a|0⟩ + √(1 - a²)|1⟩`. -/
noncomputable def attGateE (a : ℝ) : Matrix Bool Bool ℂ := ryM (2 * Real.arccos a)

theorem attGateE_mem (a : ℝ) : attGateE a ∈ unitaryGroup Bool ℂ := ryM_mem _

theorem attGateE_ff {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : attGateE a false false = a := by
  simp only [attGateE, ryM, Matrix.of_apply, ite_true]
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cos_arccos (by linarith) ha1]

end Givens


end LinearQuerySynthesis
