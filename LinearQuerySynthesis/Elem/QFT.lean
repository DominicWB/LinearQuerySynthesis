/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.Rot

/-!
# The quantum Fourier transform on `2^k`

The Fourier transform on the `k` wires `l` (the number `b` of the input read with the first wire as
the lowest bit) with the output bit-reversed (the number `a` of the output read with the first wire
as the highest bit) is `fourL l`, with entries `2^{-k/2} e^{2πi a b / 2^k}`. It satisfies the
recursion `fourL (w :: l) = H_w · D_{w,l} · fourL l` (`fourL_cons`), where `D_{w,l}` is the
diagonal of the phases `e^{2πi a b_w / 2^{k+1}}`, a product of controlled phases between `w` and
the wires of `l` (`phaseD_cons`).

* `numL`, `numH`: the numbers held by a list of wires, lowest and highest bit first.
* `ephase k m = e^{2πi m/2^k}`.
* **`fourL_cons`**, `fourL_mem_unitaryGroup`.
* `cpMat c t θ`: the controlled phase `e^{iθ}` when wires `c` and `t` are one.
* `ancEnc`: the states of `W` as states of `W ⊕ Unit` with a clean ancilla.
* `cpC`, **`cpC_impl`**: two controlled twirls (`R_z(θ)` on `t` and `R_z(-θ)` on the ancilla,
  both controlled by `c`) implement `cpMat c t θ` on the clean ancilla to error `4η`.
* `qftC`, **`qftC_impl`**: the circuit implements `fourL l` on the clean ancilla to error
  `qftErr η k ≤ 2 k² η` (`qftErr_le`), with `k (k - 1) / 2` controlled phases
  (`length_qftC_le`).
* `shRC`, `revRC`, `revRC_spec`: the bit reversal by `k (k - 1) / 2` exchanges; `fourS l` the
  Fourier transform with input and output read lowest bit first, `fourS_eq`.
* `qftS`, **`qftS_impl`**: the transform with the output in order, to error `qftErr η k`, with at
  most `k² (2L + 59) + k` gates for words of length at most `L` (`length_qftS_le`).
* `RzSynth.words`: rotation synthesis gives words for all angles at one tolerance.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Elem

open Matrix

variable {W : Type*} [DecidableEq W] [Fintype W]

/-! ### Numbers on wires -/

/-- The number held by the wires `l`, the first wire the lowest bit. -/
def numL : List W → St W → ℕ
  | [], _ => 0
  | w :: l, x => (x w).val + 2 * numL l x

/-- The number held by the wires `l`, the first wire the highest bit. -/
def numH : List W → St W → ℕ
  | [], _ => 0
  | w :: l, x => 2 ^ l.length * (x w).val + numH l x

theorem numL_congr {x y : St W} : ∀ {l : List W}, (∀ w ∈ l, x w = y w) → numL l x = numL l y
  | [], _ => rfl
  | w :: l, h => by
    rw [numL, numL, h w List.mem_cons_self, numL_congr fun v hv => h v (List.mem_cons_of_mem _ hv)]

theorem numH_congr {x y : St W} : ∀ {l : List W}, (∀ w ∈ l, x w = y w) → numH l x = numH l y
  | [], _ => rfl
  | w :: l, h => by
    rw [numH, numH, h w List.mem_cons_self, numH_congr fun v hv => h v (List.mem_cons_of_mem _ hv)]

theorem numL_lt (x : St W) : ∀ l : List W, numL l x < 2 ^ l.length
  | [] => by simp [numL]
  | w :: l => by
    have h1 := numL_lt x l
    have h2 := ZMod.val_lt (x w)
    rw [numL, List.length_cons, pow_succ]
    omega

theorem numH_lt (x : St W) : ∀ l : List W, numH l x < 2 ^ l.length
  | [] => by simp [numH]
  | w :: l => by
    have h1 := numH_lt x l
    have h2 : (x w).val ≤ 1 := Nat.lt_succ_iff.1 (ZMod.val_lt (x w))
    rw [numH, List.length_cons, pow_succ]
    have : 2 ^ l.length * (x w).val ≤ 2 ^ l.length * 1 := Nat.mul_le_mul_left _ h2
    omega

/-! ### Fourier phases -/

/-- `e^{2πi m / 2^k}`. -/
noncomputable def ephase (k m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (2 : ℂ) ^ k)

theorem ephase_add (k a b : ℕ) : ephase k (a + b) = ephase k a * ephase k b := by
  rw [ephase, ephase, ephase, ← Complex.exp_add]
  congr 1
  push_cast; ring

theorem ephase_two_mul (k m : ℕ) : ephase (k + 1) (2 * m) = ephase k m := by
  rw [ephase, ephase]
  congr 1
  push_cast; rw [pow_succ]; field_simp

theorem ephase_pow_mul (k m : ℕ) : ephase k (2 ^ k * m) = 1 := by
  rw [ephase]
  have h : 2 * Real.pi * Complex.I * ((2 ^ k * m : ℕ) : ℂ) / (2 : ℂ) ^ k =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp
  rw [h]
  exact Complex.exp_nat_mul_two_pi_mul_I m

/-- The phase of the top bit: `e^{2πi 2^k a b / 2^{k+1}} = (-1)^{ab}`. -/
theorem ephase_half (k : ℕ) (a b : ZMod 2) : ephase (k + 1) (2 ^ k * (a.val * b.val)) = sgn (a * b) := by
  have hv : (a * b).val = a.val * b.val := by revert a b; decide
  rw [← hv, ephase]
  have h : 2 * Real.pi * Complex.I * ((2 ^ k * (a * b).val : ℕ) : ℂ) / (2 : ℂ) ^ (k + 1) =
      ((a * b).val : ℂ) * (Real.pi * Complex.I) := by
    push_cast; rw [pow_succ]; field_simp
  rw [h]
  rcases zmod2_cases (a * b) with h0 | h1
  · rw [h0]; simp [sgn]
  · rw [h1]
    have : (ZMod.val (1 : ZMod 2)) = 1 := rfl
    rw [this, Nat.cast_one, one_mul, Complex.exp_pi_mul_I]
    simp [sgn]

theorem norm_ephase (k m : ℕ) : ‖ephase k m‖ = 1 := by
  rw [ephase]
  have h : 2 * Real.pi * Complex.I * (m : ℂ) / (2 : ℂ) ^ k =
      ((2 * Real.pi * m / 2 ^ k : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem star_ephase_mul (k m : ℕ) : star (ephase k m) * ephase k m = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_ephase]
  simp

/-! ### The Fourier transform on wires -/

/-- `(1/√2)^k`. -/
noncomputable def isq (k : ℕ) : ℂ := (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ k

/-- **The Fourier transform on the wires `l`, output bit-reversed.** -/
noncomputable def fourL (l : List W) : Matrix (St W) (St W) ℂ :=
  Matrix.of fun x y => if ∀ w, w ∉ l → x w = y w then
    isq l.length * ephase l.length (numH l x * numL l y) else 0

/-- The phases between the wire `w` and the output of the transform on `l`, at denominator
`2^m`. -/
noncomputable def phaseD (w : W) (l : List W) (m : ℕ) : Matrix (St W) (St W) ℂ :=
  diagonal fun x => ephase m (numH l x * (x w).val)

theorem fourL_nil : fourL ([] : List W) = 1 := by
  ext x y
  simp only [fourL, Matrix.of_apply, List.not_mem_nil, not_false_eq_true, forall_const,
    List.length_nil, isq, pow_zero, numH, numL, mul_zero, one_mul, one_apply]
  by_cases h : x = y
  · subst h; simp [ephase]
  · rw [ite_eq_right (fun h' => h (funext h')), ite_eq_right h]

/-- **The recursion of the Fourier transform**: `fourL (w :: l) = H_w D_{w,l} fourL l`. -/
theorem fourL_cons {w : W} {l : List W} (hw : w ∉ l) :
    fourL (w :: l) = onWire w matH * (phaseD w l (l.length + 1) * fourL l) := by
  ext x y
  rw [Matrix.mul_apply]
  set u : St W := Function.update x w (y w) with hu
  have huw : u w = y w := by rw [hu, Function.update_self]
  have hul : ∀ v ∈ l, u v = x v := fun v hv => by
    rw [hu, Function.update_of_ne (fun e => hw (by rw [← e]; exact hv))]
  rw [Finset.sum_eq_single u]
  · rw [onWire_apply, Matrix.mul_apply, Finset.sum_eq_single u]
    · simp only [phaseD, diagonal_apply_eq, fourL, Matrix.of_apply]
      have hxu : ∀ v, v ≠ w → x v = u v := fun v hv => by rw [hu, Function.update_of_ne hv]
      rw [ite_eq_left hxu, huw, numH_congr hul]
      by_cases hc : ∀ v, v ∉ w :: l → x v = y v
      · have hc' : ∀ v, v ∉ l → u v = y v := by
          intro v hv
          by_cases hvw : v = w
          · subst hvw; exact huw
          · rw [← hxu v hvw]
            exact hc v (by simp [hvw, hv])
        rw [ite_eq_left hc, ite_eq_left hc']
        -- the phase algebra
        simp only [matH, Matrix.of_apply, isq, List.length_cons, numH, numL]
        rw [show (2 ^ l.length * (x w).val + numH l x) * ((y w).val + 2 * numL l y) =
            numH l x * (y w).val + 2 * (numH l x * numL l y) +
              (2 ^ l.length * ((x w).val * (y w).val) +
                2 ^ (l.length + 1) * ((x w).val * numL l y)) by ring]
        rw [ephase_add, ephase_add, ephase_add, ephase_two_mul, ephase_half, ephase_pow_mul, pow_succ]
        ring
      · rw [ite_eq_right hc]
        push Not at hc
        obtain ⟨v, hv, hxy⟩ := hc
        have hvw : v ≠ w := fun e => hv (by rw [e]; exact List.mem_cons_self)
        have hvl : v ∉ l := fun h => hv (List.mem_cons_of_mem _ h)
        have hc' : ¬ ∀ v, v ∉ l → u v = y v := fun h => hxy (by
          rw [hxu v hvw]; exact h v hvl)
        rw [ite_eq_right hc', mul_zero, mul_zero]
    · intro q _ hq
      simp only [phaseD, diagonal_apply_ne _ (Ne.symm hq), zero_mul]
    · simp
  · intro q _ hq
    rw [onWire_apply]
    split_ifs with h1
    · -- `q` agrees with `x` off `w`, so it differs from `y` at `w`
      have hqw : q w ≠ y w := by
        intro e
        apply hq
        funext v
        by_cases hv : v = w
        · subst hv; rw [e, huw]
        · rw [← h1 v hv, hu, Function.update_of_ne hv]
      rw [Matrix.mul_apply, Finset.sum_eq_single q]
      · simp only [fourL, Matrix.of_apply]
        rw [ite_eq_right (fun h => hqw (h w hw)), mul_zero, mul_zero]
      · intro r _ hr
        simp only [phaseD, diagonal_apply_ne _ (Ne.symm hr), zero_mul]
      · simp
    · rw [zero_mul]
  · simp

theorem diagonal_mem_unitaryGroup_of {S : Type*} [Fintype S] [DecidableEq S] {d : S → ℂ}
    (h : ∀ x, star (d x) * d x = 1) : diagonal d ∈ unitaryGroup S ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  funext x
  exact h x

theorem norm_diagonal_le_one_of {S : Type*} [Fintype S] [DecidableEq S] {d : S → ℂ}
    (h : ∀ x, star (d x) * d x = 1) : ‖(diagonal d : Matrix S S ℂ)‖ ≤ 1 :=
  norm_le_one_of_mem_unitaryGroup (diagonal_mem_unitaryGroup_of h)

theorem phaseD_mem_unitaryGroup (w : W) (l : List W) (m : ℕ) :
    phaseD w l m ∈ unitaryGroup (St W) ℂ :=
  diagonal_mem_unitaryGroup_of fun _ => star_ephase_mul _ _

theorem fourL_mem_unitaryGroup : ∀ {l : List W}, l.Nodup → fourL l ∈ unitaryGroup (St W) ℂ
  | [], _ => by rw [fourL_nil]; exact Submonoid.one_mem _
  | w :: l, hl => by
    rw [fourL_cons (List.nodup_cons.1 hl).1]
    exact Submonoid.mul_mem _ (onWire_mem_unitaryGroup matH_mem_unitaryGroup)
      (Submonoid.mul_mem _ (phaseD_mem_unitaryGroup w l _)
        (fourL_mem_unitaryGroup (List.nodup_cons.1 hl).2))

/-! ### Controlled phases -/

/-- **The controlled phase** `e^{iθ}` when wires `c` and `t` are one. -/
noncomputable def cpMat (c t : W) (θ : ℝ) : Matrix (St W) (St W) ℂ :=
  diagonal fun x => Complex.exp (((θ * (x c).val * (x t).val : ℝ) : ℂ) * Complex.I)

theorem star_exp_ofReal_mul_I (r : ℝ) :
    star (Complex.exp ((r : ℂ) * Complex.I)) * Complex.exp ((r : ℂ) * Complex.I) = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]
  simp

theorem norm_cpMat_le (c t : W) (θ : ℝ) : ‖cpMat c t θ‖ ≤ 1 :=
  norm_diagonal_le_one_of fun _ => star_exp_ofReal_mul_I _

/-- The angle of the controlled phase with the `j`-th wire below the top, at denominator `2^m`. -/
noncomputable def cpAngle (m j : ℕ) : ℝ := 2 * Real.pi * 2 ^ j / 2 ^ m

theorem ephase_eq_cp (m j : ℕ) (a b : ZMod 2) :
    ephase m (2 ^ j * a.val * b.val) =
      Complex.exp (((cpAngle m j * b.val * a.val : ℝ) : ℂ) * Complex.I) := by
  rw [ephase, cpAngle]
  congr 1
  push_cast; ring

theorem phaseD_cons (w v : W) (l : List W) (m : ℕ) :
    phaseD w (v :: l) m = phaseD w l m * cpMat w v (cpAngle m l.length) := by
  rw [phaseD, phaseD, cpMat, diagonal_mul_diagonal]
  congr 1
  funext x
  rw [numH, add_mul, ephase_add, mul_comm (ephase m (numH l x * _)), ← ephase_eq_cp]

theorem phaseD_nil (w : W) (m : ℕ) : phaseD w [] m = 1 := by
  rw [phaseD, ← diagonal_one]
  congr 1
  funext x
  simp [numH, ephase]

/-! ### The ancilla -/

/-- **The states of `W` with a clean ancilla.** -/
def ancEnc (W : Type*) : Enc (St W) (W ⊕ Unit) where
  enc x := (sumSt W Unit).symm (x, 0)
  dec z := fun w => z (Sum.inl w)
  dec_enc _ := rfl

theorem mat_map_inl_mul_pairEmb {B : Type*} [Fintype B] [DecidableEq B] (e : EG W) (z : St B) :
    (e.map (Sum.inl : W → W ⊕ B)).mat * basisEmb (fun x => (sumSt W B).symm (x, z)) =
      basisEmb (fun x => (sumSt W B).symm (x, z)) * e.mat := by
  rw [EG.mat_map_inl, submatrix_equiv_mul_basisEmb, kron_one_mul_basisEmb_pair,
    Matrix.submatrix_mul _ _ _ (id : St W → St W) _ Function.bijective_id, submatrix_id_id,
    basisEmb_submatrix_equiv]

/-- **An exact gate** on the data wires. -/
theorem impl_map_inl (e : EG W) : Impl (ancEnc W) (e.map Sum.inl).mat e.mat 0 :=
  Impl.of_eq (mat_map_inl_mul_pairEmb e 0)

theorem ctrlW_rz_eq {c i : W} (h : c ≠ i) (β : ℝ) :
    ctrlW i (fun r => if r ⟨c, h⟩ = 0 then 1 else rz β) =
      diagonal fun x => if x c = 0 then 1 else rz β (x i) (x i) := by
  rw [diagonal_eq_ctrlW i]
  congr 1
  funext r
  have hc : ∀ b : ZMod 2, (split i).symm (r, b) c = r ⟨c, h⟩ := fun b => split_symm_apply_ne h r b
  simp only [hc, split_symm_apply_self]
  split_ifs with h1
  · exact diagonal_one.symm
  · rw [rz]
    congr 1
    funext b
    rw [diagonal_apply_eq]

theorem norm_ctrlW_rz_le {c i : W} (h : c ≠ i) (β : ℝ) :
    ‖ctrlW i (fun r => if r ⟨c, h⟩ = 0 then 1 else rz β)‖ ≤ 1 := by
  refine norm_ctrlW_le zero_le_one fun r => ?_
  split_ifs
  · exact norm_le_one_of_mem_unitaryGroup (Submonoid.one_mem _)
  · exact norm_le_one_of_mem_unitaryGroup (rz_mem_unitaryGroup β)

/-- **A controlled phase from two controlled twirls**: `R_z(θ)` on `t` and `R_z(-θ)` on the
ancilla, both controlled by `c`. -/
noncomputable def cpC (wd : ℝ → List OG) (c t : W) (θ : ℝ) : ECirc (W ⊕ Unit) :=
  ctwW (Sum.inl c) (Sum.inl t) (wd (θ / 2)) ++ ctwW (Sum.inl c) (Sum.inr ()) (wd (-θ / 2))

theorem length_cpC (wd : ℝ → List OG) (c t : W) (θ : ℝ) :
    (cpC wd c t θ).length = 2 * (wd (θ / 2)).length + 2 * (wd (-θ / 2)).length + 4 := by
  simp only [cpC, List.length_append, length_ctwW]; omega

/-- Words for every angle within `η` of `R_z` up to a phase. -/
def WordsOK (wd : ℝ → List OG) (η : ℝ) : Prop :=
  ∀ β, ∃ γ : ℝ, ‖owEval (wd β) - Complex.exp ((γ : ℂ) * Complex.I) • rz β‖ ≤ η

/-- **Words from rotation synthesis**: for every tolerance `0 < η ≤ 1` a word for every angle,
within `η` of `R_z` up to a phase and of length at most `⌈c (log₂(1/η) + 1)^e⌉`. -/
theorem RzSynth.words (h : RzSynth) : ∃ (c : ℝ) (e : ℕ), ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∃ wd : ℝ → List OG, WordsOK wd η ∧
      ∀ β, (wd β).length ≤ ⌈c * (Real.logb 2 (1 / η) + 1) ^ e⌉₊ := by
  obtain ⟨c, e, hce⟩ := h
  refine ⟨c, e, fun η h0 h1 => ?_⟩
  choose V γ hV using fun β => hce β η h0 h1
  refine ⟨V, fun β => ⟨γ β, (hV β).2⟩, fun β => ?_⟩
  have h2 := (hV β).1
  have h3 := Nat.le_ceil (c * (Real.logb 2 (1 / η) + 1) ^ e)
  exact_mod_cast h2.trans h3

/-- **The controlled phase on the clean ancilla**, to error `4η`. -/
theorem cpC_impl {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {c t : W} (hct : c ≠ t)
    (θ : ℝ) : Impl (ancEnc W) (cpC wd c t θ).eval (cpMat c t θ) (4 * η) := by
  have h1 : (Sum.inl c : W ⊕ Unit) ≠ Sum.inl t := fun e => hct (Sum.inl_injective e)
  have h2 : (Sum.inl c : W ⊕ Unit) ≠ Sum.inr () := Sum.inl_ne_inr
  obtain ⟨γ₁, hV₁⟩ := hwd (θ / 2)
  obtain ⟨γ₂, hV₂⟩ := hwd (-θ / 2)
  have e₁ := ctwW_err h1 hV₁
  have e₂ := ctwW_err h2 hV₂
  set B₁ := ctrlW (Sum.inl t) (fun r => if r ⟨Sum.inl c, h1⟩ = 0 then 1 else rz (2 * (θ / 2)))
    with hB₁
  set B₂ := ctrlW (Sum.inr ()) (fun r => if r ⟨Sum.inl c, h2⟩ = 0 then 1 else rz (2 * (-θ / 2)))
    with hB₂
  refine Impl.of_near (M₀ := B₂ * B₁) ?_ ?_
  · rw [cpC, ECirc.eval_append]
    have e : (ctwW (Sum.inl c) (Sum.inr ()) (wd (-θ / 2))).eval *
        (ctwW (Sum.inl c) (Sum.inl t) (wd (θ / 2))).eval - B₂ * B₁ =
        (ctwW (Sum.inl c) (Sum.inr ()) (wd (-θ / 2))).eval *
          ((ctwW (Sum.inl c) (Sum.inl t) (wd (θ / 2))).eval - B₁) +
        ((ctwW (Sum.inl c) (Sum.inr ()) (wd (-θ / 2))).eval - B₂) * B₁ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_unitary_mul (ECirc.eval_mem_unitaryGroup _)]
    have hB₁ : ‖B₁‖ ≤ 1 := norm_ctrlW_rz_le h1 _
    have : ‖((ctwW (Sum.inl c) (Sum.inr ()) (wd (-θ / 2))).eval - B₂) * B₁‖ ≤ 2 * η :=
      (norm_mul_le' _ _).trans ((mul_le_mul e₂ hB₁ (norm_nonneg _) (by
        have := (norm_nonneg _).trans e₂; linarith)).trans (le_of_eq (mul_one _)))
    linarith
  · rw [hB₁, hB₂, ctrlW_rz_eq h1, ctrlW_rz_eq h2, diagonal_mul_diagonal, Enc.emb,
      diagonal_mul_basisEmb, cpMat]
    congr 2
    funext x
    show (if x c = 0 then 1 else rz (2 * (-θ / 2)) 0 0) *
        (if x c = 0 then 1 else rz (2 * (θ / 2)) (x t) (x t)) = _
    rcases zmod2_cases (x c) with hc | hc
    · rw [ite_eq_left hc, ite_eq_left hc, one_mul, hc]
      simp
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rw [hc, ite_eq_right h10, ite_eq_right h10, rz_apply_diag, rz_apply_diag, ← Complex.exp_add]
      congr 1
      have hv1 : (ZMod.val (1 : ZMod 2)) = 1 := rfl
      rcases zmod2_cases (x t) with ht | ht
      · rw [ht]
        simp only [zero_ne_one, ite_false]
        simp only [ZMod.val_zero, Nat.cast_zero, mul_zero]
        push_cast; ring
      · rw [ht, hv1]
        simp only [ite_true, zero_ne_one, ite_false]
        push_cast; ring

/-! ### The circuit -/

/-- The controlled phases between `w` and the wires `l`, at denominator `2^m`. -/
noncomputable def cpsC (wd : ℝ → List OG) (w : W) : List W → ℕ → ECirc (W ⊕ Unit)
  | [], _ => []
  | v :: l, m => cpC wd w v (cpAngle m l.length) ++ cpsC wd w l m

theorem cpsC_impl {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) (w : W) (m : ℕ) :
    ∀ l : List W, w ∉ l →
      Impl (ancEnc W) (cpsC wd w l m).eval (phaseD w l m) (4 * η * l.length)
  | [], _ => by
    rw [cpsC, phaseD_nil, List.length_nil, Nat.cast_zero, mul_zero]
    exact Impl.one
  | v :: l, hw => by
    have hwv : w ≠ v := fun e => hw (e ▸ List.mem_cons_self)
    have hwl : w ∉ l := fun h => hw (List.mem_cons_of_mem _ h)
    rw [cpsC, ECirc.eval_append, phaseD_cons, List.length_cons, Nat.cast_succ]
    have := Impl.mul (cpC_impl hwd hwv (cpAngle m l.length)) (cpsC_impl hwd w m l hwl)
      (ECirc.eval_mem_unitaryGroup _) (norm_cpMat_le _ _ _)
    refine this.mono (le_of_eq ?_)
    ring

/-- **The circuit of the Fourier transform** (output bit-reversed): the transform on `l`, the
controlled phases from `w`, and `H` on `w`. -/
noncomputable def qftC (wd : ℝ → List OG) : List W → ECirc (W ⊕ Unit)
  | [] => []
  | w :: l => qftC wd l ++ cpsC wd w l (l.length + 1) ++ [EG.H (Sum.inl w)]

/-- The error of the Fourier circuit: `4η` per controlled phase. -/
noncomputable def qftErr (η : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => qftErr η k + 4 * η * k

theorem qftErr_le {η : ℝ} (hη : 0 ≤ η) : ∀ k : ℕ, qftErr η k ≤ 2 * η * (k : ℝ) ^ 2
  | 0 => by simp [qftErr]
  | k + 1 => by
    rw [qftErr]
    have := qftErr_le hη k
    push_cast
    nlinarith

/-- **The Fourier circuit implements the Fourier transform on the clean ancilla.** -/
theorem qftC_impl {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    ∀ l : List W, l.Nodup → Impl (ancEnc W) (qftC wd l).eval (fourL l) (qftErr η l.length)
  | [], _ => by
    rw [qftC, fourL_nil, List.length_nil, qftErr]
    exact Impl.one
  | w :: l, hl => by
    have hw := (List.nodup_cons.1 hl).1
    have hl' := (List.nodup_cons.1 hl).2
    rw [qftC, ECirc.eval_append, ECirc.eval_append, ECirc.eval_singleton, fourL_cons hw,
      List.length_cons, qftErr]
    have h1 := Impl.mul (qftC_impl hwd l hl') (cpsC_impl hwd w (l.length + 1) l hw)
      (ECirc.eval_mem_unitaryGroup _) (norm_le_one_of_mem_unitaryGroup (fourL_mem_unitaryGroup hl'))
    have h2 := Impl.mul h1 (impl_map_inl (EG.H w)) (EG.mat_mem_unitaryGroup _)
      (norm_le_one_of_mem_unitaryGroup (Submonoid.mul_mem _ (phaseD_mem_unitaryGroup w l _)
        (fourL_mem_unitaryGroup hl')))
    rw [add_zero] at h2
    exact h2

theorem length_cpsC_le {wd : ℝ → List OG} {L : ℕ} (hL : ∀ β, (wd β).length ≤ L) (w : W)
    (m : ℕ) : ∀ l : List W, (cpsC wd w l m).length ≤ l.length * (4 * L + 4)
  | [] => by simp [cpsC]
  | v :: l => by
    rw [cpsC, List.length_append, length_cpC, List.length_cons]
    have := length_cpsC_le hL w m l
    have h1 := hL (cpAngle m l.length / 2)
    have h2 := hL (-cpAngle m l.length / 2)
    nlinarith

/-- **The gate count**: at most `k² (2L + 2) + k` gates for words of length at most `L`. -/
theorem length_qftC_le {wd : ℝ → List OG} {L : ℕ} (hL : ∀ β, (wd β).length ≤ L) :
    ∀ l : List W, (qftC wd l).length ≤ l.length * l.length * (2 * L + 2) + l.length
  | [] => by simp [qftC]
  | w :: l => by
    simp only [qftC, List.length_append, List.length_cons, List.length_nil]
    have h1 := length_qftC_le hL l
    have h2 := length_cpsC_le hL w (l.length + 1) l
    nlinarith

/-! ### Relabelled reversible circuits -/

/-- Relabel the wires of a reversible gate. -/
def RG.map {V : Type*} (f : V → W) : RG V → RG W
  | .X i => .X (f i)
  | .CNOT c t => .CNOT (f c) (f t)
  | .CCX a b t => .CCX (f a) (f b) (f t)

/-- Relabel the wires of a reversible circuit. -/
def RCirc.relabel {V : Type*} (f : V → W) (c : RCirc V) : RCirc W := List.map (RG.map f) c

theorem RG.perm_map_inl {B : Type*} [DecidableEq B] [Fintype B] (g : RG W) (x : St W)
    (z : St B) : (g.map (Sum.inl : W → W ⊕ B)).perm (Sum.elim x z) = Sum.elim (g.perm x) z := by
  have hi : ∀ {a b : W}, a ≠ b → (Sum.inl a : W ⊕ B) ≠ Sum.inl b :=
    fun h e => h (Sum.inl_injective e)
  cases g with
  | X i => rw [RG.map, RG.perm_X, RG.perm_X, Sum.elim_inl, Sum.update_elim_inl]
  | CNOT c t =>
    by_cases h : c = t
    · subst h; simp [RG.map, RG.perm, cnotPerm]
    · rw [RG.map, RG.perm_CNOT (hi h), RG.perm_CNOT h, Sum.elim_inl, Sum.elim_inl,
        Sum.update_elim_inl]
  | CCX a b t =>
    by_cases h : a ≠ t ∧ b ≠ t ∧ a ≠ b
    · rw [RG.map, RG.perm_CCX (hi h.2.2) (hi h.1) (hi h.2.1), RG.perm_CCX h.2.2 h.1 h.2.1,
        Sum.elim_inl, Sum.elim_inl, Sum.elim_inl, Sum.update_elim_inl]
    · have h' : ¬ ((Sum.inl a : W ⊕ B) ≠ Sum.inl t ∧ (Sum.inl b : W ⊕ B) ≠ Sum.inl t ∧
          (Sum.inl a : W ⊕ B) ≠ Sum.inl b) := by
        rintro ⟨h1, h2, h3⟩
        exact h ⟨fun e => h1 (by rw [e]), fun e => h2 (by rw [e]), fun e => h3 (by rw [e])⟩
      simp only [RG.map, RG.perm, ccxPerm, dite_eq_right h, dite_eq_right h', Equiv.Perm.one_apply]

/-- **A reversible circuit on the left wires** acts on the left part of the state. -/
theorem RCirc.perm_relabel_inl {B : Type*} [DecidableEq B] [Fintype B] (c : RCirc W) (x : St W)
    (z : St B) : (RCirc.relabel Sum.inl c).perm (Sum.elim x z) = Sum.elim (c.perm x) z := by
  induction c generalizing x with
  | nil => rfl
  | cons g c ih =>
    simp only [RCirc.relabel, List.map_cons, RCirc.perm_cons, Equiv.Perm.mul_apply] at ih ⊢
    rw [RG.perm_map_inl, ih]

@[simp] theorem RCirc.length_relabel {V : Type*} (f : V → W) (c : RCirc V) :
    (RCirc.relabel f c).length = c.length := List.length_map _

/-! ### The bit reversal -/

theorem numL_append (x : St W) : ∀ l₁ l₂ : List W,
    numL (l₁ ++ l₂) x = numL l₁ x + 2 ^ l₁.length * numL l₂ x
  | [], l₂ => by simp [numL]
  | w :: l₁, l₂ => by
    rw [List.cons_append, numL, numL, numL_append x l₁ l₂, List.length_cons, pow_succ]; ring

theorem numL_singleton (w : W) (x : St W) : numL [w] x = (x w).val := by simp [numL]

theorem numH_eq_numL_reverse (x : St W) : ∀ l : List W, numH l x = numL l.reverse x
  | [] => rfl
  | w :: l => by
    rw [numH, List.reverse_cons, numL_append, numL_singleton, List.length_reverse,
      numH_eq_numL_reverse x l]; ring

/-- **The cyclic shift**: the bit of `w` moves to the last wire of `l`, the others one place
down (one exchange per wire of `l`). -/
def shRC (w : W) : List W → RCirc W
  | [] => []
  | v :: l => swapRC w v ++ shRC v l

theorem length_shRC (w : W) : ∀ l : List W, (shRC w l).length = 3 * l.length
  | [] => rfl
  | v :: l => by
    rw [shRC, List.length_append, length_shRC v l, List.length_cons]
    simp only [swapRC, List.length_cons, List.length_nil]; omega

theorem shRC_spec : ∀ (l : List W) (w : W), (w :: l).Nodup → ∀ x : St W,
    numL (w :: l) (RCirc.perm (shRC w l) x) = numL (l ++ [w]) x ∧
      ∀ v, v ∉ w :: l → RCirc.perm (shRC w l) x v = x v
  | [], w, _, x => ⟨by simp [shRC, numL], fun _ _ => rfl⟩
  | v :: l, w, hl, x => by
    have hwv : w ≠ v := fun e => (List.nodup_cons.1 hl).1 (by rw [e]; exact List.mem_cons_self)
    have hwl : w ∉ l := fun h => (List.nodup_cons.1 hl).1 (List.mem_cons_of_mem _ h)
    have hl' : (v :: l).Nodup := (List.nodup_cons.1 hl).2
    have hvl : v ∉ l := (List.nodup_cons.1 hl').1
    obtain ⟨s1, s2, s3⟩ := perm_swapRC hwv x
    obtain ⟨F, hF⟩ : ∃ F, RCirc.perm (swapRC w v) = F := ⟨_, rfl⟩
    rw [hF] at s1 s2 s3
    have hP : RCirc.perm (shRC w (v :: l)) x = RCirc.perm (shRC v l) (F x) := by
      rw [shRC, RCirc.perm_append, Equiv.Perm.mul_apply, hF]
    obtain ⟨i1, i2⟩ := shRC_spec l v hl' (F x)
    have hyl : ∀ u ∈ l, F x u = x u := fun u hu =>
      s3 u (fun e => hwl (e ▸ hu)) (fun e => hvl (e ▸ hu))
    refine ⟨?_, fun u hu => ?_⟩
    · rw [hP, numL, i1, i2 w (by simp [hwv, hwl]), s1, numL_append, numL_singleton, s2,
        numL_congr hyl, List.cons_append, numL, numL_append, numL_singleton]
    · have hu1 : u ≠ w := fun e => hu (by rw [e]; exact List.mem_cons_self)
      have hu2 : u ∉ v :: l := fun h => hu (List.mem_cons_of_mem _ h)
      have hu3 : u ≠ v := fun e => hu2 (by rw [e]; exact List.mem_cons_self)
      rw [hP, i2 u hu2, s3 u hu1 hu3]

/-- **The bit reversal of the wires `l`.** -/
def revRC : List W → RCirc W
  | [] => []
  | w :: l => revRC l ++ shRC w l

theorem length_revRC_le : ∀ l : List W, (revRC l).length ≤ 3 * l.length * l.length
  | [] => le_rfl
  | w :: l => by
    rw [revRC, List.length_append, length_shRC, List.length_cons]
    have := length_revRC_le l
    nlinarith

/-- The bit reversal reads the number high bit first. -/
theorem revRC_spec : ∀ (l : List W), l.Nodup → ∀ x : St W,
    numL l (RCirc.perm (revRC l) x) = numH l x ∧ ∀ v, v ∉ l → RCirc.perm (revRC l) x v = x v
  | [], _, x => ⟨rfl, fun _ _ => rfl⟩
  | w :: l, hl, x => by
    have hw : w ∉ l := (List.nodup_cons.1 hl).1
    obtain ⟨r1, r2⟩ := revRC_spec l (List.nodup_cons.1 hl).2 x
    obtain ⟨t1, t2⟩ := shRC_spec l w hl (RCirc.perm (revRC l) x)
    have hP : RCirc.perm (revRC (w :: l)) x =
        RCirc.perm (shRC w l) (RCirc.perm (revRC l) x) := by
      rw [revRC, RCirc.perm_append, Equiv.Perm.mul_apply]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [hP, t1, numL_append, numL_singleton, r1, r2 w hw, numH]; ring
    · rw [hP, t2 v hv, r2 v (fun h => hv (List.mem_cons_of_mem _ h))]

/-! ### The Fourier transform with the output in order -/

/-- **The Fourier transform on the wires `l`**: identity off `l`, and the entry
`2^{-k/2} e^{2πi a b / 2^k}` with `a`, `b` the numbers of the output and the input, both read with
the first wire as the lowest bit. -/
noncomputable def fourS (l : List W) : Matrix (St W) (St W) ℂ :=
  Matrix.of fun x y => if ∀ w, w ∉ l → x w = y w then
    isq l.length * ephase l.length (numL l x * numL l y) else 0

theorem fourS_eq {l : List W} (hl : l.Nodup) :
    fourS l = permMat (RCirc.perm (revRC l)) * fourL l := by
  ext x y
  rw [permMat_mul_apply]
  obtain ⟨z, rfl⟩ : ∃ z, RCirc.perm (revRC l) z = x := ⟨_, Equiv.apply_symm_apply _ x⟩
  rw [show (RCirc.perm (revRC l))⁻¹ (RCirc.perm (revRC l) z) = z from
    (RCirc.perm (revRC l)).symm_apply_apply z]
  obtain ⟨r1, r2⟩ := revRC_spec l hl z
  simp only [fourS, fourL, Matrix.of_apply, r1]
  have hc : (∀ w, w ∉ l → RCirc.perm (revRC l) z w = y w) ↔ ∀ w, w ∉ l → z w = y w := by
    constructor
    · intro h w hw; rw [← r2 w hw]; exact h w hw
    · intro h w hw; rw [r2 w hw]; exact h w hw
  simp only [hc]

/-- **The Fourier circuit with the output in order**: the bit-reversed transform, then the bit
reversal. -/
noncomputable def qftS (wd : ℝ → List OG) (l : List W) : ECirc (W ⊕ Unit) :=
  qftC wd l ++ RCirc.lower (RCirc.relabel (Sum.inl : W → W ⊕ Unit) (revRC l))

/-- **The Fourier circuit implements the Fourier transform on the clean ancilla**, to error
`qftErr η k ≤ 2 η k²`. -/
theorem qftS_impl {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {l : List W} (hl : l.Nodup) :
    Impl (ancEnc W) (qftS wd l).eval (fourS l) (qftErr η l.length) := by
  rw [qftS, ECirc.eval_append, RCirc.eval_lower, fourS_eq hl]
  have hp : Impl (ancEnc W)
      (permMat (RCirc.perm (RCirc.relabel (Sum.inl : W → W ⊕ Unit) (revRC l))))
      (permMat (RCirc.perm (revRC l))) 0 :=
    Impl.of_perm fun y => RCirc.perm_relabel_inl (revRC l) y (0 : St Unit)
  have h := Impl.mul (qftC_impl hwd l hl) hp (permMat_mem_unitaryGroup _)
    (norm_le_one_of_mem_unitaryGroup (fourL_mem_unitaryGroup hl))
  rwa [add_zero] at h

theorem length_qftS_le {wd : ℝ → List OG} {L : ℕ} (hL : ∀ β, (wd β).length ≤ L) (l : List W) :
    (qftS wd l).length ≤ l.length * l.length * (2 * L + 59) + l.length := by
  rw [qftS, List.length_append]
  have h1 := length_qftC_le hL l
  have h2 := RCirc.length_lower_le (RCirc.relabel (Sum.inl : W → W ⊕ Unit) (revRC l))
  rw [RCirc.length_relabel] at h2
  have h3 := length_revRC_le l
  nlinarith

end Elem

end LinearQuerySynthesis
