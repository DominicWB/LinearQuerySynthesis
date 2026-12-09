/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.GateDense

/-!
# Lemma D.1 with the elementary preparation that reads the stored width and flag angle

The matrix-level preparation of Lemma D.1 (`prepCirc`, `stdPrep`, `stdPrepX`) uses, for every length
`d`, a fixed unitary `U_d` completing the column `|u_d⟩` (`uFam`, from `exists_unitary_col`). The
manuscript (proof of `lem:interval`, finite gate model) builds `U_d` from explicit operations on
binary registers, reading the interval width `h = ⌈log₂ d⌉` and the stored flag angle from the
record of the first lookup:

* `A_d`: Hadamards on the low `h` qubits of the offset register, then, on the offsets `v < d`, a
  rotation of a flag qubit by the stored angle;
* `U_d = (flag flip)(-A_d S₀ A_d† S_Π A_d)`: one round of amplitude amplification.

This file formalizes that construction, its error, and the two-query preparation that uses it.

**The gates.**
* `hadAt q h`: `H^{⊗h}` on the low `h` qubits of `Fin (2^q)` (the Hadamard transform `hadamard h` of
  the word register through `w ↦ (⌊w/2^h⌋, w mod 2^h)`, `offEquiv`); unitary; `hadAt_ket_zero`:
  `|0⟩ ↦` the uniform state on `w < 2^h`.
* `ryM α`: the flag rotation `R_y(α)`; `ryM_add`, and `ryM_binary`: the rotation by a stored residue
  `2π m/2^b` is the product of the rotations by the fixed angles `2π 2^i/2^b`, each controlled by
  one bit of `m`. `crot Q d α`: the rotation on the offsets `v < d`.
* `adGate q h d α = crot d α (hadAt q h ⊗ 1)`; **`adGate_ket`**: with `h = h_d` and the exact flag
  angle `θ_d`, `A_d|0⟩` is the attenuated preparation `adOut` (success amplitude `1/2`).
* `gateU q h d α = intervalU (adGate q h d α)`; **`gateU_clean`**: `U_d|0, 0⟩ = |u_d⟩|0⟩` at the
  exact angle.

**The error of the stored angle.** `norm_ryM_sub`: `‖R_y(α) - R_y(β)‖ ≤ |α - β|/2`;
`norm_oaaRound_sub`: one amplification round is `3`-Lipschitz in the preparation (three
occurrences); **`norm_gateU_sub`**: `‖U_d(α) - U_d(β)‖ ≤ (3/2)|α - β|`; **`gateU_res`**: with the
stored residue `flagRes b d` (within `(π + 1/8)2^{-b}` of `θ_d`, `flagRes_err`), `U_d|0, 0⟩` is within
`(3/2)(π + 1/8)2^{-b}` of `|u_d⟩|0⟩`.

**The two-query circuit** (`prepCircG`, registers `GReg`: the control part, the offset and a flag).
The same gates as `prepCirc`, except that `U†` is read from the whole record word.
**`prepCircG_approx`**: if the interval unitary of every nonempty label is within `ε` of `|u_{d_x}⟩|0⟩`
on `|0, 0⟩`, the circuit is within `ε` of `∑_x e^{2πik_x/B} √(d_x/Q) |x⟩` with every register clean;
the branches of different labels are orthogonal (`norm_sum_ketC_le`), so the errors add in square.

**Corollary D.2 with the elementary interval unitaries** (namespace `Dense`). `recU`: the interval
unitary read from a complete record word (width and residue from the gate fields, length from the
record). `circG` (two queries, `circG_queries`; unitary gates, `circG_isUnitary`) with the oracle
`oracleG` of the complete words; `prepG_rec`: within `(3/2)(π + 1/8)2^{-(e+6)}` of the prepared
records; **`prepG_err910`**: within `(9/10)·2^{-e}` of the target vector, with clean workspace (gate
fields and flag included), the discretisation taking `4/5` of the budget (`prep_err45`), so
`2^{-e}/10` is left for an elementary-gate approximation; `prepG_err`: within `2^{-e}`;
`card_regG`: one more qubit than `card_regX`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix

/-! ### Hadamards on the low qubits of the offset register -/

section Had

/-- The binary digits of `Fin (2^h)` as a word. -/
def bitsEquiv (h : ℕ) : Fin (2 ^ h) ≃ (Fin h → ZMod 2) := finFunctionFinEquiv.symm

theorem bitsEquiv_zero (h : ℕ) : bitsEquiv h 0 = 0 := by
  funext i
  have := finFunctionFinEquiv_symm_apply_val (m := 2) (n := h) 0 i
  simp only [Fin.val_zero, Nat.zero_div, Nat.zero_mod] at this
  exact Fin.ext this

/-- The split `w ↦ (⌊w/2^h⌋, binary digits of w mod 2^h)` of `Fin (2^q)`, `h ≤ q`. -/
def offEquiv (q h : ℕ) (hh : h ≤ q) : Fin (2 ^ q) ≃ Fin (2 ^ (q - h)) × (Fin h → ZMod 2) :=
  (finCongr (by rw [← pow_add, Nat.sub_add_cancel hh])).trans
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (bitsEquiv h)))

theorem offEquiv_fst (q h : ℕ) (hh : h ≤ q) (w : Fin (2 ^ q)) :
    ((offEquiv q h hh w).1 : ℕ) = w / 2 ^ h := by
  simp [offEquiv, finProdFinEquiv_symm_apply, Fin.coe_divNat]

theorem offEquiv_zero (q h : ℕ) (hh : h ≤ q) : offEquiv q h hh 0 = (0, 0) := by
  have h1 : ((offEquiv q h hh 0).1 : ℕ) = 0 := by rw [offEquiv_fst]; simp
  refine Prod.ext (Fin.ext h1) ?_
  simp only [offEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    finProdFinEquiv_symm_apply]
  have : (finCongr (by rw [← pow_add, Nat.sub_add_cancel hh]) (0 : Fin (2 ^ q)) :
      Fin (2 ^ (q - h) * 2 ^ h)).modNat = 0 := by
    ext; simp [Fin.coe_modNat]
  rw [this, bitsEquiv_zero]

/-- **Hadamards on the low `h` qubits** of the offset register `Fin (2^q)` (all `q` qubits for
`h > q`). -/
noncomputable def hadAt (q h : ℕ) : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ :=
  (ctrl fun _ : Fin (2 ^ (q - min h q)) => hadamard (min h q)).submatrix
    (offEquiv q (min h q) (min_le_right h q)) (offEquiv q (min h q) (min_le_right h q))

theorem hadAt_mem (q h : ℕ) : hadAt q h ∈ unitaryGroup _ ℂ :=
  WCirc.submatrix_equiv_mem_unitaryGroup
    (ctrl_mem_unitaryGroup fun _ => hadamard_mem_unitaryGroup _) _

/-- **The Hadamards on the low qubits map `|0⟩` to the uniform state on `w < 2^h`**
(`h ≤ q`; `min h q` in general). -/
theorem hadAt_ket_zero (q h : ℕ) :
    hadAt q h * ket (0 : Fin (2 ^ q)) = Matrix.of fun (w : Fin (2 ^ q)) (_ : Unit) =>
      if (w : ℕ) < 2 ^ min h q then ((Real.sqrt (2 ^ min h q) : ℝ) : ℂ)⁻¹ else 0 := by
  ext w u
  rw [hadAt, Matrix.mul_apply]
  simp only [ket, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, submatrix_apply, offEquiv_zero, ctrl_apply]
  have hf := offEquiv_fst q (min h q) (min_le_right h q) w
  by_cases hw : (w : ℕ) < 2 ^ min h q
  · have h0 : (offEquiv q (min h q) (min_le_right h q) w).1 = 0 :=
      Fin.ext (by rw [hf, Nat.div_eq_of_lt hw]; rfl)
    rw [ite_eq_left h0, ite_eq_left hw, hadamard, Matrix.of_apply, dot_zero_right', sgn_zero',
      mul_one]
  · have h0 : (offEquiv q (min h q) (min_le_right h q) w).1 ≠ 0 := by
      intro h0
      have := congrArg Fin.val h0
      rw [hf] at this
      simp only [Fin.val_zero] at this
      exact hw ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 this)
    rw [ite_eq_right h0, ite_eq_right hw]

end Had

/-! ### The flag rotation and the attenuated preparation `A_d` -/

section Flag

/-- The flag rotation `R_y(α)`: `|0⟩ ↦ cos(α/2)|0⟩ + sin(α/2)|1⟩` (`false` is `|0⟩`). -/
noncomputable def ryM (α : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun f f' => if f = f' then ((Real.cos (α / 2) : ℝ) : ℂ)
    else if f then ((Real.sin (α / 2) : ℝ) : ℂ) else -((Real.sin (α / 2) : ℝ) : ℂ)

theorem ryM_mem (α : ℝ) : ryM α ∈ unitaryGroup Bool ℂ := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.cos (α / 2) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sin (α / 2) := ⟨_, rfl⟩
  have h1 : (c : ℂ) * c + (s : ℂ) * s = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, hc, hs, ← sq, ← sq,
      Real.cos_sq_add_sin_sq]; simp
  have e : ryM α = Matrix.of fun f f' => if f = f' then (c : ℂ) else
      if f then (s : ℂ) else -(s : ℂ) := by
    rw [hc, hs]; rfl
  have sc : star (c : ℂ) = c := Complex.conj_ofReal c
  have ss : star (s : ℂ) = s := Complex.conj_ofReal s
  rw [e, mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, star_neg, sc, ss, ite_true, ite_false, Bool.false_eq_true,
      Bool.true_eq_false] <;>
    first | linear_combination h1 | ring

/-- The rotation of the flag on the offsets `v < d`. -/
noncomputable def crot (Q d : ℕ) (α : ℝ) : Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ :=
  ctrl fun v : Fin Q => if (v : ℕ) < d then ryM α else 1

theorem crot_mem (Q d : ℕ) (α : ℝ) : crot Q d α ∈ unitaryGroup _ ℂ :=
  ctrl_mem_unitaryGroup fun v => by
    split_ifs
    · exact ryM_mem α
    · exact Submonoid.one_mem _

theorem ryM_zero : ryM 0 = 1 := by
  ext i j; cases i <;> cases j <;> simp [ryM]

/-- Rotations about one axis compose by adding the angles. -/
theorem ryM_add (α β : ℝ) : ryM (α + β) = ryM α * ryM β := by
  have hc : Real.cos ((α + β) / 2) = Real.cos (α / 2) * Real.cos (β / 2) -
      Real.sin (α / 2) * Real.sin (β / 2) := by rw [add_div, Real.cos_add]
  have hs : Real.sin ((α + β) / 2) = Real.sin (α / 2) * Real.cos (β / 2) +
      Real.cos (α / 2) * Real.sin (β / 2) := by rw [add_div, Real.sin_add]
  ext i j
  cases i <;> cases j <;> simp only [ryM, Matrix.mul_apply, Fintype.sum_bool, Matrix.of_apply,
    ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, hc, hs] <;> push_cast <;> ring

theorem ryM_list_sum : ∀ l : List ℝ, ryM l.sum = (l.map ryM).prod
  | [] => by simp [ryM_zero]
  | a :: l => by rw [List.sum_cons, ryM_add, List.map_cons, List.prod_cons, ryM_list_sum l]

/-- **The rotation by a stored binary angle is a product of rotations by fixed angles, each
controlled by one bit of the residue**: `R_y(2π m/2^b) = ∏_i R_y(2π 2^i/2^b)^{m_i}` for the value
`m = ∑_i m_i 2^i` of a word (`bitsNat`). -/
theorem ryM_binary {K : ℕ} (b : ℕ) (w : Fin K → ZMod 2) :
    ryM (2 * Real.pi * (bitsNat w : ℝ) / 2 ^ b) =
      ((List.finRange K).map fun i => if w i = 1 then ryM (2 * Real.pi * 2 ^ (i : ℕ) / 2 ^ b)
        else 1).prod := by
  have e1 : 2 * Real.pi * (bitsNat w : ℝ) / 2 ^ b =
      ((List.finRange K).map fun i => 2 * Real.pi * (((w i).val : ℕ) * 2 ^ (i : ℕ) : ℝ) / 2 ^ b).sum := by
    rw [bitsNat_eq_sum, ← Fin.sum_univ_def]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
  rw [e1, ryM_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  have hw : w i = 0 ∨ w i = 1 := by
    generalize w i = z; revert z; decide
  rcases hw with h | h
  · rw [h, ite_eq_right (by decide)]
    simp [ryM_zero]
  · rw [h, ite_eq_left rfl]
    congr 1
    simp [ZMod.val_one]

/-- **The attenuated preparation `A_d`**: Hadamards on the low `h` qubits of the offset, then the
rotation of the flag by `α` on the offsets `v < d`. -/
noncomputable def adGate (q h d : ℕ) (α : ℝ) :
    Matrix (Fin (2 ^ q) × Bool) (Fin (2 ^ q) × Bool) ℂ :=
  crot (2 ^ q) d α * (hadAt q h ⊗ₖ (1 : Matrix Bool Bool ℂ))

theorem adGate_mem (q h d : ℕ) (α : ℝ) : adGate q h d α ∈ unitaryGroup _ ℂ :=
  Submonoid.mul_mem _ (crot_mem _ _ _) (kronecker_mem_unitary (hadAt_mem q h) (Submonoid.one_mem _))

theorem kron_one_mul_ket {X : Type*} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ) (a : X)
    (b : Bool) : (A ⊗ₖ (1 : Matrix Bool Bool ℂ)) * ket (a, b) =
      Matrix.of fun p (u : Unit) => (A * ket a) p.1 u * (if p.2 = b then 1 else 0) := by
  ext p u
  simp only [Matrix.mul_apply, kroneckerMap_apply, ket, Matrix.of_apply, Prod.mk.injEq,
    Fintype.sum_prod_type, one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_and]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq']

theorem ctrl_mul_of {X : Type*} [Fintype X] [DecidableEq X] (F : X → Matrix Bool Bool ℂ)
    (g : X → ℂ) (b : Bool) :
    ctrl F * (Matrix.of fun p (_ : Unit) => g p.1 * (if p.2 = b then 1 else 0)) =
      Matrix.of fun p (_ : Unit) => g p.1 * F p.1 p.2 b := by
  ext p u
  simp only [Matrix.mul_apply, ctrl_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp only [ite_true, Fintype.sum_bool]
    cases b <;> simp <;> ring
  · intro z _ hz; simp [Ne.symm hz]
  · simp

instance neZero_two_pow (q : ℕ) : NeZero (2 ^ q) := ⟨pow_ne_zero _ two_ne_zero⟩

/-- **`A_d|0⟩` at the exact flag angle**: with the interval width `h_d` and the angle `θ_d`, the
elementary `A_d` gives the attenuated preparation `adOut` (success amplitude `1/2` after the
uniform offsets, `flagOne_conjTranspose_mul_adOut`). -/
theorem adGate_ket {q d : ℕ} (hd : 1 ≤ d) (hdq : d ≤ 2 ^ q) :
    adGate q (flagH d) d (flagAngle d) * ket ((0 : Fin (2 ^ q)), false) = adOut (2 ^ q) d := by
  have hh : flagH d ≤ q := flagH_le hdq
  have hmin : min (flagH d) q = Nat.clog 2 d := by rw [min_eq_left hh, flagH_eq_clog]
  obtain ⟨hs, hc⟩ := flag_rotation_amplitudes hd
  rw [adGate, Matrix.mul_assoc, kron_one_mul_ket, hadAt_ket_zero, hmin, crot]
  have e : (Matrix.of fun (p : Fin (2 ^ q) × Bool) (u : Unit) =>
      (Matrix.of fun (w : Fin (2 ^ q)) (_ : Unit) => if (w : ℕ) < 2 ^ Nat.clog 2 d then
        ((Real.sqrt (2 ^ Nat.clog 2 d) : ℝ) : ℂ)⁻¹ else 0) p.1 u * (if p.2 = false then 1 else 0)) =
      Matrix.of fun p (_ : Unit) => (fun w : Fin (2 ^ q) => if (w : ℕ) < 2 ^ Nat.clog 2 d then
        ((Real.sqrt (2 ^ Nat.clog 2 d) : ℝ) : ℂ)⁻¹ else 0) p.1 * (if p.2 = false then 1 else 0) := by
    rfl
  rw [e, ctrl_mul_of (fun v : Fin (2 ^ q) => if (v : ℕ) < d then ryM (flagAngle d) else 1)
    (fun w : Fin (2 ^ q) => if (w : ℕ) < 2 ^ Nat.clog 2 d then
      ((Real.sqrt (2 ^ Nat.clog 2 d) : ℝ) : ℂ)⁻¹ else 0) false]
  ext ⟨w, f⟩ u
  simp only [Matrix.of_apply, adOut]
  by_cases hw : (w : ℕ) < 2 ^ Nat.clog 2 d
  · rw [ite_eq_left hw, ite_eq_left hw]
    congr 1
    by_cases hwd : (w : ℕ) < d
    · rw [ite_eq_left hwd, ite_eq_left hwd]
      cases f
      · simp [ryM, hc]
      · simp [ryM, hs]
    · rw [ite_eq_right hwd, ite_eq_right hwd]
      cases f <;> simp
  · rw [ite_eq_right hw, ite_eq_right hw, zero_mul]

end Flag

/-! ### The interval unitary built from `A_d` -/

section GateU

/-- **The interval unitary `U_d`** built from the elementary `A_d` that reads the width `h`, the
length `d` and the flag angle `α`: one round of amplitude amplification and a flag flip. -/
noncomputable def gateU (q h d : ℕ) (α : ℝ) : Matrix (Fin (2 ^ q) × Bool) (Fin (2 ^ q) × Bool) ℂ :=
  intervalU (adGate q h d α)

theorem gateU_mem (q h d : ℕ) (α : ℝ) : gateU q h d α ∈ unitaryGroup _ ℂ :=
  intervalU_mem_unitaryGroup (adGate_mem q h d α)

/-- **`U_d|0, 0⟩ = |u_d⟩|0⟩` at the exact flag angle**, for `1 ≤ d ≤ 2^q`. -/
theorem gateU_clean {q d : ℕ} (hd : 1 ≤ d) (hdq : d ≤ 2 ^ q) :
    gateU q (flagH d) d (flagAngle d) * ket ((0 : Fin (2 ^ q)), false) =
      ((Real.sqrt d : ℝ) : ℂ)⁻¹ • ∑ v : Fin d, ket (Fin.castLE hdq v, false) :=
  intervalU_clean hd hdq (adGate_mem _ _ _ _) (adGate_ket hd hdq)

end GateU

/-! ### The error of the stored flag angle -/

section Error

theorem sq_sub_cos_add_sq_sub_sin_le (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 ≤ (a - b) ^ 2 := by
  set y := (a - b) / 2 with hy
  have e1 : Real.cos (a - b) = Real.cos a * Real.cos b + Real.sin a * Real.sin b := Real.cos_sub a b
  have e2 : Real.cos (a - b) = 1 - 2 * Real.sin y ^ 2 := by
    rw [show a - b = 2 * y by rw [hy]; ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq y]
  have e3 := Real.sin_sq_add_cos_sq a
  have e4 := Real.sin_sq_add_cos_sq b
  have e5 : Real.sin y ^ 2 ≤ y ^ 2 := Real.sin_sq_le_sq
  have e6 : (a - b) ^ 2 = 4 * y ^ 2 := by rw [hy]; ring
  nlinarith

/-- **`‖R_y(α) - R_y(β)‖ ≤ |α - β|/2`.** -/
theorem norm_ryM_sub (α β : ℝ) : ‖ryM α - ryM β‖ ≤ |α - β| / 2 := by
  set c := Real.cos (α / 2) - Real.cos (β / 2) with hc
  set t := Real.sin (α / 2) - Real.sin (β / 2) with ht
  have hA : ryM α - ryM β = Matrix.of fun f f' => if f = f' then ((c : ℝ) : ℂ) else
      if f then ((t : ℝ) : ℂ) else -((t : ℝ) : ℂ) := by
    ext i j
    cases i <;> cases j <;> simp [ryM, hc, ht]
    ring
  have hct : c ^ 2 + t ^ 2 ≤ (|α - β| / 2) ^ 2 := by
    have := sq_sub_cos_add_sq_sub_sin_le (α / 2) (β / 2)
    rw [div_pow, sq_abs]
    calc c ^ 2 + t ^ 2 ≤ (α / 2 - β / 2) ^ 2 := this
      _ = (α - β) ^ 2 / 2 ^ 2 := by ring
  have sc : star ((c : ℝ) : ℂ) = c := Complex.conj_ofReal c
  have st : star ((t : ℝ) : ℂ) = t := Complex.conj_ofReal t
  rw [hA]
  refine norm_le_of_orthogonal_cols (fun j j' hjj' => ?_) (by positivity) (fun j => ?_)
  · cases j <;> cases j'
    · exact absurd rfl hjj'
    · simp only [Fintype.sum_bool, Matrix.of_apply, ite_true, ite_false, Bool.false_eq_true,
        Bool.true_eq_false, sc, st]
      ring
    · simp only [Fintype.sum_bool, Matrix.of_apply, ite_true, ite_false, Bool.false_eq_true,
        Bool.true_eq_false, star_neg, sc, st]
      ring
    · exact absurd rfl hjj'
  · have hn : ∀ x : ℝ, ‖((x : ℝ) : ℂ)‖ ^ 2 = x ^ 2 := fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    cases j <;> simp only [Fintype.sum_bool, Matrix.of_apply, ite_true, ite_false,
      Bool.false_eq_true, Bool.true_eq_false, norm_neg, hn] <;> linarith

/-- The rotation on the offsets `v < d` inherits the bound. -/
theorem norm_crot_sub (Q d : ℕ) (α β : ℝ) : ‖crot Q d α - crot Q d β‖ ≤ |α - β| / 2 := by
  rw [crot, crot, ← ctrl_sub]
  refine norm_ctrl_le (by positivity) fun v => ?_
  split_ifs
  · exact norm_ryM_sub α β
  · rw [sub_self, norm_zero]; positivity

theorem norm_adGate_sub (q h d : ℕ) (α β : ℝ) :
    ‖adGate q h d α - adGate q h d β‖ ≤ |α - β| / 2 := by
  rw [adGate, adGate, ← Matrix.sub_mul,
    norm_mul_unitary (kronecker_mem_unitary (hadAt_mem q h) (Submonoid.one_mem _))]
  exact norm_crot_sub _ _ _ _

/-- **One amplification round is `3`-Lipschitz in the preparation**: `A` occurs three times. -/
theorem norm_oaaRound_sub {X A B : Type*} [Fintype X] [Fintype A] [Fintype B] [DecidableEq X]
    [DecidableEq A] [DecidableEq B] {U U' : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ)
    (hU' : U' ∈ unitaryGroup X ℂ) {ι : Matrix X A ℂ} {υ : Matrix X B ℂ} (hι : ιᴴ * ι = 1)
    (hυ : υᴴ * υ = 1) : ‖oaaRound U ι υ - oaaRound U' ι υ‖ ≤ 3 * ‖U - U'‖ := by
  obtain ⟨R₀, hR₀d⟩ : ∃ R : Matrix X X ℂ, R = 1 - (2 : ℂ) • (ι * ιᴴ) := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁d⟩ : ∃ R : Matrix X X ℂ, R = 1 - (2 : ℂ) • (υ * υᴴ) := ⟨_, rfl⟩
  have hR₀ : R₀ ∈ unitaryGroup X ℂ := hR₀d ▸ reflection_mem_unitaryGroup hι
  have hR₁ : R₁ ∈ unitaryGroup X ℂ := hR₁d ▸ reflection_mem_unitaryGroup hυ
  have hUs : Uᴴ ∈ unitaryGroup X ℂ := by rw [← star_eq_conjTranspose]; exact Unitary.star_mem hU
  have hUs' : U'ᴴ ∈ unitaryGroup X ℂ := by rw [← star_eq_conjTranspose]; exact Unitary.star_mem hU'
  have hO : ∀ V : Matrix X X ℂ, oaaRound V ι υ = -(V * R₀ * Vᴴ * R₁ * V) := fun V => by
    rw [oaaRound, hR₀d, hR₁d]
  have e : oaaRound U ι υ - oaaRound U' ι υ =
      -((U - U') * (R₀ * Uᴴ * R₁ * U) + U' * R₀ * (U - U')ᴴ * (R₁ * U) +
        U' * R₀ * U'ᴴ * R₁ * (U - U')) := by
    rw [hO, hO, conjTranspose_sub]
    noncomm_ring
  have m1 : R₀ * Uᴴ * R₁ * U ∈ unitaryGroup X ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ hR₀ hUs) hR₁) hU
  have m2 : U' * R₀ ∈ unitaryGroup X ℂ := Submonoid.mul_mem _ hU' hR₀
  have m3 : R₁ * U ∈ unitaryGroup X ℂ := Submonoid.mul_mem _ hR₁ hU
  have m4 : U' * R₀ * U'ᴴ * R₁ ∈ unitaryGroup X ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ hU' hR₀) hUs') hR₁
  rw [e, norm_neg]
  refine (norm_add₃_le).trans (le_of_eq ?_)
  rw [norm_mul_unitary m1, norm_mul_unitary m3, norm_unitary_mul m2, norm_conjTranspose',
    norm_unitary_mul m4]
  ring

theorem norm_intervalU_sub {Q : ℕ} [NeZero Q] {A A' : Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ}
    (hA : A ∈ unitaryGroup _ ℂ) (hA' : A' ∈ unitaryGroup _ ℂ) :
    ‖intervalU A - intervalU A'‖ ≤ 3 * ‖A - A'‖ := by
  rw [intervalU, intervalU, ← Matrix.mul_sub, norm_unitary_mul (permMat_mem_unitaryGroup _)]
  exact norm_oaaRound_sub hA hA' (ket_isometry _) flagOne_isometry

/-- **The interval unitary is `3/2`-Lipschitz in the stored flag angle**: the three occurrences of
`A_d` in `U_d` each contribute `‖R_y(α) - R_y(β)‖ ≤ |α - β|/2`. -/
theorem norm_gateU_sub (q h d : ℕ) (α β : ℝ) :
    ‖gateU q h d α - gateU q h d β‖ ≤ 3 / 2 * |α - β| := by
  refine (norm_intervalU_sub (adGate_mem q h d α) (adGate_mem q h d β)).trans ?_
  have := norm_adGate_sub q h d α β
  linarith

/-- **`U_d` with the stored flag residue**: for `1 ≤ d ≤ 2^q` and `b ≥ 2`, the interval unitary
reading the width `h_d` and the residue `m_d` (`flagRes`) maps `|0, 0⟩` to within
`(3/2)(π + 1/8) 2^{-b}` of `|u_d⟩|0⟩`. -/
theorem gateU_res {q d b : ℕ} (hd : 1 ≤ d) (hdq : d ≤ 2 ^ q) (hb : 2 ≤ b) :
    ‖gateU q (flagH d) d (2 * Real.pi * (flagRes b d : ℝ) / 2 ^ b) *
        ket ((0 : Fin (2 ^ q)), false) -
      ((Real.sqrt d : ℝ) : ℂ)⁻¹ • ∑ v : Fin d, ket (Fin.castLE hdq v, false)‖ ≤
      3 / 2 * ((Real.pi + 1 / 8) / 2 ^ b) := by
  rw [← gateU_clean hd hdq, ← Matrix.sub_mul]
  refine (norm_mul_le_of_norm_le_one_right (norm_gateU_sub _ _ _ _ _)
    (norm_le_one_of_isometry (ket_isometry _))).trans ?_
  have := flagRes_err hb hd
  nlinarith

end Error

/-! ### Lemma D.1 with a flag qubit and an approximate `U_d` -/

section Circuit

variable {T : Type*} {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {K₁ K₂ Q : ℕ}

/-- The registers of the gate-level preparation: the control part, the offset and its flag. -/
abbrev GReg (Tg : Type*) (K₁ K₂ Q : ℕ) := PCtl Tg K₁ K₂ × (Fin Q × Bool)

/-- The clean scratch with logical target `t`, the flag included. -/
def gClean [NeZero Q] (t : Tg) : GReg Tg K₁ K₂ Q := ((t, (0, (0, 0))), (0, false))

omit [Fintype Tg] [DecidableEq Tg] in
theorem gClean_injective [NeZero Q] :
    Function.Injective (gClean (Tg := Tg) (K₁ := K₁) (K₂ := K₂) (Q := Q)) := by
  intro t t' h; simpa [gClean] using h

/-- The first lookup's target: the label and record words. -/
def lensLRg : BitLens (GReg Tg K₁ K₂ Q) (K₁ + K₂) where
  get z := Fin.append z.1.2.1 z.1.2.2.1
  set z w := ((z.1.1, (splitL w, (splitR w, z.1.2.2.2))), z.2)
  get_set z w := by simp
  set_get z := by simp
  set_set z v w := by simp

/-- The second lookup's target: the padding and record words. -/
def lensPRg : BitLens (GReg Tg K₁ K₂ Q) (K₁ + K₂) where
  get z := Fin.append z.1.2.2.2 z.1.2.2.1
  set z w := ((z.1.1, (z.1.2.1, (splitR w, splitL w))), z.2)
  get_set z w := by simp
  set_get z := by simp
  set_set z v w := by simp

/-- Subtraction of the left endpoint read from the record (the flag is untouched). -/
def subPermg [NeZero Q] (lF : (Fin K₂ → ZMod 2) → ℕ) : Equiv.Perm (GReg Tg K₁ K₂ Q) where
  toFun z := (z.1, (z.2.1 - Fin.ofNat Q (lF z.1.2.2.1), z.2.2))
  invFun z := (z.1, (z.2.1 + Fin.ofNat Q (lF z.1.2.2.1), z.2.2))
  left_inv z := by simp
  right_inv z := by simp

/-- The exchange of the label word with the logical target. -/
noncomputable def decPermFung (code : Tg ↪ (Fin K₁ → ZMod 2)) (z : GReg Tg K₁ K₂ Q) :
    GReg Tg K₁ K₂ Q :=
  (((decFun code (z.1.1, z.1.2.1)).1, ((decFun code (z.1.1, z.1.2.1)).2, z.1.2.2)), z.2)

omit [Fintype Tg] [DecidableEq Tg] in
theorem decPermFung_invol (code : Tg ↪ (Fin K₁ → ZMod 2)) (z : GReg Tg K₁ K₂ Q) :
    decPermFung code (decPermFung code z) = z := by
  obtain ⟨⟨t, lb, rest⟩, o⟩ := z
  have h := decFun_decFun code (t, lb)
  show (((decFun code (decFun code (t, lb))).1, ((decFun code (decFun code (t, lb))).2, rest)), o) = _
  rw [h]

noncomputable def decPermg (code : Tg ↪ (Fin K₁ → ZMod 2)) : Equiv.Perm (GReg Tg K₁ K₂ Q) where
  toFun := decPermFung code
  invFun := decPermFung code
  left_inv := decPermFung_invol code
  right_inv := decPermFung_invol code

open Classical in
/-- The exchange gate (the identity for a non-injective code). -/
noncomputable def decGateg (code : Tg → (Fin K₁ → ZMod 2)) :
    Matrix (GReg Tg K₁ K₂ Q) (GReg Tg K₁ K₂ Q) ℂ :=
  if h : Function.Injective code then permMat (decPermg ⟨code, h⟩) else 1

theorem decGateg_eq (code : Tg → (Fin K₁ → ZMod 2)) (h : Function.Injective code) :
    decGateg (K₂ := K₂) (Q := Q) code = permMat (decPermg ⟨code, h⟩) := by
  classical
  rw [decGateg, dite_eq_left h]

theorem decGateg_mem_unitaryGroup (code : Tg → (Fin K₁ → ZMod 2)) :
    decGateg (K₂ := K₂) (Q := Q) code ∈ unitaryGroup _ ℂ := by
  classical
  unfold decGateg
  split_ifs
  · exact permMat_mem_unitaryGroup _
  · exact Submonoid.one_mem _

theorem binPhase_smul_one_mem {Y : Type*} [Fintype Y] [DecidableEq Y] (B : ℕ) (k : ℤ) :
    binPhase B k • (1 : Matrix Y Y ℂ) ∈ unitaryGroup _ ℂ := by
  have hc : star (binPhase B k) * binPhase B k = 1 := by
    rw [Complex.star_def, Complex.conj_mul', norm_binPhase]; simp
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one,
    Matrix.smul_mul, Matrix.one_mul, smul_smul, hc, one_smul]

theorem ketC_add {Γ κ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype κ] (γ : Γ)
    (v w : Matrix κ Unit ℂ) : ketC γ (v + w) = ketC γ v + ketC γ w := by
  ext p u; simp only [ketC, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

/-- **Lemma D.1 with a flag qubit**: uniform offset, first lookup, subtraction, `U†` read from the
whole record word, phase, second lookup, exchange. -/
noncomputable def prepCircG [NeZero Q] (B : ℕ) (Had : Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ)
    (U : (Fin K₂ → ZMod 2) → Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ)
    (lF : (Fin K₂ → ZMod 2) → ℕ) (kF : (Fin K₂ → ZMod 2) → ℤ) (code : Tg → (Fin K₁ → ZMod 2))
    (t₁ t₂ : T) : WCirc T (K₁ + K₂) (GReg Tg K₁ K₂ Q) :=
  .seq (.gate (ctrl fun _ => Had))
    (.seq (.look t₁ lensLRg)
      (.seq (.gate (permMat (subPermg lF)))
        (.seq (.gate (ctrl fun c => (U c.2.2.1)ᴴ))
          (.seq (.gate (ctrl fun c => binPhase B (kF c.2.2.1) •
              (1 : Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ)))
            (.seq (.look t₂ lensPRg) (.gate (decGateg code)))))))

theorem prepCircG_queries [NeZero Q] (B : ℕ) (Had : Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ)
    (U : (Fin K₂ → ZMod 2) → Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ)
    (lF : (Fin K₂ → ZMod 2) → ℕ) (kF : (Fin K₂ → ZMod 2) → ℤ) (code : Tg → (Fin K₁ → ZMod 2))
    (t₁ t₂ : T) : (prepCircG B Had U lF kF code t₁ t₂).queries = 2 := by
  simp [prepCircG]

theorem prepCircG_isUnitary [NeZero Q] (B : ℕ) {Had : Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ}
    (hHad : Had ∈ unitaryGroup _ ℂ) {U : (Fin K₂ → ZMod 2) → Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ}
    (hU : ∀ w, U w ∈ unitaryGroup _ ℂ) (lF : (Fin K₂ → ZMod 2) → ℕ) (kF : (Fin K₂ → ZMod 2) → ℤ)
    (code : Tg → (Fin K₁ → ZMod 2)) (t₁ t₂ : T) :
    (prepCircG B Had U lF kF code t₁ t₂).IsUnitary := by
  refine ⟨ctrl_mem_unitaryGroup fun _ => hHad, trivial, permMat_mem_unitaryGroup _,
    ctrl_mem_unitaryGroup fun c => ?_, ctrl_mem_unitaryGroup fun c => binPhase_smul_one_mem B _,
    trivial, decGateg_mem_unitaryGroup _⟩
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem (hU _)

/-- The uniform interval state with a clean flag. -/
noncomputable def uStateF (Q d : ℕ) [NeZero Q] (hdQ : d ≤ Q) : Matrix (Fin Q × Bool) Unit ℂ :=
  ((Real.sqrt d : ℝ) : ℂ)⁻¹ • ∑ v : Fin d, ket (Fin.castLE hdQ v, false)

theorem ket_sum_finF [NeZero Q] {d : ℕ} (hdQ : d ≤ Q) :
    ∑ v : Fin d, ket (Fin.castLE hdQ v, false) = ((Real.sqrt d : ℝ) : ℂ) • uStateF Q d hdQ := by
  rw [uStateF, smul_smul]
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · subst h0; simp
  · rw [mul_inv_cancel₀, one_smul]
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hpos)).ne'

/-- **Orthogonal branches**: for distinct controls, `‖∑ᵢ |cᵢ⟩ ⊗ yᵢ‖² ≤ ∑ᵢ ‖yᵢ‖²`. -/
theorem norm_sum_ketC_le {ι Γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]
    [Fintype κ] [DecidableEq κ] (c : ι → Γ) (hc : Function.Injective c)
    (y : ι → Matrix κ Unit ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∑ i, ‖y i‖ ^ 2 ≤ δ ^ 2) :
    ‖∑ i, ketC (c i) (y i)‖ ≤ δ := by
  have hinj : Function.Injective (fun p : ι × κ => (c p.1, p.2)) := by
    intro p p' hp
    simp only [Prod.mk.injEq] at hp
    exact Prod.ext (hc hp.1) hp.2
  have e : ∑ i, ketC (c i) (y i) = basisEmb (fun p : ι × κ => (c p.1, p.2)) *
      Matrix.of (fun (p : ι × κ) (u : Unit) => y p.1 p.2 u) := by
    ext ⟨g, k⟩ u
    simp only [Matrix.sum_apply, ketC, Matrix.of_apply, Matrix.mul_apply, basisEmb,
      Fintype.sum_prod_type, Prod.mk.injEq, ite_mul, one_mul, zero_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hg : g = c i
    · subst hg
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk; simp [Ne.symm hk]
      · simp
    · simp [hg]
  rw [e, norm_isometry_mul (basisEmb_isometry hinj)]
  refine norm_le_of_orthogonal_cols (fun j j' hjj' => absurd (Subsingleton.elim j j') hjj') hδ
    (fun j => ?_)
  refine le_trans ?_ h
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  have := sum_col_normSq_le (y i)
  simpa only [Matrix.of_apply] using this

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (e : X ≃ Fin n)

/-- **Lemma D.1 with an approximate `U_d`**: if the interval unitary read from the record of every
nonempty label maps `|0, 0⟩` to within `ε` of `|u_{d_x}⟩|0⟩`, the two-lookup circuit maps the
clean scratch to within `ε` of `∑_x e^{2πik_x/B} √(d_x/Q) |lg x⟩` with every word, the offset and
the flag clean. The branches of different labels are orthogonal, so the errors add in square. -/
theorem prepCircG_approx [NeZero Q] (B : ℕ) {Had : Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ}
    (hHad : Had * ket ((0 : Fin Q), false) =
      ((Real.sqrt Q : ℝ) : ℂ)⁻¹ • ∑ t : Fin Q, ket (t, false))
    {U : (Fin K₂ → ZMod 2) → Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ}
    (hU : ∀ w, U w ∈ unitaryGroup _ ℂ)
    {lF : (Fin K₂ → ZMod 2) → ℕ} {kF : (Fin K₂ → ZMod 2) → ℤ} (code : Tg → (Fin K₁ → ZMod 2))
    (hinj : Function.Injective code) {tg₀ : Tg} (hc₀ : code tg₀ = 0) (t₁ t₂ : T) {lg : X → Tg}
    (hlg : Function.Injective lg) (d : X → ℕ) (hd : ∑ x, d x = Q)
    (k : X → ℤ) (r : X → Fin K₂ → ZMod 2)
    (hl : ∀ x, lF (r x) = ivLeft e d (e x)) (hk : ∀ x, kF (r x) = k x) {ε : ℝ} (hε : 0 ≤ ε)
    (hUx : ∀ x, 0 < d x →
      ‖U (r x) * ket ((0 : Fin Q), false) - uStateF Q (d x) (d_le_sum' d hd x)‖ ≤ ε)
    (G : T → GReg Tg K₁ K₂ Q → Fin (K₁ + K₂) → ZMod 2)
    (h₁ : ∀ t : Fin Q, G t₁ ((tg₀, (0, (0, 0))), (t, false)) =
      Fin.append (code (lg (ivLabel e d hd t))) (r (ivLabel e d hd t)))
    (h₂ : ∀ x, G t₂ ((tg₀, (code (lg x), (0, 0))), (0, false)) = Fin.append 0 (r x)) :
    ‖(prepCircG B Had U lF kF code t₁ t₂).evalW G * ket (gClean tg₀) -
      ∑ x, (binPhase B (k x) * ((Real.sqrt ((d x : ℝ) / Q) : ℝ) : ℂ)) • ket (gClean (lg x))‖ ≤ ε := by
  obtain ⟨cQ, hcQ⟩ : ∃ cQ : ℂ, cQ = ((Real.sqrt Q : ℝ) : ℂ)⁻¹ := ⟨_, rfl⟩
  rw [← hcQ] at hHad
  -- the controls of the branches
  set cc : Fin n → PCtl Tg K₁ K₂ := fun i => (tg₀, (code (lg (e.symm i)), (r (e.symm i), 0)))
    with hcc
  have hcc_inj : Function.Injective cc := by
    intro i i' h
    have h2 : code (lg (e.symm i)) = code (lg (e.symm i')) := congrArg (fun z => z.2.1) h
    exact e.symm.injective (hlg (hinj h2))
  -- step 1: the uniform offset
  have s1 : ctrl (fun _ : PCtl Tg K₁ K₂ => Had) *
      ket (gClean (K₁ := K₁) (K₂ := K₂) (Q := Q) tg₀) =
      cQ • ∑ t : Fin Q, ket (((tg₀, (0, (0, 0))) : PCtl Tg K₁ K₂), (t, false)) := by
    rw [gClean, ket_pair, ctrl_mul_ketC, hHad, ketC_smul, ketC_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← ket_pair]
  -- step 2: the first lookup
  have s2 : permMat (lensLRg.xorEquiv (G t₁)) *
      (cQ • ∑ t : Fin Q, ket (((tg₀, (0, (0, 0))) : PCtl Tg K₁ K₂), (t, false))) =
      cQ • ∑ t : Fin Q, ket (((tg₀, (code (lg (ivLabel e d hd t)), (r (ivLabel e d hd t), 0))) :
        PCtl Tg K₁ K₂), (t, false)) := by
    rw [Matrix.mul_smul, Matrix.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [permMat_mul_ket]
    congr 1
    show lensLRg.xorFun (G t₁) (((tg₀, (0, (0, 0))) : PCtl Tg K₁ K₂), (t, false)) = _
    simp only [BitLens.xorFun, lensLRg]
    have e0 : (((tg₀, (splitL (0 : Fin (K₁ + K₂) → ZMod 2), (splitR (0 : Fin (K₁ + K₂) → ZMod 2),
        (0 : Fin K₁ → ZMod 2)))), (t, false)) : GReg Tg K₁ K₂ Q) = ((tg₀, (0, (0, 0))), (t, false)) :=
      rfl
    rw [e0, h₁ t]
    simp
  -- step 3: subtraction, regrouped by intervals
  have s3 : permMat (subPermg lF) * (cQ • ∑ t : Fin Q,
      ket (((tg₀, (code (lg (ivLabel e d hd t)), (r (ivLabel e d hd t), 0))) : PCtl Tg K₁ K₂),
        (t, false))) =
      cQ • ∑ i : Fin n, ketC (cc i)
        (∑ v : Fin (d (e.symm i)), ket (Fin.castLE (d_le_sum' d hd (e.symm i)) v, false)) := by
    rw [Matrix.mul_smul, Matrix.mul_sum]
    congr 1
    simp only [permMat_mul_ket]
    rw [← (ivEquiv e d hd).sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ketC_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ivLabel_ivEquiv, ← ket_pair]
    congr 1
    simp only [subPermg, Equiv.coe_fn_mk, Prod.mk.injEq, true_and, hcc]
    have hval : ((ivEquiv e d hd ⟨i, v⟩ : Fin Q) : ℕ) = ivLeft e d i + v := ivEquiv_val e d hd ⟨i, v⟩
    have hli : lF (r (e.symm i)) = ivLeft e d i := by
      rw [hl]; simp
    have hlt : ivLeft e d i + v < Q := by rw [← hval]; exact (ivEquiv e d hd ⟨i, v⟩).2
    refine ⟨?_, by simp⟩
    ext
    rw [hli, Fin.sub_val_of_le]
    · rw [hval]; simp only [Fin.val_castLE]
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Fin.le_def, hval, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  -- step 4: `U†` on each branch, split into the ideal part and the error
  set δ : Fin n → Matrix (Fin Q × Bool) Unit ℂ := fun i =>
    (U (r (e.symm i)))ᴴ * uStateF Q (d (e.symm i)) (d_le_sum' d hd (e.symm i)) -
      ket ((0 : Fin Q), false) with hδ
  have s4 : ∀ i : Fin n, ctrl (fun c : PCtl Tg K₁ K₂ => (U c.2.2.1)ᴴ) * ketC (cc i)
      (∑ v : Fin (d (e.symm i)), ket (Fin.castLE (d_le_sum' d hd (e.symm i)) v, false)) =
      ((Real.sqrt (d (e.symm i)) : ℝ) : ℂ) • ket (cc i, ((0 : Fin Q), false)) +
        ((Real.sqrt (d (e.symm i)) : ℝ) : ℂ) • ketC (cc i) (δ i) := by
    intro i
    rw [ctrl_mul_ketC, ket_sum_finF, Matrix.mul_smul, ket_pair, ← ketC_smul, ← ketC_smul,
      ← ketC_add, ← smul_add]
    congr 2
    show (U (r (e.symm i)))ᴴ * uStateF Q (d (e.symm i)) (d_le_sum' d hd (e.symm i)) =
      ket ((0 : Fin Q), false) + ((U (r (e.symm i)))ᴴ *
        uStateF Q (d (e.symm i)) (d_le_sum' d hd (e.symm i)) - ket ((0 : Fin Q), false))
    abel
  -- the error has norm at most `ε`
  have hδn : ∀ i, 0 < d (e.symm i) → ‖δ i‖ ≤ ε := by
    intro i hi
    have hUi := hU (r (e.symm i))
    have hUU : (U (r (e.symm i)))ᴴ * U (r (e.symm i)) = 1 := by
      simpa [star_eq_conjTranspose] using hUi.1
    have hUs : (U (r (e.symm i)))ᴴ ∈ unitaryGroup _ ℂ := by
      rw [← star_eq_conjTranspose]; exact Unitary.star_mem hUi
    have e1 : δ i = (U (r (e.symm i)))ᴴ * (uStateF Q (d (e.symm i)) (d_le_sum' d hd (e.symm i)) -
        U (r (e.symm i)) * ket ((0 : Fin Q), false)) := by
      rw [hδ, Matrix.mul_sub, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [e1, norm_unitary_mul hUs, norm_sub_rev]
    exact hUx _ hi
  have herr : ‖cQ • ∑ i : Fin n, ((Real.sqrt (d (e.symm i)) : ℝ) : ℂ) • ketC (cc i) (δ i)‖ ≤ ε := by
    rw [Finset.smul_sum]
    simp only [smul_smul, ← ketC_smul]
    refine norm_sum_ketC_le cc hcc_inj _ hε ?_
    have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
    have hcQn : ‖cQ‖ ^ 2 = 1 / Q := by
      rw [hcQ, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt hQ.le, one_div]
    calc ∑ i, ‖(cQ * ((Real.sqrt (d (e.symm i)) : ℝ) : ℂ)) • δ i‖ ^ 2
        ≤ ∑ i : Fin n, (1 / Q) * (d (e.symm i) * ε ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul, mul_pow, norm_mul, mul_pow, hcQn, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
          rcases Nat.eq_zero_or_pos (d (e.symm i)) with h0 | hpos
          · rw [h0]; simp
          · have := hδn i hpos
            have h2 : ‖δ i‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
            have : (0 : ℝ) ≤ 1 / Q * d (e.symm i) := by positivity
            nlinarith
      _ = ε ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum, sum_comp_symm e d, hd]
          field_simp
  -- steps 5 to 7: phase, second lookup, exchange
  have s5 : ∀ x : X, permMat (decPermg (K₂ := K₂) (Q := Q) ⟨code, hinj⟩) *
      (permMat (lensPRg.xorEquiv (G t₂)) *
      (ctrl (fun c : PCtl Tg K₁ K₂ => binPhase B (kF c.2.2.1) •
          (1 : Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ)) *
        ket ((((tg₀, (code (lg x), (r x, 0))) : PCtl Tg K₁ K₂)), ((0 : Fin Q), false)))) =
      binPhase B (k x) • ket (gClean (lg x)) := by
    intro x
    rw [ket_pair, ctrl_mul_ketC, Matrix.smul_mul, Matrix.one_mul, ketC_smul, ← ket_pair,
      Matrix.mul_smul, Matrix.mul_smul, permMat_mul_ket, permMat_mul_ket]
    simp only [hk]
    congr 2
    show decPermFung ⟨code, hinj⟩ (lensPRg.xorFun (G t₂) (((tg₀, (code (lg x), (r x, 0))) :
      PCtl Tg K₁ K₂), ((0 : Fin Q), false))) = _
    simp only [BitLens.xorFun, lensPRg]
    have e0 : (((tg₀, (code (lg x), (splitR (0 : Fin (K₁ + K₂) → ZMod 2),
        splitL (0 : Fin (K₁ + K₂) → ZMod 2)))), ((0 : Fin Q), false)) : GReg Tg K₁ K₂ Q) =
        ((tg₀, (code (lg x), (0, 0))), (0, false)) := rfl
    rw [e0, h₂ x, word_add_self]
    simp only [splitL_zero, splitR_zero]
    show (((decFun ⟨code, hinj⟩ (tg₀, code (lg x))).1, ((decFun ⟨code, hinj⟩ (tg₀, code (lg x))).2,
      _)), _) = _
    have := decEquiv_code ⟨code, hinj⟩ tg₀ (lg x)
    change decFun ⟨code, hinj⟩ (tg₀, code (lg x)) = (lg x, code tg₀) at this
    rw [this, hc₀]; rfl
  -- assemble
  set R : Matrix (GReg Tg K₁ K₂ Q) (GReg Tg K₁ K₂ Q) ℂ :=
    permMat (decPermg (K₂ := K₂) (Q := Q) ⟨code, hinj⟩) * (permMat (lensPRg.xorEquiv (G t₂)) *
      ctrl (fun c : PCtl Tg K₁ K₂ => binPhase B (kF c.2.2.1) •
        (1 : Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ))) with hR
  have hRu : R ∈ unitaryGroup _ ℂ :=
    Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) (Submonoid.mul_mem _
      (permMat_mem_unitaryGroup _) (ctrl_mem_unitaryGroup fun c => binPhase_smul_one_mem B _))
  have hmain : (prepCircG B Had U lF kF code t₁ t₂).evalW G * ket (gClean tg₀) =
      R * (cQ • ∑ i : Fin n, ((Real.sqrt (d (e.symm i)) : ℝ) : ℂ) • ket (cc i, ((0 : Fin Q), false))) +
        R * (cQ • ∑ i : Fin n, ((Real.sqrt (d (e.symm i)) : ℝ) : ℂ) • ketC (cc i) (δ i)) := by
    simp only [prepCircG, WCirc.evalW, decGateg_eq code hinj]
    rw [← Matrix.mul_add, ← smul_add, ← Finset.sum_add_distrib]
    simp only [Matrix.mul_assoc]
    rw [s1, s2, s3, Matrix.mul_smul, Matrix.mul_sum]
    simp only [s4, hR, Matrix.mul_assoc]
  have hideal : R * (cQ • ∑ i : Fin n, ((Real.sqrt (d (e.symm i)) : ℝ) : ℂ) •
      ket (cc i, ((0 : Fin Q), false))) =
      ∑ x, (binPhase B (k x) * ((Real.sqrt ((d x : ℝ) / Q) : ℝ) : ℂ)) • ket (gClean (lg x)) := by
    have s5' : ∀ i : Fin n, permMat (decPermg (K₂ := K₂) (Q := Q) ⟨code, hinj⟩) *
        (permMat (lensPRg.xorEquiv (G t₂)) *
        (ctrl (fun c : PCtl Tg K₁ K₂ => binPhase B (kF c.2.2.1) •
            (1 : Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ)) * ket (cc i, ((0 : Fin Q), false)))) =
        binPhase B (k (e.symm i)) • ket (gClean (lg (e.symm i))) := fun i => s5 (e.symm i)
    rw [Matrix.mul_smul, Matrix.mul_sum]
    simp only [Matrix.mul_smul, hR, Matrix.mul_assoc]
    simp only [s5']
    rw [Finset.smul_sum, ← Equiv.sum_comp e.symm
      (fun x => (binPhase B (k x) * ((Real.sqrt ((d x : ℝ) / Q) : ℝ) : ℂ)) • ket (gClean (lg x)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_smul]
    congr 1
    rw [Real.sqrt_div (Nat.cast_nonneg _), hcQ]; push_cast; ring
  rw [hmain, hideal, add_sub_cancel_left, norm_unitary_mul hRu]
  exact herr

end Circuit

/-! ### Corollary D.2 with the elementary interval unitaries -/

namespace Dense

open Exec

variable (D e : ℕ) [NeZero D]

/-- The registers of Corollary D.2 with the elementary `U_d`: the register with the complete
record register (`RegX`) and a flag qubit next to the offset. -/
abbrev RegG : Type := GReg (Fin D) (K₁ D) (K₂ D e + Kx D e) (Qn D e)

/-- The register without the flag. -/
def projG (r : RegG D e) : RegX D e := (r.1, r.2.1)

/-- **The complete words of the two lookups**; they do not read the flag. -/
noncomputable def wordsG (y : Fin D → QC) (t : Bool) (r : RegG D e) :
    Fin (K₁ D + (K₂ D e + Kx D e)) → ZMod 2 :=
  wordsX D e y t (projG D e r)

/-- **The oracle**: `f(w, (t, r)) = G_t(r) · w` for the complete words. -/
noncomputable def oracleG (y : Fin D → QC) :
    CAddr Bool (K₁ D + (K₂ D e + Kx D e)) (RegG D e) → ZMod 2 :=
  tagOracle (wordsG D e y)

/-- **The interval unitary read from a complete record word**: the width `h` and the flag residue
`m` from the gate fields, the length `d` from the record; the angle is `2π m/2^b`. -/
noncomputable def recU (w : Fin (K₂ D e + Kx D e) → ZMod 2) :
    Matrix (Fin (Qn D e) × Bool) (Fin (Qn D e) × Bool) ℂ :=
  gateU (q D e) (hFldG (splitR w)) (dFld (K₂ D e) (Qn D e) (Bn e) (splitL w))
    (2 * Real.pi * (mFldG (splitR w) : ℝ) / 2 ^ bF e)

/-- The gate circuit: `q` Hadamards on the offset, the lookups, and the elementary `U_d†` read from
the record register. -/
noncomputable def prepG : WCirc Bool (K₁ D + (K₂ D e + Kx D e)) (RegG D e) :=
  prepCircG (Bn e) (hadAt (q D e) (q D e) ⊗ₖ (1 : Matrix Bool Bool ℂ)) (recU D e)
    (fun w => lFld (K₂ D e) (Qn D e) (Bn e) (splitL w))
    (fun w => kFld (K₂ D e) (Qn D e) (Bn e) (splitL w)) (code D) false true

/-- **The circuit of Corollary D.2 with the elementary interval unitaries**, compiled to Boolean
queries; it does not depend on the vector. -/
noncomputable def circG : OCirc (CAddr Bool (K₁ D + (K₂ D e + Kx D e)) (RegG D e)) Unit :=
  compile (prepG D e)

/-- **Two queries.** -/
theorem circG_queries : (circG D e).queries = 2 := by
  rw [circG, queries_compile, prepG, prepCircG_queries]

theorem circG_isUnitary : (circG D e).IsUnitary :=
  isUnitary_compile (prepCircG_isUnitary _
    (kronecker_mem_unitary (hadAt_mem _ _) (Submonoid.one_mem _)) (fun _ => gateU_mem _ _ _ _) _ _ _
    _ _)

/-- The register with clean workspace (record register, gate fields and flag included) and
logical target `x`. -/
abbrev clG (x : Fin D) : CReg Bool (K₁ D + (K₂ D e + Kx D e)) (RegG D e) := cleanPt (gClean x)

omit [NeZero D] in
theorem clG_injective : Function.Injective (clG D e) := fun x x' h => by
  have := cleanPt_injective h
  simpa [gClean] using this

omit [NeZero D] in
theorem cleanEmb_ketG (r : RegG D e) :
    cleanEmb (T := Bool) (K := K₁ D + (K₂ D e + Kx D e)) * ket r = ket (cleanPt r) := by
  ext p u
  simp only [cleanEmb, basisEmb, ket, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [NeZero D] in
theorem had_ket_zero :
    (hadAt (q D e) (q D e) ⊗ₖ (1 : Matrix Bool Bool ℂ)) * ket ((0 : Fin (Qn D e)), false) =
      ((Real.sqrt (Qn D e : ℕ) : ℝ) : ℂ)⁻¹ • ∑ t : Fin (Qn D e), ket (t, false) := by
  rw [kron_one_mul_ket, hadAt_ket_zero, min_self]
  ext ⟨t, f⟩ u
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, ket, Prod.mk.injEq,
    smul_eq_mul]
  rw [ite_eq_left t.2]
  have hQ : ((Qn D e : ℕ) : ℝ) = (2 : ℝ) ^ q D e := by push_cast; rfl
  rw [hQ]
  cases f
  · simp
  · simp

/-- **The prepared state with the stored flag residues**: for valid records the circuit maps the
clean register with label `0` to within `(3/2)(π + 1/8) 2^{-b}` of `∑_x e^{2πik_x/B} √(d_x/Q) |x⟩`,
`b = e + 6`, with every register clean (gate fields and flag included). -/
theorem prepG_rec (y : Fin D → QC) (hr : (recs D e y).Valid (Qn D e) (Bn e)) :
    ‖(circG D e).eval (oracleG D e y) * ket (clG D e 0) -
      ∑ x, recAmp (Qn D e) (Bn e) (recs D e y) x • ket (clG D e x)‖ ≤
      3 / 2 * ((Real.pi + 1 / 8) / 2 ^ bF e) := by
  have hd := hr.1
  have hrec := rec_fits D e
  have h1 := compile_correct (wordsG D e y) (prepG D e)
  have e1 : ket (clG D e 0) = cleanEmb (T := Bool) (K := K₁ D + (K₂ D e + Kx D e)) *
      ket (gClean (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e) (0 : Fin D)) :=
    (cleanEmb_ketG D e _).symm
  have e2 : ∑ x, recAmp (Qn D e) (Bn e) (recs D e y) x • ket (clG D e x) =
      cleanEmb (T := Bool) (K := K₁ D + (K₂ D e + Kx D e)) *
        ∑ x, recAmp (Qn D e) (Bn e) (recs D e y) x •
          ket (gClean (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e) x) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_smul, cleanEmb_ketG]
  rw [e1, e2, ← Matrix.mul_assoc, circG, oracleG, h1, Matrix.mul_assoc, ← Matrix.mul_sub]
  rw [show cleanEmb (T := Bool) (K := K₁ D + (K₂ D e + Kx D e)) =
    basisEmb (cleanPt (T := Bool) (K := K₁ D + (K₂ D e + Kx D e)) (Y := RegG D e)) from rfl,
    norm_isometry_mul (basisEmb_isometry cleanPt_injective)]
  -- the fields of the complete records
  have hdF : ∀ x, dFld (K₂ D e) (Qn D e) (Bn e) (splitL (gRec (K₂ D e) (Qn D e) (Bn e) (Kh D e)
      (bF e) (recCode (K₂ D e) (Qn D e) (Bn e) (recOfR (Qn D e) (Bn e) (recs D e y) x)))) =
      (recs D e y).len x := by
    intro x
    simp only [splitL_gRec]
    rw [dFld, recDec_recCode hrec]
    simp only [recOfR, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (d_le_sum' _ hd x))
  have hU : ∀ x, recU D e (gRec (K₂ D e) (Qn D e) (Bn e) (Kh D e) (bF e)
      (recCode (K₂ D e) (Qn D e) (Bn e) (recOfR (Qn D e) (Bn e) (recs D e y) x))) =
      gateU (q D e) (flagH ((recs D e y).len x)) ((recs D e y).len x)
        (2 * Real.pi * (flagRes (bF e) ((recs D e y).len x) : ℝ) / 2 ^ bF e) := by
    intro x
    obtain ⟨hh, hm⟩ := gRec_fields (b := bF e) hrec (recs D e y) x (d_le_sum' _ hd x)
      (flagH_lt_Kh D e le_rfl)
    rw [recU, hh, hm, hdF]
  refine prepCircG_approx Enum.equiv (Bn e) (had_ket_zero D e) (fun w => gateU_mem _ _ _ _)
    (code D) (code_injective D) (code_zero D) false true Function.injective_id
    (recs D e y).len hd (fun x => ((recs D e y).ph x : ℤ))
    (fun x => gRec (K₂ D e) (Qn D e) (Bn e) (Kh D e) (bF e)
      (recCode (K₂ D e) (Qn D e) (Bn e) (recOfR (Qn D e) (Bn e) (recs D e y) x)))
    ?_ ?_ (by positivity) ?_ (wordsG D e y) ?_ ?_
  · intro x
    simp only [splitL_gRec]
    rw [lFld, recDec_recCode hrec]
    simp only [recOfR, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (ivLeft_le _ _ hd _))
  · intro x
    simp only [splitL_gRec]
    rw [kFld, recDec_recCode hrec]
    simp only [recOfR, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (hr.2 x)]
  · intro x hx
    have hUx := hU x
    unfold recU at hUx
    rw [hUx]
    exact gateU_res hx (d_le_sum' _ hd x) (by unfold bF; omega)
  · intro t
    show gWord (K₁ D) (K₂ D e) (Qn D e) (Bn e) (Kh D e) (bF e)
      (wordR₁ (K₁ D) (K₂ D e) (Qn D e) (Bn e) (code D) (recs D e y) id t) = _
    rw [wordR₁, dite_eq_left hd, gWord_append]
  · intro x
    show gWord (K₁ D) (K₂ D e) (Qn D e) (Bn e) (Kh D e) (bF e)
      (wordR₂ (K₁ D) (K₂ D e) (Qn D e) (Bn e) (dec D) (recs D e y) (code D (id x))) = _
    rw [wordR₂, id, dec_code, gWord_append]

/-- **Corollary D.2 with the elementary interval unitaries, with a reserve**: for every unit
vector `v` and every Gaussian-rational `y` within `2^{-e}/10` of it, the two-query circuit whose
interval unitaries read the stored width and flag residue from the record register maps the clean
register with label `0` to within `(9/10)·2^{-e}` of `∑_x v_x |x⟩` with clean workspace, the gate
fields and the flag included. The discretisation takes `4/5` of `2^{-e}` (`prep_err45`) and the three
rotations by the stored residue at most `(3/2)(π + 1/8) 2^{-(e+6)} = (3(π + 1/8)/128)·2^{-e}`, so
`2^{-e}/10` is left for an elementary-gate approximation of the gates. -/
theorem prepG_err910 (v : Fin D → ℂ) (hv : ∑ x, ‖v x‖ ^ 2 = 1) (y : Fin D → QC)
    (hy : ∑ x, ‖QC.toC (y x) - v x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ e / 10) ^ 2) :
    ‖(circG D e).eval (oracleG D e y) * ket (clG D e 0) - ∑ x, v x • ket (clG D e x)‖ ≤
      9 / 10 * (1 / 2 : ℝ) ^ e := by
  obtain ⟨hS, herr⟩ := prep_err45 D e v hv y hy
  have h1 := prepG_rec D e y (recs_valid D e y hS)
  have h2 : ‖∑ x, recAmp (Qn D e) (Bn e) (recs D e y) x • ket (clG D e x) -
      ∑ x, v x • ket (clG D e x)‖ ≤ 4 / 5 * (1 / 2 : ℝ) ^ e := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]
    exact norm_sum_smul_ket (clG D e) (clG_injective D e) _ (by positivity) herr
  have h3 := norm_sub_le_norm_sub_add_norm_sub
    ((circG D e).eval (oracleG D e y) * ket (clG D e 0))
    (∑ x, recAmp (Qn D e) (Bn e) (recs D e y) x • ket (clG D e x)) (∑ x, v x • ket (clG D e x))
  have h4 : 3 / 2 * ((Real.pi + 1 / 8) / 2 ^ bF e) ≤ 1 / 10 * (1 / 2 : ℝ) ^ e := by
    have hpi := Real.pi_le_four
    have hb : (2 : ℝ) ^ bF e = 64 * 2 ^ e := by
      rw [bF, pow_add]; norm_num; ring
    rw [hb, _root_.one_div_pow]
    have h2e : (0 : ℝ) < 2 ^ e := by positivity
    rw [div_mul_eq_div_div, show (1 : ℝ) / 10 * (1 / 2 ^ e) = 1 / 10 / 2 ^ e by ring,
      ← mul_div_assoc, div_le_div_iff_of_pos_right h2e]
    linarith
  linarith

/-- **Corollary D.2 with the elementary interval unitaries**: within `2^{-e}` of the target
(`prepG_err910`). -/
theorem prepG_err (v : Fin D → ℂ) (hv : ∑ x, ‖v x‖ ^ 2 = 1) (y : Fin D → QC)
    (hy : ∑ x, ‖QC.toC (y x) - v x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ e / 10) ^ 2) :
    ‖(circG D e).eval (oracleG D e y) * ket (clG D e 0) - ∑ x, v x • ket (clG D e x)‖ ≤
      (1 / 2 : ℝ) ^ e := by
  have h := prepG_err910 D e v hv y hy
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ e := by positivity
  linarith

omit [NeZero D] in
/-- **The width with the flag**: one qubit more than `card_regX`, at most
`2^{9⌈log₂ D⌉ + 12e + 56 + 2(⌈log₂(q+1)⌉ + e + 6)}` states. -/
theorem card_regG :
    Fintype.card (CReg Bool (K₁ D + (K₂ D e + Kx D e)) (RegG D e)) ≤
      2 ^ (9 * Nat.clog 2 D + 12 * e + 56 + 2 * Kx D e) := by
  rw [show Fintype.card (CReg Bool (K₁ D + (K₂ D e + Kx D e)) (RegG D e)) =
      Fintype.card ((((Fin (K₁ D + (K₂ D e + Kx D e)) → ZMod 2) × (Option Bool × RegG D e)) ×
        ZMod 2) × Unit)
    from Fintype.card_congr (Equiv.refl _)]
  simp only [Fintype.card_prod, card_word, Fintype.card_option, Fintype.card_bool, ZMod.card,
    Fintype.card_fin, Fintype.card_unit, mul_one]
  have hD := card_le D
  calc 2 ^ (K₁ D + (K₂ D e + Kx D e)) * ((2 + 1) * (D * (2 ^ K₁ D *
        (2 ^ (K₂ D e + Kx D e) * 2 ^ K₁ D)) * (Qn D e * 2))) * 2 ≤
      2 ^ (K₁ D + (K₂ D e + Kx D e)) * (2 ^ 2 * (2 ^ K₁ D * (2 ^ K₁ D *
        (2 ^ (K₂ D e + Kx D e) * 2 ^ K₁ D)) * (Qn D e * 2))) * 2 := by gcongr; norm_num
    _ = 2 ^ (9 * Nat.clog 2 D + 12 * e + 56 + 2 * Kx D e) := by
      unfold Qn K₁ K₂ q bP; ring

end Dense

end LinearQuerySynthesis
