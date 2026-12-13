import LinearQuerySynthesis.CircuitSynthesis

/-! # Equal-register synthesis: the input promise as an operator-norm tolerance (channel statements) -/

/-!
Every endpoint of the package assumes the supplied matrix within `2^{-800(n+p+1)}` of the unitary
entrywise. That hypothesis is consumed in one way only: `entry_tol` turns it into the operator
bound `2^{-799(n+p+1)}`, and `Prm.OK.htol17` into `‖U_in - U‖ ≤ τ₀ 17^{-J}`, the input tolerance of
the dyadic evaluator `qTree_good` (`τ₀ = 2^{-(D + 2λ + 13)}`).

This file restates the channel statements with that tolerance itself as the promise:

* `Prm.tolIn n p = τ₀ 17^{-J}`, the operator-norm input tolerance;
* `norm_le_of_coord_le`: errors at most `t/(2N)` in each real and imaginary coordinate give
  operator error at most `t` (manuscript, Section "input precision");
* `qEval_goodTop_op`: the dyadic evaluator meets the tolerances when `‖U_q - U‖ ≤ tolIn`;
* `oracle_synthesis_bit_op`, `oracle_synthesis_bitX_op`, `oracle_synthesis_bit_cleanX_op`: the
  circuits of `oracle_synthesis_bit`, `oracle_synthesis_bitX`, `oracle_synthesis_bit_cleanX` with
  the same conclusions (error `2^{-p}`) for every dyadic input with `‖U_in - U‖ ≤ tolIn`;
* `oracle_synthesis_bitX_coord`, `oracle_synthesis_bit_cleanX_coord`: the same with the promise
  `tolIn/(2N)` in each real and imaginary coordinate;
* `oracle_synthesis_bitX_of_op`, `oracle_synthesis_bit_cleanX_of_op`: the statements of the
  package (promise `2^{-800(n+p+1)}`) as corollaries.

Not covered in this module (see `Consistency/InputPromise.lean`): the clauses of `oracle_synthesis_circuit` and `oracle_synthesis_circuit_disc` on the
generated Boolean circuit `Prm.bitCirc` (its well-formedness, size and `run = oracleBitX`), whose
proofs in `FbCirc/` take the entrywise hypothesis through about thirty statements.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

open Matrix Exec

/-- **The operator-norm input tolerance** `τ₀ 17^{-J}` of the dyadic evaluator, with
`τ₀ = 2^{-(D + 2λ + 13)}`. -/
noncomputable def Prm.tolIn (n p : ℕ) : ℝ := Prm.τ₀ n p * (1 / 17) ^ Prm.J n

theorem Prm.tolIn_eq (n p : ℕ) :
    Prm.tolIn n p = (1 / 2 : ℝ) ^ (Prm.D n p + 2 * Prm.lam n p + 13) * (1 / 17) ^ Prm.J n := rfl

theorem Prm.tolIn_pos (n p : ℕ) : 0 < Prm.tolIn n p := by
  rw [Prm.tolIn_eq]; positivity

/-- The promise of the package implies the operator-norm promise: `2^{-799(n+p+1)} ≤ tolIn`. -/
theorem Prm.pow_le_tolIn (n p : ℕ) : (1 / 2 : ℝ) ^ (799 * (n + p + 1)) ≤ Prm.tolIn n p :=
  (Prm.ok n p).htol17

/-- **Coordinates to operator norm**: errors at most `t/(2N)` in each real and imaginary
coordinate give operator error at most `t`. -/
theorem norm_le_of_coord_le {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i j, |(X i j).re| ≤ t / (2 * N) ∧ |(X i j).im| ≤ t / (2 * N)) : ‖X‖ ≤ t := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : X = 0 := by ext i; exact i.elim0
    rw [this, norm_zero]; exact ht
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have he : ∀ i j, ‖X i j‖ ≤ t / N := fun i j => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e : t / N = t / (2 * N) + t / (2 * N) := by field_simp; ring
    rw [e]
    exact add_le_add (h i j).1 (h i j).2
  refine (norm_le_card_mul_of_entry_le (by positivity) he).trans (le_of_eq ?_)
  field_simp

/-- The entrywise promise `2^{-800(n+p+1)}` implies the operator-norm promise. -/
theorem Prm.tolIn_of_entry (n p : ℕ) (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU : ∀ i j, ‖(Uin i j).toC - U i j‖ ≤ (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    ‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolIn n p :=
  (entry_tol fun i j => by rw [Matrix.sub_apply]; exact hU i j).trans (Prm.pow_le_tolIn n p)

/-- The coordinate promise `tolIn/(2N)` implies the operator-norm promise. -/
theorem Prm.tolIn_of_coord (n p : ℕ) (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU : ∀ i j, |((Uin i j).toC - U i j).re| ≤ Prm.tolIn n p / (2 * 2 ^ n) ∧
      |((Uin i j).toC - U i j).im| ≤ Prm.tolIn n p / (2 * 2 ^ n)) :
    ‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolIn n p :=
  norm_le_of_coord_le (Prm.tolIn_pos n p).le fun i j => by
    have := hU i j
    rw [Matrix.sub_apply]
    push_cast
    exact this

/-- **The dyadic evaluator meets the tolerances, operator-norm promise**: for a unitary `U` on `n`
qubits and a supplied Gaussian-rational matrix `Uq` with `‖Uq - U‖ ≤ τ₀ 17^{-J}`, the output of
the executable evaluator `qEval` is good for `U`. -/
theorem qEval_goodTop_op (n p : ℕ) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    (hU' : ‖cm Uq - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolIn n p) :
    Prm.GoodTop n p (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (Prm.qEval n p Uq) := by
  have h := Prm.ok n p
  have htop : cm (Prm.toTopQ n Uq) - Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      (cm Uq - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix (Prm.topEquiv n)
        (Prm.topEquiv n) := by
    ext i j; rfl
  have hnorm' : ‖cm (Prm.toTopQ n Uq) - Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.τ₀ n p * (1 / 17) ^ Prm.J n := by
    rw [htop]
    exact (norm_submatrix_le _ (Prm.topEquiv n).injective (Prm.topEquiv n).injective).trans hU'
  have hUt : Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈ unitaryGroup _ ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 _
  -- the budget facts
  have hu0 : (0 : ℝ) ≤ (1 / 2) ^ Prm.D n p := by positivity
  have hu1 : (1 / 2 : ℝ) ^ Prm.D n p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hπu : Real.pi * (1 / 2) ^ Prm.D n p ≤ 3.15 * (1 / 2) ^ Prm.D n p :=
    mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hu0
  have hθ : Real.pi / 2 ^ Prm.bB n p + 2 * ((Prm.bB n p - 1 : ℕ) : ℝ) *
      (Real.pi * (28 * (1 / 2 : ℝ) ^ Prm.prec n p)) ≤
      Real.pi / 8 * (1 / 2) ^ Prm.D n p + (1 / 2) ^ Prm.D n p / 1024 :=
    theta_budget (Prm.D n p)
  have hZ : ((Prm.L n p : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ n * ((4 : ℝ) ^ Prm.KM n p *
      (30 * (1 / 2) ^ Prm.bZ n p))) ≤ (1 / 2) ^ Prm.D n p / 128 :=
    phase_budget (a := Prm.lam n p) (D := Prm.D n p) h.hL2
  have hL1 : (1 : ℝ) ≤ ((Prm.L n p : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ Prm.L n p := Nat.cast_nonneg _
    nlinarith
  have hεZ0 : (0 : ℝ) ≤ (2 : ℝ) ^ n * ((4 : ℝ) ^ Prm.KM n p * (30 * (1 / 2) ^ Prm.bZ n p)) := by
    positivity
  have hεZ1 := le_mul_of_one_le_left hεZ0 hL1
  have hsd : ∀ i < Prm.J n, Prm.s n (i + 1) + dimR (Prm.d₀ n) (Prm.s n) i ≤ 2 ^ n := fun i hi => by
    have := h.hDmax (i + 1) (by omega)
    simp only [dimR] at this
    omega
  have hcard : ∀ i < Prm.J n,
      Fintype.card ((Fin (Prm.L n p + 1) × Fin (dimR (Prm.d₀ n) (Prm.s n) i)) ⊕ Unit) ≤
        2 ^ Prm.K₁ n p := fun i hi => by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul_left (Prm.L n p + 1) (h.hDmax i (by omega))
    have h2 := h.hK
    have h3 : 1 ≤ (Prm.L n p + 1) * 2 ^ n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h4 : 2 * (Prm.L n p + 1) * 2 ^ n = 2 * ((Prm.L n p + 1) * 2 ^ n) := by ring
    omega
  have hcard0 : Fintype.card (Fin (Prm.d₀ n) ⊕ Unit) ≤ 2 ^ Prm.K₁ n p := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have h1 := h.hDmax 0 (Nat.zero_le _)
    simp only [dimR] at h1
    have h2 := h.hK'
    have h3 := h.hL1
    omega
  have hτ0 := h.hτ₀
  have hLτ0 : 0 ≤ 2 * ((Prm.L n p : ℝ) + 1) ^ 2 * Prm.τ₀ n p := mul_nonneg (by positivity) hτ0
  have hδτ := h.hδτ
  have hδD := h.hδD
  have hτL := h.hτL
  have hδη := h.hδη
  have hη1 := h.hη1
  have hδ := h.hδ
  obtain ⟨hbZ9, hbZK⟩ := phase_bits (a := Prm.lam n p) (n := n) (K := Prm.KM n p) (D := Prm.D n p)
  refine qTree_good (L := Prm.L n p) (Q := Prm.Q n p) (prec := Prm.prec n p) (bB := Prm.bB n p)
    (bR := Prm.bR n p) (bZ := Prm.bZ n p) (K := Prm.KM n p) (P := Prm.P n p) (Dτ := Prm.Dτ n p)
    (εZ := (2 : ℝ) ^ n * ((4 : ℝ) ^ Prm.KM n p * (30 * (1 / 2) ^ Prm.bZ n p)))
    (τ₀ := Prm.τ₀ n p) (η := Prm.η n p) (ν := Prm.ν n p)
    h.hd0 h.hstep (by unfold Prm.prec; omega) (by unfold Prm.bB; omega)
    (angle_budget (Prm.D n p)).1 (angle_budget (Prm.D n p)).2 ?_ ?_ rfl h.hτ1 ?_ ?_ ?_ ?_
    (Prm.J n) le_rfl _ hUt _ hnorm'
  · -- the phase tables
    intro i hi z
    refine (phaseQ_err hbZ9 hbZK (Prm.P n p) z).trans ?_
    have hs : (Prm.s n (i + 1) : ℝ) ≤ 2 ^ n := by
      have h1 := (h.hstep i hi).2
      have h2 := h.hDmax (i + 1) (by omega)
      have h3 := Nat.div_le_self (dimR (Prm.d₀ n) (Prm.s n) (i + 1)) 128
      have : Prm.s n (i + 1) ≤ 2 ^ n := by omega
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  · -- `εZ ≤ 1/2`
    linarith
  · -- `L τ₀ < 1`
    have hLL : (Prm.L n p : ℝ) ≤ 2 * ((Prm.L n p : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ Prm.L n p := Nat.cast_nonneg _
      nlinarith
    have := mul_le_mul_of_nonneg_right hLL hτ0
    have := h.hτ3
    linarith
  · -- the column records
    intro i hi
    have hS := sqrt_budget (Q := Prm.Q n p) hδ (hcard i hi) h.hQ
    have hR : ((Prm.L n p : ℝ) + 1) ^ 2 * ((1 + (Prm.s n (i + 1) : ℝ) +
        (dimR (Prm.d₀ n) (Prm.s n) i : ℝ)) * (1 / 2 : ℝ) ^ Prm.bR n p) ≤
        (1 / 2) ^ Prm.D n p / 128 :=
      round_budget (a := Prm.lam n p) (D := Prm.D n p) h.hL2 (hsd i hi)
    nlinarith
  · -- the column records, the second budget
    intro i hi
    have hR : ((Prm.L n p : ℝ) + 1) ^ 2 * ((1 + (Prm.s n (i + 1) : ℝ) +
        (dimR (Prm.d₀ n) (Prm.s n) i : ℝ)) * (1 / 2 : ℝ) ^ Prm.bR n p) ≤
        (1 / 2) ^ Prm.D n p / 128 :=
      round_budget (a := Prm.lam n p) (D := Prm.D n p) h.hL2 (hsd i hi)
    nlinarith
  · -- the terminal records
    have hS := sqrt_budget (Q := Prm.Q n p) hδ hcard0 h.hQ
    show _ ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith

/-- **`oracle_synthesis_bit` with the operator-norm promise**: the same circuit data and the same
conclusion (diamond-norm error `2^{-p}`, workspace discarded) for every unitary `U` and every
dyadic input with `‖U_in - U‖ ≤ τ₀ 17^{-J}`. -/
theorem oracle_synthesis_bit_op (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.width n p + 1 - n)))
      (eR : ((Fin (Prm.width n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.width n p + 1 - n)))
      (C : OCirc (Fin (Prm.width n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.width n p + 1 ≤ 464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolIn n p →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (Prm.oracleBit n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  have h := Prm.ok n p
  have hν : 0 ≤ Prm.ν n p := by
    show 0 ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith [h.hδ, h.hτ₀]
  have hchain := levelSpecG_chain (J := Prm.J n) (L := Prm.L n p) (K₁ := Prm.K₁ n p)
    (K₂ := Prm.K₂ n p) (d₀ := Prm.d₀ n) (s := Prm.s n) h.hd0 h.hd0' (Nmax := 2 ^ n) h.hDmax
    (P := Prm.P n p) (M := Prm.M n p) (Q := Prm.Q n p) (B := Prm.B n p) (KM := Prm.KM n p) h.hP
    h.hNP h.hLP h.hM h.hL1 h.hLM h.hη hν h.hK h.hK' h.hrec h.hMK h.hδ
    (by have := h.hδτ; have : 0 ≤ 2 * ((Prm.L n p : ℝ) + 1) ^ 2 * Prm.τ₀ n p :=
      mul_nonneg (by positivity) h.hτ₀; linarith) h.hQ h.hBB (Prm.J n) le_rfl
  have hle : (1 / 2 : ℝ) ^ (p + 1) / 8 ≤ (1 / 2 : ℝ) ^ p / 4 := by
    rw [pow_succ]
    have : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
    nlinarith
  have hJ' := (hchain.mono (h.hacc.trans hle) le_rfl).reindex (Prm.topEquiv n).symm
  have hnK : n ≤ Prm.K₁ n p := by
    have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) h.hK'
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  have hm : n ≤ Prm.K₁ n p + Prm.K₂ n p + addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) + 1 := by
    omega
  obtain ⟨w₀, eR, C, hCU, hCq, hcR, hC⟩ := topBit_of_levelSpecG hJ' hm
  have hW : addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) ≤
      Nat.clog 2 (8 * (Prm.J n + 1) + 1) + n + Prm.w n p := by
    have e1 := addrW_le (J := Prm.J n) (m := n) hcR
    rw [Nat.mul_comm (Prm.J n + 1) 8] at e1
    exact e1
  have hwidth : Prm.width n p + 1 ≤
      464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) := by
    have e := h.hwidth
    show Prm.K₁ n p + Prm.K₂ n p + addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) + 1 ≤ _
    omega
  refine ⟨w₀, eR, C, hCU, hCq.le.trans (by have := h.hJ; omega), hwidth, fun U Uin hU' => ?_⟩
  have hf := hC U (Prm.qEval n p (Prm.inQC n p Uin))
    (qEval_goodTop_op n p U (Prm.inQC n p Uin) hU')
  have e : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e] at hf
  exact hf

/-- **`oracle_synthesis_bitX` with the operator-norm promise**: at most `4680 n + 106` queries to
`Prm.oracleBitX n p Uin` and diamond-norm error `2^{-p}` (workspace discarded) for every unitary
`U` and every dyadic input with `‖U_in - U‖ ≤ τ₀ 17^{-J}`. -/
theorem oracle_synthesis_bitX_op (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolIn n p →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_bit_op n p
  have hι := Prm.addrXP_injective n p
  have hX := Prm.widthX_eq n p
  have hn : n ≤ Prm.width n p + 1 := by
    have e := Fintype.card_congr eR
    simp only [Fintype.card_prod, card_word, ZMod.card, Fintype.card_unit, Fintype.card_fin,
      mul_one] at e
    by_contra h
    push Not at h
    have h0 : Prm.width n p + 1 - n = 0 := by omega
    rw [h0, pow_zero, mul_one, ← pow_succ] at e
    have h2 : 2 ^ (Prm.width n p + 1) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) h
    omega
  have hcard : Fintype.card (((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit) =
      2 ^ n * Fintype.card (Fin (2 ^ (Prm.widthX n p + 1 - n))) := by
    simp only [Fintype.card_prod, card_word, ZMod.card, Fintype.card_unit, Fintype.card_fin,
      mul_one]
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  have hWk : Fintype.card (Fin (2 ^ (Prm.width n p + 1 - n))) ≤
      Fintype.card (Fin (2 ^ (Prm.widthX n p + 1 - n))) := by
    simp only [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨eR', w₀', hT⟩ := transport_channel hι C eR w₀ hcard hWk
  refine ⟨w₀', eR', C.transport (Prm.addrXP n p), transport_isUnitary hι hCU,
    by rw [transport_queries]; exact hCq, by omega, fun U Uin hU => hT _ _ _ ?_⟩
  have hf : (Prm.oracleBitX n p Uin ∘ Prm.addrXP n p) = Prm.oracleBit n p Uin :=
    funext fun a => (Prm.oracleBit_eq_oracleBitX n p Uin a).symm
  rw [hf]
  exact hC U Uin hU

/-- **`oracle_synthesis_bit_cleanX` with the operator-norm promise**: clean workspace, operator
error and joint diamond-norm error `2^{-p}` for every unitary `U` and every dyadic input with
`‖U_in - U‖ ≤ τ₀ 17^{-J}`. -/
theorem oracle_synthesis_bit_cleanX_op (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolIn n p →
        ‖(C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  have h := Prm.ok n p
  have hν : 0 ≤ Prm.ν n p := by
    show 0 ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith [h.hδ, h.hτ₀]
  have hchain := levelSpecG_chain (J := Prm.J n) (L := Prm.L n p) (K₁ := Prm.K₁ n p)
    (K₂ := Prm.K₂ n p) (d₀ := Prm.d₀ n) (s := Prm.s n) h.hd0 h.hd0' (Nmax := 2 ^ n) h.hDmax
    (P := Prm.P n p) (M := Prm.M n p) (Q := Prm.Q n p) (B := Prm.B n p) (KM := Prm.KM n p) h.hP
    h.hNP h.hLP h.hM h.hL1 h.hLM h.hη hν h.hK h.hK' h.hrec h.hMK h.hδ
    (by have := h.hδτ; have : 0 ≤ 2 * ((Prm.L n p : ℝ) + 1) ^ 2 * Prm.τ₀ n p :=
      mul_nonneg (by positivity) h.hτ₀; linarith) h.hQ h.hBB (Prm.J n) le_rfl
  have hJ' := (hchain.mono h.hacc le_rfl).reindex (Prm.topEquiv n).symm
  have hnK : n ≤ Prm.K₁ n p := by
    have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) h.hK'
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  have hm : n ≤ Prm.K₁ n p + (Prm.K₂ n p + Prm.Kx n p) +
      addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) + 3 := by
    omega
  obtain ⟨w₀, eR, C, hCU, hCq, hcR, hC⟩ := topBitCleanX_of_levelSpecG hJ'
    (ext := gWord (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) (Prm.Kh n p) (Prm.bF n p))
    (fun w m => dot_gWord_maskX w m) hm
  have hW : addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) ≤
      Nat.clog 2 (8 * (Prm.J n + 1) + 1) + n + Prm.w n p := by
    have e1 := addrW_le (J := Prm.J n) (m := n) hcR
    rw [Nat.mul_comm (Prm.J n + 1) 8] at e1
    exact e1
  have hwidth : Prm.widthX n p + 3 ≤
      464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p := by
    have e := h.hwidth
    show Prm.K₁ n p + (Prm.K₂ n p + Prm.Kx n p) + addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) + 3 ≤ _
    omega
  refine ⟨w₀, eR, C, hCU, hCq.le.trans (by have := h.hJ; omega), hwidth, fun U Uin hU' => ?_⟩
  have hf : ‖(C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
        basisEmb (fun u => (u, w₀)) -
      basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ (p + 1) / 8) :=
    hC U (Prm.qEval n p (Prm.inQC n p Uin)) (qEval_goodTop_op n p U (Prm.inQC n p Uin) hU')
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
  have hα : (1 / 2 : ℝ) ^ (p + 1) / 8 ≤ (1 / 2 : ℝ) ^ p / 8 := by
    rw [pow_succ]; nlinarith
  have hs2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinj : Function.Injective fun u : Fin (2 ^ n) => (u, w₀) := fun u u' h => by
    simpa using h
  refine ⟨hf.trans ?_, ?_⟩
  · calc 2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ (p + 1) / 8) = Real.sqrt 2 / 8 * (1 / 2) ^ p := by
          rw [pow_succ]; ring
      _ ≤ 1 * (1 / 2) ^ p := by gcongr; linarith
      _ = (1 / 2) ^ p := one_mul _
  · have hV1 : ‖(C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
        basisEmb (fun u => (u, w₀))‖ ≤ 1 :=
      norm_le_one_of_isometry (isometry_mul_basisEmb (WCirc.submatrix_equiv_mem_unitaryGroup
        (OCirc.eval_mem_unitaryGroup _ hCU) eR.symm) hinj)
    have hV2 : ‖basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ 1 :=
      norm_mul_le_of_norm_le_one (norm_le_one_of_isometry (basisEmb_isometry hinj))
        (norm_le_one_of_mem_unitaryGroup U.2)
    exact global_cleaning_channel hV1 hV2 hp0 hf hα

/-- `oracle_synthesis_bitX_op` with the promise `tolIn/(2N)` in each real and imaginary coordinate
(the form of the manuscript, with `tolIn` in place of its `τ`). -/
theorem oracle_synthesis_bitX_coord (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tolIn n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tolIn n p / (2 * 2 ^ n)) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_bitX_op n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin (Prm.tolIn_of_coord n p _ Uin hU)⟩

/-- The statement of `oracle_synthesis_bitX` (promise `2^{-800(n+p+1)}` entrywise), from `oracle_synthesis_bitX_op`. -/
theorem oracle_synthesis_bitX_of_op (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_bitX_op n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin (Prm.tolIn_of_entry n p _ Uin hU)⟩

/-- `oracle_synthesis_bit_cleanX_op` with the promise `tolIn/(2N)` in each real and imaginary coordinate
(the form of the manuscript, with `tolIn` in place of its `τ`). -/
theorem oracle_synthesis_bit_cleanX_coord (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tolIn n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tolIn n p / (2 * 2 ^ n)) →
        ‖(C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_bit_cleanX_op n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin (Prm.tolIn_of_coord n p _ Uin hU)⟩

/-- The statement of `oracle_synthesis_bit_cleanX` (promise `2^{-800(n+p+1)}` entrywise), from `oracle_synthesis_bit_cleanX_op`. -/
theorem oracle_synthesis_bit_cleanX_of_op (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_bit_cleanX_op n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin (Prm.tolIn_of_entry n p _ Uin hU)⟩

end LinearQuerySynthesis
