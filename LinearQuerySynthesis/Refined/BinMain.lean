/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.BinExec
import LinearQuerySynthesis.Refined.BinConcrete
import LinearQuerySynthesis.EvalDyadic
import LinearQuerySynthesis.MainF

/-!
# The refined construction for `n` qubits and precision `p`

The parameters are those of the equal-register construction (`Prm`: the stages `J`, the truncation `L`, the label
width `K₁`, the interval size `Q`, the phase resolution `B`, the schedule `d_i`, `s_i = ⌊d_i/128⌋`,
the tolerances `η`, `δ`, `τ₀`, `ν` and the flagged preparations `Prm.famF` on record words of
`Prm.KW` bits). The phase grid is the binary grid `BGrid L m`, `m = max(1, n)`, and the stage
that eliminates `s` coordinates uses the labels `1, …, s` of `𝔽_{2^m}` (`PrmB.Kf`).

* `PrmB.Tree`, `PrmB.GoodTop`: the evaluator outputs and their tolerances at the top.
* **`refined_synthesis_good`**: one oracle circuit `C` (at most `4680 n + 106` Boolean queries) and
  a map `F` from evaluator outputs to Boolean oracles such that for every unitary `U` and every
  output `o` meeting the tolerances for `U`, the channel of `C[F o]` is within diamond norm
  `2^{-p}` of `ρ ↦ U ρ U†`.
* `PrmB.qEval`: the mathematical evaluator specification of the refined construction (`noncomputable
  def`, using the complex Cholesky solve with the one-pass row selection of Lemma B.1 and binary-phase
  column records; the separate binary erasure-record family `RR` is discharged by `PrmB.RR_good`;
  the raw-address Boolean oracle circuit for `PrmB.oracleBit` is `AddrM.oracleCircR` at `Refined/AddrMainR.lean:158`,
  while the direct-wire circuits `WireM.oracleCircW` / `WireD.oracleCircD` serve `OW.oracleBitWire` / `OWA.oracleBitWireA`);
  **`PrmB.qEval_goodTop`**: for every supplied Gaussian-rational matrix within `2^{-800(n+p+1)}` of `U` entrywise,
  its output meets the column and terminal tolerances along every addressed history.
* **`refined_synthesis_dyadic`**: the circuit of `refined_synthesis_good` with the oracle
  `F (PrmB.qEval Uq)` implements `U` to diamond-norm error `2^{-p}`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix Exec

namespace PrmB

variable (n p : ℕ)

/-- The label codes of the refined stages: the labels `1, …, s` of `𝔽_{2^m}`, `m = max(1, n)`. -/
def Kf (s : ℕ) : Code (Fld n) s (fieldDeg n) := gfCode n s

/-- The evaluator outputs of the refined construction for `n` qubits and precision `p`. -/
abbrev Tree : Type := EvalTree (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (Prm.J n)

/-- **The tolerances at the top** of the refined construction. -/
def GoodTop (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (o : Tree n p) : Prop :=
  Good (Prm.Q n p) (Prm.B n p) (Prm.η n p) (Prm.ν n p) (Kf n) (Prm.d₀ n) (Prm.s n) (Prm.J n)
    (Prm.toTop n U) o

/-- The erasure records of a refined stage that eliminates `s` coordinates. -/
def RR (s k : ℕ) (t : BGrid (Prm.L n p) (fieldDeg n) × (Fin (Prm.L n p + 1) × Fin k)) :
    Recs (TgR (Prm.L n p) s (Fin k)) :=
  rowRecsB (s := s) (Kf n s) (Prm.Q n p) t

/-- The register width of the refined circuit. -/
def w : ℕ :=
  4 * Prm.K₁ n p + 2 * Prm.KW n p + 1 +
    Prm.J n * (6 * Prm.K₁ n p + 4 * Prm.KW n p + 1 + bgridBits (Prm.L n p) (fieldDeg n))

/-- The bits of the phase tables on the binary grid. -/
def bZ : ℕ := Prm.D n p + n + 2 * estar (Prm.L n p) + 2 * Prm.lam n p + 20

/-- **The mathematical evaluator specification of the refined construction** (`noncomputable def`,
using the complex Cholesky solve): `qTreeB` with the one-pass row selection of Lemma B.1 and the
parameters of `Prm`, on a supplied Gaussian-rational matrix. -/
noncomputable def qEval (Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC) : Tree n p :=
  qTreeB (L := Prm.L n p) RowSelector.onePass (Prm.Q n p) (Prm.prec n p) (Prm.bB n p)
    (Prm.bR n p) (bZ n p) (Prm.Dτ n p) (Kf n) (Prm.d₀ n) (Prm.ok n p).hd0 (Prm.s n) (Prm.J n)
    (Prm.toTopQ n Uq)

theorem s_lt {i : ℕ} (hi : i + 1 ≤ Prm.J n) : Prm.s n (i + 1) < 2 ^ fieldDeg n := by
  have h := Prm.ok n 0
  have hs := (h.hstep i (by omega)).2
  have hd := h.hDmax (i + 1) hi
  have h1 : Prm.s n (i + 1) < 2 ^ n := by
    rw [hs]
    have h0 : 0 < 2 ^ n := by positivity
    calc dimR (Prm.d₀ n) (Prm.s n) (i + 1) / 128 ≤ 2 ^ n / 128 := Nat.div_le_div_right hd
      _ < 2 ^ n := Nat.div_lt_self h0 (by norm_num)
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 n))

theorem Kf_valid {i : ℕ} (hi : i + 1 ≤ Prm.J n) : (Kf n (Prm.s n (i + 1))).Valid :=
  gfCode_valid (s_lt n hi)

theorem RR_good {i : ℕ} (hi : i + 1 ≤ Prm.J n)
    (t : BGrid (Prm.L n p) (fieldDeg n) × (Fin (Prm.L n p + 1) × Fin (dimR (Prm.d₀ n) (Prm.s n) i))) :
    (RR n p (Prm.s n (i + 1)) (dimR (Prm.d₀ n) (Prm.s n) i) t).Valid (Prm.Q n p) (Prm.B n p) ∧
      ∑ y, ‖recAmp (Prm.Q n p) (Prm.B n p) (RR n p (Prm.s n (i + 1)) (dimR (Prm.d₀ n) (Prm.s n) i) t) y -
        rowState (s := Prm.s n (i + 1)) (Kf n (Prm.s n (i + 1))) t y‖ ^ 2 ≤ (Prm.η n p / 8) ^ 2 := by
  have h := Prm.ok n p
  have hcard : Fintype.card (TgR (Prm.L n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i))) ≤
      2 ^ Prm.K₁ n p := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have hd := h.hDmax (i + 1) hi
    simp only [dimR] at hd
    have := h.hK'
    omega
  have hδ8 : Prm.δ n p ≤ Prm.η n p / 8 := by
    have := h.hδη; have := h.hη; linarith
  exact rowRecsB_good (B := Prm.B n p) (NeZero.pos _) h.hδ hδ8 (q_bound h.hδ hcard h.hQ) t

end PrmB

/-- **The refined construction for any evaluator meeting the tolerances**. For every `n` and `p`
there is one oracle circuit `C` (fixed gates, at most `4680 n + 106` Boolean queries), a splitting
of its register into the data register and a workspace with clean state `w₀`, and a map `F` from
evaluator outputs to Boolean oracles, such that for **every** unitary `U` on `n` qubits and
**every** evaluator output `o` meeting the tolerances `PrmB.GoodTop n p U o`, the channel of
`C[F o]` (workspace discarded) is within diamond norm `2^{-p}` of `ρ ↦ U ρ U†`. -/
theorem refined_synthesis_good (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : PrmB.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (Prm.K₁ n p + Prm.KW n p + Nat.clog 2 (8 * (Prm.J n + 1) + 1) + (n + PrmB.w n p) + 1) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ o : PrmB.Tree n p,
        PrmB.GoodTop n p (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) o →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F o)).submatrix eR.symm eR.symm * basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  have h := Prm.ok n p
  have hν : 0 ≤ Prm.ν n p := by
    show 0 ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith [h.hδ, h.hτ₀]
  have hchain := levelSpecG_chain (J := Prm.J n) (L := Prm.L n p) (K₁ := Prm.K₁ n p)
    (KW := Prm.KW n p) (Prm.famF n p) (𝔽 := Fld n) (nR := fieldDeg n) (d₀ := Prm.d₀ n)
    (s := Prm.s n) h.hd0 h.hd0' (Nmax := 2 ^ n) h.hDmax (PrmB.Kf n)
    (fun i hi => PrmB.Kf_valid n hi) h.hL1 h.hη hν h.hK h.hK' (Prm.two_Q_le n p)
    (PrmB.RR n p) (fun i hi t => PrmB.RR_good n p hi t) (Prm.J n) le_rfl
  have hle : (1 / 2 : ℝ) ^ (p + 1) / 8 ≤ (1 / 2 : ℝ) ^ p / 4 := by
    rw [pow_succ]
    have : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
    nlinarith
  have hJ' := (hchain.mono (h.hacc.trans hle) le_rfl).reindex (Prm.topEquiv n).symm
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  obtain ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, hC⟩ := top_of_levelSpecG hJ'
  rw [Nat.clog_pow 2 n (by norm_num)] at hCw
  refine ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, by have := h.hJ; omega, ?_,
    fun U o ho => ?_⟩
  · refine hCw.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    unfold PrmB.w
    omega
  · have hf := hC U o ho
    have e : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
    rw [e] at hf
    exact hf

/-- **The mathematical evaluator specification `PrmB.qEval` meets the tolerances**: for a unitary
`U` on `n` qubits and a supplied Gaussian-rational matrix `Uq` whose entries are within
`2^{-800(n+p+1)}` of those of `U`, the output of `PrmB.qEval` is good for `U`: at every stage, for
the exact matrix along the permutations chosen by the one-pass selector, and at every point of the
binary grid along every history. -/
theorem PrmB.qEval_goodTop (n p : ℕ) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    (hU' : ∀ i j, ‖QC.toC (Uq i j) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    PrmB.GoodTop n p (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (PrmB.qEval n p Uq) := by
  have h := Prm.ok n p
  -- the input at the top
  have hnorm : ‖cm Uq - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      (1 / 2 : ℝ) ^ (799 * (n + p + 1)) :=
    entry_tol fun i j => by rw [Matrix.sub_apply]; exact hU' i j
  have htop : cm (Prm.toTopQ n Uq) - Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      (cm Uq - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix (Prm.topEquiv n)
        (Prm.topEquiv n) := by
    ext i j; rfl
  have hnorm' : ‖cm (Prm.toTopQ n Uq) - Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.τ₀ n p * (1 / 17) ^ Prm.J n := by
    rw [htop]
    exact ((norm_submatrix_le _ (Prm.topEquiv n).injective (Prm.topEquiv n).injective).trans
      hnorm).trans h.htol17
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
  have hZ : ((Prm.L n p : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ n * ((4 : ℝ) ^ estar (Prm.L n p) *
      (30 * (1 / 2) ^ PrmB.bZ n p))) ≤ (1 / 2) ^ Prm.D n p / 128 :=
    phase_budget (a := Prm.lam n p) (D := Prm.D n p) (K := estar (Prm.L n p)) h.hL2
  have hL1 : (1 : ℝ) ≤ ((Prm.L n p : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ Prm.L n p := Nat.cast_nonneg _
    nlinarith
  have hεZ0 : (0 : ℝ) ≤ (2 : ℝ) ^ n * ((4 : ℝ) ^ estar (Prm.L n p) *
      (30 * (1 / 2) ^ PrmB.bZ n p)) := by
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
  obtain ⟨hbZ9, hbZK⟩ := phase_bits (a := Prm.lam n p) (n := n) (K := estar (Prm.L n p))
    (D := Prm.D n p)
  refine qTreeB_good (L := Prm.L n p) (nR := fieldDeg n) RowSelector.onePass (PrmB.Kf n)
    (Q := Prm.Q n p) (prec := Prm.prec n p) (bB := Prm.bB n p) (bR := Prm.bR n p)
    (bZ := PrmB.bZ n p) (Dτ := Prm.Dτ n p)
    (εZ := (2 : ℝ) ^ n * ((4 : ℝ) ^ estar (Prm.L n p) * (30 * (1 / 2) ^ PrmB.bZ n p)))
    (τ₀ := Prm.τ₀ n p) (η := Prm.η n p) (ν := Prm.ν n p)
    h.hd0 h.hstep (by unfold Prm.prec; omega) (by unfold Prm.bB; omega)
    (angle_budget (Prm.D n p)).1 (angle_budget (Prm.D n p)).2 ?_ ?_ rfl h.hτ1 ?_ ?_ ?_ ?_
    (Prm.J n) le_rfl _ hUt _ hnorm'
  · -- the phase tables
    intro i hi z
    refine (phaseQB_err hbZ9 hbZK (PrmB.Kf n (Prm.s n (i + 1))) z).trans ?_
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

/-- **The refined construction with its mathematical evaluator specification**. The oracle circuit `C`
and the map `F` of `refined_synthesis_good`, fed with the output of the `noncomputable` evaluator
specification `PrmB.qEval n p Uq` on any Gaussian-rational matrix `Uq` whose entries are within
`2^{-800(n+p+1)}` of those of the unitary `U`, implement `ρ ↦ U ρ U†` to diamond-norm error
`2^{-p}` (for admissible dyadic matrices `Uin : Matrix _ _ (DyC (Prm.inExp n p))` under `AddrP.Adm n p Uin`,
the raw-address Boolean oracle `PrmB.oracleBit n p Uin` is matched by `AddrM.oracleCircR` at `Refined/AddrMainR.lean:158`,
while `WireM.oracleCircW` / `WireD.oracleCircD` serve the direct-wire endpoints `OW.oracleBitWire` / `OWA.oracleBitWireA`). -/
theorem refined_synthesis_dyadic (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : PrmB.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (Prm.K₁ n p + Prm.KW n p + Nat.clog 2 (8 * (Prm.J n + 1) + 1) + (n + PrmB.w n p) + 1) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC,
        (∀ i j, ‖QC.toC (Uq i j) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F (PrmB.qEval n p Uq))).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, hC⟩ := refined_synthesis_good n p
  exact ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, fun U Uq hU' =>
    hC U _ (PrmB.qEval_goodTop n p U Uq hU')⟩

end Bin

end Refined

end LinearQuerySynthesis
