/- Supporting definitions and lemmas (`xgiv_small_impl`, `xgivP_impl`, `xurow_small_impl`, `xtrm_urow_impl`). -/
import LinearQuerySynthesis.Consistency.GenA2ExDefs

/-! ## Theorem A.2, explicit chain: explicit-definition terminal Givens lemmas corresponding to `Refined.TrmW4` -/

/-!
Re-proves `xgivP_impl`, `xgiv_small_impl`, `xtrm_urow_impl`, and `xurow_small_impl` under the explicit definitions of `Ex.Defs`.
-/

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace Explicit

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin

section EqT

end EqT

section TProg

variable (K₁ k : ℕ)

variable {K₁ k}

end TProg

section SProg

variable (K₁ k r : ℕ) (A B : ℤ)

variable {K₁ k r A B}

end SProg

section Labels

variable {d L : ℕ} [NeZero d]

end Labels

section GvReg

variable (K₁ r : ℕ)

variable {d L : ℕ} [NeZero d]

variable {K₁ r}

end GvReg

section Exch

variable (d L r : ℕ) [NeZero d] (k : ℕ)

variable {d L r k}

variable {K₁ : ℕ}

end Exch

section Sel

variable {d L r K₁ : ℕ} [NeZero d] (k : ℕ)

end Sel

section Rot

variable {d L r K₁ : ℕ} [NeZero d] (k : ℕ)

/-- **One Givens rotation on the small register, within `8·2^{-r}`**, with the computed coefficients
`GenA2.gvAE r d k`, `GenA2.gvBE r d k` (bounds `GenA2.gvE_ok`). -/
theorem xgiv_small_impl (hI : d + L ≤ 2 ^ K₁) (hk : k + 1 < d) :
    Impl (gvE K₁ r hI) (gvC (K₁ := K₁) (r := r) k (GenA2.gvAE r d k) (GenA2.gvBE r d k)).eval
      (twoLevel (labelK d L k) (labelK d L (k + 1)) (ryM (givensAngle d k))) (8 * (1 / 2 ^ r)) := by
  obtain ⟨hA, hB, hcA, hsB⟩ := GenA2.gvE_ok hk r
  have hne : labelK d L k ≠ labelK d L (k + 1) := labelK_ne d L (by omega) hk (by omega)
  have hE := enum_eq_iff (L := L) (show k < d by omega)
  have hW1 : ‖gadW r (2 ^ r) 0 * Gadget.port r - Gadget.port r * (1 : Matrix (ZMod 2) (ZMod 2) ℂ)‖ ≤
      8 * (1 / 2 ^ r) := by
    have h1 := gadW_clean (r := r) (a := 2 ^ r) (b := 0) (c := 1) (s := 0) (by simp) (by simp)
      (by norm_num) (by simp) (by simp)
    rwa [rotD_one_zero] at h1
  refine Impl.gad_clean (EZ' := gvXE K₁ r hI) (fun z => rfl) (gvSw d L r hk) (gvSwF_invol hk)
    (fun ρ => gadW r (gvSelA (r := r) k (GenA2.gvAE r d k) ρ) (gvSelB k (GenA2.gvBE r d k) ρ))
    (gvM_impl k hI hk hA hB) (piP (labelK d L k) (labelK d L (k + 1)))
    (piP_injective _ _) (fun z => ?_)
    (fun ρ => if ρ = labelK d L k then
      Gadget.rotD (Real.cos (givensAngle d k / 2)) (Real.sin (givensAngle d k / 2)) (PK.mat .y)
      else 1)
    (twoLevel (labelK d L k) (labelK d L (k + 1)) (ryM (givensAngle d k))) (fun z₁ z₂ => ?_)
    (fun z t hz => ?_) (by positivity) (fun ρ => ?_)
  · show gvSwF d L r k (z, (Gadget.u0 r, 0, 0)) = gEmb (piP (labelK d L k) (labelK d L (k + 1))) z
    by_cases hz : z = labelK d L (k + 1)
    · subst hz
      rw [gvSwF_hi]
      simp [gEmb, piP]
    · rw [gvSwF_other (fun h => hz h.1) (fun h => absurd h.2 (by decide))]
      simp [gEmb, piP, hz]
  · rw [ryM_eq_rotD, twoLevel_eq_blocks hne]
  · rcases zmod_two_cases t with rfl | rfl
    · by_cases hzj : z = labelK d L (k + 1)
      · exact absurd (by simp [piP, hzj, hne]) (hz (labelK d L k))
      · exact absurd (by simp [piP, hzj]) (hz z)
    · by_cases hzj : z = labelK d L (k + 1)
      · exact absurd (by simp [piP, hzj]) (hz (labelK d L (k + 1)))
      · by_cases hzi : z = labelK d L k
        · exact absurd (by simp [piP, hzi, hne]) (hz (labelK d L (k + 1)))
        · simp [piP, hzj, hzi]
  · by_cases hρ : ρ = labelK d L k
    · have hρk : ((Enum.equiv ρ : Fin (Enum.card (Fin d ⊕ Fin L))) : ℕ) = k := (hE ρ).2 hρ
      have ea : gvSelA (r := r) k (GenA2.gvAE r d k) ρ = GenA2.gvAE r d k := by
        unfold gvSelA; rw [ite_eq_left hρk]
      have eb : gvSelB k (GenA2.gvBE r d k) ρ = GenA2.gvBE r d k := by
        unfold gvSelB; rw [ite_eq_left hρk]
      rw [ea, eb, ite_eq_left hρ]
      exact gadW_clean hA hB (Real.cos_sq_add_sin_sq _) hcA hsB
    · have hρk : ¬ ((Enum.equiv ρ : Fin (Enum.card (Fin d ⊕ Fin L))) : ℕ) = k :=
        fun e => hρ ((hE ρ).1 e)
      have ea : gvSelA (r := r) k (GenA2.gvAE r d k) ρ = 2 ^ r := by
        unfold gvSelA; rw [ite_eq_right hρk]
      have eb : gvSelB k (GenA2.gvBE r d k) ρ = 0 := by
        unfold gvSelB; rw [ite_eq_right hρk]
      rw [ea, eb, ite_eq_right hρ]
      exact hW1

end Rot

section Prod

variable {d L : ℕ} [NeZero d] (K₁ r : ℕ)

/-- **The product of the first `n` Givens rotations, within `n·8·2^{-r}`.** -/
theorem xgivP_impl (hI : d + L ≤ 2 ^ K₁) :
    ∀ n, n + 1 ≤ d → Impl (gvE K₁ r hI) (gvPC d K₁ r n).eval (givensU d L n)
      (n * (8 * (1 / 2 ^ r)))
  | 0, _ => by
    show Impl (gvE K₁ r hI) (ECirc.eval []) 1 ((0 : ℕ) * (8 * (1 / 2 ^ r)))
    rw [ECirc.eval_nil, Nat.cast_zero, zero_mul]
    exact Impl.of_eq (by rw [Matrix.one_mul, Matrix.mul_one])
  | n + 1, hn => by
    have h := Impl.append (xgivP_impl hI n (by omega)) (xgiv_small_impl n hI (by omega))
      (norm_le_one_of_mem_unitaryGroup (givensU_mem d L n (by omega)))
    rw [givensU, Nat.cast_succ, add_mul, one_mul (8 * (1 / 2 ^ r) : ℝ)]
    exact h

/-- **The adjoint uniform row on the small register, within `(d - 1)·8·2^{-r}`.** -/
theorem xurow_small_impl (hI : d + L ≤ 2 ^ K₁) :
    Impl (gvE K₁ r hI) (gvPC d K₁ r (d - 1)).adj.eval (uRowGateE d L)ᴴ
      ((d - 1 : ℕ) * (8 * (1 / 2 ^ r))) :=
  (xgivP_impl K₁ r hI (d - 1) (by have := NeZero.pos d; omega)).adj_circ (uRowGateE_mem d L)

end Prod

section Term

variable {K₁ q Kh r β : ℕ} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L) {PT : Type*}
  [Fintype PT] [DecidableEq PT]

/-- **The adjoint uniform row of the terminal, within `(d - 1)·8·2^{-r}`**: the reversed Givens
product on the index and the pool. -/
theorem xtrm_urow_impl (pg : GvP K₁ r ↪ PT) :
    Impl (encPool (tXE h) PT) (((gvPC d K₁ r (d - 1)).adj).map (ιGv K₁ q Kh β pg)).eval
      (liftR (uRowGateE d L)ᴴ : Matrix (TRX K₁ q Kh r β d L) (TRX K₁ q Kh r β d L) ℂ)
      ((d - 1 : ℕ) * (8 * (1 / 2 ^ r))) := by
  have hs := Impl.sub (Equiv.refl (TRX K₁ q Kh r β d L)) (ιGv K₁ q Kh β pg)
    (EZ := gvE K₁ r h.hI) (E := encPool (tXE h) PT) (Sum.inl 0) (tw₀X (IvC.fw₀ r))
    (xurow_h1 h pg) (xurow_h2 h pg) (xurow_small_impl K₁ r h.hI)
  rwa [Equiv.coe_refl, Matrix.submatrix_id_id, ← liftR_eq_kron] at hs

end Term

end Explicit

end RS

end Refined

end LinearQuerySynthesis
