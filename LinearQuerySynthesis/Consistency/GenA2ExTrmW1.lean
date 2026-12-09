/- Supporting definitions and lemmas (`xtrm_port_test`, `xtrm_refl_diag`, `xtrm_refl_impl`, `xtrm_nrefl_impl`). -/
import LinearQuerySynthesis.Consistency.GenA2ExDefs

/-! ## Theorem A.2, explicit chain: explicit-definition terminal reflection lemmas corresponding to `Refined.TrmW1` -/

/-!
Re-proves `xtrm_nrefl_impl`, `xtrm_port_test`, `xtrm_refl_diag`, and `xtrm_refl_impl` under the explicit definitions of `Ex.Defs`.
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

open Matrix SLC Elem PrepX PrepG PrepGW Bin

section Reg

variable (K₁ q Kh r β : ℕ)

variable {K₁ q Kh r β} {d L : ℕ} [NeZero d]

variable (h : TOK (ppW K₁ q Kh r β) d L) {PT : Type*} [Fintype PT] [DecidableEq PT]

end Reg

section Prep

variable (K₁ q Kh r β : ℕ) (PT : Type*)

variable {K₁ q Kh r β PT} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L) [Fintype PT]
  [DecidableEq PT]

end Prep

section Swap

variable {K₁ q Kh r β : ℕ} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L) {PT : Type*}
  [Fintype PT] [DecidableEq PT]

end Swap

section Refl

variable {K₁ q Kh r β : ℕ} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L) {PT : Type*}
  [Fintype PT] [DecidableEq PT]

theorem xtrm_port_test (y : TRX K₁ q Kh r β d L) :
    tPortPX d y ↔ (∀ i, (encPool (tXE h) PT).enc y (ιWkX K₁ q Kh r β PT i) = 0) ∧
      (Enum.equiv y.1 : ℕ) < d := by
  have e : (∀ i, (encPool (tXE h) PT).enc y (ιWkX K₁ q Kh r β PT i) = 0) ↔
      y.2 = tw₀X (IvC.fw₀ r) := by
    rw [← twXE_eq_zero_iff h]
    constructor
    · intro hz w
      have := hz (equivFinE _ w)
      rwa [ιWkX_apply, Equiv.symm_apply_apply, tx_work] at this
    · intro hz i
      exact hz _
  rw [e]

theorem xtrm_refl_diag (pa : LX.LPtA (nWTX K₁ q Kh r β) K₁ ↪ PT) (neg : Bool) :
    Impl (encPool (tXE h) PT) (trCX K₁ q Kh r β d PT pa neg).eval
      (diagonal fun y : TRX K₁ q Kh r β d L => sgn (if neg then (if tPortPX d y then 0 else 1)
        else (if tPortPX d y then 1 else 0))) 0 :=
  LX.Impl.of_lportTest (E := encPool (tXE h) PT) (D := d)
    (ιz := ιWkX K₁ q Kh r β PT) (ιb := ιIdxTX K₁ q Kh r β PT) (hzb := ιWkX_ne_idx)
    (pa := ⟨fun a => .inr (pa a), fun a b e => by simpa using e⟩)
    (fb := fun y : TRX K₁ q Kh r β d L => (Enum.equiv y.1 : ℕ))
    (tPortX (IvC.fw₀ r) (0 : Fin d)) h.hX
    (fun a => ⟨fun i e => by rw [ιWkX_apply] at e; simp at e, fun j e => by simp [ιIdxTX] at e⟩)
    (fun y a => rfl) (fun y => (Enum.equiv y.1).2.trans_le h.hIdx) (fun y j => rfl) (tPortPX d)
    (xtrm_port_test h) neg

/-- **The reflection about the terminal data port, exactly.** -/
theorem xtrm_refl_impl (pa : LX.LPtA (nWTX K₁ q Kh r β) K₁ ↪ PT) :
    Impl (encPool (tXE h) PT) (trCX K₁ q Kh r β d PT pa false).eval
      (1 - (2 : ℂ) • (basisEmb (tPortX (d := d) (L := L) (K₁ := K₁) (KW := CoefW.KW q Kh r β)
        (Q := 2 ^ q) (IvC.fw₀ r)) * (basisEmb (tPortX (d := d) (L := L) (K₁ := K₁)
          (KW := CoefW.KW q Kh r β) (Q := 2 ^ q) (IvC.fw₀ r)))ᴴ)) 0 := by
  rw [refl_eq_diagonal (tPortX_injective _) (tPortPX d) tPortPX_iff]
  exact xtrm_refl_diag h pa false

/-- **The negated reflection about the terminal data port, exactly.** -/
theorem xtrm_nrefl_impl (pa : LX.LPtA (nWTX K₁ q Kh r β) K₁ ↪ PT) :
    Impl (encPool (tXE h) PT) (trCX K₁ q Kh r β d PT pa true).eval
      (-(1 - (2 : ℂ) • (basisEmb (tPortX (d := d) (L := L) (K₁ := K₁) (KW := CoefW.KW q Kh r β)
        (Q := 2 ^ q) (IvC.fw₀ r)) * (basisEmb (tPortX (d := d) (L := L) (K₁ := K₁)
          (KW := CoefW.KW q Kh r β) (Q := 2 ^ q) (IvC.fw₀ r)))ᴴ))) 0 := by
  rw [neg_refl_eq_diagonal (tPortX_injective _) (tPortPX d) tPortPX_iff]
  exact xtrm_refl_diag h pa true

end Refl

end Explicit

end RS

end Refined

end LinearQuerySynthesis
