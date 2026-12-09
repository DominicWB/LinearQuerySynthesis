/- Supporting definitions and lemmas (`xatt_small_impl`, `xtrm_att_impl`). -/
import LinearQuerySynthesis.Consistency.GenA2ExDefs

/-! ## Theorem A.2, explicit chain: explicit-definition terminal attenuation lemmas corresponding to `Refined.TrmW3` -/

/-!
Re-proves `xatt_small_impl` and `xtrm_att_impl` under the explicit definitions of `Ex.Defs`.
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

section Cst

variable (r : ℕ)

variable {r}

end Cst

section AttReg

variable (r : ℕ)

variable {r}

variable (r)

/-- **The attenuation on the small register, within `8·2^{-r}`**, with the computed coefficients
`GenA2.attAE r d`, `GenA2.attBE r d` of the terminal attenuation `termAtt d` (bounds `GenA2.attE_ok`
in place of `RefP.round_ok`). -/
theorem xatt_small_impl {d : ℕ} (hd : 1 ≤ d) (hd' : d < 256) :
    Impl (atE r) (atC r (GenA2.attAE r d) (GenA2.attBE r d)).eval (attGateE (termAtt d))
      (8 * (1 / 2 ^ r)) := by
  obtain ⟨hA, hB, hcA, hsB⟩ := GenA2.attE_ok hd hd' r
  refine Impl.gad_clean (EZ' := atXE r) (fun z => rfl) (atSw r) (atSw_invol r)
    (fun _ => gadW r (GenA2.attAE r d) (GenA2.attBE r d)) (atM_impl r hA hB)
    (fun z => (false, bz z)) (fun z z' e => bz.injective (congrArg Prod.snd e)) (fun z => ?_)
    (fun _ => Gadget.rotD (Real.cos (Real.arccos (termAtt d))) (Real.sin (Real.arccos (termAtt d)))
      (PK.mat .y))
    (attGateE (termAtt d)) (fun z₁ z₂ => ?_) (fun z t h => (h (bz.symm t) (by simp)).elim)
    (by positivity) (fun _ => gadW_clean hA hB (Real.cos_sq_add_sin_sq _) hcA hsB)
  · show (bz.symm 0, (Gadget.u0 r, 0, bz z)) = (false, (Gadget.u0 r, 0, bz z))
    rfl
  · show attGateE (termAtt d) z₁ z₂ = if false = false then _ else 0
    rw [ite_eq_left rfl, attGateE_eq_rotD, submatrix_apply]
end AttReg

section Term

variable {K₁ q Kh r β : ℕ} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L) {PT : Type*}
  [Fintype PT] [DecidableEq PT]

/-- **The attenuation of the terminal, within `8·2^{-r}`**: the attenuation circuit with the
computed coefficients on the flag and the pool. -/
theorem xtrm_att_impl (pt : AtP r ↪ PT) (hd' : d < 256) :
    Impl (encPool (tXE h) PT)
      ((atC r (GenA2.attAE r d) (GenA2.attBE r d)).map (ιAt K₁ q Kh β pt)).eval
      ((ctrl fun _ : ExtAX d L K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r) =>
        attGateE (termAtt d)).submatrix eAX eAX) (8 * (1 / 2 ^ r)) := by
  have hs := Impl.sub (eAtX (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β) (d := d) (L := L))
    (ιAt K₁ q Kh β pt) (EZ := atE r) (E := encPool (tXE h) PT) false
    (eAX (Sum.inl 0, tw₀X (IvC.fw₀ r))).1 (xatt_h1 h pt) (xatt_h2 h pt)
    (xatt_small_impl r NeZero.one_le hd')
  rwa [kron_submatrix_comm] at hs
end Term

end Explicit

end RS

end Refined

end LinearQuerySynthesis
