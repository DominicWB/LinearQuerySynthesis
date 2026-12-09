/- Supporting definitions and lemmas (`length_gvPC_le`, `gates_tUnOpsX_le`, `gates_trmOpsX_le`, `xtrm_un_wimpl`, `xtrm_wimpl`). -/
import LinearQuerySynthesis.Consistency.GenA2ExDefs
import LinearQuerySynthesis.Consistency.GenA2ExTrmW1
import LinearQuerySynthesis.Consistency.GenA2ExTrmW3
import LinearQuerySynthesis.Consistency.GenA2ExTrmW4

/-! ## Theorem A.2, explicit chain: explicit-definition terminal assembly lemmas corresponding to `Refined.TrmW5` -/

/-!
Re-proves `gates_tUnOpsX_le`, `gates_trmOpsX_le`, `length_gvPC_le`, `xtrm_un_wimpl`, and `xtrm_wimpl` under the explicit definitions of `Ex.Defs`.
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

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

section Pool

variable (K₁ q Kh r β : ℕ)

end Pool

section Ops

variable (K₁ q Kh r β d : ℕ) [NeZero d] {T : Type*}

end Ops

section Gates

variable {K₁ q Kh r β : ℕ}

theorem length_gvPC_le (d : ℕ) : ∀ n, (gvPC d K₁ r n).length ≤ n * gvRB K₁ r
  | 0 => by simp [gvPC]
  | n + 1 => by
    have h1 := length_gvPC_le d n
    have h2 := length_gvC_le (K₁ := K₁) (r := r) n (GenA2.gvAE r d n) (GenA2.gvBE r d n)
    rw [gvPC, List.length_append, Nat.succ_mul]
    omega

theorem gates_tUnOpsX_le (d : ℕ) [NeZero d] {T : Type*} (t₁ t₂ : T) :
    EOps.gates (tUnOpsX K₁ q Kh r β d t₁ t₂) ≤ tUnGX K₁ q Kh r β d := by
  unfold tUnOpsX tPrepOpsX
  simp only [EOps.gates_append, EOps.gates_ofCirc, EOps.gates_map, ECirc.length_map,
    ECirc.length_adj]
  have h1 := gates_pOpsW_le (tpPrX K₁ q Kh r β) (WT := MixW K₁ 0)
    (LX.lpMixC (ppW K₁ q Kh r β) K₁ 0 (tLX K₁) (Enum.card Unit)
      (Enum.card ((Fin d × Unit) × Bool)) (tpMxX K₁ q Kh r β)) t₁ t₂
  have h2 := LX.length_lpMixC_le (ppW K₁ q Kh r β) K₁ 0 (tLX K₁) (Enum.card Unit)
    (Enum.card ((Fin d × Unit) × Bool)) (tpMxX K₁ q Kh r β)
  have h3 := length_gvPC_le (K₁ := K₁) (r := r) d (d - 1)
  have h4 := length_atC_le (r := r) (GenA2.attAE r d) (GenA2.attBE r d)
  have h5 := LX.length_lbinSwapC_le (W := TWrX K₁ q Kh r β ⊕ TPoolX K₁ q Kh r β) d
    (ιOutX K₁ q Kh r β (TPoolX K₁ q Kh r β)) (ιIdxTX K₁ q Kh r β (TPoolX K₁ q Kh r β))
    ιOutX_ne_ιIdxTX ⟨fun a => .inr (tpBsX K₁ q Kh r β a), fun a b e => by simpa using e⟩
  unfold tswCX
  unfold tUnGX
  omega

theorem gates_trmOpsX_le (d : ℕ) [NeZero d] {T : Type*} (t₁ t₂ : T) :
    ∀ n, EOps.gates (trmOpsX K₁ q Kh r β d t₁ t₂ n) ≤
      (2 * n + 1) * tUnGX K₁ q Kh r β d + n * trPB K₁ q Kh r β
  | 0 => by
    have h := gates_tUnOpsX_le (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β) d t₁ t₂
    simpa [trmOpsX] using h
  | n + 1 => by
    have h0 := gates_trmOpsX_le d t₁ t₂ n
    have h1 := gates_tUnOpsX_le (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β) d t₁ t₂
    have hr : ∀ b, (trCX K₁ q Kh r β d (TPoolX K₁ q Kh r β) (tpPtX K₁ q Kh r β) b).length ≤
        LX.lportB (nWTX K₁ q Kh r β) K₁ := fun b => by
      unfold trCX
      exact LX.length_lportC_le _ _ _ _ _ _
    have h2 := hr false
    have h3 := hr true
    rw [trmOpsX]
    simp only [EOps.gates_append, EOps.gates_ofCirc, EOps.gates_adj]
    unfold trPB
    nlinarith

end Gates

section Impl

variable {K₁ q Kh r β : ℕ} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L)

/-- **The unamplified terminal in elementary gates**, within `d·8·2^{-r}` (computed coefficients; `d < 256`). -/
theorem xtrm_un_wimpl (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh) (hd8 : d ≤ 2 ^ tLX K₁)
    (hd' : d < 256)
    {T : Type*} (t₁ t₂ : T) :
    WImpl (encPool (tXE h) (TPoolX K₁ q Kh r β)) (tUnOpsX K₁ q Kh r β d t₁ t₂)
      (unampTX (d := d) (L := L) (K₁ := K₁) (IvB.famXW q Kh r β hKh) t₁ t₂) (tUnErrX r d) := by
  have hP := xtrm_prep_wimpl h hKh hq hd8 (tpPrX K₁ q Kh r β) (tpMxX K₁ q Kh r β) t₁ t₂
  rw [← codeT_eq d K₁] at hP
  exact WImpl.seq hP (WImpl.seq (WImpl.gate (xtrm_urow_impl h (tpGvX K₁ q Kh r β)))
    (WImpl.seq (WImpl.gate (xtrm_att_impl h (tpAtX K₁ q Kh r β) hd'))
      (WImpl.gate (xtrm_swap_impl h (tpBsX K₁ q Kh r β)))))

/-- **The terminal in elementary gates**: `trmOpsX n` implements `termCX … n` within
`(2n + 1)·d·8·2^{-r}`. -/
theorem xtrm_wimpl (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh) (hd8 : d ≤ 2 ^ tLX K₁)
    (hd' : d < 256)
    {T : Type*} (t₁ t₂ : T) :
    ∀ n, WImpl (encPool (tXE h) (TPoolX K₁ q Kh r β)) (trmOpsX K₁ q Kh r β d t₁ t₂ n)
      (termCX (d := d) (L := L) (K₁ := K₁) (IvB.famXW q Kh r β hKh) t₁ t₂ n)
      (tErrX (tUnErrX r d) n)
  | 0 => xtrm_un_wimpl h hKh hq hd8 hd' t₁ t₂
  | n + 1 => by
    have hU := xtrm_un_wimpl h hKh hq hd8 hd' t₁ t₂
    exact WImpl.seq (xtrm_wimpl hKh hq hd8 hd' t₁ t₂ n)
      (WImpl.seq (WImpl.gate (xtrm_refl_impl h (tpPtX K₁ q Kh r β)))
        (WImpl.seq (hU.adj (isUnitary_unampTX _ t₁ t₂))
          (WImpl.seq (WImpl.gate (xtrm_nrefl_impl h (tpPtX K₁ q Kh r β))) hU)))

end Impl

section Loc

variable {K₁ q Kh r β : ℕ} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L)

end Loc

section Zero

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

end Zero

end Explicit

end RS

end Refined

end LinearQuerySynthesis
