/- Supporting definitions and lemmas (`ιTestX_iff`, `xrOut_impl`, `xrIn_impl`). -/
import LinearQuerySynthesis.Consistency.GenA2ExDefs

/-! ## Theorem A.2, explicit chain: explicit-definition stage lemmas corresponding to `Refined.StgW4` -/

/-!
Re-proves `xrIn_impl`, `xrOut_impl`, and `ιTestX_iff` under the explicit definitions of `Ex.Defs`.
-/

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace Explicit

open Matrix SLC Elem PrepX PrepG PrepGW Bin

section Swap

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Fintype Wch] [DecidableEq Wch]
  (h : StOK (ppW K₁ q Kh r β) L s mb κ) {Ech : Enc CW Wch} {PS : Type*} [Fintype PS]
  [DecidableEq PS] {CWr : Type*} {idxEq : CW ≃ (κ ⊕ Fin L) × CWr}

end Swap

section Ports

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  (h : StOK (ppW K₁ q Kh r β) L s mb κ) {P' : Type*} [Fintype P'] [DecidableEq P'] (a₀ : κ)

theorem ιTestX_iff (fr : EWX K₁ q Kh r β L nR mb → Bool) (x : St (EWX K₁ q Kh r β L nR mb ⊕ P'))
    (hpool : ∀ p, x (.inr p) = 0) :
    (∀ i, x (ιTestX K₁ q Kh r β L nR mb P' fr i) = 0) ↔
      ∀ w : EWX K₁ q Kh r β L nR mb ⊕ P', (Sum.elim fr (fun _ => false) w = false) → x w = 0 := by
  constructor
  · intro hx w hw
    rcases w with w | p
    · have := hx (equivFinS (fun w => fr w = false) ⟨w, hw⟩)
      simpa [ιTestX] using this
    · exact hpool p
  · intro hx i
    exact hx _ (equivFinS (fun w => fr w = false) |>.symm i).2

/-- **The reflection about the clean output point, exactly.** -/
theorem xrOut_impl (ha₀ : (Enum.equiv a₀ : ℕ) = 0)
    (pa : LX.LPtA (nOutX K₁ q Kh r β L nR mb) 0 ↪ P') :
    Impl (encPool (encXE h) P') (rOutCX K₁ q Kh r β L nR mb pa).eval
      (reflOutL (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := CoefW.KW q Kh r β) (Q := 2 ^ q)
        (IvC.fw₀ r) a₀) 0 := by
  rw [reflOutL_eq]
  have := LX.Impl.of_lportTest (E := encPool (encXE h) P') (D := 1)
    (ιz := ιTestX K₁ q Kh r β L nR mb P' (frOutX K₁ q Kh r β L nR mb)) (ιb := ιNone)
    (hzb := ιTestX_ne_none _) (pa := ptEmbX pa) (fb := fun _ => 0)
    (Bin.pt₀ (Bin.tgt₀ (L := L) (nR := nR) a₀) (wc₀X (IvC.fw₀ r)) (scr₀X (IvC.fw₀ r))
      (Sum.inl a₀ : κ ⊕ Fin s))
    (by norm_num)
    (fun a => ⟨fun i e => by simp [ptEmbX, ιTestX] at e, fun j => Fin.elim0 j⟩) (fun y a => rfl)
    (fun _ => by norm_num) (fun y j => Fin.elim0 j)
    (fun y : ERX K₁ q Kh r β L nR s κ => y = clOutX a₀ y)
    (fun y => by
      rw [eq_clOutX_iff h (P' := P') a₀ ha₀ y, ← ιTestX_iff (frOutX K₁ q Kh r β L nR mb) _ (fun p => rfl)]
      exact ⟨fun h => ⟨h, by norm_num⟩, fun h => h.1⟩) false
  convert this using 2
  all_goals rfl

/-- **The negated reflection about the clean input point, exactly.** -/
theorem xrIn_impl (ha₀ : (Enum.equiv a₀ : ℕ) = 0)
    (pa : LX.LPtA (nInX K₁ q Kh r β L nR mb) K₁ ↪ P') :
    Impl (encPool (encXE h) P') (rInCX K₁ q Kh r β L nR mb (Enum.card (κ ⊕ Fin s)) pa).eval
      (-reflInL (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := CoefW.KW q Kh r β) (Q := 2 ^ q)
        (IvC.fw₀ r) a₀) 0 := by
  rw [negReflInL_eq]
  have hVR : Enum.card (κ ⊕ Fin s) ≤ 2 ^ K₁ := by
    have := h.hR
    have e : Enum.card (TgR L s κ) = Enum.card (κ ⊕ Fin s) + L := rfl
    show Enum.card (κ ⊕ Fin s) ≤ 2 ^ (ppW K₁ q Kh r β).K₁
    omega
  have := LX.Impl.of_lportTest (E := encPool (encXE h) P')
    (D := Enum.card (κ ⊕ Fin s)) (ιz := ιTestX K₁ q Kh r β L nR mb P' (frInX K₁ q Kh r β L nR mb))
    (ιb := ιIdxX K₁ q Kh r β L nR mb P') (hzb := ιTestX_ne_idx) (pa := ptEmbX pa)
    (fb := fun y : ERX K₁ q Kh r β L nR s κ => (Enum.equiv y.1 : ℕ))
    (Bin.pt₀ (Bin.tgt₀ (L := L) (nR := nR) a₀) (wc₀X (IvC.fw₀ r)) (scr₀X (IvC.fw₀ r))
      (Sum.inl a₀ : κ ⊕ Fin s)) hVR
    (fun a => ⟨fun i e => by simp [ptEmbX, ιTestX] at e, fun j e => by simp [ptEmbX, ιIdxX] at e⟩)
    (fun y a => rfl) (fun y => (Enum.equiv y.1).2.trans_le h.hR) (fun y j => rfl)
    (fun y : ERX K₁ q Kh r β L nR s κ =>
      (Enum.equiv y.1 : ℕ) < Enum.card (κ ⊕ Fin s) ∧ y = clInX a₀ y)
    (fun y => by
      rw [eq_clInX_iff h (P' := P') a₀ ha₀ y, ← ιTestX_iff (frInX K₁ q Kh r β L nR mb) _ (fun p => rfl)]
      tauto) true
  convert this using 2
  all_goals rfl

end Ports

end Explicit

end RS

end Refined

end LinearQuerySynthesis
