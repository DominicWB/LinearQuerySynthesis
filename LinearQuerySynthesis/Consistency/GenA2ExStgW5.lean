/- Supporting definitions and lemmas (`xst_wimpl`, `xst_refRel`). -/
import LinearQuerySynthesis.Consistency.GenA2ExDefs
import LinearQuerySynthesis.Consistency.GenA2ExStgW4

/-! ## Theorem A.2, explicit chain: explicit-definition stage implementation lemmas corresponding to `Refined.StgW5` -/

/-!
Re-proves `xst_refRel` and `xst_wimpl` under the explicit definitions of `Ex.Defs`.
-/

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace Explicit

open Matrix SLC Elem PrepX PrepG PrepGW Bin

section Pool

variable (K₁ q Kh r β L nR mb : ℕ)

variable {K₁ q Kh r β L nR mb} {WP : Type*} (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP)

end Pool

section Ops

variable (K₁ q Kh r β L nR mb s : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] [Enum κ]
  (Wch : Type*) [Fintype Wch] [DecidableEq Wch] (WP : Type*) [Fintype WP] [DecidableEq WP]
  (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP)

variable {T : Type*}

variable {CW : Type*} [Fintype CW] [DecidableEq CW] {Ech : Enc CW Wch} {CWr : Type*}
  {idxEq : CW ≃ (κ ⊕ Fin L) × CWr}

end Ops

section Impl

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [Nonempty κ] {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Nonempty CW] [Fintype Wch]
  [DecidableEq Wch] (h : StOK (ppW K₁ q Kh r β) L s mb κ) (Ech : Enc CW Wch) {CWr : Type*}
  {idxEq : CW ≃ (κ ⊕ Fin L) × CWr} {WP : Type*} [Fintype WP] [DecidableEq WP]

/-- **A stage of Appendix H.4 in elementary gates**: for reference coefficients `ab` admissible at
`r`, a child index on known wires, a clean index `a₀` of number `0`, and a child circuit
implemented within `εc` on its register wires, the pool and the reference, the elementary word
circuit `stOpsX` implements the stage with local reflections and the preparations of the wire
oracle within `stErrX εg εc`, `εg = 2·e_*·8·2^{-r}`. -/
theorem xst_wimpl (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh)
    {ab : Fin (estar L) → ℤ × ℤ} (hab : RefP.CoefOK r (estar L) ab) {T : Type*} (tg : Fin 8 → T)
    (ci : ChildIdxE Ech idxEq K₁) (a₀ : κ) (ha₀ : (Enum.equiv a₀ : ℕ) = 0)
    {child : WCirc T (K₁ + CoefW.KW q Kh r β) CW}
    {eCh : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))} {εc : ℝ}
    (hc : WImpl (encPool Ech (WP ⊕ QA r L)) eCh child εc)
    (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP) :
    WImpl (stXE h Ech (WP ⊕ QA r L))
      (stOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS ab tg ci eCh)
      (stageCL (nR := nR) (s := s) (IvB.famXW q Kh r β hKh) (enumCode (TgC L κ) K₁)
        (enumCode (TgR L s κ) K₁) (enumCode (TgR L s κ) K₁) tg a₀ idxEq child)
      (stErrX (2 * (estar L * (8 * (1 / 2 ^ r)))) εc) := by
  have y₀ : ERX K₁ q Kh r β L nR s κ :=
    Bin.pt₀ (Bin.tgt₀ (L := L) (nR := nR) a₀) (wc₀X (IvC.fw₀ r)) (scr₀X (IvC.fw₀ r))
      (Sum.inl a₀ : κ ⊕ Fin s)
  have yS : SRX K₁ q Kh r β L nR s κ CW := (y₀, Classical.arbitrary CW)
  -- the encoder gates: the transforms on the reference
  have h5 := xst_encGate_impl h Ech (PS := WP ⊕ QA r L)
    (Function.Embedding.refl _) (xgate₅_impl h (qaR r L WP) y₀ hab)
  have h2 := xst_encGate_impl h Ech (PS := WP ⊕ QA r L)
    (Function.Embedding.refl _) (xgate₂_impl h (qaR r L WP) y₀ hab)
  have h6 := xst_encGate_impl h Ech (PS := WP ⊕ QA r L)
    (Function.Embedding.refl _) (xgate₆_impl h (qaR r L WP) y₀ hab)
  -- the degree test, off the reference
  have h4 := WImpl.extPool (Q := QA r L) yS (WImpl.gate (T := T) (K := K₁ + CoefW.KW q Kh r β)
    (xst_encGate_impl h Ech (PS := WP) (Function.Embedding.refl _)
      (xgate₄_impl (nR := nR) h (pxDt ιS))))
  -- the preparations, off the reference
  have hcol := fun t₁ t₂ : T => WImpl.extPool (Q := QA r L) yS
    (xst_col_wimpl h Ech (PS := WP) (nR := nR) hKh hq (pxPr ιS) (pxMx ιS) t₁ t₂)
  have hrow := xst_row_wimpl h Ech (PS := WP) (nR := nR) hKh hq (pxPr ιS) (pxDc ιS) (T := T)
  have hrowA := fun t₁ t₂ : T => WImpl.extPool (Q := QA r L) yS
    ((hrow t₁ t₂).adj (isUnitary_rowPrepCX _ _ _ _))
  -- the encoders
  have hIn : WImpl (stXE h Ech (WP ⊕ QA r L))
      (unInOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS (g5X K₁ q Kh r β L nR mb Wch WP ab)
        (g2X K₁ q Kh r β L nR mb Wch WP ab) (tg 0) (tg 1) (tg 2) (tg 3))
      (unampInCX (nR := nR) (s := s) (CW := CW) (IvB.famXW q Kh r β hKh)
        (enumCode (TgC L κ) K₁) (enumCode (TgR L s κ) K₁) (tg 0) (tg 1) (tg 2) (tg 3))
      (uInErr (2 * (estar L * (8 * (1 / 2 ^ r))))) :=
    .seq (.seq (.gate h5) (hcol (tg 0) (tg 1))) (.seq (.gate h2)
      (.seq (hrowA (tg 2) (tg 3)) (.seq h4 (.gate h5))))
  have hOut : WImpl (stXE h Ech (WP ⊕ QA r L))
      (unOutOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS (g5X K₁ q Kh r β L nR mb Wch WP ab)
        (g2X K₁ q Kh r β L nR mb Wch WP ab) (g6X K₁ q Kh r β L nR mb Wch WP ab)
        (tg 4) (tg 5) (tg 2) (tg 3))
      (unampOutCX (nR := nR) (s := s) (CW := CW) (IvB.famXW q Kh r β hKh)
        (enumCode (TgC L κ) K₁) (enumCode (TgR L s κ) K₁) (tg 4) (tg 5) (tg 2) (tg 3))
      (uOutErr (2 * (estar L * (8 * (1 / 2 ^ r))))) :=
    .seq (.seq (.gate h5) (hcol (tg 4) (tg 5))) (.seq (.gate h2)
      (.seq (hrowA (tg 2) (tg 3)) (.seq h4 (.seq (.gate h5) (.gate h6)))))
  -- the reflections, off the reference
  have hrO := WImpl.extPool (Q := QA r L) yS (WImpl.gate (T := T)
    (K := K₁ + CoefW.KW q Kh r β) (xst_encGate_impl h Ech (PS := WP)
      (Function.Embedding.refl _) (xrOut_impl h a₀ ha₀ (pxTo ιS))))
  have hrI0 := xst_encGate_impl h Ech (PS := WP)
    (Function.Embedding.refl _) (xrIn_impl h a₀ ha₀ (pxTi ιS))
  rw [liftR_neg'] at hrI0
  have hrI := WImpl.extPool (Q := QA r L) yS (WImpl.gate (T := T)
    (K := K₁ + CoefW.KW q Kh r β) hrI0)
  have hAIn := WImpl.seq hIn (WImpl.seq hrO (WImpl.seq
    (hIn.adj (isUnitary_unampInCX _ _ _ _ _ _ _)) (WImpl.seq hrI hIn)))
  have hAOut := WImpl.seq hOut (WImpl.seq hrO (WImpl.seq
    (hOut.adj (isUnitary_unampOutCX _ _ _ _ _ _ _)) (WImpl.seq hrI hOut)))
  -- the child call
  have hsw := WImpl.extPool (Q := QA r L) yS (WImpl.gate (T := T)
    (K := K₁ + CoefW.KW q Kh r β) (xst_swap_impl h (nR := nR) (PS := WP) ci (pxBs ιS)))
  have hChild := WImpl.seq hsw (WImpl.seq (xst_child_wimpl h Ech
    (PS := WP ⊕ QA r L) (Function.Embedding.refl _) hc) hsw)
  -- the permutation, off the reference
  have hperm := WImpl.extPool (Q := QA r L) yS
    (xst_perm_wimpl h Ech (nR := nR) (PS := WP) (pxDc ιS) (tg 6) (tg 7))
  have hAOutU := isUnitary_ampCL (isUnitary_unampOutCX (IvB.famXW q Kh r β hKh) (nR := nR)
    (s := s) (CW := CW) (enumCode (TgC L κ) K₁) (enumCode (TgR L s κ) K₁) (tg 4) (tg 5) (tg 2)
    (tg 3)) (IvC.fw₀ r) a₀
  exact WImpl.seq hAIn (WImpl.seq hChild (WImpl.seq (hAOut.adj hAOutU) hperm))

end Impl

section Ref

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  {Wch : Type*} [Fintype Wch] [DecidableEq Wch] {WP : Type*} [Fintype WP] [DecidableEq WP]
  (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP) {T : Type*} {CW : Type*} [Fintype CW] [DecidableEq CW]
  {Ech : Enc CW Wch} {CWr : Type*} {idxEq : CW ≃ (κ ⊕ Fin L) × CWr}

variable {K : ℕ}

/-- **The stage with the cores of its transforms**: `stOpsXO` with the cores is `stOpsX` with the
preparations of the reference removed, when the same holds for the child. -/
theorem xst_refRel (ab : Fin (estar L) → ℤ × ℤ) (tg : Fin 8 → T) (ci : ChildIdxE Ech idxEq K₁)
    {eCh eo : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))}
    (hch : RefC.RefRel (prefX r L ab Wch WP) eCh eo) :
    RefC.RefRel (prefX r L ab (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)
      (stOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS ab tg ci eCh)
      (stOpsXO K₁ q Kh r β L nR mb s κ Wch WP ιS tg ci eo) := by
  have hL : ∀ l : List (EOp T (K₁ + CoefW.KW q Kh r β) (StW0X K₁ q Kh r β L nR mb Wch WP)),
      RefC.RefRel (prefX r L ab (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP) (liftQ l) (liftQ l) :=
    refRel_liftQ _ (fun w hw => wiresC_prefX hw)
  have h5 := refRel_g5X (T := T) (K := K₁ + CoefW.KW q Kh r β) (K₁ := K₁) (r := r) (q := q) (Kh := Kh)
    (β := β) (nR := nR) (mb := mb) (Wch := Wch) (WP := WP) ab
  have h2 := refRel_g2X (T := T) (K := K₁ + CoefW.KW q Kh r β) (K₁ := K₁) (r := r) (q := q) (Kh := Kh)
    (β := β) (nR := nR) (mb := mb) (Wch := Wch) (WP := WP) ab
  have h6 := refRel_g6X (T := T) (K := K₁ + CoefW.KW q Kh r β) (K₁ := K₁) (r := r) (q := q) (Kh := Kh)
    (β := β) (nR := nR) (mb := mb) (Wch := Wch) (WP := WP) ab
  have hc := RefC.RefRel.map (ιChX K₁ q Kh r β L nR mb (Function.Embedding.refl (WP ⊕ QA r L)))
    hch
  rw [prefX_map ab _ (fun a => rfl)] at hc
  have hAmp : ∀ u uo, RefC.RefRel (prefX r L ab (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP) u uo →
      RefC.RefRel (prefX r L ab (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)
        (ampOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS u)
        (ampOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS uo) := fun u uo hu =>
    .append hu (.append (hL _) (.append hu.adj (.append (hL _) hu)))
  unfold stOpsX stOpsXO stOpsG chOpsX
  refine RefC.RefRel.append (hAmp _ _ ?_) (RefC.RefRel.append (RefC.RefRel.append (hL _)
    (RefC.RefRel.append hc (hL _))) (RefC.RefRel.append (RefC.RefRel.adj (hAmp _ _ ?_)) (hL _)))
  · unfold unInOpsG
    exact RefC.RefRel.append (RefC.RefRel.append h5 (hL _)) (RefC.RefRel.append h2
      (RefC.RefRel.append (hL _) (RefC.RefRel.append (hL _) h5)))
  · unfold unOutOpsG
    exact RefC.RefRel.append (RefC.RefRel.append h5 (hL _)) (RefC.RefRel.append h2
      (RefC.RefRel.append (hL _) (RefC.RefRel.append (hL _) (RefC.RefRel.append h5 h6))))

end Ref

end Explicit

end RS

end Refined

end LinearQuerySynthesis
