/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.PrepGW4

/-!
# The preparation on the words of the wire oracle in elementary gates: assembly

The seven gates of the interval preparation `PrepX.stdPrepS (IvB.famXW …)` with the words of the
wire oracle, on the register of the preparation in binary with a pool of clean wires:

* the Hadamards on the offset (`xHad_impl`), the first lookup (`xLensL_enc`), the subtraction of
  the binary left end (`xSubW_impl`), the adjoint interval unitary (`xUd_impl`), the phase gate
  (`xPh_impl`), the second lookup (`xLensP_enc`) and an exact exchange circuit (`xDec_impl`).

**`pOpsW_wimpl`**: the elementary word circuit `pOpsW` implements the preparation **exactly**: all
its gates, the coefficient rotations included, are exact on the codes, since the logical family
`famXW` already uses the rounds of the gadget. `pOpsW_looks`: two lookups.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace PrepGW

open Matrix SLC Elem PrepX PrepG CoefG

/-- **The ancillas of the preparation**: those of the coefficient rotations, of the two
reflections, of the mask flip of the Hadamards and of the subtraction. -/
abbrev PrepA (K₁ q Kh r β : ℕ) := GPA q r ⊕ (RPA q r ⊕ (LHh.LXorA (ppW K₁ q Kh r β) ⊕ PSubWA q))

section Asm

variable {K₁ q Kh r β : ℕ} {Tg WT : Type*} [Fintype Tg] [DecidableEq Tg] [Nonempty Tg]
  [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P] {NT : NumEnc Tg WT}
  (pa : PrepA K₁ q Kh r β ↪ P)

/-- The parts of the ancilla embedding. -/
def paG : GPA q r ↪ P := ⟨fun a => pa (.inl a), fun a b h => by simpa using h⟩
def paR : RPA q r ↪ P := ⟨fun a => pa (.inr (.inl a)), fun a b h => by simpa using h⟩
def paX : LHh.LXorA (ppW K₁ q Kh r β) ↪ P :=
  ⟨fun a => pa (.inr (.inr (.inl a))), fun a b h => by simpa using h⟩
def paS : PSubWA q ↪ P := ⟨fun a => pa (.inr (.inr (.inr a))), fun a b h => by simpa using h⟩

variable (K₁ Kh β WT) in
/-- **The elementary word circuit of the preparation with the words of the wire oracle**, with the
exchange circuit `ex`: the Hadamards, the first lookup, the subtraction, the adjoint interval
unitary, the phase gate, the second lookup, the exchange. -/
noncomputable def pOpsW {T : Type*} (ex : ECirc (PW WT (ppW K₁ q Kh r β) ⊕ P)) (t₁ t₂ : T) :
    List (EOp T (K₁ + CoefW.KW q Kh r β) (XWg K₁ q Kh r β WT P)) :=
  EOps.ofCirc (((onWs (fun _ : Fin q => [OG.H])).map (pOffW WT (ppW K₁ q Kh r β))).map
      (Sum.inl : PW WT (ppW K₁ q Kh r β) ⊕ P → XWg K₁ q Kh r β WT P)) ++
  ([EOp.look t₁ ((pTgtL WT (ppW K₁ q Kh r β)).trans ⟨Sum.inl, Sum.inl_injective⟩)] ++
  (EOps.ofCirc ((pSubWC K₁ q Kh r β WT (paS pa)).map
      (Sum.inl : PW WT (ppW K₁ q Kh r β) ⊕ P → XWg K₁ q Kh r β WT P)) ++
  (EOps.ofCirc (udC K₁ Kh β WT (paG pa) (paR pa) (paX pa)) ++
  (EOps.ofCirc (phC K₁ Kh β WT (paG pa)) ++
  ([EOp.look t₂ ((pTgtP WT (ppW K₁ q Kh r β)).trans ⟨Sum.inl, Sum.inl_injective⟩)] ++
  EOps.ofCirc (ex.map (Sum.inl : PW WT (ppW K₁ q Kh r β) ⊕ P → XWg K₁ q Kh r β WT P)))))))

theorem pOpsW_looks {T : Type*} (ex : ECirc (PW WT (ppW K₁ q Kh r β) ⊕ P)) (t₁ t₂ : T) :
    EOps.looks (pOpsW K₁ Kh β WT pa ex t₁ t₂) = 2 := by
  simp [pOpsW, EOps.looks_append, EOps.looks_ofCirc, EOps.looks]

/-- **The preparation with the words of the wire oracle in elementary gates, exactly**: for an
exact exchange circuit, the elementary word circuit implements `stdPrepS (famXW …)` with error
`0`. -/
theorem pOpsW_wimpl (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh) {T : Type*}
    {ex : ECirc (PW WT (ppW K₁ q Kh r β) ⊕ P)} {code : Tg → Fin K₁ → ZMod 2}
    (hex : Impl (pEnc NT (ppW K₁ q Kh r β) P) ex.eval
      (decGateg (K₂ := CoefW.KW q Kh r β) (Q := 2 ^ q) code) 0) (t₁ t₂ : T) :
    WImpl (xEnc NT (ppW K₁ q Kh r β) P r) (pOpsW K₁ Kh β WT pa ex t₁ t₂)
      (stdPrepS (IvB.famXW q Kh r β hKh) code t₁ t₂)
      (0 + (0 + (0 + (0 + (0 + (0 + 0)))))) :=
  .seq (.gate xHad_impl) (.seq (.look xLensL_enc) (.seq (.gate (xSubW_impl (paS pa)))
    (.seq (.gate (xUd_impl (paG pa) (paR pa) (paX pa) hq)) (.seq (.gate (xPh_impl (paG pa)))
      (.seq (.look xLensP_enc) (.gate (xDec_impl hex)))))))

end Asm

end PrepGW

end Refined

end LinearQuerySynthesis
