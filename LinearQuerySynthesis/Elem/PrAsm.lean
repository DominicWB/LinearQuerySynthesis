/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.PrMix

/-!
# Gate-level interval preparations in elementary gates: assembly

The seven gates of the flagged preparation `stdPrepF (prepFamE …)` for general parameters, on the
register in binary with a pool of clean wires (`pHad_impl`, `pLensL_enc`, `pSub_impl`,
`pUdE_impl`, `pPh_impl`, `pLensP_enc`, an exact exchange circuit): the elementary word circuit
`pOps` and **`pOps_wimpl`**, within `6bη + (3/2)(π + 1/8) 2^{-b} + 2 bB η` for rotation words
within `η`. The exchange is a parameter: `pDecR_impl` for binary targets, `pMix_impl` for mixed
targets.

* `PPar.famE`: the exact-angle family `prepFamE` at the parameters.
* `PCore`: the ancillas of the five core gates; `pOps`, **`pOps_wimpl`**, `pOps_looks`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-- **The exact-angle family at the parameters**, on complete record words. -/
noncomputable abbrev PPar.famE (pp : PPar) (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh)
    (hb : 2 ≤ pp.b) : PrepFam pp.KW pp.Qn pp.Bn :=
  prepFamE pp.q pp.K₂ pp.Kh pp.b pp.Bn hp.hrec hKh hb

/-- The error of the gate-level preparation, for rotation words within `η`. -/
noncomputable def pErr (pp : PPar) (η : ℝ) : ℝ :=
  6 * η * pp.b + 3 / 2 * ((Real.pi + 1 / 8) / 2 ^ pp.b) + 2 * η * pp.bB

/-- The ancillas of the five core gates: subtraction, phase, flag rotation, mask flip, reflection. -/
abbrev PCore (pp : PPar) := PSubA pp ⊕ (PPhA pp ⊕ (PDgA pp ⊕ (PXorA pp ⊕ PN0A pp)))

section Asm

variable {pp : PPar} {WT : Type*} [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P]
  [DecidableEq P] {T : Type*}

variable (pp WT) in
/-- **The elementary word circuit of a preparation**, with rotation words `wd`, the core ancillas
`pc` and the exchange circuit `ex`: the Hadamards, the first lookup, the subtraction, `U†`, the
phase, the second lookup, the exchange. -/
noncomputable def pOps (wd : ℝ → List OG) (pc : PCore pp ↪ P) (ex : ECirc (PW WT pp ⊕ P))
    (t₁ t₂ : T) : List (EOp T (pp.K₁ + pp.KW) (PW WT pp ⊕ P)) :=
  EOps.ofCirc ((onWs (fun _ : Fin pp.q => [OG.H])).map (pOffW WT pp)) ++
  ([EOp.look t₁ (pTgtL WT pp)] ++
  (EOps.ofCirc (pSubC pp WT (⟨fun a => pc (Sum.inl a), fun a b h => by simpa using h⟩ :
      PSubA pp ↪ P)) ++
  (EOps.ofCirc (pUC pp WT
      (⟨fun a => pc (Sum.inr (Sum.inr (Sum.inl a))), fun a b h => by simpa using h⟩ :
        PDgA pp ↪ P)
      (⟨fun a => pc (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))), fun a b h => by simpa using h⟩ :
        PXorA pp ↪ P)
      (⟨fun a => pc (Sum.inr (Sum.inr (Sum.inr (Sum.inr a)))), fun a b h => by simpa using h⟩ :
        PN0A pp ↪ P) wd).adj ++
  (EOps.ofCirc (pPhC pp WT (⟨fun a => pc (Sum.inr (Sum.inl a)), fun a b h => by simpa using h⟩ :
      PPhA pp ↪ P) wd) ++
  ([EOp.look t₂ (pTgtP WT pp)] ++
  EOps.ofCirc ex)))))

theorem pOps_looks (wd : ℝ → List OG) (pc : PCore pp ↪ P) (ex : ECirc (PW WT pp ⊕ P))
    (t₁ t₂ : T) : EOps.looks (pOps pp WT wd pc ex t₁ t₂) = 2 := by
  simp [pOps, EOps.looks_append, EOps.looks_ofCirc, EOps.looks]

variable {Tg : Type*} [Fintype Tg] [DecidableEq Tg] [Nonempty Tg] {NT : NumEnc Tg WT}

/-- **The elementary word circuit implements the flagged preparation**: for an exact exchange
circuit and rotation words within `η`, within `pErr pp η`. -/
theorem pOps_wimpl (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) (pc : PCore pp ↪ P)
    {ex : ECirc (PW WT pp ⊕ P)} {code : Tg → Fin pp.K₁ → ZMod 2}
    (hex : Impl (pEnc NT pp P) ex.eval (decGateg (K₂ := pp.KW) (Q := pp.Qn) code) 0)
    (t₁ t₂ : T) :
    WImpl (pEnc NT pp P) (pOps pp WT wd pc ex t₁ t₂) (stdPrepF (pp.famE hp hKh hb) code t₁ t₂)
      (0 + (0 + (0 + ((6 * η * pp.b + 3 / 2 * ((Real.pi + 1 / 8) / 2 ^ pp.b)) +
        (2 * η * pp.bB + (0 + 0)))))) :=
  .seq (.gate pHad_impl) (.seq (.look pLensL_enc) (.seq (.gate (pSub_impl _ hp))
    (.seq (.gate (pUdE_impl _ _ _ hp hwd)) (.seq (.gate (pPh_impl _ hp hwd))
      (.seq (.look pLensP_enc) (.gate hex))))))

/-- The error of the preparation, simplified. -/
theorem pOps_err (η : ℝ) :
    (0 + (0 + (0 + ((6 * η * pp.b + 3 / 2 * ((Real.pi + 1 / 8) / 2 ^ pp.b)) +
        (2 * η * pp.bB + (0 + 0)))))) = pErr pp η := by
  unfold pErr; ring

end Asm

end Elem

end LinearQuerySynthesis
