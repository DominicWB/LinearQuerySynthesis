/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.CoefOracle

/-!
# One amplified stage with coefficient rotations (Appendix H.4)

The stage of `StageX.lean` with the preparations `IvC.famX`: the flag rotation and the interval
phase are each one amplification round of the coefficient gadget, read from the coefficient record
words, with the gadget's workspace (`r + 2` qubits beside each flag) left with its leakage.

* **`stageCoef_bound`**: the compressed block of the stage on its data port is within
  `α' + 16(4^{-L} + η + 256·2^{-r})` of `π V`, for records within `η/8` of the ideal column and row
  states and a child within `α'` of the feedback blocks (`ε_U + ε_Φ = 24·2^{-r} + 8·2^{-r}`).
* **`stageCoef_bound_adj`**: the reversed stage, against `(π V)†`, with the same bound.
* **`stageCoef_queries`**: `26` Boolean parity queries plus the child's, in either direction.
* **`stageCoef_words`**: its eight lookup sites read the words of the coefficient records
  (`CoefO.stageWordRX_famX`), the oracle of `CoefO.PrmC.oracleBitC`.
* **`card_encRegX_le`**: the local registers of a stage (the encoder registers, with both rotation
  workspaces) fit in `6K₁ + 4K_W + 1 + e_* + m∑e_u + 2(r + 2)` qubits: the workspace adds `r + 2`
  qubits to each of the two flags.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

namespace CoefS

open Matrix PrepX

section Bound

variable {T : Type*} [DecidableEq T] {L nR s K₁ : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
  {K : Code 𝔽 s nR} {κ CW CWr : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ]
  [Fintype CW] [DecidableEq CW] {q K₂ Kh r β : ℕ}
  (hrec : (2 ^ q + 1) * (2 ^ q + 1) * 2 ^ β ≤ 2 ^ K₂) (hKh : flagH (2 ^ q) < 2 ^ Kh)

theorem famX_err : (IvC.famX q K₂ Kh r β hrec hKh).εU + (IvC.famX q K₂ Kh r β hrec hKh).εΦ =
    32 * (1 / 2 ^ r) := by
  show 3 * (8 * (1 / 2 ^ r)) + 8 * (1 / 2 ^ r) = 32 * (1 / 2 ^ r)
  ring

/-- **One amplified stage with coefficient rotations**: within
`α' + 16(4^{-L} + η + 256·2^{-r})` of `π V` on its data port. -/
theorem stageCoef_bound [CharP 𝔽 2] (hK : K.Valid)
    (hL1 : 1 ≤ L) {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ} (hη : 0 < η)
    (hKC : Fintype.card (TgC L κ) ≤ 2 ^ K₁) (hKR : Fintype.card (TgR L s κ) ≤ 2 ^ K₁)
    {rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit)}
    {rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ)}
    (hvIn : ∀ x z, (rcIn (Sum.inl x) z).Valid (2 ^ q) (2 ^ β))
    (hvOut : ∀ x z, (rcOut (Sum.inl x) z).Valid (2 ^ q) (2 ^ β))
    (hvR : ∀ t, (rr t).Valid (2 ^ q) (2 ^ β))
    (haIn : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp (2 ^ q) (2 ^ β) (rcIn (Sum.inl x) z) (Sum.inl ma) - colVec K V x z (Sum.inl ma)‖ ^ 2 ≤
        (η / 8) ^ 2)
    (haOut : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp (2 ^ q) (2 ^ β) (rcOut (Sum.inl x) z) (Sum.inl ma) - colVec K Vᴴ x z (Sum.inl ma)‖ ^ 2 ≤
        (η / 8) ^ 2)
    (haR : ∀ t, ∑ y, ‖recAmp (2 ^ q) (2 ^ β) (rr t) y - rowState (s := s) K t y‖ ^ 2 ≤ (η / 8) ^ 2)
    {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr)
    (cwr₀ : CWr) {child : WCirc T (K₁ + (K₂ + CoefR.KC Kh r)) CW} (hchU : child.IsUnitary)
    (hchT : child.TagsIn fun t => t ∉ Set.range tg)
    (Gch : BGrid L nR → T → CW → Fin (K₁ + (K₂ + CoefR.KC Kh r)) → ZMod 2) {α' : ℝ} (hα' : 0 ≤ α')
    (hch : ∀ z, ‖(Matrix.of fun a a' => child.evalW (Gch z) (childPort idxEq cwr₀ a)
      (childPort idxEq cwr₀ a')) - feedback V (binPhase K.coord K.α z)‖ ≤ α')
    (π : Equiv.Perm (κ ⊕ Fin s)) :
    ‖(portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := K₂ + CoefR.KC Kh r) (Q := 2 ^ q)
        (IvC.fw₀ r) a₀ idxEq cwr₀)ᴴ *
        (stageCX (nR := nR) (s := s) (IvC.famX q K₂ Kh r β hrec hKh) (codeCol a₀) (codeRow a₀)
          codePerm tg a₀ idxEq cwr₀ child).evalW
          (stageWordRX (IvC.famX q K₂ Kh r β hrec hKh) tg a₀ rcIn rcOut rr π Gch) *
        portInX (IvC.fw₀ r) a₀ idxEq cwr₀ - permMat π * V‖ ≤
      α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 256 * (1 / 2 ^ r))) := by
  have h := stageCX_boundR (IvC.famX q K₂ Kh r β hrec hKh) hK hL1 hV hD hη hKC hKR hvIn hvOut
    hvR haIn haOut haR htg a₀ idxEq cwr₀ hchU hchT Gch hα' hch π
  rw [famX_err] at h
  have e : 8 * (32 * (1 / 2 ^ r : ℝ)) = 256 * (1 / 2 ^ r) := by ring
  rw [e] at h
  exact h

/-- **The reversed stage with coefficient rotations**: the same bound against `(π V)†`. -/
theorem stageCoef_bound_adj [CharP 𝔽 2] (hK : K.Valid)
    (hL1 : 1 ≤ L) {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ} (hη : 0 < η)
    (hKC : Fintype.card (TgC L κ) ≤ 2 ^ K₁) (hKR : Fintype.card (TgR L s κ) ≤ 2 ^ K₁)
    {rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit)}
    {rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ)}
    (hvIn : ∀ x z, (rcIn (Sum.inl x) z).Valid (2 ^ q) (2 ^ β))
    (hvOut : ∀ x z, (rcOut (Sum.inl x) z).Valid (2 ^ q) (2 ^ β))
    (hvR : ∀ t, (rr t).Valid (2 ^ q) (2 ^ β))
    (haIn : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp (2 ^ q) (2 ^ β) (rcIn (Sum.inl x) z) (Sum.inl ma) - colVec K V x z (Sum.inl ma)‖ ^ 2 ≤
        (η / 8) ^ 2)
    (haOut : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp (2 ^ q) (2 ^ β) (rcOut (Sum.inl x) z) (Sum.inl ma) - colVec K Vᴴ x z (Sum.inl ma)‖ ^ 2 ≤
        (η / 8) ^ 2)
    (haR : ∀ t, ∑ y, ‖recAmp (2 ^ q) (2 ^ β) (rr t) y - rowState (s := s) K t y‖ ^ 2 ≤ (η / 8) ^ 2)
    {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr)
    (cwr₀ : CWr) {child : WCirc T (K₁ + (K₂ + CoefR.KC Kh r)) CW} (hchU : child.IsUnitary)
    (hchT : child.TagsIn fun t => t ∉ Set.range tg)
    (Gch : BGrid L nR → T → CW → Fin (K₁ + (K₂ + CoefR.KC Kh r)) → ZMod 2) {α' : ℝ} (hα' : 0 ≤ α')
    (hch : ∀ z, ‖(Matrix.of fun a a' => child.evalW (Gch z) (childPort idxEq cwr₀ a)
      (childPort idxEq cwr₀ a')) - feedback V (binPhase K.coord K.α z)‖ ≤ α')
    (π : Equiv.Perm (κ ⊕ Fin s)) :
    ‖(portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := K₂ + CoefR.KC Kh r) (Q := 2 ^ q)
        (IvC.fw₀ r) a₀ idxEq cwr₀)ᴴ *
        (stageCX (nR := nR) (s := s) (IvC.famX q K₂ Kh r β hrec hKh) (codeCol a₀) (codeRow a₀)
          codePerm tg a₀ idxEq cwr₀ child).adj.evalW
          (stageWordRX (IvC.famX q K₂ Kh r β hrec hKh) tg a₀ rcIn rcOut rr π Gch) *
        portInX (IvC.fw₀ r) a₀ idxEq cwr₀ - (permMat π * V)ᴴ‖ ≤
      α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 256 * (1 / 2 ^ r))) := by
  have h := stageCX_boundR_adj (IvC.famX q K₂ Kh r β hrec hKh) hK hL1 hV hD hη hKC hKR hvIn hvOut
    hvR haIn haOut haR htg a₀ idxEq cwr₀ hchU hchT Gch hα' hch π
  rw [famX_err] at h
  have e : 8 * (32 * (1 / 2 ^ r : ℝ)) = 256 * (1 / 2 ^ r) := by ring
  rw [e] at h
  exact h

/-- **The queries of a stage with coefficient rotations**: `26` plus the child's, in either
direction; every lookup is one parity query, whatever the length of its word. -/
theorem stageCoef_queries (tg : Fin 8 → T) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr)
    (child : WCirc T (K₁ + (K₂ + CoefR.KC Kh r)) CW) [Fintype CWr] [DecidableEq CWr] :
    (stageCX (nR := nR) (s := s) (IvC.famX q K₂ Kh r β hrec hKh) (codeCol a₀) (codeRow a₀)
        codePerm tg a₀ idxEq cwr₀ child).queries = child.queries + 26 ∧
      (stageCX (nR := nR) (s := s) (IvC.famX q K₂ Kh r β hrec hKh) (codeCol a₀) (codeRow a₀)
        codePerm tg a₀ idxEq cwr₀ child).adj.queries = child.queries + 26 :=
  ⟨queries_stageCX _ _ _ _ _ _ _ _ _, queries_stageCX_adj _ _ _ _ _ _ _ _ _⟩

/-- **The words of a stage with coefficient rotations** are those of the coefficient records at the
register with the rotation workspace forgotten. -/
theorem stageCoef_words (tg : Fin 8 → T) (a₀ : κ)
    (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit))
    (rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ)) (π : Equiv.Perm (κ ⊕ Fin s))
    (Gch : BGrid L nR → T → CW → Fin (K₁ + (K₂ + CoefR.KC Kh r)) → ZMod 2) (t : T)
    (y : SRegX L nR s K₁ (K₂ + CoefR.KC Kh r) (2 ^ q) (IvC.FW r) κ CW) :
    stageWordRX (IvC.famX q K₂ Kh r β hrec hKh) tg a₀ rcIn rcOut rr π Gch t y =
      stageWordRF (CoefR.famCE q K₂ Kh r β (2 ^ β) hrec) tg a₀ rcIn rcOut rr π Gch t
        (CoefO.projS r y) :=
  CoefO.stageWordRX_famX r hrec hKh tg a₀ rcIn rcOut rr π Gch t y

end Bound

/-! ### The local registers of a stage -/

section Width

variable {L nR s K₁ KW Q : ℕ}

theorem card_FW (r : ℕ) : Fintype.card (IvC.FW r) = 2 ^ (r + 3) := by
  simp only [IvC.FW, Gadget.Sp, Gadget.Unif, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  ring

theorem card_scrX_le (r : ℕ) (hQ : 2 * Q ≤ 2 ^ KW) :
    Fintype.card (ScrX K₁ KW Q (IvC.FW r)) ≤ 2 ^ (2 * K₁ + 2 * KW + (r + 2)) := by
  have e : Fintype.card (ScrX K₁ KW Q (IvC.FW r)) =
      2 ^ K₁ * (2 ^ KW * 2 ^ K₁) * (Q * 2 ^ (r + 3)) := by
    simp only [ScrX, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Fintype.card_bool]
    ring
  rw [e]
  calc 2 ^ K₁ * (2 ^ KW * 2 ^ K₁) * (Q * 2 ^ (r + 3))
      ≤ 2 ^ K₁ * (2 ^ KW * 2 ^ K₁) * (2 ^ KW * 2 ^ (r + 2)) := by
        refine Nat.mul_le_mul_left _ ?_
        rw [pow_succ]
        nlinarith [Nat.two_pow_pos (r + 2)]
    _ = 2 ^ (2 * K₁ + 2 * KW + (r + 2)) := by
        rw [two_mul, two_mul]; simp only [← pow_add]; congr 1; ring

/-- **The local registers of one stage with coefficient rotations** fit in
`6K₁ + 4K_W + 1 + e_* + m∑e_u + 2(r + 2)` qubits. -/
theorem card_encRegX_le (r : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ] {d : ℕ}
    (hκ : Fintype.card κ = d) (hKC : 2 * (L + 1) * d ≤ 2 ^ K₁) (hKR : d + s + L ≤ 2 ^ K₁)
    (hQ : 2 * Q ≤ 2 ^ KW) :
    Fintype.card (EncReg L nR s κ (WcTX K₁ KW Q (IvC.FW r)) (ScrX K₁ KW Q (IvC.FW r))) ≤
      2 ^ (6 * K₁ + 4 * KW + 1 + bgridBits L nR + 2 * (r + 2)) := by
  have h1 : Fintype.card (EncReg L nR s κ (WcTX K₁ KW Q (IvC.FW r)) (ScrX K₁ KW Q (IvC.FW r))) =
      (d + s + L) * (Fintype.card (BGrid L nR) * ((L + 1) * d * 2 * 2) *
        (Fintype.card (ScrX K₁ KW Q (IvC.FW r)) * Fintype.card (ScrX K₁ KW Q (IvC.FW r)))) := by
    have e : Fintype.card (EncReg L nR s κ (WcTX K₁ KW Q (IvC.FW r)) (ScrX K₁ KW Q (IvC.FW r))) =
        (d + s + L) * (((Fintype.card (BGrid L nR) * ((L + 1) * d)) *
          (2 * Fintype.card (ScrX K₁ KW Q (IvC.FW r)))) *
            (Fintype.card (ScrX K₁ KW Q (IvC.FW r)) * 2)) := by
      simp only [EncReg, WcTX, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_bool, hκ]
    rw [e]
    ring
  rw [h1, card_bgrid]
  have h2 : (L + 1) * d * 2 * 2 ≤ 2 ^ (K₁ + 1) := by
    rw [pow_succ, show (L + 1) * d * 2 * 2 = 2 * (L + 1) * d * 2 by ring]
    exact Nat.mul_le_mul_right 2 hKC
  have hS := card_scrX_le (K₁ := K₁) r hQ
  calc (d + s + L) * (2 ^ bgridBits L nR * ((L + 1) * d * 2 * 2) *
        (Fintype.card (ScrX K₁ KW Q (IvC.FW r)) * Fintype.card (ScrX K₁ KW Q (IvC.FW r))))
      ≤ 2 ^ K₁ * (2 ^ bgridBits L nR * 2 ^ (K₁ + 1) *
        (2 ^ (2 * K₁ + 2 * KW + (r + 2)) * 2 ^ (2 * K₁ + 2 * KW + (r + 2)))) :=
        Nat.mul_le_mul hKR (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h2) (Nat.mul_le_mul hS hS))
    _ = 2 ^ (6 * K₁ + 4 * KW + 1 + bgridBits L nR + 2 * (r + 2)) := by
        simp only [← pow_add]; congr 1; ring

end Width

end CoefS

end Bin

end Refined

end LinearQuerySynthesis
