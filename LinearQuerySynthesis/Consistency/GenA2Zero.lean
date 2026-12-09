import LinearQuerySynthesis.Consistency.GenA2Spec

/-! # Theorem A.2, explicit chain: the terminal level -/


open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

section Zero

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

/-- **The terminal level in elementary gates, explicitly** (`levelSpecXEI_zero` for the circuit
`Explicit.trmOpsX` with `26` rounds lifted to the pool and the reference; any reference
coefficients `ab`, since the terminal does not touch the reference). -/
theorem levelSpecXW_zero [NeZero d₀] (ab : Fin (estar L) → ℤ × ℤ) (hKh : flagH (2 ^ q) < 2 ^ Kh)
    (hq : q < 2 ^ Kh) (hcw : (IvB.famXW q Kh r β hKh).cw = F.cw) (hd1 : 1 ≤ d₀) (hd : d₀ < 256)
    {ν : ℝ} (hν : 0 ≤ ν) (hKT : 2 * d₀ ≤ 2 ^ K₁) (hdL : d₀ + L ≤ 2 ^ K₁) :
    LevelSpecXW J L nR K₁ q Kh r β F d₀ hd0 s RR 0 d₀
      (ampLip 26 * (ν + ((IvB.famXW q Kh r β hKh).εU + (IvB.famXW q Kh r β hKh).εΦ)))
      (TermGood (L := L) (2 ^ q) (2 ^ β) ν d₀) (53 * (d₀ * (8 * (1 / 2 ^ r))))
      (Fintype.card (TWrX K₁ q Kh r β))
      (Fintype.card (TPoolX K₁ q Kh r β) + Fintype.card (StPoolX K₁ q Kh r β L nR K₁) +
        Fintype.card (QA r L))
      (53 * tUnGX K₁ q Kh r β d₀ + 26 * trPB K₁ q Kh r β)
      (53 * tUnGX K₁ q Kh r β d₀ + 26 * trPB K₁ q Kh r β) ab
      (TRX K₁ q Kh r β d₀ L) (TWX d₀ K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r)) (TWrX K₁ q Kh r β)
      (TPoolX K₁ q Kh r β ⊕ StPoolX K₁ q Kh r β L nR K₁) (Equiv.refl _) (tw₀X (IvC.fw₀ r))
      (tXE (⟨hKT, hdL⟩ : TOK (ppW K₁ q Kh r β) d₀ L))
      (fun _ _ => .inr (.inl (.inr 0))) (fun _ u => trmLW K₁ q Kh r β u)
      (((Explicit.trmOpsX K₁ q Kh r β d₀ ((0 : Fin (J + 1)), (0 : Fin 8))
        ((0 : Fin (J + 1)), (1 : Fin 8)) 26).map (EOp.map poolInl)).map (EOp.map poolInl))
      (((Explicit.trmOpsX K₁ q Kh r β d₀ ((0 : Fin (J + 1)), (0 : Fin 8))
        ((0 : Fin (J + 1)), (1 : Fin 8)) 26).map (EOp.map poolInl)).map (EOp.map poolInl)) := by
  have hT : TOK (ppW K₁ q Kh r β) d₀ L := ⟨hKT, hdL⟩
  set P := IvB.famXW q Kh r β hKh with hP
  have ht : ((0 : Fin (J + 1)), (0 : Fin 8)) ≠ ((0 : Fin (J + 1)), (1 : Fin 8)) := by
    simp [Prod.ext_iff]
  refine ⟨termCX P ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)) 26,
    fun rt => termWordRX P rt ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)),
    fun _ _ => 0, fun _ y => ((Enum.equiv y.1 : ℕ), 0, 0, y.2.2.2.1, y.2.2.1.1),
    isUnitary_termCX P _ _ 26, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl,
    le_of_eq (by rw [Fintype.card_sum, Fintype.card_sum]), ?_,
    refRel_liftQ _ (fun w hw => wiresC_prefX hw) _, ?_, ?_, ?_⟩
  · exact WCirc.tagsIn_mono (fun t ht => by rcases ht with rfl | rfl <;> simp)
      (termCX_tagsIn P _ _ 26)
  · rw [queries_termCX]
  · intro t y _
    beta_reduce
    have hx : (Enum.equiv y.1 : ℕ) < d₀ + L := (Enum.equiv y.1).2
    exact ⟨by omega, by positivity, by positivity⟩
  · intro rt t y ht0
    obtain ⟨j, k⟩ := t
    have hj : j = 0 := Fin.ext (by simpa using ht0)
    subst hj
    simp only [OW.wordW, Fin.val_zero, ite_true]
    exact termWordRX_site P F hcw hd0 rt k y
  · intro U hU rt hrt
    have h := termCX_boundR (L := L) P hd1 hd hU hKT (fun j => (hrt j).1) hν (fun j => (hrt j).2) ht
    rw [tPortMX, basisEmb_compress] at h
    exact h
  · intro y l g hl1 hl0
    omega
  · intro t y u _
    exact trmLW_spec hT y u
  · refine ⟨tErrX (tUnErrX r d₀) 26, le_of_eq ?_,
      WImpl.extPool ((Sum.inl 0, tw₀X (IvC.fw₀ r)) : TRX K₁ q Kh r β d₀ L)
        (WImpl.extPool ((Sum.inl 0, tw₀X (IvC.fw₀ r)) : TRX K₁ q Kh r β d₀ L)
          (Explicit.xtrm_wimpl hT hKh hq (le_pow_tLX (by omega) (by omega)) hd _ _ 26))⟩
    rw [tErrX_eq, tUnErrX_eq r d₀ hd1]
    norm_num
  · rw [EOps.gates_map, EOps.gates_map]
    exact (Explicit.gates_trmOpsX_le d₀ _ _ 26).trans (le_of_eq (by ring))
  · rw [EOps.gates_map, EOps.gates_map]
    exact (Explicit.gates_trmOpsX_le d₀ _ _ 26).trans (le_of_eq (by ring))
  · -- the clean code of the data port `0` is zero
    intro a ha
    funext w
    rcases w with j | w
    · show natBits K₁ (Enum.equiv (Sum.inl a : Fin d₀ ⊕ Fin L)) j = 0
      rw [show (Enum.equiv (Sum.inl a : Fin d₀ ⊕ Fin L) : ℕ) = 0 from ha, natBits_zero_word]; rfl
    · show (twXE hT).enc (tw₀X (IvC.fw₀ r)) w = 0
      rw [twXE_zero]; rfl
  · intro l l' g g' h1 h2
    omega

end Zero

end GenA2

end RS

end Refined

end LinearQuerySynthesis
