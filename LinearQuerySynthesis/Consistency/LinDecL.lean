import LinearQuerySynthesis.Elem.DenseGates
import LinearQuerySynthesis.Refined.LinSwap

/-! # Corollary D.2: the decoder gadget with a linear number of wires -/

/-! ## Section definitions (`decιa`, `decιc`, `decι_ne`, `decLpa`, `decLC`, ...) -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC Refined LX

open _root_.LinearQuerySynthesis.Dense

section DecL

variable (D e : ℕ) [NeZero D] {P : Type*} [Fintype P] [DecidableEq P]

/-- The label wires. -/
def decιa : Fin (K₁ D) ↪ DgW D e ⊕ P :=
  ⟨fun j => Sum.inl (Sum.inl (Sum.inl j)), fun a b h => by simpa using h⟩

/-- The label-word wires. -/
def decιc : Fin (K₁ D) ↪ DgW D e ⊕ P :=
  ⟨fun j => Sum.inl (Sum.inl (Sum.inr (Sum.inl j))), fun a b h => by simpa using h⟩

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem decι_ne (i j : Fin (K₁ D)) : decιa D e (P := P) i ≠ decιc D e j := by
  show (Sum.inl (Sum.inl (Sum.inl i)) : DgW D e ⊕ P) ≠ Sum.inl (Sum.inl (Sum.inr (Sum.inl j)))
  simp

/-- The ancillas of the linear label exchange, in the pool. -/
def decLpa (pa : LBsA (K₁ D) ↪ P) : LBsA (K₁ D) ↪ DgW D e ⊕ P :=
  ⟨fun a => Sum.inr (pa a), fun _ _ h => pa.injective (Sum.inr_injective h)⟩

/-- **The label exchange of Corollary D.2 with a linear number of wires.** -/
def decLC (pa : LBsA (K₁ D) ↪ P) : ECirc (DgW D e ⊕ P) :=
  lbinSwapC D (decιa D e) (decιc D e) (decι_ne D e) (decLpa D e pa)

omit [NeZero D] in
/-- **`22 K₁ + 46` ancillas.** -/
theorem card_decLA : Fintype.card (LBsA (K₁ D)) = 22 * K₁ D + 46 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, lbsG]
  omega

variable {D e}

/-- **The label exchange of `prepG`, exactly, with `22 K₁ + 46` ancillas**: the statement of
`Elem.decG_impl` for the linear circuit. -/
theorem decLG_impl (pa : LBsA (K₁ D) ↪ P) : Impl (dgEnc D e P) (ECirc.eval (decLC D e pa))
    (decGateg (K₂ := K₂ D e + Kx D e) (Q := Qn D e) (code D)) 0 := by
  rw [decGateg_eq (code D) (code_injective D)]
  unfold decLC
  refine Impl.of_lbinSwap (K := K₁ D)
    (τ := decPermg (K₂ := K₂ D e + Kx D e) (Q := Qn D e) ⟨code D, code_injective D⟩)
    (card_le D) (fa := fun y => y.1.1.val) (fc := fun y => bitsNat y.1.2.1)
    (fun y => y.1.1.2.trans_le (card_le D)) (fun y => bitsNat_lt _)
    (fun y j => dg_tgt y j) (fun y j => ?_) (fun y => ?_) (fun y => ?_) (fun a i => ?_)
    (fun y a => rfl) (fun y w hwa hwc => ?_) (fun y => decPermFung_invol _ y)
  · show (dgEnc D e P).enc y (Sum.inl (Sum.inl (Sum.inr (Sum.inl j)))) = _
    rw [dg_lab, natBits_bitsNat]
  · rw [decPermg_apply]
    by_cases h : bitsNat y.1.2.1 < D
    · simp only [h, dite_true, ite_true]
    · simp only [h, dite_false, ite_false]
  · rw [decPermg_apply]
    by_cases h : bitsNat y.1.2.1 < D
    · simp only [h, ite_true]
      exact bitsNat_natBits (y.1.1.2.trans_le (card_le D))
    · simp only [h, ite_false]
  · constructor <;> simp [decLpa, decιa, decιc]
  · rw [decPermg_apply]
    rcases w with (((j | j | j | j) | (j | j)) | p)
    · exact absurd rfl (hwa j)
    · exact absurd rfl (hwc j)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

end DecL

end Elem

end LinearQuerySynthesis
