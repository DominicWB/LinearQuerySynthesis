/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Chain

/-!
# The words of the permutation tags along the path

For a tag of a stage with field `6` (the permutation `π`) or `7` (its inverse), the word of the
evaluator's path (`Prm.pathC`) is the `K₁`-bit code of one index followed by zeros
(**`pathC_perm`**). `Prm.pIdx` is that index: it follows the path of the register number exactly as
`pathC` (the encoder register of each level decoded from `v / c_R`, the child at its grid point, the
rest `v mod c_R` passed down), and at the level of the tag it is the index of `π'(x)` or `π'⁻¹(x)`,
`x` the padded index register and `π' = π ⊕ id`. At the terminal level (no stage) the word is zero.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

/-- The encoder registers of the transition from level `i + 1`. -/
abbrev ERg (i : ℕ) : Type :=
  EncReg (M n p) (L n p) (s n (i + 1)) (Fin (dimL n i)) (WcT (K₁ n p) (K₂ n p) (Q n p))
    (Scr (K₁ n p) (K₂ n p) (Q n p))

/-- The number of values of the encoder registers of the transition from level `i + 1`. -/
abbrev cE (i : ℕ) : ℕ := Enum.card (ERg n p i)

/-- The number of register values of level `i`. -/
abbrev cR (i : ℕ) : ℕ := cRB (M n p) (L n p) (K₁ n p) (K₂ n p) (Q n p) (d₀ n) (s n) i

/-- The permutation `π ⊕ id` of the padded index register, or its inverse. -/
def permT {i : ℕ} (Uq : Matrix (Fin (dimL n (i + 1))) (Fin (dimL n (i + 1))) QC) (k : Fin 8) :
    TgR (L n p) (s n (i + 1)) (Fin (dimL n i)) ≃ TgR (L n p) (s n (i + 1)) (Fin (dimL n i)) :=
  if k = 6 then Equiv.sumCongr (execPerm (stW n Uq) (dfltRow n p i)) (Equiv.refl (Fin (L n p)))
  else (Equiv.sumCongr (execPerm (stW n Uq) (dfltRow n p i)) (Equiv.refl (Fin (L n p)))).symm

/-- **The index of the word of a permutation tag along the path of the register number `v`.** -/
def pIdx : (i : ℕ) → Matrix (Fin (dimL n i)) (Fin (dimL n i)) QC → Fin (J n + 1) × Fin 8 → ℕ → ℕ
  | 0, _, _, _ => 0
  | i + 1, Uq, t, v =>
    if h : v / cR n p i < cE n p i then
      if t.1 = Fin.ofNat (J n + 1) (i + 1) then
        (Enum.equiv (permT n p Uq t.2 (Enum.equiv.symm ⟨v / cR n p i, h⟩ : ERg n p i).1) : ℕ)
      else pIdx i (chM n p Uq (Enum.equiv.symm ⟨v / cR n p i, h⟩ : ERg n p i).2.1.1.1) t
        (v % cR n p i)
    else 0

/-- **The word of a permutation tag** is the code of `pIdx` followed by zeros. -/
theorem pathC_perm {t : Fin (J n + 1) × Fin 8} (ht : t.2 = 6 ∨ t.2 = 7) :
    ∀ (i : ℕ) (Uq : Matrix (Fin (dimL n i)) (Fin (dimL n i)) QC) (v : ℕ),
      (pathC n p i Uq t v).val = Fin.append (natBits (K₁ n p) (pIdx n p i Uq t v)) 0
  | 0, Uq, v => by
    have : NeZero (dimR (d₀ n) (s n) 0) := ⟨by have := dimR_pos (s n) (ok n p).hd0 0; omega⟩
    rw [pathC, pIdx, natBits_zero_word, append_zero_zero]
    have h0 : t ≠ ((0 : Fin (J n + 1)), (0 : Fin 8)) := fun h => by
      rw [h] at ht; simp at ht
    have h1 : t ≠ ((0 : Fin (J n + 1)), (1 : Fin 8)) := fun h => by
      rw [h] at ht; simp at ht
    split_ifs with h
    · simp only [termWordC, h0, h1, ite_false]
    · rfl
  | i + 1, Uq, v => by
    have : NeZero (dimR (d₀ n) (s n) i) := ⟨by have := dimR_pos (s n) (ok n p).hd0 i; omega⟩
    have hπ : (Exec.permC (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv)
        (dfltRow n p i)).val).val = execPerm (stW n Uq) (dfltRow n p i) := by
      rw [Exec.permC, Cnt.val_mk, execRowsC_val]; rfl
    rw [pathC, pIdx]
    dsimp only
    split_ifs with h hti
    · rw [Cnt.val_mk, recWordC_val n p _ _ t hti _ (fun _ _ _ => 0)]
      rcases ht with h6 | h7
      · have ht6 : t = tgAt (J n) i 6 := Prod.ext hti h6
        rw [ht6]
        simp only [stageWordR, permT, tgAt, codePerm, enumCode, hπ]
        simp
      · have ht7 : t = tgAt (J n) i 7 := Prod.ext hti h7
        rw [ht7]
        simp only [stageWordR, permT, tgAt, codePerm, enumCode, hπ]
        simp
    · rw [Cnt.val_mk, pathC_perm ht i]
      have hC : ∀ z : Grid (M n p) (L n p), (childQC (Uq.submatrix finSumFinEquiv finSumFinEquiv)
          (Exec.permC (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv)
            (dfltRow n p i)).val).val (KM n p) (P n p) (Dτ n p + 5 * (i + 1)) z).val.get =
            chM n p Uq z := fun z =>
        (congrArg QArr.get (childQC_val (Uq.submatrix finSumFinEquiv finSumFinEquiv)
          (Exec.permC (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv)
            (dfltRow n p i)).val).val (KM n p) (P n p) (Dτ n p + 5 * (i + 1)) z)).trans
          (congrArg (fun π : Equiv.Perm (Fin (dimL n i) ⊕ Fin (s n (i + 1))) =>
            (childQ (stW n Uq) π (KM n p) (P n p) (tLev n p i) z).get) hπ)
      rw [hC]
    · rw [natBits_zero_word, append_zero_zero]

end Prm

end LinearQuerySynthesis
