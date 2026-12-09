/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrSem
import LinearQuerySynthesis.Refined.ColAnalyticB

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The words of the column sites of the refined oracle

* `ColB.colRecsQB_eq`: the column records of the binary grid are the records `colRecsZ` for the
  phase matrix `phaseQB b_Z K z`;
* **`AddrS.WB_col`**: at the sites `(i + 1, 0)`, `(i + 1, 1)`, `(i + 1, 4)`, `(i + 1, 5)` the word
  of the level-`(i + 1)` tree is the first or second record word of the column records of the
  permuted matrix `P_π⁻¹ W` (kinds `0`, `1`) or of its adjoint (kinds `4`, `5`), at the label, the
  grid point, the offset and the label word of the encoder register.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace ColB

open Exec Bin ColZ

theorem colRecsQB_eq {k s L : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {nR : ℕ}
    (Q prec bB bR bZ : ℕ) (Kc : Code 𝔽 s nR) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (z : BGrid L nR) :
    colRecsQB Q prec bB bR bZ Kc Vq x z = colRecsZ Q prec bB bR (phaseQB bZ Kc z) Vq x := by
  rcases x with (b | i) | l <;> rfl

end ColB

namespace AddrS

open SLC XC Exec CholE Matrix ChainC Bin

section Col

variable {J L nR K₁ KW Q B : ℕ} [NeZero Q] [NeZero B] (F : PrepFam KW Q B) {d₀ : ℕ}
  (hd0 : 1 ≤ d₀) {s : ℕ → ℕ}
  (RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))
  {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] (Kf : (s : ℕ) → Code 𝔽 s nR)
  (Qr prec bB bR bZ Dτ : ℕ)

/-- **The words of the column sites** of the level `i + 1`. -/
theorem WB_col (v : ℕ) {i : ℕ} [NeZero (dimR d₀ s i)]
    (hpos : 0 < Bin.cRB L nR K₁ KW Q d₀ s (i + 1)) (U : Mat d₀ s (i + 1)) (c : Fin 8) :
    Bin.WB J F L nR K₁ d₀ hd0 s RR (i + 1)
        (Bin.qTreeB (L := L) RowSelector.onePass Qr prec bB bR bZ Dτ Kf d₀ hd0 s (i + 1) U)
        (tgAt J i c) (v % Bin.cRB L nR K₁ KW Q d₀ s (i + 1)) =
      if c = 0 then wordF₁ F (codeCol (K₁ := K₁) (L := L) (0 : Fin (dimR d₀ s i)))
          (colRecsQB Qr prec bB bR bZ (Kf (s (i + 1)))
            (permRowsQ (onePassPerm (U.submatrix finSumFinEquiv finSumFinEquiv))
              (U.submatrix finSumFinEquiv finSumFinEquiv))
            (Enum.equiv.symm ⟨_, enc_lt hpos v⟩ : ERg L nR K₁ KW Q d₀ s i).1
            (Enum.equiv.symm ⟨_, enc_lt hpos v⟩ : ERg L nR K₁ KW Q d₀ s i).2.1.1.1)
          (lgC 0) (Enum.equiv.symm ⟨_, enc_lt hpos v⟩ : ERg L nR K₁ KW Q d₀ s i).2.1.2.2.2.1
      else if c = 1 then wordF₂ F (decCol (K₁ := K₁) (L := L) (0 : Fin (dimR d₀ s i)))
          (colRecsQB Qr prec bB bR bZ (Kf (s (i + 1)))
            (permRowsQ (onePassPerm (U.submatrix finSumFinEquiv finSumFinEquiv))
              (U.submatrix finSumFinEquiv finSumFinEquiv))
            (Enum.equiv.symm ⟨_, enc_lt hpos v⟩ : ERg L nR K₁ KW Q d₀ s i).1
            (Enum.equiv.symm ⟨_, enc_lt hpos v⟩ : ERg L nR K₁ KW Q d₀ s i).2.1.1.1)
          (Enum.equiv.symm ⟨_, enc_lt hpos v⟩ : ERg L nR K₁ KW Q d₀ s i).2.1.2.2.1.1
      else if c = 4 then wordF₁ F (codeCol (K₁ := K₁) (L := L) (0 : Fin (dimR d₀ s i)))
          (colRecsQB Qr prec bB bR bZ (Kf (s (i + 1)))
            (permRowsQ (onePassPerm (U.submatrix finSumFinEquiv finSumFinEquiv))
              (U.submatrix finSumFinEquiv finSumFinEquiv))ᴴ
            (Enum.equiv.symm ⟨_, enc_lt hpos v⟩ : ERg L nR K₁ KW Q d₀ s i).1
            (Enum.equiv.symm ⟨_, enc_lt hpos v⟩ : ERg L nR K₁ KW Q d₀ s i).2.1.1.1)
          (lgC 0) (Enum.equiv.symm ⟨_, enc_lt hpos v⟩ : ERg L nR K₁ KW Q d₀ s i).2.1.2.2.2.1
      else if c = 5 then wordF₂ F (decCol (K₁ := K₁) (L := L) (0 : Fin (dimR d₀ s i)))
          (colRecsQB Qr prec bB bR bZ (Kf (s (i + 1)))
            (permRowsQ (onePassPerm (U.submatrix finSumFinEquiv finSumFinEquiv))
              (U.submatrix finSumFinEquiv finSumFinEquiv))ᴴ
            (Enum.equiv.symm ⟨_, enc_lt hpos v⟩ : ERg L nR K₁ KW Q d₀ s i).1
            (Enum.equiv.symm ⟨_, enc_lt hpos v⟩ : ERg L nR K₁ KW Q d₀ s i).2.1.1.1)
          (Enum.equiv.symm ⟨_, enc_lt hpos v⟩ : ERg L nR K₁ KW Q d₀ s i).2.1.2.2.1.1
      else Bin.WB J F L nR K₁ d₀ hd0 s RR (i + 1)
        (Bin.qTreeB (L := L) RowSelector.onePass Qr prec bB bR bZ Dτ Kf d₀ hd0 s (i + 1) U)
        (tgAt J i c) (v % Bin.cRB L nR K₁ KW Q d₀ s (i + 1)) := by
  have hlt' : v % Bin.cRB L nR K₁ KW Q d₀ s (i + 1) / Bin.cRB L nR K₁ KW Q d₀ s i <
      Enum.card (Bin.EncReg L nR (s (i + 1)) (Fin (dimR d₀ s i)) (WcTF K₁ KW Q)
        (ScrF K₁ KW Q)) := enc_lt hpos v
  split_ifs with h0 h1 h4 h5
  · subst h0
    simp only [Bin.WB]
    unfold Bin.stageWordNF
    simp only [hlt', ↓reduceDIte]
    rw [Bin.stageWordRF_tg F (tgAt_injective J i)]
    rfl
  · subst h1
    simp only [Bin.WB]
    unfold Bin.stageWordNF
    simp only [hlt', ↓reduceDIte]
    rw [Bin.stageWordRF_tg F (tgAt_injective J i)]
    rfl
  · subst h4
    simp only [Bin.WB]
    unfold Bin.stageWordNF
    simp only [hlt', ↓reduceDIte]
    rw [Bin.stageWordRF_tg F (tgAt_injective J i)]
    rfl
  · subst h5
    simp only [Bin.WB]
    unfold Bin.stageWordNF
    simp only [hlt', ↓reduceDIte]
    rw [Bin.stageWordRF_tg F (tgAt_injective J i)]
    rfl
  · rfl

end Col

end AddrS

end Refined

end LinearQuerySynthesis
