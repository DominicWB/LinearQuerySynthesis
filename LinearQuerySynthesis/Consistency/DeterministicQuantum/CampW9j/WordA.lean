import LinearQuerySynthesis.Consistency.DeterministicQuantum.Camp.D9.OracleA
import LinearQuerySynthesis.Refined.WireColO
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.OracleA

/-!
# The column words of the new oracle and their mask parities

* `WireCA.wordA₁_col`: the first column word with amplitudes at an offset in the interval of a
  label (the package's `WireC.wordF₁_col` for `wordA₁`);
* `WireCA.wordA₂_eq`: the second column word with amplitudes;
* **`WireCA.dot_cwA`**, `dot_cwA'`: the parity of an amplitude-coefficient record word `CoefA.cwA`
  with a mask: the label code, the record fields `l`, `d` and the coefficient fields
  `CoefA.coefFieldsA` of the amplitude (the residue field is zero; the package's `WireT.dot_cw`).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace WireCA

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC ColS

section Bridge

variable {L k K₁ KW Q B : ℕ} [NeZero B] [NeZero k] [NeZero Q]

/-- **The first column word with amplitudes** at an offset in the interval of the label `x`. -/
theorem wordA₁_col (cw : RecT Q B → QC → Fin KW → ZMod 2) {mass : Fin (L + 1) × Fin k → ℚ}
    (hm : ∀ y, 0 ≤ mass y) (hS : ∑ y, mass y ≤ 1) (ph : Fin (L + 1) × Fin k → ℕ)
    (am : (Fin (L + 1) × Fin k) ⊕ Unit → QC) (t : Fin Q)
    (x : (Fin (L + 1) × Fin k) ⊕ Unit) (h1 : Fc Q mass (Enum.equiv x) ≤ t)
    (h2 : (t : ℕ) < Fc Q mass ((Enum.equiv x : ℕ) + 1)) :
    wordA₁ cw (codeCol (L := L) (K₁ := K₁) (0 : Fin k)) (ampRecs Q (colLabels L k) mass ph) am
        (lgC 0) t =
      Fin.append (natBits K₁ (codeV ((L + 1) * k) (Enum.equiv x : ℕ)))
        (cw (recOfR Q B (ampRecs Q (colLabels L k) mass ph) x) (am x)) := by
  unfold wordA₁
  rw [dite_eq_left (ColS.col_sum hm hS ph)]
  have hl : ivLabel Enum.equiv (ampRecs Q (colLabels L k) mass ph).len (ColS.col_sum hm hS ph) t =
      x :=
    TermS.ivLabel_eq _ _ _ t x (by rw [ColS.col_left hm hS]; exact h1)
      (by rw [ColS.col_left hm hS, ColS.col_len]; omega)
  rw [hl, ColS.codeCol_lgC]

/-- **The second column word with amplitudes.** -/
theorem wordA₂_eq (cw : RecT Q B → QC → Fin KW → ZMod 2) (r : Recs ((Fin (L + 1) × Fin k) ⊕ Unit))
    (am : (Fin (L + 1) × Fin k) ⊕ Unit → QC) (lb : Fin K₁ → ZMod 2) :
    wordA₂ cw (decCol (L := L) (K₁ := K₁) (0 : Fin k)) r am lb =
      Fin.append (natBits K₁ 0)
        (cw (recOfR Q B r (decCol (L := L) (K₁ := K₁) (0 : Fin k) lb))
          (am (decCol (L := L) (K₁ := K₁) (0 : Fin k) lb))) := by
  rw [wordA₂, natBits_zero_word]

end Bridge

/-- **The parity of an amplitude-coefficient record word** with a mask: the label code, the record
fields `l`, `d` and the coefficient fields of the amplitude (the residue field is zero). -/
theorem dot_cwA {K₁ q Kh r β : ℕ} (c : ℕ) (ρ : RecT (2 ^ q) (2 ^ β)) (z : QC)
    (y : Fin (K₁ + CoefW.KW q Kh r β) → ZMod 2) (G : ℕ → ℤ)
    (hG : ∀ (m : ℕ) (hm : m < K₁ + CoefW.KW q Kh r β), G m = ((y ⟨m, hm⟩).val : ℤ)) :
    ((dot (Fin.append (natBits K₁ c) (CoefA.cwA q Kh r β ρ z)) y).val : ℤ) =
      (TmC.TPar.bsum G c 0 K₁ + TmC.TPar.bsum G ρ.1 K₁ (q + 1) +
        TmC.TPar.bsum G ρ.2.1 (K₁ + (q + 1)) (q + 1) +
        CfB.dotI (CoefA.coefFieldsA Kh r ρ.2.1 z) G (K₁ + TmW.KR q β)) % 2 := by
  have hKW : CoefW.KW q Kh r β = ((q + 1) + ((q + 1) + β)) + CoefR.KC Kh r := rfl
  have hKR : CoefW.KR q β = (q + 1) + ((q + 1) + β) := rfl
  have hKR' : TmW.KR q β = (q + 1) + ((q + 1) + β) := rfl
  have hy : ∀ j : Fin (K₁ + CoefW.KW q Kh r β), ((y j).val : ℤ) = G j :=
    fun j => (hG j.1 j.2).symm
  unfold dot
  rw [Prm.val_sum_mul_zmod2]
  congr 1
  rw [Fin.sum_univ_add (a := K₁) (b := CoefW.KW q Kh r β)]
  simp only [Fin.append_left, Fin.append_right]
  unfold CoefA.cwA
  rw [Fin.sum_univ_add (a := CoefW.KR q β) (b := CoefR.KC Kh r)]
  simp only [Fin.append_left, Fin.append_right]
  unfold CoefW.recW
  rw [Fin.sum_univ_add (a := q + 1) (b := (q + 1) + β)]
  simp only [Fin.append_left, Fin.append_right]
  rw [Fin.sum_univ_add (a := q + 1) (b := β)]
  simp only [Fin.append_left, Fin.append_right]
  rw [Prm.sum_natBits K₁ c 0 G _ (fun m => by rw [hy]; simp),
    Prm.sum_natBits (q + 1) ρ.1 K₁ G _ (fun m => by rw [hy]; simp),
    Prm.sum_natBits (q + 1) ρ.2.1 (K₁ + (q + 1)) G _ (fun m => by rw [hy]; simp [Nat.add_assoc]),
    Prm.sum_natBits β (CoefA.k0 β) (K₁ + (q + 1) + (q + 1)) G _ (fun m => by
      rw [hy]; simp [Nat.add_assoc])]
  rw [show ((CoefA.k0 β : Fin (2 ^ β)) : ℕ) = 0 from rfl, Prm.bsum_zero, add_zero]
  unfold CfB.dotI
  have e : ∑ i : Fin (CoefR.KC Kh r), ((CoefA.coefFieldsA Kh r ρ.2.1 z i).val : ℤ) *
      ((y (Fin.natAdd K₁ (Fin.natAdd (CoefW.KR q β) i))).val : ℤ) =
      ∑ i : Fin (CoefR.KC Kh r), ((CoefA.coefFieldsA Kh r ρ.2.1 z i).val : ℤ) *
        G (K₁ + TmW.KR q β + i) :=
    Finset.sum_congr rfl fun i _ => by
      rw [hy]
      have hv : ((Fin.natAdd K₁ (Fin.natAdd (CoefW.KR q β) i) : Fin _) : ℕ) =
          K₁ + TmW.KR q β + i := by
        simp only [Fin.val_natAdd]; omega
      rw [hv]
  rw [e]
  ring

/-- `dot_cwA` with the fields of the record given as numbers. -/
theorem dot_cwA' {K₁ q Kh r β : ℕ} (c : ℕ) (ρ : RecT (2 ^ q) (2 ^ β)) (z : QC) {l d : ℕ}
    (hl : (ρ.1 : ℕ) = l) (hd : (ρ.2.1 : ℕ) = d)
    (y : Fin (K₁ + CoefW.KW q Kh r β) → ZMod 2) (G : ℕ → ℤ)
    (hG : ∀ (m : ℕ) (hm : m < K₁ + CoefW.KW q Kh r β), G m = ((y ⟨m, hm⟩).val : ℤ)) :
    ((dot (Fin.append (natBits K₁ c) (CoefA.cwA q Kh r β ρ z)) y).val : ℤ) =
      (TmC.TPar.bsum G c 0 K₁ + TmC.TPar.bsum G l K₁ (q + 1) +
        TmC.TPar.bsum G d (K₁ + (q + 1)) (q + 1) +
        CfB.dotI (CoefA.coefFieldsA Kh r d z) G (K₁ + TmW.KR q β)) % 2 := by
  subst hl hd
  exact dot_cwA c ρ z y G hG

end WireCA

end Refined

end LinearQuerySynthesis
