import LinearQuerySynthesis.Consistency.DeterministicQuantum.Camp.D9.OracleA
import LinearQuerySynthesis.Refined.WireColO
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.OracleA

/-!
# The amplitude bridge of the column-word block

* **`WireCA.ampC_parts`**: the selected entry `(X, Y) = (gx(x, 0), -gx(x, 1))` of a column-word
  block (the words `sP o 4`, `sP o 5` or `sP o 10`, `sP o 11` of `ClC.CPar.Col`'s prefix) is
  `2^{b_R}` times the amplitude `z` of the companion `Bin.colAmpsQB` at the label of `x`:
  `X = Re(z) 2^{b_R}`, `Y = Im(z) 2^{b_R}`;
* **`WireCA.ampC_zOfB`**: hence the amplitude read from the two words, `zOfB b_R G px py`, is `z`.

The hypotheses are the two facts of the block's outputs that the package proves (`CIn.SpecZ.g_mid`
at an eliminated index, `ColBridgeZ.lean`; `CIn.g_zero` elsewhere, `ColVal.lean`), stated on the
values. The package's analog for the phase residues is `CIn.SpecZ.ph_phX`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace WireCA

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC ColS ColZ ClC CoefA

variable {nR : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]

/-- **The selected entry of a column-word block is `2^{b_R}` times the companion's amplitude** at
the label of `xs`. -/
theorem ampC_parts {C : CPar} {o κ : ℕ} {G : ℕ → ℤ}
    {Wm : Matrix (Fin C.k ⊕ Fin C.s) (Fin C.k ⊕ Fin C.s) QC} (Kc : Code 𝔽 C.s nR)
    (zz : BGrid C.L nR) {x : (Fin C.k ⊕ Fin C.s) ⊕ Fin C.L} (hk : 0 < C.k)
    (hmid : ∀ i : Fin C.s, x = Sum.inl (Sum.inr i) → ∀ h < C.L, ∀ a : Fin C.k, ∀ q < 2,
      ((G (C.gP o h a q) : ℤ) : ℚ) = part q ((colRow C.bR (phaseQB C.bZ Kc zz)
        (QArr.ofMat ((C.Vsel κ Wm).toBlocks₂₂ * (phaseQB C.bZ Kc zz).get))
        (QArr.ofMat (C.Vsel κ Wm).toBlocks₂₁) i (h + 1)).get 0 a) * 2 ^ C.bR)
    (hzero : (∀ i : Fin C.s, x ≠ Sum.inl (Sum.inr i)) →
      ∀ h < C.L, ∀ a < C.k, ∀ q < 2, G (C.gP o h a q) = 0)
    {xs : ℕ} (hc : xs < Enum.card ((Fin (C.L + 1) × Fin C.k) ⊕ Unit)) {z : QC}
    (hz : colAmpsQB (L := C.L) C.bR C.bZ Kc (C.Vsel κ Wm) x zz (Enum.equiv.symm ⟨xs, hc⟩) = z) :
    ((C.gx (fun h a q => G (C.gP o h a q)) xs 0 : ℤ) : ℚ) = z.re * 2 ^ C.bR ∧
      ((-C.gx (fun h a q => G (C.gP o h a q)) xs 1 : ℤ) : ℚ) = z.im * 2 ^ C.bR := by
  -- the zero cases: the amplitude and the selected entry are both `0`
  have hzero' : z = 0 → (∀ q < 2, C.gx (fun h a q => G (C.gP o h a q)) xs q = 0) →
      ((C.gx (fun h a q => G (C.gP o h a q)) xs 0 : ℤ) : ℚ) = z.re * 2 ^ C.bR ∧
      ((-C.gx (fun h a q => G (C.gP o h a q)) xs 1 : ℤ) : ℚ) = z.im * 2 ^ C.bR := fun h0 hg => by
    rw [h0, hg 0 (by norm_num), hg 1 (by norm_num)]
    exact ⟨by simp, by simp⟩
  have hgx0 : ∀ q, ¬ (C.k ≤ xs ∧ xs < C.D) → C.gx (fun h a q => G (C.gP o h a q)) xs q = 0 :=
    fun q h => by unfold CPar.gx; rw [ite_eq_right h]
  by_cases hxD : xs < C.D
  · have hxc : xs < Enum.card (Fin (C.L + 1) × Fin C.k) := hxD
    rw [symm_inl hc hxc, symm_pair hxc] at hz
    -- the entry at an eliminated index read through `hmid`; elsewhere `hzero`
    have hgz : (∀ i : Fin C.s, x ≠ Sum.inl (Sum.inr i)) →
        ∀ q < 2, C.gx (fun h a q => G (C.gP o h a q)) xs q = 0 := fun hx q hq => by
      unfold CPar.gx
      split_ifs with h
      · have hh : (xs - C.k) / C.k < C.L := by
          have : xs < (C.L + 1) * C.k := hxD
          have e : xs - C.k < C.L * C.k := by rw [Nat.add_mul, one_mul] at this; omega
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact e)
        exact hzero hx _ hh _ (Nat.mod_lt _ hk) q hq
      · rfl
    rcases x with (b | i) | l
    · have hz0 : z = 0 := by rw [← hz]; rfl
      exact hzero' hz0 (hgz (fun i h => by cases h))
    · by_cases hxk : xs < C.k
      · have hz0 : z = 0 := by
          rw [← hz]
          show (if (xs / C.k : ℕ) = 0 then 0 else _) = 0
          rw [ite_eq_left (Nat.div_eq_of_lt hxk)]
        exact hzero' hz0 fun q _ => hgx0 q (by omega)
      · have hpos : 0 < xs / C.k := Nat.div_pos (by omega) hk
        have e1 : (xs - C.k) / C.k = xs / C.k - 1 := by
          have := Nat.add_div_right (xs - C.k) hk
          rw [Nat.sub_add_cancel (by omega)] at this
          omega
        have e2 : (xs - C.k) % C.k = xs % C.k := by
          conv_rhs => rw [← Nat.sub_add_cancel (show C.k ≤ xs by omega)]
          rw [Nat.add_mod_right]
        have hh : xs / C.k - 1 < C.L := by
          have : xs / C.k < C.L + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hxc)
          omega
        have g0 := hmid i rfl _ hh ⟨xs % C.k, Nat.mod_lt _ hk⟩ 0 (by norm_num)
        have g1 := hmid i rfl _ hh ⟨xs % C.k, Nat.mod_lt _ hk⟩ 1 (by norm_num)
        rw [show xs / C.k - 1 + 1 = xs / C.k by omega] at g0 g1
        have hgx : ∀ q, C.gx (fun h a q => G (C.gP o h a q)) xs q =
            G (C.gP o (xs / C.k - 1) (xs % C.k) q) := fun q => by
          unfold CPar.gx; rw [ite_eq_left ⟨by omega, hxD⟩, e1, e2]
        have hzs : z = star ((colRow C.bR (phaseQB C.bZ Kc zz)
            (QArr.ofMat ((C.Vsel κ Wm).toBlocks₂₂ * (phaseQB C.bZ Kc zz).get))
            (QArr.ofMat (C.Vsel κ Wm).toBlocks₂₁) i (xs / C.k)).get 0 ⟨xs % C.k, Nat.mod_lt _ hk⟩) := by
          rw [← hz]
          show (if (xs / C.k : ℕ) = 0 then 0 else _) = _
          rw [ite_eq_right (by omega)]
        have hX : ((C.gx (fun h a q => G (C.gP o h a q)) xs 0 : ℤ) : ℚ) = z.re * 2 ^ C.bR := by
          rw [hgx 0, g0, hzs, QC.star_re]; rfl
        have hY : ((-C.gx (fun h a q => G (C.gP o h a q)) xs 1 : ℤ) : ℚ) = z.im * 2 ^ C.bR := by
          rw [Int.cast_neg, hgx 1, g1, hzs, QC.star_im]; simp [part]
        exact ⟨hX, hY⟩
    · have hz0 : z = 0 := by rw [← hz]; rfl
      exact hzero' hz0 (hgz (fun i h => by cases h))
  · have hxD' : xs = C.D := by
      have : xs < (C.L + 1) * C.k + 1 := hc
      simp only [CPar.D] at hxD ⊢; omega
    have hu : (Enum.equiv.symm ⟨xs, hc⟩ : (Fin (C.L + 1) × Fin C.k) ⊕ Unit) = Sum.inr () := by
      subst hxD'; exact symm_unit hc
    rw [hu] at hz
    have hz0 : z = 0 := by
      rw [← hz]
      rcases x with (b | i) | l <;> rfl
    exact hzero' hz0 fun q _ => hgx0 q (by omega)

/-- **The amplitude read from the two selected words is the companion's amplitude.** -/
theorem ampC_zOfB {C : CPar} {o κ : ℕ} {G : ℕ → ℤ}
    {Wm : Matrix (Fin C.k ⊕ Fin C.s) (Fin C.k ⊕ Fin C.s) QC} (Kc : Code 𝔽 C.s nR)
    (zz : BGrid C.L nR) {x : (Fin C.k ⊕ Fin C.s) ⊕ Fin C.L} (hk : 0 < C.k)
    (hmid : ∀ i : Fin C.s, x = Sum.inl (Sum.inr i) → ∀ h < C.L, ∀ a : Fin C.k, ∀ q < 2,
      ((G (C.gP o h a q) : ℤ) : ℚ) = part q ((colRow C.bR (phaseQB C.bZ Kc zz)
        (QArr.ofMat ((C.Vsel κ Wm).toBlocks₂₂ * (phaseQB C.bZ Kc zz).get))
        (QArr.ofMat (C.Vsel κ Wm).toBlocks₂₁) i (h + 1)).get 0 a) * 2 ^ C.bR)
    (hzero : (∀ i : Fin C.s, x ≠ Sum.inl (Sum.inr i)) →
      ∀ h < C.L, ∀ a < C.k, ∀ q < 2, G (C.gP o h a q) = 0)
    {xs : ℕ} (hc : xs < Enum.card ((Fin (C.L + 1) × Fin C.k) ⊕ Unit)) {px py : ℕ}
    (hX : G px = C.gx (fun h a q => G (C.gP o h a q)) xs 0)
    (hY : G py = -C.gx (fun h a q => G (C.gP o h a q)) xs 1) :
    zOfB C.bR G px py =
      colAmpsQB (L := C.L) C.bR C.bZ Kc (C.Vsel κ Wm) x zz (Enum.equiv.symm ⟨xs, hc⟩) := by
  obtain ⟨h0, h1⟩ := ampC_parts (κ := κ) (Wm := Wm) Kc zz hk hmid hzero hc rfl
  have hE : (2 : ℚ) ^ C.bR ≠ 0 := by positivity
  apply QC.ext
  · show ((G px : ℤ) : ℚ) / 2 ^ C.bR = _
    rw [hX, h0, mul_div_cancel_right₀ _ hE]
  · show ((G py : ℤ) : ℚ) / 2 ^ C.bR = _
    rw [hY, h1, mul_div_cancel_right₀ _ hE]

end WireCA

end Refined

end LinearQuerySynthesis
