/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.ColBridge

/-!
# The column-word block for any phase matrix

The bridge of `FbCirc/ColBridge.lean` with the phase matrix `Z̃` of the records as a parameter
instead of the phases `phaseQ` of the prime-modulus grid, so that it applies to the phases
`phaseQB` of the binary grid.

* `ColZ.cMassZ`, `ColZ.cPhZ`, `ColZ.colRecsZ`: the column records for a phase matrix `Z̃`;
* `ClC.CPar.CIn.SpecZ`: the data read by the block, with `Z̃ = diag(Zd c)`;
* **`col_par1Z`, `col_par2Z`**: the parities of the block are the parities of the complete column
  words of `colRecsZ` with the mask.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace ColZ

open Exec Matrix FbC

section Recs

variable {k s L : ℕ}

/-- The masses of the column records of the index `x` for the phase matrix `Zt`. -/
def cMassZ (bR : ℕ) (Zt : QArr s s) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) : Fin (L + 1) × Fin k → ℚ :=
  match x with
  | Sum.inl (Sum.inl b) => keptMass b
  | Sum.inl (Sum.inr i) =>
    colMassQ bR Zt (QArr.ofMat (Vq.toBlocks₂₂ * Zt.get)) (QArr.ofMat Vq.toBlocks₂₁) i
  | Sum.inr _ => fun _ => 0

/-- The phase residues of the column records of the index `x` for the phase matrix `Zt`. -/
def cPhZ (prec bB bR : ℕ) (Zt : QArr s s) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) : Fin (L + 1) × Fin k → ℕ :=
  match x with
  | Sum.inl (Sum.inl _) => fun _ => 0
  | Sum.inl (Sum.inr i) =>
    colPhQ prec bB bR Zt (QArr.ofMat (Vq.toBlocks₂₂ * Zt.get)) (QArr.ofMat Vq.toBlocks₂₁) i
  | Sum.inr _ => fun _ => 0

/-- **The column records for a phase matrix `Zt`.** -/
def colRecsZ (Q prec bB bR : ℕ) (Zt : QArr s s) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) : Recs ((Fin (L + 1) × Fin k) ⊕ Unit) :=
  ampRecs Q (colLabels L k) (cMassZ bR Zt Vq x) (cPhZ prec bB bR Zt Vq x)

theorem cMassZ_nonneg (bR : ℕ) (Zt : QArr s s) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (y : Fin (L + 1) × Fin k) :
    0 ≤ cMassZ bR Zt Vq x y := by
  rcases x with (b | i) | l
  · show 0 ≤ keptMass b y
    unfold keptMass; split_ifs <;> norm_num
  · show 0 ≤ colMassQ _ _ _ _ i y
    unfold colMassQ; split_ifs
    · exact le_rfl
    · unfold QC.normSq
      exact mul_nonneg (by positivity) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  · exact le_rfl

theorem cPhZ_lt (prec bB bR : ℕ) (Zt : QArr s s) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (y : Fin (L + 1) × Fin k) :
    cPhZ prec bB bR Zt Vq x y < 2 ^ bB := by
  rcases x with (b | i) | l
  · exact Nat.two_pow_pos _
  · show colPhQ _ _ _ _ _ _ i y < _
    unfold colPhQ angleIdx; split_ifs
    · exact Nat.two_pow_pos _
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact Nat.two_pow_pos _

end Recs

end ColZ

namespace ClC

namespace CPar

open SLC SLC.WExp Exec FbC Matrix ColS ColZ

namespace CIn

variable {C : CPar} {pq pρ pκ pW pB o : ℕ} {G : ℕ → ℤ} {qr ρ κ A : ℕ}

/-- **The data of the column records read by the block**: the scanned words hold `W`, the bit
words hold the exponents `c_j` of the phase point `z` (frequency modulus `P`), and the padded
index is the index of the column label `x`. -/
structure SpecZ (S : C.CIn pq pρ pκ pW pB o G qr ρ κ A)
    (Wm : Matrix (Fin C.k ⊕ Fin C.s) (Fin C.k ⊕ Fin C.s) QC) (cz : ℕ → ℕ) (Zt : QArr C.s C.s)
    (x : (Fin C.k ⊕ Fin C.s) ⊕ Fin C.L) : Prop where
  hW : C.RepW G pW Wm
  hB : C.RepB G pB cz
  hcz : ∀ j < C.s, cz j < 2 ^ C.K
  hbR : C.bR ≤ C.bZ
  hZ : Zt.get = diagonal (C.Zd cz)
  hρx : ρ = (Enum.equiv x : ℕ)

namespace SpecZ

variable {S : C.CIn pq pρ pκ pW pB o G qr ρ κ A}
  {Wm : Matrix (Fin C.k ⊕ Fin C.s) (Fin C.k ⊕ Fin C.s) QC} {cz : ℕ → ℕ} {Zt : QArr C.s C.s}
  {x : (Fin C.k ⊕ Fin C.s) ⊕ Fin C.L}

/-- The masses of the records. -/
abbrev ms (_T : S.SpecZ Wm cz Zt x) : Fin (C.L + 1) × Fin C.k → ℚ :=
  cMassZ C.bR Zt (C.Vsel κ Wm) x

/-- The phase residues of the records. -/
abbrev phs (_T : S.SpecZ Wm cz Zt x) : Fin (C.L + 1) × Fin C.k → ℕ :=
  cPhZ C.prec C.bB C.bR Zt (C.Vsel κ Wm) x

/-- The output numerators of the block. -/
abbrev gv (_T : S.SpecZ Wm cz Zt x) : ℕ → ℕ → ℕ → ℤ := fun h a q => G (C.gP o h a q)

variable (T : S.SpecZ Wm cz Zt x)
include T

/-- The outputs of the block for the eliminated label `inr i`. -/
theorem g_mid {i : Fin C.s} (hx : x = Sum.inl (Sum.inr i)) {h : ℕ} (hL : h < C.L) (a : Fin C.k)
    {q : ℕ} (hq : q < 2) :
    ((G (C.gP o h a q) : ℤ) : ℚ) = part q ((colRow C.bR (Zt)
      (QArr.ofMat ((C.Vsel κ Wm).toBlocks₂₂ * (Zt).get))
      (QArr.ofMat (C.Vsel κ Wm).toBlocks₂₁) i (h + 1)).get 0 a) * 2 ^ C.bR := by
  have hρi : ρ = C.k + i := by rw [T.hρx, hx]; rfl
  exact S.g_val T.hW T.hB T.hcz T.hbR T.hZ (by rw [QArr.get_ofMat, T.hZ]) (QArr.get_ofMat _) i hρi
    hL a hq

omit T in
theorem mass_arith (m : ℕ) (G0 G1 : ℤ) (g : QC) (b : ℕ) (h0 : (G0 : ℚ) = part 0 g * 2 ^ b)
    (h1 : (G1 : ℚ) = part 1 g * 2 ^ b) :
    ((((m : ℕ) : ℤ) * (G0 * G0 + G1 * G1) : ℤ) : ℚ) / 2 ^ (2 * b + 2) =
      (m : ℚ) / 4 * QC.normSq g := by
  push_cast
  rw [h0, h1, show part 0 g = g.re from rfl, show part 1 g = g.im from rfl]
  unfold QC.normSq
  rw [pow_add, show (2 : ℚ) ^ (2 * b) = (2 ^ b) ^ 2 by rw [← pow_mul, mul_comm]]
  field_simp
  ring

/-- **The mass numerators are the masses of the records.** -/
theorem MN_mOf {y : ℕ} (hy : y < C.D) :
    ((C.MN ρ T.gv y : ℤ) : ℚ) / 2 ^ C.eM = mOf T.ms y := by
  have hk := S.hk
  have hyc : y < Enum.card (Fin (C.L + 1) × Fin C.k) := hy
  unfold mOf
  rw [dite_eq_left hyc, symm_pair hyc]
  have hρ := T.hρx
  have hD : C.D = C.k + C.L * C.k := by simp only [CPar.D]; ring
  rcases x with (b | i) | l
  · have hρb : ρ = b := hρ
    have hb := b.2
    show _ = keptMass b _
    unfold keptMass MN
    by_cases hyk : y < C.k
    · rw [ite_eq_left hyk]
      have hy0 : y / C.k = 0 := Nat.div_eq_of_lt hyk
      have hym : y % C.k = y := Nat.mod_eq_of_lt hyk
      by_cases hby : ρ = y
      · rw [ite_eq_left hby, ite_eq_left ⟨hy0, Fin.ext (show y % C.k = (b : ℕ) by omega)⟩]
        push_cast
        rw [show C.eM = 2 * C.bR + 2 from rfl, pow_add, div_eq_iff (by positivity)]
        ring
      · rw [ite_eq_right hby, ite_eq_right (fun h => hby (by
          have : y % C.k = (b : ℕ) := congrArg Fin.val h.2
          omega))]
        simp
    · have hpos : 0 < y / C.k := Nat.div_pos (by omega) hk
      rw [ite_eq_right hyk, ite_eq_right (by omega), ite_eq_right (fun h => by
        have : y / C.k = 0 := h.1
        omega)]
      simp
  · have hρi : ρ = C.k + i := hρ
    have hi := i.2
    show _ = colMassQ C.bR _ _ _ i _
    unfold colMassQ MN
    by_cases hyk : y < C.k
    · rw [ite_eq_left hyk, ite_eq_right (by omega),
        ite_eq_left (show (((⟨y / C.k, _⟩ : Fin (C.L + 1))) : ℕ) = 0 from Nat.div_eq_of_lt hyk)]
      simp
    · have hcond : C.k ≤ ρ ∧ ρ < C.d := by simp only [CPar.d]; omega
      rw [ite_eq_right hyk, ite_eq_left hcond]
      have hpos : 0 < y / C.k := Nat.div_pos (by omega) hk
      rw [ite_eq_right (show (((⟨y / C.k, _⟩ : Fin (C.L + 1))) : ℕ) ≠ 0 by
        show y / C.k ≠ 0
        omega)]
      have e1 : (y - C.k) / C.k = y / C.k - 1 := by
        have := Nat.add_div_right (y - C.k) hk
        rw [Nat.sub_add_cancel (by omega)] at this
        omega
      have e2 : (y - C.k) % C.k = y % C.k := by
        conv_rhs => rw [← Nat.sub_add_cancel (show C.k ≤ y by omega)]
        rw [Nat.add_mod_right]
      rw [e1, e2]
      have hh : y / C.k - 1 < C.L := by
        have : y / C.k < C.L + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hyc)
        omega
      have g0 := T.g_mid rfl hh ⟨y % C.k, Nat.mod_lt _ hk⟩ (q := 0) (by norm_num)
      have g1 := T.g_mid rfl hh ⟨y % C.k, Nat.mod_lt _ hk⟩ (q := 1) (by norm_num)
      rw [show y / C.k - 1 + 1 = y / C.k by omega] at g0 g1 ⊢
      exact mass_arith (y / C.k) _ _ _ C.bR g0 g1
  · have hρl : ρ = C.k + C.s + l := hρ
    show _ = (0 : ℚ)
    unfold MN
    by_cases hyk : y < C.k
    · rw [ite_eq_left hyk, ite_eq_right (by omega)]; simp
    · rw [ite_eq_right hyk, ite_eq_right (by simp only [CPar.d]; omega)]; simp

/-- The prefix sums of the mass numerators are the cumulative masses of the records. -/
theorem PN_sum {x' : ℕ} (hx : x' ≤ C.D) :
    ((C.PN ρ T.gv x' : ℤ) : ℚ) / 2 ^ C.eM = ∑ y ∈ Finset.range x', mOf T.ms y := by
  unfold PN
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun y hy => T.MN_mOf (by have := Finset.mem_range.1 hy; omega)

/-- **The floors of the block are the floors of the records.** -/
theorem FN_Fc {x' : ℕ} (hx : x' ≤ C.D) : C.FN ρ T.gv x' = Fc C.Q T.ms x' := by
  rw [Fc, flI_le_card C.Q T.ms (show x' ≤ Enum.card (Fin (C.L + 1) × Fin C.k) from hx),
    ← T.PN_sum hx]
  have hP := PN_nonneg (C := C) ρ T.gv x'
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C.PN ρ T.gv x' = (N : ℤ) := ⟨_, (Int.toNat_of_nonneg hP).symm⟩
  unfold FN
  rw [hN, Int.toNat_natCast]
  have e : ((C.Q : ℕ) : ℚ) * (((N : ℤ) : ℚ) / 2 ^ C.eM) =
      ((N * 2 ^ C.qQ : ℕ) : ℚ) / ((2 ^ C.eM : ℕ) : ℚ) := by
    push_cast; ring
  rw [e, Nat.floor_div_eq_div]

/-- The right ends of the intervals. -/
theorem FRN_Fc {x' : ℕ} (hx : x' ≤ C.D) : C.FRN ρ T.gv x' = Fc C.Q T.ms (x' + 1) := by
  unfold FRN
  split_ifs with h
  · exact T.FN_Fc (by omega)
  · have : x' = C.D := by omega
    subst this
    exact (flI_top C.Q T.ms).symm

/-- The last floor is at most `Q` when the masses sum to at most `1`. -/
theorem FN_D_le (hsum : ∑ y, T.ms y ≤ 1) : C.FN ρ T.gv C.D ≤ C.Q := by
  rw [T.FN_Fc le_rfl]
  exact Fc_le (cMassZ_nonneg _ _ _ _) hsum (Nat.le_succ _)

/-- **The phase residues of the block are those of the records.** -/
theorem ph_phX {xs : ℕ} (hxs : xs ≤ C.D) {px py : ℕ} (hX : G px = C.gx T.gv xs 0)
    (hY : G py = -C.gx T.gv xs 1) (hc : xs < Enum.card ((Fin (C.L + 1) × Fin C.k) ⊕ Unit)) :
    C.flN ρ xs * angleIdx C.prec C.bB (zOfB C.bR G px py) =
      phX T.phs (Enum.equiv.symm ⟨xs, hc⟩) := by
  have hk := S.hk
  have hρ := T.hρx
  by_cases hxD : xs < C.D
  · have hxc : xs < Enum.card (Fin (C.L + 1) × Fin C.k) := hxD
    rw [symm_inl hc hxc, symm_pair hxc]
    show _ = T.phs _
    rcases x with (b | i) | l
    · have hρb : ρ = b := hρ
      have hb := b.2
      rw [show C.flN ρ xs = 0 by unfold flN; rw [ite_eq_right (by omega)], zero_mul]
      rfl
    · have hρi : ρ = C.k + i := hρ
      have hi := i.2
      show _ = colPhQ C.prec C.bB C.bR _ _ _ i _
      unfold colPhQ
      by_cases hxk : xs < C.k
      · rw [show C.flN ρ xs = 0 by unfold flN; rw [ite_eq_right (by omega)], zero_mul,
          ite_eq_left (show (((⟨xs / C.k, _⟩ : Fin (C.L + 1))) : ℕ) = 0 from Nat.div_eq_of_lt hxk)]
      · have hpos : 0 < xs / C.k := Nat.div_pos (by omega) hk
        rw [show C.flN ρ xs = 1 by unfold flN; rw [ite_eq_left (by simp only [CPar.d]; omega)], one_mul,
          ite_eq_right (show (((⟨xs / C.k, _⟩ : Fin (C.L + 1))) : ℕ) ≠ 0 by
            show xs / C.k ≠ 0
            omega)]
        congr 1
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
        have g0 : ((G (C.gP o (xs / C.k - 1) (xs % C.k) 0) : ℤ) : ℚ) = _ :=
          T.g_mid rfl hh ⟨xs % C.k, Nat.mod_lt _ hk⟩ (q := 0) (by norm_num)
        have g1 : ((G (C.gP o (xs / C.k - 1) (xs % C.k) 1) : ℤ) : ℚ) = _ :=
          T.g_mid rfl hh ⟨xs % C.k, Nat.mod_lt _ hk⟩ (q := 1) (by norm_num)
        rw [show xs / C.k - 1 + 1 = xs / C.k by omega] at g0 g1
        have hgx : ∀ q, C.gx T.gv xs q = G (C.gP o (xs / C.k - 1) (xs % C.k) q) := fun q => by
          unfold gx; rw [ite_eq_left ⟨by omega, hxD⟩, e1, e2]
        apply QC.ext
        · show ((G px : ℤ) : ℚ) / 2 ^ C.bR = _
          rw [hX, hgx 0, g0, mul_div_cancel_right₀ _ (by positivity)]
          rfl
        · show ((G py : ℤ) : ℚ) / 2 ^ C.bR = _
          rw [hY, hgx 1, Int.cast_neg, g1, neg_div, mul_div_cancel_right₀ _ (by positivity)]
          rfl
    · have hρl : ρ = C.k + C.s + l := hρ
      rw [show C.flN ρ xs = 0 by unfold flN; rw [ite_eq_right (by simp only [CPar.d]; omega)], zero_mul]
      rfl
  · have hxD' : xs = C.D := by omega
    subst hxD'
    have hu : (Enum.equiv.symm ⟨C.D, hc⟩ : (Fin (C.L + 1) × Fin C.k) ⊕ Unit) = Sum.inr () :=
      symm_unit hc
    rw [hu, show C.flN ρ C.D = 0 by unfold flN; rw [ite_eq_right (by omega)], zero_mul]
    rfl

/-- **The outputs of the block are at most `2^{b_R + 1}`.** -/
theorem gv_bd
    (hpo : ∀ (i : Fin C.s) {h : ℕ}, h < C.L → ∀ (a : Fin C.k) (q : ℕ),
      |part q ((pathOut C.bR (pathRow C.bR Zt
        (QArr.ofMat ((C.Vsel κ Wm).toBlocks₂₂ * Zt.get)) i h)
        (QArr.ofMat (C.Vsel κ Wm).toBlocks₂₁)).get 0 a)| ≤ 2) :
    ∀ h < C.L, ∀ a < C.k, ∀ q < 2, (G (C.gP o h a q)).natAbs ≤ 2 ^ (C.bR + 1) := by
  intro h hh a ha q hq
  have hρ := T.hρx
  rcases x with (b | i) | l
  · have hρb : ρ = b := hρ
    have hb := b.2
    rw [S.g_zero (by omega) hh ha hq]; simp
  · have g0 : ((G (C.gP o h a q) : ℤ) : ℚ) = _ := T.g_mid rfl hh ⟨a, ha⟩ hq
    have hp := hpo i hh ⟨a, ha⟩ q
    have h1 : |((G (C.gP o h a q) : ℤ) : ℚ)| ≤ 2 ^ (C.bR + 1) := by
      rw [g0, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ C.bR), pow_succ]
      have : (0 : ℚ) < 2 ^ C.bR := by positivity
      exact (mul_le_mul_of_nonneg_right hp this.le).trans (le_of_eq (by ring))
    have h2 : (((G (C.gP o h a q)).natAbs : ℕ) : ℚ) ≤ ((2 ^ (C.bR + 1) : ℕ) : ℚ) := by
      rw [Nat.cast_natAbs]; push_cast; exact h1
    exact_mod_cast h2
  · have hρl : ρ = C.k + C.s + l := hρ
    rw [S.g_zero (by simp only [CPar.d]; omega) hh ha hq]; simp

end SpecZ

end CIn

namespace CIn2

open ColS

variable {C : CPar} {pq pρ pκ pW pB o : ℕ} {G : ℕ → ℤ} {qr ρ κ A : ℕ}
  {Wm : Matrix (Fin C.k ⊕ Fin C.s) (Fin C.k ⊕ Fin C.s) QC} {cz : ℕ → ℕ} {Zt : QArr C.s C.s}
  {x : (Fin C.k ⊕ Fin C.s) ⊕ Fin C.L}

/-- **The parity of the first column word**: `P₁ mod 2` is the parity of the complete first
column word of the records with the mask. -/
theorem col_par1Z [NeZero C.k] (S2 : C.CIn2 pq pρ pκ pW pB o G qr ρ κ A)
    (T : S2.toCIn.SpecZ Wm cz Zt x) (hsum : ∑ y, T.ms y ≤ 1)
    (hrec : (C.Q + 1) * (C.Q + 1) * 2 ^ C.bB ≤ 2 ^ C.K₂)
    {mk : Fin (C.K₁ + (C.K₂ + (C.Kh + C.bF))) → ZMod 2}
    (hmask : ∀ (m : ℕ) (hm : m < C.K₁ + (C.K₂ + (C.Kh + C.bF))), G m = ((mk ⟨m, hm⟩).val : ℤ))
    (t : Fin C.Q) (ht : (t : ℕ) = C.tN qr) :
    G (C.oT o) % 2 = ((dot (gWord C.K₁ C.K₂ C.Q (2 ^ C.bB) C.Kh C.bF
      (wordR₁ C.K₁ C.K₂ C.Q (2 ^ C.bB) (codeCol (L := C.L) (0 : Fin C.k))
        (colRecsZ C.Q C.prec C.bB C.bR Zt (C.Vsel κ Wm) x) (lgC 0) t)) mk).val : ℤ) := by
  have hm := cMassZ_nonneg C.bR Zt (C.Vsel κ Wm) x
  have hph := cPhZ_lt C.prec C.bB C.bR Zt (C.Vsel κ Wm) x
  obtain ⟨hk1D, hk1a, hk1b⟩ := k1N_spec (C := C) (ρ := ρ) (gv := S2.gW) S2.tQ
  have hk1c : S2.k1 < Enum.card ((Fin (C.L + 1) × Fin C.k) ⊕ Unit) := Nat.lt_succ_of_le hk1D
  have hx₁ : ((Enum.equiv (Enum.equiv.symm ⟨S2.k1, hk1c⟩ : (Fin (C.L + 1) × Fin C.k) ⊕ Unit) :
      Fin _) : ℕ) = S2.k1 := by rw [Equiv.apply_symm_apply]
  have hFN := T.FN_Fc hk1D
  have hFR := T.FRN_Fc hk1D
  rw [show colRecsZ C.Q C.prec C.bB C.bR Zt (C.Vsel κ Wm) x = ampRecs C.Q (colLabels C.L C.k) (cMassZ C.bR Zt (C.Vsel κ Wm) x) (cPhZ C.prec C.bB C.bR Zt (C.Vsel κ Wm) x) from rfl, wordR₁_col hm hsum hph t (Enum.equiv.symm ⟨S2.k1, hk1c⟩)
    (by rw [hx₁, ← hFN, ht]; exact hk1a) (by rw [hx₁, ← hFR, ht]; exact hk1b), hx₁]
  have hl : Fc C.Q T.ms S2.k1 ≤ C.Q := Fc_le hm hsum (le_trans hk1D (Nat.le_succ _))
  have hr : Fc C.Q T.ms (S2.k1 + 1) ≤ C.Q := Fc_le hm hsum (Nat.succ_le_succ hk1D)
  have hp : phX T.phs (Enum.equiv.symm ⟨S2.k1, hk1c⟩) < 2 ^ C.bB := by
    rcases (Enum.equiv.symm ⟨S2.k1, hk1c⟩ : (Fin (C.L + 1) × Fin C.k) ⊕ Unit) with y | u
    · exact hph y
    · exact Nat.two_pow_pos _
  rw [TermS.gWord_rec _ hl ((Nat.sub_le _ _).trans hr) hp hrec, Prm.dot_four _ _ _ _ mk G hmask,
    S2.P1_val, ← hFN, ← hFR, ← T.ph_phX hk1D S2.X1_val S2.Y1_val hk1c]
  rfl

/-- **The parity of the second column word**: `P₂ mod 2` is the parity of the complete second
column word of the records at the label word `lb` with the mask. -/
theorem col_par2Z [NeZero C.k] (S2 : C.CIn2 pq pρ pκ pW pB o G qr ρ κ A)
    (T : S2.toCIn.SpecZ Wm cz Zt x) (hsum : ∑ y, T.ms y ≤ 1)
    (hrec : (C.Q + 1) * (C.Q + 1) * 2 ^ C.bB ≤ 2 ^ C.K₂)
    {mk : Fin (C.K₁ + (C.K₂ + (C.Kh + C.bF))) → ZMod 2}
    (hmask : ∀ (m : ℕ) (hm : m < C.K₁ + (C.K₂ + (C.Kh + C.bF))), G m = ((mk ⟨m, hm⟩).val : ℤ))
    (lb : Fin C.K₁ → ZMod 2) (hlb : bitsNat lb = C.NN qr) :
    G (C.oT o + 1) % 2 = ((dot (gWord C.K₁ C.K₂ C.Q (2 ^ C.bB) C.Kh C.bF
      (wordR₂ C.K₁ C.K₂ C.Q (2 ^ C.bB) (decCol (L := C.L) (K₁ := C.K₁) (0 : Fin C.k))
        (colRecsZ C.Q C.prec C.bB C.bR Zt (C.Vsel κ Wm) x) lb)) mk).val : ℤ) := by
  have hm := cMassZ_nonneg C.bR Zt (C.Vsel κ Wm) x
  have hph := cPhZ_lt C.prec C.bB C.bR Zt (C.Vsel κ Wm) x
  have hk2D : S2.k2 ≤ C.D := x2N_le qr
  have hk2c : S2.k2 < Enum.card ((Fin (C.L + 1) × Fin C.k) ⊕ Unit) := Nat.lt_succ_of_le hk2D
  have hx2 : x2V ((C.L + 1) * C.k) (bitsNat lb) = S2.k2 := by rw [hlb]; rfl
  have hdec : decCol (L := C.L) (K₁ := C.K₁) (0 : Fin C.k) lb =
      Enum.equiv.symm ⟨S2.k2, hk2c⟩ := by
    rw [Equiv.eq_symm_apply]; apply Fin.ext; rw [decCol_idx, hx2]
  have hFN := T.FN_Fc hk2D
  have hFR := T.FRN_Fc hk2D
  rw [show colRecsZ C.Q C.prec C.bB C.bR Zt (C.Vsel κ Wm) x = ampRecs C.Q (colLabels C.L C.k) (cMassZ C.bR Zt (C.Vsel κ Wm) x) (cPhZ C.prec C.bB C.bR Zt (C.Vsel κ Wm) x) from rfl, wordR₂_col hm hsum hph lb, hx2, hdec, ← natBits_zero_word C.K₁]
  have hl : Fc C.Q T.ms S2.k2 ≤ C.Q := Fc_le hm hsum (le_trans hk2D (Nat.le_succ _))
  have hr : Fc C.Q T.ms (S2.k2 + 1) ≤ C.Q := Fc_le hm hsum (Nat.succ_le_succ hk2D)
  have hp : phX T.phs (Enum.equiv.symm ⟨S2.k2, hk2c⟩) < 2 ^ C.bB := by
    rcases (Enum.equiv.symm ⟨S2.k2, hk2c⟩ : (Fin (C.L + 1) × Fin C.k) ⊕ Unit) with y | u
    · exact hph y
    · exact Nat.two_pow_pos _
  rw [TermS.gWord_rec _ hl ((Nat.sub_le _ _).trans hr) hp hrec, Prm.dot_four _ _ _ _ mk G hmask,
    Prm.bsum_zero, zero_add, S2.P2_val, ← hFN, ← hFR, ← T.ph_phX hk2D S2.X2_val S2.Y2_val hk2c]

end CIn2

end CPar

end ClC

end LinearQuerySynthesis
