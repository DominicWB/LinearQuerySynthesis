import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.Arith

set_option autoImplicit false

/-!
# Common frame for the five column-prefix twins

`frame`: the prefix `preP` around any body twin at the final environment `E62`, whose work is at most
`Kb (T+5)^3` (`T = tailSmall`) and whose fit width is at most the target one, is a twin of the target shape with `c = cA + 125 (Kb + KZ)`, `j = jA + 3` (`cA, jA` of A1's `phase_twin`). `room` bounds every
position the bodies use, and `frB_fit`, `numB`, `posB`, `fitA`, and `fitAf` bound the fit widths of the reads.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5akM

open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ak SLC TwinRC GateTwin ColumnKinds ColTwin W5akF W5akR W5akC W5akP W5akA
open OracleRecords RecursiveSchedule BodyTwin RecordRoot

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

/-! ## Pure arithmetic -/

theorem w_arith {K1 K2 D W T Ca KF Kb X XW tWA Wb tW : ℕ} (hK1 : K1 ≤ T) (hK2 : K2 ≤ T) (hD : D ≤ T)
    (hW : W ≤ T) (hX : T + 5 ≤ X) (hCa : Ca * (W + 1) ≤ Ca * X) (hKF : KF * XW ≤ KF * X) (hWb : Wb ≤ Kb * X)
    (habs : tWA + (Kb + (4 * KF + Ca + 1000)) * X ≤ tW) :
    200 + 14 * K1 + 14 * K2 + 16 * D + Ca * (W + 1) + 7 * W + tWA + 3 * (KF * XW) + Wb ≤ tW := by
  have e : (Kb + (4 * KF + Ca + 1000)) * X = Kb * X + 4 * (KF * X) + Ca * X + 1000 * X := by ring
  omega

theorem frB_fit {pos d m KX b tW D C' c T : ℕ} (h1 : pos + KX ≤ b + tW) (h2 : d ≤ 2 ^ D) (h3 : m ≤ 2 ^ D)
    (hD : D + 4 + C' ≤ c * (T + 1)) : (pos + 4 * d + 4 * m + KX).size + C' ≤ (b + tW).size + c * (T + 1) := by
  have e : pos + 4 * d + 4 * m + KX = (pos + KX) + (4 * d + 4 * m) := by ring
  rw [e]
  have h4 := lt_pow_of_le_pow (le_refl (2 ^ D))
  exact fit_le h1 (by omega) hD

theorem size_self_le (x : ℕ) : x.size ≤ x := W5ak.size_le_of_lt_pow Nat.lt_two_pow_self

/-! ## The frame -/

/-- The constant of the prefix (beyond the body). -/
def KZ (Cq Cr Cm Ca : ℕ) : ℕ := 4 * KF Cq Cr Cm + Ca + 1000

section Frame

variable {TA Taf Tq Tr Tm : LProg} {cA jA Ca Cq Cr Cm : ℕ}

theorem tw_eq (C₀ n p i c j : ℕ) :
    tailWork C₀ n p i c j = c * (dim (final C₀ n p) (i + 1) + 1) ^ 2 * (tailSmall C₀ n p i + 1) ^ j := rfl

/-- **Room for positions**: the last position of the reads plus `Kb (T+5)^3` is below `b + tailWork`. -/
theorem room (hA : PhT TA cA jA) (hq : QuotT Tq Cq) (hr : RefsT Tr Cr) (hm : RemT Tm Cm) (Kb : ℕ)
    (C₀ n p i b : ℕ) (hi : i < (final C₀ n p).J) :
    pos₄ (final C₀ n p) (exponent C₀ n p) i b + (Kb + KF Cq Cr Cm) * (tailSmall C₀ n p i + 5) ^ 3 ≤
      b + tailWork C₀ n p i (cA + 125 * (Kb + KZ Cq Cr Cm Ca)) (jA + 3) := by
  have hp4 := pos4_le hA hq hr hm C₀ n p i b hi
  obtain ⟨_, _, hW, _⟩ := small_le hi
  have hX : (AssembledBit.W (final C₀ n p) + 1) ^ 3 ≤ (tailSmall C₀ n p i + 5) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  have habs := tw_absorb (tailSmall C₀ n p i) (dim (final C₀ n p) (i + 1)) cA jA (Kb + KZ Cq Cr Cm Ca)
  rw [← tw_eq, ← tw_eq] at habs
  generalize (tailSmall C₀ n p i + 5) ^ 3 = X at hX habs ⊢
  generalize (AssembledBit.W (final C₀ n p) + 1) ^ 3 = XW at hX hp4
  generalize tailWork C₀ n p i cA jA = tWA at hp4 habs
  generalize tailWork C₀ n p i (cA + 125 * (Kb + KZ Cq Cr Cm Ca)) (jA + 3) = tW at habs ⊢
  generalize pos₄ (final C₀ n p) (exponent C₀ n p) i b = P at hp4 ⊢
  have h1 : KF Cq Cr Cm * XW ≤ KF Cq Cr Cm * X := Nat.mul_le_mul_left _ hX
  have e : (Kb + KZ Cq Cr Cm Ca) * X = Kb * X + 4 * (KF Cq Cr Cm * X) + Ca * X + 1000 * X := by
    unfold KZ; ring
  have e2 : (Kb + KF Cq Cr Cm) * X = Kb * X + KF Cq Cr Cm * X := by ring
  omega

theorem mulT {C c T D : ℕ} (h : C + 5 ≤ c) (hD : D ≤ T) : D + 4 + C ≤ c * (T + 1) := by
  have h1 : (C + 5) * (T + 1) ≤ c * (T + 1) := Nat.mul_le_mul_right _ h
  have h2 : (C + 5) * (T + 1) = C * T + C + 5 * T + 5 := by ring
  omega

theorem mulT2 {Ca c T W : ℕ} (h : Ca + 2 ≤ c) (hW : W ≤ T) : W + 2 + 1 * W + Ca ≤ c * (T + 1) := by
  have h1 : (Ca + 2) * (T + 1) ≤ c * (T + 1) := Nat.mul_le_mul_right _ h
  have h2 : (Ca + 2) * (T + 1) = Ca * T + Ca + 2 * T + 2 := by ring
  omega

theorem mulT3 {x c T : ℕ} (hx : x ≤ T) (hc : 9 ≤ c) : x < c * (T + 1) ∧ 2 ≤ c * (T + 1) := by
  have h1 : 9 * (T + 1) ≤ c * (T + 1) := Nat.mul_le_mul_right _ hc
  omega

theorem tW_ge {tWA tW X K : ℕ} (h : tWA + K * X ≤ tW) : tWA ≤ tW := le_trans (Nat.le_add_right _ _) h

theorem fitA {b tWA tW cA c T : ℕ} (h1 : tWA ≤ tW) (h2 : cA ≤ c) :
    (b + tWA).size + cA * (T + 1) ≤ (b + tW).size + c * (T + 1) :=
  Nat.add_le_add (W5ak.size_mono (Nat.add_le_add_left h1 b)) (Nat.mul_le_mul_right _ h2)

theorem fitAf {W Ca Bs c T : ℕ} (h : W + 2 + 1 * W + Ca ≤ c * (T + 1)) :
    (W + 2 + 1 * W).size + Ca ≤ Bs.size + c * (T + 1) := by
  have := size_self_le (W + 2 + 1 * W)
  omega

theorem posB {P b tW c T K X : ℕ} (h : P + K * X ≤ b + tW) : P < 2 ^ ((b + tW).size + c * (T + 1)) :=
  lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) h)
    (lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))

theorem numB {N b tW c T : ℕ} (h : N < 2 ^ (c * (T + 1))) : N < 2 ^ ((b + tW).size + c * (T + 1)) :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))

theorem roomx {x P K X Kb KF b tW : ℕ} (hx : x ≤ P) (hK : K ≤ (Kb + KF) * X) (h : P + (Kb + KF) * X ≤ b + tW) :
    x + K ≤ b + tW := by omega

/-- **The frame.** -/
theorem frame (hA : PhT TA cA jA) (haf : AfT Taf Ca) (hq : QuotT Tq Cq) (hr : RefsT Tr Cr) (hm : RemT Tm Cm)
    (Kb : ℕ) (C₀ n p i b : ℕ) (hi : i < (final C₀ n p).J) (body : LProg) (o : List ℤ) (Wb Bb : ℕ)
    (hb : ∀ aR, PT body (E62 C₀ n p i b aR) (QR aR (regW C₀ n p i)) o Wb Bb)
    (hWb : Wb ≤ Kb * (tailSmall C₀ n p i + 5) ^ 3)
    (hBb : Bb ≤ (b + tailWork C₀ n p i (cA + 125 * (Kb + KZ Cq Cr Cm Ca)) (jA + 3)).size +
      (cA + 125 * (Kb + KZ Cq Cr Cm Ca)) * (tailSmall C₀ n p i + 1)) :
    IsTwin (preP TA Taf Tq Tr Tm body) 27 (fun xs _ => xs = partArgs C₀ n p i b) (fun _ _ => o)
      (fun _ => tailWork C₀ n p i (cA + 125 * (Kb + KZ Cq Cr Cm Ca)) (jA + 3))
      (fun _ => (b + tailWork C₀ n p i (cA + 125 * (Kb + KZ Cq Cr Cm Ca)) (jA + 3)).size +
        (cA + 125 * (Kb + KZ Cq Cr Cm Ca)) * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨hK1, hK2, hW, hD⟩ := small_le hi
  have hcc := card_le hi
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := reads_le (final C₀ n p) i
  have e2 : Enum.card (TgtT (final C₀ n p) i) = dim (final C₀ n p) (i + 1) + (final C₀ n p).L := tgt_eq _ _
  have hroom := room hA hq hr hm Kb C₀ n p i b hi (Ca := Ca)
  have habs := tw_absorb (tailSmall C₀ n p i) (dim (final C₀ n p) (i + 1)) cA jA (Kb + KZ Cq Cr Cm Ca)
  rw [← tw_eq, ← tw_eq] at habs
  have hKZ : 1000 ≤ KZ Cq Cr Cm Ca := by unfold KZ; omega
  have hc9 : 9 ≤ cA + 125 * (Kb + KZ Cq Cr Cm Ca) := by omega
  have hKFc : KF Cq Cr Cm + 5 ≤ cA + 125 * (Kb + KZ Cq Cr Cm Ca) := by unfold KZ; omega
  have hCac : Ca + 2 ≤ cA + 125 * (Kb + KZ Cq Cr Cm Ca) := by unfold KZ; omega
  have hX : (AssembledBit.W (final C₀ n p) + 1) ^ 3 ≤ (tailSmall C₀ n p i + 5) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hKFX : KF Cq Cr Cm * (AssembledBit.W (final C₀ n p) + 1) ^ 3 ≤ (Kb + KF Cq Cr Cm) * (tailSmall C₀ n p i + 5) ^ 3 :=
    le_trans (Nat.mul_le_mul_left _ hX) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have hp12 : pos₁ (final C₀ n p) (exponent C₀ n p) i b ≤ pos₄ (final C₀ n p) (exponent C₀ n p) i b := by
    show pos₁ _ _ i b ≤ pos₁ _ _ i b + _ + _ + _; omega
  have hp22 : pos₂ (final C₀ n p) (exponent C₀ n p) i b ≤ pos₄ (final C₀ n p) (exponent C₀ n p) i b := by
    show pos₂ _ _ i b ≤ pos₂ _ _ i b + _ + _; omega
  have hp32 : pos₃ (final C₀ n p) (exponent C₀ n p) i b ≤ pos₄ (final C₀ n p) (exponent C₀ n p) i b := by
    show pos₃ _ _ i b ≤ pos₃ _ _ i b + _; omega
  have hfit : ∀ x d m, x ≤ pos₄ (final C₀ n p) (exponent C₀ n p) i b → d ≤ card (final C₀ n p) (i + 1) →
      m ≤ card (final C₀ n p) (i + 1) → frB Cq Cr Cm x (AssembledBit.W (final C₀ n p)) d m ≤
        (b + tailWork C₀ n p i (cA + 125 * (Kb + KZ Cq Cr Cm Ca)) (jA + 3)).size +
          (cA + 125 * (Kb + KZ Cq Cr Cm Ca)) * (tailSmall C₀ n p i + 1) := by
    intro x d m hx hd hm'
    exact frB_fit (roomx hx hKFX hroom) (hd.trans hcc) (hm'.trans hcc) (mulT hKFc hD)
  obtain ⟨t1, t2⟩ := mulT3 hK1 hc9
  obtain ⟨t3, _⟩ := mulT3 hK2 hc9
  have h := pre_pt hA haf hq hr hm C₀ n p i b hi body o Wb Bb _ hb hBb
    (lt_of_lt_of_le t1 (Nat.le_add_left _ _)) (lt_of_lt_of_le t3 (Nat.le_add_left _ _))
    (le_trans t2 (Nat.le_add_left _ _))
    (numB (num_lt hcc hW hD hc9))
    (posB hroom) (fitA (tW_ge habs) (by omega)) (fitAf (mulT2 hCac hW))
    (hfit _ _ _ hp12 r1 (by rw [e2]; exact r2)) (hfit _ _ _ hp22 r3 r4) (hfit _ _ _ hp32 r5 r6)
  refine W5ak.of_pt_true h ?_ le_rfl
  have hX5 : tailSmall C₀ n p i + 5 ≤ (tailSmall C₀ n p i + 5) ^ 3 := by
    calc tailSmall C₀ n p i + 5 = (tailSmall C₀ n p i + 5) ^ 1 := (pow_one _).symm
      _ ≤ (tailSmall C₀ n p i + 5) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hCa : Ca * (AssembledBit.W (final C₀ n p) + 1) ≤ Ca * (tailSmall C₀ n p i + 5) ^ 3 :=
    Nat.mul_le_mul_left _ (le_trans (by omega) hX5)
  unfold preW
  exact w_arith hK1 hK2 hD hW hX5 hCa (Nat.mul_le_mul_left _ hX) hWb (by unfold KZ at habs; exact habs)

end Frame

end W5akM

end RandomSubcubic

end LinearQuerySynthesis
