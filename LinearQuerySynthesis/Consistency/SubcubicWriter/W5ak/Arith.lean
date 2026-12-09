import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.Pre

set_option autoImplicit false

/-!
# Arithmetic and instance bounds for the five column-prefix twins

* `tw_absorb`: `cA (d+1)^2 (T+1)^jA + K (T+5)^3 ≤ (cA + 125 K) (d+1)^2 (T+1)^(jA+3)` (the work bound);
* `fit_le`: a sum of a position bound and a number below `2^(D+4)` fits the target fit width;
* `small_le`, `selM_le`, `lens`: the small sizes of a level below the top, the length bounds of the
  phase block and of the three reads, `pos₄ ≤ b + tailWork + 3 · KF (W+1)^3`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5akA

open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ak SLC TwinRC GateTwin ColumnKinds ColTwin W5akF W5akR W5akC W5akP
open OracleRecords RecursiveSchedule BodyTwin RecordRoot

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

/-! ## Pure arithmetic -/

theorem cube5 (T : ℕ) : (T + 5) ^ 3 ≤ 125 * (T + 1) ^ 3 := by
  have h : T + 5 ≤ 5 * (T + 1) := by omega
  calc (T + 5) ^ 3 ≤ (5 * (T + 1)) ^ 3 := Nat.pow_le_pow_left h 3
    _ = 125 * (T + 1) ^ 3 := by ring

/-- **The work bound.** -/
theorem tw_absorb (T d cA jA K : ℕ) :
    cA * (d + 1) ^ 2 * (T + 1) ^ jA + K * (T + 5) ^ 3 ≤ (cA + 125 * K) * (d + 1) ^ 2 * (T + 1) ^ (jA + 3) := by
  have h1 : (T + 1) ^ jA ≤ (T + 1) ^ (jA + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (T + 1) ^ 3 ≤ (T + 1) ^ (jA + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have a1 : cA * (d + 1) ^ 2 * (T + 1) ^ jA ≤ cA * (d + 1) ^ 2 * (T + 1) ^ (jA + 3) :=
    Nat.mul_le_mul_left _ h1
  have a2 : K * (T + 5) ^ 3 ≤ 125 * K * (d + 1) ^ 2 * (T + 1) ^ (jA + 3) := by
    calc K * (T + 5) ^ 3 ≤ K * (125 * (T + 1) ^ 3) := Nat.mul_le_mul_left _ (cube5 T)
      _ = 125 * K * 1 * (T + 1) ^ 3 := by ring
      _ ≤ 125 * K * (d + 1) ^ 2 * (T + 1) ^ (jA + 3) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h2
  calc cA * (d + 1) ^ 2 * (T + 1) ^ jA + K * (T + 5) ^ 3
      ≤ cA * (d + 1) ^ 2 * (T + 1) ^ (jA + 3) + 125 * K * (d + 1) ^ 2 * (T + 1) ^ (jA + 3) := Nat.add_le_add a1 a2
    _ = (cA + 125 * K) * (d + 1) ^ 2 * (T + 1) ^ (jA + 3) := by ring

/-- **The fit bound.** -/
theorem fit_le {x y Bs D C' c T : ℕ} (hx : x ≤ Bs) (hy : y < 2 ^ (D + 4)) (hD : D + 4 + C' ≤ c * (T + 1)) :
    (x + y).size + C' ≤ Bs.size + c * (T + 1) := by
  have h1 := W5ak.size_add_le x y
  have h2 := W5ak.size_mono hx
  have h3 : y.size ≤ D + 4 := W5ak.size_le_of_lt_pow hy
  omega

theorem lt_pow_of_le_pow {x D : ℕ} (h : x ≤ 2 ^ D) : 8 * x < 2 ^ (D + 4) := by
  have : 2 ^ (D + 4) = 16 * 2 ^ D := by rw [pow_add]; ring
  have := Nat.two_pow_pos D
  omega

/-- `4 cc + W + D + 8 < 2^(c (T+1))` once `cc ≤ 2^D`, `W, D ≤ T`, `c ≥ 9`. -/
theorem num_lt {cc W D T c : ℕ} (hcc : cc ≤ 2 ^ D) (hW : W ≤ T) (hD : D ≤ T) (hc : 9 ≤ c) :
    4 * cc + W + D + 8 < 2 ^ (c * (T + 1)) := by
  have e1 : 4 * cc ≤ 2 ^ (2 * T + 8) := by
    calc 4 * cc ≤ 4 * 2 ^ D := Nat.mul_le_mul_left _ hcc
      _ = 2 ^ (D + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ (2 * T + 8) := Nat.pow_le_pow_right (by omega) (by omega)
  have e2 : W + D + 8 < 2 ^ (2 * T + 8) :=
    lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := 2 * T + 8))
  have e3 : 2 ^ (2 * T + 8) + 2 ^ (2 * T + 8) = 2 ^ (2 * T + 9) := by rw [pow_succ]; ring
  have e4 : 2 ^ (2 * T + 9) ≤ 2 ^ (c * (T + 1)) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  omega

/-! ## The level below the top -/

section Inst

variable {C₀ n p i : ℕ}

theorem small_le (hi : i < (final C₀ n p).J) :
    (final C₀ n p).K₁ ≤ tailSmall C₀ n p i ∧ (final C₀ n p).K₂ ≤ tailSmall C₀ n p i ∧
      AssembledBit.W (final C₀ n p) ≤ tailSmall C₀ n p i ∧ AssembledBit.D (final C₀ n p) ≤ tailSmall C₀ n p i := by
  have _ := hi
  unfold tailSmall
  dsimp only
  omega

theorem card_le (hi : i < (final C₀ n p).J) :
    card (final C₀ n p) (i + 1) ≤ 2 ^ AssembledBit.D (final C₀ n p) :=
  card_le_D (final C₀ n p) hi

/-- `selM ≤ D + 2` below the top level. -/
theorem selM_le (hi : i < (final C₀ n p).J) : selM (final C₀ n p) i ≤ AssembledBit.D (final C₀ n p) + 2 := by
  obtain ⟨_, r2, _, r4, _, r6⟩ := reads_le (final C₀ n p) i
  have hcD := card_le hi
  have e : Enum.card (TgtT (final C₀ n p) i) = dim (final C₀ n p) (i + 1) + (final C₀ n p).L := tgt_eq _ _
  unfold selM
  apply W5ak.size_le_of_lt_pow
  have : 2 ^ (AssembledBit.D (final C₀ n p) + 2) = 4 * 2 ^ AssembledBit.D (final C₀ n p) := by
    rw [pow_add]; ring
  rw [this, e]
  have := Nat.two_pow_pos (AssembledBit.D (final C₀ n p))
  omega

theorem W_pos : 0 < AssembledBit.W (final C₀ n p) := by
  show 0 < 11 * AssembledBit.D (final C₀ n p) + 1
  omega

end Inst

section Lens

variable {TA Tq Tr Tm : LProg} {cA jA Cq Cr Cm : ℕ}

/-- The phase block has at most `tailWork` numbers. -/
theorem full_len (hA : PhT TA cA jA) (C₀ n p i b : ℕ) (hi : i < (final C₀ n p).J) :
    (encGtL (fullA C₀ n p i b)).length ≤ tailWork C₀ n p i cA jA :=
  W5ak.pt_len (L := partArgs C₀ n p i b) (Q := fun _ => True) (W5ak.pt_of_free (hA C₀ n p i b hi)) (m := ⟨[], []⟩) trivial

/-- One read has at most `KF (W+1)^3` numbers. -/
theorem read_len (hq : QuotT Tq Cq) (hr : RefsT Tr Cr) (hm : RemT Tm Cm) (base W D M : ℕ) (ws : List ℕ)
    (hws : ws.length = W) : (encGtL (frV base W D M ws)).length ≤ KF Cq Cr Cm * (W + 1) ^ 3 :=
  W5ak.pt_len (fr_pt hq hr hm base W D M 0 ws hws) (W5ak.heapAt_some 0 (encL ws))

/-- The three reads, in the form of `frV`. -/
theorem reads_frV (C₀ n p i b : ℕ) (hi : i < (final C₀ n p).J) :
    rT C₀ n p i b = frV (pos₁ (final C₀ n p) (exponent C₀ n p) i b) (AssembledBit.W (final C₀ n p))
        (FieldRead.Div.target (final C₀ n p) i) (Enum.card (TgtT (final C₀ n p) i)) (regW C₀ n p i) ∧
      rO C₀ n p i b = frV (pos₂ (final C₀ n p) (exponent C₀ n p) i b) (AssembledBit.W (final C₀ n p))
        (FieldRead.Div.wct (final C₀ n p) i) (final C₀ n p).Q (regW C₀ n p i) ∧
      rL C₀ n p i b = frV (pos₃ (final C₀ n p) (exponent C₀ n p) i b) (AssembledBit.W (final C₀ n p))
        (lDiv (final C₀ n p) i) (2 ^ (final C₀ n p).K₁) (regW C₀ n p i) := by
  obtain ⟨hbT, hbO, hbL⟩ := bits_reads (final C₀ n p) i hi
  refine ⟨?_, ?_, ?_⟩
  · show FieldRead.gates _ _ _ _ _ = _; rw [fr_gates hbT]; rfl
  · show FieldRead.gates _ _ _ _ _ = _; rw [fr_gates hbO]; rfl
  · show FieldRead.gates _ _ _ _ _ = _; rw [fr_gates hbL]; rfl

/-- **The last position of the reads.** -/
theorem pos4_le (hA : PhT TA cA jA) (hq : QuotT Tq Cq) (hr : RefsT Tr Cr) (hm : RemT Tm Cm)
    (C₀ n p i b : ℕ) (hi : i < (final C₀ n p).J) :
    pos₄ (final C₀ n p) (exponent C₀ n p) i b ≤
      b + tailWork C₀ n p i cA jA + 3 * (KF Cq Cr Cm * (AssembledBit.W (final C₀ n p) + 1) ^ 3) := by
  obtain ⟨eT, eO, eL⟩ := reads_frV C₀ n p i b hi
  have hreg : (regW C₀ n p i).length = AssembledBit.W (final C₀ n p) := cRegP_length _ _ _
  have l0 := full_len hA C₀ n p i b hi
  have lT : (encGtL (rT C₀ n p i b)).length ≤ KF Cq Cr Cm * (AssembledBit.W (final C₀ n p) + 1) ^ 3 := by
    rw [eT]; exact read_len hq hr hm _ _ _ _ _ hreg
  have lO : (encGtL (rO C₀ n p i b)).length ≤ KF Cq Cr Cm * (AssembledBit.W (final C₀ n p) + 1) ^ 3 := by
    rw [eO]; exact read_len hq hr hm _ _ _ _ _ hreg
  have lL : (encGtL (rL C₀ n p i b)).length ≤ KF Cq Cr Cm * (AssembledBit.W (final C₀ n p) + 1) ^ 3 := by
    rw [eL]; exact read_len hq hr hm _ _ _ _ _ hreg
  rw [W5ak.encGtL_length] at l0 lT lO lL
  have hp : pos₄ (final C₀ n p) (exponent C₀ n p) i b =
      b + (fullA C₀ n p i b).length + (rT C₀ n p i b).length + (rO C₀ n p i b).length + (rL C₀ n p i b).length := rfl
  rw [hp]
  omega

end Lens

end W5akA

end RandomSubcubic

end LinearQuerySynthesis
