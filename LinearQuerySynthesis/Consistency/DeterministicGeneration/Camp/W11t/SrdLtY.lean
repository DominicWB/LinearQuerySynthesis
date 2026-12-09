import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11t.LtYR
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.IfcD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.RowDX
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCMInst
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCMRow
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCdA
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11t.GDC
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.EnvRB
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowBX
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.RowPoly
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.RowPoly2
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.RowRefs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.EnvRBb
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.EnvRBbB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.RowBnd

set_option autoImplicit false

/-!
# `SrdLt ycm`, the two-width bound of the row template in the row stage environment

* masks: `snD = snR ∪ {10, 11, 12}` (parameters: `snR`, and the decoders' table strides `S6`, `S7`, `S8`),
 `stD = stR ∪ {5, 6}` (number tables: `stR` for the word parts, `5`, `6`
 for the decoder's pivot-count and size widths), `szD = {5, …, 8}` (the integer tables `rt`, `bn`, `ca`, `cm` of
 the decoders); `progRDY_ypOK` (`decide +kernel`);
* at the index width, in the restriction: every masked number at most `Λ⁵⁰⁰⁰`, `Λ = 2^(2000 vA2)` (`envWRBb_en_le`, `envWRBb_tn_le`, `atoms_vA2`; tables `5`, `6` by `envWRD_tnB5`, `envWRD_tnB6`), the
 integer tables `5`–`8` bits (`|·| ≤ 1`);
* at the wide width, in `envWRD`: everything at most `(2^(131072 Tb))^200` (`envWRBb_B`, tables `5`, `6` as
 above).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace W11t

open Gen Refined Refined.RT Refined.YGen Refined.WRowBT IBC.D12 IBC.D12.W12d

/--  The parameters read at the index width (`snR`, and the decoders' table strides `en 10`–`en 12`). -/
def snD (i : ℕ) : Bool := snR i || i == 10 || i == 11 || i == 12

/-- The number tables of the row stage with Boolean blocks read at the index width. -/
def stD (t : ℕ) : Bool := stR t || t == 5 || t == 6

/-- The integer tables read at the index width (the decoders' `rt`, `bn`, `ca`, `cm`). -/
def szD (t : ℕ) : Bool := decide (5 ≤ t) && decide (t ≤ 8)

/-- **The row template reads at the index width only the masked numbers and integer tables.** -/
theorem progRDY_ypOK : ypOK snD stD szD RowDY.progRDY = true := by decide +kernel

/-- `1030 · ((2^a)^k)^6 < 2^b` when `6 a k + 11 ≤ b`. -/
theorem cd1030 (a k b : ℕ) (h : 6 * (a * k) + 11 ≤ b) : 1030 * ((2 ^ a) ^ k) ^ 6 < 2 ^ b := by
  rw [← pow_mul, ← pow_mul]
  have h0 : 0 < 2 ^ (a * (k * 6)) := Nat.two_pow_pos _
  calc 1030 * 2 ^ (a * (k * 6)) < 2 ^ 11 * 2 ^ (a * (k * 6)) := by omega
    _ = 2 ^ (6 * (a * k) + 11) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h

theorem bz_natAbs_le {n h : ℕ} {x} : (GFB.bz n x h).natAbs ≤ 1 := by
  rcases GFB.bz01 x h with e | e <;> rw [e] <;> norm_num

/-- **The integer tables `5`–`8` of the row stage's environment are bits.** -/
theorem envWRD_tz58 (n p r : ℕ) : ∀ t, 5 ≤ t → t ≤ 8 → ∀ y, ((RowDY.envWRD n p r).tz t y).natAbs ≤ 1 := by
  intro t h5 h8 y
  show (tzRb n p r t y).natAbs ≤ 1
  obtain rfl | rfl | rfl | rfl : t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
  all_goals
    unfold tzRb
    simp only [show ¬ (5 : ℕ) = 0 by decide, show ¬ (6 : ℕ) = 0 by decide, show ¬ (7 : ℕ) = 0 by decide,
      show ¬ (8 : ℕ) = 0 by decide, show ¬ (5 : ℕ) ≤ 3 by decide, show ¬ (6 : ℕ) ≤ 3 by decide,
      show ¬ (7 : ℕ) ≤ 3 by decide, show ¬ (8 : ℕ) ≤ 3 by decide, show ¬ (5 : ℕ) = 4 by decide,
      show ¬ (6 : ℕ) = 4 by decide, show ¬ (7 : ℕ) = 4 by decide, show ¬ (8 : ℕ) = 4 by decide,
      show ¬ (6 : ℕ) = 5 by decide, show ¬ (7 : ℕ) = 5 by decide, show ¬ (8 : ℕ) = 5 by decide,
      show ¬ (7 : ℕ) = 6 by decide, show ¬ (8 : ℕ) = 6 by decide, show ¬ (8 : ℕ) = 7 by decide,
      ↓reduceIte]
    split_ifs
    · exact bz_natAbs_le
    · simp

/-- The decoder's tables `5`, `6` of the row stage's environment are within `Λ`-powers. -/
theorem envWRD_tn56 {n p Λ Lg : ℕ} (A : Atoms n p (RS.rCh n p) Λ Lg) :
    ∀ t, (t = 5 ∨ t = 6) → ∀ y, (RowDY.envWRD n p (RS.rCh n p)).tn t y ≤ Λ ^ 2 := by
  intro t ht y
  have hT := RowDY.envWRD_tabOK n p (RS.rCh n p) t y
  have h5 := RowDY.envWRD_tnB5 n p (RS.rCh n p)
  have h6 := RowDY.envWRD_tnB6 n p (RS.rCh n p)
  have hL := A.L
  have hN := A.N
  have h4 : 4 ≤ Λ := by
    rw [A.hΛ]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ Lg := Nat.pow_le_pow_right (by norm_num) (by have := A.hLg; omega)
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  have hsq : 3 * Λ ≤ Λ ^ 2 := by nlinarith
  rcases ht with rfl | rfl
  · have : min (2 ^ n) (Prm.L n p) ≤ Λ := (Nat.min_le_left _ _).trans hN
    omega
  · omega

/-- The sum of the label counts of the levels is within `Λ²`. -/
theorem sB_le {n p Λ Lg : ℕ} (A : Atoms n p (RS.rCh n p) Λ Lg) : sB n ≤ Λ ^ 2 := by
  have h1 : sB n ≤ ∑ _i ∈ Finset.range (Prm.J n), Λ :=
    Finset.sum_le_sum fun i hi => s_le A (Finset.mem_range.1 hi)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
  have hJ := A.J
  calc sB n ≤ Prm.J n * Λ := h1
    _ ≤ Λ * Λ := Nat.mul_le_mul_right _ hJ
    _ = Λ ^ 2 := by ring

/-- The masked numbers of the row stage's environment are within `Λ⁵⁰⁰⁰`. -/
theorem envWRD_masked {n p Λ Lg : ℕ} (A : Atoms n p (RS.rCh n p) Λ Lg) :
    (∀ i, snD i = true → (RowDY.envWRD n p (RS.rCh n p)).en i ≤ Λ ^ 5000) ∧
      ∀ t, stD t = true → ∀ y, (RowDY.envWRD n p (RS.rCh n p)).tn t y ≤ Λ ^ 5000 := by
  have hB := sB_le A
  have hm := A.m
  have hL := A.L
  have hΛ0 : 0 < Λ := by have := A.h2; omega
  have hm' : fieldDeg n ≤ Λ ^ 1 := by rw [pow_one]; exact hm
  have hL' : Prm.L n p ≤ Λ ^ 1 := by rw [pow_one]; exact hL
  have hB1 : sB n + 1 ≤ Λ ^ 3 := by
    have : Λ ^ 2 + 1 ≤ Λ ^ 3 := by
      have h2 := A.h2
      have : Λ ^ 3 = Λ ^ 2 * Λ := by ring
      nlinarith [Nat.one_le_pow 2 Λ hΛ0]
    omega
  refine ⟨fun i hi => ?_, fun t ht y => ?_⟩
  · simp only [snD, Bool.or_eq_true, beq_iff_eq] at hi
    rcases hi with ((h | rfl) | rfl) | rfl
    · exact envWRBb_en_le A i h
    · show Prm.L n p * fieldDeg n * sB n ≤ _
      have : Prm.L n p * fieldDeg n * sB n ≤ Λ ^ 1 * Λ ^ 1 * Λ ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul hL' hm') hB
      rw [← pow_add, ← pow_add] at this
      exact pow_le_5000 A (k := 1 + 1 + 2) (by norm_num) this
    · show sB n * (sB n + 1) * fieldDeg n ≤ _
      have : sB n * (sB n + 1) * fieldDeg n ≤ Λ ^ 2 * Λ ^ 3 * Λ ^ 1 :=
        Nat.mul_le_mul (Nat.mul_le_mul hB hB1) hm'
      rw [← pow_add, ← pow_add] at this
      exact pow_le_5000 A (k := 2 + 3 + 1) (by norm_num) this
    · show sB n * (sB n + 1) * fieldDeg n * fieldDeg n ≤ _
      have : sB n * (sB n + 1) * fieldDeg n * fieldDeg n ≤ Λ ^ 2 * Λ ^ 3 * Λ ^ 1 * Λ ^ 1 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB hB1) hm') hm'
      rw [← pow_add, ← pow_add, ← pow_add] at this
      exact pow_le_5000 A (k := 2 + 3 + 1 + 1) (by norm_num) this
  · by_cases h56 : t = 5 ∨ t = 6
    · exact pow_le_5000 A (k := 2) (by norm_num) (envWRD_tn56 A t h56 y)
    · have hR : stR t = true := by
        simp only [stD, Bool.or_eq_true, beq_iff_eq] at ht
        rcases ht with (h | h) | h
        · exact h
        · exact absurd (Or.inl h) h56
        · exact absurd (Or.inr h) h56
      have h5 : t ≠ 5 := fun h => h56 (Or.inl h)
      have h6 : t ≠ 6 := fun h => h56 (Or.inr h)
      show RowDY.tnRDb n p (RS.rCh n p) t y ≤ _
      rw [RowDY.tnRDb_of n p (RS.rCh n p) h5 h6]
      exact envWRBb_tn_le A t hR y

/-- The row stage's environment at the wide width: everything within `(2^(131072 Tb))^200`. -/
theorem envWRD_B (n p : ℕ) : EnvB (RowDY.envWRD n p (RS.rCh n p)) ((2 ^ (131072 * Prm.Tb n p)) ^ 200) := by
  have hB := envWRBb_B n p (RS.rCh n p) (rCh_leT n p)
  obtain ⟨⟨hen, htn⟩, hez, htz⟩ := hB
  have A := atoms_vA2 n p
  have hΛ : (2 ^ (2000 * vA2 n p)) ^ 2 ≤ (2 ^ (131072 * Prm.Tb n p)) ^ 200 := by
    rw [← pow_mul, ← pow_mul]
    have hv : vA2 n p ≤ Prm.Tb n p := by
      have : Nat.clog 2 (n + p + 3) ≤ n + p + 3 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
      unfold vA2; show _ ≤ 2000 * (n + p + 1); omega
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  refine ⟨⟨hen, fun t y => ?_⟩, hez, htz⟩
  by_cases h56 : t = 5 ∨ t = 6
  · exact (envWRD_tn56 A t h56 y).trans hΛ
  · have h5 : t ≠ 5 := fun h => h56 (Or.inl h)
    have h6 : t ≠ 6 := fun h => h56 (Or.inr h)
    show RowDY.tnRDb n p (RS.rCh n p) t y ≤ _
    rw [RowDY.tnRDb_of n p (RS.rCh n p) h5 h6]
    exact htn t y

/-- The row template at the index width in the restriction of the row stage's environment. -/
theorem srd_narrow {n p Λ Lg Zs : ℕ} (A : Atoms n p (RS.rCh n p) Λ Lg) (hs : 6 * (Lg * 5000) + 11 ≤ Zs) :
    ypLtV (restrZ snD stD szD (RowDY.envWRD n p (RS.rCh n p))) Zs Zs [] RowDY.progRDY := by
  obtain ⟨hn, ht⟩ := envWRD_masked A
  have hz := envWRD_tz58 n p (RS.rCh n p)
  have hΛ1 : 1 ≤ Λ ^ 5000 := pow_le_5000 A (k := 0) (by norm_num) (by rw [pow_zero])
  have hEs : (∀ i, (restrZ snD stD szD (RowDY.envWRD n p (RS.rCh n p))).en i ≤ Λ ^ 5000) ∧
      ∀ t i, (restrZ snD stD szD (RowDY.envWRD n p (RS.rCh n p))).tn t i ≤ Λ ^ 5000 := by
    refine ⟨fun i => ?_, fun t i => ?_⟩
    · simp only [restrZ]; split_ifs with h
      · exact hn i h
      · exact Nat.zero_le _
    · simp only [restrZ]; split_ifs with h
      · exact ht t h i
      · exact Nat.zero_le _
  have hEb : EnvB (restrZ snD stD szD (RowDY.envWRD n p (RS.rCh n p))) (Λ ^ 5000) :=
    envB_restrZ (fun i h => hn i h) (fun t h i => ht t h i)
      (fun t h i => by
        simp only [szD, Bool.and_eq_true, decide_eq_true_eq] at h
        exact (hz t h.1 h.2 i).trans hΛ1)
  have hzr : ∀ t, 5 ≤ t → t ≤ 8 → ∀ i,
      ((restrZ snD stD szD (RowDY.envWRD n p (RS.rCh n p))).tz t i).natAbs ≤ Λ ^ 5000 := by
    intro t h5 h8 i
    have hs : szD t = true := by simp only [szD, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h5, h8⟩
    simp only [restrZ, hs, ite_true]
    exact (hz t h5 h8 i).trans hΛ1
  have hc : 1030 * (Λ ^ 5000) ^ 6 < 2 ^ Zs := by
    rw [A.hΛ]; exact cd1030 Lg 5000 Zs hs
  exact progRDY_ltV hΛ1 le_rfl hEs hEb hzr hc hc

/-- The row template at the wide width in the row stage's environment. -/
theorem srd_wide {n p Zb : ℕ} (hb : 157286400 * Prm.Tb n p + 11 ≤ Zb) :
    ypLtV (RowDY.envWRD n p (RS.rCh n p)) Zb Zb [] RowDY.progRDY := by
  have hB := envWRD_B n p
  have hz := envWRD_tz58 n p (RS.rCh n p)
  have hM1 : 1 ≤ (2 ^ (131072 * Prm.Tb n p)) ^ 200 := Nat.one_le_pow _ _ (Nat.two_pow_pos _)
  have hzw : ∀ t, 5 ≤ t → t ≤ 8 → ∀ i, ((RowDY.envWRD n p (RS.rCh n p)).tz t i).natAbs ≤
      (2 ^ (131072 * Prm.Tb n p)) ^ 200 := fun t h5 h8 i => (hz t h5 h8 i).trans hM1
  have hc : 1030 * ((2 ^ (131072 * Prm.Tb n p)) ^ 200) ^ 6 < 2 ^ Zb := cd1030 _ _ _ (by omega)
  exact progRDY_ltV hM1 le_rfl hB.1 hB hzw hc hc

/-- **The model's `LtY` at the row template in the row stage's environment, at every pair of widths**
`Zs ≥ 6·10⁷ vA2 + 11` (index width) and `Zb ≥ 157286400 Tb + 11` (wide width). -/
theorem srd_LtY_at (n p Zs Zb : ℕ) (hs : 60000000 * vA2 n p + 11 ≤ Zs)
    (hb : 157286400 * Prm.Tb n p + 11 ≤ Zb) :
    ycm.LtY (RowDY.envWRD n p (RS.rCh n p)) Zs Zb RowDY.progRDY :=
  ypLtV_of_restrZ Zs Zb RowDY.progRDY [] progRDY_ypOK (srd_wide hb)
    (srd_narrow (atoms_vA2 n p) (by omega))

/-- **`SrdLt ycm`** (`c = 157286401`). -/
theorem srdLt_ycm : SrdLt ycm := by
  refine ⟨157286401, fun n p _ _ => srd_LtY_at n p _ _ ?_ ?_⟩
  · have : 1 ≤ vA2 n p := by unfold vA2; omega
    omega
  · have : 2000 ≤ Prm.Tb n p := by show 2000 ≤ 2000 * (n + p + 1); omega
    omega


end W11t

end D11G

end IBC

end LinearQuerySynthesis
