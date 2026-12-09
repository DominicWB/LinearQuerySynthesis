import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.GenA2
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.GenNums

set_option autoImplicit false

/-!
# The target generator statements at `BdA2` and `BdA1 k`, and their consumers

From `genSrcC_G`, `genNums3_*` (at `BdG`) and the fits `bdG_le_A2` (no hypothesis) and `bdG_le_A1` (`k ≥ 4`):
* **`genSrcC_A2`**, **`genNums3_STA_A2`**, **`genNums3_SCA_A2`**, **`genNums3_SQ_A2`**;
* the source and number consumers (`SrcJ.lean`, `NumsJ.lean`): `srcCA_A2` (the `TStageInV.src` field of `SCA`),
  `numsTA_A2`, `numsCA_A2` (the `TStageInV.nums` fields of `STA`, `SCA`);
* **`genSrcC_A1`**, `genNums3_ST_A1`, `genNums3_SC_A1`, `genNums3_SQ1_A1` (every `k ≥ 4`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

theorem genSrcC_mono {Bd : ℕ → ℕ → ℕ} (h : ∃ C : ℕ, ∀ n p, BdG n p ≤ C * Bd n p) : W12jG.GenSrcC Bd := by
  obtain ⟨C, hC⟩ := h
  exact fun T hT g hg => EnvGenZAB.monoC C hC (genSrcC_G T hT g hg)

theorem genNums3_mono {Bd : ℕ → ℕ → ℕ} {S : W1k.TStage} (h : ∃ C : ℕ, ∀ n p, BdG n p ≤ C * Bd n p)
    (hS : W12jG.GenNums3 BdG S) : W12jG.GenNums3 Bd S := by
  obtain ⟨C, hC⟩ := h
  exact fun T g hg => EnvGenZAB.monoC C hC (hS T g hg)

/-! ### Theorem A.2 -/

theorem genSrcC_A2 : W12jG.GenSrcC D12.BdA2 := genSrcC_mono bdG_le_A2
theorem genNums3_STA_A2 : W12jG.GenNums3 D12.BdA2 W1m.STA := genNums3_mono bdG_le_A2 genNums3_STA
theorem genNums3_SCA_A2 : W12jG.GenNums3 D12.BdA2 W1m.SCA := genNums3_mono bdG_le_A2 genNums3_SCA
theorem genNums3_SQ_A2 : W12jG.GenNums3 D12.BdA2 W1m.SQ := genNums3_mono bdG_le_A2 genNums3_SQ

/--  **The source field of the column stage of Theorem A.2** (`sCA` input), with no hypothesis. -/
theorem srcCA_A2 (T : ℕ) (hT : 6 ≤ T) :
    W1jB.SrcInGB D12.BdA2 (fun n p _ => WireC.srcC n p (RS.rCh n p)) (fun n p _ => WireC.nC n p (RS.rCh n p)) T :=
  W12j.srcC_A2 genSrcC_A2 T hT

/-- **The number fields of the terminal and column stages of Theorem A.2**, with no hypothesis. -/
theorem numsTA_A2 (T : ℕ) :
    W1jB.NumsInB D12.BdA2 3 (fun n p Uin j => [W1m.STA.W n p Uin, W1m.STA.nIn n p Uin, W1m.STA.uo n p Uin].getD j 0)
      T := W12j.numsTA_of genNums3_STA_A2 T

theorem numsCA_A2 (T : ℕ) :
    W1jB.NumsInB D12.BdA2 3 (fun n p Uin j => [W1m.SCA.W n p Uin, W1m.SCA.nIn n p Uin, W1m.SCA.uo n p Uin].getD j 0)
      T := W12j.numsCA_of genNums3_SCA_A2 T

/-! ### Theorem A.1 -/

set_option maxHeartbeats 1000000 in
/--  **the generator budget fits Theorem A.1** at every `k ≥ 4`. -/
theorem bdG_le_A1 (k : ℕ) (hk : 4 ≤ k) : ∃ C : ℕ, ∀ n p, BdG n p ≤ C * W1k.BdA1 k n p := by
  refine ⟨PK 13 * (6 * PK 2) + 6 * PK 6 * PK 17 + 6 * PK 2 * PK 9, fun n p => ?_⟩
  set N := 2 ^ n with hN
  set a := n + 1 with ha
  set q := p + 1 with hq
  set b := n + p + 1 with hb
  set v := vA2 n p with hv
  set c := Nat.clog 2 (n + p + 3) with hc
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hq1 : 1 ≤ q := by omega
  have ha1 : 1 ≤ a := by omega
  have hba : b ≤ a * q := by rw [ha, hq, hb]; nlinarith
  have hv1 : v = a + c := by rw [hv, ha, hc]; unfold vA2; ring
  have hva : v ≤ a * (c + 1) := by rw [hv1]; nlinarith
  have h3 : n + p + 3 ≤ 3 * (a * q) := by rw [ha, hq]; nlinarith
  have hcl := clog_pow_le n p
  -- (c + 1)^k ≤ 6 PK k a q
  have hck (m : ℕ) : (c + 1) ^ m ≤ 6 * PK m * (a * q) := by
    have := (pw m c).trans (Nat.mul_le_mul_left _ hcl)
    calc (c + 1) ^ m ≤ PK m * (2 * (n + p + 3)) := this
      _ ≤ PK m * (2 * (3 * (a * q))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
      _ = 6 * PK m * (a * q) := by ring
  have hqk : q ^ 4 ≤ q ^ k := Nat.pow_le_pow_right hq1 hk
  have hNN : N ≤ N ^ 3 := Nat.le_self_pow (by norm_num) _
  have hN2 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by norm_num)
  have hB : W1k.BdA1 k n p = q ^ k * (N ^ 3 * a ^ 4) := rfl
  have hG : BdG n p = N ^ 2 * a ^ 12 * b ^ 2 * v ^ 2 + N * a ^ 12 * b ^ 2 * v ^ 6 + a ^ 3 * b ^ 3 * v ^ 2 := rfl
  have t1 : N ^ 2 * a ^ 12 * b ^ 2 * v ^ 2 ≤ PK 13 * (6 * PK 2) * (q ^ k * (N ^ 3 * a ^ 4)) := by
    calc N ^ 2 * a ^ 12 * b ^ 2 * v ^ 2 ≤ N ^ 2 * a ^ 12 * (a * q) ^ 2 * (a * (c + 1)) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hba 2)) (Nat.pow_le_pow_left hva 2)
      _ = N ^ 2 * a ^ 16 * q ^ 2 * (c + 1) ^ 2 := by ring
      _ ≤ N ^ 2 * a ^ 16 * q ^ 2 * (6 * PK 2 * (a * q)) := Nat.mul_le_mul_left _ (hck 2)
      _ = 6 * PK 2 * (a ^ 13 * (N ^ 2 * a ^ 4 * q ^ 3)) := by ring
      _ ≤ 6 * PK 2 * ((PK 13 * N) * (N ^ 2 * a ^ 4 * q ^ 3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (pw 13 n))
      _ = PK 13 * (6 * PK 2) * (q ^ 3 * (N ^ 3 * a ^ 4)) := by ring
      _ ≤ PK 13 * (6 * PK 2) * (q ^ k * (N ^ 3 * a ^ 4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          ((Nat.pow_le_pow_right hq1 (by omega)).trans hqk))
  have t2 : N * a ^ 12 * b ^ 2 * v ^ 6 ≤ 6 * PK 6 * PK 17 * (q ^ k * (N ^ 3 * a ^ 4)) := by
    calc N * a ^ 12 * b ^ 2 * v ^ 6 ≤ N * a ^ 12 * (a * q) ^ 2 * (a * (c + 1)) ^ 6 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hba 2)) (Nat.pow_le_pow_left hva 6)
      _ = N * a ^ 20 * q ^ 2 * (c + 1) ^ 6 := by ring
      _ ≤ N * a ^ 20 * q ^ 2 * (6 * PK 6 * (a * q)) := Nat.mul_le_mul_left _ (hck 6)
      _ = 6 * PK 6 * (a ^ 17 * (N * a ^ 4 * q ^ 3)) := by ring
      _ ≤ 6 * PK 6 * ((PK 17 * N) * (N * a ^ 4 * q ^ 3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (pw 17 n))
      _ = 6 * PK 6 * PK 17 * (q ^ 3 * (N ^ 2 * a ^ 4)) := by ring
      _ ≤ 6 * PK 6 * PK 17 * (q ^ k * (N ^ 3 * a ^ 4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
          ((Nat.pow_le_pow_right hq1 (by omega)).trans hqk) (Nat.mul_le_mul_right _ hN2))
  have t3 : a ^ 3 * b ^ 3 * v ^ 2 ≤ 6 * PK 2 * PK 9 * (q ^ k * (N ^ 3 * a ^ 4)) := by
    calc a ^ 3 * b ^ 3 * v ^ 2 ≤ a ^ 3 * (a * q) ^ 3 * (a * (c + 1)) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hba 3)) (Nat.pow_le_pow_left hva 2)
      _ = a ^ 8 * q ^ 3 * (c + 1) ^ 2 := by ring
      _ ≤ a ^ 8 * q ^ 3 * (6 * PK 2 * (a * q)) := Nat.mul_le_mul_left _ (hck 2)
      _ = 6 * PK 2 * (a ^ 9 * q ^ 4) := by ring
      _ ≤ 6 * PK 2 * ((PK 9 * N) * q ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (pw 9 n))
      _ = 6 * PK 2 * PK 9 * (q ^ 4 * (N * 1)) := by ring
      _ ≤ 6 * PK 2 * PK 9 * (q ^ k * (N ^ 3 * a ^ 4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hqk
          (Nat.mul_le_mul hNN (Nat.one_le_pow _ _ ha1)))
  rw [hG, hB]
  have e : (PK 13 * (6 * PK 2) + 6 * PK 6 * PK 17 + 6 * PK 2 * PK 9) * (q ^ k * (N ^ 3 * a ^ 4)) =
      PK 13 * (6 * PK 2) * (q ^ k * (N ^ 3 * a ^ 4)) + 6 * PK 6 * PK 17 * (q ^ k * (N ^ 3 * a ^ 4)) +
      6 * PK 2 * PK 9 * (q ^ k * (N ^ 3 * a ^ 4)) := by ring
  omega

theorem genSrcC_A1 (k : ℕ) (hk : 4 ≤ k) : W12jG.GenSrcC (W1k.BdA1 k) := genSrcC_mono (bdG_le_A1 k hk)
theorem genNums3_ST_A1 (k : ℕ) (hk : 4 ≤ k) : W12jG.GenNums3 (W1k.BdA1 k) W1k.ST :=
  genNums3_mono (bdG_le_A1 k hk) genNums3_ST
theorem genNums3_SC_A1 (k : ℕ) (hk : 4 ≤ k) : W12jG.GenNums3 (W1k.BdA1 k) W1k.SC :=
  genNums3_mono (bdG_le_A1 k hk) genNums3_SC
theorem genNums3_SQ1_A1 (k : ℕ) (hk : 4 ≤ k) : W12jG.GenNums3 (W1k.BdA1 k) W1k.SQ :=
  genNums3_mono (bdG_le_A1 k hk) genNums3_SQ1

end W12p

end IBC

end LinearQuerySynthesis

