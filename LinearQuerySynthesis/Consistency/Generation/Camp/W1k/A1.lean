import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Top
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.C1

set_option autoImplicit false

/-! Supporting definitions and lemmas (`size_A1`, `A1_of_blocks`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin

/-- **The size of the wire oracle is below `2^(c Tb)`** at the input promise. -/
theorem size_A1 : ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
    (Gw n p Uin).length + Hw n p Uin < 2 ^ (c * Prm.Tb n p) := by
  obtain ⟨CG, hG⟩ := _root_.LinearQuerySynthesis.Refined.BitEval.A1_gates_cube
  obtain ⟨CH, hH⟩ : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), Hw n p Uin ≤ C * (2 ^ n) ^ 3 * (n + p + 1) ^ 11 :=
    ⟨_, Hw_le_poly⟩
  refine ⟨CG + CH + 16, fun n p Uin hA => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = n + p + 1 := ⟨_, rfl⟩
  have hTb : Prm.Tb n p = 2000 * m := by rw [hm]; rfl
  have h1 := hG n p Uin hA
  have h2 := hH n p Uin
  rw [← hm] at h1 h2
  have hgw : (Gw n p Uin).length = (WireM.oracleCircW n p (RS.rCh n p) Uin).gates.length := rfl
  have hm1 : 1 ≤ m := by omega
  have h11 : m ^ 11 ≤ m ^ 13 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hN : (2 ^ n) ^ 3 ≤ 2 ^ (3 * m) := by
    rw [← pow_mul, Nat.mul_comm]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h13 : m ^ 13 ≤ 2 ^ (13 * m) := by
    rw [Nat.mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 13
  have hC : CG + CH < 2 ^ (CG + CH) := Nat.lt_two_pow_self
  have hsum : (Gw n p Uin).length + Hw n p Uin ≤ (CG + CH) * ((2 ^ n) ^ 3 * m ^ 13) := by
    have : CH * (2 ^ n) ^ 3 * m ^ 11 ≤ CH * ((2 ^ n) ^ 3 * m ^ 13) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h11)
    have e : (CG + CH) * ((2 ^ n) ^ 3 * m ^ 13) = CG * ((2 ^ n) ^ 3 * m ^ 13) + CH * ((2 ^ n) ^ 3 * m ^ 13) := by
      ring
    omega
  have hpos : 0 < (2 ^ n) ^ 3 * m ^ 13 := Nat.mul_pos (by positivity) (pow_pos (by omega) 13)
  calc (Gw n p Uin).length + Hw n p Uin ≤ (CG + CH) * ((2 ^ n) ^ 3 * m ^ 13) := hsum
    _ < 2 ^ (CG + CH) * ((2 ^ n) ^ 3 * m ^ 13) := Nat.mul_lt_mul_of_pos_right hC hpos
    _ ≤ 2 ^ (CG + CH) * (2 ^ (3 * m) * 2 ^ (13 * m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hN h13)
    _ = 2 ^ (CG + CH + 16 * m) := by rw [← pow_add, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ ((CG + CH + 16) * Prm.Tb n p) := Nat.pow_le_pow_right (by norm_num) (by rw [hTb]; nlinarith)

/-- **`A1_gen` against its inputs, from the blocks.** -/
theorem A1_of_blocks (hB : BlocksHold) : A1Of := by
  intro k T hI
  obtain ⟨cs, hcs⟩ := size_A1
  obtain ⟨P, K, c, hP⟩ := genOfB_holds hB (BdA1 k) T ST SC SR SQ hI.core hI.stT hI.stC hI.stR hI.stQ
    ⟨cs, fun n p Uin hA => by rw [← Gw_eq, ← Hw_eq]; exact hcs n p Uin hA⟩
  refine ⟨P, K, c, k, fun n p Uin hA => ?_⟩
  rw [Gw_eq, Hw_eq]
  refine ⟨(hP n p Uin hA).1, ?_⟩
  have h := (hP n p Uin hA).2
  have e : K * BdA1 k n p = K * (p + 1) ^ k * ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by unfold BdA1; ring
  rw [e] at h
  exact h

end W1k

end IBC

end LinearQuerySynthesis

