import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.HwBound

set_option autoImplicit false

/-! Arithmetic bounds used by the public indexed writing-time corollaries. -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic


/-- The arithmetic of `compileA1_time`. -/
theorem arith_A1 {cost K G H CG CH c k kH N T X a b : ℕ} (hN : 1 ≤ N) (hT1 : 1 ≤ T) (hX : X ≤ T)
    (ha : a ≤ T) (hb : b ≤ T) (hG : G ≤ CG * (N ^ 3 * X ^ 13)) (hH : H ≤ CH * N ^ 3 * X ^ kH)
    (hc : cost ≤ K * (G + H) * cB (c * T) + K * a ^ k * (N ^ 3 * b ^ 4)) :
    cost ≤ (K * (CG + CH) * (4 * (2 * c + 1) ^ 2) + K) * (N ^ 4 * T ^ (13 + kH + 2 + k + 4)) := by
  set m := 13 + kH + 2 + k + 4 with hm
  have hT13 : X ^ 13 ≤ T ^ (13 + kH) :=
    (Nat.pow_le_pow_left hX 13).trans (Nat.pow_le_pow_right hT1 (by omega))
  have hTk : X ^ kH ≤ T ^ (13 + kH) :=
    (Nat.pow_le_pow_left hX kH).trans (Nat.pow_le_pow_right hT1 (by omega))
  have hN34 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN (by norm_num)
  have hG' : G ≤ CG * (N ^ 4 * T ^ (13 + kH)) :=
    hG.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN34 hT13))
  have hH' : H ≤ CH * (N ^ 4 * T ^ (13 + kH)) := by
    calc H ≤ CH * N ^ 3 * X ^ kH := hH
      _ = CH * (N ^ 3 * X ^ kH) := by ring
      _ ≤ CH * (N ^ 4 * T ^ (13 + kH)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hN34 hTk)
  have hcB : cB (c * T) ≤ 4 * (2 * c + 1) ^ 2 * T ^ 2 := by
    unfold cB
    have h1 : 2 * (c * T) + 1 ≤ (2 * c + 1) * T := by nlinarith
    calc 4 * (2 * (c * T) + 1) ^ 2 ≤ 4 * ((2 * c + 1) * T) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
      _ = 4 * (2 * c + 1) ^ 2 * T ^ 2 := by ring
  have hm1 : T ^ (13 + kH) * T ^ 2 ≤ T ^ m := by
    rw [← pow_add]; exact Nat.pow_le_pow_right hT1 (by omega)
  have hak : a ^ k * (N ^ 3 * b ^ 4) ≤ N ^ 4 * T ^ m := by
    have h1 : a ^ k ≤ T ^ k := Nat.pow_le_pow_left ha k
    have h2 : b ^ 4 ≤ T ^ 4 := Nat.pow_le_pow_left hb 4
    have h3 : T ^ k * T ^ 4 ≤ T ^ m := by
      rw [← pow_add]; exact Nat.pow_le_pow_right hT1 (by omega)
    calc a ^ k * (N ^ 3 * b ^ 4) ≤ T ^ k * (N ^ 4 * T ^ 4) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul hN34 h2)
      _ = N ^ 4 * (T ^ k * T ^ 4) := by ring
      _ ≤ N ^ 4 * T ^ m := Nat.mul_le_mul_left _ h3
  have hGH : G + H ≤ (CG + CH) * (N ^ 4 * T ^ (13 + kH)) := by
    have := Nat.add_le_add hG' hH'
    calc G + H ≤ CG * (N ^ 4 * T ^ (13 + kH)) + CH * (N ^ 4 * T ^ (13 + kH)) := this
      _ = (CG + CH) * (N ^ 4 * T ^ (13 + kH)) := by ring
  have hprod : K * (G + H) * cB (c * T) ≤ K * (CG + CH) * (4 * (2 * c + 1) ^ 2) * (N ^ 4 * T ^ m) := by
    calc K * (G + H) * cB (c * T)
        ≤ K * ((CG + CH) * (N ^ 4 * T ^ (13 + kH))) * (4 * (2 * c + 1) ^ 2 * T ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hGH) hcB
      _ = K * (CG + CH) * (4 * (2 * c + 1) ^ 2) * (N ^ 4 * (T ^ (13 + kH) * T ^ 2)) := by ring
      _ ≤ K * (CG + CH) * (4 * (2 * c + 1) ^ 2) * (N ^ 4 * T ^ m) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm1)
  have hsec : K * a ^ k * (N ^ 3 * b ^ 4) ≤ K * (N ^ 4 * T ^ m) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hak
  calc cost ≤ K * (G + H) * cB (c * T) + K * a ^ k * (N ^ 3 * b ^ 4) := hc
    _ ≤ K * (CG + CH) * (4 * (2 * c + 1) ^ 2) * (N ^ 4 * T ^ m) + K * (N ^ 4 * T ^ m) :=
        Nat.add_le_add hprod hsec
    _ = (K * (CG + CH) * (4 * (2 * c + 1) ^ 2) + K) * (N ^ 4 * T ^ m) := by ring


/-- The arithmetic of `genA2_time_fixed`. -/
theorem arith_A2 {cost K G H CG CH c k N Y Z q : ℕ} (hY : 1 ≤ Y) (hZ : Z ≤ q * Y)
    (hG : G ≤ CG * (N ^ 3 * Y ^ 2)) (hH : H ≤ CH * (N ^ 3 * Y ^ 2))
    (hc : cost ≤ K * (G + H) * cB (c * (2000 * Z)) + K * q ^ k * (N ^ 3 * Y ^ 4)) :
    cost ≤ (K * (CG + CH) * (4 * (4000 * c * q + 1) ^ 2) + K * q ^ k) * (N ^ 3 * Y ^ 4) := by
  have hcB : cB (c * (2000 * Z)) ≤ 4 * (4000 * c * q + 1) ^ 2 * Y ^ 2 := by
    unfold cB
    have h0 : c * Z ≤ c * (q * Y) := Nat.mul_le_mul_left _ hZ
    have h1 : 2 * (c * (2000 * Z)) + 1 ≤ (4000 * c * q + 1) * Y := by
      have e : (4000 * c * q + 1) * Y = 4000 * (c * (q * Y)) + Y := by ring
      rw [e]
      have e2 : 2 * (c * (2000 * Z)) = 4000 * (c * Z) := by ring
      rw [e2]
      omega
    calc 4 * (2 * (c * (2000 * Z)) + 1) ^ 2 ≤ 4 * ((4000 * c * q + 1) * Y) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
      _ = 4 * (4000 * c * q + 1) ^ 2 * Y ^ 2 := by ring
  have hGH : G + H ≤ (CG + CH) * (N ^ 3 * Y ^ 2) := by
    have := Nat.add_le_add hG hH
    calc G + H ≤ CG * (N ^ 3 * Y ^ 2) + CH * (N ^ 3 * Y ^ 2) := this
      _ = (CG + CH) * (N ^ 3 * Y ^ 2) := by ring
  calc cost ≤ K * (G + H) * cB (c * (2000 * Z)) + K * q ^ k * (N ^ 3 * Y ^ 4) := hc
    _ ≤ K * ((CG + CH) * (N ^ 3 * Y ^ 2)) * (4 * (4000 * c * q + 1) ^ 2 * Y ^ 2) +
          K * q ^ k * (N ^ 3 * Y ^ 4) :=
        Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ hGH) hcB) _
    _ = (K * (CG + CH) * (4 * (4000 * c * q + 1) ^ 2) + K * q ^ k) * (N ^ 3 * Y ^ 4) := by ring


end W1k

end IBC

end LinearQuerySynthesis

