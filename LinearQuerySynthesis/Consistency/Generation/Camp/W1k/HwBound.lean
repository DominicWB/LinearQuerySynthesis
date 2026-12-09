import LinearQuerySynthesis.Consistency.Generation.CampW9a.ColSize
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.HwStage

set_option autoImplicit false

/-!
* `Hw_master`: `Hw ≤ 461648 N³ (W_h + 1) + 2²³ V¹¹ N²`, `V` the envelope at `r = rCh n p`;
* `Hw_le_two_term`: `Hw ≤ 461648·11183 · N³ (n+p+1) + 2²³·49250¹¹ · N² (n+p+1)¹¹`;
* `Hw_le_poly`: `Hw ≤ (461648·11183 + 2²³·49250¹¹) N³ (n+p+1)¹¹`;
* `Hw_le_fixed`: at fixed `p`, `Hw ≤ C_p N³ (n + 1)`.

`Hw_le` follows.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Bin


/-- **The five stages, the input and the address width**, in `N³ (W_h + 1)` and `V¹¹ N²`. -/
theorem Hw_master (n p : ℕ) (Uin : UM n p) :
    Hw n p Uin ≤ 461648 * ((2 ^ n) ^ 3 * (PrmB.Wh n p + 1)) +
      2 ^ 23 * (WireM.V n p (RS.rCh n p) ^ 11 * (2 ^ n) ^ 2) := by
  have hP := stP_le n p (RS.rCh n p) (AddrP.Mtop n p Uin)
  have hT := stT_le n p (RS.rCh n p)
  have hC := stC_le n p (RS.rCh n p)
  have hR := stR_le n p (RS.rCh n p)
  have hQ := stQ_le n p (RS.rCh n p)
  have hA : Aw n p ≤ 19 * WireM.V n p (RS.rCh n p) ^ 4 := WireM.widthW_le n p (RS.rCh n p)
  have hX := (envV n p (RS.rCh n p)).2.2.2.2.2.2.2.2.2
  unfold Hw
  set X := WireM.V n p (RS.rCh n p) with hXd
  set N := 2 ^ n with hNd
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hX1 : 1 ≤ X := by omega
  have q1 := XN_le hX1 hN (a := 0) (b := 2) (a' := 11) (b' := 2) (by norm_num) (by norm_num)
  have q2 := XN_le hX1 hN (a := 4) (b := 0) (a' := 11) (b' := 2) (by norm_num) (by norm_num)
  have q3 := XN_le hX1 hN (a := 5) (b := 2) (a' := 11) (b' := 2) (by norm_num) (by norm_num)
  have q4 := XN_le hX1 hN (a := 6) (b := 0) (a' := 11) (b' := 2) (by norm_num) (by norm_num)
  have q5 := XN_le hX1 hN (a := 6) (b := 2) (a' := 11) (b' := 2) (by norm_num) (by norm_num)
  have q6 := XN_le hX1 hN (a := 3) (b := 2) (a' := 11) (b' := 2) (by norm_num) (by norm_num)
  simp only [pow_zero, one_mul, mul_one] at q1 q2 q4
  omega

/-- **Stronger form, two terms**: `Hw ≤ 461648·11183 · N³ (n+p+1) + 2²³·49250¹¹ · N² (n+p+1)¹¹`. -/
theorem Hw_le_two_term (n p : ℕ) (Uin : UM n p) :
    Hw n p Uin ≤ 461648 * 11183 * ((2 ^ n) ^ 3 * (n + p + 1)) +
      2 ^ 23 * 49250 ^ 11 * ((2 ^ n) ^ 2 * (n + p + 1) ^ 11) := by
  have hM := Hw_master n p Uin
  have hW := GateX.Wh_le n p
  have hV := _root_.LinearQuerySynthesis.Refined.WireCA.V_ch_le n p
  calc Hw n p Uin ≤ _ := hM
    _ ≤ 461648 * ((2 ^ n) ^ 3 * (11183 * (n + p + 1))) +
        2 ^ 23 * ((49250 * (n + p + 1)) ^ 11 * (2 ^ n) ^ 2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hV 11)))
    _ = _ := by ring

/-- **Stronger form, one term**: `Hw ≤ (461648·11183 + 2²³·49250¹¹) N³ (n+p+1)¹¹`, every `U_in`. -/
theorem Hw_le_poly (n p : ℕ) (Uin : UM n p) :
    Hw n p Uin ≤ (461648 * 11183 + 2 ^ 23 * 49250 ^ 11) * (2 ^ n) ^ 3 * (n + p + 1) ^ 11 := by
  have h := Hw_le_two_term n p Uin
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have a1 : (2 ^ n) ^ 3 * (n + p + 1) ≤ (2 ^ n) ^ 3 * (n + p + 1) ^ 11 :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
  have a2 : (2 ^ n) ^ 2 * (n + p + 1) ^ 11 ≤ (2 ^ n) ^ 3 * (n + p + 1) ^ 11 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN (by norm_num))
  calc Hw n p Uin ≤ _ := h
    _ ≤ 461648 * 11183 * ((2 ^ n) ^ 3 * (n + p + 1) ^ 11) +
        2 ^ 23 * 49250 ^ 11 * ((2 ^ n) ^ 3 * (n + p + 1) ^ 11) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ a1) (Nat.mul_le_mul_left _ a2)
    _ = _ := by ring

/-- **Stronger form at fixed `p`**: `Hw ≤ C_p N³ (n + 1)`, `C_p` explicit, every `U_in`. -/
theorem Hw_le_fixed (p n : ℕ) (Uin : UM n p) :
    Hw n p Uin ≤ (461648 * 11183 * (p + 1) +
      2 ^ 23 * 49250 ^ 11 * ((p + 1) ^ 11 * (Nat.factorial 11 * 2 ^ 11))) * ((2 ^ n) ^ 3 * (n + 1)) := by
  have h := Hw_le_two_term n p Uin
  have hY : n + p + 1 ≤ (p + 1) * (n + 1) := by
    have e : (p + 1) * (n + 1) = p * n + n + p + 1 := by ring
    omega
  have hpow := GateX.pow_le_two_pow 11 n
  have a1 : (2 ^ n) ^ 3 * (n + p + 1) ≤ (p + 1) * ((2 ^ n) ^ 3 * (n + 1)) := by
    calc _ ≤ (2 ^ n) ^ 3 * ((p + 1) * (n + 1)) := Nat.mul_le_mul_left _ hY
      _ = _ := by ring
  have a2 : (2 ^ n) ^ 2 * (n + p + 1) ^ 11 ≤
      (p + 1) ^ 11 * (Nat.factorial 11 * 2 ^ 11) * ((2 ^ n) ^ 3 * (n + 1)) := by
    calc (2 ^ n) ^ 2 * (n + p + 1) ^ 11 ≤ (2 ^ n) ^ 2 * ((p + 1) * (n + 1)) ^ 11 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hY 11)
      _ = (p + 1) ^ 11 * ((n + 1) ^ 11 * (2 ^ n) ^ 2) := by ring
      _ ≤ (p + 1) ^ 11 * ((Nat.factorial 11 * 2 ^ 11 * 2 ^ n) * (2 ^ n) ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
      _ = (p + 1) ^ 11 * (Nat.factorial 11 * 2 ^ 11) * ((2 ^ n) ^ 3 * 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  calc Hw n p Uin ≤ _ := h
    _ ≤ 461648 * 11183 * ((p + 1) * ((2 ^ n) ^ 3 * (n + 1))) +
        2 ^ 23 * 49250 ^ 11 * ((p + 1) ^ 11 * (Nat.factorial 11 * 2 ^ 11) * ((2 ^ n) ^ 3 * (n + 1))) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ a1) (Nat.mul_le_mul_left _ a2)
    _ = _ := by ring

/--  **`Hw_le`**. -/
theorem Hw_le : ∃ (C k : ℕ), (∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      Hw n p Uin ≤ C * (2 ^ n) ^ 3 * (n + p + 1) ^ k) ∧
    ∀ p, ∃ Cp, ∀ (n : ℕ) (Uin : UM n p), AddrP.Adm n p Uin → Hw n p Uin ≤ Cp * ((2 ^ n) ^ 3 * (n + 1) ^ 2) :=
  ⟨461648 * 11183 + 2 ^ 23 * 49250 ^ 11, 11, fun n p Uin _ => Hw_le_poly n p Uin, fun p =>
    ⟨_, fun n Uin _ => (Hw_le_fixed p n Uin).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)))⟩⟩

end W1k

end IBC

end LinearQuerySynthesis

