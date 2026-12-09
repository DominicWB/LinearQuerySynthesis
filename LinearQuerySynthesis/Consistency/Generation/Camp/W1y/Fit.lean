import LinearQuerySynthesis.Consistency.Generation.Camp.W12e.TermV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Arith
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.DecTab

set_option autoImplicit false
set_option linter.unnecessarySeqFocus false

/-!
* `vA2_ge`: `2 · 2^n · (n + p + 3) ≤ 2^v` (`v = vA2 n p`); `vA2_le`: `v ≤ 4 (n + p + 1)`.
* `VB_lt`: `VB n p < 2^{8v + 41}` (the width `Z = Zi + 8v + 50` bounds every value).
* `Tot_le`: `Tot n p ≤ 10^13 (N² (n+1)^7 v + N (n+1)^5 b v)`.
* `uC_le`: `uC (Zi + 8v + 50) ≤ 2 · 117² · v² · cB Zi`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1y

open Exec Gen W1jB Refined

theorem vA2_ge (n p : ℕ) : 2 * 2 ^ n * (n + p + 3) ≤ 2 ^ vA2 n p := by
  have h := Nat.le_pow_clog (b := 2) (by norm_num) (n + p + 3)
  rw [show vA2 n p = 1 + n + Nat.clog 2 (n + p + 3) from rfl, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul_left _ h



theorem n_le_vA2 (n p : ℕ) : n + 1 ≤ vA2 n p := by show n + 1 ≤ 1 + n + Nat.clog 2 (n + p + 3); omega

theorem sB_le (n : ℕ) : WRowT.sB n ≤ Prm.J n * 2 ^ n := by
  rw [sB_eq]
  calc ∑ u ∈ Finset.range (Prm.J n), itS n u / 128 ≤ ∑ _u ∈ Finset.range (Prm.J n), 2 ^ n :=
        Finset.sum_le_sum fun u _ => le_trans (Nat.div_le_self _ _) (itS_le n u)
    _ = Prm.J n * 2 ^ n := by simp

theorem L_le (n p : ℕ) : Prm.L n p ≤ p + Prm.J n + 11 := by
  have := clog_le_self (Prm.J n + 1)
  show (p + 10 + Nat.clog 2 (Prm.J n + 1)) / 2 ≤ _; omega

/-! ### The value bound -/

theorem VB_lt (n p : ℕ) : VB n p < 2 ^ (8 * vA2 n p + 41) := by
  set X := 2 ^ vA2 n p with hX
  have hg := vA2_ge n p
  have hJ := Prm.J_le n
  have hsB := sB_le n
  have hL := L_le n p
  have hm := fieldDeg_le n
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hNX : 2 ^ n ≤ X := by nlinarith
  have hbX : n + p + 3 ≤ X := by nlinarith
  have hX1 : 1 ≤ X := by omega
  have a1 : Prm.J n + 1 ≤ 181 * X := by omega
  have a2 : WRowT.sB n + 1 ≤ 181 * X ^ 2 := by
    have : Prm.J n * 2 ^ n ≤ 180 * X * X := Nat.mul_le_mul (by omega) hNX
    nlinarith
  have a3 : fieldDeg n + 1 ≤ X := by omega
  have a4 : Prm.L n p + 1 ≤ 180 * X := by omega
  have hP : P6 n p ≤ 181 ^ 3 * 180 * X ^ 8 := by
    show (Prm.J n + 1) * (WRowT.sB n + 1) * (WRowT.sB n + 1) * (fieldDeg n + 1) * (fieldDeg n + 1) * (Prm.L n p + 1) ≤ _
    calc _ ≤ (181 * X) * (181 * X ^ 2) * (181 * X ^ 2) * X * X * (180 * X) := by gcongr
      _ = 181 ^ 3 * 180 * X ^ 8 := by ring
  have hX2 : X ≤ X ^ 8 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 8 := Nat.pow_le_pow_right hX1 (by norm_num)
  have hX3 : X ^ 2 ≤ X ^ 8 := Nat.pow_le_pow_right hX1 (by norm_num)
  have a5 : 4 * ((Prm.J n + 1) * 2 ^ (n + 1)) ≤ 1448 * X ^ 2 := by
    have : 2 ^ (n + 1) ≤ 2 * X := by rw [pow_succ]; omega
    calc 4 * ((Prm.J n + 1) * 2 ^ (n + 1)) ≤ 4 * ((181 * X) * (2 * X)) := by gcongr
      _ = 1448 * X ^ 2 := by ring
  have hVB : VB n p ≤ 2 ^ 33 * X ^ 8 := by
    show 4 * P6 n p + 4 * ((Prm.J n + 1) * 2 ^ (n + 1)) + p + 16 * n + 64 ≤ _
    have : 4 * (181 ^ 3 * 180) + 1448 + 64 ≤ 2 ^ 33 := by norm_num
    nlinarith
  have e : 2 ^ (8 * vA2 n p + 41) = 2 ^ 41 * X ^ 8 := by rw [hX, ← pow_mul, ← pow_add]; ring_nf
  rw [e]
  have : 0 < X ^ 8 := by positivity
  nlinarith

theorem G_le {n p x : ℕ} (h : x + 1 ≤ P6 n p) : Gf x ≤ 8 * vA2 n p + 42 := by
  have h1 : x + 1 ≤ 2 ^ (8 * vA2 n p + 41) := by
    have := VB_lt n p; have := P6_le_VB n p; omega
  have := Nat.clog_le_of_le_pow h1
  unfold Gf; omega

/-! ### The time in units -/

/-- The monomial `N² (n+1)^7 (n+p+1) v` dominating the time in units. -/
def Mo (n p : ℕ) : ℕ := (2 ^ n) ^ 2 * (n + 1) ^ 7 * (n + p + 1) * vA2 n p

theorem len6_le (n p : ℕ) : Prm.J n * WRowT.S6 n p ≤ 6188400 * ((n + 1) ^ 3 * 2 ^ n * (n + p + 1)) := by
  have hJ := Prm.J_le n
  have hsB := sB_le n
  have hL := L_le n p
  have hm := fieldDeg_le n
  have h1 : Prm.J n ≤ 180 * (n + 1) := by omega
  have h2 : Prm.L n p ≤ 191 * (n + p + 1) := by omega
  have h3 : WRowT.sB n ≤ 180 * (n + 1) * 2 ^ n := le_trans hsB (Nat.mul_le_mul_right _ h1)
  show Prm.J n * (Prm.L n p * fieldDeg n * WRowT.sB n) ≤ _
  calc _ ≤ (180 * (n + 1)) * ((191 * (n + p + 1)) * (n + 1) * (180 * (n + 1) * 2 ^ n)) := by gcongr
    _ = _ := by ring

theorem len7_le (n : ℕ) : Prm.J n * WRowT.S7 n ≤ 5864400 * ((n + 1) ^ 4 * (2 ^ n) ^ 2) := by
  have hJ := Prm.J_le n
  have hsB := sB_le n
  have hm := fieldDeg_le n
  have h1 : Prm.J n ≤ 180 * (n + 1) := by omega
  have h3 : WRowT.sB n ≤ 180 * (n + 1) * 2 ^ n := le_trans hsB (Nat.mul_le_mul_right _ h1)
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h4 : WRowT.sB n + 1 ≤ 181 * (n + 1) * 2 ^ n := by nlinarith
  show Prm.J n * (WRowT.sB n * (WRowT.sB n + 1) * fieldDeg n) ≤ _
  calc _ ≤ (180 * (n + 1)) * ((180 * (n + 1) * 2 ^ n) * (181 * (n + 1) * 2 ^ n) * (n + 1)) := by gcongr
    _ = _ := by ring

theorem len8_le (n : ℕ) : Prm.J n * WRowT.S8 n ≤ 5864400 * ((n + 1) ^ 5 * (2 ^ n) ^ 2) := by
  have hJ := Prm.J_le n
  have hsB := sB_le n
  have hm := fieldDeg_le n
  have h1 : Prm.J n ≤ 180 * (n + 1) := by omega
  have h3 : WRowT.sB n ≤ 180 * (n + 1) * 2 ^ n := le_trans hsB (Nat.mul_le_mul_right _ h1)
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h4 : WRowT.sB n + 1 ≤ 181 * (n + 1) * 2 ^ n := by nlinarith
  show Prm.J n * (WRowT.sB n * (WRowT.sB n + 1) * fieldDeg n * fieldDeg n) ≤ _
  calc _ ≤ (180 * (n + 1)) * ((180 * (n + 1) * 2 ^ n) * (181 * (n + 1) * 2 ^ n) * (n + 1) * (n + 1)) := by gcongr
    _ = _ := by ring

theorem G6_le (n p : ℕ) : Gf (Prm.J n * WRowT.S6 n p) ≤ 50 * vA2 n p := by
  have := G_le (n := n) (p := p) (x := Prm.J n * WRowT.S6 n p) (P6_facts n p).2.2.2.2.2.2.2.1
  have := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p; omega

theorem G7_le (n p : ℕ) : Gf (Prm.J n * WRowT.S7 n) ≤ 50 * vA2 n p := by
  have := G_le (n := n) (p := p) (x := Prm.J n * WRowT.S7 n) (P6_facts n p).2.2.2.2.2.2.2.2.1
  have := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p; omega

theorem G8_le (n p : ℕ) : Gf (Prm.J n * WRowT.S8 n) ≤ 50 * vA2 n p := by
  have := G_le (n := n) (p := p) (x := Prm.J n * WRowT.S8 n) (P6_facts n p).2.2.2.2.2.2.2.2.2.1
  have := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p; omega

theorem sq7 (n : ℕ) : 60 * (2 * fieldDeg n + 4 + 1) ^ 2 + 6 ≤ 2946 * (n + 1) ^ 2 := by
  have hm := fieldDeg_le n
  have : 2 * fieldDeg n + 4 + 1 ≤ 7 * (n + 1) := by omega
  have : (2 * fieldDeg n + 4 + 1) ^ 2 ≤ (7 * (n + 1)) ^ 2 := Nat.pow_le_pow_left this 2
  nlinarith

theorem cE_aux {G v k x : ℕ} (hG : G ≤ 50 * v) (hx : x ≤ 2946 * k ^ 2) : G * x ≤ 147300 * (v * k ^ 2) := by
  calc G * x ≤ (50 * v) * (2946 * k ^ 2) := Nat.mul_le_mul hG hx
    _ = 147300 * (v * k ^ 2) := by ring

theorem cE6_le (n p : ℕ) : 3 + cE6 n p ≤ 151000 * (vA2 n p * (n + 1) ^ 2) := by
  have h := cE_aux (G6_le n p) (sq7 n)
  have hJ := Prm.J_le n
  have hm := fieldDeg_le n
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have hk : n + 1 ≤ vA2 n p * (n + 1) ^ 2 := by
    calc n + 1 = 1 * (n + 1) ^ 1 := by ring
      _ ≤ vA2 n p * (n + 1) ^ 2 := Nat.mul_le_mul hv (Nat.pow_le_pow_right (by omega) (by norm_num))
  unfold cE6; omega

theorem cE7_le (n p : ℕ) : 3 + cE7 n ≤ 151000 * (vA2 n p * (n + 1) ^ 2) := by
  have h := cE_aux (G7_le n p) (sq7 n)
  have hJ := Prm.J_le n
  have hm := fieldDeg_le n
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have hk : n + 1 ≤ vA2 n p * (n + 1) ^ 2 := by
    calc n + 1 = 1 * (n + 1) ^ 1 := by ring
      _ ≤ vA2 n p * (n + 1) ^ 2 := Nat.mul_le_mul hv (Nat.pow_le_pow_right (by omega) (by norm_num))
  unfold cE7; omega

theorem cE8_le (n p : ℕ) : 3 + cE8 n ≤ 153000 * (vA2 n p * (n + 1) ^ 2) := by
  have h := cE_aux (G8_le n p) (sq7 n)
  have hJ := Prm.J_le n
  have hm := fieldDeg_le n
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have hk : n + 1 ≤ vA2 n p * (n + 1) ^ 2 := by
    calc n + 1 = 1 * (n + 1) ^ 1 := by ring
      _ ≤ vA2 n p * (n + 1) ^ 2 := Nat.mul_le_mul hv (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hs : 30 * (2 * fieldDeg n + 4 + 1) ^ 2 ≤ 1470 * (vA2 n p * (n + 1) ^ 2) := by
    have : 2 * fieldDeg n + 4 + 1 ≤ 7 * (n + 1) := by omega
    have h2 : (2 * fieldDeg n + 4 + 1) ^ 2 ≤ (7 * (n + 1)) ^ 2 := Nat.pow_le_pow_left this 2
    have h3 : (n + 1) ^ 2 ≤ vA2 n p * (n + 1) ^ 2 := Nat.le_mul_of_pos_left _ hv
    nlinarith
  unfold cE8; omega

theorem costA_le (n : ℕ) : costA n ≤ 1200 * ((2 ^ n) ^ 2 * (n + 1) ^ 2) := by
  have hm := fieldDeg_le n
  have hm1 := one_le_fieldDeg n
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hNN : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have e1 : 2 ^ fieldDeg n ≤ 2 * 2 ^ n := by rw [← hNN]; exact two_pow_le hm
  have e2 : 2 ^ (fieldDeg n / 2 + 1) ≤ 2 * 2 ^ n := by
    rw [← hNN]; exact two_pow_le (by unfold fieldDeg at *; omega)
  have e3 : (fieldDeg n + 1) * (16 * (2 * fieldDeg n + 4) + 16) + 4 * (2 * fieldDeg n + 4) + 13 ≤ 261 * (n + 1) ^ 2 := by
    nlinarith
  have e4 : cF (fieldDeg n) (2 * fieldDeg n + 4) + 1 ≤ 540 * (2 ^ n * (n + 1) ^ 2) := by
    unfold cF
    have := Nat.mul_le_mul e2 e3
    have : fieldDeg n ≤ 2 ^ n * (n + 1) ^ 2 := by nlinarith
    nlinarith
  have e5 := Nat.mul_le_mul e1 e4
  have e6 : n + 1 ≤ (2 ^ n) ^ 2 * (n + 1) ^ 2 := by nlinarith
  unfold costA
  calc _ ≤ 2 * 2 ^ n * (540 * (2 ^ n * (n + 1) ^ 2)) + 4 * fieldDeg n + 2 * n + 16 := by omega
    _ ≤ 1200 * ((2 ^ n) ^ 2 * (n + 1) ^ 2) := by nlinarith

theorem mono_le {a b c d : ℕ} (h1 : a ≤ c) (h2 : b ≤ d) : a * b ≤ c * d := Nat.mul_le_mul h1 h2

theorem Tot_le (n p : ℕ) : Tot n p ≤ 10 ^ 13 * Mo n p := by
  set N := 2 ^ n with hN
  set k := n + 1 with hk
  set b := n + p + 1 with hb
  set v := vA2 n p with hv
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hk1 : 1 ≤ k := by omega
  have hb1 : 1 ≤ b := by omega
  have hv1 : 1 ≤ v := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have hM : Mo n p = N ^ 2 * k ^ 7 * b * v := rfl
  have pk : ∀ i, i ≤ 7 → k ^ i ≤ k ^ 7 := fun i hi => Nat.pow_le_pow_right hk1 hi
  have pN : N ≤ N ^ 2 := by nlinarith
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  -- the monomials below `Mo`
  have m1 : N ^ 2 * k ^ 2 ≤ Mo n p := by
    rw [hM]; calc N ^ 2 * k ^ 2 = N ^ 2 * k ^ 2 * 1 * 1 := by ring
      _ ≤ N ^ 2 * k ^ 7 * b * v := by gcongr; omega
  have m2 : k ≤ Mo n p := by
    rw [hM]; calc k = 1 * k ^ 1 * 1 * 1 := by ring
      _ ≤ N ^ 2 * k ^ 7 * b * v := by gcongr; omega
  have m0 : 1 ≤ Mo n p := le_trans hk1 m2
  have m3 : k ^ 3 * N * b ≤ Mo n p := by
    rw [hM]; calc k ^ 3 * N * b = N * k ^ 3 * b * 1 := by ring
      _ ≤ N ^ 2 * k ^ 7 * b * v := by gcongr; omega
  have m4 : k ^ 4 * N ^ 2 ≤ Mo n p := by
    rw [hM]; calc k ^ 4 * N ^ 2 = N ^ 2 * k ^ 4 * 1 * 1 := by ring
      _ ≤ N ^ 2 * k ^ 7 * b * v := by gcongr; omega
  have m5 : k ^ 5 * N ^ 2 ≤ Mo n p := by
    rw [hM]; calc k ^ 5 * N ^ 2 = N ^ 2 * k ^ 5 * 1 * 1 := by ring
      _ ≤ N ^ 2 * k ^ 7 * b * v := by gcongr; omega
  have m6 : k ^ 3 * N * b * (v * k ^ 2) ≤ Mo n p := by
    rw [hM]; calc k ^ 3 * N * b * (v * k ^ 2) = N * k ^ 5 * b * v := by ring
      _ ≤ N ^ 2 * k ^ 7 * b * v := by gcongr; omega
  have m7 : k ^ 4 * N ^ 2 * (v * k ^ 2) ≤ Mo n p := by
    rw [hM]; calc k ^ 4 * N ^ 2 * (v * k ^ 2) = N ^ 2 * k ^ 6 * 1 * v := by ring
      _ ≤ N ^ 2 * k ^ 7 * b * v := by gcongr; omega
  have m8 : k ^ 5 * N ^ 2 * (v * k ^ 2) ≤ Mo n p := by
    rw [hM]; calc k ^ 5 * N ^ 2 * (v * k ^ 2) = N ^ 2 * k ^ 7 * 1 * v := by ring
      _ ≤ N ^ 2 * k ^ 7 * b * v := by gcongr
  -- the pieces
  have l6 := len6_le n p
  have l7 := len7_le n
  have l8 := len8_le n
  have c6 := cE6_le n p
  have c7 := cE7_le n p
  have c8 := cE8_le n p
  have cA := costA_le n
  have hJ := Prm.J_le n
  have q6 : Prm.J n * WRowT.S6 n p * (3 + cE6 n p) ≤ 6188400 * 151000 * Mo n p := by
    calc _ ≤ (6188400 * (k ^ 3 * N * b)) * (151000 * (v * k ^ 2)) := mono_le l6 c6
      _ = 6188400 * 151000 * (k ^ 3 * N * b * (v * k ^ 2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ m6
  have q7 : Prm.J n * WRowT.S7 n * (3 + cE7 n) ≤ 5864400 * 151000 * Mo n p := by
    calc _ ≤ (5864400 * (k ^ 4 * N ^ 2)) * (151000 * (v * k ^ 2)) := mono_le l7 c7
      _ = 5864400 * 151000 * (k ^ 4 * N ^ 2 * (v * k ^ 2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ m7
  have q8 : Prm.J n * WRowT.S8 n * (3 + cE8 n) ≤ 5864400 * 153000 * Mo n p := by
    calc _ ≤ (5864400 * (k ^ 5 * N ^ 2)) * (153000 * (v * k ^ 2)) := mono_le l8 c8
      _ = 5864400 * 153000 * (k ^ 5 * N ^ 2 * (v * k ^ 2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ m8
  have r6 : Prm.J n * WRowT.S6 n p ≤ 6188400 * Mo n p := le_trans l6 (Nat.mul_le_mul_left _ m3)
  have r7 : Prm.J n * WRowT.S7 n ≤ 5864400 * Mo n p := le_trans l7 (Nat.mul_le_mul_left _ m4)
  have r8 : Prm.J n * WRowT.S8 n ≤ 5864400 * Mo n p := le_trans l8 (Nat.mul_le_mul_left _ m5)
  have rA : costA n ≤ 1200 * Mo n p := le_trans cA (Nat.mul_le_mul_left _ m1)
  have rB : costB n ≤ 3700 * Mo n p := by
    have : costB n ≤ 3700 * k := by unfold costB; omega
    exact le_trans this (Nat.mul_le_mul_left _ m2)
  unfold Tot costC
  omega

theorem uC_le (Zi v : ℕ) (hv : 1 ≤ v) : uC (Zi + 8 * v + 50) ≤ 2 * 117 ^ 2 * v ^ 2 * cB Zi := by
  have h1 : 2 * (Zi + 8 * v + 50) + 1 ≤ (2 * Zi + 1) * (117 * v) := by nlinarith
  have h2 : cB (Zi + 8 * v + 50) ≤ 117 ^ 2 * v ^ 2 * cB Zi := by
    unfold cB
    calc 4 * (2 * (Zi + 8 * v + 50) + 1) ^ 2 ≤ 4 * ((2 * Zi + 1) * (117 * v)) ^ 2 := by gcongr
      _ = 117 ^ 2 * v ^ 2 * (4 * (2 * Zi + 1) ^ 2) := by ring
  have h3 : 6 * (Zi + 8 * v + 50) + 6 ≤ cB (Zi + 8 * v + 50) := by unfold cB; nlinarith
  have h4 : uC (Zi + 8 * v + 50) ≤ 2 * cB (Zi + 8 * v + 50) := by
    unfold uC
    generalize cB (Zi + 8 * v + 50) = C at h3 ⊢
    generalize 6 * (Zi + 8 * v + 50) = D at h3 ⊢
    omega
  calc uC (Zi + 8 * v + 50) ≤ 2 * cB (Zi + 8 * v + 50) := h4
    _ ≤ 2 * (117 ^ 2 * v ^ 2 * cB Zi) := Nat.mul_le_mul_left _ h2
    _ = 2 * 117 ^ 2 * v ^ 2 * cB Zi := by rw [← Nat.mul_assoc 2 (117 ^ 2 * v ^ 2), ← Nat.mul_assoc 2 (117 ^ 2)]

theorem Mo_le (n p : ℕ) : Mo n p * vA2 n p ^ 2 ≤ 4 * BdG n p := by
  have hv4 := _root_.LinearQuerySynthesis.IBC.D12.W12e.vA2_le n p
  have hk1 : 1 ≤ n + 1 := by omega
  have hb1 : 1 ≤ n + p + 1 := by omega
  have h1 : Mo n p * vA2 n p ^ 2 ≤ 4 * ((2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 2) := by
    show (2 ^ n) ^ 2 * (n + 1) ^ 7 * (n + p + 1) * vA2 n p * vA2 n p ^ 2 ≤ _
    have hk : (n + 1) ^ 7 ≤ (n + 1) ^ 12 := Nat.pow_le_pow_right hk1 (by norm_num)
    calc (2 ^ n) ^ 2 * (n + 1) ^ 7 * (n + p + 1) * vA2 n p * vA2 n p ^ 2
        ≤ (2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) * (4 * (n + p + 1)) * vA2 n p ^ 2 := by gcongr
      _ = 4 * ((2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 2) := by ring
  refine h1.trans (Nat.mul_le_mul_left _ ?_)
  unfold BdG; exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- **The time fits** `K · BdG · cB Zi` at `Z = Zi + 8v + 50`. -/
theorem time_fit (n p Zi : ℕ) :
    Tot n p * uC (Zi + 8 * vA2 n p + 50) ≤ 8 * 117 ^ 2 * 10 ^ 13 * BdG n p * cB Zi := by
  have hT := Tot_le n p
  have hU := uC_le Zi (vA2 n p) (_root_.LinearQuerySynthesis.IBC.W12f.v_pos n p)
  have hM := Mo_le n p
  calc Tot n p * uC (Zi + 8 * vA2 n p + 50) ≤ (10 ^ 13 * Mo n p) * (2 * 117 ^ 2 * vA2 n p ^ 2 * cB Zi) :=
        Nat.mul_le_mul hT hU
    _ = 2 * 117 ^ 2 * 10 ^ 13 * (Mo n p * vA2 n p ^ 2) * cB Zi := by ring
    _ ≤ 2 * 117 ^ 2 * 10 ^ 13 * (4 * BdG n p) * cB Zi := by gcongr
    _ = 8 * 117 ^ 2 * 10 ^ 13 * BdG n p * cB Zi := by ring

end W1y

end IBC

end LinearQuerySynthesis
