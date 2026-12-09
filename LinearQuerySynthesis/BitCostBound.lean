/-
Copyright (c) 2026. All rights reserved.
-/
import LinearQuerySynthesis.BitCost

/-!
# The cost of one oracle bit is `O(N⁴ poly(n + p))`

The counted path `Prm.pathC` costs at most `(i + 1) Λ` at level `i` (`pathC_cost`), and the counted
oracle bit at most `(J + 1) Λ + topB` (`oracleBitC_cost`), for explicit quantities `Λ`, `topB` in the
parameters of `Prm`: the row selection, the numerics of the column records and of the child (proved
in `Exec.RowCost`, `Exec.ChildCost`, `Exec.RecCost`) and the counted combinatorial glue (`levelGlue`,
`recWordB`, `termB`, `topB`; proved in `Exec.GlueBound`, `Exec.RowWordCount`, `Exec.ColWordBound`).
This file bounds the cost by `C N⁴ (n + p + 1)⁸`, `N = 2^n`, with an explicit constant `C`
(`oracleBitC_cost_le`), and more precisely by `C₁ N⁴ (n + p + 1)⁴ + C₂ N (n + p + 1)⁸`
(`oracleBitC_cost_split`), so `O(N⁴ (n + 1)⁴)` at fixed accuracy:

* every bit-size parameter (`J`, `L`, `D`, `λ`, `K_M`, `K₁`, `K₂`, the precisions, the sizes of
  `P` and `Q`, `E_max`) is at most `T = 2000 (n + p + 1)`, and the address width at most `T³`
  (`width_le`, from `oracle_synthesis_bit`);
* the numbers of the glue have two size bounds: the register numbers, the address and the numbers
  of register values at most `Zr = width + 1 + Zs ≤ 2T³` bits (`Zr_le_T`), every other number of
  the glue (the records, the decoder and the row words, the permutation, the codes, the fields of a
  register value) at most `Zs ≤ 1000 T²` bits (`Zs_le_T`, the largest of the explicit sizes
  `zsList`);
* every term of `Λ` is at most a constant times `Φ = N⁴ T³ + N T⁷` (`NT2_le`): `N⁴ T³` for the row
  selection, `N T⁷` for the column numerics, the child and the row words with the frequency decoder,
  and `N² T⁵ ≤ Φ` (`N2T5_le`) for the permutation and parts of the column numerics, so the path of at most `J + 1 ≤ 2T` levels costs
  `O(N⁴ T⁴ + N T⁸)`;
* the top costs `O(T⁶)` (`topB_le`): the conversion of the `O(T³)` address bits into the register
  number by divide and conquer (`Prm.addrNumC`), and the division into the tag and the register
  number.

The bounds are crude (constants are not optimized); the point is the form `N⁴ poly(n + p)`.
-/

namespace LinearQuerySynthesis

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

open Matrix Exec

/-! ### Sizes -/

namespace Exec

theorem size_le_self' (x : ℕ) : x.size ≤ x := Nat.size_le.2 Nat.lt_two_pow_self

theorem size_pow_le' (a L : ℕ) : (a ^ L).size ≤ L * a.size + 1 := by
  refine Nat.size_le.2 ?_
  have h1 : a ^ L ≤ (2 ^ a.size) ^ L := Nat.pow_le_pow_left (Nat.lt_size_self a).le L
  rw [← pow_mul] at h1
  calc a ^ L ≤ 2 ^ (a.size * L) := h1
    _ < 2 ^ (L * a.size + 1) := Nat.pow_lt_pow_right (by norm_num) (by rw [Nat.mul_comm]; omega)

theorem Zof_le' (M D : ℕ) : Zof M D ≤ 2 * (M.size + 2 * D.size) := by
  unfold Zof
  have := size_mul_le M D
  omega

/-! ### Polynomial bounds `X ≤ A N^a T^b` -/

/-- `X ≤ A N^a T^b`. -/
def PB (N T X A a b : ℕ) : Prop := X ≤ A * N ^ a * T ^ b

variable {N T : ℕ}

theorem PB.le {X Y A a b : ℕ} (h : PB N T X A a b) (hYX : Y ≤ X) : PB N T Y A a b := hYX.trans h

theorem PB.coef {X A B a b : ℕ} (h : PB N T X A a b) (hAB : A ≤ B) : PB N T X B a b :=
  h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hAB))

theorem PB.exp {X A a b a' b' : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) (h : PB N T X A a b) (ha : a ≤ a')
    (hb : b ≤ b') : PB N T X A a' b' := by
  refine h.trans ?_
  have h1 : N ^ a ≤ N ^ a' := Nat.pow_le_pow_right hN ha
  have h2 : T ^ b ≤ T ^ b' := Nat.pow_le_pow_right hT hb
  gcongr

theorem PB.add {X Y A B a b : ℕ} (h1 : PB N T X A a b) (h2 : PB N T Y B a b) :
    PB N T (X + Y) (A + B) a b := by
  unfold PB at *
  calc X + Y ≤ A * N ^ a * T ^ b + B * N ^ a * T ^ b := Nat.add_le_add h1 h2
    _ = (A + B) * N ^ a * T ^ b := by ring

theorem PB.mul {X Y A B a b c d : ℕ} (h1 : PB N T X A a b) (h2 : PB N T Y B c d) :
    PB N T (X * Y) (A * B) (a + c) (b + d) := by
  unfold PB at *
  calc X * Y ≤ (A * N ^ a * T ^ b) * (B * N ^ c * T ^ d) := Nat.mul_le_mul h1 h2
    _ = A * B * N ^ (a + c) * T ^ (b + d) := by ring

theorem PB.pow {X A a b : ℕ} (h : PB N T X A a b) (k : ℕ) :
    PB N T (X ^ k) (A ^ k) (a * k) (b * k) := by
  unfold PB at *
  calc X ^ k ≤ (A * N ^ a * T ^ b) ^ k := Nat.pow_le_pow_left h k
    _ = A ^ k * N ^ (a * k) * T ^ (b * k) := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]

theorem PB.const {X A : ℕ} (h : X ≤ A) : PB N T X A 0 0 := by unfold PB; simpa using h

theorem PB.var_T : PB N T T 1 0 1 := by unfold PB; simp

theorem PB.var_N : PB N T N 1 1 0 := by unfold PB; simp

theorem PB.of_T {X c : ℕ} (h : X ≤ c * T) : PB N T X c 0 1 := by unfold PB; simpa using h

/-- A linear bound `X ≤ c T + d` gives `X ≤ (c + d) T` for `T ≥ 1`. -/
theorem PB.of_affine {X c d : ℕ} (hT : 1 ≤ T) (h : X ≤ c * T + d) : PB N T X (c + d) 0 1 := by
  unfold PB
  simp only [pow_zero, mul_one, pow_one]
  nlinarith

end Exec

/-! ### The parameters are at most `T = 2000 (n + p + 1)` -/

namespace Prm

variable (n p : ℕ)

/-- The common bound of the bit-size parameters. -/
def Tb : ℕ := 2000 * (n + p + 1)

theorem Tb_pos : 1 ≤ Tb n p := by unfold Tb; omega

theorem Tb_ge : 2000 ≤ Tb n p := by unfold Tb; omega

theorem cJ_le : cJ n ≤ J n + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem L_le' : L n p ≤ 180 * n + p + 11 := by
  have h1 := cJ_le n; have h2 := J_le n
  unfold L; have := Nat.div_le_self (p + 10 + cJ n) 2; omega

theorem D_le' : D n p ≤ 180 * n + p + 95 := by
  have h1 := cJ_le n; have h2 := J_le n
  unfold D; omega

theorem lam_le' : lam n p ≤ n + p + 3 := by
  have h1 : lam n p ≤ ellN n p + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h2 : Nat.clog 2 (n + 1) ≤ n + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold ellN at h1; omega

theorem P_le_pow : P n p ≤ 2 ^ (n + L n p + 2) := by
  have hP : P n p ≤ 2 * (2 ^ n + L n p) := (Nat.find_spec (prime_exists n p)).2.1
  have hL : L n p ≤ 2 ^ L n p := Nat.lt_two_pow_self.le
  have h1 : 2 ^ n ≤ 2 ^ (n + L n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ L n p ≤ 2 ^ (n + L n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : 2 ^ (n + L n p + 2) = 4 * 2 ^ (n + L n p) := by rw [pow_add]; ring
  omega

theorem sizeP_le : (P n p).size ≤ n + L n p + 3 :=
  Nat.size_le.2 (lt_of_le_of_lt (P_le_pow n p) (Nat.pow_lt_pow_right (by norm_num) (by omega)))

theorem KM_le' : KM n p ≤ n + 2 * L n p + 3 := KM_le_pub rfl (ok n p).hL1

theorem K₁_le' : K₁ n p ≤ n + L n p + 3 := by
  refine Nat.clog_le_of_le_pow ?_
  have hL : L n p + 1 ≤ 2 ^ (L n p + 1) := Nat.lt_two_pow_self.le
  have hL' : L n p ≤ 2 ^ L n p := Nat.lt_two_pow_self.le
  have h1 : 2 * (L n p + 1) * 2 ^ n ≤ 2 * 2 ^ (L n p + 1) * 2 ^ n := by gcongr
  have e1 : 2 * 2 ^ (L n p + 1) * 2 ^ n = 2 ^ (n + L n p + 2) := by
    rw [show n + L n p + 2 = 1 + (L n p + 1) + n by ring, pow_add, pow_add]; ring
  have h2 : 2 ^ L n p ≤ 2 ^ (n + L n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : 2 ^ (n + L n p + 3) = 2 * 2 ^ (n + L n p + 2) := by rw [pow_succ]; ring
  omega

theorem sizeQ_le : (Q n p).size ≤ K₁ n p + 2 * D n p + 4 := by
  unfold Q; rw [size_two_pow]

theorem K₂_le' : K₂ n p ≤ 2 * (K₁ n p + 2 * D n p + 4) + D n p + 3 := by
  refine Nat.clog_le_of_le_pow ?_
  have hQ : Q n p + 1 ≤ 2 ^ (K₁ n p + 2 * D n p + 4) := by
    unfold Q
    have e : 2 ^ (K₁ n p + 2 * D n p + 4) = 2 * 2 ^ (K₁ n p + 2 * D n p + 3) := by
      rw [pow_succ]; ring
    have := Nat.one_le_two_pow (n := K₁ n p + 2 * D n p + 3)
    omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul hQ hQ) (le_refl (B n p))
  unfold B at h ⊢
  rw [← pow_add, ← pow_add] at h
  refine h.trans (le_of_eq ?_)
  congr 1; ring

theorem width_le : width n p ≤ Tb n p ^ 3 := by
  obtain ⟨-, -, -, -, -, hw, -⟩ := oracle_synthesis_bit n p
  have h1 : ellN n p ≤ n + p + 2 := by
    have : Nat.clog 2 (n + 1) ≤ n + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    unfold ellN; omega
  have h2 : Nat.clog 2 (ellN n p + 1) ≤ ellN n p + 1 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h3 : 464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) ≤
      464500 * ((n + p + 1) * (2 * (n + p + 1)) * (3 * (n + p + 1))) := by
    gcongr
    · omega
    · omega
    · omega
  unfold Tb
  have e : 464500 * ((n + p + 1) * (2 * (n + p + 1)) * (3 * (n + p + 1))) =
      2787000 * (n + p + 1) ^ 3 := by ring
  have e2 : (2000 * (n + p + 1)) ^ 3 = 8000000000 * (n + p + 1) ^ 3 := by ring
  omega

/-- **All bit-size parameters are at most `T`.** -/
theorem params_le :
    J n ≤ Tb n p ∧ L n p ≤ Tb n p ∧ D n p ≤ Tb n p ∧ lam n p ≤ Tb n p ∧ KM n p ≤ Tb n p ∧
    K₁ n p ≤ Tb n p ∧ K₂ n p ≤ Tb n p ∧ (P n p).size ≤ Tb n p ∧ (Q n p).size ≤ Tb n p ∧
    prec n p ≤ Tb n p ∧ bB n p ≤ Tb n p ∧ bZ n p ≤ Tb n p ∧ bR n p ≤ Tb n p ∧
    Dτ n p ≤ Tb n p ∧ Emax n p ≤ Tb n p ∧ n + 1 ≤ Tb n p := by
  have hJ := J_le n
  have hL := L_le' n p
  have hD := D_le' n p
  have hl := lam_le' n p
  have hKM := KM_le' n p
  have hK1 := K₁_le' n p
  have hK2 := K₂_le' n p
  have hsP := sizeP_le n p
  have hsQ := sizeQ_le n p
  unfold Tb
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · unfold prec; omega
  · unfold bB; omega
  · unfold bZ; omega
  · unfold bR; omega
  · unfold Dτ; omega
  · unfold Emax inExp Dτ; omega

end Prm


/-! ### Generic size and cost bounds in `T` -/

namespace Exec

variable {T : ℕ}

theorem pow_ge_T {k : ℕ} (hT : 1 ≤ T) (hk : 1 ≤ k) : T ≤ T ^ k :=
  calc T = T ^ 1 := (pow_one T).symm
    _ ≤ T ^ k := Nat.pow_le_pow_right hT hk

theorem cU_T {Z b A B k : ℕ} (hT : 1 ≤ T) (hk : 1 ≤ k) (hZ : Z ≤ A * T ^ k) (hb : b ≤ B * T) :
    cU Z b ≤ 16 * (6 * A + B + 8) ^ 2 * T ^ (2 * k) := by
  unfold cU
  have h1 := pow_ge_T hT hk
  have h2 : 1 ≤ T ^ k := Nat.one_le_pow _ _ (by omega)
  have h3 : 6 * Z + b + 8 ≤ (6 * A + B + 8) * T ^ k := by nlinarith
  calc 16 * (6 * Z + b + 8) ^ 2 ≤ 16 * ((6 * A + B + 8) * T ^ k) ^ 2 := by gcongr
    _ = 16 * (6 * A + B + 8) ^ 2 * T ^ (2 * k) := by ring

theorem cHA_T {b c : ℕ} (hT : 1 ≤ T) (hb : b ≤ c * T) : cHA b ≤ 112 * (11 * c + 22) ^ 3 * T ^ 3 := by
  unfold cHA
  have h : 11 * b + 22 ≤ (11 * c + 22) * T := by nlinarith
  calc 112 * (11 * b + 22) ^ 3 ≤ 112 * ((11 * c + 22) * T) ^ 3 := by gcongr
    _ = 112 * (11 * c + 22) ^ 3 * T ^ 3 := by ring

theorem cIdx_pow_T {b c : ℕ} (hT : 1 ≤ T) (hb : b ≤ c * T) : cIdx (2 ^ b) ≤ (2 * c + 4) * T := by
  unfold cIdx; rw [size_two_pow]; nlinarith

theorem size_T {x c k : ℕ} (hx : x.size ≤ c * T ^ k) : x.size ≤ c * T ^ k := hx

theorem size_mul_three {a b c : ℕ} : (a * b * c).size ≤ a.size + b.size + c.size := by
  have h1 := size_mul_le (a * b) c
  have h2 := size_mul_le a b
  omega

end Exec

namespace Prm

variable (n p : ℕ)

local notation "N" => (2 : ℕ) ^ n
local notation "T" => Tb n p

theorem sizeN : (2 ^ n).size ≤ T := by
  rw [size_two_pow]; exact (params_le n p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem rowB_le : rowB N (Emax n p) ≤ 2 ^ 35 * N ^ 4 * T ^ 3 := by
  have hp := params_le n p
  have hT := Tb_pos n p
  unfold rowB
  rw [Nat.clog_pow 2 n (by norm_num)]
  have h1 : n + 1 ≤ T := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h2 : n + Emax n p + 6 ≤ 8 * T := by have := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  calc 2 ^ 29 * (2 ^ n) ^ 4 * (n + 1) * (n + Emax n p + 6) ^ 2
      ≤ 2 ^ 29 * (2 ^ n) ^ 4 * T * (8 * T) ^ 2 := by gcongr
    _ = 2 ^ 35 * N ^ 4 * T ^ 3 := by ring

/-- The size of the crude path-row magnitude at the largest dimension. -/
theorem size_rowMag : (rowMag N (2 * N) (L n p)).size ≤ 9 * T ^ 2 := by
  have hp := params_le n p
  have hT := Tb_ge n p
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hs := sizeN n p
  unfold rowMag
  have h1 := size_mul_le 2 ((N * (2 * N) + 1) ^ L n p)
  have h2 := size_pow_le' (N * (2 * N) + 1) (L n p)
  have h3 : (N * (2 * N) + 1).size ≤ 4 + 2 * T := by
    have h4 : N * (2 * N) + 1 ≤ 4 * N * N := by nlinarith
    have h5 := Nat.size_le_size h4
    have h6 := size_mul_three (a := 4) (b := N) (c := N)
    have h7 : (4 : ℕ).size ≤ 4 := size_le_self' 4
    omega
  have h8 : (2 : ℕ).size ≤ 2 := size_le_self' 2
  have hL : L n p ≤ T := hp.2.1
  have h9 : L n p * (N * (2 * N) + 1).size ≤ T * (4 + 2 * T) := Nat.mul_le_mul hL h3
  have e : T * (4 + 2 * T) = 4 * T + 2 * T ^ 2 := by ring
  have h10 : T ≤ T ^ 2 := pow_ge_T (by omega) (by norm_num)
  omega

theorem size_colMo : (colMo N (L n p)).size ≤ 12 * T ^ 2 := by
  have hT := Tb_ge n p
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hs := sizeN n p
  have hr := size_rowMag n p
  have hr2 := rowMag_pos N (2 * N) (L n p)
  unfold colMo
  have h1 : N * rowMag N (2 * N) (L n p) * 2 + 2 ≤ 4 * N * rowMag N (2 * N) (L n p) := by nlinarith
  have h2 := Nat.size_le_size h1
  have h3 := size_mul_three (a := 4) (b := N) (c := rowMag N (2 * N) (L n p))
  have h4 : (4 : ℕ).size ≤ 4 := size_le_self' 4
  have h5 : T ≤ T ^ 2 := pow_ge_T (by omega) (by norm_num)
  omega


theorem Tpow_le {b b' : ℕ} (h : b ≤ b') : T ^ b ≤ T ^ b' := Nat.pow_le_pow_right (Tb_pos n p) h

/-- The two shapes of the per-level work: `N⁴ T³` (the row selection, the permutation) and `N T⁷`
(the column numerics, the records, the child). -/
def Φ : ℕ := N ^ 4 * T ^ 3 + N * T ^ 7

/-- `N² T⁵ ≤ N⁴ T³ + N T⁷`: by `N ≤ T²` or `T² ≤ N`. -/
theorem N2T5_le : N ^ 2 * T ^ 5 ≤ Φ n p := by
  have hT : 1 ≤ T := Tb_pos n p
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hΦ : Φ n p = N ^ 4 * T ^ 3 + N * T ^ 7 := rfl
  rw [hΦ]
  rcases le_total N (T ^ 2) with h | h
  · have h1 : N ^ 2 * T ^ 5 ≤ N * T ^ 7 := by
      calc N ^ 2 * T ^ 5 = N * (N * T ^ 5) := by ring
        _ ≤ N * (T ^ 2 * T ^ 5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
        _ = N * T ^ 7 := by ring
    exact h1.trans (Nat.le_add_left _ _)
  · have hN2 : N ≤ N ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hN
    have h1 : N ^ 2 * T ^ 5 ≤ N ^ 4 * T ^ 3 := by
      calc N ^ 2 * T ^ 5 = N ^ 2 * T ^ 2 * T ^ 3 := by ring
        _ ≤ N ^ 2 * N ^ 2 * T ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (h.trans hN2))
        _ = N ^ 4 * T ^ 3 := by ring
    exact h1.trans (Nat.le_add_right _ _)

/-- Every term of the per-level work is at most a multiple of `Φ`. -/
theorem NT2_le {a b : ℕ} (h : (a ≤ 1 ∧ b ≤ 7) ∨ (a = 2 ∧ b ≤ 5) ∨ (a ≤ 4 ∧ b ≤ 3)) (c : ℕ) :
    c * N ^ a * T ^ b ≤ c * Φ n p := by
  have hT : 1 ≤ T := Tb_pos n p
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hΦ : Φ n p = N ^ 4 * T ^ 3 + N * T ^ 7 := rfl
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have h1 : N ^ a ≤ N := by
      calc N ^ a ≤ N ^ 1 := Nat.pow_le_pow_right hN ha
        _ = N := pow_one N
    have h2 : T ^ b ≤ T ^ 7 := Nat.pow_le_pow_right hT hb
    rw [hΦ]
    exact (Nat.mul_le_mul h1 h2).trans (Nat.le_add_left _ _)
  · subst ha
    have h2 : T ^ b ≤ T ^ 5 := Nat.pow_le_pow_right hT hb
    exact (Nat.mul_le_mul_left _ h2).trans (N2T5_le n p)
  · have h1 : N ^ a ≤ N ^ 4 := Nat.pow_le_pow_right hN ha
    have h2 : T ^ b ≤ T ^ 3 := Nat.pow_le_pow_right hT hb
    rw [hΦ]
    exact (Nat.mul_le_mul h1 h2).trans (Nat.le_add_right _ _)

theorem cPow_le {b : ℕ} (hb : b ≤ 20 * T) : cPow b (KM n p) ≤ (3 * 16 * 1528 ^ 2 + 6) * T ^ 3 := by
  have hp := params_le n p
  have hT := Tb_ge n p
  unfold cPow
  have hz : Zof 3 (2 ^ (3 * b)) ≤ 250 * T ^ 1 := by
    have := Zof_le' 3 (2 ^ (3 * b))
    rw [size_two_pow] at this
    have h3 : (3 : ℕ).size ≤ 3 := size_le_self' 3
    rw [pow_one]; omega
  have hu := cU_T (by omega) (le_refl 1) hz (show b ≤ 20 * T from hb)
  have hu' : cU (Zof 3 (2 ^ (3 * b))) b ≤ 16 * 1528 ^ 2 * T ^ 2 :=
    hu.trans (le_of_eq (by norm_num))
  have hi := cIdx_pow_T (by omega) (show KM n p ≤ 1 * T by have := hp.2.2.2.2.1; omega)
  have hi' : cIdx (2 ^ KM n p) ≤ 6 * T := hi.trans (le_of_eq (by ring))
  have hK : KM n p ≤ T := hp.2.2.2.2.1
  have h2 : T ≤ T ^ 2 := pow_ge_T (by omega) (by norm_num)
  calc KM n p * (3 * cU (Zof 3 (2 ^ (3 * b))) b + cIdx (2 ^ KM n p))
      ≤ T * (3 * (16 * 1528 ^ 2 * T ^ 2) + 6 * T ^ 2) := Nat.mul_le_mul hK (by omega)
    _ = (3 * 16 * 1528 ^ 2 + 6) * T ^ 3 := by ring

theorem cGrid_le : cGrid (L n p) (KM n p) (P n p) N ≤ 1152 * T ^ 7 := by
  have hp := params_le n p
  have hT := Tb_ge n p
  have hs := sizeN n p
  unfold cGrid
  have h1 : L n p + 1 ≤ 2 * T := by have := hp.2.1; omega
  have h2 : (L n p + 1) * Nat.size N ≤ 2 * T * T := Nat.mul_le_mul h1 hs
  have h3 : (L n p + 1) * Nat.size N + (P n p).size + KM n p + 2 ≤ 3 * T ^ 2 := by
    have := hp.2.2.2.2.2.2.2.1; have := hp.2.2.2.2.1
    have e : 2 * T * T = 2 * T ^ 2 := by ring
    have h4 : T ≤ T ^ 2 := pow_ge_T (by omega) (by norm_num)
    have h5 : 2000 * T ≤ T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right T hT
    omega
  calc 16 * (L n p + 1) ^ 3 * ((L n p + 1) * Nat.size N + (P n p).size + KM n p + 2) ^ 2
      ≤ 16 * (2 * T) ^ 3 * (3 * T ^ 2) ^ 2 := by gcongr
    _ = 1152 * T ^ 7 := by ring

/-- The constant of the column numerics. -/
def cColNum : ℕ :=
  112 * 35937 + (3 * 16 * 1528 ^ 2 + 6) + 1152 + 2 * 16 * 74 ^ 2 + 6 * 16 * 153 ^ 2

set_option maxHeartbeats 1000000 in
theorem colNumB_le : colNumB N N (bR n p) (bZ n p) (KM n p) (P n p) (L n p) (Emax n p) ≤
    cColNum * Φ n p := by
  have hp := params_le n p
  have hT := Tb_ge n p
  have hT1 : 1 ≤ T := by omega
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hs := sizeN n p
  unfold colNumB
  -- the phase table
  have ha : KM n p * cHA (bZ n p) ≤ 112 * 35937 * N ^ 0 * T ^ 4 := by
    have h1 := cHA_T hT1 (show bZ n p ≤ 1 * T by have := hp.2.2.2.2.2.2.2.2.2.2.2.1; omega)
    have h2 : KM n p ≤ T := hp.2.2.2.2.1
    calc KM n p * cHA (bZ n p) ≤ T * (112 * (11 * 1 + 22) ^ 3 * T ^ 3) := Nat.mul_le_mul h2 h1
      _ = 112 * 35937 * N ^ 0 * T ^ 4 := by ring
  have hb : N * (cPow (bZ n p) (KM n p) + cGrid (L n p) (KM n p) (P n p) N) ≤
      ((3 * 16 * 1528 ^ 2 + 6) + 1152) * N ^ 1 * T ^ 7 := by
    have h1 := cPow_le n p (b := bZ n p) (by have := hp.2.2.2.2.2.2.2.2.2.2.2.1; omega)
    have h2 := cGrid_le n p
    have h3 : T ^ 3 ≤ T ^ 7 := Tpow_le n p (by norm_num)
    calc N * (cPow (bZ n p) (KM n p) + cGrid (L n p) (KM n p) (P n p) N)
        ≤ N * ((3 * 16 * 1528 ^ 2 + 6) * T ^ 7 + 1152 * T ^ 7) := by gcongr; omega
      _ = ((3 * 16 * 1528 ^ 2 + 6) + 1152) * N ^ 1 * T ^ 7 := by ring
  -- the product `D Z̃`
  have hc : 2 * N * N * N * cU (Zof (2 * (N + 1)) (2 ^ Emax n p * 2 ^ bZ n p)) 0 ≤
      2 * 16 * 74 ^ 2 * N ^ 3 * T ^ 2 := by
    have hz : Zof (2 * (N + 1)) (2 ^ Emax n p * 2 ^ bZ n p) ≤ 11 * T ^ 1 := by
      have h1 := Zof_le' (2 * (N + 1)) (2 ^ Emax n p * 2 ^ bZ n p)
      have h1' : (2 ^ Emax n p * 2 ^ bZ n p).size = Emax n p + bZ n p + 1 := by
        rw [← pow_add, size_two_pow]
      have h2 : 2 * (N + 1) ≤ 4 * N := by omega
      have h3 := Nat.size_le_size h2
      have h4 := size_mul_le 4 N
      have h5 : (4 : ℕ).size ≤ 4 := size_le_self' 4
      have := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have := hp.2.2.2.2.2.2.2.2.2.2.2.1
      rw [pow_one]; omega
    have hu := cU_T hT1 (le_refl 1) hz (show 0 ≤ 0 * T by omega)
    calc 2 * N * N * N * cU (Zof (2 * (N + 1)) (2 ^ Emax n p * 2 ^ bZ n p)) 0
        ≤ 2 * N * N * N * (16 * (6 * 11 + 0 + 8) ^ 2 * T ^ (2 * 1)) := by gcongr
      _ = 2 * 16 * 74 ^ 2 * N ^ 3 * T ^ 2 := by ring
  -- the path rows and outputs
  have hd : L n p * ((2 * N * N + N + 2 * N * N + N) *
      cU (colZ N (bR n p) (2 ^ bZ n p) (2 ^ Emax n p * 2 ^ bZ n p) (2 ^ Emax n p) (2 * N) 2 (L n p))
        (bR n p)) ≤ 6 * 16 * 153 ^ 2 * N ^ 2 * T ^ 5 := by
    have hz : colZ N (bR n p) (2 ^ bZ n p) (2 ^ Emax n p * 2 ^ bZ n p) (2 ^ Emax n p) (2 * N) 2
        (L n p) ≤ 24 * T ^ 2 := by
      unfold colZ
      have h1 := Zof_le' (rowMag N (2 * N) (L n p) * ((N + 1) * (2 * N + 2) + 1))
        (2 ^ bZ n p * 2 ^ bR n p * (2 ^ Emax n p * 2 ^ bZ n p) * 2 ^ Emax n p)
      have e : (2 ^ bZ n p * 2 ^ bR n p * (2 ^ Emax n p * 2 ^ bZ n p) * 2 ^ Emax n p).size =
          2 * bZ n p + bR n p + 2 * Emax n p + 1 := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, size_two_pow]; ring_nf
      have h2 := size_mul_le (rowMag N (2 * N) (L n p)) ((N + 1) * (2 * N + 2) + 1)
      have h3 := size_rowMag n p
      have h4 : (N + 1) * (2 * N + 2) + 1 ≤ 9 * N * N := by nlinarith
      have h5 := Nat.size_le_size h4
      have h6 := size_mul_three (a := 9) (b := N) (c := N)
      have h7 : (9 : ℕ).size ≤ 9 := size_le_self' 9
      have h8 : T ≤ T ^ 2 := pow_ge_T hT1 (by norm_num)
      have h9 : 2000 * T ≤ T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right T hT
      have := hp.2.2.2.2.2.2.2.2.2.2.2.1
      have := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
      have := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      omega
    have hu := cU_T hT1 (show 1 ≤ 2 by norm_num) hz
      (show bR n p ≤ 1 * T by have := hp.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
    have hcnt : 2 * N * N + N + 2 * N * N + N ≤ 6 * N ^ 2 := by nlinarith
    have hL : L n p ≤ T := hp.2.1
    calc L n p * ((2 * N * N + N + 2 * N * N + N) *
          cU (colZ N (bR n p) (2 ^ bZ n p) (2 ^ Emax n p * 2 ^ bZ n p) (2 ^ Emax n p) (2 * N) 2
            (L n p)) (bR n p))
        ≤ T * (6 * N ^ 2 * (16 * (6 * 24 + 1 + 8) ^ 2 * T ^ (2 * 2))) := by gcongr
      _ = 6 * 16 * 153 ^ 2 * N ^ 2 * T ^ 5 := by ring
  have h1 := NT2_le n p (a := 0) (b := 4) (by decide) (112 * 35937)
  have h2 := NT2_le n p (a := 1) (b := 7) (by decide)
    ((3 * 16 * 1528 ^ 2 + 6) + 1152)
  have h3 := NT2_le n p (a := 3) (b := 2) (by decide) (2 * 16 * 74 ^ 2)
  have h4 := NT2_le n p (a := 2) (b := 5) (by decide) (6 * 16 * 153 ^ 2)
  have e : cColNum * Φ n p = 112 * 35937 * Φ n p +
      ((3 * 16 * 1528 ^ 2 + 6) + 1152) * Φ n p + 2 * 16 * 74 ^ 2 * Φ n p +
      6 * 16 * 153 ^ 2 * Φ n p := by unfold cColNum; ring
  rw [e]
  omega


/-- The constant of a phase-residue search with `Z₀ ≤ A T²`. -/
def cAng (A : ℕ) : ℕ := 96 * (6 * A + 8) ^ 2 + 224 * 35937 + 32 * (6 * A + 8) ^ 2 + 8 + 40

theorem angCost_le {D M A : ℕ}
    (hZ : Zof (M * 2 ^ bB n p) (D * 2 ^ (prec n p * bB n p)) ≤ A * T ^ 2) :
    angCost (prec n p) (bB n p) D M ≤ cAng A * T ^ 5 := by
  have hp := params_le n p
  have hT := Tb_ge n p
  have hT1 : 1 ≤ T := by omega
  have hb : bB n p ≤ T := hp.2.2.2.2.2.2.2.2.2.2.1
  have hpr : prec n p ≤ T := hp.2.2.2.2.2.2.2.2.2.1
  unfold angCost cBis
  set Z0 := Zof (M * 2 ^ bB n p) (D * 2 ^ (prec n p * bB n p)) with hZ0
  have hu := cU_T hT1 (show 1 ≤ 2 by norm_num) hZ (show 0 ≤ 0 * T by omega)
  have hu' : cU Z0 0 ≤ 16 * (6 * A + 8) ^ 2 * T ^ 4 := hu.trans (le_of_eq (by ring_nf))
  have hh := cHA_T hT1 (show prec n p ≤ 1 * T by omega)
  have hh' : cHA (prec n p) ≤ 112 * 35937 * T ^ 3 := hh.trans (le_of_eq (by norm_num))
  have hi1 := cIdx_pow_T hT1 (show bB n p + 1 ≤ 2 * T by omega)
  have hi2 := cIdx_pow_T hT1 (show bB n p + 3 ≤ 2 * T by omega)
  have h34 : T ^ 3 * T = T ^ 4 := by ring
  have hcb : (bB n p + 1) * cHA (prec n p) ≤ 224 * 35937 * T ^ 4 := by
    calc (bB n p + 1) * cHA (prec n p) ≤ (2 * T) * (112 * 35937 * T ^ 3) :=
          Nat.mul_le_mul (by omega) hh'
      _ = 224 * 35937 * T ^ 4 := by ring
  have hT14 : T ≤ T ^ 4 := pow_ge_T hT1 (by norm_num)
  have hbis : (bB n p + 1) * cHA (prec n p) + 2 * cU Z0 0 + cIdx (2 ^ (bB n p + 1)) ≤
      (224 * 35937 + 32 * (6 * A + 8) ^ 2 + 8) * T ^ 4 := by
    have e : (224 * 35937 + 32 * (6 * A + 8) ^ 2 + 8) * T ^ 4 =
        224 * 35937 * T ^ 4 + 2 * (16 * (6 * A + 8) ^ 2 * T ^ 4) + 8 * T ^ 4 := by ring
    rw [e]
    have : (2 * 2 + 4) * T ≤ 8 * T ^ 4 := by omega
    omega
  have hmul : bB n p * ((bB n p + 1) * cHA (prec n p) + 2 * cU Z0 0 + cIdx (2 ^ (bB n p + 1))) ≤
      (224 * 35937 + 32 * (6 * A + 8) ^ 2 + 8) * T ^ 5 := by
    calc bB n p * ((bB n p + 1) * cHA (prec n p) + 2 * cU Z0 0 + cIdx (2 ^ (bB n p + 1)))
        ≤ T * ((224 * 35937 + 32 * (6 * A + 8) ^ 2 + 8) * T ^ 4) := Nat.mul_le_mul hb hbis
      _ = (224 * 35937 + 32 * (6 * A + 8) ^ 2 + 8) * T ^ 5 := by ring
  have h45 : T ^ 4 ≤ T ^ 5 := Tpow_le n p (by norm_num)
  have h15 : T ≤ T ^ 5 := pow_ge_T hT1 (by norm_num)
  have e : cAng A * T ^ 5 = 6 * (16 * (6 * A + 8) ^ 2 * T ^ 5) +
      (224 * 35937 + 32 * (6 * A + 8) ^ 2 + 8) * T ^ 5 + 40 * T ^ 5 := by unfold cAng; ring
  rw [e]
  have h6 : 6 * cU Z0 0 ≤ 6 * (16 * (6 * A + 8) ^ 2 * T ^ 5) := by
    have : 16 * (6 * A + 8) ^ 2 * T ^ 4 ≤ 16 * (6 * A + 8) ^ 2 * T ^ 5 := by gcongr
    omega
  have h5 : 5 * cIdx (2 ^ (bB n p + 3)) ≤ 40 * T ^ 5 := by omega
  omega

/-- The constant of the child matrices. -/
def cChild : ℕ := 112 * 132 ^ 3 + ((3 * 16 * 1528 ^ 2 + 6) + 1152) + 4 * 14 * 8 * 16 * 532 ^ 2

set_option maxHeartbeats 1000000 in
theorem childCost_le : childCost N N (KM n p) (L n p) (P n p) (Dτ n p + 5 * J n) (Emax n p) ≤
    cChild * Φ n p := by
  have hp := params_le n p
  have hT := Tb_ge n p
  have hT1 : 1 ≤ T := by omega
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hs := sizeN n p
  have ht : Dτ n p + 5 * J n ≤ 6 * T := by
    have := hp.1; have := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hpb : phaseBits N (KM n p) (Dτ n p + 5 * J n) ≤ 10 * T := by
    unfold phaseBits; rw [Nat.clog_pow 2 n (by norm_num)]
    have := hp.2.2.2.2.1; have := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega
  have hNN : N + N = 2 ^ (n + 1) := by rw [pow_succ]; ring
  have hsb : stepBits N N (Dτ n p + 5 * J n) ≤ 8 * T := by
    unfold stepBits; rw [hNN, Nat.clog_pow 2 (n + 1) (by norm_num)]
    have := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega
  unfold childCost
  have ha : KM n p * cHA (phaseBits N (KM n p) (Dτ n p + 5 * J n)) ≤ 112 * 132 ^ 3 * N ^ 0 * T ^ 4 := by
    have h1 := cHA_T hT1 hpb
    calc KM n p * cHA (phaseBits N (KM n p) (Dτ n p + 5 * J n))
        ≤ T * (112 * (11 * 10 + 22) ^ 3 * T ^ 3) := Nat.mul_le_mul hp.2.2.2.2.1 h1
      _ = 112 * 132 ^ 3 * N ^ 0 * T ^ 4 := by ring
  have hb : N * (cPow (phaseBits N (KM n p) (Dτ n p + 5 * J n)) (KM n p) +
      cGrid (L n p) (KM n p) (P n p) N) ≤ ((3 * 16 * 1528 ^ 2 + 6) + 1152) * N ^ 1 * T ^ 7 := by
    have h1 := cPow_le n p (b := phaseBits N (KM n p) (Dτ n p + 5 * J n)) (by omega)
    have h2 := cGrid_le n p
    have h3 : T ^ 3 ≤ T ^ 7 := Tpow_le n p (by norm_num)
    calc N * (cPow (phaseBits N (KM n p) (Dτ n p + 5 * J n)) (KM n p) +
          cGrid (L n p) (KM n p) (P n p) N)
        ≤ N * ((3 * 16 * 1528 ^ 2 + 6) * T ^ 7 + 1152 * T ^ 7) := by gcongr; omega
      _ = ((3 * 16 * 1528 ^ 2 + 6) + 1152) * N ^ 1 * T ^ 7 := by ring
  have hc : 4 * (stepIters (Dτ n p + 5 * J n) + 2) * (N + N) ^ 3 *
      cU (Zof (16 * (N + N) ^ 2) (2 ^ Emax n p * 2 ^ phaseBits N (KM n p) (Dτ n p + 5 * J n) *
        2 ^ stepBits N N (Dτ n p + 5 * J n))) (stepBits N N (Dτ n p + 5 * J n)) ≤
      4 * 14 * 8 * 16 * 532 ^ 2 * N ^ 3 * T ^ 3 := by
    have hi : stepIters (Dτ n p + 5 * J n) + 2 ≤ 14 * T := by unfold stepIters; omega
    have hz : Zof (16 * (N + N) ^ 2) (2 ^ Emax n p * 2 ^ phaseBits N (KM n p) (Dτ n p + 5 * J n) *
        2 ^ stepBits N N (Dτ n p + 5 * J n)) ≤ 86 * T ^ 1 := by
      have h1 := Zof_le' (16 * (N + N) ^ 2) (2 ^ Emax n p * 2 ^ phaseBits N (KM n p) (Dτ n p + 5 * J n) *
        2 ^ stepBits N N (Dτ n p + 5 * J n))
      have h2 : (2 ^ Emax n p * 2 ^ phaseBits N (KM n p) (Dτ n p + 5 * J n) *
          2 ^ stepBits N N (Dτ n p + 5 * J n)).size =
          Emax n p + phaseBits N (KM n p) (Dτ n p + 5 * J n) + stepBits N N (Dτ n p + 5 * J n) + 1 := by
        rw [← pow_add, ← pow_add, size_two_pow]
      have h3 := size_mul_le 16 ((N + N) ^ 2)
      have h4 : (16 : ℕ).size ≤ 16 := size_le_self' 16
      have h5 : ((N + N) ^ 2).size ≤ (N + N).size + (N + N).size := by
        rw [sq]; exact size_mul_le _ _
      have h6 : (N + N).size ≤ T + 1 := by have := size_add_le N N; omega
      have := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [pow_one]; omega
    have hu := cU_T hT1 (le_refl 1) hz hsb
    calc 4 * (stepIters (Dτ n p + 5 * J n) + 2) * (N + N) ^ 3 *
          cU (Zof (16 * (N + N) ^ 2) (2 ^ Emax n p * 2 ^ phaseBits N (KM n p) (Dτ n p + 5 * J n) *
            2 ^ stepBits N N (Dτ n p + 5 * J n))) (stepBits N N (Dτ n p + 5 * J n))
        ≤ 4 * (14 * T) * (N + N) ^ 3 * (16 * (6 * 86 + 8 + 8) ^ 2 * T ^ (2 * 1)) := by gcongr
      _ = 4 * 14 * 8 * 16 * 532 ^ 2 * N ^ 3 * T ^ 3 := by ring
  have h1 := NT2_le n p (a := 0) (b := 4) (by decide) (112 * 132 ^ 3)
  have h2 := NT2_le n p (a := 1) (b := 7) (by decide)
    ((3 * 16 * 1528 ^ 2 + 6) + 1152)
  have h3 := NT2_le n p (a := 3) (b := 3) (by decide) (4 * 14 * 8 * 16 * 532 ^ 2)
  have e : cChild * Φ n p = 112 * 132 ^ 3 * Φ n p +
      ((3 * 16 * 1528 ^ 2 + 6) + 1152) * Φ n p + 4 * 14 * 8 * 16 * 532 ^ 2 * Φ n p := by
    unfold cChild; ring
  rw [e]
  omega

/-! ### The sizes of the counted glue -/

theorem T3_ge : 2000 * T ^ 2 ≤ T ^ 3 := by
  have hT := Tb_ge n p
  calc 2000 * T ^ 2 ≤ T * T ^ 2 := Nat.mul_le_mul_right _ hT
    _ = T ^ 3 := by ring

theorem T_le_T2 : T ≤ T ^ 2 := pow_ge_T (Tb_pos n p) (by norm_num)

theorem Qpos : 0 < Q n p := by unfold Q; positivity

/-- The numbers of register values of the levels are positive. -/
theorem cRB_pos (i : ℕ) : 0 < cRB (M n p) (L n p) (K₁ n p) (K₂ n p) (Q n p) (d₀ n) (s n) i := by
  have hQ := Qpos n p
  induction i with
  | zero =>
    have hd : 0 < d₀ n := (ok n p).hd0
    exact CEnum.card_pos_of (α := TReg (d₀ n) (L n p) (K₁ n p) (K₂ n p) (Q n p))
      (Sum.inl ⟨0, hd⟩, (((⟨0, hd⟩, false), false), ((0, (0, 0)), ⟨0, hQ⟩)))
  | succ i ih =>
    have hk : 0 < dimR (d₀ n) (s n) i := dimR_pos (s n) (ok n p).hd0 i
    exact Nat.mul_pos (CEnum.card_pos_of (α := EncReg (M n p) (L n p) (s n (i + 1))
      (Fin (dimR (d₀ n) (s n) i)) (WcT (K₁ n p) (K₂ n p) (Q n p)) (Scr (K₁ n p) (K₂ n p) (Q n p)))
      (Sum.inl (Sum.inl ⟨0, hk⟩), (((0, (0, ⟨0, hk⟩)), (false, ((0, (0, 0)), ⟨0, hQ⟩))),
        (((0, (0, 0)), ⟨0, hQ⟩), false)))) ih

theorem cE_le (i : ℕ) : Enum.card (EncReg (M n p) (L n p) (s n (i + 1)) (Fin (dimR (d₀ n) (s n) i))
    (WcT (K₁ n p) (K₂ n p) (Q n p)) (Scr (K₁ n p) (K₂ n p) (Q n p))) ≤
    cRB (M n p) (L n p) (K₁ n p) (K₂ n p) (Q n p) (d₀ n) (s n) (i + 1) :=
  Nat.le_mul_of_pos_right _ (cRB_pos n p i)

theorem cRB_mono {i j : ℕ} (h : i ≤ j) :
    cRB (M n p) (L n p) (K₁ n p) (K₂ n p) (Q n p) (d₀ n) (s n) i ≤
      cRB (M n p) (L n p) (K₁ n p) (K₂ n p) (Q n p) (d₀ n) (s n) j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine ih.trans ?_
    have hp := cRB_pos n p (j + 1)
    have hE : 0 < Enum.card (EncReg (M n p) (L n p) (s n (j + 1)) (Fin (dimR (d₀ n) (s n) j))
        (WcT (K₁ n p) (K₂ n p) (Q n p)) (Scr (K₁ n p) (K₂ n p) (Q n p))) := by
      rcases Nat.eq_zero_or_pos (Enum.card (EncReg (M n p) (L n p) (s n (j + 1))
        (Fin (dimR (d₀ n) (s n) j)) (WcT (K₁ n p) (K₂ n p) (Q n p))
        (Scr (K₁ n p) (K₂ n p) (Q n p)))) with h0 | h0
      · exfalso; simp only [cRB, h0, Nat.zero_mul, lt_irrefl] at hp
      · exact h0
    exact Nat.le_mul_of_pos_left _ hE

theorem cRTop_lt : cRTop n p < 2 ^ width n p := by
  have h1 := Nat.le_pow_clog (show 1 < 2 by norm_num)
    (((J n + 1) * 8 + 1) * (2 ^ n * cRTop n p))
  have hc : 0 < cRTop n p := cRB_pos n p (J n)
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 2 * cRTop n p ≤ ((J n + 1) * 8 + 1) * (2 ^ n * cRTop n p) := by
    have : 2 * cRTop n p ≤ ((J n + 1) * 8 + 1) * cRTop n p := Nat.mul_le_mul_right _ (by omega)
    exact this.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))
  have h3 : 2 ^ addrW (J n) (2 ^ n) (cRTop n p) ≤ 2 ^ width n p :=
    Nat.pow_le_pow_right (by norm_num) (by unfold width; omega)
  unfold addrW at h3
  omega

theorem colMo_mono {a b L : ℕ} (h : a ≤ b) : colMo a L ≤ colMo b L := by
  unfold colMo
  have := rowMag_mono2 h (show 2 * a ≤ 2 * b by omega) L
  gcongr

theorem size_D4 (b : ℕ) : (4 * (2 ^ b * 2 ^ b)).size = 2 * b + 3 := by
  rw [show 4 * (2 ^ b * 2 ^ b) = 2 ^ (2 * b + 2) by ring, size_two_pow]

theorem L1_le_T : L n p + 1 ≤ T := by have := L_le' n p; unfold Tb; omega

theorem size_L1 : (L n p + 1).size ≤ T :=
  (Nat.size_le.2 ((L1_le_T n p).trans_lt Nat.lt_two_pow_self)).trans le_rfl

theorem J1_le_T : J n + 1 ≤ T := by have := J_le n; unfold Tb; omega

/-- The largest number of a list. -/
def maxL : List ℕ → ℕ
  | [] => 0
  | x :: l => max x (maxL l)

theorem le_maxL : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ maxL l
  | [], _, h => by simp at h
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_maxL h).trans (le_max_right _ _)

theorem maxL_le : ∀ {l : List ℕ} {c : ℕ}, (∀ x ∈ l, x ≤ c) → maxL l ≤ c
  | [], _, _ => Nat.zero_le _
  | y :: _, _, h => max_le (h y (List.mem_cons_self ..))
      (maxL_le fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem card_prod' {α β : Type*} [Enum α] [Enum β] :
    Enum.card (α × β) = Enum.card α * Enum.card β := rfl
theorem card_sum' {α β : Type*} [Enum α] [Enum β] :
    Enum.card (α ⊕ β) = Enum.card α + Enum.card β := rfl
theorem card_pi' {α : Type*} [Enum α] (m : ℕ) : Enum.card (Fin m → α) = Enum.card α ^ m := rfl
theorem card_zmod' (m : ℕ) [NeZero m] : Enum.card (ZMod m) = m := rfl
theorem card_bool' : Enum.card Bool = 2 := rfl
theorem card_fin' (m : ℕ) : Enum.card (Fin m) = m := rfl

/-- The number of values of a scratch register. -/
def cScr : ℕ := 2 ^ K₁ n p * (2 ^ K₂ n p * 2 ^ K₁ n p) * Q n p

theorem card_EncReg (s' k : ℕ) : Enum.card (EncReg (M n p) (L n p) s' (Fin k)
    (WcT (K₁ n p) (K₂ n p) (Q n p)) (Scr (K₁ n p) (K₂ n p) (Q n p))) =
    (k + s' + L n p) * (M n p * M n p ^ L n p * ((L n p + 1) * k) * (2 * cScr n p) *
      (cScr n p * 2)) := by
  simp only [card_prod', card_sum', card_pi', card_zmod', card_bool', card_fin', cScr]

theorem card_TReg : Enum.card (TReg (d₀ n) (L n p) (K₁ n p) (K₂ n p) (Q n p)) =
    (d₀ n + L n p) * (d₀ n * 2 * 2 * cScr n p) := by
  simp only [card_prod', card_sum', card_pi', card_zmod', card_bool', card_fin', cScr]

/-- The number of values of the stage registers at the largest dimension. -/
def cEN : ℕ :=
  (N + N + L n p) * (M n p * M n p ^ L n p * ((L n p + 1) * N) * (2 * cScr n p) * (cScr n p * 2))

theorem card_EncReg_le {s' k : ℕ} (hs : s' ≤ N) (hk : k ≤ N) :
    Enum.card (EncReg (M n p) (L n p) s' (Fin k) (WcT (K₁ n p) (K₂ n p) (Q n p))
      (Scr (K₁ n p) (K₂ n p) (Q n p))) ≤ cEN n p := by
  rw [card_EncReg]
  unfold cEN
  gcongr

/-! The sizes at the largest dimension. -/

def zcA : ℕ := Zof (colMo N (L n p) ^ 2 + L n p + 4) (4 * (2 ^ bR n p * 2 ^ bR n p))
def zcB : ℕ := Zof ((Q n p + 1) * (4 * ((L n p + 1) * N) * (L n p * colMo N (L n p) ^ 2 + 1)))
  (4 * (2 ^ bR n p * 2 ^ bR n p))
def zcC : ℕ := (((L n p + 1) * N + 1) * (Q n p * (4 * ((L n p + 1) * N) *
  (L n p * colMo N (L n p) ^ 2 + 1))) + Q n p + B n p + (L n p + 1) * N + 3).size
def zcD : ℕ := ((L n p + 1) * N + 1).size
def zcE : ℕ := ((Q n p + 1) * ((Q n p + 1) * B n p)).size
def zcF : ℕ := ((L n p + 1) * N * 2).size
def zrA : ℕ := Zof ((Q n p + 1) * ((N + L n p) * 1 + 1)) (Nat.factorial (L n p + 1))
def zrB : ℕ := ((N + L n p) * (Q n p * ((N + L n p) * 1 + 1)) + Q n p + B n p + (N + L n p) +
  2).size
def zrC : ℕ := (N + L n p).size
def ztA : ℕ := Zof (2 ^ 2 + 4) (4 * (2 ^ Emax n p * 2 ^ Emax n p))
def ztB : ℕ := Zof ((Q n p + 1) * (2 * d₀ n * 2 ^ 2 + 2)) (4 * (2 ^ Emax n p * 2 ^ Emax n p))
def ztC : ℕ := ((d₀ n + 1) * (Q n p * (2 * d₀ n * 2 ^ 2 + 2)) + Q n p + B n p + d₀ n + 3).size

/-- The uniform bound of the numbers of the decoder and of the row words. -/
def X0r : ℕ := (N + 1) ^ (L n p + 1) + P n p * P n p + P n p + M n p + (L n p + 1) + N + N

/-- The sizes of the numbers of the glue other than the register numbers. -/
def zsList : List ℕ :=
  [zcA n p, zcB n p, zcC n p, zcD n p, zcE n p, zcF n p, zrA n p, zrB n p, zrC n p, (X0r n p).size,
    ztA n p, ztB n p, ztC n p, (d₀ n + 1).size, (d₀ n * 2).size, (cEN n p).size,
    (Enum.card (TReg (d₀ n) (L n p) (K₁ n p) (K₂ n p) (Q n p))).size, ((J n + 1) * 8).size,
    (J n + 1).size, (L n p + 1).size, (L n p).size + 1, (2 ^ n).size, K₁ n p + 1, 4]

/-- **The size bound of the glue**: every number of the glue other than the register numbers has
at most `Zs` bits (the records, the decoder, the permutation, the codes, the decoding of a
register value into its fields). -/
def Zs : ℕ := maxL (zsList n p)

/-- **The size bound of the register numbers**: the register numbers, the address and the numbers
of register values have at most `width` bits. -/
def Zr : ℕ := width n p + 1 + Zs n p

theorem le_Zs {x : ℕ} (h : x ∈ zsList n p) : x ≤ Zs n p := le_maxL h

theorem Zs_le_Zr : Zs n p ≤ Zr n p := by unfold Zr; omega

theorem two_le_Zs : 2 ≤ Zs n p := (show 2 ≤ 4 by norm_num).trans (le_Zs n p (by simp [zsList]))
theorem four_le_Zs : 4 ≤ Zs n p := le_Zs n p (by simp [zsList])
theorem K1_le_Zs : K₁ n p + 1 ≤ Zs n p := le_Zs n p (by simp [zsList])
theorem sizeL_le_Zs : (L n p).size + 1 ≤ Zs n p := le_Zs n p (by simp [zsList])
theorem sizeL1_le_Zs : (L n p + 1).size ≤ Zs n p := le_Zs n p (by simp [zsList])
theorem sizeN_le_Zs : (2 ^ n).size ≤ Zs n p := le_Zs n p (by simp [zsList])
theorem sizeJ_le_Zs : (J n + 1).size ≤ Zs n p := le_Zs n p (by simp [zsList])
theorem size8J_le_Zs : ((J n + 1) * 8).size ≤ Zs n p := le_Zs n p (by simp [zsList])
theorem sizeTReg_le_Zs : (Enum.card (TReg (d₀ n) (L n p) (K₁ n p) (K₂ n p) (Q n p))).size ≤
    Zs n p := le_Zs n p (by simp [zsList])
theorem sizecEN_le_Zs : (cEN n p).size ≤ Zs n p := le_Zs n p (by simp [zsList])
theorem size_X0r : (X0r n p).size ≤ Zs n p := le_Zs n p (by simp [zsList])

theorem size_lt_width {x : ℕ} (h : x < 2 ^ width n p) : x.size ≤ Zr n p := by
  have h1 := Nat.size_le.2 h
  unfold Zr; omega

theorem size_le_N {x : ℕ} (h : x ≤ N) : x.size ≤ Zs n p :=
  (Nat.size_le_size h).trans (sizeN_le_Zs n p)

theorem size_le_J1 {x : ℕ} (h : x ≤ J n + 1) : x.size ≤ Zs n p :=
  (Nat.size_le_size h).trans (sizeJ_le_Zs n p)

/-- The sizes of the column words at a stage with `k, s' ≤ N`. -/
theorem colZ_facts {k s' : ℕ} (hk : k ≤ N) (hs : s' ≤ N) :
    Zof (colMo s' (L n p) ^ 2 + L n p + 4) (4 * (2 ^ bR n p * 2 ^ bR n p)) ≤ Zs n p ∧
    Zof ((Q n p + 1) * (2 * Enum.card (Fin (L n p + 1) × Fin k) *
      (L n p * colMo s' (L n p) ^ 2 + 1) + 2)) (4 * (2 ^ bR n p * 2 ^ bR n p)) ≤ Zs n p ∧
    ((Enum.card (Fin (L n p + 1) × Fin k) + 1) * (Q n p * (2 * Enum.card (Fin (L n p + 1) × Fin k) *
      (L n p * colMo s' (L n p) ^ 2 + 1) + 2)) + Q n p + B n p +
        Enum.card (Fin (L n p + 1) × Fin k) + 3).size ≤ Zs n p ∧
    (Enum.card ((Fin (L n p + 1) × Fin k) ⊕ Unit)).size ≤ Zs n p ∧
    (Enum.card (RecT (Q n p) (B n p))).size ≤ Zs n p ∧
    (Enum.card (TgC (L n p) (Fin k))).size ≤ Zs n p := by
  rw [show Enum.card (Fin (L n p + 1) × Fin k) = (L n p + 1) * k from rfl,
    show Enum.card ((Fin (L n p + 1) × Fin k) ⊕ Unit) = (L n p + 1) * k + 1 from rfl,
    show Enum.card (RecT (Q n p) (B n p)) = (Q n p + 1) * ((Q n p + 1) * B n p) from rfl,
    show Enum.card (TgC (L n p) (Fin k)) = (L n p + 1) * k * 2 from rfl]
  have hmo : colMo s' (L n p) ≤ colMo N (L n p) := colMo_mono hs
  have hcN' : (L n p + 1) * k ≤ (L n p + 1) * N := Nat.mul_le_mul_left _ hk
  have hm1 : L n p * colMo s' (L n p) ^ 2 + 1 ≤ L n p * colMo N (L n p) ^ 2 + 1 := by gcongr
  have hab : (L n p + 1) * k * (L n p * colMo s' (L n p) ^ 2 + 1) ≤
      (L n p + 1) * N * (L n p * colMo N (L n p) ^ 2 + 1) := Nat.mul_le_mul hcN' hm1
  have hab1 : 1 ≤ (L n p + 1) * N * (L n p * colMo N (L n p) ^ 2 + 1) :=
    Nat.one_le_iff_ne_zero.2 (by positivity)
  have hX : 2 * ((L n p + 1) * k) * (L n p * colMo s' (L n p) ^ 2 + 1) + 2 ≤
      4 * ((L n p + 1) * N) * (L n p * colMo N (L n p) ^ 2 + 1) := by
    rw [Nat.mul_assoc 2, Nat.mul_assoc 4]; omega
  refine ⟨?_, ?_, ?_, ?_, le_Zs n p (by simp [zsList, zcE]), ?_⟩
  · exact (Zof_mono (show colMo s' (L n p) ^ 2 + L n p + 4 ≤ colMo N (L n p) ^ 2 + L n p + 4 by
      gcongr) le_rfl).trans (le_Zs n p (by simp [zsList, zcA]))
  · exact (Zof_mono (Nat.mul_le_mul_left _ hX) le_rfl).trans (le_Zs n p (by simp [zsList, zcB]))
  · have hY : ((L n p + 1) * k + 1) * (Q n p * (2 * ((L n p + 1) * k) *
        (L n p * colMo s' (L n p) ^ 2 + 1) + 2)) ≤ ((L n p + 1) * N + 1) *
          (Q n p * (4 * ((L n p + 1) * N) * (L n p * colMo N (L n p) ^ 2 + 1))) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hX)
    exact (Nat.size_le_size (show _ ≤ ((L n p + 1) * N + 1) *
      (Q n p * (4 * ((L n p + 1) * N) * (L n p * colMo N (L n p) ^ 2 + 1))) + Q n p +
        B n p + (L n p + 1) * N + 3 by omega)).trans (le_Zs n p (by simp [zsList, zcC]))
  · exact (Nat.size_le_size (show (L n p + 1) * k + 1 ≤ (L n p + 1) * N + 1 by omega)).trans
      (le_Zs n p (by simp [zsList, zcD]))
  · exact (Nat.size_le_size (show (L n p + 1) * k * 2 ≤ (L n p + 1) * N * 2 by omega)).trans
      (le_Zs n p (by simp [zsList, zcF]))

theorem le_X0r : ∀ {s' k : ℕ}, s' ≤ N → k ≤ N →
    (s' + 1) ^ (L n p + 1) ≤ X0r n p ∧ P n p * P n p ≤ X0r n p ∧ P n p ≤ X0r n p ∧
      M n p ≤ X0r n p ∧ L n p + 1 ≤ X0r n p ∧ s' ≤ X0r n p ∧ k ≤ X0r n p := by
  intro s' k hs hk
  have : (s' + 1) ^ (L n p + 1) ≤ (N + 1) ^ (L n p + 1) := Nat.pow_le_pow_left (by omega) _
  unfold X0r
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The sizes of the row words at a stage with `k + s' ≤ N`. -/
theorem rowZ_facts {k s' : ℕ} (hks : k + s' ≤ N) :
    Zof ((Q n p + 1) * (Enum.card (TgR (L n p) s' (Fin k)) * 1 + 1))
      (Nat.factorial (L n p + 1)) ≤ Zs n p ∧
    (Enum.card (TgR (L n p) s' (Fin k)) * (Q n p * (Enum.card (TgR (L n p) s' (Fin k)) * 1 + 1)) +
      Q n p + B n p + Enum.card (TgR (L n p) s' (Fin k)) + 2).size ≤ Zs n p ∧
    (Enum.card (TgR (L n p) s' (Fin k))).size ≤ Zs n p := by
  rw [show Enum.card (TgR (L n p) s' (Fin k)) = k + s' + L n p from rfl]
  have hc : k + s' + L n p ≤ N + L n p := by omega
  refine ⟨?_, ?_, (Nat.size_le_size hc).trans (le_Zs n p (by simp [zsList, zrC]))⟩
  · exact (Zof_mono (Nat.mul_le_mul_left _
      (show (k + s' + L n p) * 1 + 1 ≤ (N + L n p) * 1 + 1 by omega)) le_rfl).trans
      (le_Zs n p (by simp [zsList, zrA]))
  · have h1 := Nat.mul_le_mul hc (Nat.mul_le_mul_left (Q n p)
      (show (k + s' + L n p) * 1 + 1 ≤ (N + L n p) * 1 + 1 by omega))
    exact (Nat.size_le_size (show _ ≤ (N + L n p) * (Q n p * ((N + L n p) * 1 + 1)) + Q n p +
      B n p + (N + L n p) + 2 by omega)).trans (le_Zs n p (by simp [zsList, zrB]))

theorem D4_mono {E E' : ℕ} (h : E ≤ E') : 4 * (2 ^ E * 2 ^ E) ≤ 4 * (2 ^ E' * 2 ^ E') := by
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  gcongr

/-- The sizes of the terminal words. -/
theorem termZ_facts {d E : ℕ} (hd : d ≤ d₀ n) (hE : E ≤ Emax n p) :
    Zof (2 ^ 2 + 4) (4 * (2 ^ E * 2 ^ E)) ≤ Zs n p ∧
    Zof ((Q n p + 1) * (2 * Enum.card (Fin d) * 2 ^ 2 + 2)) (4 * (2 ^ E * 2 ^ E)) ≤ Zs n p ∧
    ((Enum.card (Fin d) + 1) * (Q n p * (2 * Enum.card (Fin d) * 2 ^ 2 + 2)) + Q n p + B n p +
      Enum.card (Fin d) + 3).size ≤ Zs n p ∧
    (Enum.card (Fin d ⊕ Unit)).size ≤ Zs n p ∧ (Enum.card (Fin d × Bool)).size ≤ Zs n p := by
  rw [show Enum.card (Fin d) = d from rfl, show Enum.card (Fin d ⊕ Unit) = d + 1 from rfl,
    show Enum.card (Fin d × Bool) = d * 2 from rfl]
  have hD := D4_mono hE
  have h8 : 2 * d * 2 ^ 2 + 2 ≤ 2 * d₀ n * 2 ^ 2 + 2 := by omega
  refine ⟨(Zof_mono le_rfl hD).trans (le_Zs n p (by simp [zsList, ztA])),
    (Zof_mono (Nat.mul_le_mul_left _ h8) hD).trans (le_Zs n p (by simp [zsList, ztB])), ?_,
    (Nat.size_le_size (show d + 1 ≤ d₀ n + 1 by omega)).trans (le_Zs n p (by simp [zsList])),
    (Nat.size_le_size (show d * 2 ≤ d₀ n * 2 by omega)).trans (le_Zs n p (by simp [zsList]))⟩
  have h1 : (d + 1) * (Q n p * (2 * d * 2 ^ 2 + 2)) ≤ (d₀ n + 1) * (Q n p * (2 * d₀ n * 2 ^ 2 + 2)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ h8)
  exact (Nat.size_le_size (show _ ≤ (d₀ n + 1) * (Q n p * (2 * d₀ n * 2 ^ 2 + 2)) + Q n p + B n p +
    d₀ n + 3 by omega)).trans (le_Zs n p (by simp [zsList, ztC]))

theorem angCost_mono_D {prec b D D' M : ℕ} (hD : D ≤ D') :
    angCost prec b D M ≤ angCost prec b D' M := by
  unfold angCost cBis
  have h1 : Zof (M * 2 ^ b) (D * 2 ^ (prec * b)) ≤ Zof (M * 2 ^ b) (D' * 2 ^ (prec * b)) :=
    Zof_mono le_rfl (Nat.mul_le_mul_right _ hD)
  have h2 := cU_mono2 (b := 0) (b' := 0) h1 le_rfl
  gcongr

theorem rowWordOps_mono {L s s' Pz nX nX' dX dR K₁ K₂ : ℕ} (hs : s ≤ s') (hn : nX ≤ nX') :
    rowWordOps L s Pz nX dX dR K₁ K₂ ≤ rowWordOps L s' Pz nX' dX dR K₁ K₂ := by
  unfold rowWordOps decOps roundOps
  gcongr

/-- The bound of the record word of one level. -/
def recWordB : ℕ :=
  (1 + colWordOps ((L n p + 1) * N) 4 4 5 (K₁ n p) (K₂ n p) +
    rowWordOps (L n p) N (P n p).size (N + L n p) 4 4 (K₁ n p) (K₂ n p) +
    (4 + 2 * K₁ n p + K₂ n p)) * uN (Zs n p) +
    angCost (prec n p) (bB n p) (2 ^ bR n p) (colMo N (L n p))

theorem colWordC_bound {k s' : ℕ} [NeZero k] (hk : k ≤ N) (hs : s' ≤ N)
    {Vq : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') QC} {E : ℕ}
    (hV : ∀ x y, Bd (2 ^ E) (17 / 16) (Vq x y)) (x : (Fin k ⊕ Fin s') ⊕ Fin (L n p))
    (z : Grid (2 ^ KM n p) (L n p)) (t' : Fin (Q n p)) (lb : Fin (K₁ n p) → ZMod 2) :
    (colWord₁C (Q n p) (prec n p) (bB n p) (bR n p) (bZ n p) (KM n p) (P n p) (K₁ n p) (K₂ n p)
        (B n p) Vq x z (codeColC (L := L n p) (K₁ := K₁ n p) (0 : Fin k)) (lgC 0) t').cost ≤
      colWordOps ((L n p + 1) * N) 4 4 5 (K₁ n p) (K₂ n p) * uN (Zs n p) +
        angCost (prec n p) (bB n p) (2 ^ bR n p) (colMo N (L n p)) ∧
    (colWord₂C (Q n p) (prec n p) (bB n p) (bR n p) (bZ n p) (KM n p) (P n p) (K₁ n p) (K₂ n p)
        (B n p) Vq x z (decColC (L := L n p) (K₁ := K₁ n p) (0 : Fin k)) lb).cost ≤
      colWordOps ((L n p + 1) * N) 4 4 5 (K₁ n p) (K₂ n p) * uN (Zs n p) +
        angCost (prec n p) (bB n p) (2 ^ bR n p) (colMo N (L n p)) := by
  obtain ⟨hbZ9', hbZK'⟩ := phase_bits (a := lam n p) (n := n) (K := KM n p) (D := D n p)
  have hbZ9 : 9 ≤ bZ n p := hbZ9'
  have hbZK : (4 : ℝ) ^ KM n p * (30 * (1 / 2) ^ bZ n p) ≤ 1 / 8 := hbZK'
  have hprec : 7 ≤ prec n p := by unfold prec; omega
  have hBb : B n p = 2 ^ bB n p := by unfold B bB; rfl
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := colZ_facts n p hk hs
  have r2 := K1_le_Zs n p
  have h2 := two_le_Zs n p
  have hLs := sizeL1_le_Zs n p
  have hkz := size_le_N n p hk
  have hcN' : (L n p + 1) * k ≤ (L n p + 1) * N := Nat.mul_le_mul_left _ hk
  have hang : angCost (prec n p) (bB n p) (2 ^ bR n p) (colMo s' (L n p)) ≤
      angCost (prec n p) (bB n p) (2 ^ bR n p) (colMo N (L n p)) := angCost_mono (colMo_mono hs)
  have hco : colWordOps ((L n p + 1) * k) 4 4 5 (K₁ n p) (K₂ n p) ≤
      colWordOps ((L n p + 1) * N) 4 4 5 (K₁ n p) (K₂ n p) := by unfold colWordOps; omega
  have hm := Nat.mul_le_mul_right (uN (Zs n p)) hco
  have hce : Enum.card (Fin (L n p + 1) × Fin k) = (L n p + 1) * k := rfl
  constructor
  · have := colWord₁C_cost_le (L := L n p) (Q := Q n p) (P := P n p) (K₁ := K₁ n p)
      (K₂ := K₂ n p) (bZ := bZ n p) hBb hbZ9 hbZK hprec hV x z t' c1 hLs hkz h2 c2 c3 c4 c5 c6
    rw [dsteps_colLab, dsteps_RecT, dsteps_TgC, hce] at this
    omega
  · have := colWord₂C_cost_le (L := L n p) (Q := Q n p) (P := P n p) (K₁ := K₁ n p)
      (K₂ := K₂ n p) (bZ := bZ n p) hBb hbZ9 hbZK hprec hV x z lb c1 hLs hkz h2 r2 c2 c3 c4 c5 c6
    rw [dsteps_colLab, dsteps_RecT, dsteps_TgC, hce] at this
    omega

theorem rowWordC_bound {k s' : ℕ} [NeZero k] (hk : k ≤ N) (hs : s' ≤ N) (hks : k + s' ≤ N)
    (tr : Grid (M n p) (L n p) × (Fin (L n p + 1) × Fin k)) (off : Fin (Q n p))
    (lb : Fin (K₁ n p) → ZMod 2) :
    (rowWord₁C (s := s') (P n p) (K₁ n p) (K₂ n p) (Q n p) (B n p) (0 : Fin k) tr off).cost ≤
      rowWordOps (L n p) N (P n p).size (N + L n p) 4 4 (K₁ n p) (K₂ n p) * uN (Zs n p) ∧
    (rowWord₂C (s := s') (P n p) (K₁ n p) (K₂ n p) (Q n p) (B n p) (0 : Fin k) tr lb).cost ≤
      rowWordOps (L n p) N (P n p).size (N + L n p) 4 4 (K₁ n p) (K₂ n p) * uN (Zs n p) := by
  obtain ⟨-, -, -, -, c5, -⟩ := colZ_facts n p hk hs
  have r1 := sizeL_le_Zs n p
  have r2 := K1_le_Zs n p
  obtain ⟨r3, r4, r5⟩ := rowZ_facts n p hks
  obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := le_X0r n p hs hk
  have hX0 := size_X0r n p
  have h2 := two_le_Zs n p
  have hro := rowWordOps_mono (L := L n p) (Pz := (P n p).size) (dX := 4) (dR := 4)
    (K₁ := K₁ n p) (K₂ := K₂ n p) hs (show k + s' + L n p ≤ N + L n p by omega)
  constructor
  · have := rowWord₁C_cost_le (P n p) (K₁ n p) (K₂ n p) (Q n p) (B n p) (0 : Fin k) tr off
      hX0 x1 x2 x3 x4 x5 x6 x7 h2 r1 r3 r4 r5 c5
    rw [dsteps_TgR, dsteps_RecT] at this
    exact this.trans (Nat.mul_le_mul_right _ hro)
  · have := rowWord₂C_cost_le (P n p) (K₁ n p) (K₂ n p) (Q n p) (B n p) (0 : Fin k) tr lb
      hX0 x1 x2 x3 x4 x5 x6 x7 h2 r1 r2 r3 r4 r5 c5
    rw [dsteps_TgR, dsteps_RecT] at this
    exact this.trans (Nat.mul_le_mul_right _ hro)

theorem permWordC_bound {k s' : ℕ} (hks : k + s' ≤ N) (π : Equiv.Perm (Fin k ⊕ Fin s'))
    (inv : Bool) (x : TgR (L n p) s' (Fin k)) :
    (permWordC (L := L n p) (K₁ n p) (K₂ n p) π inv x).cost ≤
      (4 + 2 * K₁ n p + K₂ n p) * uN (Zs n p) := by
  obtain ⟨-, -, r5⟩ := rowZ_facts n p hks
  have := permWordC_cost_le (L := L n p) (K₁ n p) (K₂ n p) π inv x r5 (two_le_Zs n p)
  rwa [dsteps_TgR] at this

/-- **The cost of the record word of one level**, for a supplied matrix whose permuted entries
have denominators `2^E` and moduli at most `17/16`. -/
theorem recWordC_cost_le {k s' : ℕ} [NeZero k] (hk : k ≤ N) (hs : s' ≤ N) (hks : k + s' ≤ N)
    (W : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') QC) (π : Equiv.Perm (Fin k ⊕ Fin s')) {E : ℕ}
    (hb : ∀ x y, Bd (2 ^ E) (17 / 16) (permRowsQ π W x y)) (t : Fin (J n + 1) × Fin 8)
    (y : EncReg (M n p) (L n p) s' (Fin k) (WcT (K₁ n p) (K₂ n p) (Q n p))
      (Scr (K₁ n p) (K₂ n p) (Q n p))) :
    (recWordC n p W π t y).cost ≤ recWordB n p := by
  have hbH : ∀ x y, Bd (2 ^ E) (17 / 16) ((permRowsQ π W)ᴴ x y) := fun x y => (hb y x).star
  have h8 : (8 : ℕ).size ≤ 4 := Nat.size_le.2 (by norm_num)
  have h4Z := four_le_Zs n p
  have ht : cN t.2 8 ≤ uN (Zs n p) := cN_le_uN (by
      have := Nat.size_le_size (show (t.2 : ℕ) ≤ 8 by omega)
      omega) (by omega)
  obtain ⟨a1, a2⟩ := colWordC_bound n p hk hs hb y.1 y.2.1.1.1 y.2.1.2.2.2 y.2.1.2.2.1.1
  obtain ⟨b1, b2⟩ := colWordC_bound n p hk hs hbH y.1 y.2.1.1.1 y.2.1.2.2.2 y.2.1.2.2.1.1
  obtain ⟨d1, d2⟩ := rowWordC_bound n p (s' := s') hk hs hks y.2.1.1 y.2.2.1.2 y.2.2.1.1.1
  have p1 := permWordC_bound n p hks π false y.1
  have p2 := permWordC_bound n p hks π true y.1
  have e : recWordB n p = uN (Zs n p) + colWordOps ((L n p + 1) * N) 4 4 5 (K₁ n p) (K₂ n p) *
      uN (Zs n p) + rowWordOps (L n p) N (P n p).size (N + L n p) 4 4 (K₁ n p) (K₂ n p) *
      uN (Zs n p) + (4 + 2 * K₁ n p + K₂ n p) * uN (Zs n p) +
      angCost (prec n p) (bB n p) (2 ^ bR n p) (colMo N (L n p)) := by
    unfold recWordB; ring
  unfold recWordC
  dsimp only
  rw [Cnt.cost_mk, e]
  split_ifs <;> omega

/-- The register, permutation and tag work of one stage level: the permutation, the decoding of
the encoder registers and the two tag tests on numbers of `Zs` bits, and the division, the
comparison and the remainder of the register number on numbers of `Zr` bits. -/
def levelGlue : ℕ :=
  (3 * N ^ 2 + 2 * N + 1 + (2 * L n p + 8 * K₁ n p + 4 * K₂ n p + 34) + 2) * uN (Zs n p) +
    3 * uN (Zr n p)

/-- The work of the terminal level: the decoding of the terminal register and the tags on numbers
of `Zs` bits, the comparison of the register number (`Zr` bits), and the terminal word. -/
def termB : ℕ :=
  ((4 * K₁ n p + 2 * K₂ n p + 18) + 4 + termWordOps (d₀ n) 2 4 3 (K₁ n p) (K₂ n p)) *
    uN (Zs n p) + uN (Zr n p) + angCost (prec n p) (bB n p) (2 ^ Emax n p) 2

/-- **The uniform bound of one level of the path**: the row selection, the register, permutation
and tag work, the column numerics and the record word, the child matrix, and the terminal level,
all at the largest dimension `2^n`, the largest den exponent `Emax` and the largest child accuracy
`Dτ + 5J`. -/
def Λ : ℕ :=
  rowB N (Emax n p) + levelGlue n p +
    colNumB N N (bR n p) (bZ n p) (KM n p) (P n p) (L n p) (Emax n p) + recWordB n p +
    childCost N N (KM n p) (L n p) (P n p) (Dτ n p + 5 * J n) (Emax n p) + termB n p

/-- **The cost of the counted path**: for every level `i ≤ J`, a supplied matrix within
`τ₀ 17^{-i}` of a unitary with denominators `2^E`, `E ≤ Emax`, every tag and every register number
`v < 2^width`, the path costs at most `(i + 1) Λ`. -/
theorem pathC_cost : ∀ i ≤ J n,
    ∀ U : Matrix (Fin (dimR (d₀ n) (s n) i)) (Fin (dimR (d₀ n) (s n) i)) ℂ,
      U ∈ unitaryGroup (Fin (dimR (d₀ n) (s n) i)) ℂ →
    ∀ Uq : Matrix (Fin (dimR (d₀ n) (s n) i)) (Fin (dimR (d₀ n) (s n) i)) QC,
      ‖cm Uq - U‖ ≤ τ₀ n p * (1 / 17) ^ i →
    ∀ E ≤ Emax n p, (∀ a b, DenC (2 ^ E) (Uq a b)) →
    ∀ t v, v < 2 ^ width n p → (pathC n p i Uq t v).cost ≤ (i + 1) * Λ n p := by
  have hok := ok n p
  have h2 := two_le_Zs n p
  have hJs := sizeJ_le_Zs n p
  have hZr := Zs_le_Zr n p
  have htag : ∀ t : Fin (J n + 1) × Fin 8, tagCost n t ≤ 2 * uN (Zs n p) := fun t => by
    unfold tagCost
    have h8 : (8 : ℕ).size ≤ 4 := Nat.size_le.2 (by norm_num)
    have h4Z := four_le_Zs n p
    have c1 : cN t.1 (J n + 1) ≤ uN (Zs n p) :=
      cN_le_uN (size_le_J1 n p (show (t.1 : ℕ) ≤ J n + 1 by omega)) hJs
    have c2 : cN t.2 8 ≤ uN (Zs n p) :=
      cN_le_uN ((Nat.size_le_size (show (t.2 : ℕ) ≤ 8 by omega)).trans (by omega)) (by omega)
    omega
  intro i
  induction i with
  | zero =>
    intro _ U hU Uq hUe E hE hV t v hv
    have : NeZero (dimR (d₀ n) (s n) 0) := ⟨by have := dimR_pos (s n) hok.hd0 0; omega⟩
    have hτ1 : τ₀ n p * (1 / 17 : ℝ) ^ 0 ≤ 1 / 16 := by simpa using hok.hτ1
    have hU2 : ∀ a b, Bd (2 ^ E) 2 (Uq a b) := fun a b => by
      refine ⟨hV a b, (norm_apply_le_norm (cm Uq) a b).trans ?_⟩
      have h1 := norm_sub_norm_le (cm Uq) U
      have h3 := norm_le_one_of_mem_unitaryGroup hU
      linarith
    have hprec : 7 ≤ prec n p := by unfold prec; omega
    have hBb : B n p = 2 ^ bB n p := by unfold B bB; rfl
    obtain ⟨z1, z2, z3, z4, z5⟩ := termZ_facts n p (d := dimR (d₀ n) (s n) 0) le_rfl hE
    have hcR := (colZ_facts n p (k := 0) (s' := 0) (Nat.zero_le _) (Nat.zero_le _)).2.2.2.2.1
    have hK1 := K1_le_Zs n p
    have hcTs := sizeTReg_le_Zs n p
    have c1 : cN v (Enum.card (TReg (d₀ n) (L n p) (K₁ n p) (K₂ n p) (Q n p))) ≤ uN (Zr n p) :=
      cN_le_uN (size_lt_width n p hv) (hcTs.trans hZr)
    have hang : angCost (prec n p) (bB n p) (2 ^ E) 2 ≤ angCost (prec n p) (bB n p) (2 ^ Emax n p) 2 :=
      angCost_mono_D (Nat.pow_le_pow_right (by norm_num) hE)
    have e : termB n p = (4 * K₁ n p + 2 * K₂ n p + 18) * uN (Zs n p) +
        2 * (2 * uN (Zs n p)) + termWordOps (d₀ n) 2 4 3 (K₁ n p) (K₂ n p) * uN (Zs n p) +
        uN (Zr n p) + angCost (prec n p) (bB n p) (2 ^ Emax n p) 2 := by unfold termB; ring
    rw [pathC]
    dsimp only
    split_ifs with h
    · rw [Cnt.cost_mk]
      have c2 := dcost_le_uN (TReg (d₀ n) (L n p) (K₁ n p) (K₂ n p) (Q n p)) h hcTs
      rw [dsteps_TReg] at c2
      have c3 := htag t
      have c4 := termWordC_cost_le (L := L n p) (K₁ n p) (K₂ n p) (Q n p) (B n p) (prec n p)
        (bB n p) E hBb hprec hU2 ((0 : Fin (J n + 1)), (0 : Fin 8))
        ((0 : Fin (J n + 1)), (1 : Fin 8)) t (Enum.equiv.symm ⟨v, h⟩) z1 h2 hK1 z2 z3 z4 hcR z5
      rw [dsteps_termLab, dsteps_RecT, dsteps_termCode] at c4
      have hdd : termWordOps (dimR (d₀ n) (s n) 0) 2 4 3 (K₁ n p) (K₂ n p) * uN (Zs n p) =
          termWordOps (d₀ n) 2 4 3 (K₁ n p) (K₂ n p) * uN (Zs n p) := rfl
      unfold Λ
      omega
    · rw [Cnt.cost_mk]
      unfold Λ
      omega
  | succ i ih =>
    intro hi U hU Uq hUe E hE hV t v hv
    have : NeZero (dimR (d₀ n) (s n) i) := ⟨by have := dimR_pos (s n) hok.hd0 i; omega⟩
    obtain ⟨h256, hsdef⟩ := hok.hstep i (by omega)
    simp only [dimR] at h256 hsdef
    have hτ0 : 0 ≤ τ₀ n p := hok.hτ₀
    have hp1 : ((1 : ℝ) / 17) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hτle : τ₀ n p * (1 / 17 : ℝ) ^ (i + 1) ≤ τ₀ n p := mul_le_of_le_one_right hτ0 hp1
    have hτ1 : τ₀ n p * (1 / 17 : ℝ) ^ (i + 1) ≤ 1 / 16 := hτle.trans hok.hτ1
    have hUr : U.submatrix finSumFinEquiv finSumFinEquiv ∈
        unitaryGroup (Fin (dimR (d₀ n) (s n) i) ⊕ Fin (s n (i + 1))) ℂ :=
      WCirc.submatrix_equiv_mem_unitaryGroup hU _
    have hUre : ‖cm (Uq.submatrix finSumFinEquiv finSumFinEquiv) -
        U.submatrix finSumFinEquiv finSumFinEquiv‖ ≤ τ₀ n p * (1 / 17 : ℝ) ^ (i + 1) :=
      (norm_submatrix_le (cm Uq - U) finSumFinEquiv.injective finSumFinEquiv.injective).trans hUe
    have hVW : ∀ a b, DenC (2 ^ E) ((Uq.submatrix finSumFinEquiv finSumFinEquiv :
        Matrix (Fin (dimR (d₀ n) (s n) i) ⊕ Fin (s n (i + 1)))
          (Fin (dimR (d₀ n) (s n) i) ⊕ Fin (s n (i + 1))) QC) a b) := fun a b => hV _ _
    have hdN : dimR (d₀ n) (s n) i + s n (i + 1) ≤ 2 ^ n := by
      have := hok.hDmax (i + 1) hi; simpa only [dimR] using this
    have hrow := execRowsC_cost (Uq.submatrix finSumFinEquiv finSumFinEquiv) (dfltRow n p i) h256
      hsdef (norm_le_one_of_mem_unitaryGroup hUr) hUre hτ1 hVW
    have hrowB : 2 ^ 29 * (dimR (d₀ n) (s n) i + s n (i + 1)) ^ 4 *
        (Nat.clog 2 (dimR (d₀ n) (s n) i + s n (i + 1)) + 1) *
        (Nat.clog 2 (dimR (d₀ n) (s n) i + s n (i + 1)) + E + 6) ^ 2 ≤ rowB (2 ^ n) (Emax n p) :=
      rowB_mono hdN hE
    have hkN : dimR (d₀ n) (s n) i ≤ 2 ^ n := by omega
    have hsN : s n (i + 1) ≤ 2 ^ n := by omega
    -- the glue of the level
    have hcR : cRB (M n p) (L n p) (K₁ n p) (K₂ n p) (Q n p) (d₀ n) (s n) i < 2 ^ width n p :=
      (cRB_mono n p (show i ≤ J n by omega)).trans_lt (cRTop_lt n p)
    have hcE : Enum.card (EncReg (M n p) (L n p) (s n (i + 1)) (Fin (dimR (d₀ n) (s n) i))
        (WcT (K₁ n p) (K₂ n p) (Q n p)) (Scr (K₁ n p) (K₂ n p) (Q n p))) < 2 ^ width n p :=
      ((cE_le n p i).trans (cRB_mono n p hi)).trans_lt (cRTop_lt n p)
    have hvs := size_lt_width n p hv
    have hcEs : (Enum.card (EncReg (M n p) (L n p) (s n (i + 1)) (Fin (dimR (d₀ n) (s n) i))
        (WcT (K₁ n p) (K₂ n p) (Q n p)) (Scr (K₁ n p) (K₂ n p) (Q n p)))).size ≤ Zs n p :=
      (Nat.size_le_size (card_EncReg_le n p hsN hkN)).trans (sizecEN_le_Zs n p)
    have c1 : cN v (cRB (M n p) (L n p) (K₁ n p) (K₂ n p) (Q n p) (d₀ n) (s n) i) ≤ uN (Zr n p) :=
      cN_le_uN hvs (size_lt_width n p hcR)
    have c2 : cN (v / cRB (M n p) (L n p) (K₁ n p) (K₂ n p) (Q n p) (d₀ n) (s n) i)
        (Enum.card (EncReg (M n p) (L n p) (s n (i + 1)) (Fin (dimR (d₀ n) (s n) i))
          (WcT (K₁ n p) (K₂ n p) (Q n p)) (Scr (K₁ n p) (K₂ n p) (Q n p)))) ≤ uN (Zr n p) :=
      cN_le_uN ((Nat.size_le_size (Nat.div_le_self _ _)).trans hvs) (hcEs.trans hZr)
    have c3 : cN (i + 1) (J n + 1) ≤ uN (Zs n p) := cN_le_uN (size_le_J1 n p (by omega)) hJs
    have c4 : cN t.1 (J n + 1) ≤ uN (Zs n p) :=
      cN_le_uN (size_le_J1 n p (show (t.1 : ℕ) ≤ J n + 1 by omega)) hJs
    have hlen : (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv) (dfltRow n p i)).val.length =
        s n (i + 1) := by
      rw [execRowsC_val]; exact selRows_length' _ _ _ _ _
    have hperm := permC_cost_le
      (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv) (dfltRow n p i)).val hlen
      (Z := Zs n p) (size_le_N n p hdN)
    have hperm' : ((dimR (d₀ n) (s n) i + s n (i + 1)) * s n (i + 1) +
        2 * (dimR (d₀ n) (s n) i + s n (i + 1)) ^ 2 + 2 * (dimR (d₀ n) (s n) i + s n (i + 1)) + 1) *
        uN (Zs n p) ≤ (3 * N ^ 2 + 2 * N + 1) * uN (Zs n p) := by
      apply Nat.mul_le_mul_right
      have a1 : (dimR (d₀ n) (s n) i + s n (i + 1)) * s n (i + 1) ≤ N * N := Nat.mul_le_mul hdN hsN
      have a2 : (dimR (d₀ n) (s n) i + s n (i + 1)) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hdN 2
      have a3 : N * N = N ^ 2 := by ring
      omega
    have eG : levelGlue n p = (3 * N ^ 2 + 2 * N + 1) * uN (Zs n p) +
        (2 * L n p + 8 * K₁ n p + 4 * K₂ n p + 34) * uN (Zs n p) + 2 * uN (Zs n p) +
          3 * uN (Zr n p) := by
      unfold levelGlue; ring
    have e : (i + 1 + 1) * Λ n p = (i + 1) * Λ n p + Λ n p := Nat.add_one_mul _ _
    rw [pathC]
    dsimp only
    rw [show (Exec.permC (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv)
        (dfltRow n p i)).val).val = permOfList (execRowsC (Uq.submatrix finSumFinEquiv
          finSumFinEquiv) (dfltRow n p i)).val from rfl]
    split_ifs with h ht
    · -- the record word of this level
      rw [Cnt.cost_mk]
      have c5 := dcost_le_uN (EncReg (M n p) (L n p) (s n (i + 1)) (Fin (dimR (d₀ n) (s n) i))
        (WcT (K₁ n p) (K₂ n p) (Q n p)) (Scr (K₁ n p) (K₂ n p) (Q n p))) h hcEs
      rw [dsteps_EncReg] at c5
      have hb := permRows_entry_bd (Uq.submatrix finSumFinEquiv finSumFinEquiv)
        (permOfList (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv) (dfltRow n p i)).val)
        hUr hUre hτ1 hVW
      have c6 := recWordC_cost_le n p hkN hsN hdN (Uq.submatrix finSumFinEquiv finSumFinEquiv)
        (permOfList (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv) (dfltRow n p i)).val)
        hb t (Enum.equiv.symm ⟨_, h⟩)
      have h1 := recNum_le n p (Uq.submatrix finSumFinEquiv finSumFinEquiv)
        (permOfList (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv) (dfltRow n p i)).val)
        hUr hUre hτ1 hVW t (Enum.equiv.symm ⟨_, h⟩).1 (Enum.equiv.symm ⟨_, h⟩).2.1.1.1
      have h2' := colNumB_mono (bR := bR n p) (bZ := bZ n p) (K := KM n p) (P := P n p)
        (L := L n p) hkN hsN hE
      rw [e]
      unfold Λ
      omega
    · -- the child at the decoded phase point, then the path of level `i`
      rw [Cnt.cost_mk]
      have c5 := dcost_le_uN (EncReg (M n p) (L n p) (s n (i + 1)) (Fin (dimR (d₀ n) (s n) i))
        (WcT (K₁ n p) (K₂ n p) (Q n p)) (Scr (K₁ n p) (K₂ n p) (Q n p))) h hcEs
      rw [dsteps_EncReg] at c5
      obtain ⟨hD, Uc, hUc, hclose, hden⟩ := child_step (Uq.submatrix finSumFinEquiv finSumFinEquiv)
        (dfltRow n p i) h256 hsdef hUr hUre hτ1 (KM n p) (P n p) (Dτ n p + 5 * (i + 1))
        (Enum.equiv.symm ⟨_, h⟩).2.1.1.1
      have hC := childQC_cost (Uq.submatrix finSumFinEquiv finSumFinEquiv)
        (permOfList (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv) (dfltRow n p i)).val)
        (by omega) hUr hUre hτ1 hD hVW (KM n p) (P n p) (Dτ n p + 5 * (i + 1))
        (Enum.equiv.symm ⟨_, h⟩).2.1.1.1
      have hC' := childCost_mono (K := KM n p) (L := L n p) (P := P n p) hkN hsN
        (show Dτ n p + 5 * (i + 1) ≤ Dτ n p + 5 * J n by omega) hE
      have hclose' : ‖cm (childQC (Uq.submatrix finSumFinEquiv finSumFinEquiv)
          (permOfList (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv)
            (dfltRow n p i)).val) (KM n p) (P n p) (Dτ n p + 5 * (i + 1))
          (Enum.equiv.symm ⟨_, h⟩).2.1.1.1).val.get - Uc‖ ≤ τ₀ n p * (1 / 17) ^ i := by
        refine hclose.trans ?_
        have h17 := pow_half_le_17 (Dτ n p) i
        have hτD : τ₀ n p = (1 / 2 : ℝ) ^ Dτ n p := rfl
        rw [← hτD] at h17
        have e17 : τ₀ n p * (1 / 17 : ℝ) ^ i = 17 * (τ₀ n p * (1 / 17 : ℝ) ^ (i + 1)) := by
          rw [pow_succ]; ring
        rw [e17]
        linarith
      have hEc : stepBits (dimR (d₀ n) (s n) i) (s n (i + 1)) (Dτ n p + 5 * (i + 1)) ≤
          Emax n p := by
        unfold stepBits Emax
        have h1 : Nat.clog 2 (dimR (d₀ n) (s n) i + s n (i + 1)) ≤ n := by
          have := Nat.clog_mono_right 2 hdN
          rwa [Nat.clog_pow 2 n (by norm_num)] at this
        omega
      have hv' : v % cRB (M n p) (L n p) (K₁ n p) (K₂ n p) (Q n p) (d₀ n) (s n) i <
          2 ^ width n p := (Nat.mod_lt _ (cRB_pos n p i)).trans hcR
      have hr := ih (by omega) Uc hUc _ hclose' _ hEc hden t _ hv'
      rw [e]
      unfold Λ at hr ⊢
      omega
    · rw [Cnt.cost_mk]
      rw [e]
      unfold Λ
      omega

/-- The work of the top: the number of the `A` address bits by divide and conquer (`512 A²`,
`addrNumC_cost`), the product `2^n c_R`, the division into the tag and the register number, the
comparison and the remainder (numbers of `Zr` bits), and the decoding of the tag and the parity
with the mask (numbers of `Zs` bits). -/
def topB : ℕ :=
  512 * addrW (J n) (2 ^ n) (cRTop n p) ^ 2 + 4 * uN (Zr n p) +
    (2 * (K₁ n p + K₂ n p) + 3) * uN (Zs n p)

/-- **The cost of one oracle bit**: for an input within `2^{-800(n+p+1)}` of a unitary entrywise
(the hypothesis of `oracle_synthesis_bit`), every bit costs at most `(J + 1) Λ + topB`. -/
theorem oracleBitC_cost (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ inExp n p)
    (a : Fin (width n p) → ZMod 2) :
    (oracleBitC n p Uin a).cost ≤ (J n + 1) * Λ n p + topB n p := by
  have hok := ok n p
  have h2 := two_le_Zs n p
  have hZr := Zs_le_Zr n p
  have hnorm : ‖cm (inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      (1 / 2 : ℝ) ^ (799 * (n + p + 1)) :=
    entry_tol fun i j => by rw [Matrix.sub_apply]; exact hU i j
  have htop : cm (toTopQ n (inQC n p Uin)) - toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      (cm (inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix (topEquiv n)
        (topEquiv n) := by
    ext i j; rfl
  have hclose : ‖cm (toTopQ n (inQC n p Uin)) -
      toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ τ₀ n p * (1 / 17) ^ J n := by
    rw [htop]
    exact ((norm_submatrix_le _ (topEquiv n).injective (topEquiv n).injective).trans
      hnorm).trans hok.htol17
  have hUt : toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈ unitaryGroup _ ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 _
  have hden : ∀ a b, DenC (2 ^ inExp n p) (toTopQ n (inQC n p Uin) a b) := fun a b =>
    DyC.denC_toQC _
  have hE : inExp n p ≤ Emax n p := by unfold Emax; omega
  -- the sizes of the top
  have hw := width_le n p
  have hcT := cRTop_lt n p
  have hA : addrW (J n) (2 ^ n) (cRTop n p) ≤ width n p := by unfold width; omega
  have hcpos : 0 < cRTop n p := cRB_pos n p (J n)
  have hNc : 2 ^ n * cRTop n p < 2 ^ width n p := by
    have h1 := Nat.le_pow_clog (show 1 < 2 by norm_num)
      (((J n + 1) * 8 + 1) * (2 ^ n * cRTop n p))
    have h3 : 2 ^ addrW (J n) (2 ^ n) (cRTop n p) ≤ 2 ^ width n p :=
      Nat.pow_le_pow_right (by norm_num) hA
    have h4 : 0 < 2 ^ n * cRTop n p := Nat.mul_pos (by positivity) hcpos
    have h5 : 2 * (2 ^ n * cRTop n p) ≤ ((J n + 1) * 8 + 1) * (2 ^ n * cRTop n p) :=
      Nat.mul_le_mul_right _ (by omega)
    unfold addrW at h3
    omega
  have hsT := size8J_le_Zs n p
  have hJs := sizeJ_le_Zs n p
  have h8s : (8 : ℕ).size ≤ Zs n p := by
    have h8 : (8 : ℕ).size ≤ 4 := Nat.size_le.2 (by norm_num)
    have := four_le_Zs n p; omega
  have hNs : (2 ^ n).size ≤ Zs n p := sizeN_le_Zs n p
  have hv : (addrNumC n p a).val < 2 ^ width n p := by
    rw [addrNumC_val]
    exact (bitsNat_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) hA)
  have hvs := size_lt_width n p hv
  have c1 := addrNumC_cost n p a
  have c2 : cN (2 ^ n) (cRTop n p) ≤ uN (Zr n p) := cN_le_uN (hNs.trans hZr) (size_lt_width n p hcT)
  have c3 := cN_le_uN hvs (size_lt_width n p hNc)
  have c4 : cN (J n + 1) 8 ≤ uN (Zs n p) := cN_le_uN hJs h8s
  have hK : K₁ n p + K₂ n p ≤ width n p := by unfold width; omega
  have c7 : 2 * (K₁ n p + K₂ n p) * cN 1 1 ≤ 2 * (K₁ n p + K₂ n p) * uN (Zs n p) :=
    Nat.mul_le_mul_left _ (cN_one_le h2)
  have e : topB n p = 512 * addrW (J n) (2 ^ n) (cRTop n p) ^ 2 + 4 * uN (Zr n p) +
      2 * (K₁ n p + K₂ n p) * uN (Zs n p) + 3 * uN (Zs n p) := by unfold topB; ring
  unfold oracleBitC
  dsimp only
  split_ifs with h
  · rw [Cnt.cost_mk]
    have c5 := cN_le_uN ((Nat.size_le_size (Nat.div_le_self _ (2 ^ n * cRTop n p))).trans hvs)
      (hsT.trans hZr)
    have c6 := dcost_le_uN (Fin (J n + 1) × Fin 8) h hsT
    rw [dsteps_tag] at c6
    have c8 := cN_le_uN hvs (size_lt_width n p hcT)
    have := pathC_cost n p (J n) le_rfl _ hUt _ hclose _ hE hden
      (Enum.equiv.symm ⟨_, h⟩) _ ((Nat.mod_lt (addrNumC n p a).val hcpos).trans hcT)
    omega
  · rw [Cnt.cost_mk]
    have c5 := cN_le_uN ((Nat.size_le_size (Nat.div_le_self _ (2 ^ n * cRTop n p))).trans hvs)
      (hsT.trans hZr)
    omega

/-! ### The polynomial bound -/

/-! The sizes of the glue in `T`: every number of the glue other than the register numbers has
`O(T²)` bits, the register numbers `O(T³)`. -/

theorem sizeQ1 : (Q n p + 1).size ≤ T + 1 := by
  have hQs := (params_le n p).2.2.2.2.2.2.2.2.1
  have hT := Tb_pos n p
  have := size_add_le (Q n p) 1; simp only [Nat.size_one] at this; omega

theorem sizeNL : (N + L n p).size ≤ T + 1 := by
  have hsN := sizeN n p
  have hL := (params_le n p).2.1
  have h1 := size_add_le N (L n p)
  have h2 := Nat.size_le_size hL
  have h3 := size_le_self' T
  omega

theorem sizeLN : ((L n p + 1) * N).size ≤ 2 * T := by
  have hsN := sizeN n p
  have hLs := size_L1 n p
  have := size_mul_le (L n p + 1) N; omega

theorem sizeA2 : (colMo N (L n p) ^ 2).size ≤ 24 * T ^ 2 + 1 := by
  have hA := size_colMo n p
  have := size_pow_le' (colMo N (L n p)) 2; omega

theorem sizeLA : (L n p * colMo N (L n p) ^ 2 + 1).size ≤ 24 * T ^ 2 + T + 3 := by
  have hL := (params_le n p).2.1
  have hA2 := sizeA2 n p
  have hT2 := T_le_T2 n p
  have h1 := size_mul_le (L n p) (colMo N (L n p) ^ 2)
  have h2 := size_add_le (L n p * colMo N (L n p) ^ 2) 1
  have h3 := Nat.size_le_size hL
  have h4 := size_le_self' T
  simp only [Nat.size_one] at h2; omega

theorem sizeX4 : (4 * ((L n p + 1) * N) * (L n p * colMo N (L n p) ^ 2 + 1)).size ≤
    24 * T ^ 2 + 4 * T + 8 := by
  have hLA := sizeLA n p
  have hcNs := sizeLN n p
  have h1 := size_mul_three (a := 4) (b := (L n p + 1) * N) (c := L n p * colMo N (L n p) ^ 2 + 1)
  have h4 : (4 : ℕ).size ≤ 4 := size_le_self' 4
  omega

theorem zcA_le : zcA n p ≤ 1000 * T ^ 2 := by
  have hL := (params_le n p).2.1
  have hbR := (params_le n p).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT2 := T_le_T2 n p
  have hT := Tb_ge n p
  have hA2 := sizeA2 n p
  have hD4 := size_D4 (bR n p)
  unfold zcA
  refine (Zof_le' _ _).trans ?_
  have h1 := size_add_le (colMo N (L n p) ^ 2 + L n p) 4
  have h2 := size_add_le (colMo N (L n p) ^ 2) (L n p)
  have h3 := Nat.size_le_size hL
  have h4 := size_le_self' T
  have h5 : (4 : ℕ).size ≤ 4 := size_le_self' 4
  omega

theorem zcB_le : zcB n p ≤ 1000 * T ^ 2 := by
  have hbR := (params_le n p).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT2 := T_le_T2 n p
  have hT := Tb_ge n p
  have hQ1 := sizeQ1 n p
  have hXs := sizeX4 n p
  have hD4 := size_D4 (bR n p)
  unfold zcB
  refine (Zof_le' _ _).trans ?_
  have := size_mul_le (Q n p + 1) (4 * ((L n p + 1) * N) * (L n p * colMo N (L n p) ^ 2 + 1))
  omega

theorem zcC_le : zcC n p ≤ 1000 * T ^ 2 := by
  have hQs := (params_le n p).2.2.2.2.2.2.2.2.1
  have hbB := (params_le n p).2.2.2.2.2.2.2.2.2.2.1
  have hT2 := T_le_T2 n p
  have hT := Tb_ge n p
  have hXs := sizeX4 n p
  have hcNs := sizeLN n p
  have hB : B n p = 2 ^ bB n p := by unfold B bB; rfl
  unfold zcC
  rw [hB]
  have h1 := size_mul_le ((L n p + 1) * N + 1) (Q n p * (4 * ((L n p + 1) * N) *
    (L n p * colMo N (L n p) ^ 2 + 1)))
  have h2 := size_mul_le (Q n p) (4 * ((L n p + 1) * N) * (L n p * colMo N (L n p) ^ 2 + 1))
  have h3 := size_add_le ((L n p + 1) * N) 1
  have h5 := size_add_le (((L n p + 1) * N + 1) * (Q n p * (4 * ((L n p + 1) * N) *
    (L n p * colMo N (L n p) ^ 2 + 1)))) (Q n p)
  have h6 := size_add_le (((L n p + 1) * N + 1) * (Q n p * (4 * ((L n p + 1) * N) *
    (L n p * colMo N (L n p) ^ 2 + 1))) + Q n p) (2 ^ bB n p)
  have h7 := size_add_le (((L n p + 1) * N + 1) * (Q n p * (4 * ((L n p + 1) * N) *
    (L n p * colMo N (L n p) ^ 2 + 1))) + Q n p + 2 ^ bB n p) ((L n p + 1) * N)
  have h8 := size_add_le (((L n p + 1) * N + 1) * (Q n p * (4 * ((L n p + 1) * N) *
    (L n p * colMo N (L n p) ^ 2 + 1))) + Q n p + 2 ^ bB n p + (L n p + 1) * N) 3
  have h9 := size_two_pow (bB n p)
  have h10 : (3 : ℕ).size ≤ 3 := size_le_self' 3
  simp only [Nat.size_one] at h3
  omega

theorem zcD_le : zcD n p ≤ 1000 * T ^ 2 := by
  have hT2 := T_le_T2 n p
  have hT := Tb_ge n p
  have hcNs := sizeLN n p
  unfold zcD
  have h1 := size_add_le ((L n p + 1) * N) 1
  simp only [Nat.size_one] at h1
  omega

theorem zcE_le : zcE n p ≤ 1000 * T ^ 2 := by
  have hbB := (params_le n p).2.2.2.2.2.2.2.2.2.2.1
  have hT2 := T_le_T2 n p
  have hT := Tb_ge n p
  have hQ1 := sizeQ1 n p
  have hBs : (B n p).size ≤ T + 1 := by
    rw [show B n p = 2 ^ bB n p by unfold B bB; rfl, size_two_pow]; omega
  unfold zcE
  have h1 := size_mul_le (Q n p + 1) ((Q n p + 1) * B n p)
  have h2 := size_mul_le (Q n p + 1) (B n p)
  omega

theorem zcF_le : zcF n p ≤ 1000 * T ^ 2 := by
  have hT2 := T_le_T2 n p
  have hT := Tb_ge n p
  have hcNs := sizeLN n p
  unfold zcF
  have h1 := size_mul_le ((L n p + 1) * N) 2
  have h2 : (2 : ℕ).size ≤ 2 := size_le_self' 2
  omega

theorem zrA_le : zrA n p ≤ 1000 * T ^ 2 := by
  have hT2 := T_le_T2 n p
  have hT := Tb_ge n p
  have hL1 := L1_le_T n p
  have hLs := size_L1 n p
  have hQ1 := sizeQ1 n p
  have hNL := sizeNL n p
  have hfac : (Nat.factorial (L n p + 1)).size ≤ T * T + 1 := by
    have h1 := Nat.size_le_size (Nat.factorial_le_pow (L n p + 1))
    have h2 := size_pow_le' (L n p + 1) (L n p + 1)
    have h3 : (L n p + 1) * (L n p + 1).size ≤ T * T := Nat.mul_le_mul hL1 hLs
    omega
  have hTT : T * T = T ^ 2 := by ring
  unfold zrA
  refine (Zof_le' _ _).trans ?_
  have h1 := size_mul_le (Q n p + 1) ((N + L n p) * 1 + 1)
  have h2 := size_add_le ((N + L n p) * 1) 1
  simp only [Nat.mul_one, Nat.size_one] at h1 h2 ⊢
  omega

theorem zrB_le : zrB n p ≤ 1000 * T ^ 2 := by
  have hQs := (params_le n p).2.2.2.2.2.2.2.2.1
  have hbB := (params_le n p).2.2.2.2.2.2.2.2.2.2.1
  have hT2 := T_le_T2 n p
  have hT := Tb_ge n p
  have hNL := sizeNL n p
  have hB : B n p = 2 ^ bB n p := by unfold B bB; rfl
  unfold zrB
  rw [hB]
  simp only [Nat.mul_one]
  have h1 := size_mul_le (N + L n p) (Q n p * (N + L n p + 1))
  have h2 := size_mul_le (Q n p) (N + L n p + 1)
  have h3 := size_add_le (N + L n p) 1
  have a1 := size_add_le ((N + L n p) * (Q n p * (N + L n p + 1))) (Q n p)
  have a2 := size_add_le ((N + L n p) * (Q n p * (N + L n p + 1)) + Q n p) (2 ^ bB n p)
  have a3 := size_add_le ((N + L n p) * (Q n p * (N + L n p + 1)) + Q n p + 2 ^ bB n p)
    (N + L n p)
  have a4 := size_add_le ((N + L n p) * (Q n p * (N + L n p + 1)) + Q n p + 2 ^ bB n p +
    (N + L n p)) 2
  have h4 : (2 : ℕ).size ≤ 2 := size_le_self' 2
  have h5 := size_two_pow (bB n p)
  simp only [Nat.size_one] at h3
  omega

theorem zrC_le : zrC n p ≤ 1000 * T ^ 2 := by
  have hT2 := T_le_T2 n p
  have hT := Tb_ge n p
  have hNL := sizeNL n p
  unfold zrC; omega

theorem sizeX0r_le : (X0r n p).size ≤ 1000 * T ^ 2 := by
  have hp := params_le n p
  have hT2 := T_le_T2 n p
  have hT := Tb_ge n p
  have hsN := sizeN n p
  have hL1 := L1_le_T n p
  have hPs : (P n p).size ≤ T := hp.2.2.2.2.2.2.2.1
  have hKM : KM n p ≤ T := hp.2.2.2.2.1
  have h1 := size_pow_le' (N + 1) (L n p + 1)
  have h2 : (N + 1).size ≤ n + 2 := by
    have := size_add_le N 1; simp only [Nat.size_one] at this; rw [size_two_pow] at this hsN
    omega
  have hn2 : n + 2 ≤ T := by unfold Tb; omega
  have h3 : (L n p + 1) * (N + 1).size ≤ T * T := Nat.mul_le_mul hL1 (by omega)
  have hTT : T * T = T ^ 2 := by ring
  have h4 := size_mul_le (P n p) (P n p)
  have h5 : (M n p).size = KM n p + 1 := size_two_pow _
  have h6 := Nat.size_le_size (show L n p + 1 ≤ 2 ^ (L n p + 1) from Nat.lt_two_pow_self.le)
  rw [size_two_pow] at h6
  unfold X0r
  have a1 := size_add_le ((N + 1) ^ (L n p + 1)) (P n p * P n p)
  have a2 := size_add_le ((N + 1) ^ (L n p + 1) + P n p * P n p) (P n p)
  have a3 := size_add_le ((N + 1) ^ (L n p + 1) + P n p * P n p + P n p) (M n p)
  have a4 := size_add_le ((N + 1) ^ (L n p + 1) + P n p * P n p + P n p + M n p) (L n p + 1)
  have a5 := size_add_le ((N + 1) ^ (L n p + 1) + P n p * P n p + P n p + M n p + (L n p + 1)) N
  have a6 := size_add_le ((N + 1) ^ (L n p + 1) + P n p * P n p + P n p + M n p + (L n p + 1) + N) N
  omega

theorem ztA_le : ztA n p ≤ 1000 * T ^ 2 := by
  have hEm := (params_le n p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT2 := T_le_T2 n p
  have hT := Tb_ge n p
  have hD4 := size_D4 (Emax n p)
  unfold ztA
  refine (Zof_le' _ _).trans ?_
  have : (2 ^ 2 + 4 : ℕ).size ≤ 4 := Nat.size_le.2 (by norm_num)
  omega

theorem ztB_le : ztB n p ≤ 1000 * T ^ 2 := by
  have hEm := (params_le n p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT2 := T_le_T2 n p
  have hT := Tb_ge n p
  have hD4 := size_D4 (Emax n p)
  have hQ1 := sizeQ1 n p
  have hd : d₀ n < 256 := (ok n p).hd0'
  have hd8 : (2 * d₀ n * 2 ^ 2 + 2).size ≤ 12 := Nat.size_le.2 (by omega)
  unfold ztB
  refine (Zof_le' _ _).trans ?_
  have := size_mul_le (Q n p + 1) (2 * d₀ n * 2 ^ 2 + 2)
  omega

theorem ztC_le : ztC n p ≤ 1000 * T ^ 2 := by
  have hQs := (params_le n p).2.2.2.2.2.2.2.2.1
  have hbB := (params_le n p).2.2.2.2.2.2.2.2.2.2.1
  have hT2 := T_le_T2 n p
  have hT := Tb_ge n p
  have hd : d₀ n < 256 := (ok n p).hd0'
  have hd1 : (d₀ n + 1).size ≤ 9 := Nat.size_le.2 (by omega)
  have hd8 : (2 * d₀ n * 2 ^ 2 + 2).size ≤ 12 := Nat.size_le.2 (by omega)
  have hB : B n p = 2 ^ bB n p := by unfold B bB; rfl
  unfold ztC
  rw [hB]
  have h1 := size_mul_le (d₀ n + 1) (Q n p * (2 * d₀ n * 2 ^ 2 + 2))
  have h2 := size_mul_le (Q n p) (2 * d₀ n * 2 ^ 2 + 2)
  have a1 := size_add_le ((d₀ n + 1) * (Q n p * (2 * d₀ n * 2 ^ 2 + 2))) (Q n p)
  have a2 := size_add_le ((d₀ n + 1) * (Q n p * (2 * d₀ n * 2 ^ 2 + 2)) + Q n p) (2 ^ bB n p)
  have a3 := size_add_le ((d₀ n + 1) * (Q n p * (2 * d₀ n * 2 ^ 2 + 2)) + Q n p + 2 ^ bB n p)
    (d₀ n)
  have a4 := size_add_le ((d₀ n + 1) * (Q n p * (2 * d₀ n * 2 ^ 2 + 2)) + Q n p + 2 ^ bB n p +
    d₀ n) 3
  have h5 := size_two_pow (bB n p)
  have h6 : (d₀ n).size ≤ 9 := Nat.size_le.2 (by omega)
  have h7 : (3 : ℕ).size ≤ 3 := size_le_self' 3
  omega

theorem size_cScr : (cScr n p).size ≤ 4 * T + 3 := by
  have hK1 := (params_le n p).2.2.2.2.2.1
  have hK2 := (params_le n p).2.2.2.2.2.2.1
  have hQs := (params_le n p).2.2.2.2.2.2.2.2.1
  unfold cScr
  have h1 := size_mul_three (a := 2 ^ K₁ n p) (b := 2 ^ K₂ n p * 2 ^ K₁ n p) (c := Q n p)
  have h2 := size_mul_le (2 ^ K₂ n p) (2 ^ K₁ n p)
  simp only [size_two_pow] at h1 h2
  omega

theorem size_cEN : (cEN n p).size ≤ T ^ 2 + 11 * T + 13 := by
  have hL := (params_le n p).2.1
  have hKM := (params_le n p).2.2.2.2.1
  have hsN := sizeN n p
  have hL1 := L1_le_T n p
  have hcS := size_cScr n p
  have hcNs := sizeLN n p
  have hMM : M n p * M n p ^ L n p = 2 ^ (KM n p * (L n p + 1)) := by
    unfold M; rw [← pow_mul, ← pow_add]; congr 1; ring
  have hMs : (M n p * M n p ^ L n p).size ≤ T * T + 1 := by
    rw [hMM, size_two_pow]
    have := Nat.mul_le_mul hKM hL1
    omega
  have hTT : T * T = T ^ 2 := by ring
  have hNNL : (N + N + L n p).size ≤ T + 2 := by
    have h1 := size_add_le (N + N) (L n p)
    have h2 := size_add_le N N
    have h3 := Nat.size_le_size hL
    have h4 := size_le_self' T
    omega
  unfold cEN
  have h1 := size_mul_le (N + N + L n p) (M n p * M n p ^ L n p * ((L n p + 1) * N) *
    (2 * cScr n p) * (cScr n p * 2))
  have h2 := size_mul_le (M n p * M n p ^ L n p * ((L n p + 1) * N) * (2 * cScr n p))
    (cScr n p * 2)
  have h3 := size_mul_le (M n p * M n p ^ L n p * ((L n p + 1) * N)) (2 * cScr n p)
  have h4 := size_mul_le (M n p * M n p ^ L n p) ((L n p + 1) * N)
  have h5 := size_mul_le 2 (cScr n p)
  have h6 := size_mul_le (cScr n p) 2
  have h7 : (2 : ℕ).size ≤ 2 := size_le_self' 2
  omega

theorem size_cTReg :
    (Enum.card (TReg (d₀ n) (L n p) (K₁ n p) (K₂ n p) (Q n p))).size ≤ 5 * T + 14 := by
  have hL := (params_le n p).2.1
  have hT := Tb_ge n p
  have hd : d₀ n < 256 := (ok n p).hd0'
  have hcS := size_cScr n p
  rw [card_TReg]
  have h1 := size_mul_le (d₀ n + L n p) (d₀ n * 2 * 2 * cScr n p)
  have h2 := size_mul_le (d₀ n * 2 * 2) (cScr n p)
  have h3 : (d₀ n * 2 * 2).size ≤ 10 := Nat.size_le.2 (by omega)
  have h4 := size_add_le (d₀ n) (L n p)
  have h5 : (d₀ n).size ≤ 8 := Nat.size_le.2 (by omega)
  have h6 := Nat.size_le_size hL
  have h7 := size_le_self' T
  omega

/-- **The glue numbers other than the register numbers have `O(T²)` bits.** -/
theorem Zs_le_T : Zs n p ≤ 1000 * T ^ 2 := by
  have hT2 := T_le_T2 n p
  have hT := Tb_ge n p
  have hK1 := (params_le n p).2.2.2.2.2.1
  have hd : d₀ n < 256 := (ok n p).hd0'
  have b1 := zcA_le n p
  have b2 := zcB_le n p
  have b3 := zcC_le n p
  have b4 := zcD_le n p
  have b5 := zcE_le n p
  have b6 := zcF_le n p
  have b7 := zrA_le n p
  have b8 := zrB_le n p
  have b9 := zrC_le n p
  have b10 := sizeX0r_le n p
  have b11 := ztA_le n p
  have b12 := ztB_le n p
  have b13 := ztC_le n p
  have b14 : (d₀ n + 1).size ≤ 9 := Nat.size_le.2 (by omega)
  have b15 : (d₀ n * 2).size ≤ 10 := Nat.size_le.2 (by omega)
  have b16 := size_cEN n p
  have b17 := size_cTReg n p
  have b18 : ((J n + 1) * 8).size ≤ T + 4 := by
    have h1 := size_mul_le (J n + 1) 8
    have h2 : (8 : ℕ).size ≤ 4 := Nat.size_le.2 (by norm_num)
    have h3 := Nat.size_le_size (J1_le_T n p)
    have h4 := size_le_self' T
    omega
  have b19 : (J n + 1).size ≤ T :=
    (Nat.size_le_size (J1_le_T n p)).trans (size_le_self' T)
  have b20 := size_L1 n p
  have b21 : (L n p).size + 1 ≤ T + 1 := by
    have h1 := Nat.size_le_size (show L n p ≤ L n p + 1 by omega)
    have h2 := size_L1 n p
    omega
  have b22 := sizeN n p
  unfold Zs
  simp only [zsList, maxL, max_le_iff, zero_le, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> omega

/-- **The register numbers have `O(T³)` bits.** -/
theorem Zr_le_T : Zr n p ≤ 2 * T ^ 3 := by
  have h1 := Zs_le_T n p
  have h2 := width_le n p
  have h3 := T3_ge n p
  have hT2 := T_le_T2 n p
  have hT := Tb_pos n p
  unfold Zr; omega

theorem uN_Zs : uN (Zs n p) ≤ 16016004 * T ^ 4 := by
  have h := Zs_le_T n p
  have hT := Tb_pos n p
  have h1 : 1 ≤ T ^ 2 := Nat.one_le_pow _ _ (by omega)
  unfold uN
  calc 4 * (2 * Zs n p + 1) ^ 2 ≤ 4 * (2001 * T ^ 2) ^ 2 := by gcongr; omega
    _ = 16016004 * T ^ 4 := by ring

theorem uN_Zr : uN (Zr n p) ≤ 100 * T ^ 6 := by
  have h := Zr_le_T n p
  have hT := Tb_pos n p
  have h1 : 1 ≤ T ^ 3 := Nat.one_le_pow _ _ (by omega)
  unfold uN
  calc 4 * (2 * Zr n p + 1) ^ 2 ≤ 4 * (5 * T ^ 3) ^ 2 := by gcongr; omega
    _ = 100 * T ^ 6 := by ring

/-! The terms of `Λ` in `N⁴ T⁷`. -/

theorem T2_facts : 16 * T + 2 ≤ T ^ 2 ∧ 8 * T + 9 ≤ T ^ 2 ∧ 5 * T ^ 2 + 3 * T + 2 ≤ T ^ 3 := by
  have hT := Tb_ge n p
  have h2 : 2000 * T ≤ T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right T hT
  have h3 := T3_ge n p
  refine ⟨by omega, by omega, by omega⟩

theorem levelGlue_le : levelGlue n p ≤ 960960540 * Φ n p := by
  have hp := params_le n p
  have hT := Tb_ge n p
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hs := uN_Zs n p
  have hr := uN_Zr n p
  have hL := L1_le_T n p
  have h1 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN
  have hNN : N ≤ N ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hN
  have hc : 3 * N ^ 2 + 2 * N + 1 + (2 * L n p + 8 * K₁ n p + 4 * K₂ n p + 34) + 2 ≤
      60 * (N ^ 2 * T) := by
    have hK1 := hp.2.2.2.2.2.1
    have hK2 := hp.2.2.2.2.2.2.1
    have a1 : N ^ 2 ≤ N ^ 2 * T := Nat.le_mul_of_pos_right _ (by omega)
    have a2 : T ≤ N ^ 2 * T := Nat.le_mul_of_pos_left _ h1
    omega
  have k1 : (3 * N ^ 2 + 2 * N + 1 + (2 * L n p + 8 * K₁ n p + 4 * K₂ n p + 34) + 2) *
      uN (Zs n p) ≤ 960960240 * Φ n p :=
    calc _ ≤ 60 * (N ^ 2 * T) * (16016004 * T ^ 4) := Nat.mul_le_mul hc hs
      _ = 960960240 * N ^ 2 * T ^ 5 := by ring
      _ ≤ 960960240 * Φ n p := NT2_le n p (by decide) _
  have k2 : 3 * uN (Zr n p) ≤ 300 * Φ n p :=
    calc 3 * uN (Zr n p) ≤ 3 * (100 * T ^ 6) := Nat.mul_le_mul_left _ hr
      _ = 300 * N ^ 0 * T ^ 6 := by ring
      _ ≤ 300 * Φ n p := NT2_le n p (by decide) _
  have e : 960960540 * Φ n p = 960960240 * Φ n p + 300 * Φ n p := by
    ring
  unfold levelGlue
  rw [e]
  omega

theorem roundOps_le : roundOps (L n p) N (P n p).size ≤ 14 * (N * T ^ 2) := by
  have hp := params_le n p
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hL : L n p ≤ T := hp.2.1
  have hPs : (P n p).size ≤ T := hp.2.2.2.2.2.2.2.1
  obtain ⟨f1, f2, -⟩ := T2_facts n p
  unfold roundOps
  have a : 2 * L n p + L n p * (6 * L n p + 4 * ((P n p).size + 1) + 5) +
      N * (2 * (L n p + 1) * (L n p + 3) + 3) + (5 * L n p + 2) ≤
      2 * T + T * (6 * T + 4 * (T + 1) + 5) + N * (2 * (T + 1) * (T + 3) + 3) + (5 * T + 2) := by
    gcongr
  have e : 2 * T + T * (6 * T + 4 * (T + 1) + 5) + N * (2 * (T + 1) * (T + 3) + 3) + (5 * T + 2) =
      10 * T ^ 2 + (16 * T + 2) + 2 * (N * T ^ 2) + N * (8 * T + 9) := by ring
  have b1 : T ^ 2 ≤ N * T ^ 2 := Nat.le_mul_of_pos_left _ hN
  have b2 : N * (8 * T + 9) ≤ N * T ^ 2 := Nat.mul_le_mul_left _ f2
  calc _ ≤ _ := a
    _ = _ := e
    _ ≤ 14 * (N * T ^ 2) := by omega

theorem rowWordOps_le :
    rowWordOps (L n p) N (P n p).size (N + L n p) 4 4 (K₁ n p) (K₂ n p) ≤ 20 * (N * T ^ 3) := by
  have hp := params_le n p
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hL : L n p ≤ T := hp.2.1
  have hK1 := hp.2.2.2.2.2.1
  have hK2 := hp.2.2.2.2.2.2.1
  have hT := Tb_ge n p
  have hr := roundOps_le n p
  have d1 : L n p * roundOps (L n p) N (P n p).size ≤ T * (14 * (N * T ^ 2)) :=
    Nat.mul_le_mul hL hr
  have d2 : L n p * (5 * L n p + 2) ≤ T * (5 * T + 2) := Nat.mul_le_mul hL (by omega)
  have d3 : (N + L n p) * (L n p + 2) ≤ (N + T) * (T + 2) := Nat.mul_le_mul (by omega) (by omega)
  have d4 : L n p ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hL 2
  have e1 : T * (14 * (N * T ^ 2)) = 14 * (N * T ^ 3) := by ring
  have e2 : T * (5 * T + 2) = 5 * T ^ 2 + 2 * T := by ring
  have e3 : (N + T) * (T + 2) = N * T + 2 * N + T ^ 2 + 2 * T := by ring
  have hT2 : 2000 * T ≤ T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right T hT
  have hT3 := T3_ge n p
  have b1 : T ^ 3 ≤ N * T ^ 3 := Nat.le_mul_of_pos_left _ hN
  have b2 : N * T ≤ N * T ^ 3 := Nat.mul_le_mul_left _ (pow_ge_T (Tb_pos n p) (by norm_num))
  have b3 : 10 * N ≤ N * T ^ 3 := by
    rw [Nat.mul_comm 10]; exact Nat.mul_le_mul_left _ (by omega)
  unfold rowWordOps decOps
  omega

theorem recWordB_le : recWordB n p ≤ (368368092 + cAng 34) * Φ n p := by
  have hp := params_le n p
  have hT := Tb_ge n p
  have hT1 : 1 ≤ T := by omega
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hu := uN_Zs n p
  have hr := rowWordOps_le n p
  have hL := L1_le_T n p
  have hK1 := hp.2.2.2.2.2.1
  have hK2 := hp.2.2.2.2.2.2.1
  have hc : colWordOps ((L n p + 1) * N) 4 4 5 (K₁ n p) (K₂ n p) ≤ N * T ^ 3 := by
    unfold colWordOps
    have a1 : (L n p + 1) * N ≤ T * N := Nat.mul_le_mul_right _ hL
    have a2 : T * N ≤ N * T ^ 2 := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (T_le_T2 n p)
    have a3 : 15 * (N * T ^ 2) + 7 * T + 38 ≤ N * T ^ 3 := by
      have b1 : 2000 * (N * T ^ 2) ≤ N * T ^ 3 := by
        have := T3_ge n p
        calc 2000 * (N * T ^ 2) = N * (2000 * T ^ 2) := by ring
          _ ≤ N * T ^ 3 := Nat.mul_le_mul_left _ this
      have b2 : T ≤ N * T ^ 2 :=
        (T_le_T2 n p).trans (Nat.le_mul_of_pos_left _ hN)
      omega
    omega
  have hm : 1 + colWordOps ((L n p + 1) * N) 4 4 5 (K₁ n p) (K₂ n p) +
      rowWordOps (L n p) N (P n p).size (N + L n p) 4 4 (K₁ n p) (K₂ n p) +
      (4 + 2 * K₁ n p + K₂ n p) ≤ 23 * (N * T ^ 3) := by
    have b3 : 3 * T + 5 ≤ N * T ^ 3 := by
      have := (T_le_T2 n p).trans (Tpow_le n p (show 2 ≤ 3 by norm_num))
      have := Nat.le_mul_of_pos_left (T ^ 3) hN
      have := T3_ge n p
      have : 2000 * T ≤ T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right T hT
      omega
    omega
  have ha : angCost (prec n p) (bB n p) (2 ^ bR n p) (colMo N (L n p)) ≤ cAng 34 * T ^ 5 := by
    refine angCost_le n p ?_
    have hM := size_colMo n p
    have h1 := Zof_le' (colMo N (L n p) * 2 ^ bB n p) (2 ^ bR n p * 2 ^ (prec n p * bB n p))
    have h2 := size_mul_le (colMo N (L n p)) (2 ^ bB n p)
    rw [size_two_pow] at h2
    have h3 : (2 ^ bR n p * 2 ^ (prec n p * bB n p)).size = bR n p + prec n p * bB n p + 1 := by
      rw [← pow_add, size_two_pow]
    have h4 : prec n p * bB n p ≤ T * T :=
      Nat.mul_le_mul hp.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.1
    have e : T * T = T ^ 2 := by ring
    have hT2 : 2000 * T ≤ T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right T hT
    have := hp.2.2.2.2.2.2.2.2.2.2.1
    have := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  unfold recWordB
  have k1 : (1 + colWordOps ((L n p + 1) * N) 4 4 5 (K₁ n p) (K₂ n p) +
      rowWordOps (L n p) N (P n p).size (N + L n p) 4 4 (K₁ n p) (K₂ n p) +
      (4 + 2 * K₁ n p + K₂ n p)) * uN (Zs n p) ≤ 368368092 * Φ n p :=
    calc _ ≤ 23 * (N * T ^ 3) * (16016004 * T ^ 4) := Nat.mul_le_mul hm hu
      _ = 368368092 * N ^ 1 * T ^ 7 := by ring
      _ ≤ 368368092 * Φ n p := NT2_le n p (by decide) 368368092
  have k2 : cAng 34 * T ^ 5 ≤ cAng 34 * Φ n p := by
    have := NT2_le n p (a := 0) (b := 5) (by decide) (cAng 34)
    simpa using this
  have e : (368368092 + cAng 34) * Φ n p =
      368368092 * Φ n p + cAng 34 * Φ n p := by ring
  omega

theorem termB_le : termB n p ≤ (240240160 + cAng 10) * Φ n p := by
  have hp := params_le n p
  have hT := Tb_ge n p
  have hu := uN_Zs n p
  have hr := uN_Zr n p
  have hd0 : d₀ n < 256 := (ok n p).hd0'
  have hK1 := hp.2.2.2.2.2.1
  have hK2 := hp.2.2.2.2.2.2.1
  have hm : (4 * K₁ n p + 2 * K₂ n p + 18) + 4 + termWordOps (d₀ n) 2 4 3 (K₁ n p) (K₂ n p) ≤
      15 * T := by
    unfold termWordOps; omega
  have hb : angCost (prec n p) (bB n p) (2 ^ Emax n p) 2 ≤ cAng 10 * T ^ 5 := by
    refine angCost_le n p ?_
    have h1 := Zof_le' (2 * 2 ^ bB n p) (2 ^ Emax n p * 2 ^ (prec n p * bB n p))
    have h2 := size_mul_le 2 (2 ^ bB n p)
    rw [size_two_pow] at h2
    have h3 : (2 ^ Emax n p * 2 ^ (prec n p * bB n p)).size = Emax n p + prec n p * bB n p + 1 := by
      rw [← pow_add, size_two_pow]
    have h4 : prec n p * bB n p ≤ T * T :=
      Nat.mul_le_mul hp.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.1
    have e : T * T = T ^ 2 := by ring
    have h5 : (2 : ℕ).size ≤ 2 := size_le_self' 2
    have hT2 : 2000 * T ≤ T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right T hT
    have := hp.2.2.2.2.2.2.2.2.2.2.1
    have := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  unfold termB
  have k1 : ((4 * K₁ n p + 2 * K₂ n p + 18) + 4 + termWordOps (d₀ n) 2 4 3 (K₁ n p) (K₂ n p)) *
      uN (Zs n p) ≤ 240240060 * Φ n p :=
    calc _ ≤ 15 * T * (16016004 * T ^ 4) := Nat.mul_le_mul hm hu
      _ = 240240060 * N ^ 0 * T ^ 5 := by ring
      _ ≤ 240240060 * Φ n p := NT2_le n p (by decide) 240240060
  have k3 : uN (Zr n p) ≤ 100 * Φ n p :=
    calc uN (Zr n p) ≤ 100 * T ^ 6 := hr
      _ = 100 * N ^ 0 * T ^ 6 := by ring
      _ ≤ 100 * Φ n p := NT2_le n p (by decide) 100
  have k2 : cAng 10 * T ^ 5 ≤ cAng 10 * Φ n p := by
    have := NT2_le n p (a := 0) (b := 5) (by decide) (cAng 10)
    simpa using this
  have e : (240240160 + cAng 10) * Φ n p = 240240060 * Φ n p +
      100 * Φ n p + cAng 10 * Φ n p := by ring
  omega

/-- The constant of one level. -/
def cLam : ℕ :=
  2 ^ 35 + 960960540 + cColNum + (368368092 + cAng 34) + cChild + (240240160 + cAng 10)

/-- **One level of the path costs at most `cLam N⁴ T⁷`.** -/
theorem Λ_le : Λ n p ≤ cLam * Φ n p := by
  have h1 := rowB_le n p
  have h2 := levelGlue_le n p
  have h4 := colNumB_le n p
  have h5 := recWordB_le n p
  have h6 := childCost_le n p
  have h7 := termB_le n p
  have k1 := NT2_le n p (a := 4) (b := 3) (by decide) (2 ^ 35)
  have e : cLam * Φ n p = 2 ^ 35 * Φ n p + 960960540 * Φ n p +
      cColNum * Φ n p + (368368092 + cAng 34) * Φ n p +
      cChild * Φ n p + (240240160 + cAng 10) * Φ n p := by unfold cLam; ring
  unfold Λ
  rw [e]
  omega

/-- **The top costs at most `80080932 T⁶`**, independently of `N`: the address of `O(T³)` bits is
converted into its number by divide and conquer in `O(T⁶)`, and the few operations on the register
number cost `O(T⁶)`. -/
theorem topB_le : topB n p ≤ 80080932 * T ^ 6 := by
  have hp := params_le n p
  have hw := width_le n p
  have hu := uN_Zs n p
  have hr := uN_Zr n p
  have hK1 := hp.2.2.2.2.2.1
  have hK2 := hp.2.2.2.2.2.2.1
  have hA : addrW (J n) (2 ^ n) (cRTop n p) ≤ T ^ 3 := by unfold width at hw; omega
  have h3 := T3_ge n p
  have hT := Tb_ge n p
  have hT2 : 2000 * T ≤ T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right T hT
  have hm2 : 2 * (K₁ n p + K₂ n p) + 3 ≤ 5 * T := by omega
  have k0 : 512 * addrW (J n) (2 ^ n) (cRTop n p) ^ 2 ≤ 512 * T ^ 6 := by
    have := Nat.pow_le_pow_left hA 2
    calc 512 * addrW (J n) (2 ^ n) (cRTop n p) ^ 2 ≤ 512 * (T ^ 3) ^ 2 :=
          Nat.mul_le_mul_left _ this
      _ = 512 * T ^ 6 := by ring
  have k1 : 4 * uN (Zr n p) ≤ 400 * T ^ 6 := by omega
  have k2 : (2 * (K₁ n p + K₂ n p) + 3) * uN (Zs n p) ≤ 80080020 * T ^ 6 :=
    calc _ ≤ 5 * T * (16016004 * T ^ 4) := Nat.mul_le_mul hm2 hu
      _ = 80080020 * T ^ 5 := by ring
      _ ≤ 80080020 * T ^ 6 := Nat.mul_le_mul_left _ (Tpow_le n p (by norm_num))
  unfold topB
  omega

/-- The constant of the row selections along the path, `2 cLam 2000⁴`. -/
def cRow : ℕ := 2 * cLam * 2000 ^ 4

/-- The constant of the rest of the path and of the top, `(2 cLam + 80080932) 2000⁸`. -/
def cRest : ℕ := (2 * cLam + 80080932) * 2000 ^ 8

/-- **The two shapes of the cost of one oracle bit**: at most `cRow · N⁴ · (n + p + 1)⁴` (the
row selections and the permutations along the path) plus `cRest · N · (n + p + 1)⁸` (the column
numerics, the records, the children, the glue and the top). At fixed accuracy this is
`O(N⁴ (n + 1)⁴)`, the `Õ(N⁴)` per bit of the resource table. -/
theorem oracleBitC_cost_split (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ inExp n p)
    (a : Fin (width n p) → ZMod 2) :
    (oracleBitC n p Uin a).cost ≤
      cRow * (2 ^ n) ^ 4 * (n + p + 1) ^ 4 + cRest * 2 ^ n * (n + p + 1) ^ 8 := by
  have h := oracleBitC_cost n p U Uin hU a
  have hΛ := Λ_le n p
  have hc := topB_le n p
  have hJ : J n + 1 ≤ 2 * T := by have := (params_le n p).1; have := Tb_ge n p; omega
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have k1 : (J n + 1) * Λ n p ≤ 2 * cLam * N ^ 4 * T ^ 4 + 2 * cLam * N * T ^ 8 := by
    calc (J n + 1) * Λ n p ≤ (2 * T) * (cLam * Φ n p) := Nat.mul_le_mul hJ hΛ
      _ = 2 * cLam * N ^ 4 * T ^ 4 + 2 * cLam * N * T ^ 8 := by unfold Φ; ring
  have k2 : 80080932 * T ^ 6 ≤ 80080932 * N * T ^ 8 := by
    calc 80080932 * T ^ 6 = 80080932 * (1 * T ^ 6) := by ring
      _ ≤ 80080932 * (N * T ^ 8) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hN (Tpow_le n p (by norm_num)))
      _ = 80080932 * N * T ^ 8 := by ring
  have e1 : 2 * cLam * N ^ 4 * T ^ 4 = cRow * N ^ 4 * (n + p + 1) ^ 4 := by unfold cRow Tb; ring
  have e2 : 2 * cLam * N * T ^ 8 + 80080932 * N * T ^ 8 = cRest * N * (n + p + 1) ^ 8 := by
    unfold cRest Tb; ring
  omega

/-- The constant of one oracle bit. -/
def cBit : ℕ := cRow + cRest

/-- **One oracle bit costs `O(N⁴ (n + p + 1)^8)`**: for an input within `2^{-800(n+p+1)}` of a
unitary entrywise, every bit of `oracleBitC` (which computes `oracleBit`, `oracleBitC_val`)
costs at most `cBit · (2^n)^4 · (n + p + 1)^8`, every operation of the computation counted
(`oracleBitC_cost_split` separates the `N⁴ (n + p + 1)⁴` and `N (n + p + 1)⁸` parts). -/
theorem oracleBitC_cost_le (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ inExp n p)
    (a : Fin (width n p) → ZMod 2) :
    (oracleBitC n p Uin a).cost ≤ cBit * (2 ^ n) ^ 4 * (n + p + 1) ^ 8 := by
  have h := oracleBitC_cost_split n p U Uin hU a
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hN : N ≤ N ^ 4 := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by norm_num)
  have hT : (n + p + 1) ^ 4 ≤ (n + p + 1) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have k1 : cRow * N ^ 4 * (n + p + 1) ^ 4 ≤ cRow * N ^ 4 * (n + p + 1) ^ 8 := by gcongr
  have k2 : cRest * N * (n + p + 1) ^ 8 ≤ cRest * N ^ 4 * (n + p + 1) ^ 8 := by gcongr
  have e : cBit * N ^ 4 * (n + p + 1) ^ 8 = cRow * N ^ 4 * (n + p + 1) ^ 8 +
      cRest * N ^ 4 * (n + p + 1) ^ 8 := by unfold cBit; ring
  rw [e]
  omega


end Prm

end LinearQuerySynthesis
