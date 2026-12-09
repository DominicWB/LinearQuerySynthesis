import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.C2Inter
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Tools
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.HwBound

set_option autoImplicit false

/-!
# The index width `vA2` and the budget `BdA2`

* `two_pow_v`: `n + p + 3 ≤ 2^vA2` and `2 · 2^n ≤ 2^vA2` (so every natural number polynomial in `N = 2^n` and
 `n + p + 1` is below `2^(c vA2)`);
* **`Hw_lt_v`**: the non-gate size `Hw n p U_in < 2^(254 vA2)` (`Hw_le_poly`);
* `stH_ge'`: a stage's inputs, compiled size and entries are at most its size term;
* `cB_Tb_le` (imported from `IBC.W1m`): `cB (c Tb) ≤ 4 (4000 c + 1)² (n + p + 1)²`; `cB_mul_le'` specialises to `cB (c vA2) ≤ (c + 1)² cB vA2`;
* `QB n p = N² (N + p) vA2²` and `BdA2 = QB · (n + p + 1)²` (`BdA2_eq`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12f

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

theorem clog_le_v (n p : ℕ) : n + p + 3 ≤ 2 ^ Nat.clog 2 (n + p + 3) := Nat.le_pow_clog (by norm_num) _

theorem two_pow_v (n p : ℕ) : n + p + 3 ≤ 2 ^ vA2 n p ∧ 2 * 2 ^ n ≤ 2 ^ vA2 n p := by
  have h1 := clog_le_v n p
  have h2 : 2 ^ Nat.clog 2 (n + p + 3) ≤ 2 ^ vA2 n p := Nat.pow_le_pow_right (by norm_num) (by unfold vA2; omega)
  have h3 : 2 ^ (n + 1) ≤ 2 ^ vA2 n p := Nat.pow_le_pow_right (by norm_num) (by
    have : 1 ≤ Nat.clog 2 (n + p + 3) := by
      by_contra hc
      have : Nat.clog 2 (n + p + 3) = 0 := by omega
      rw [this] at h1; simp at h1
    unfold vA2; omega)
  rw [pow_succ] at h3
  exact ⟨h1.trans h2, by omega⟩

theorem v_pos (n p : ℕ) : 1 ≤ vA2 n p := by unfold vA2; omega

theorem n_le_v (n p : ℕ) : n ≤ vA2 n p := by unfold vA2; omega

theorem v_le_Tb (n p : ℕ) : vA2 n p ≤ Prm.Tb n p := by
  have : Nat.clog 2 (n + p + 3) ≤ n + p + 3 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  unfold vA2; show _ ≤ 2000 * (n + p + 1); omega

/-- A constant times a power of `2^v`: `k · 2^(a v) ≤ 2^((a + b) v)` for `k ≤ 2^b`. -/
theorem const_pow_le {k b a v : ℕ} (hk : k ≤ 2 ^ b) (hv : 1 ≤ v) : k * 2 ^ (a * v) ≤ 2 ^ ((a + b) * v) := by
  have h : 2 ^ b ≤ 2 ^ (b * v) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hv)
  calc k * 2 ^ (a * v) ≤ 2 ^ (b * v) * 2 ^ (a * v) := Nat.mul_le_mul_right _ (hk.trans h)
    _ = 2 ^ ((a + b) * v) := by rw [← pow_add]; ring_nf

/-- **The non-gate size is below `2^(254 vA2)`.** -/
theorem Hw_lt_v (n p : ℕ) (Uin : UM n p) : Hw n p Uin < 2 ^ (254 * vA2 n p) := by
  have h := Hw_le_poly n p Uin
  obtain ⟨hb, hN⟩ := two_pow_v n p
  have hv := v_pos n p
  set v := vA2 n p
  have hC : 461648 * 11183 + 2 ^ 23 * 49250 ^ 11 < 2 ^ 240 := by norm_num
  have h3 : (2 ^ n) ^ 3 ≤ (2 ^ v) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h11 : (n + p + 1) ^ 11 ≤ (2 ^ v) ^ 11 := Nat.pow_le_pow_left (by omega) 11
  have e : (2 ^ v) ^ 3 * (2 ^ v) ^ 11 = 2 ^ (14 * v) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  have hpos : 0 < 2 ^ (14 * v) := by positivity
  calc Hw n p Uin ≤ (461648 * 11183 + 2 ^ 23 * 49250 ^ 11) * (2 ^ n) ^ 3 * (n + p + 1) ^ 11 := h
    _ ≤ (461648 * 11183 + 2 ^ 23 * 49250 ^ 11) * ((2 ^ v) ^ 3 * (2 ^ v) ^ 11) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h3 h11)
    _ = (461648 * 11183 + 2 ^ 23 * 49250 ^ 11) * 2 ^ (14 * v) := by rw [e]
    _ < 2 ^ 240 * 2 ^ (14 * v) := Nat.mul_lt_mul_of_pos_right hC hpos
    _ = 2 ^ (240 + 14 * v) := by rw [pow_add]
    _ ≤ 2 ^ (254 * v) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A stage's inputs, compiled size and entries are at most its size term. -/
theorem stH_ge' (W nIn : ℕ) (xs : List XE) : nIn + xletsSize xs + xs.length ≤ stH W nIn xs := by
  unfold stH
  rw [GenX.xletsProg_length]
  have : nIn + xletsSize xs + xs.length + 1 ≤ (nIn + xletsSize xs + xs.length + 1) * (W + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega


/-- `cB (c · v) ≤ (c + 1)² cB v`. -/
theorem cB_mul_le' (c v : ℕ) : cB (c * v) ≤ (c + 1) ^ 2 * cB v := by
  unfold cB
  have h : 2 * (c * v) + 1 ≤ (c + 1) * (2 * v + 1) := by nlinarith
  calc 4 * (2 * (c * v) + 1) ^ 2 ≤ 4 * ((c + 1) * (2 * v + 1)) ^ 2 := by gcongr
    _ = (c + 1) ^ 2 * (4 * (2 * v + 1) ^ 2) := by ring

theorem cB_mono {a b : ℕ} (h : a ≤ b) : cB a ≤ cB b  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Gen.cB_mono, *]

/-- The budget without its `(n + p + 1)²`: `N² (N + p) vA2²`. -/
def QB (n p : ℕ) : ℕ := (2 ^ n) ^ 2 * (2 ^ n + p) * vA2 n p ^ 2

theorem BdA2_eq (n p : ℕ) : BdA2 n p = QB n p * (n + p + 1) ^ 2 := by
  unfold BdA2 SA2 QB; ring

theorem QB_pos (n p : ℕ) : 1 ≤ QB n p := by
  unfold QB
  have := v_pos n p
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have : 0 < (2 ^ n) ^ 2 * (2 ^ n + p) * vA2 n p ^ 2 := by positivity
  omega

/-- **A term within `QB · (n + p + 1)²` at `cB (c Tb)` is within `BdA2`.** -/
theorem budget {x c K : ℕ} (n p : ℕ) (hx : x ≤ K * QB n p) :
    x * cB (c * Prm.Tb n p) ≤ (K * (4 * (4000 * c + 1) ^ 2)) * BdA2 n p := by
  rw [BdA2_eq]
  calc x * cB (c * Prm.Tb n p) ≤ (K * QB n p) * (4 * (4000 * c + 1) ^ 2 * (n + p + 1) ^ 2) :=
        Nat.mul_le_mul hx (_root_.LinearQuerySynthesis.IBC.W1m.cB_Tb_le c n p)
    _ = (K * (4 * (4000 * c + 1) ^ 2)) * (QB n p * (n + p + 1) ^ 2) := by ring

/-! ### The monomials within `QB` (`N = 2^n`, `B = N + p`, `v = vA2`) -/

section Mono

variable (n p : ℕ)

theorem one_le_N : 1 ≤ 2 ^ n  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RwC.RPar.RIn.pA, *]

theorem n1_le_N : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

theorem b_le_B : n + p + 1 ≤ 2 ^ n + p := by have := n1_le_N n; omega

/-- `v · N² ≤ QB`. -/
theorem vN2_le : vA2 n p * (2 ^ n) ^ 2 ≤ QB n p := by
  unfold QB
  have hv := v_pos n p
  have h1 : vA2 n p ≤ vA2 n p ^ 2 := by nlinarith
  have h2 : 1 ≤ 2 ^ n + p := by have := one_le_N n; omega
  calc vA2 n p * (2 ^ n) ^ 2 ≤ vA2 n p ^ 2 * ((2 ^ n) ^ 2 * (2 ^ n + p)) :=
        Nat.mul_le_mul h1 (Nat.le_mul_of_pos_right _ h2)
    _ = _ := by ring

/-- `v · N² · (N + p) ≤ QB`. -/
theorem vN2B_le : vA2 n p * ((2 ^ n) ^ 2 * (2 ^ n + p)) ≤ QB n p := by
  unfold QB
  have hv := v_pos n p
  have h1 : vA2 n p ≤ vA2 n p ^ 2 := by nlinarith
  calc vA2 n p * ((2 ^ n) ^ 2 * (2 ^ n + p)) ≤ vA2 n p ^ 2 * ((2 ^ n) ^ 2 * (2 ^ n + p)) :=
        Nat.mul_le_mul_right _ h1
    _ = _ := by ring

/-- `N² (N + p) ≤ QB`. -/
theorem N2B_le : (2 ^ n) ^ 2 * (2 ^ n + p) ≤ QB n p := by
  have := vN2B_le n p
  have hv := v_pos n p
  have : (2 ^ n) ^ 2 * (2 ^ n + p) ≤ vA2 n p * ((2 ^ n) ^ 2 * (2 ^ n + p)) := Nat.le_mul_of_pos_left _ hv
  omega

/-- `v² · N · (N + p) ≤ QB`. -/
theorem v2NB_le : vA2 n p ^ 2 * (2 ^ n * (2 ^ n + p)) ≤ QB n p := by
  unfold QB
  have hN := one_le_N n
  calc vA2 n p ^ 2 * (2 ^ n * (2 ^ n + p)) ≤ vA2 n p ^ 2 * (2 ^ n * (2 ^ n + p) * 2 ^ n) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hN)
    _ = _ := by ring

end Mono

end W12f

end IBC

end LinearQuerySynthesis

