/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCost1b
import LinearQuerySynthesis.Consistency.FieldGcdD

set_option autoImplicit false

/-!
# The cost of counted generation: the parameters

The costs, at the true inputs, of the schedule, the small numbers, the radices and the number of register values,
the field, the data of the levels, the bases of the levels, the shared tables and the numbers of the stages.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

/-! ### Roots -/

theorem rootNumC_cost_le {b K : ℕ} (hb : 7 ≤ b) :
    (rootNumC b K).cost ≤ K * cHA b + 2 * ((b + 2) * cB (2 * b + 5)) := by
  simp only [rootNumC, cost_bind, cost_pure, rootQC_val]
  have h1 := rootQC_cost hb K
  obtain ⟨s1, s2⟩ := rootQ_sz hb K
  have h2 := numQC_cost_le (rootQ_den b K).1 s1
  have h3 := numQC_cost_le (rootQ_den b K).2 s2
  omega

theorem opC_mono {Z Z' : ℕ} (h : Z ≤ Z') : opC Z ≤ opC Z' := by
  unfold opC
  exact Nat.mul_le_mul (by omega) (cB_mono (by omega))

variable (n p : ℕ)

theorem cHA_leT {b : ℕ} (hb : b ≤ 30 * Tb n p) : cHA b ≤ 2 ^ 32 * Tb n p ^ 3 := by
  have hT := Tb_ge n p
  unfold cHA
  calc 112 * (11 * b + 22) ^ 3 ≤ 112 * (331 * Tb n p) ^ 3 := by gcongr; omega
    _ ≤ 2 ^ 32 * Tb n p ^ 3 := by ring_nf; omega

theorem cB_leT {Z c : ℕ} (hZ : Z ≤ c * Tb n p) : cB Z ≤ 4 * (2 * c + 1) ^ 2 * Tb n p ^ 2 := by
  have hT := Tb_ge n p
  unfold cB
  calc 4 * (2 * Z + 1) ^ 2 ≤ 4 * ((2 * c + 1) * Tb n p) ^ 2 := by gcongr; nlinarith
    _ = 4 * (2 * c + 1) ^ 2 * Tb n p ^ 2 := by ring

/-- **The cost of the roots of a level**: at most `2^41 T⁴`. -/
theorem rootNum_lvl {i : ℕ} (hi : i < J n) :
    (rootNumC (Exec.phaseBits (s n (i + 1)) (estar (L n p)) (Prm.Dτ n p + 5 * (i + 1))) (estar (L n p))).cost ≤
      2 ^ 41 * Tb n p ^ 4 := by
  have hq := q_le n p hi
  have hq8 := q_ge n p i
  have hK : estar (L n p) ≤ 9 * Tb n p := (GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (U_le9 n p)
  have h := rootNumC_cost_le (b := Exec.phaseBits (s n (i + 1)) (estar (L n p)) (Prm.Dτ n p + 5 * (i + 1)))
    (K := estar (L n p)) (by omega)
  have h1 := cHA_leT n p hq
  have h2 := cB_leT n p (Z := 2 * Exec.phaseBits (s n (i + 1)) (estar (L n p)) (Prm.Dτ n p + 5 * (i + 1)) + 5)
    (c := 61) (by have := Tb_ge n p; omega)
  have hT := Tb_ge n p
  have hT3 : Tb n p ^ 3 ≤ Tb n p ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hT34 : Tb n p * Tb n p ^ 3 = Tb n p ^ 4 := by ring
  have hT23 : Tb n p * Tb n p ^ 2 = Tb n p ^ 3 := by ring
  calc _ ≤ estar (L n p) * cHA _ + 2 * ((_ + 2) * cB _) := h
    _ ≤ (9 * Tb n p) * (2 ^ 32 * Tb n p ^ 3) + 2 * ((31 * Tb n p) * (4 * (2 * 61 + 1) ^ 2 * Tb n p ^ 2)) := by
        gcongr; omega
    _ ≤ 2 ^ 41 * Tb n p ^ 4 := by
        have e1 : (9 * Tb n p) * (2 ^ 32 * Tb n p ^ 3) = 9 * 2 ^ 32 * Tb n p ^ 4 := by ring
        have e2 : 2 * ((31 * Tb n p) * (4 * (2 * 61 + 1) ^ 2 * Tb n p ^ 2)) = 3751992 * Tb n p ^ 3 := by ring
        rw [e1, e2]
        omega

/-- The word size of the code coefficients. -/
abbrev Zc : ℕ := 10 * Tb n p

theorem modulus_size : (modulus n).size = fieldDeg n + 1 := by
  have h := deg_modulus n
  have := one_le_fieldDeg n
  omega

/-- **The cost of the code coefficients of a level**: at most `2^47 N T⁷`. -/
theorem coefTab_cost (i : ℕ) :
    (GenS.FieldC.coefTabC (modulus n) (modulus n).size (2 ^ ((modulus n).size - 1)) (L n p) (fieldDeg n)
      (estar (L n p)) (s n (i + 1)) (1 + L n p * fieldDeg n)).cost ≤ 2 ^ 47 * (2 ^ n * Tb n p ^ 7) := by
  have hT := Tb_ge n p
  have hmS := modulus_size n
  have hm := m_le_T n p
  have hL := L_le_T n p
  have hK : estar (L n p) ≤ 9 * Tb n p := (GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (U_le9 n p)
  have hs := s_le_N n (i + 1)
  have hN := N_le_T n p
  have hnZ : 1 + L n p * fieldDeg n ≤ Tb n p * Tb n p := by
    have : L n p * fieldDeg n ≤ (Tb n p - 1) * Tb n p := Nat.mul_le_mul (by omega) hm
    have h2 : (Tb n p - 1) * Tb n p + Tb n p = Tb n p * Tb n p := by
      rw [Nat.sub_mul, one_mul]; have : Tb n p ≤ Tb n p * Tb n p := Nat.le_mul_self _; omega
    omega
  have hTT : Tb n p * Tb n p ≤ 2 ^ (2 * Tb n p) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
  have hsn : 2 * (s n (i + 1) * (1 + L n p * fieldDeg n)) + 1 < 2 ^ Zc n p := by
    have h1 : s n (i + 1) * (1 + L n p * fieldDeg n) ≤ 2 ^ (Tb n p + 2 * Tb n p) := by
      rw [pow_add]; exact Nat.mul_le_mul (hs.trans hN) (hnZ.trans hTT)
    have h2 : 2 * 2 ^ (Tb n p + 2 * Tb n p) + 1 < 2 ^ (Tb n p + 2 * Tb n p + 2) := by
      generalize Tb n p + 2 * Tb n p = X
      rw [pow_add]; have := Nat.one_le_two_pow (n := X); omega
    calc 2 * (s n (i + 1) * (1 + L n p * fieldDeg n)) + 1 ≤ 2 * 2 ^ (Tb n p + 2 * Tb n p) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) 1
      _ < 2 ^ (Tb n p + 2 * Tb n p + 2) := h2
      _ ≤ 2 ^ Zc n p := Nat.pow_le_pow_right (by norm_num) (by unfold Zc; omega)
  have hTZ : 2 ^ Tb n p < 2 ^ Zc n p := Nat.pow_lt_pow_right (by norm_num) (by unfold Zc; omega)
  have hT2Z : Tb n p * Tb n p < 2 ^ Zc n p := lt_of_le_of_lt hTT (Nat.pow_lt_pow_right (by norm_num) (by unfold Zc; omega))
  have hpos : (modulus n) ≠ 0 := by
    intro h0; rw [h0] at hmS; simp at hmS
  have h := GenS.FieldC.coefTabC_cost_le (Z := Zc n p) (L := L n p) (m := fieldDeg n) (es := estar (L n p))
    (s := s n (i + 1)) (nZ := 1 + L n p * fieldDeg n) hpos (by unfold Zc; omega) (one_le_fieldDeg n)
    (by omega) (by unfold Zc; omega) (lt_of_le_of_lt (hs.trans hN) hTZ) (lt_of_le_of_lt hnZ hT2Z) hsn
    (lt_of_le_of_lt (show L n p ≤ 2 ^ Tb n p by have := Nat.lt_two_pow_self (n := Tb n p); omega)
      (Nat.pow_lt_pow_right (by norm_num) (by unfold Zc; omega)))
  have hcB := cB_leT n p (Z := Zc n p) (c := 10) (by unfold Zc; omega)
  have hZ3 : (Zc n p + 2) ^ 3 ≤ (11 * Tb n p) ^ 3 := Nat.pow_le_pow_left (by unfold Zc; omega) 3
  refine h.trans ?_
  have hN1 := one_le_N n
  have e1 : s n (i + 1) * (1 + L n p * fieldDeg n) ≤ 2 ^ n * (Tb n p * Tb n p) := Nat.mul_le_mul hs hnZ
  calc s n (i + 1) * (1 + L n p * fieldDeg n) * ((24 * (Zc n p + 2) ^ 3 + 3) * cB (Zc n p)) + cB (Zc n p)
      ≤ 2 ^ n * (Tb n p * Tb n p) * ((24 * (11 * Tb n p) ^ 3 + 3 * Tb n p ^ 3) * (4 * (2 * 10 + 1) ^ 2 * Tb n p ^ 2)) +
          4 * (2 * 10 + 1) ^ 2 * Tb n p ^ 2 := by
        gcongr
        have : 1 ≤ Tb n p ^ 3 := Nat.one_le_pow _ _ (by omega)
        omega
    _ ≤ 2 ^ 47 * (2 ^ n * Tb n p ^ 7) := by
        have h7 : Tb n p ^ 2 ≤ 2 ^ n * Tb n p ^ 7 :=
          (Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_left _ (by positivity))
        have e : 2 ^ n * (Tb n p * Tb n p) * ((24 * (11 * Tb n p) ^ 3 + 3 * Tb n p ^ 3) *
            (4 * (2 * 10 + 1) ^ 2 * Tb n p ^ 2)) = 56354508 * (2 ^ n * Tb n p ^ 7) := by ring
        rw [e]
        omega

/-! ### The data of the levels -/

/-- **The cost of the data of a level**. -/
theorem lvData_cost {i : ℕ} (hi : i < J n) :
    (lvDataC n p (J n) (d₀ n) (sLs n) (dLs n) (L n p) (fieldDeg n) (modulus n) (modulus n).size
      (2 ^ ((modulus n).size - 1)) i).cost ≤ 1100 * og n p + 2 ^ 41 * Tb n p ^ 4 + 2 ^ 47 * (2 ^ n * Tb n p ^ 7) := by
  have h1 : (lvNumsC n p (J n) (d₀ n) (sLs n) (dLs n) i).cost ≤ 1100 * og n p :=
    (lvNumsC_cost_le n p hi.le).trans (Nat.mul_le_mul_left _ (opC_mono (Z' := 2000 * Tb n p + 2) (by omega)))
  have h2 := rootNum_lvl n p hi
  have h3 := coefTab_cost n p i
  simp only [lvDataC, cost_bind, cost_pure, lvNumsC_val n p hi.le]
  rw [lvRE_val]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  omega

theorem lvDs_cost :
    (mapC (lvDataC n p (J n) (d₀ n) (sLs n) (dLs n) (L n p) (fieldDeg n) (modulus n) (modulus n).size
      (2 ^ ((modulus n).size - 1))) 0 (J n)).cost ≤
      J n * (1100 * og n p + 2 ^ 41 * Tb n p ^ 4 + 2 ^ 47 * (2 ^ n * Tb n p ^ 7) + cg n p) :=
  mapC_cost_le _ (one_le_Zg n p) 0 (J n) (by have := JZ_lt n p; omega) fun j _ hj =>
    lvData_cost n p (by omega)

/-! ### The field -/

theorem field_cost :
    (GenS.FieldC.findIrrC (fieldDeg n)).cost + (sizeC (modulus n)).cost + (subN (modulus n).size 1).cost +
      (pw2C ((modulus n).size - 1)).cost ≤ 2 ^ 18 * ((2 ^ n) ^ 2 * Tb n p ^ 4) + (3 * Zg n p + 3 + Tb n p) * cg n p := by
  have hT := Tb_ge n p
  have hm := m_le_T n p
  have hmS := modulus_size n
  have hmn : fieldDeg n ≤ n + 1 := by unfold fieldDeg; omega
  have h1 := GenS.FieldC.findIrrC_cost_le (d := fieldDeg n) (Z := 2 * fieldDeg n + 8) le_rfl
  have hM : modulus n < 2 ^ Zg n p := by
    have := Nat.lt_size_self (modulus n)
    rw [hmS] at this
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by unfold Zg; omega))
  have h2 := sizeC_cost_le (Z := Zg n p) (by unfold Zg; omega) hM
  have hsz : (modulus n).size < 2 ^ Zg n p := by
    rw [hmS]
    exact lt_Zg n p ((show fieldDeg n + 1 ≤ 2 ^ Tb n p by have := Nat.lt_two_pow_self (n := Tb n p); omega).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have h3 : (subN (modulus n).size 1).cost ≤ cg n p :=
    cN_le_cB hsz (Nat.one_lt_two_pow (by unfold Zg; omega))
  have h4 : (pw2C ((modulus n).size - 1)).cost ≤ Tb n p * cg n p :=
    (pw2C_cost_le _).trans (Nat.mul_le_mul (by omega) (cB_mono (by unfold Zg; omega)))
  have h4' : 4 ^ (fieldDeg n + 1) ≤ 16 * (2 ^ n) ^ 2 := by
    calc 4 ^ (fieldDeg n + 1) ≤ 4 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 16 * (2 ^ n) ^ 2 := by rw [pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring
  have hc : cB (2 * fieldDeg n + 8) ≤ 196 * Tb n p ^ 2 := by
    unfold cB
    calc 4 * (2 * (2 * fieldDeg n + 8) + 1) ^ 2 ≤ 4 * (7 * Tb n p) ^ 2 := by gcongr; omega
      _ = 196 * Tb n p ^ 2 := by ring
  have hZ2 : (2 * fieldDeg n + 8 + 3) ^ 2 ≤ 9 * Tb n p ^ 2 := by
    calc (2 * fieldDeg n + 8 + 3) ^ 2 ≤ (3 * Tb n p) ^ 2 := by gcongr; omega
      _ = 9 * Tb n p ^ 2 := by ring
  have hin : 5 * 4 ^ (fieldDeg n + 1) * (2 * fieldDeg n + 8 + 3) ^ 2 + (2 * fieldDeg n + 8) + 1 ≤
      2 ^ 10 * ((2 ^ n) ^ 2 * Tb n p ^ 2) := by
    have e1 : 5 * 4 ^ (fieldDeg n + 1) * (2 * fieldDeg n + 8 + 3) ^ 2 ≤
        5 * (16 * (2 ^ n) ^ 2) * (9 * Tb n p ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h4') hZ2
    have e2 : 5 * (16 * (2 ^ n) ^ 2) * (9 * Tb n p ^ 2) = 720 * ((2 ^ n) ^ 2 * Tb n p ^ 2) := by ring
    have e3 : Tb n p ≤ (2 ^ n) ^ 2 * Tb n p ^ 2 :=
      (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
    omega
  have h1' : (GenS.FieldC.findIrrC (fieldDeg n)).cost ≤ 2 ^ 18 * ((2 ^ n) ^ 2 * Tb n p ^ 4) := by
    refine (h1.trans (Nat.mul_le_mul hin hc)).trans ?_
    have e : 2 ^ 10 * ((2 ^ n) ^ 2 * Tb n p ^ 2) * (196 * Tb n p ^ 2) = 200704 * ((2 ^ n) ^ 2 * Tb n p ^ 4) := by
      ring
    rw [e]
    exact Nat.mul_le_mul_right _ (by norm_num)
  have h2' : (sizeC (modulus n)).cost ≤ (3 * Zg n p + 1) * cg n p := h2
  calc _ ≤ 2 ^ 18 * ((2 ^ n) ^ 2 * Tb n p ^ 4) + (3 * Zg n p + 1) * cg n p + cg n p + Tb n p * cg n p := by
        omega
    _ = 2 ^ 18 * ((2 ^ n) ^ 2 * Tb n p ^ 4) + (3 * Zg n p + 2 + Tb n p) * cg n p := by ring
    _ ≤ _ := by gcongr; omega

/-- **`field_cost` for the gcd-based search used by `genR`**: the same cost bound for the counted gcd
search `GenS.FieldC.findIrrGD` (`Consistency/FieldGcdD.lean`), via the trial-division comparison
`findIrrGD_cost_le_findIrrC`. -/
theorem field_costGD :
    (GenS.FieldC.findIrrGD (fieldDeg n)).cost + (sizeC (modulus n)).cost + (subN (modulus n).size 1).cost +
      (pw2C ((modulus n).size - 1)).cost ≤ 2 ^ 18 * ((2 ^ n) ^ 2 * Tb n p ^ 4) + (3 * Zg n p + 3 + Tb n p) * cg n p := by
  have hT := Tb_ge n p
  have hm := m_le_T n p
  have hmS := modulus_size n
  have hmn : fieldDeg n ≤ n + 1 := by unfold fieldDeg; omega
  have h1 := GenS.FieldC.findIrrGD_cost_le_findIrrC (d := fieldDeg n) (Z := 2 * fieldDeg n + 8) le_rfl
  have hM : modulus n < 2 ^ Zg n p := by
    have := Nat.lt_size_self (modulus n)
    rw [hmS] at this
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by unfold Zg; omega))
  have h2 := sizeC_cost_le (Z := Zg n p) (by unfold Zg; omega) hM
  have hsz : (modulus n).size < 2 ^ Zg n p := by
    rw [hmS]
    exact lt_Zg n p ((show fieldDeg n + 1 ≤ 2 ^ Tb n p by have := Nat.lt_two_pow_self (n := Tb n p); omega).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have h3 : (subN (modulus n).size 1).cost ≤ cg n p :=
    cN_le_cB hsz (Nat.one_lt_two_pow (by unfold Zg; omega))
  have h4 : (pw2C ((modulus n).size - 1)).cost ≤ Tb n p * cg n p :=
    (pw2C_cost_le _).trans (Nat.mul_le_mul (by omega) (cB_mono (by unfold Zg; omega)))
  have h4' : 4 ^ (fieldDeg n + 1) ≤ 16 * (2 ^ n) ^ 2 := by
    calc 4 ^ (fieldDeg n + 1) ≤ 4 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 16 * (2 ^ n) ^ 2 := by rw [pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring
  have hc : cB (2 * fieldDeg n + 8) ≤ 196 * Tb n p ^ 2 := by
    unfold cB
    calc 4 * (2 * (2 * fieldDeg n + 8) + 1) ^ 2 ≤ 4 * (7 * Tb n p) ^ 2 := by gcongr; omega
      _ = 196 * Tb n p ^ 2 := by ring
  have hZ2 : (2 * fieldDeg n + 8 + 3) ^ 2 ≤ 9 * Tb n p ^ 2 := by
    calc (2 * fieldDeg n + 8 + 3) ^ 2 ≤ (3 * Tb n p) ^ 2 := by gcongr; omega
      _ = 9 * Tb n p ^ 2 := by ring
  have hin : 5 * 4 ^ (fieldDeg n + 1) * (2 * fieldDeg n + 8 + 3) ^ 2 + (2 * fieldDeg n + 8) + 1 ≤
      2 ^ 10 * ((2 ^ n) ^ 2 * Tb n p ^ 2) := by
    have e1 : 5 * 4 ^ (fieldDeg n + 1) * (2 * fieldDeg n + 8 + 3) ^ 2 ≤
        5 * (16 * (2 ^ n) ^ 2) * (9 * Tb n p ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h4') hZ2
    have e2 : 5 * (16 * (2 ^ n) ^ 2) * (9 * Tb n p ^ 2) = 720 * ((2 ^ n) ^ 2 * Tb n p ^ 2) := by ring
    have e3 : Tb n p ≤ (2 ^ n) ^ 2 * Tb n p ^ 2 :=
      (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
    omega
  have h1' : (GenS.FieldC.findIrrGD (fieldDeg n)).cost ≤ 2 ^ 18 * ((2 ^ n) ^ 2 * Tb n p ^ 4) := by
    refine (h1.trans (Nat.mul_le_mul hin hc)).trans ?_
    have e : 2 ^ 10 * ((2 ^ n) ^ 2 * Tb n p ^ 2) * (196 * Tb n p ^ 2) = 200704 * ((2 ^ n) ^ 2 * Tb n p ^ 4) := by
      ring
    rw [e]
    exact Nat.mul_le_mul_right _ (by norm_num)
  have h2' : (sizeC (modulus n)).cost ≤ (3 * Zg n p + 1) * cg n p := h2
  calc _ ≤ 2 ^ 18 * ((2 ^ n) ^ 2 * Tb n p ^ 4) + (3 * Zg n p + 1) * cg n p + cg n p + Tb n p * cg n p := by
        omega
    _ = 2 ^ 18 * ((2 ^ n) ^ 2 * Tb n p ^ 4) + (3 * Zg n p + 2 + Tb n p) * cg n p := by ring
    _ ≤ _ := by gcongr; omega

/-! ### The schedule, the small numbers, the radices -/

theorem st1_cost : (st1C n).cost ≤ 2 ^ 10 * Tb n p ^ 9 := by
  have h := st1C_cost n p
  have hc := cb_le n p
  calc (st1C n).cost ≤ 11 * (Tb n p * cb n p) := h
    _ ≤ 11 * (Tb n p * (2 ^ 6 * Tb n p ^ 8)) := by gcongr
    _ ≤ 2 ^ 10 * Tb n p ^ 9 := by ring_nf; omega

theorem small_cost : (evalLC [n, p, J n] smallE).cost ≤ 341 * og n p := by
  have h := aeG_cost n p (atoms0 n p) smallE_wfG smallE_mxG
  rwa [smallE_ops] at h

theorem regR_prod : (AddrP.regR n p).prod = Bin.PrmB.cRTop n p := by
  simp only [AddrP.regR, Dig.regRads_prod]; rfl

theorem regR_pos : ∀ x ∈ AddrP.regR n p, 0 < x := by
  intro x hx
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · subst h0
    have := List.prod_eq_zero hx
    rw [regR_prod] at this
    exact absurd this (AddrS.cRTop_pos n p).ne'
  · exact h0

theorem regR_len : (AddrP.regR n p).length ≤ 1458 * Tb n p ^ 3 := by
  have h := FD_leT n p
  have : AddrP.FD n p = (AddrP.regR n p).length + 3 := by simp [AddrP.FD, AddrP.rads]
  omega

/-- **The cost of the radices and of the number of register values.** -/
theorem rads_cost : (radsC (J n) (d₀ n) (sLs n) (dLs n) (sms n p)).cost ≤
    2 ^ 17 * Tb n p ^ 2 * cg n p + 1458 * Tb n p ^ 3 * cB (Zr n p) := by
  have hT := Tb_ge n p
  have hL := L_le_T n p
  have hm := m_le_T n p
  have hJ := J_le_T n p
  have hd : ∀ i < J n, (dLs n).getD i 0 = dimR (d₀ n) (s n) i := fun i hi => by
    rw [dLs, getD_map_range _ _ (by omega)]
  have hs : ∀ i < J n, (sLs n).getD (i + 1) 0 = s n (i + 1) := fun i hi => by
    rw [sLs, getD_map_range _ _ (by omega)]
  have hR := regRadsC_val (L := L n p) (m := fieldDeg n) (K₁ := K₁ n p) (KW := KW n p) (Q := Q n p)
    (sL := sLs n) (dL := dLs n) hd hs
  simp only [sms, smallE_val, radsC, cost_bind, cost_pure, List.getD_cons_zero, List.getD_cons_succ,
    gridRadsC_val, hR, Nat.add_zero, addN_cost]
  have hTZ : ∀ x, x ≤ 2 ^ (2 * Tb n p) → x < 2 ^ Zg n p := fun x hx =>
    lt_Zg n p (hx.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hT2 : 4 * Tb n p + 2 ≤ 2 ^ (2 * Tb n p) := by
    have := T_small n p
    have : 2 ^ Tb n p ≤ 2 ^ (2 * Tb n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have c1 := gridRadsC_cost_le (L := L n p) (m := fieldDeg n) (Z := Zg n p) (by unfold Zg; omega)
    (hTZ _ (by omega)) (hTZ _ (by omega))
  have hdim : ∀ i < J n, (dLs n).getD i 0 + (sLs n).getD (i + 1) 0 + L n p + 1 < 2 ^ Zg n p := by
    intro i hi
    rw [hd i hi, hs i hi]
    have h1 := dimR_le_N n (i := i) hi.le
    have h2 := s_le_N n (i + 1)
    have h3 := N_le_T n p
    have h4 := T_small n p
    have h5 : 2 ^ Tb n p * 4 ≤ 2 ^ (2 * Tb n p) := by
      rw [two_mul, pow_add]; exact Nat.mul_le_mul_left _ (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 2 ≤ Tb n p by omega)))
    exact hTZ _ (by omega)
  have c2 := regRadsC_cost_le (L := L n p) (Q := Q n p) (a := 2 ^ K₁ n p) (b := 2 ^ KW n p) (d₀ := d₀ n)
    (J := J n) (G := (Dig.gridD (L n p) (fieldDeg n)).rads) (sL := sLs n) (dL := dLs n) (Z := Zg n p)
    (one_le_Zg n p) (hTZ _ (by have := d0_lt n; omega)) (JZ_lt n p) hdim
  have c3 := prodC_cost_le (Z := Zr n p) (AddrP.regR n p) (regR_pos n p) (by
    rw [regR_prod]
    exact lt_of_le_of_lt (cRTop_leZ n p) (Nat.pow_lt_pow_right (by norm_num) (by unfold Zr; omega)))
  have c4 : cN (J n) 1 ≤ cg n p := cN_le_cB (JZ_lt n p) (Nat.one_lt_two_pow (by unfold Zg; omega))
  have hRl := regR_len n p
  have hc3 : (prodC (Dig.regRads (L n p) (fieldDeg n) (K₁ n p) (KW n p) (Q n p) (d₀ n) (s n) (J n))).cost ≤
      1458 * Tb n p ^ 3 * cB (Zr n p) := c3.trans (Nat.mul_le_mul_right _ hRl)
  have hg : L n p * (4 * Zg n p + 5 + fieldDeg n) + 4 * Zg n p + 3 + (4 * J n + 1) + 1 ≤ 2 ^ 17 * Tb n p ^ 2 := by
    have e1 : L n p * (4 * Zg n p + 5 + fieldDeg n) ≤ Tb n p * (48070 * Tb n p) :=
      Nat.mul_le_mul (by omega) (by unfold Zg; omega)
    have e2 : Tb n p * (48070 * Tb n p) = 48070 * Tb n p ^ 2 := by ring
    have e3 : Tb n p ≤ Tb n p ^ 2 := Nat.le_self_pow (by norm_num) _
    unfold Zg at *
    omega
  calc _ ≤ (L n p * (4 * Zg n p + 5 + fieldDeg n) + 4 * Zg n p + 3) * cg n p + ((4 * J n + 1) * cg n p +
        (1458 * Tb n p ^ 3 * cB (Zr n p) + cg n p)) := Nat.add_le_add c1 (Nat.add_le_add c2 (Nat.add_le_add hc3 c4))
    _ = (L n p * (4 * Zg n p + 5 + fieldDeg n) + 4 * Zg n p + 3 + (4 * J n + 1) + 1) * cg n p +
        1458 * Tb n p ^ 3 * cB (Zr n p) := by ring
    _ ≤ _ := by gcongr

/-! ### The bases of the levels -/

theorem b0_cost : (bLC (lvDs n p) (J n) 0).cost ≤ 3 * J n * cg n p := by
  have hT := Tb_ge n p
  exact bLC_cost_le (X500_lt n p) (one_le_Zg n p)
    (fun i => (lvDs_le n p i 45).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (fun i => (lvDs_le n p i 57).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (fun i l => by
      have h1 := lvDs_le n p i 45
      have h2 := lvDs_le n p i 57
      have h3 := (bLC_val_le n p i l).trans (minJ_le n p i)
      have a1 : 2 ^ (400 * Tb n p) ≤ 2 ^ (500 * Tb n p - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have a2 : 2 ^ (402 * Tb n p) ≤ 2 ^ (500 * Tb n p - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have a3 := pow_eq_four_mul (k := 500 * Tb n p) (by omega)
      omega)
    (J n) 0 (by have := JZ_lt n p; omega)

/-! ### The shared tables -/

theorem PW_le : PW n p ≤ 100 * Tb n p := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ := GateX.env n p
  have hU := U_le9 n p
  have hT := Tb_ge n p
  unfold PW GtC.Ks AngC.nS GtC.sF
  omega

theorem prec_ge : 7 ≤ prec n p := by unfold Prm.prec; omega

theorem pF_ge : 7 ≤ GtC.pF (bF n p) := by unfold GtC.pF; omega

/-- **The cost of the shared tables.** -/
theorem sh_cost : (shRC (shE.map (AE.eval [n, p, J n]))).cost ≤ 2 ^ 14 * Tb n p ^ 9 + 2 ^ 49 * Tb n p ^ 5 := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ := GateX.env n p
  have hU := U_le9 n p
  have hT := Tb_ge n p
  have hPW := PW_le n p
  simp only [shRC, shE_val, cost_bind, cost_pure, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
  have hT4 : 100 * Tb n p < Z0 n p := by
    unfold Z0
    have : Tb n p ^ 4 = Tb n p * Tb n p ^ 3 := by ring
    have : 101 ≤ Tb n p ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 5 ≤ Tb n p by omega) 3)
    nlinarith
  have c1 := powLC_cost n p (m := PW n p) (by omega)
  have hcb := cb_le n p
  have hZ1 := one_le_Zg n p
  have hmZ : ∀ x, x ≤ 9 * Tb n p → x < 2 ^ Zg n p := fun x hx => lt_Zg n p
    ((hx.trans (show 9 * Tb n p ≤ 2 ^ (4 * Tb n p) by
      have := T_small n p
      have : 2 ^ Tb n p ≤ 2 ^ (4 * Tb n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have c2 := rootsC_cost_le (prec := prec n p) (m := AngC.nS (bB n p)) (Z := Zg n p) (prec_ge n p) hZ1
    (hmZ _ (by unfold AngC.nS; omega))
  have c3 := rootsC_cost_le (prec := GtC.pF (bF n p)) (m := AngC.nS (bF n p)) (Z := Zg n p) (pF_ge n p) hZ1
    (hmZ _ (by unfold AngC.nS; omega))
  have hcH1 : cHA (prec n p) ≤ 2 ^ 32 * Tb n p ^ 3 := cHA_leT n p (by omega)
  have hcH2 : cHA (GtC.pF (bF n p)) ≤ 2 ^ 32 * Tb n p ^ 3 := cHA_leT n p (by unfold GtC.pF; omega)
  have hcB1 : cB (2 * prec n p + 5) ≤ 4 * (2 * 19 + 1) ^ 2 * Tb n p ^ 2 := cB_leT n p (by omega)
  have hcB2 : cB (2 * GtC.pF (bF n p) + 5) ≤ 4 * (2 * 39 + 1) ^ 2 * Tb n p ^ 2 := cB_leT n p (by unfold GtC.pF; omega)
  have hcg : cB (Zg n p) ≤ 2 ^ 32 * Tb n p ^ 2 := cg_le n p
  -- the roots of the angles
  have hr : ∀ {b m : ℕ}, m ≤ 9 * Tb n p → b ≤ 39 * Tb n p → cHA b ≤ 2 ^ 32 * Tb n p ^ 3 →
      cB (2 * b + 5) ≤ 4 * (2 * 79 + 1) ^ 2 * Tb n p ^ 2 →
      m * ((m + 3) * cHA b + 2 * ((b + 2) * cB (2 * b + 5)) + cB (Zg n p)) ≤ 2 ^ 48 * Tb n p ^ 5 := by
    intro b m hm hb h1 h2
    calc m * ((m + 3) * cHA b + 2 * ((b + 2) * cB (2 * b + 5)) + cB (Zg n p))
        ≤ (9 * Tb n p) * ((10 * Tb n p) * (2 ^ 32 * Tb n p ^ 3) +
            2 * ((40 * Tb n p) * (4 * (2 * 79 + 1) ^ 2 * Tb n p ^ 2)) + 2 ^ 32 * Tb n p ^ 2) := by
          gcongr <;> omega
      _ ≤ 2 ^ 48 * Tb n p ^ 5 := by
          have e : (9 * Tb n p) * ((10 * Tb n p) * (2 ^ 32 * Tb n p ^ 3) +
              2 * ((40 * Tb n p) * (4 * (2 * 79 + 1) ^ 2 * Tb n p ^ 2)) + 2 ^ 32 * Tb n p ^ 2) =
              90 * 2 ^ 32 * Tb n p ^ 5 + 72809280 * Tb n p ^ 4 + 9 * 2 ^ 32 * Tb n p ^ 3 := by ring
          rw [e]
          have : Tb n p ^ 4 ≤ Tb n p ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
          have : Tb n p ^ 3 ≤ Tb n p ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
          omega
  have r1 := hr (b := prec n p) (m := AngC.nS (bB n p)) (by unfold AngC.nS; omega) (by omega) hcH1
    (hcB1.trans (by gcongr; norm_num))
  have r2 := hr (b := GtC.pF (bF n p)) (m := AngC.nS (bF n p)) (by unfold AngC.nS; omega)
    (by unfold GtC.pF; omega) hcH2 (hcB2.trans (by gcongr; norm_num))
  have p1 : PW n p * (2 * cb n p) ≤ 2 ^ 14 * Tb n p ^ 9 := by
    calc PW n p * (2 * cb n p) ≤ (100 * Tb n p) * (2 * (2 ^ 6 * Tb n p ^ 8)) := by gcongr
      _ = 12800 * Tb n p ^ 9 := by ring
      _ ≤ 2 ^ 14 * Tb n p ^ 9 := by omega
  omega

/-! ### The numbers of the column and the erasure stages -/

theorem wc_cost : (evalLC [n, p, J n] wcE).cost ≤ 804 * og n p := by
  have h := aeG_cost n p (atoms0 n p) wcE_wfG wcE_mxG
  rwa [wcE_opsG] at h

theorem rg_cost : (evalLC [n, p, J n] rgE).cost ≤ 544 * og n p := by
  have h := aeG_cost n p (atoms0 n p) rgE_wfG rgE_mxG
  rwa [rgE_opsG] at h

theorem shE_cost : (evalLC [n, p, J n] shE).cost ≤ 201 * og n p := by
  have h := aeG_cost n p (atoms0 n p) shE_wfG shE_mxG
  rwa [shE_opsG] at h

theorem bZ_ge : 7 ≤ Bin.PrmB.bZ n p := by unfold Bin.PrmB.bZ; omega

theorem wz_cost : (rootNumC (Bin.PrmB.bZ n p) (estar (L n p))).cost ≤ 2 ^ 41 * Tb n p ^ 4 := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ := GateX.env n p
  have hU := U_le9 n p
  have hT := Tb_ge n p
  have h := rootNumC_cost_le (b := Bin.PrmB.bZ n p) (K := estar (L n p)) (bZ_ge n p)
  have h1 := cHA_leT n p (b := Bin.PrmB.bZ n p) (by omega)
  have h2 := cB_leT n p (Z := 2 * Bin.PrmB.bZ n p + 5) (c := 61) (by omega)
  calc _ ≤ estar (L n p) * cHA _ + 2 * ((_ + 2) * cB _) := h
    _ ≤ (9 * Tb n p) * (2 ^ 32 * Tb n p ^ 3) + 2 * ((31 * Tb n p) * (4 * (2 * 61 + 1) ^ 2 * Tb n p ^ 2)) := by
        gcongr <;> omega
    _ ≤ 2 ^ 41 * Tb n p ^ 4 := by
        have e1 : (9 * Tb n p) * (2 ^ 32 * Tb n p ^ 3) = 9 * 2 ^ 32 * Tb n p ^ 4 := by ring
        have e2 : 2 * ((31 * Tb n p) * (4 * (2 * 61 + 1) ^ 2 * Tb n p ^ 2)) = 3751992 * Tb n p ^ 3 := by ring
        have : Tb n p ^ 3 ≤ Tb n p ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        rw [e1, e2]
        omega

/-! ### The terminal stage -/

theorem shVR_pw_le (i : ℕ) : ((shVR n p).pw.getD i 0).natAbs ≤ Mg n p :=
  getDz_le_of (powL_natAbs (pow_le_Mg n p (by have := PW_le n p; omega))) i

theorem tabTC_le (t i : ℕ) : (tabTC (shVR n p) t i).natAbs ≤ Mg n p := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ := GateX.env n p
  have hU := U_le9 n p
  have hT := Tb_ge n p
  match t with
  | 0 => exact shVR_pw_le n p i
  | 1 => exact getDz_le_of (rreL_natAbs (prec_ge n p) (pow_le_Mg n p (by omega))) i
  | 2 => exact getDz_le_of (rimL_natAbs (prec_ge n p) (pow_le_Mg n p (by omega))) i
  | 3 => exact getDz_le_of (rreL_natAbs (pF_ge n p) (pow_le_Mg n p (by unfold GtC.pF; omega))) i
  | 4 => exact getDz_le_of (rimL_natAbs (pF_ge n p) (pow_le_Mg n p (by unfold GtC.pF; omega))) i
  | _ + 5 => simp [tabTC]

theorem termOps_le : GenS.termOpsR (AddrT.T n p) ≤ 2 ^ 27 * Tb n p ^ 2 := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ := GateX.env n p
  have hN := one_le_N n
  have hT := one_le_T n p
  have hd : PB (2 ^ n) (Tb n p) 255 0 0 (AddrT.T n p).d := pb_const (by have := d0_lt n; show d₀ n ≤ 255; omega)
  have hb := pbT n p _ hbB
  have hq := pbT n p _ hqQ
  have hf := pbT n p _ hbF
  have h1 := pbT n p _ hK₁
  have h2 := pbT n p _ hK₂
  have h3 := pbT n p _ hKh
  have c : ∀ k, PB (2 ^ n) (Tb n p) k 0 0 k := fun k => pb_const le_rfl
  have h := pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT
    (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (c 19889) (pb_mul (c 6363) hd))
      (pb_mul (c 1240) (pb_pow hd 2))) (pb_mul (c 1220) hb)) (pb_mul (c 48) (pb_pow hb 2)))
      (pb_mul (c 292) hq)) (pb_mul (c 12) (pb_pow hq 2))) (pb_mul (c 3148) hf)) (pb_mul (c 96) (pb_pow hf 2)))
    (pb_mul (c 30) h1)) (pb_mul (c 42) h2)) (pb_mul (c 36) h3)
  unfold GenS.termOpsR
  have h' := pb_fin (c' := 2 ^ 27) (a' := 0) (b' := 2) hN hT h (by norm_num) (by norm_num) (by norm_num)
  simp only [pow_zero, one_mul] at h'
  exact h'

/-- **The cost of the terminal stage.** -/
theorem stageT_cost : (stageTR (aT n p) (gls n p) (AddrT.b0 n p) (shVR n p)).cost ≤
    6101 * og n p + 2 ^ 28 * Tb n p ^ 2 * cg n p := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ := GateX.env n p
  have hU := U_le9 n p
  have hT := Tb_ge n p
  simp only [stageTR, cost_bind, cost_pure, evalLC_val, termPE_val, termBE_val, termNE_val, Nat.add_zero]
  have c1 : (evalLC (aT n p) termPE).cost ≤ 536 * og n p := by
    have h := aeG_cost n p (atomsT n p) termPE_wfG termPE_mxG; rwa [termPE_opsG] at h
  have c2 : (evalLC (aT n p) termBE).cost ≤ 4644 * og n p := by
    have h := aeG_cost n p (atomsT n p) termBE_wfG termBE_mxG; rwa [termBE_opsG] at h
  have c3 : (evalLC (aT n p) termNE).cost ≤ 921 * og n p := by
    have h := aeG_cost n p (atomsT n p) termNE_wfG termNE_mxG; rwa [termNE_opsG] at h
  have hP : ∀ x ∈ GenS.prmTP n p, x ≤ Mg n p := by
    rw [← termPE_val]; exact mem_le_of_getD (aeG_le n p (atomsT n p) termPE_KG)
  have hB : ∀ x ∈ GenS.prmTB n p, x ≤ Mg n p := by
    rw [← termBE_val]; exact mem_le_of_getD (aeG_le n p (atomsT n p) termBE_KG)
  have hM2 : 63 * Mg n p ^ 2 < 2 ^ Zg n p :=
    lt_of_le_of_lt (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (one_le_Mg n p) (by norm_num)))
      (Mg_pow6 n p)
  have c4 := GenS.progTC_cost_le (one_le_Mg n p) (GenS.envL_bnd hP fun _ i => shVR_pw_le n p i)
    (GenS.envL_bnd hB (tabTC_le n p)) (one_le_Zg n p) hM2
  have hK2 : 39 + 24 * K₁ n p + 3 * K₁ n p ^ 2 + GenS.termOpsR (AddrT.T n p) ≤ 2 ^ 28 * Tb n p ^ 2 := by
    have := termOps_le n p
    have hK : K₁ n p ≤ 9 * Tb n p := by omega
    have : K₁ n p ^ 2 ≤ 81 * Tb n p ^ 2 := by
      calc K₁ n p ^ 2 ≤ (9 * Tb n p) ^ 2 := Nat.pow_le_pow_left hK 2
        _ = 81 * Tb n p ^ 2 := by ring
    have : Tb n p ≤ Tb n p ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have c4' := c4.trans (Nat.mul_le_mul_right _ hK2)
  have e : cB (Zg n p) = cg n p := rfl
  rw [e] at c4'
  omega

end PrmC

end Gen

end LinearQuerySynthesis
