import LinearQuerySynthesis.Consistency.UniformQGen.D3.Statements

/-!
# Theorem A.1 generation clauses from Theorem A.2

* `refined_width_le_qA1`: the refined wire bound `2^32 (J + 1)((n + 1) L + n + p + 1)` is at most
  `2^45 qA1 n p`.
* `goodA2_goodA1_pf`: proves `GoodA2 n p o → GoodA1 n p o`
  with standard axioms only.
* `thm_main_gen_of`: derives `UniformQGen GoodA1` from `UniformQGen GoodA2`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

/-- The refined wire bound is within `2^45 qA1 n p`. -/
theorem refined_width_le_qA1 (n p : ℕ) :
    2 ^ 32 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ≤
      2 ^ 45 * qA1 n p := by
  unfold qA1
  have hJ := Prm.J_le n
  have hcJ : Prm.cJ n ≤ 8 + Nat.clog 2 (n + 1) := by
    unfold Prm.cJ
    apply Nat.clog_le_of_le_pow
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) _
    rw [pow_add]
    omega
  have hL : Prm.L n p ≤ 18 * ellN n p := by
    unfold Prm.L ellN
    have : (p + 10 + Prm.cJ n) / 2 ≤ p + 10 + Prm.cJ n := Nat.div_le_self _ _
    omega
  have hl1 : 1 ≤ ellN n p := by unfold ellN; omega
  have hlam : 1 ≤ Nat.clog 2 (ellN n p + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨l, hl⟩ : ∃ l, ellN n p = l := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.clog 2 (ellN n p + 1) = m := ⟨_, rfl⟩
  have hp : n + p + 1 ≤ (n + 1) * l := by
    have : p + 1 ≤ l := by rw [← hl]; unfold ellN; omega
    nlinarith
  rw [hm] at hlam ⊢
  rw [hl] at hL hl1 ⊢
  have h1 : (n + 1) * Prm.L n p + (n + p + 1) ≤ 19 * ((n + 1) * l) := by
    have := Nat.mul_le_mul_left (n + 1) hL
    nlinarith
  have h2 : (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) ≤
      180 * (n + 1) * (19 * ((n + 1) * l)) := Nat.mul_le_mul (by omega) h1
  have h3 : n + 1 ≤ 2 * (n + m) := by omega
  have h4 : 180 * (n + 1) * (19 * ((n + 1) * l)) ≤ 6840 * ((n + 1) * l * (n + m)) := by
    have := Nat.mul_le_mul_left ((n + 1) * l) h3
    nlinarith
  have h5 := Nat.mul_le_mul_left (2 ^ 32) (h2.trans h4)
  refine h5.trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by norm_num)

/-- **The clauses of Theorem A.2 imply those of Theorem A.1 (`goodA2_goodA1_pf`)**: `GoodA2 n p o → GoodA1 n p o`. -/
theorem goodA2_goodA1_pf (n p : ℕ) (o : QOut) (h : GoodA2 n p o) : GoodA1 n p o := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, eR, ν,
    hν, hlt3, hlt, hw0, hw3, hops, hops3, hdata, haddr, hrespW,
    hlk0, hlk, hg, hq, hlk30, -, hg3, hq3, hmem3, hsel, hresp, hlook, hU⟩ := h
  have hw := refined_width_le_qA1 n p
  have haw : OW.width n p (rCh n p) ≤ Fintype.card (CW W (OW.KM n p (rCh n p)) A) := by
    simpa using Fintype.card_le_of_embedding aw
  obtain ⟨m, hm⟩ : ∃ m, n + p + 1 = m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hJ1 : Prm.J n + 1 ≤ 180 * m := by have := Prm.J_le n; omega
  have hcl : Nat.clog 2 (n + 1) ≤ n :=
    Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := n); omega)
  have hcJ : Prm.cJ n ≤ 8 + Nat.clog 2 (n + 1) := by
    unfold Prm.cJ
    apply Nat.clog_le_of_le_pow
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) _
    rw [pow_add]
    have := Prm.J_le n
    omega
  have hL : Prm.L n p ≤ 18 * m := by
    unfold Prm.L
    have : (p + 10 + Prm.cJ n) / 2 ≤ p + 10 + Prm.cJ n := Nat.div_le_self _ _
    omega
  have hmm : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
  have hm23 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm1 (by norm_num)
  have hB : (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) ≤ 3420 * m ^ 3 := by
    have h1 : (n + 1) * Prm.L n p ≤ m * (18 * m) := Nat.mul_le_mul (by omega) hL
    have e1 : m * (18 * m) = 18 * m ^ 2 := by ring
    have h2 : (n + 1) * Prm.L n p + (n + p + 1) ≤ 19 * m ^ 2 := by omega
    have h3 := Nat.mul_le_mul hJ1 h2
    have e2 : 180 * m * (19 * m ^ 2) = 3420 * m ^ 3 := by ring
    omega
  have hR : rCh n p * Nat.clog 2 (Prm.L n p + 1) ≤ 2286 * m ^ 2 := by
    have h1 : rCh n p ≤ 127 * m := by have := rCh_le n p; omega
    have h2 : Nat.clog 2 (Prm.L n p + 1) ≤ 18 * m :=
      (Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := Prm.L n p); omega)).trans hL
    have h3 := Nat.mul_le_mul h1 h2
    have e : 127 * m * (18 * m) = 2286 * m ^ 2 := by ring
    omega
  obtain ⟨B, hBe⟩ : ∃ B, (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) = B := ⟨_, rfl⟩
  obtain ⟨R, hRe⟩ : ∃ R, rCh n p * Nat.clog 2 (Prm.L n p + 1) = R := ⟨_, rfl⟩
  obtain ⟨Q, hQe⟩ : ∃ Q, qA1 n p = Q := ⟨_, rfl⟩
  rw [hBe] at hB hg hq hg3 hq3 hw
  rw [hRe] at hR hg hg3
  rw [hQe] at hw
  obtain ⟨M2, hM2⟩ : ∃ M2, m ^ 2 = M2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M3, m ^ 3 = M3 := ⟨_, rfl⟩
  rw [hM2] at hR hm23
  rw [hM3] at hB hm23
  have e32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have e34 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
  have e45 : (2 : ℕ) ^ 45 = 35184372088832 := by norm_num
  have e47 : (2 : ℕ) ^ 47 = 140737488355328 := by norm_num
  have e50 : (2 : ℕ) ^ 50 = 1125899906842624 := by norm_num
  have e52 : (2 : ℕ) ^ 52 = 4503599627370496 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  rw [e32] at hq hw
  rw [e34] at hq3
  rw [e45] at hw
  rw [e50] at hg
  rw [e52] at hg3
  have hG : EOps.gates os ≤ 2 ^ 64 * (n + p + 1) ^ 3 := by rw [hm, hM3, e64]; omega
  have hG3 : EOps.gates (amp3OpsP dW eR os) ≤ 2 ^ 64 * (n + p + 1) ^ 3 := by
    rw [hm, hM3, e64]; omega
  have hC : Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 45 * qA1 n p := by
    rw [hQe, e45]; omega
  have hC3 : Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 47 * qA1 n p := by
    rw [hQe, e47]; omega
  have hWd : OW.width n p (rCh n p) ≤ 2 ^ 45 * qA1 n p := by rw [hQe, e45]; omega
  have hlk3 : EOps.looks (amp3OpsP dW eR os) = 3 * EOps.looks os := by rw [hlk30, hlk0]; ring
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, eR, ν,
    hν, hlt3, hlt, hw0, hw3, hops, hops3, hdata, haddr, hrespW,
    hlk, hlk3, hG, hG3, hC, hC3, hWd, hmem3, hsel, hresp, hlook, fun U Uin hUin => ?_⟩
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := hU U Uin hUin
  exact ⟨h1, h2, h4, h5, h6⟩

/-- **Theorem A.1 generation from Theorem A.2 generation.** -/
theorem thm_main_gen_of (h : UniformQGen GoodA2) : UniformQGen GoodA1 :=
  h.mono goodA2_goodA1_pf

end GenA2

end RS

end Refined

end LinearQuerySynthesis

