import LinearQuerySynthesis.Consistency.WireEvaluation

/-!
# Theorem A.1 Boolean-size and one-bit-cost clauses for the oracle of Theorem A.2

Both clauses follow, for every `n` and `p`, from the existing size bound `WireM.oracleCircW_gates_le`
(terms `U² N³`, `V¹³ N²`, with `U, V = O(n + p + 1)` at the precision `rCh`) and the evaluation bound
`BitEval.wireEval_cost` (`A (2v + 2) + G (6v + 8)`, `v = 3 + ⌈log₂(A + G + 1)⌉`); no new construction
is needed. The stronger forms proved first: `O(N³ (n + p + 1)¹³)` gates and `O(N³ (n + p + 1)¹⁴)`
indexed bit operations. The time to compile `f` is bounded by `IBC.compileA1_time`.

The only hypothesis is `AddrP.Adm n p U_in`, which is the input promise of Theorem A.1 as used in
`thm_main_elementary` (a unitary `U` within `2^{-800(n+p+1)}` entrywise).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace BitEval

open SLC Gen Exec RandomSubcubic Bin

/-- The envelope `U` at the precision `rCh` is at most `49346 (n + p + 1)`. -/
theorem A1_U_le (n p : ℕ) : GateX.U n p ≤ 49346 * (n + p + 1) := by
  show 16384 * (n + p + 1) ≤ _
  omega

/-- The envelope `V = U + rCh` is at most `49346 (n + p + 1)`. -/
theorem A1_V_le (n p : ℕ) : WireM.V n p (RS.rCh n p) ≤ 49346 * (n + p + 1) := by
  have e : WireM.V n p (RS.rCh n p) =
      16384 * (n + p + 1) + (p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1))) := rfl
  have hcl : Nat.clog 2 (16384 * (n + p + 1)) ≤ 16384 * (n + p + 1) :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  omega

/-- **The Boolean circuit of the queried oracle has `O(N³ (n + p + 1)¹³)` gates**, for every `n` and
`p`, at the precision `rCh n p` of the channel theorems. -/
theorem A1_gates_cube :
    ∃ C : ℕ, ∀ (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      AddrP.Adm n p Uin →
      (WireM.oracleCircW n p (RS.rCh n p) Uin).gates.length ≤
        C * ((2 ^ n) ^ 3 * (n + p + 1) ^ 13) := by
  refine ⟨2 ^ 36 * 49346 ^ 13, fun n p Uin hA => ?_⟩
  have h0 := WireM.oracleCircW_gates_le (r := RS.rCh n p) hA
  have hU := A1_U_le n p
  have hV := A1_V_le n p
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ n = N := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, 49346 * (n + p + 1) = X := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, GateX.U n p = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, WireM.V n p (RS.rCh n p) = v := ⟨_, rfl⟩
  rw [hN, hu, hv] at h0
  rw [hX, hu] at hU
  rw [hX, hv] at hV
  have hN1 : 1 ≤ N := by rw [← hN]; exact Nat.one_le_two_pow
  have hX1 : 1 ≤ X := by omega
  have pw : ∀ {y k : ℕ}, y ≤ X → k ≤ 13 → y ^ k ≤ X ^ 13 := fun hy hk =>
    (Nat.pow_le_pow_left hy _).trans (Nat.pow_le_pow_right hX1 hk)
  have hN2 : N * N ≤ N ^ 3 := by
    rw [← pow_two]; exact Nat.pow_le_pow_right hN1 (by norm_num)
  have hN3 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ hN1
  have hX13 : 1 ≤ X ^ 13 := Nat.one_le_pow _ _ hX1
  obtain ⟨M, hM⟩ : ∃ M, X ^ 13 * N ^ 3 = M := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [← hM]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have t1 : u ^ 2 * N ^ 3 ≤ M := by rw [← hM]; exact Nat.mul_le_mul_right _ (pw hU (by norm_num))
  have t2 : u ^ 6 * (N * N) ≤ M := by rw [← hM]; exact Nat.mul_le_mul (pw hU (by norm_num)) hN2
  have t3 : v ^ 6 ≤ M := by rw [← hM]; exact (pw hV (by norm_num)).trans (Nat.le_mul_of_pos_right _ hN3)
  have t4 : v ^ 7 * (N * N) ≤ M := by rw [← hM]; exact Nat.mul_le_mul (pw hV (by norm_num)) hN2
  have t5 : v ^ 13 * (N * N) ≤ M := by rw [← hM]; exact Nat.mul_le_mul (pw hV (by norm_num)) hN2
  have t6 : v ^ 4 * (N * N) ≤ M := by rw [← hM]; exact Nat.mul_le_mul (pw hV (by norm_num)) hN2
  have hsum : (WireM.oracleCircW n p (RS.rCh n p) Uin).gates.length ≤ 2 ^ 36 * M := by
    have e36 : (2 : ℕ) ^ 36 = 68719476736 := by norm_num
    rw [e36]
    omega
  have eM : M = 49346 ^ 13 * (N ^ 3 * (n + p + 1) ^ 13) := by
    rw [← hM, ← hX, mul_pow]; ring
  rw [eM] at hsum
  calc (WireM.oracleCircW n p (RS.rCh n p) Uin).gates.length
      ≤ 2 ^ 36 * (49346 ^ 13 * (N ^ 3 * (n + p + 1) ^ 13)) := hsum
    _ = 2 ^ 36 * 49346 ^ 13 * ((2 ^ n) ^ 3 * (n + p + 1) ^ 13) := by rw [hN]; ring

/-- **The evaluation of one bit of the queried oracle costs `O(N³ (n + p + 1)¹⁴)` indexed bit
operations**, for every `n` and `p`, at the precision `rCh n p`. -/
theorem A1_eval_cube :
    ∃ C : ℕ, ∀ (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      AddrP.Adm n p Uin → ∀ a : Fin (OW.width n p (RS.rCh n p)) → ZMod 2,
        (wireEval n p (RS.rCh n p) Uin a).cost ≤ C * ((2 ^ n) ^ 3 * (n + p + 1) ^ 14) := by
  obtain ⟨CG, hCG⟩ := A1_gates_cube
  obtain ⟨CA, hCA⟩ : ∃ CA : ℕ, CA = 19 * 49346 ^ 4 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = CA + CG + 20 := ⟨_, rfl⟩
  refine ⟨8 * (CA + CG + 4) * K, fun n p Uin hA a => (wireEval_cost hA a).trans ?_⟩
  have hG := hCG n p Uin hA
  have hb1 : 1 ≤ n + p + 1 := by omega
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  obtain ⟨m, hm⟩ : ∃ m, (2 ^ n) ^ 3 * (n + p + 1) ^ 13 = m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [← hm]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [hm] at hG
  -- the address bits
  have hA' : OW.width n p (RS.rCh n p) ≤ CA * m := by
    have h4 : (n + p + 1) ^ 4 ≤ m := by
      rw [← hm]
      calc (n + p + 1) ^ 4 ≤ (n + p + 1) ^ 13 := Nat.pow_le_pow_right hb1 (by norm_num)
        _ ≤ (2 ^ n) ^ 3 * (n + p + 1) ^ 13 :=
          Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hN1)
    calc OW.width n p (RS.rCh n p) ≤ 19 * WireM.V n p (RS.rCh n p) ^ 4 := WireM.widthW_le n p _
      _ ≤ 19 * (49346 * (n + p + 1)) ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (A1_V_le n p) 4)
      _ = CA * (n + p + 1) ^ 4 := by rw [hCA]; ring
      _ ≤ CA * m := Nat.mul_le_mul_left _ h4
  have hAG : OW.width n p (RS.rCh n p) +
      (WireM.oracleCircW n p (RS.rCh n p) Uin).gates.length + 4 ≤ (CA + CG + 4) * m := by
    have e1 : (CA + CG + 4) * m = CA * m + CG * m + 4 * m := by ring
    omega
  -- the field width
  have hmexp : m ≤ 2 ^ (3 * n + 13 * (n + p + 1)) := by
    rw [← hm, pow_add, pow_mul', pow_mul']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 13)
  have hC : CA + CG + 4 ≤ 2 ^ (CA + CG + 4) := (Nat.lt_two_pow_self).le
  have hpow : OW.width n p (RS.rCh n p) +
      (WireM.oracleCircW n p (RS.rCh n p) Uin).gates.length + 1 ≤
        2 ^ (CA + CG + 4 + (3 * n + 13 * (n + p + 1))) := by
    calc OW.width n p (RS.rCh n p) + (WireM.oracleCircW n p (RS.rCh n p) Uin).gates.length + 1
        ≤ (CA + CG + 4) * m := by omega
      _ ≤ 2 ^ (CA + CG + 4) * 2 ^ (3 * n + 13 * (n + p + 1)) := Nat.mul_le_mul hC hmexp
      _ = 2 ^ (CA + CG + 4 + (3 * n + 13 * (n + p + 1))) := (pow_add 2 _ _).symm
  have hcl := Nat.clog_le_of_le_pow hpow
  have hKb : K * (n + p + 1) = (CA + CG + 20) * n + (CA + CG + 20) * p + (CA + CG + 20) := by
    rw [hK]; ring
  have hw : wireWidth n p (RS.rCh n p) Uin ≤ K * (n + p + 1) := by
    unfold wireWidth EvaluateBit.width
    have : 16 * n + 13 * p ≤ (CA + CG + 20) * n + (CA + CG + 20) * p :=
      Nat.add_le_add (Nat.mul_le_mul_right n (by omega)) (Nat.mul_le_mul_right p (by omega))
    omega
  set A := OW.width n p (RS.rCh n p)
  set G := (WireM.oracleCircW n p (RS.rCh n p) Uin).gates.length
  set v := wireWidth n p (RS.rCh n p) Uin
  have hK1 : 1 ≤ K := by omega
  have e1' : A * (2 * v + 2) + G * (6 * v + 8) ≤ (A + G + 4) * (6 * v + 8) := by nlinarith
  have e2 : 6 * v + 8 ≤ 8 * (K * (n + p + 1)) := by
    have : 1 ≤ K * (n + p + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  calc A * (2 * v + 2) + G * (6 * v + 8) ≤ (A + G + 4) * (6 * v + 8) := e1'
    _ ≤ ((CA + CG + 4) * m) * (8 * (K * (n + p + 1))) := Nat.mul_le_mul hAG e2
    _ = 8 * (CA + CG + 4) * K * ((2 ^ n) ^ 3 * (n + p + 1) ^ 14) := by rw [← hm]; ring

/-- **Theorem A.1, the Boolean circuit size and the cost of evaluating one bit**
(`oracle_synthesis_10-12-26.tex:861`: "The time to compile $f$, its Boolean circuit size and the cost
of evaluating one bit are each bounded by $N^4\poly(n+p)$ bit operations or gates, as appropriate.")
for the function `f = OW.oracleBitWire n p (rCh n p) U_in` queried by the circuit of
`RS.thm_main_elementary`: its Boolean circuit `WireM.oracleCircW` computes `f` at every address and has
at most `C N⁴ (n + p + 1)^k` gates, and the indexed evaluator `wireEval` returns `f(a)` at a cost of at
most `C N⁴ (n + p + 1)^k` bit operations (with `k = 14`; the proof gives `N³`). Hypothesis: the input
promise `AddrP.Adm` of Theorem A.1. Compilation time is bounded by `IBC.compileA1_time`. -/
theorem thm_main_size_bitcost :
    ∃ C k : ℕ, ∀ (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      AddrP.Adm n p Uin →
      (∀ a, (WireM.oracleCircW n p (RS.rCh n p) Uin).eval a = OW.oracleBitWire n p (RS.rCh n p) Uin a) ∧
      (WireM.oracleCircW n p (RS.rCh n p) Uin).gates.length ≤ C * ((2 ^ n) ^ 4 * (n + p + 1) ^ k) ∧
      ∀ a : Fin (OW.width n p (RS.rCh n p)) → ZMod 2,
        (wireEval n p (RS.rCh n p) Uin a).val = OW.oracleBitWire n p (RS.rCh n p) Uin a ∧
        (wireEval n p (RS.rCh n p) Uin a).cost ≤ C * ((2 ^ n) ^ 4 * (n + p + 1) ^ k) := by
  obtain ⟨CG, hCG⟩ := A1_gates_cube
  obtain ⟨CE, hCE⟩ := A1_eval_cube
  refine ⟨CG + CE, 14, fun n p Uin hA => ⟨fun a => WireM.oracleCircW_bit a hA, ?_, fun a =>
    ⟨wireEval_val hA a, ?_⟩⟩⟩
  · have hN : (2 ^ n) ^ 3 ≤ (2 ^ n) ^ 4 := Nat.pow_le_pow_right Nat.one_le_two_pow (by norm_num)
    have hb : (n + p + 1) ^ 13 ≤ (n + p + 1) ^ 14 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc (WireM.oracleCircW n p (RS.rCh n p) Uin).gates.length
        ≤ CG * ((2 ^ n) ^ 3 * (n + p + 1) ^ 13) := hCG n p Uin hA
      _ ≤ CG * ((2 ^ n) ^ 4 * (n + p + 1) ^ 14) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hN hb)
      _ ≤ (CG + CE) * ((2 ^ n) ^ 4 * (n + p + 1) ^ 14) := Nat.mul_le_mul_right _ (by omega)
  · have hN : (2 ^ n) ^ 3 ≤ (2 ^ n) ^ 4 := Nat.pow_le_pow_right Nat.one_le_two_pow (by norm_num)
    calc (wireEval n p (RS.rCh n p) Uin a).cost ≤ CE * ((2 ^ n) ^ 3 * (n + p + 1) ^ 14) :=
          hCE n p Uin hA a
      _ ≤ CE * ((2 ^ n) ^ 4 * (n + p + 1) ^ 14) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hN)
      _ ≤ (CG + CE) * ((2 ^ n) ^ 4 * (n + p + 1) ^ 14) := Nat.mul_le_mul_right _ (by omega)

end BitEval

end Refined

end LinearQuerySynthesis

