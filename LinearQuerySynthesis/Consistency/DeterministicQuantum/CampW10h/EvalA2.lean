import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements

/-! Supporting definitions and lemmas (`SA2_pos`, `evalA2_fit`, `evalA2_spec`, `width_le_SA2`, `SA2_le_pow`, `fieldWidth_le`, ...). -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace WireS

/-- The size bound `S` of Eq. (A.9) is positive. -/
theorem SA2_pos (n p : ℕ) : 0 < IBC.SA2 n p := by
  unfold IBC.SA2
  positivity

end WireS

namespace BitEval

open SLC Gen Exec RandomSubcubic Bin

/-! ### The indexed evaluator of a well-formed circuit -/

/-- The inputs and the gates of a circuit fit in a field of its serialisation. -/
theorem evalA2_fit {k : ℕ} (C : BCirc k) :
    k + C.gates.length < 2 ^ EvaluateBit.width k C.gates.length := by
  have hh := Nat.le_pow_clog (by decide : 1 < 2) (k + C.gates.length + 1)
  have hm : 2 ^ Nat.clog 2 (k + C.gates.length + 1) ≤ 2 ^ EvaluateBit.width k C.gates.length :=
    Nat.pow_le_pow_right (by decide) (by unfold EvaluateBit.width; omega)
  omega

/-- **The indexed evaluator of a well-formed circuit** whose output is its last wire returns the
value of the circuit, at a cost of at most `A (2 w + 2) + G (6 w + 8)` indexed bit operations. -/
theorem evalA2_spec {k : ℕ} (C : BCirc k) (hwf : WF k C.gates)
    (hout : C.out = k + C.gates.length - 1) (hG : 0 < C.gates.length) (a : Fin k → ZMod 2) :
    (evalA2 C a).val = C.eval a ∧
      (evalA2 C a).cost ≤ k * (2 * EvaluateBit.width k C.gates.length + 2) +
        C.gates.length * (6 * EvaluateBit.width k C.gates.length + 8) := by
  have hfit := evalA2_fit C
  have hv3 : 3 ≤ EvaluateBit.width k C.gates.length := by unfold EvaluateBit.width; omega
  have hv : 2 < 2 ^ EvaluateBit.width k C.gates.length :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hv3)
  have hreads : ∀ g ∈ C.gates, g.Reads (2 ^ EvaluateBit.width k C.gates.length) := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    exact reads_mono (hwf j hj) (by omega)
  obtain ⟨h1, h2⟩ := evalBits_spec (EvaluateBit.width k C.gates.length) (List.ofFn a) C.gates
    (by rw [List.length_ofFn]; exact hfit) hreads hv hG
  refine ⟨?_, ?_⟩
  · unfold evalA2
    rw [h1, run_inputs, List.length_ofFn, BCirc.eval, hout]
  · unfold evalA2
    rw [List.length_ofFn] at h2
    exact h2

/-! ### The address width and the field width against `S` and `v` -/

/-- **The address of the queried oracle has at most `2^51 S` bits** (`n ≥ 1`). -/
theorem width_le_SA2 (n p : ℕ) (hn : 1 ≤ n) :
    OW.width n p (RS.rCh n p) ≤ 2 ^ 51 * IBC.SA2 n p := by
  have hK := RS.KM_le n p (RS.rCh n p)
  have hA := RS.addrW_le n p (RS.rCh n p)
  have hg := GateX.bgrid_le (n := n) (p := p)
  have hJ := Prm.J_le n
  have hVe : WireM.V n p (RS.rCh n p) =
      16384 * (n + p + 1) + (p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1))) := rfl
  have hcl : Nat.clog 2 (16384 * (n + p + 1)) ≤ 16384 * (n + p + 1) :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hUe : GateX.U n p = 16384 * (n + p + 1) := rfl
  have hV : WireM.V n p (RS.rCh n p) ≤ 49250 * (n + p + 1) := by rw [hVe]; omega
  -- the grid words
  have hU3 : GateX.U n p ≤ GateX.U n p * (GateX.U n p * GateX.U n p) :=
    Nat.le_mul_of_pos_right _ (by rw [hUe]; positivity)
  have eU : GateX.U n p * (GateX.U n p * GateX.U n p) = 4398046511104 * (n + p + 1) ^ 3 := by
    rw [hUe]; ring
  have hgW : OW.gW n p ≤ 2 * (4398046511104 * (n + p + 1) ^ 3) := by
    show bgridBits (Prm.L n p) (fieldDeg n) ≤ _
    omega
  have hJg : Prm.J n * OW.gW n p ≤ (180 * n) * (2 * (4398046511104 * (n + p + 1) ^ 3)) :=
    Nat.mul_le_mul hJ hgW
  have e2 : (180 * n) * (2 * (4398046511104 * (n + p + 1) ^ 3)) =
      1583296743997440 * (n * (n + p + 1) ^ 3) := by ring
  rw [e2] at hJg
  -- `n (n + p + 1)³ ≤ S`
  have hn2 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hnX : n * (n + p + 1) ≤ (2 ^ n) ^ 2 * (2 ^ n + p) := by
    have h3 : n ≤ (2 ^ n) ^ 2 := by
      have : 2 ^ n ≤ (2 ^ n) ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
    exact Nat.mul_le_mul h3 (by omega)
  have key : n * (n + p + 1) ^ 3 ≤ IBC.SA2 n p := by
    calc n * (n + p + 1) ^ 3 = (n * (n + p + 1)) * (n + p + 1) ^ 2 := by ring
      _ ≤ ((2 ^ n) ^ 2 * (2 ^ n + p)) * (n + p + 1) ^ 2 := Nat.mul_le_mul_right _ hnX
      _ = IBC.SA2 n p := rfl
  have hX3 : n + p + 1 ≤ n * (n + p + 1) ^ 3 := by
    have h1 : n + p + 1 ≤ (n + p + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (n + p + 1) ^ 3 ≤ n * (n + p + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  show OW.KM n p (RS.rCh n p) + (OW.jW n + 3 + OW.locW n p + Prm.J n * OW.gW n p) ≤
    2 ^ 51 * IBC.SA2 n p
  have e51 : (2 : ℕ) ^ 51 = 2251799813685248 := by norm_num
  rw [e51]
  omega

/-- The size bound `S` is at most `2^{3n + 3⌈log₂(n+p+3)⌉}`. -/
theorem SA2_le_pow (n p : ℕ) :
    IBC.SA2 n p ≤ 2 ^ (3 * n + 3 * Nat.clog 2 (n + p + 3)) := by
  set m := Nat.clog 2 (n + p + 3) with hm
  have hle : n + p + 3 ≤ 2 ^ m := Nat.le_pow_clog (by decide) _
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h1 : 2 ^ n + p ≤ 2 ^ n * 2 ^ m := by
    have a1 : p ≤ 2 ^ n * p := Nat.le_mul_of_pos_left _ (by omega)
    have a2 : 2 ^ n * (p + 1) ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_left _ (by omega)
    have a3 : 2 ^ n * (p + 1) = 2 ^ n * p + 2 ^ n := by ring
    omega
  have h2 : (n + p + 1) ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc IBC.SA2 n p = (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2 := rfl
    _ ≤ (2 ^ n) ^ 2 * (2 ^ n * 2 ^ m) * (2 ^ m) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = 2 ^ (3 * n + 3 * m) := by ring

/-- **The field width of the serialisation is `O(v)`**: if `A + G + 1 ≤ c S` then
`3 + ⌈log₂(A + G + 1)⌉ ≤ (c + 3) v`. -/
theorem fieldWidth_le (n p A G c : ℕ) (h : A + G + 1 ≤ c * IBC.SA2 n p) :
    EvaluateBit.width A G ≤ (c + 3) * IBC.vA2 n p := by
  set m := Nat.clog 2 (n + p + 3) with hm
  have hc : c ≤ 2 ^ c := (Nat.lt_two_pow_self).le
  have hpow : A + G + 1 ≤ 2 ^ (c + (3 * n + 3 * m)) := by
    calc A + G + 1 ≤ c * IBC.SA2 n p := h
      _ ≤ 2 ^ c * 2 ^ (3 * n + 3 * m) := Nat.mul_le_mul hc (SA2_le_pow n p)
      _ = 2 ^ (c + (3 * n + 3 * m)) := (pow_add 2 c _).symm
  have hcl := Nat.clog_le_of_le_pow hpow
  have hv : IBC.vA2 n p = 1 + n + m := rfl
  rw [hv]
  have e : (c + 3) * (1 + n + m) = c + 3 + (c + 3) * n + (c + 3) * m := by ring
  have hn : 3 * n ≤ (c + 3) * n := Nat.mul_le_mul_right _ (by omega)
  have hm' : 3 * m ≤ (c + 3) * m := Nat.mul_le_mul_right _ (by omega)
  unfold EvaluateBit.width
  omega

/-! ### The classical clauses of Theorem A.2 -/


/-- The arithmetic of the cost bound: `A (2w+2) + G (6w+8) ≤ 9 c (C_A + C_G) S V` when `A ≤ C_A S`,
`G ≤ C_G S`, `3 ≤ w ≤ c V`, `c = C_A + C_G + 4`. -/
theorem cost_arith {A G S V w CA CG cost : ℕ} (h2 : cost ≤ A * (2 * w + 2) + G * (6 * w + 8))
    (hA : A ≤ CA * S) (hG : G ≤ CG * S) (hwv : w ≤ (CA + CG + 1 + 3) * V) (hw3 : 3 ≤ w) :
    cost ≤ 9 * (CA + CG + 4) * (CA + CG) * (S * V) := by
  have e0 : (CA + CG + 1 + 3) * V = (CA + CG + 4) * V := by ring
  rw [e0] at hwv
  have s1 : A * (2 * w + 2) + G * (6 * w + 8) ≤ (A + G) * (9 * w) := by
    have a1 : A * (2 * w + 2) ≤ A * (9 * w) := Nat.mul_le_mul_left _ (by omega)
    have a2 : G * (6 * w + 8) ≤ G * (9 * w) := Nat.mul_le_mul_left _ (by omega)
    have e : (A + G) * (9 * w) = A * (9 * w) + G * (9 * w) := by ring
    omega
  have s2 : A + G ≤ (CA + CG) * S := by
    have e : (CA + CG) * S = CA * S + CG * S := by ring
    omega
  have s3 : (A + G) * (9 * w) ≤ ((CA + CG) * S) * (9 * ((CA + CG + 4) * V)) :=
    Nat.mul_le_mul s2 (Nat.mul_le_mul_left _ (by omega))
  have e : ((CA + CG) * S) * (9 * ((CA + CG + 4) * V)) = 9 * (CA + CG + 4) * (CA + CG) * (S * V) := by
    ring
  omega

/-- **The evaluation clause for any circuit on the address of the queried oracle**: if it is well
formed, its output is its last wire and it has at most `C_G S` gates (`n ≥ 1`), its indexed evaluation
at any address returns its value at a cost of at most `9 c (C_A + C_G) S v`, `c = C_A + C_G + 4`,
`C_A = 2^51`. -/
theorem evalA2_bound {n p : ℕ} (C : BCirc (OW.width n p (RS.rCh n p))) (hn : 1 ≤ n)
    (hwf : WF (OW.width n p (RS.rCh n p)) C.gates)
    (hout : C.out = OW.width n p (RS.rCh n p) + C.gates.length - 1) (hpos : 0 < C.gates.length)
    (CG : ℕ) (hG : C.gates.length ≤ CG * IBC.SA2 n p) (a : Fin (OW.width n p (RS.rCh n p)) → ZMod 2) :
    (evalA2 C a).val = C.eval a ∧
      (evalA2 C a).cost ≤ 9 * (2 ^ 51 + CG + 4) * (2 ^ 51 + CG) * (IBC.SA2 n p * IBC.vA2 n p) := by
  obtain ⟨h1, h2⟩ := evalA2_spec C hwf hout hpos a
  refine ⟨h1, ?_⟩
  have hw := width_le_SA2 n p hn
  have hS1 := WireS.SA2_pos n p
  have hAG : OW.width n p (RS.rCh n p) + C.gates.length + 1 ≤ (2 ^ 51 + CG + 1) * IBC.SA2 n p := by
    have e : (2 ^ 51 + CG + 1) * IBC.SA2 n p =
        2 ^ 51 * IBC.SA2 n p + CG * IBC.SA2 n p + IBC.SA2 n p := by ring
    omega
  have hwv := fieldWidth_le n p _ _ _ hAG
  have hw3 : 3 ≤ EvaluateBit.width (OW.width n p (RS.rCh n p)) C.gates.length := by
    unfold EvaluateBit.width; omega
  exact cost_arith h2 hw hG hwv hw3

end BitEval

end Refined

end LinearQuerySynthesis
