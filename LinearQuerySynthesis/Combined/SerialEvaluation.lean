/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WriteCost
import LinearQuerySynthesis.RandomSubcubic.EvaluateBit

set_option autoImplicit false

/-!
# The refined oracle circuit, serialised and run by the appendix evaluator

An optional cross-check joining the deterministic development and the randomised appendix. It is
imported by neither the default root (`LinearQuerySynthesis`) nor the randomised root
(`LinearQuerySynthesis.RandomSubcubic`), and is imported by the extended theorem-coverage root
(`LinearQuerySynthesis.Consistency`) via `Consistency.BitEvaluationCost` and `Combined.BitEvaluation`.

Let `A = PrmB.width n p` be the number of address bits, `G` the number of gates of
`AddrM.oracleCircR n p U_in`, and `v = 3 + ⌈log₂(A + G + 1)⌉` the fixed field width.

* `SerialEval.bits`: the gate list written with the appendix's fixed-width encoder
  `ProductSerial.emit` (a three-bit kind and two `v`-bit wire fields per gate);
* `SerialEval.evalRun`: the appendix's counted interpreter `EvaluateBit.evaluate` on those bits and the
  address `Array.ofFn a`;
* **`SerialEval.evalRun_val`**: the interpreter returns `PrmB.oracleBit n p U_in a` at every address
  (the output XOR of the circuit is its last gate, so the last wire is the output wire);
* `SerialEval.evalRun_cost`: the interpreter's cost is at most
  `(A + G + 4) cB(v) + G · 1024 (v + 1)³`;
* `SerialEval.bits_spec`: the bits parse back to the gate list, there are exactly `G (3 + 2v)` of
  them, and writing them costs at most `G · gateCharge v`;
* **`SerialEval.evalRun_cost_fixed`**, `SerialEval.bits_cost_fixed`, `SerialEval.bits_length_fixed`:
  for each `p`, the evaluation and the writing cost `O(N³ (n+1)⁵)` and the bit string has
  `O(N³ (n+1)³)` bits.

The bounds are those of a generic interpreter on a fixed-width encoding. They are weaker than the
sharper `O(G v)` evaluation of the manuscript, proved for the same bits in an indexed bit-cost model in
`Combined.BitEvaluation`, and the encoding is not the variable-width `SelC.writeCost` of
`GateX.oracleCircR_write_le`. Writing the bits starts from the constructed
gate list: the cost of constructing that list is not counted here.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace SerialEval

open SLC Gen Exec Bin AddrP RandomSubcubic

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

section Defs

variable (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))

/-- The field width of the serialisation: `3 + ⌈log₂(A + G + 1)⌉`. -/
noncomputable def width : ℕ :=
  EvaluateBit.width (PrmB.width n p) (AddrM.oracleCircR n p Uin).gates.length

/-- **The serialised gate list** of the refined oracle circuit, with its writing cost. -/
noncomputable def bits : Cnt (List Bool) :=
  ProductSerial.emit (width n p Uin) (AddrM.oracleCircR n p Uin).gates

/-- **The counted evaluation** of the serialised circuit at the address `a`. -/
noncomputable def evalRun (a : Fin (PrmB.width n p) → ZMod 2) : Cnt (ZMod 2) :=
  EvaluateBit.evaluate (width n p Uin) (AddrM.oracleCircR n p Uin).gates.length
    (bits n p Uin).val (Array.ofFn a)

end Defs

/-- The output wire of the refined circuit is its last wire. -/
theorem out_eq :
    (AddrM.oracleCircR n p Uin).out =
      PrmB.width n p + (AddrM.oracleCircR n p Uin).gates.length - 1 := by
  have := AddrM.circC_len (n := n) (p := p) (Uin := Uin)
  simp only [AddrM.oracleCircR, List.length_append, List.length_map, List.length_singleton]
  omega

/-- The cells `Array.ofFn a` read as the inputs of `BCirc.eval`. -/
theorem load_ofFn {K : ℕ} (a : Fin K → ZMod 2) :
    WiredEvaluation.load (Array.ofFn a) = fun t => if h : t < K then a ⟨t, h⟩ else 0 := by
  funext t
  unfold WiredEvaluation.load
  by_cases h : t < K
  · simp [h]
  · simp [h]

/-- **The interpreter returns the refined oracle bit** at every address. -/
theorem evalRun_val (hA : Adm n p Uin) (a : Fin (PrmB.width n p) → ZMod 2) :
    (evalRun n p Uin a).val = PrmB.oracleBit n p Uin a := by
  have hwf : WF (Array.ofFn a).size (AddrM.oracleCircR n p Uin).gates := by
    rw [Array.size_ofFn]; exact AddrM.oracleCircR_WF hA
  obtain ⟨h1, -⟩ := EvaluateBit.correct_cost (Array.ofFn a) _ hwf
  simp only [Array.size_ofFn] at h1
  rw [← refined_oracle_circuit n p Uin hA a, BCirc.eval, out_eq]
  unfold evalRun bits width
  rw [h1, load_ofFn]

/-- **The cost of the interpreter**: `(A + G + 4) cB(v) + G · 1024 (v + 1)³`. -/
theorem evalRun_cost (hA : Adm n p Uin) (a : Fin (PrmB.width n p) → ZMod 2) :
    (evalRun n p Uin a).cost ≤
      (PrmB.width n p + (AddrM.oracleCircR n p Uin).gates.length + 4) * cB (width n p Uin) +
        (AddrM.oracleCircR n p Uin).gates.length * (1024 * (width n p Uin + 1) ^ 3) := by
  have hwf : WF (Array.ofFn a).size (AddrM.oracleCircR n p Uin).gates := by
    rw [Array.size_ofFn]; exact AddrM.oracleCircR_WF hA
  obtain ⟨-, h2⟩ := EvaluateBit.correct_cost (Array.ofFn a) _ hwf
  simp only [Array.size_ofFn] at h2
  exact h2

private theorem reads_le {g : Gt} {x y : ℕ} (h : g.Reads x) (hxy : x ≤ y) : g.Reads y := by
  cases g with
  | const b => trivial
  | not i => exact lt_of_lt_of_le h hxy
  | and i j => exact ⟨lt_of_lt_of_le h.1 hxy, lt_of_lt_of_le h.2 hxy⟩
  | xor i j => exact ⟨lt_of_lt_of_le h.1 hxy, lt_of_lt_of_le h.2 hxy⟩

theorem three_le_width : 3 ≤ width n p Uin := by
  unfold width EvaluateBit.width; omega

/-- Every wire read by the circuit fits in a field. -/
theorem reads_fit (hA : Adm n p Uin) :
    ∀ g ∈ (AddrM.oracleCircR n p Uin).gates, g.Reads (2 ^ width n p Uin) := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  have hw := AddrM.oracleCircR_WF hA j hj
  have hh := Nat.le_pow_clog (by decide : 1 < 2)
    (PrmB.width n p + (AddrM.oracleCircR n p Uin).gates.length + 1)
  have hfit : PrmB.width n p + j ≤ 2 ^ width n p Uin := by
    have hmono : 2 ^ Nat.clog 2 (PrmB.width n p + (AddrM.oracleCircR n p Uin).gates.length + 1) ≤
        2 ^ width n p Uin :=
      Nat.pow_le_pow_right (by decide) (by unfold width EvaluateBit.width; omega)
    omega
  exact reads_le hw hfit

/-- **The serialisation**: the bits parse back to the gate list, there are `G (3 + 2v)` of them,
and writing them costs at most `G · gateCharge v`. -/
theorem bits_spec (hA : Adm n p Uin) :
    ProductSerial.parse (width n p Uin) (AddrM.oracleCircR n p Uin).gates.length
        (bits n p Uin).val = ((AddrM.oracleCircR n p Uin).gates, []) ∧
      (bits n p Uin).val.length =
        (AddrM.oracleCircR n p Uin).gates.length * (3 + 2 * width n p Uin) ∧
      (bits n p Uin).cost ≤
        (AddrM.oracleCircR n p Uin).gates.length * ProductSerial.gateCharge (width n p Uin) := by
  have h3 := three_le_width (n := n) (p := p) (Uin := Uin)
  have hv : 2 < 2 ^ width n p Uin :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) h3)
  exact ProductSerial.serialises _ _ hv (reads_fit hA)

/-! ### Fixed accuracy -/

private theorem cB_le (v : ℕ) : cB v ≤ 36 * (v + 1) ^ 2 := by
  have h : (2 * v + 1) ^ 2 ≤ (3 * (v + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  rw [mul_pow] at h
  norm_num at h
  unfold cB
  omega

private theorem gateCharge_le (v : ℕ) : ProductSerial.gateCharge v ≤ 1400 * (v + 1) ^ 3 := by
  have hc := cB_le v
  have h3 : cB 3 = 196 := by unfold cB; norm_num
  have hv : v ≤ v + 1 := Nat.le_succ v
  have h12 : (v + 1) ^ 2 * 1 ≤ (v + 1) ^ 2 * (v + 1) := Nat.mul_le_mul_left _ (by omega)
  have hp : 1 ≤ (v + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  unfold ProductSerial.gateCharge
  rw [h3]
  have e : (v + 1) ^ 3 = (v + 1) ^ 2 * (v + 1) := by ring
  have h1 : 2 * v * (2 * cB v + 3) ≤ 2 * (v + 1) * (2 * (36 * (v + 1) ^ 2) + 3) := by gcongr
  have h2 : 2 * (v + 1) * (2 * (36 * (v + 1) ^ 2) + 3) = 144 * ((v + 1) ^ 2 * (v + 1)) +
      6 * (v + 1) := by ring
  have h4 : v + 1 ≤ (v + 1) ^ 2 * (v + 1) := by
    have : 1 ≤ (v + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc v + 1 = 1 * (v + 1) := (one_mul _).symm
      _ ≤ (v + 1) ^ 2 * (v + 1) := Nat.mul_le_mul_right _ this
  rw [e] at hp ⊢
  omega

private theorem shape {A G v K C₁ C₂ m s : ℕ} (hAG : A + G + 4 ≤ C₁ * m) (hG : G ≤ C₂ * m)
    (hv : v + 1 ≤ K * s) (hs : 1 ≤ s) :
    (A + G + 4) * cB v + G * (1024 * (v + 1) ^ 3) ≤
      (36 * C₁ * K ^ 2 + 1024 * C₂ * K ^ 3) * (m * s ^ 3) := by
  have h2 : (v + 1) ^ 2 ≤ (K * s) ^ 2 := Nat.pow_le_pow_left hv 2
  have hs2 : s ^ 2 ≤ s ^ 3 := Nat.pow_le_pow_right hs (by norm_num)
  calc (A + G + 4) * cB v + G * (1024 * (v + 1) ^ 3)
      ≤ (C₁ * m) * (36 * (K * s) ^ 2) + (C₂ * m) * (1024 * (K * s) ^ 3) := by
        gcongr
        exact (cB_le v).trans (Nat.mul_le_mul_left 36 h2)
    _ = 36 * C₁ * K ^ 2 * (m * s ^ 2) + 1024 * C₂ * K ^ 3 * (m * s ^ 3) := by ring
    _ ≤ 36 * C₁ * K ^ 2 * (m * s ^ 3) + 1024 * C₂ * K ^ 3 * (m * s ^ 3) := by gcongr
    _ = (36 * C₁ * K ^ 2 + 1024 * C₂ * K ^ 3) * (m * s ^ 3) := by ring

/-- At fixed `p`: the address and the gate list are `O(N³ (n+1)²)`, and the field width is
`O(n + 1)`. -/
theorem fixed_sizes (p : ℕ) :
    ∃ C₁ CG K : ℕ, ∀ (n : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      Adm n p Uin →
        PrmB.width n p + (AddrM.oracleCircR n p Uin).gates.length + 4 ≤
          C₁ * ((2 ^ n) ^ 3 * (n + 1) ^ 2) ∧
        (AddrM.oracleCircR n p Uin).gates.length ≤ CG * ((2 ^ n) ^ 3 * (n + 1) ^ 2) ∧
        width n p Uin + 1 ≤ K * (n + 1) := by
  obtain ⟨CG, hCG⟩ := GateX.oracleCircR_gates_fixed p
  obtain ⟨CA, hCA⟩ : ∃ CA : ℕ, CA = 4 * 16384 ^ 4 * (p + 1) ^ 4 := ⟨_, rfl⟩
  refine ⟨CA + CG + 4, CG, CA + CG + 4 + 9, fun n Uin hA => ?_⟩
  have hG := hCG n Uin hA
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h4 : (n + 1) ^ 4 ≤ (2 ^ n) ^ 3 * (n + 1) ^ 2 := by
    have a1 : (n + 1) ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left hn 2
    have a2 : (2 ^ n) ^ 2 ≤ (2 ^ n) ^ 3 := Nat.pow_le_pow_right hN (by norm_num)
    calc (n + 1) ^ 4 = (n + 1) ^ 2 * (n + 1) ^ 2 := by ring
      _ ≤ (2 ^ n) ^ 3 * (n + 1) ^ 2 := Nat.mul_le_mul_right _ (a1.trans a2)
  have hm5 : (2 ^ n) ^ 3 * (n + 1) ^ 2 ≤ 2 ^ (5 * n) := by
    have a1 : (n + 1) ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left hn 2
    calc (2 ^ n) ^ 3 * (n + 1) ^ 2 ≤ (2 ^ n) ^ 3 * (2 ^ n) ^ 2 := Nat.mul_le_mul_left _ a1
      _ = 2 ^ (5 * n) := by ring
  have hm1 : 1 ≤ (2 ^ n) ^ 3 * (n + 1) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (2 ^ n) ^ 3 * (n + 1) ^ 2 = m := ⟨_, rfl⟩
  rw [hm] at hG h4 hm5 hm1 ⊢
  -- the address
  have hX : n + p + 1 ≤ (p + 1) * (n + 1) := by
    have : (p + 1) * (n + 1) = p * n + n + p + 1 := by ring
    omega
  have hW := GateX.width_le n p
  have hU : GateX.U n p ^ 4 ≤ 16384 ^ 4 * ((p + 1) * (n + 1)) ^ 4 := by
    unfold GateX.U
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX 4)
  have hA' : PrmB.width n p ≤ CA * m := by
    calc PrmB.width n p ≤ 4 * GateX.U n p ^ 4 := hW
      _ ≤ 4 * (16384 ^ 4 * ((p + 1) * (n + 1)) ^ 4) := Nat.mul_le_mul_left _ hU
      _ = CA * (n + 1) ^ 4 := by rw [hCA]; ring
      _ ≤ CA * m := Nat.mul_le_mul_left _ h4
  have e1 : (CA + CG + 4) * m = CA * m + CG * m + 4 * m := by ring
  have hAG : PrmB.width n p + (AddrM.oracleCircR n p Uin).gates.length + 4 ≤
      (CA + CG + 4) * m := by
    omega
  refine ⟨hAG, hG, ?_⟩
  -- the field width
  have hC : CA + CG + 4 ≤ 2 ^ (CA + CG + 4) := (Nat.lt_two_pow_self).le
  have hpow : PrmB.width n p + (AddrM.oracleCircR n p Uin).gates.length + 1 ≤
      2 ^ (CA + CG + 4 + 5 * n) := by
    calc PrmB.width n p + (AddrM.oracleCircR n p Uin).gates.length + 1
        ≤ (CA + CG + 4) * m := by omega
      _ ≤ 2 ^ (CA + CG + 4) * 2 ^ (5 * n) := Nat.mul_le_mul hC hm5
      _ = 2 ^ (CA + CG + 4 + 5 * n) := (pow_add 2 (CA + CG + 4) (5 * n)).symm
  have hcl := Nat.clog_le_of_le_pow hpow
  have e : (CA + CG + 4 + 9) * (n + 1) = (CA + CG + 4) * n + (CA + CG + 4) + 9 * n + 9 := by ring
  unfold width EvaluateBit.width
  omega

/-- **At fixed `p` the evaluation costs `O(N³ (n+1)⁵)`** (a generic interpreter bound, weaker than
the manuscript's `O(G v)`; see `Combined.BitEvaluation`). -/
theorem evalRun_cost_fixed (p : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      Adm n p Uin → ∀ a : Fin (PrmB.width n p) → ZMod 2,
        (evalRun n p Uin a).cost ≤ C * ((2 ^ n) ^ 3 * (n + 1) ^ 5) := by
  obtain ⟨C₁, CG, K, h⟩ := fixed_sizes p
  refine ⟨36 * C₁ * K ^ 2 + 1024 * CG * K ^ 3, fun n Uin hA a => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h n Uin hA
  have hs := shape h1 h2 h3 (by omega : 1 ≤ n + 1)
  have e : (2 ^ n) ^ 3 * (n + 1) ^ 2 * (n + 1) ^ 3 = (2 ^ n) ^ 3 * (n + 1) ^ 5 := by ring
  rw [e] at hs
  exact (evalRun_cost hA a).trans hs

/-- At fixed `p` writing the bits costs `O(N³ (n+1)⁵)`. -/
theorem bits_cost_fixed (p : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      Adm n p Uin → (bits n p Uin).cost ≤ C * ((2 ^ n) ^ 3 * (n + 1) ^ 5) := by
  obtain ⟨C₁, CG, K, h⟩ := fixed_sizes p
  refine ⟨CG * (1400 * K ^ 3), fun n Uin hA => ?_⟩
  obtain ⟨-, h2, h3⟩ := h n Uin hA
  have hb := (bits_spec hA).2.2
  have hg := gateCharge_le (width n p Uin)
  have hk : (width n p Uin + 1) ^ 3 ≤ (K * (n + 1)) ^ 3 := Nat.pow_le_pow_left h3 3
  have hs : (n + 1) ^ 2 ≤ (n + 1) ^ 2 := le_rfl
  calc (bits n p Uin).cost
      ≤ (AddrM.oracleCircR n p Uin).gates.length * ProductSerial.gateCharge (width n p Uin) := hb
    _ ≤ (CG * ((2 ^ n) ^ 3 * (n + 1) ^ 2)) * (1400 * (K * (n + 1)) ^ 3) := by
        gcongr
        exact hg.trans (Nat.mul_le_mul_left 1400 hk)
    _ = CG * (1400 * K ^ 3) * ((2 ^ n) ^ 3 * (n + 1) ^ 5) := by ring

/-- At fixed `p` the bit string has `O(N³ (n+1)³)` bits. -/
theorem bits_length_fixed (p : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      Adm n p Uin → (bits n p Uin).val.length ≤ C * ((2 ^ n) ^ 3 * (n + 1) ^ 3) := by
  obtain ⟨C₁, CG, K, h⟩ := fixed_sizes p
  refine ⟨CG * (2 * K + 3), fun n Uin hA => ?_⟩
  obtain ⟨-, h2, h3⟩ := h n Uin hA
  rw [(bits_spec hA).2.1]
  have hw : 3 + 2 * width n p Uin ≤ (2 * K + 3) * (n + 1) := by
    have : (2 * K + 3) * (n + 1) = 2 * (K * (n + 1)) + 3 * (n + 1) := by ring
    omega
  calc (AddrM.oracleCircR n p Uin).gates.length * (3 + 2 * width n p Uin)
      ≤ (CG * ((2 ^ n) ^ 3 * (n + 1) ^ 2)) * ((2 * K + 3) * (n + 1)) := Nat.mul_le_mul h2 hw
    _ = CG * (2 * K + 3) * ((2 ^ n) ^ 3 * (n + 1) ^ 3) := by ring

end SerialEval

end Refined

end LinearQuerySynthesis
