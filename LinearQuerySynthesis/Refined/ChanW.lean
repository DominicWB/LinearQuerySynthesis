/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.EpsW
import LinearQuerySynthesis.Elem.AmpEG

/-!
# The refined route: channel guarantees for the wire circuit

The circuit of `refined_wire_compiled` has `n` explicit data wires `dW`: its clean codes hold the
data on `dW` and `0` on every other wire. So the clean block of the circuit is the block `J† V` of
the equal-register route (`Elem.cleanJ`, `Elem.cleanV`), and the channel lemmas of that route apply
unchanged.

* `rCh n p = p + 97 + 2 ⌈log₂(16384 (n + p + 1))⌉`: four bits above the precision of
  `refined_wire_eps`; **`err_le_ch`**: at `r ≥ rCh n p` the block error is at most `2^{-p}/8`
  (`C 2^{-r} ≤ 2^{-p}/64` with the constant `C ≤ 2^91 U²` of `err_le_eps`).
* `oracleCircW_gates_env`, **`oracleCircW_gates_ch`**: the Boolean gate count of the classical circuit
  at the precision `rCh n p` actually used is at most `Cch p · N³ (n + 1)²`, `N = 2^n`
  (`rCh n p ≤ p + 97 + 32768 (n + p + 1)`, so `V ≤ (49152 (p + 1) + p + 97)(n + 1)`, and the bound
  of `WireM.oracleCircW_gates_le` is absorbed as in `oracleCircW_gates_fixed`);
  `oracleCircW_gates_fixed_ch`: for each `p` a constant `C` for every `n`.
* **`refined_wire_channel`**: at the precision `rCh n p`, one elementary circuit with `n` data
  wires; with one traversal (`26 J + 106 ≤ 4680 n + 106` queries) the channel that discards the
  workspace is within diamond norm `2^{-p}` of `ρ ↦ U ρ U†` (`channel_error_le_four_mul`); with the
  three-call circuit `amp3Ops dW os` (`78 J + 318` queries, every lookup a lookup of `os`) the clean
  isometry is within `2^{-p}/2` of `J U` (`amp3_clean`) and the joint channel on data and
  workspace within `2^{-p}` (`isometric_channel_error`); every query of both is answered by
  `OW.oracleBitWire n p (rCh n p) U_in`, which the classical circuit computes at every address with
  at most `Cch p · N³ (n + 1)²` Boolean gates.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

/-! ### The precision of the channel theorems -/

section Prec

variable (n p r : ℕ)

/-- **The coefficient precision of the channel theorems**: four bits above that of
`refined_wire_eps`. -/
abbrev rCh : ℕ := p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1))

/-- At the channel precision the block error is at most five sixty-fourths of the target. -/
theorem err_le_ch_slack (hr : rCh n p ≤ r) :
    (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
      (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
        Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ≤
      5 * ((1 / 2 : ℝ) ^ p / 64) := by
  obtain ⟨U, hUdef⟩ : ∃ U : ℕ, U = 16384 * (n + p + 1) := ⟨_, rfl⟩
  have hUe : GateX.U n p = U := hUdef ▸ rfl
  have hr' : p + 97 + 2 * Nat.clog 2 U ≤ r := by rw [hUdef]; exact hr
  have hJn : Prm.J n ≤ U := by rw [← hUe]; exact (GateX.env n p).2.2.2.1
  have hen : estar (Prm.L n p) ≤ U := by
    rw [← hUe]; exact (GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdn : Prm.d₀ n ≤ 255 := Nat.lt_succ_iff.1 (Prm.ok n p).hd0'
  have hU1n : 1 ≤ U := by omega
  have hpow : 2 ^ (p + 97) * U ^ 2 ≤ 2 ^ r := by
    have h1 : U ≤ 2 ^ Nat.clog 2 U := Nat.le_pow_clog (by norm_num) U
    calc 2 ^ (p + 97) * U ^ 2 ≤ 2 ^ (p + 97) * (2 ^ Nat.clog 2 U) ^ 2 := by gcongr
      _ = 2 ^ (p + 97 + 2 * Nat.clog 2 U) := by ring
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr'
  have hpowR : (2 : ℝ) ^ p * 2 ^ 97 * (U : ℝ) ^ 2 ≤ 2 ^ r := by
    have := hpow
    rw [pow_add] at this
    exact_mod_cast this
  have hL := ampLip_26_le
  have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
  have hJ : (Prm.J n : ℝ) ≤ U := by exact_mod_cast hJn
  have he : (estar (Prm.L n p) : ℝ) ≤ U := by exact_mod_cast hen
  have hd : (Prm.d₀ n : ℝ) ≤ 255 := by exact_mod_cast hdn
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hU1n
  have hJ0 : (0 : ℝ) ≤ Prm.J n := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ estar (Prm.L n p) := Nat.cast_nonneg _
  have hC : 32 * ampLip 26 + 4096 * (Prm.J n : ℝ) + 424 * Prm.d₀ n +
      384 * Prm.J n * estar (Prm.L n p) ≤ 2 ^ 91 * (U : ℝ) ^ 2 := by
    have hU0 : (0 : ℝ) ≤ U := by linarith
    have hJe : (Prm.J n : ℝ) * estar (Prm.L n p) ≤ (U : ℝ) * U := mul_le_mul hJ he he0 hU0
    have hUU : (U : ℝ) ≤ (U : ℝ) ^ 2 := le_self_pow₀ hU1 (by norm_num)
    have h1 : (1 : ℝ) ≤ (U : ℝ) ^ 2 := one_le_pow₀ hU1
    have e1 : 384 * (Prm.J n : ℝ) * estar (Prm.L n p) ≤ 384 * (U : ℝ) ^ 2 := by
      have : (U : ℝ) * U = (U : ℝ) ^ 2 := by ring
      rw [mul_assoc]
      linarith
    have e2 : 4096 * (Prm.J n : ℝ) ≤ 4096 * (U : ℝ) ^ 2 := by linarith
    have e3 : 424 * (Prm.d₀ n : ℝ) ≤ 108120 * (U : ℝ) ^ 2 := by linarith
    have e4 : 32 * ampLip 26 ≤ 2 ^ 90 * (U : ℝ) ^ 2 := by
      have : (2 : ℝ) ^ 90 ≤ 2 ^ 90 * (U : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) h1
      have h85 : (32 : ℝ) * 2 ^ 85 = 2 ^ 90 := by norm_num
      linarith
    have e5 : (2 : ℝ) ^ 90 * (U : ℝ) ^ 2 + 112600 * (U : ℝ) ^ 2 ≤ 2 ^ 91 * (U : ℝ) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (U : ℝ) ^ 2 := by positivity
      have : (2 : ℝ) ^ 91 = 2 ^ 90 + 2 ^ 90 := by norm_num
      rw [this, add_mul]
      have : (112600 : ℝ) ≤ 2 ^ 90 := by norm_num
      nlinarith
    linarith
  set x : ℝ := 1 / 2 ^ r with hx
  have hx0 : 0 ≤ x := by positivity
  have hxR : x * 2 ^ r = 1 := by rw [hx]; field_simp
  have hy : (1 / 2 : ℝ) ^ p * 2 ^ p = 1 := by rw [← mul_pow]; norm_num
  have hp0 : 0 < (2 : ℝ) ^ p := by positivity
  have hw : x * (U : ℝ) ^ 2 * 2 ^ 97 ≤ (1 / 2 : ℝ) ^ p := by
    have h1 : x * ((2 : ℝ) ^ p * 2 ^ 97 * (U : ℝ) ^ 2) ≤ 1 := by
      calc x * ((2 : ℝ) ^ p * 2 ^ 97 * (U : ℝ) ^ 2) ≤ x * 2 ^ r :=
            mul_le_mul_of_nonneg_left hpowR hx0
        _ = 1 := hxR
    have h2 : (x * (U : ℝ) ^ 2 * 2 ^ 97) * 2 ^ p ≤ (1 / 2 : ℝ) ^ p * 2 ^ p := by
      rw [hy]
      calc (x * (U : ℝ) ^ 2 * 2 ^ 97) * 2 ^ p = x * ((2 : ℝ) ^ p * 2 ^ 97 * (U : ℝ) ^ 2) := by
            ring
        _ ≤ 1 := h1
    exact le_of_mul_le_mul_right h2 hp0
  have hsplit : (1 / 2 : ℝ) ^ (p + 1) / 8 = (1 / 2 : ℝ) ^ p / 16 := by
    rw [pow_succ]; ring
  rw [hsplit]
  have hCx : (32 * ampLip 26 + 4096 * (Prm.J n : ℝ)) * x + (53 * (Prm.d₀ n * (8 * x)) +
      Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * x))))) ≤ 2 ^ 91 * (U : ℝ) ^ 2 * x := by
    have : (32 * ampLip 26 + 4096 * (Prm.J n : ℝ)) * x + (53 * (Prm.d₀ n * (8 * x)) +
        Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * x))))) =
        (32 * ampLip 26 + 4096 * (Prm.J n : ℝ) + 424 * Prm.d₀ n +
          384 * Prm.J n * estar (Prm.L n p)) * x := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hC hx0
  have hfin : 2 ^ 91 * (U : ℝ) ^ 2 * x ≤ (1 / 2 : ℝ) ^ p / 64 := by
    have : 2 ^ 91 * (U : ℝ) ^ 2 * x = (x * (U : ℝ) ^ 2 * 2 ^ 97) / 64 := by ring
    rw [this]
    linarith
  have hy0 : 0 ≤ (1 / 2 : ℝ) ^ p := by positivity
  linarith

/-- **The block error at the precision `rCh` is at most `2^{-p}/8`.** -/
theorem err_le_ch (hr : rCh n p ≤ r) :
    (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
      (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
        Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ≤
      (1 / 2 : ℝ) ^ p / 8 := by
  have bound := err_le_ch_slack n p r hr
  linarith [show 0 ≤ (1 / 2 : ℝ) ^ p by positivity]

end Prec

/-! ### The Boolean gates of the classical circuit at the precision used -/

section Fixed

/-- **The gate count of the classical circuit under an envelope**: if `U ≤ c (n + 1)` and
`V ≤ c (n + 1)`, the circuit has at most `(13297664 + 34632380461 · 81749606400) c^13 N³ (n + 1)²`
gates (the computation of `oracleCircW_gates_fixed`). -/
theorem oracleCircW_gates_env {n p r c : ℕ}
    {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))} (hA : AddrP.Adm n p Uin)
    (hc1 : 1 ≤ c) (hU : GateX.U n p ≤ c * (n + 1)) (hV : WireM.V n p r ≤ c * (n + 1)) :
    (WireM.oracleCircW n p r Uin).gates.length ≤
      (13297664 + 34632380461 * 81749606400) * c ^ 13 * ((2 ^ n) ^ 3 * (n + 1) ^ 2) := by
  have h0 := WireM.oracleCircW_gates_le (r := r) hA
  have hK : (n + 1) ^ 11 ≤ 81749606400 * 2 ^ n := by
    have h := GateX.pow_le_two_pow 11 n
    have e : Nat.factorial 11 * 2 ^ 11 = 81749606400 := by norm_num [Nat.factorial]
    rwa [e] at h
  set X := n + 1 with hX
  have hX1 : 1 ≤ X := by omega
  have key : ∀ a k, a ≤ c * X → k ≤ 13 → a ^ k ≤ c ^ 13 * X ^ 13 := fun a k ha hk =>
    calc a ^ k ≤ (c * X) ^ k := Nat.pow_le_pow_left ha k
      _ = c ^ k * X ^ k := mul_pow c X k
      _ ≤ c ^ 13 * X ^ 13 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hc1 hk) (Nat.pow_le_pow_right hX1 hk)
  have hU2 : GateX.U n p ^ 2 ≤ c ^ 13 * X ^ 2 :=
    calc GateX.U n p ^ 2 ≤ (c * X) ^ 2 := Nat.pow_le_pow_left hU 2
      _ = c ^ 2 * X ^ 2 := mul_pow c X 2
      _ ≤ c ^ 13 * X ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc1 (by norm_num))
  set A := c ^ 13 * ((2 ^ n) ^ 3 * X ^ 2) with hA'
  set B := c ^ 13 * X ^ 13 * ((2 ^ n) * (2 ^ n)) with hB'
  set KA := 81749606400 * A with hKA
  have t1 : GateX.U n p ^ 2 * (2 ^ n) ^ 3 ≤ A :=
    calc GateX.U n p ^ 2 * (2 ^ n) ^ 3 ≤ c ^ 13 * X ^ 2 * (2 ^ n) ^ 3 :=
          Nat.mul_le_mul_right _ hU2
      _ = A := by rw [hA']; ring
  have hMM : 1 ≤ (2 ^ n) * (2 ^ n) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have tB : ∀ a k, a ≤ c * X → k ≤ 13 → a ^ k * ((2 ^ n) * (2 ^ n)) ≤ B := fun a k ha hk =>
    Nat.mul_le_mul_right _ (key a k ha hk)
  have t2 := tB _ 6 hU (by norm_num)
  have t3 : WireM.V n p r ^ 6 ≤ B :=
    (key _ 6 hV (by norm_num)).trans (Nat.le_mul_of_pos_right _ hMM)
  have t4 := tB _ 7 hV (by norm_num)
  have t5 := tB _ 13 hV le_rfl
  have t6 := tB _ 4 hV (by norm_num)
  have hB1 : 1 ≤ B := by
    have : 1 ≤ c ^ 13 * X ^ 13 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact this.trans (Nat.le_mul_of_pos_right _ hMM)
  have hBK : B ≤ KA := by
    have h3 : X ^ 13 * ((2 ^ n) * (2 ^ n)) ≤ 81749606400 * ((2 ^ n) ^ 3 * X ^ 2) :=
      calc X ^ 13 * ((2 ^ n) * (2 ^ n)) = X ^ 11 * (X ^ 2 * ((2 ^ n) * (2 ^ n))) := by ring
        _ ≤ (81749606400 * (2 ^ n)) * (X ^ 2 * ((2 ^ n) * (2 ^ n))) := Nat.mul_le_mul_right _ hK
        _ = 81749606400 * ((2 ^ n) ^ 3 * X ^ 2) := by ring
    calc B = c ^ 13 * (X ^ 13 * ((2 ^ n) * (2 ^ n))) := by rw [hB']; ring
      _ ≤ c ^ 13 * (81749606400 * ((2 ^ n) ^ 3 * X ^ 2)) := Nat.mul_le_mul_left _ h3
      _ = KA := by rw [hKA, hA']; ring
  have e : (13297664 + 34632380461 * 81749606400) * c ^ 13 * ((2 ^ n) ^ 3 * X ^ 2) =
      13297664 * A + 34632380461 * KA := by rw [hKA, hA']; ring
  have m1 := Nat.mul_le_mul_left 13297664 t1
  have m2 := Nat.mul_le_mul_left 4096 t2
  have m3 := Nat.mul_le_mul_left 268435456 t3
  have m4 := Nat.mul_le_mul_left 17181966336 t4
  have m5 := Nat.mul_le_mul_left 17181966336 t5
  have m6 := Nat.mul_le_mul_left 8224 t6
  have fin : (WireM.oracleCircW n p r Uin).gates.length ≤ 13297664 * A + 34632380461 * KA := by
    clear_value A B KA
    clear e key tB t1 t2 t3 t4 t5 t6 hU2 hU hV hK hA' hB' hKA
    omega
  exact fin.trans e.symm.le

/-- The constant of the fixed-accuracy gate bound at the precision `rCh`. -/
abbrev Cch (p : ℕ) : ℕ := (13297664 + 34632380461 * 81749606400) * (49152 * (p + 1) + p + 97) ^ 13

/-- **The Boolean gates of the classical circuit at the precision of the channel theorems**: for
every admissible input, at most `Cch p · N³ (n + 1)²`. -/
theorem oracleCircW_gates_ch {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
    (hA : AddrP.Adm n p Uin) :
    (WireM.oracleCircW n p (rCh n p) Uin).gates.length ≤ Cch p * ((2 ^ n) ^ 3 * (n + 1) ^ 2) := by
  set c := 49152 * (p + 1) + p + 97 with hc
  have hcl : Nat.clog 2 (16384 * (n + p + 1)) ≤ 16384 * (n + p + 1) :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hpn : n + p + 1 ≤ (p + 1) * (n + 1) := by nlinarith
  have hU : GateX.U n p ≤ c * (n + 1) := by
    have : GateX.U n p = 16384 * (n + p + 1) := rfl
    rw [this]
    have e : c * (n + 1) = 49152 * ((p + 1) * (n + 1)) + (p + 97) * (n + 1) := by rw [hc]; ring
    rw [e]
    have := Nat.mul_le_mul_left 16384 hpn
    nlinarith
  have hV : WireM.V n p (rCh n p) ≤ c * (n + 1) := by
    have : WireM.V n p (rCh n p) =
        16384 * (n + p + 1) + (p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1))) := rfl
    rw [this]
    have e : c * (n + 1) = 49152 * ((p + 1) * (n + 1)) + (p + 97) * (n + 1) := by rw [hc]; ring
    rw [e]
    have := Nat.mul_le_mul_left 49152 hpn
    have h2 : p + 97 ≤ (p + 97) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have := oracleCircW_gates_env hA (c := c) (by omega) hU hV
  simpa [Cch, hc, Nat.mul_assoc] using this

/-- **Fixed accuracy at the precision used: `O(N³ (n + 1)²)` Boolean gates for the oracle of the
channel theorems.** For each `p` there is a constant `C` such that for every `n` and every
admissible input the classical circuit `WireM.oracleCircW n p (rCh n p) U_in` has at most
`C N³ (n + 1)²` gates. -/
theorem oracleCircW_gates_fixed_ch (p : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      AddrP.Adm n p Uin →
        (WireM.oracleCircW n p (rCh n p) Uin).gates.length ≤ C * ((2 ^ n) ^ 3 * (n + 1) ^ 2) :=
  ⟨Cch p, fun _ _ hA => oracleCircW_gates_ch hA⟩

end Fixed

/-! ### The channel theorems -/

theorem sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by
  nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

section Channel

variable (n p : ℕ)

/-- **The refined route: channel guarantees for the wire circuit, with one Boolean oracle.** At the
coefficient precision `rCh n p`, there are one elementary circuit `os` and `n` data wires `dW`
(the data is the binary number on `dW`; every other wire is workspace starting at `0`) such that

* one traversal: `26 J + 106 ≤ 4680 n + 106` queries, at most `2^31 V⁵` gates and `2^13 V⁵`
  qubits, `V = 16384 (n + p + 1) + rCh n p`;
* three calls `amp3Ops dW os = call ++ R₀ ++ call† ++ R₁ ++ call`: `78 J + 318` queries, each a
  lookup of `os` relabelled into its wires, at most `2^33 V⁵` gates and `2^15 V⁵` qubits;

and for every unitary `U` and every input `U_in` within `2^{-800(n+p+1)}` of `U` entrywise, with
every query answered by `OW.oracleBitWire n p (rCh n p) U_in` (equivalently by running the
classical circuit `WireM.oracleCircW n p (rCh n p) U_in`, which computes it at every address with
at most `Cch p · N³ (n + 1)²` Boolean gates):

* the channel of one traversal that discards the workspace is within diamond norm `2^{-p}` of
  `ρ ↦ U ρ U†`;
* the isometry of the three-call circuit on the clean data is within `2^{-p}/2` of `J U` (`J` the
  data on the data wires, every other wire `0`), and its joint channel on data and workspace is
  within diamond norm `2^{-p}` of `ρ ↦ (J U) ρ (J U)†`. -/
theorem refined_wire_channel :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 31 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
        2 ^ 13 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      EOps.looks (amp3Ops dW os) = 78 * Prm.J n + 318 ∧
      EOps.looks (amp3Ops dW os) ≤ 3 * (4680 * n + 106) ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 33 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤
        2 ^ 15 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      (∀ o ∈ amp3Ops dW os, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (∀ a, (WireM.oracleCircW n p (rCh n p) Uin).eval a =
          OW.oracleBitWire n p (rCh n p) Uin a) ∧
        (WireM.oracleCircW n p (rCh n p) Uin).gates.length ≤
          Cch p * ((2 ^ n) ^ 3 * (n + 1) ^ 2) ∧
        (fun z => (WireM.oracleCircW n p (rCh n p) Uin).eval (sel z)) =
          (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWord fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) os))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, dW, hlk, hg, hq, -, hcode, hU⟩ :=
    refined_wire_compiled n p (rCh n p)
  have hgW := gatesW_le n p (rCh n p)
  have hqW := qubitsW_le n p (rCh n p)
  have hVe : WireM.V n p (rCh n p) = 16384 * (n + p + 1) + rCh n p := rfl
  rw [hVe] at hgW hqW
  have hJ := Prm.J_le n
  have hlk3 := looks_amp3Ops dW os
  have hg3 := gates_amp3Ops dW os
  have hw3 := card_ampW dW
  have hV51 : 1 ≤ (16384 * (n + p + 1) + rCh n p) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hg1 : EOps.gates os ≤ 2 ^ 31 * (16384 * (n + p + 1) + rCh n p) ^ 5 := hg.trans hgW
  have hq1 : Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
      2 ^ 13 * (16384 * (n + p + 1) + rCh n p) ^ 5 := hq.trans hqW
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, hlk, by rw [hlk]; omega, hg1, hq1,
    by rw [hlk3, hlk]; ring, by rw [hlk3, hlk]; omega, ?_, ?_, mem_amp3Ops dW os,
    fun U Uin hU' => ?_⟩
  · generalize (16384 * (n + p + 1) + rCh n p) ^ 5 = P at hV51 hg1 hq1 ⊢
    omega
  · generalize (16384 * (n + p + 1) + rCh n p) ^ 5 = P at hV51 hq1 ⊢
    omega
  -- the classical circuit of the same oracle
  have hA : AddrP.Adm n p Uin := ⟨U, hU'⟩
  have hbit : ∀ a, (WireM.oracleCircW n p (rCh n p) Uin).eval a =
      OW.oracleBitWire n p (rCh n p) Uin a := fun a => WireM.oracleCircW_bit a hA
  have hF : (fun z => (WireM.oracleCircW n p (rCh n p) Uin).eval (sel z)) =
      (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) := funext fun z => hbit (sel z)
  refine ⟨hbit, oracleCircW_gates_ch hA, hF, ?_⟩
  -- the clean block in the basis of the data wires
  set G := qWord (W := W) (K := OW.KM n p (rCh n p)) (A := A)
    (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) with hG
  have hcs : ∀ a, (dataSplit dW).symm (a, 0) = (cleanSt (inp a) : St (CW W (OW.KM n p (rCh n p)) A)) :=
    fun a => funext fun x => by rw [dataSplit_symm_zero, hcode]
  have hblk : (cleanJ dW)ᴴ * cleanV dW (EOps.eval G os) =
      Matrix.of fun a a' => EOps.eval G os (cleanSt (inp a)) (cleanSt (inp a')) := by
    rw [cleanJ_mul_cleanV]
    ext a a'
    simp only [Matrix.of_apply, hcs]
  have hB8 : ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval G os) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
    rw [hblk]
    exact (hU U Uin hU').trans (err_le_ch n p (rCh n p) le_rfl)
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  -- one traversal: the channel that discards the workspace
  have hVi : (cleanV dW (EOps.eval G os))ᴴ * cleanV dW (EOps.eval G os) = 1 :=
    cleanV_isometry dW (EOps.eval_mem_unitaryGroup G os)
  have hD := channel_error_le_four_mul (cleanV dW (EOps.eval G os)) hVi 0 U
    (α := (1 / 2 : ℝ) ^ p / 4) (by rw [workspaceKraus_cleanV]; exact hB8.trans (by linarith))
  have e4 : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e4] at hD
  refine ⟨hD, ?_⟩
  -- three calls: the clean isometry
  have hcl0 := amp3_clean dW G os U.2 hB8
  have hs2 : Real.sqrt 2 ≤ 2 := sqrt_two_le_two
  have hcl : ‖cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW os)) -
      cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 := by
    refine hcl0.trans ?_
    calc 2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ p / 8) ≤ 2 * 2 * ((1 / 2 : ℝ) ^ p / 8) := by gcongr
      _ = (1 / 2 : ℝ) ^ p / 2 := by ring
  refine ⟨hcl, ?_⟩
  -- three calls: the joint channel
  have hV := cleanV_isometry (dWA dW) (EOps.eval_mem_unitaryGroup
    (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW os))
  have hJU : (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))ᴴ *
      (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) = 1 := by
    have hUU : (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ *
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using U.2.1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cleanJ (dWA dW))ᴴ,
      cleanJ_isometry (dWA dW), Matrix.one_mul, hUU]
  have h := isometric_channel_error (norm_le_one_of_isometry hV) (norm_le_one_of_isometry hJU) hcl
  have e3 : 2 * ((1 / 2 : ℝ) ^ p / 2) = (1 / 2 : ℝ) ^ p := by ring
  rw [e3] at h
  exact h

end Channel

end RS

end Refined

end LinearQuerySynthesis
