import LinearQuerySynthesis.Consistency.AddressBuffer
import LinearQuerySynthesis.Consistency.BitCircInputs

/-! # Theorem A.1: the queried function on exactly its address-buffer input wires -/

/-!
Manuscript, `oracle_synthesis_10-12-26.tex` l.1661: "At each call, we correlate a zero-initialised oracle input
buffer with the computational-basis values of the controls and the Hadamard-transformed mask, using
CNOTs", and l.849: "a deterministic classical compiler constructs a Boolean circuit for a function
`f`".

In `Consistency/AddressBuffer.lean` every query of the elementary circuit reads only the
`Kq + awq = Prm.widthX` wires of the address buffer, and it is answered by `qOracleA`: the run of
`Prm.bitCirc U_in` on the *padded* input `Prm.bitIn a` (`widthX · wJ4` wires). Here the queried
function is the run of the Boolean circuit `Prm.bitCircA U_in` (`Consistency/BitCircInputs.lean`),
whose input wires are exactly the `widthX` buffer wires: wire `u` carries buffer bit `a_u`.

* `Elem.qOracleB`: the run of `Prm.bitCircA U_in` on the buffer bits.
* `Elem.qOracleB_eq`: it is `qOracleA`, for every `U_in` (no promise needed).
* `Elem.BitOKA`, `Elem.bitOKA`: `Prm.bitCircA_spec` (well formed on `widthX` input wires, at most
  `2^36 N⁴ T^13` gates, the oracle bit on every address).
* **`Elem.thm11_elementary_buf_block`, `_bit`, `_block_rz`, `_bit_rz`, `_clean1`, `_amp`**: the six
  endpoints `Elem.thm11_elementary_addr_*` with the queried function `qOracleB` and the circuit
  facts `BitOKA`.
* In `_amp` the counted compiler `Gen.compileC` still returns the padded circuit (a counted
  generator of `Prm.bitCircA` is not written); the clause says that its run on the padded input is
  the queried function `qOracleB`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Prm

open Matrix SLC Elem

variable (n p : ℕ)

/-- **The circuit on the address wires runs the padded circuit**: on the input assignment `qMask a`
of its `widthX` input wires, the output wire of `bitCircA U_in` carries the output of
`bitCirc U_in` on the padded input `bitIn a`, for every input matrix (no promise needed). -/
theorem run_bitCircA (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (a : Fin (widthX n p) → ZMod 2) :
    run (qMask a) (widthX n p) (bitCircA n p Uin) (bitOutA n p Uin) =
      run (bitIn n p a) (widthX n p * wJ4 n p) (bitCirc n p Uin) (bitOut n p Uin) := by
  have hW : 0 < wJ4 n p := by unfold wJ4; omega
  have h := run_qcomp (widthX n p) 0 0 [] [] (widthX n p) (wJ4 n p) (bitCirc n p Uin)
    (qMask a) (fun _ => 0) (fun _ _ => rfl) (fun j hj => by omega) hW (bitIn n p a)
    (fun u t hu ht => by
      rw [bitIn, inBits_inOf_W n p _ a hu ht, ite_eq_left hu, qMask, dite_eq_left hu])
    (fun i hi => inBits_ge _ hi) (bitOut n p Uin)
  have hqin : qIn (widthX n p) 0 0 (qMask a) (fun _ => 0) = qMask a := by
    funext i
    by_cases hi : i < widthX n p
    · simp [qIn, hi]
    · simp [qIn, qMask, hi]
  rw [hqin] at h
  exact h

end Prm

namespace Elem

open Matrix SLC

section Buf

variable (n p : ℕ)

/-- **The queried Boolean function on exactly the buffer wires**: the run of the Boolean circuit
`Prm.bitCircA U_in`, whose `Kq + awq = Prm.widthX` input wires are the wires of the address buffer
(input wire `u` carries the buffer bit `a_u`; `qMask a` is that input assignment). -/
def qOracleB (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (Kq n p + awq n p) → ZMod 2) : ZMod 2 :=
  run (qMask (K := Prm.widthX n p) a) (Prm.widthX n p) (Prm.bitCircA n p Uin)
    (Prm.bitOutA n p Uin)

/-- **The circuit on the buffer wires computes the function of `Consistency/AddressBuffer.lean`**,
for every input matrix. -/
theorem qOracleB_eq (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    qOracleB n p Uin = qOracleA n p Uin := by
  funext a
  exact Prm.run_bitCircA n p Uin a

/-- **The Boolean circuit on the buffer wires** `Prm.bitCircA U_in`: well formed on `widthX` input
wires, at most `2^{36} N⁴ T^{13}` gates, and on every state `a` of the address buffer its output
wire is the oracle bit `Prm.oracleBitX U_in a`. -/
abbrev BitOKA (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) : Prop :=
  WF (Prm.widthX n p) (Prm.bitCircA n p Uin) ∧
    (Prm.bitCircA n p Uin).length ≤ 2 ^ 36 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
    ∀ a : Fin (Kq n p + awq n p) → ZMod 2, qOracleB n p Uin a = Prm.oracleBitX n p Uin a

theorem bitOKA {U : unitaryGroup (Fin (2 ^ n)) ℂ}
    {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))} (hU : InOK n p U Uin) :
    BitOKA n p Uin := by
  obtain ⟨h1, -, h3, h4⟩ := Prm.bitCircA_spec n p Uin U hU
  exact ⟨h1, h3, fun a => h4 a⟩

/-- **Theorem A.1 in elementary gates, the clean block, with the queried function on exactly its
buffer wires.** `thm11_elementary_addr_block`, the query being the run of the Boolean circuit
`Prm.bitCircA U_in` on the `Kq + awq = Prm.widthX` wires of the address buffer (`qWordA`,
`qOracleB`). -/
theorem thm11_elementary_buf_block {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ widthA n p ∧ EOps.gates ops ≤ gatesA n p Lw ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, InOK n p U Uin → BitOKA n p Uin ∧
        (cleanV dW (EOps.eval (qWordA (qOracleB n p Uin)) ops))ᴴ *
            cleanV dW (EOps.eval (qWordA (qOracleB n p Uin)) ops) = 1 ∧
        ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval (qWordA (qOracleB n p Uin)) ops) -
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η := by
  obtain ⟨Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, h5, hb⟩ :=
    thm11_elementary_addr_block n p hwd hwL
  refine ⟨Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, h5, fun U Uin hU => ?_⟩
  obtain ⟨-, hV, hB⟩ := hb U Uin hU
  rw [qOracleB_eq]
  exact ⟨bitOKA n p hU, hV, hB⟩

/-- **The discarded-workspace channel, with the queried function on exactly its buffer wires.**
`thm11_elementary_addr_bit` for `qOracleB`. -/
theorem thm11_elementary_buf_bit {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ widthA n p ∧ EOps.gates ops ≤ gatesA n p Lw ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, InOK n p U Uin → BitOKA n p Uin ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWordA (qOracleB n p Uin)) ops))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          (4 * ((1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η)) := by
  obtain ⟨Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, h5, hb⟩ :=
    thm11_elementary_addr_bit n p hwd hwL
  refine ⟨Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, h5, fun U Uin hU => ?_⟩
  obtain ⟨-, hD⟩ := hb U Uin hU
  rw [qOracleB_eq]
  exact ⟨bitOKA n p hU, hD⟩

end Buf

/-- **The clean block with the rotation synthesis, the queried function on exactly its buffer
wires.** `thm11_elementary_addr_block_rz` for `qOracleB`. -/
theorem thm11_elementary_buf_block_rz (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ 30 * PA n p ∧
      EOps.gates ops ≤ 20000000000 * ZE n p ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) + 530000 * ZE n p * PA n p ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, InOK n p U Uin → BitOKA n p Uin ∧
        (cleanV dW (EOps.eval (qWordA (qOracleB n p Uin)) ops))ᴴ *
            cleanV dW (EOps.eval (qWordA (qOracleB n p Uin)) ops) = 1 ∧
        ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval (qWordA (qOracleB n p Uin)) ops) -
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
  obtain ⟨c, k, hc0, hw⟩ := thm11_elementary_addr_block_rz hRz
  refine ⟨c, k, hc0, fun n p => ?_⟩
  obtain ⟨wd, hlen, Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, hb⟩ := hw n p
  refine ⟨wd, hlen, Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, fun U Uin hU => ?_⟩
  obtain ⟨-, hV, hB⟩ := hb U Uin hU
  rw [qOracleB_eq]
  exact ⟨bitOKA n p hU, hV, hB⟩

/-- **Theorem A.1 in elementary gates with the rotation synthesis, the queried function on exactly
its buffer wires.** `thm11_elementary_addr_bit_rz` for `qOracleB`: every query reads only the
`Kq + awq` wires of the address buffer and is answered by the run of the Boolean circuit
`Prm.bitCircA U_in` on those wires; the channel that discards the workspace is within diamond norm
`2^{-p}` of `ρ ↦ U ρ U†`. -/
theorem thm11_elementary_buf_bit_rz (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ 30 * PA n p ∧
      EOps.gates ops ≤ 20000000000 * ZE n p ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) + 530000 * ZE n p * PA n p ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, InOK n p U Uin → BitOKA n p Uin ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWordA (qOracleB n p Uin)) ops))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨c, k, hc0, hw⟩ := thm11_elementary_addr_bit_rz hRz
  refine ⟨c, k, hc0, fun n p => ?_⟩
  obtain ⟨wd, hlen, Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, hb⟩ := hw n p
  refine ⟨wd, hlen, Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, fun U Uin hU => ?_⟩
  obtain ⟨-, hD⟩ := hb U Uin hU
  rw [qOracleB_eq]
  exact ⟨bitOKA n p hU, hD⟩

/-- **Clean isometry and joint channel, one traversal at precision `2p`, the queried function on
exactly its buffer wires.** `thm11_elementary_addr_clean1` for `qOracleB`. -/
theorem thm11_elementary_buf_clean1 (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * (2 * p) + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n (2 * p) Wr nW))) (dW : Fin n ↪ XA n (2 * p) Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n (2 * p) Wr nW) ≤ 30 * PA n (2 * p) ∧
      EOps.gates ops ≤ 20000000000 * ZE n (2 * p) ^ 6 *
        (⌈c * ((4 * n + 5 * (2 * p) + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) +
          530000 * ZE n (2 * p) * PA n (2 * p) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, InOK n (2 * p) U Uin → BitOKA n (2 * p) Uin ∧
        ‖cleanV dW (EOps.eval (qWordA (qOracleB n (2 * p) Uin)) ops) -
            cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV dW (EOps.eval (qWordA (qOracleB n (2 * p) Uin)) ops)) -
            Channels.conjMap (cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨c, k, hc0, hw⟩ := thm11_elementary_addr_clean1 hRz
  refine ⟨c, k, hc0, fun n p => ?_⟩
  obtain ⟨wd, hlen, Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, hb⟩ := hw n p
  refine ⟨wd, hlen, Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, fun U Uin hU => ?_⟩
  obtain ⟨-, hcl, hD⟩ := hb U Uin hU
  rw [qOracleB_eq]
  exact ⟨bitOKA n (2 * p) hU, hcl, hD⟩

/-- **Clean isometry and joint channel with three calls, the queried function on exactly its
buffer wires.** `thm11_elementary_addr_amp` for `qOracleB`: every query of all three calls reads
only the address buffer and is answered by the run of the Boolean circuit `Prm.bitCircA U_in` on
those `Kq + awq = Prm.widthX` wires. The counted compiler `Gen.compileC n p U_in` (cost at most
`2^101 N⁴ T²³`) returns the padded circuit, whose run on the padded input `Prm.bitIn a` is the same
function `qOracleB n p U_in a`. -/
theorem thm11_elementary_buf_amp (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      EOps.looks (amp3Ops dW ops) = 3 * EOps.looks ops ∧
      (∀ o ∈ amp3Ops dW ops, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ ops ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      Fintype.card (XA n p Wr nW ⊕ Sc dW) ≤ 90 * PA n p + 9 ∧
      EOps.gates (amp3Ops dW ops) ≤ 3 * (20000000000 * ZE n p ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) + 530000 * ZE n p * PA n p) +
          18240 * PA n p + 1762 ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, InOK n p U Uin → BitOKA n p Uin ∧
        ((Gen.compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) ∧
          ∀ a : Fin (Kq n p + awq n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Gen.compileC n p Uin).val.1
              (Gen.compileC n p Uin).val.2 = qOracleB n p Uin a) ∧
        ‖cleanV (dWA dW) (EOps.eval (fun t y => qWordA (qOracleB n p Uin) t (y ∘ Sum.inl))
              (amp3Ops dW ops)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWordA (qOracleB n p Uin) t (y ∘ Sum.inl)) (amp3Ops dW ops))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨c, k, hc0, hw⟩ := thm11_elementary_addr_amp hRz
  refine ⟨c, k, hc0, fun n p => ?_⟩
  obtain ⟨wd, hlen, Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, h5, h6, hb⟩ := hw n p
  refine ⟨wd, hlen, Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, h5, h6, fun U Uin hU => ?_⟩
  obtain ⟨-, hgen, hcl, hD⟩ := hb U Uin hU
  rw [qOracleB_eq]
  exact ⟨bitOKA n p hU, hgen, hcl, hD⟩

end Elem

end LinearQuerySynthesis
