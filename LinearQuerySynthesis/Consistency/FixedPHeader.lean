import LinearQuerySynthesis.Consistency.FixedPJoint
import LinearQuerySynthesis.Consistency.SubcubicHeader.File

/-!
# The self-describing gate-list file of Theorem A.2 at fixed accuracy

`oracle_synthesis_10-12-26.tex:883` ("evaluating the compiled list at one input costs
`O(N³n³)` bit operations") and `:2725` ("the time to evaluate it at any input"). In
`Refined.RS.GenA2.thm_main_gen_D_fixed_p_joint` the evaluator `BitEval.evalBits v G inp code` takes
the operand width `v` and the gate count `G` as arguments taken from the circuit, not from the
written list. This module states the self-contained form:

* the file is `SubcubicHeader.header v G` (the format of the randomised file:
  `v` one-bits, a zero bit, then `G` in `v` little-endian bits) followed by the written list;
* `BitEval.evalBitsH data inp`: its only inputs are the file and the address. It reads `v` and `G`
  from the header with the charged readers of `SubcubicHeader.evaluateH` (`SubcubicHeader.readU`,
  `WiredEvaluation.readC`) and runs `BitEval.evalBits v G inp` on the rest of the file;
* `RS.GenA2.thm_main_gen_D_fixed_p_header`: `thm_main_gen_D_fixed_p_joint` with the per-address
  clause for `evalBitsH` on the header file, at cost `O_p(N³ (n + 1)³)`.

**What is charged** (all in `Exec.Cnt`): the header reads as in `SubcubicHeader.evaluateH`
(`2` per bit read and `cN` per counter step, at most `SubcubicHeader.headerCharge v`), plus
everything `evalBits` charges in its indexed bit model (`Combined/BitEvaluation.lean`: one unit per
tape bit, `v + 1` per indexed read or write, the cursor increments, one per Boolean operation).
The primitives that `evalBits` leaves uncharged stay uncharged: the initial `v`-bit zero cursor,
the loop control over the `G` gates and the delivery of the address list; they now use the `v` and
`G` read from the file.

`SubcubicHeader.evaluateH` itself is not reused: it runs `EvaluateBit.evaluate` (array cells,
`O((v + 1)³)` per gate), whose proved bound would give `(n + 1)⁵`, whereas the `(n + 1)³` bound of
Theorem A.2 is proved for `evalBits` (`O(v)` per gate). The header, the readers and their lemmas
are reused unchanged.

**Writing.** The `IBC.Writes` clause is unchanged: the program writes the header-less list
`IBC.serial v D.gates`. The header is `SubcubicHeader.header v G` prepended to that output; no
machine-model (`IBC`) writing bound is stated for the header itself.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis.Refined.BitEval

open SLC Gen Exec RandomSubcubic

/-- **The header evaluator for the written gate list.** Its only inputs are the file `data` and
the address bits `inp`. It reads the width `v` with `SubcubicHeader.readU`, then the gate count `G`
with `WiredEvaluation.readC v` (the readers of `SubcubicHeader.evaluateH`), and runs
`evalBits v G inp` on the rest of the file. Charged in `Exec.Cnt`: every header bit read and every
counter step of the two readers, plus everything `evalBits` charges (loading the address bits, and
per gate the tape bits, the indexed reads and write, the cursor increment and the operation). The
`v`-bit zero cursor, the loop control over the `G` gates and the delivery of `inp` are uncharged,
as in `evalBits`. -/
def evalBitsH (data : List Bool) (inp : List (ZMod 2)) : Cnt (ZMod 2) := do
  let h ← SubcubicHeader.readU data
  let g ← WiredEvaluation.readC h.1 h.2
  evalBits h.1 g.1 inp g.2

/-- **Evaluating a header file** in `Exec.Cnt`: on `header v G ++ rest` with `G < 2^v` and
`0 < v`, `evalBitsH` returns the value of `evalBits v G inp rest`, at a cost at most that
evaluation's cost plus `SubcubicHeader.headerCharge v` for the charged header reads. -/
theorem evalBitsH_header (v G : ℕ) (hG : G < 2 ^ v) (hv : 0 < v) (inp : List (ZMod 2))
    (rest : List Bool) :
    (evalBitsH (SubcubicHeader.header v G ++ rest) inp).val = (evalBits v G inp rest).val ∧
    (evalBitsH (SubcubicHeader.header v G ++ rest) inp).cost ≤
      (evalBits v G inp rest).cost + SubcubicHeader.headerCharge v := by
  have e : SubcubicHeader.header v G ++ rest =
      List.replicate v true ++ false :: ((ProductSerial.bitsC v G []).val ++ rest) := by
    simp [SubcubicHeader.header]
  have hu := SubcubicHeader.readU_unary_val v ((ProductSerial.bitsC v G []).val ++ rest)
  have hc := SubcubicHeader.readU_unary_cost v v le_rfl ((ProductSerial.bitsC v G []).val ++ rest)
  have hr := SubcubicHeader.readC_bits v G hG rest
  have hrc := WiredEvaluation.read_cost (le_refl v) hv ((ProductSerial.bitsC v G []).val ++ rest)
  rw [e]
  constructor
  · simp only [evalBitsH, val_bind, hu, hr]
  · simp only [evalBitsH, cost_bind, hu, hr]
    unfold SubcubicHeader.headerCharge
    omega

/-- Loading `xs` costs at least one unit per bit in `Exec.Cnt` (each indexed write is charged at
least `1`). A lower bound on a cost. -/
theorem loadC_length_le_cost : ∀ (xs : List (ZMod 2)) (m : Mem) (cur : List Bool),
    xs.length ≤ (loadC xs m cur).cost
  | [], _, _ => Nat.zero_le _
  | x :: xs, m, cur => by
    have h := loadC_length_le_cost xs (Function.update m (num cur) x) (incC cur).val
    simp only [loadC, cost_bind, wrC, List.length_cons]
    omega

/-- `evalBits` costs at least the number of address bits in `Exec.Cnt` (it loads them all). A
lower bound on a cost. -/
theorem length_le_evalBits_cost (v G : ℕ) (inp : List (ZMod 2)) (code : List Bool) :
    inp.length ≤ (evalBits v G inp code).cost := by
  have h := loadC_length_le_cost inp (fun _ => 0) (List.replicate v false)
  simp only [evalBits, cost_bind, cost_pure]
  omega

/-- The header reading charge is cubic: `SubcubicHeader.headerCharge v ≤ 64 (v + 1)³`. A
statement about numbers; no cost. -/
theorem headerCharge_le_cube (v : ℕ) : SubcubicHeader.headerCharge v ≤ 64 * (v + 1) ^ 3 := by
  unfold SubcubicHeader.headerCharge WiredEvaluation.readCharge cB
  ring_nf
  omega

/-- **The header charge at fixed accuracy**: if `k + G + 1 ≤ M · N³ (n + 1)³` (`N = 2^n`), then
for the width `v = EvaluateBit.width k G = 3 + ⌈log₂(k + G + 1)⌉`,
`SubcubicHeader.headerCharge v ≤ 64 (M + 10)³ · N³ (n + 1)³`. A statement about numbers; no
cost. -/
theorem headerCharge_width_le (k G n M : ℕ) (h : k + G + 1 ≤ M * ((2 ^ n) ^ 3 * (n + 1) ^ 3)) :
    SubcubicHeader.headerCharge (EvaluateBit.width k G) ≤
      64 * (M + 10) ^ 3 * ((2 ^ n) ^ 3 * (n + 1) ^ 3) := by
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hM : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
  have hX : (2 ^ n) ^ 3 * (n + 1) ^ 3 ≤ 2 ^ (6 * n) := by
    calc (2 ^ n) ^ 3 * (n + 1) ^ 3 ≤ (2 ^ n) ^ 3 * (2 ^ n) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 3)
      _ = 2 ^ (6 * n) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hpow : k + G + 1 ≤ 2 ^ (M + 6 * n) := by
    rw [pow_add]
    exact h.trans (Nat.mul_le_mul hM hX)
  have hc : Nat.clog 2 (k + G + 1) ≤ M + 6 * n := Nat.clog_le_of_le_pow hpow
  have hv : EvaluateBit.width k G + 1 ≤ (M + 10) * (n + 1) := by
    have e : (M + 10) * (n + 1) = M * n + M + 10 * n + 10 := by ring
    unfold EvaluateBit.width
    omega
  have h3 : (EvaluateBit.width k G + 1) ^ 3 ≤ (M + 10) ^ 3 * (n + 1) ^ 3 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hv 3
  have h1 : 0 < (2 ^ n) ^ 3 := by positivity
  calc SubcubicHeader.headerCharge (EvaluateBit.width k G)
      ≤ 64 * (EvaluateBit.width k G + 1) ^ 3 := headerCharge_le_cube _
    _ ≤ 64 * ((M + 10) ^ 3 * (n + 1) ^ 3) := Nat.mul_le_mul_left _ h3
    _ ≤ 64 * ((M + 10) ^ 3 * ((2 ^ n) ^ 3 * (n + 1) ^ 3)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h1))
    _ = 64 * (M + 10) ^ 3 * ((2 ^ n) ^ 3 * (n + 1) ^ 3) := by ring

/-- **Transfer of a fixed-accuracy evaluation bound to the header evaluator.** If
`evalBits (EvaluateBit.width k G) G inp rest` (with `inp.length = k`) returns `b` at `Exec.Cnt` cost
at most `Cev · N³ (n + 1)³` and `G ≤ Ksz · N³ (n + 1)²` (`N = 2^n`), then `evalBitsH` on
`header (EvaluateBit.width k G) G ++ rest` returns `b` at cost at most
`(Cev + 64 (Cev + Ksz + 11)³) · N³ (n + 1)³`. Charged as in `evalBitsH`. -/
theorem header_transfer_bits {k G n Cev Ksz : ℕ} (rest : List Bool) (inp : List (ZMod 2))
    (hk : inp.length = k) {b : ZMod 2}
    (hv : (evalBits (EvaluateBit.width k G) G inp rest).val = b)
    (hc : (evalBits (EvaluateBit.width k G) G inp rest).cost ≤ Cev * (2 ^ n) ^ 3 * (n + 1) ^ 3)
    (hG : G ≤ Ksz * ((2 ^ n) ^ 3 * (n + 1) ^ 2)) :
    (evalBitsH (SubcubicHeader.header (EvaluateBit.width k G) G ++ rest) inp).val = b ∧
    (evalBitsH (SubcubicHeader.header (EvaluateBit.width k G) G ++ rest) inp).cost ≤
      (Cev + 64 * (Cev + Ksz + 11) ^ 3) * (2 ^ n) ^ 3 * (n + 1) ^ 3 := by
  obtain ⟨h1, h2⟩ := evalBitsH_header (EvaluateBit.width k G) G
    (SubcubicHeader.lt_two_pow_width k G)
    (lt_of_lt_of_le (by norm_num) (SubcubicHeader.three_le_width k G)) inp rest
  refine ⟨h1.trans hv, ?_⟩
  have hk' := length_le_evalBits_cost (EvaluateBit.width k G) G inp rest
  have e1 : Cev * (2 ^ n) ^ 3 * (n + 1) ^ 3 = Cev * ((2 ^ n) ^ 3 * (n + 1) ^ 3) := by ring
  have hG' : G ≤ Ksz * ((2 ^ n) ^ 3 * (n + 1) ^ 3) :=
    hG.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by norm_num))))
  have hX : 1 ≤ (2 ^ n) ^ 3 * (n + 1) ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hsum : k + G + 1 ≤ (Cev + Ksz + 1) * ((2 ^ n) ^ 3 * (n + 1) ^ 3) := by
    have e : (Cev + Ksz + 1) * ((2 ^ n) ^ 3 * (n + 1) ^ 3) = Cev * ((2 ^ n) ^ 3 * (n + 1) ^ 3) +
        Ksz * ((2 ^ n) ^ 3 * (n + 1) ^ 3) + (2 ^ n) ^ 3 * (n + 1) ^ 3 := by ring
    omega
  have hh := headerCharge_width_le k G n (Cev + Ksz + 1) hsum
  have e2 : (Cev + 64 * (Cev + Ksz + 11) ^ 3) * (2 ^ n) ^ 3 * (n + 1) ^ 3 =
      Cev * ((2 ^ n) ^ 3 * (n + 1) ^ 3) +
        64 * (Cev + Ksz + 1 + 10) ^ 3 * ((2 ^ n) ^ 3 * (n + 1) ^ 3) := by ring
  omega

end LinearQuerySynthesis.Refined.BitEval

namespace LinearQuerySynthesis.Refined.RS.GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Exec CoefA RandomSubcubic Elem.GenQ Gen

/-- **Fixed-accuracy writing and one-address evaluation of the self-describing file**: there is
one classical program `P_C` such that for every fixed `p : ℕ` there are constants `Cgen_p`, `Ksz_p`
and `C_p` such that for every `n : ℕ` and every input `Uin` satisfying the operator-norm promise
`AddrP.AdmW n p Uin`, with `D = WireD.oracleCircD n p (rCh n p) Uin ...` and
`w = EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length`: `P_C` writes the header-less
serialized gate list `IBC.serial w D.gates` within `Cgen_p * ((2 ^ n) ^ 3 * (n + 1) ^ 4)` indexed bit
operations (`IBC.Writes`, as in `thm_main_gen_D_fixed_p_joint`), `D` has at most
`Ksz_p * ((2 ^ n) ^ 3 * (n + 1) ^ 2)` gates, and for every address `a`, the header evaluator
`BitEval.evalBitsH`, whose only inputs are the file `SubcubicHeader.header w D.gates.length ++`
(the bit list output by `P_C`) and the address bits, returns the oracle bit
`Bin.OWA.oracleBitWireA n p (rCh n p) Uin a` at `Exec.Cnt` cost at most
`C_p * (2 ^ n) ^ 3 * (n + 1) ^ 3`. Charged: every header bit read and counter step of the readers
of `SubcubicHeader.evaluateH`, plus everything `BitEval.evalBits` charges (see `evalBitsH`). The
header is prepended to the written list; no machine-model writing bound is stated for it.
`C_p` is `C + 64 (C + Ksz_p + 11)³` for the constant `C` of `thm_main_gen_D_fixed_p_joint`. -/
theorem thm_main_gen_D_fixed_p_header :
    ∃ P_C : IBC.Prog, ∀ p : ℕ, ∃ Cgen_p Ksz_p C_p : ℕ, ∀ (n : ℕ)
      (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      AddrP.AdmW n p Uin →
      let D := WireD.oracleCircD n p (rCh n p) Uin
        (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
      IBC.Writes P_C (IBC.inU n p Uin)
          (IBC.serial (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length) D.gates)
          (Cgen_p * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) ∧
        D.gates.length ≤ Ksz_p * ((2 ^ n) ^ 3 * (n + 1) ^ 2) ∧
        ∀ a : Fin (OW.width n p (rCh n p)) → ZMod 2,
          let ans := BitEval.evalBitsH
            (SubcubicHeader.header (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length)
              D.gates.length ++ (P_C.run (IBC.St.init (IBC.inU n p Uin))).val.out) (List.ofFn a)
          ans.val = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a ∧
          ans.cost ≤ C_p * (2 ^ n) ^ 3 * (n + 1) ^ 3 := by
  obtain ⟨P_C, hJ⟩ := thm_main_gen_D_fixed_p_joint
  refine ⟨P_C, fun p => ?_⟩
  obtain ⟨Cgen_p, Ksz_p, C_p, hp⟩ := hJ p
  refine ⟨Cgen_p, Ksz_p, C_p + 64 * (C_p + Ksz_p + 11) ^ 3, fun n Uin hA => ?_⟩
  obtain ⟨hW, hlen, hev⟩ := hp n Uin hA
  refine ⟨hW, hlen, fun a => ?_⟩
  obtain ⟨heq, hval, hcost⟩ := hev a
  rw [← heq] at hval hcost
  exact BitEval.header_transfer_bits _ (List.ofFn a) List.length_ofFn hval hcost hlen

end LinearQuerySynthesis.Refined.RS.GenA2
