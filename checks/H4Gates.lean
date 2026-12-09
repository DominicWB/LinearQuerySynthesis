import LinearQuerySynthesis.Refined.CoefGates
import LinearQuerySynthesis.Refined.GradGates
import LinearQuerySynthesis.Refined.RefPrep
import LinearQuerySynthesis.Refined.GridQft
import LinearQuerySynthesis.Refined.CoefLook
import LinearQuerySynthesis.Refined.CtrlGates
import LinearQuerySynthesis.CheckAudit

open scoped Matrix

/-! The two gadgets of Appendix H.4 as lists of `H`, `T`, `T†` and CNOT gates on wires.

`Refined.CoefG`: one amplification round `roundW cw k` of the coefficient-selected rotation, on the
system wires `X` (with the record wires `cw : Fin (2r + 5) ↪ X`: the bits of `|a|`, `|b|`, their signs,
and the target) and `10r + 13` workspace wires. For every record `ρ` of a system register `S` whose
coefficients satisfy `|a ρ|, |b ρ| ≤ 2^r` and lie within `2^{-r}` (after division by `2^r`) of the
cosine and sine of `D_ρ = c_ρ I - i s_ρ P` (`P = σ_y`, `σ_z` or `I`), the round implements `⊕_ρ D_ρ` to
`8·2^{-r}` on the clean workspace, and the reversed round implements `⊕_ρ D_ρ†` to the same error.

`Refined.GradG`: the binary Fourier transform on `k ≤ E` data wires from Hadamards and controlled
modular additions into an `E`-qubit reference register, on `9E + 1` workspace wires. On the ideal
phase-gradient reference it is exact (`qftW_mul_refJ`, bit-reversed output; `qftWS_mul_refJ`, output in
order), with at most `618 k (k + 1)` gates (plus the bit reversal).

`Refined.RefP`: the reference prepared in the same gates, one Hadamard and one coefficient rotation
by `c_j I - i s_j Z` (`c_j - i s_j = e^{iπ 2^j/2^E}`) per reference qubit, with the coefficients given
as `r`-bit integers satisfying `RefP.CoefOK` (the rounded values `RefP.abR` do). The Fourier transform
conjugated by the preparation implements `fourS l` on the data with every other wire clean, to
`2·E·8·2^{-r}`, with `2E(2742r + 4587)` gates besides the transform and `|X| + 9E + 12r + 18` wires.
In `RefPrep.lean` itself, classical computation of the exact rounded values `RefP.abR` is not formalised; computed admissible coefficients `GenA2.abE` satisfying `RefP.CoefOK` are verified in `Consistency/GenA2U2Acc.lean` (`abE_ok`) and `Consistency/GenA2U2Cost.lean` (`abEC_val`, `abEC_cost_poly`).

`Refined.GridQ`: the transforms of all registers of the binary grid (`e_*` wires for the degree
register, `e_{u+1}` wires for each register `(u, h)`) on one reference implement the grid Fourier
transform `Bin.fourierMat` of the refined encoders. With the reference of `e_*` qubits prepared and
unprepared once, the error on clean wires is `2·e_*·8·2^{-r}`, with at most
`2e_*(2742r + 4587) + 675(e_*² + 6mL) + 618(e_* + 2mL)` gates (`∑_u e_u² < 6L`) and
`10e_* + 2mL + 12r + 18` wires.

`Refined.CoefL`: the rotation with its record written by a lookup into clean record wires and erased
by the same lookup. If every word of the lookup on the clean codes is the record word of valid
coefficients, the unit implements `⊕_ρ D_ρ` on every superposition of records to `8·2^{-r}`, with two
lookups and `2666r + 4396` gates.

`Refined.CtrlG`: any circuit of `H`, `T`, `T†` and CNOT gates controlled gate by gate with one clean
ancilla (`𝓗 = (SH)T(SH)†` conjugating a controlled `σ_z` for `H`, `T` on a computed AND, a Toffoli
for CNOT), exactly, with at most `39` gates per gate; the coefficient rotation conditioned on a bit
implements `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ (⊕_ρ D_ρ)` to `8·2^{-r}` with at most `39(2666r + 4396)` gates.

This file checks the gadgets. The assembled direct-wire circuit and its counts at channel
precision are covered by `Refined.RS.refined_wire_sharp_channel` in `Refined/LinW.lean`. -/

open LinearQuerySynthesis Refined Elem in
example {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ} {cw : Fin (2 * r + 5) ↪ X} {R : Type*}
    [Fintype R] [DecidableEq R] (S : CoefG.Sys r cw R) (k : CoefG.PK) {c s : R → ℝ}
    (ha : ∀ ρ, (S.a ρ).natAbs ≤ 2 ^ r) (hb : ∀ ρ, (S.b ρ).natAbs ≤ 2 ^ r)
    (hcs : ∀ ρ, c ρ ^ 2 + s ρ ^ 2 = 1)
    (hc : ∀ ρ, |(S.a ρ : ℝ) / 2 ^ r - c ρ| ≤ 1 / 2 ^ r)
    (hs : ∀ ρ, |(S.b ρ : ℝ) / 2 ^ r - s ρ| ≤ 1 / 2 ^ r) :
    Impl (CoefG.cleanE S) (CoefG.roundW cw k).eval
      (ctrl fun ρ => Gadget.rotD (c ρ) (s ρ) (CoefG.PK.mat k)) (8 * (1 / 2 ^ r)) ∧
    (CoefG.roundW cw k).length ≤ 2666 * r + 4396 :=
  ⟨CoefG.roundW_impl S k ha hb hcs hc hs, CoefG.length_roundW_le cw k⟩

open LinearQuerySynthesis Refined Elem in
example {X : Type*} [Fintype X] [DecidableEq X] {E : ℕ} {l : List X} (hnd : l.Nodup)
    (hlen : l.length ≤ E) :
    (GradG.qftWS E l).eval * GradG.refJ E = GradG.refJ E * fourS l ∧
    (GradG.refJ (X := X) E)ᴴ * GradG.refJ (X := X) E = 1 :=
  ⟨GradG.qftWS_mul_refJ hnd hlen, GradG.refJ_isometry⟩

open LinearQuerySynthesis Refined Elem in
example {X : Type*} [Fintype X] [DecidableEq X] {E r : ℕ} {l : List X} (hnd : l.Nodup)
    (hlen : l.length ≤ E) :
    Impl (RefP.dE X E r) (RefP.refConj r (RefP.abR r E) (GradG.qftWS E l)).eval (fourS l)
      (2 * (E * (8 * (1 / 2 ^ r)))) ∧
    (RefP.refConj (X := X) r (RefP.abR r E) (GradG.qftWS E l)).length ≤
      2 * E * (2742 * r + 4587) + (618 * l.length * (l.length + 1) + 57 * l.length * l.length) ∧
    Fintype.card (RefP.Wf X E r) = Fintype.card X + 9 * E + 12 * r + 18 :=
  ⟨RefP.refQftS_impl (RefP.abR_ok r E) hnd hlen,
    (RefP.length_refConj_le _ _).trans (Nat.add_le_add_left (GradG.length_qftWS_le l) _),
    RefP.card_Wf⟩

set_option synthInstance.maxSize 1024 in
open LinearQuerySynthesis Refined Elem in
example {L m r : ℕ} (hL : 1 ≤ L) :
    Impl ((RefP.dE (GridQ.GW L m) (estar L) r).comp (GridQ.bgEnc L m))
      (RefP.refConj r (RefP.abR r (estar L)) (GridQ.bgQft L m)).eval
      (Bin.fourierMat (L := L) (nR := m)) (2 * (estar L * (8 * (1 / 2 ^ r)))) ∧
    (RefP.refConj r (RefP.abR r (estar L)) (GridQ.bgQft L m)).length ≤
      2 * estar L * (2742 * r + 4587) + 675 * (estar L ^ 2 + 6 * m * L) +
        618 * (estar L + 2 * m * L) ∧
    Fintype.card (RefP.Wf (GridQ.GW L m) (estar L) r) ≤ 10 * estar L + 2 * m * L + 12 * r + 18 :=
  ⟨GridQ.refGridQft_impl L m (RefP.abR_ok r (estar L)), GridQ.length_refGridQft_le L m r _ hL,
    GridQ.card_gridWf L m r hL⟩

open LinearQuerySynthesis Refined Elem in
example {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ} {cw : Fin (2 * r + 5) ↪ X} {R : Type*}
    [Fintype R] [DecidableEq R] (S : CoefL.ClnSys r cw R) (k : CoefG.PK) {a b : R → ℤ}
    {c s : R → ℝ} (ha : ∀ ρ, (a ρ).natAbs ≤ 2 ^ r) (hb : ∀ ρ, (b ρ).natAbs ≤ 2 ^ r)
    (hcs : ∀ ρ, c ρ ^ 2 + s ρ ^ 2 = 1) (hc : ∀ ρ, |(a ρ : ℝ) / 2 ^ r - c ρ| ≤ 1 / 2 ^ r)
    (hs : ∀ ρ, |(b ρ : ℝ) / 2 ^ r - s ρ| ≤ 1 / 2 ^ r) {T : Type*}
    (G : T → St (CoefG.Wg X r) → Fin (2 * r + 4) → ZMod 2) (t : T)
    (hG : ∀ q, G t ((CoefL.cleanL S).enc q) = CoefL.recW r (a q.1) (b q.1)) :
    Impl (CoefL.cleanL S) (EOps.eval G (CoefL.lookE t cw (CoefG.roundW cw k)))
      (ctrl fun ρ => Gadget.rotD (c ρ) (s ρ) (CoefG.PK.mat k)) (8 * (1 / 2 ^ r)) ∧
    EOps.looks (CoefL.lookE t cw (CoefG.roundW cw k)) = 2 ∧
    EOps.gates (CoefL.lookE t cw (CoefG.roundW cw k)) ≤ 2666 * r + 4396 :=
  ⟨CoefL.lookRound_impl S k ha hb hcs hc hs G t hG, CoefL.lookE_looks t cw _,
    CoefL.lookE_roundW_gates t cw k⟩

open LinearQuerySynthesis Refined Elem in
example {W : Type*} [Fintype W] [DecidableEq W] (c : ECirc W) :
    (CtrlG.ctrlC c).eval * (CtrlG.cE W).emb = (CtrlG.cE W).emb * CtrlG.cM c.eval ∧
    (CtrlG.ctrlC c).length ≤ 39 * c.length ∧
    CtrlG.calH * Matrix.diagonal sgn * CtrlG.calHᴴ = matH :=
  ⟨CtrlG.ctrlC_mul c, CtrlG.length_ctrlC_le c, CtrlG.calH_Z⟩

#lqs_detail
#check @LinearQuerySynthesis.Refined.CoefG.cmpG_spec
#lqs_detail
#check @LinearQuerySynthesis.Refined.CoefG.roundW_mul
#lqs_detail
#check @LinearQuerySynthesis.Refined.CoefG.roundW_adj_impl
#lqs_detail
#check @LinearQuerySynthesis.Refined.GradG.addRC_perm
#lqs_detail
#check @LinearQuerySynthesis.Refined.GradG.qftW_mul_refJ
#lqs_detail
#check @LinearQuerySynthesis.Refined.GradG.length_qftWS_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefP.refConj_impl
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefP.refQft_impl
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefP.CoefOK
#lqs_detail
#check @LinearQuerySynthesis.Refined.GridQ.fourM_bgrid
#lqs_detail
#check @LinearQuerySynthesis.Refined.GridQ.refConj_kick_impl
#lqs_detail
#check @LinearQuerySynthesis.Refined.CtrlG.ctrlRound_impl

set_option maxHeartbeats 0 in
#audit_axioms [
  LinearQuerySynthesis.Refined.CoefG.cmpG_spec,
  LinearQuerySynthesis.Refined.CoefG.vW_mul,
  LinearQuerySynthesis.Refined.CoefG.roundW_mul,
  LinearQuerySynthesis.Refined.CoefG.roundW_impl,
  LinearQuerySynthesis.Refined.CoefG.roundW_adj_impl,
  LinearQuerySynthesis.Refined.CoefG.length_roundW_le,
  LinearQuerySynthesis.Refined.GradG.addRC_perm,
  LinearQuerySynthesis.Refined.GradG.qftW_mul,
  LinearQuerySynthesis.Refined.GradG.qftW_mul_refJ,
  LinearQuerySynthesis.Refined.GradG.qftWS_mul_refJ,
  LinearQuerySynthesis.Refined.GradG.length_qftW_le,
  LinearQuerySynthesis.Refined.GradG.length_qftWS_le,
  LinearQuerySynthesis.Refined.RefP.rotQ_impl,
  LinearQuerySynthesis.Refined.RefP.stepJ_impl,
  LinearQuerySynthesis.Refined.RefP.prod_uJ,
  LinearQuerySynthesis.Refined.RefP.prepW_impl,
  LinearQuerySynthesis.Refined.RefP.prep_err,
  LinearQuerySynthesis.Refined.RefP.refConj_impl,
  LinearQuerySynthesis.Refined.RefP.refQft_impl,
  LinearQuerySynthesis.Refined.RefP.refQftS_impl,
  LinearQuerySynthesis.Refined.RefP.abR_ok,
  LinearQuerySynthesis.Refined.RefP.length_refConj_le,
  LinearQuerySynthesis.Refined.RefP.card_Wf,
  LinearQuerySynthesis.Refined.GridQ.Kick.append,
  LinearQuerySynthesis.Refined.GridQ.Kick.adj,
  LinearQuerySynthesis.Refined.GridQ.kick_data,
  LinearQuerySynthesis.Refined.GridQ.kick_qftP,
  LinearQuerySynthesis.Refined.GridQ.refConj_kick_impl,
  LinearQuerySynthesis.Refined.GridQ.fourM_bgrid,
  LinearQuerySynthesis.Refined.GridQ.refGridQft_impl,
  LinearQuerySynthesis.Refined.GridQ.length_refGridQft_le,
  LinearQuerySynthesis.Refined.GridQ.card_gridWf,
  LinearQuerySynthesis.Refined.CoefL.lookRound_impl,
  LinearQuerySynthesis.Refined.CoefL.lookRound_adj_impl,
  LinearQuerySynthesis.Refined.CoefL.lookE_roundW_gates,
  LinearQuerySynthesis.Refined.CtrlG.calH_Z,
  LinearQuerySynthesis.Refined.CtrlG.ctrlG_mul,
  LinearQuerySynthesis.Refined.CtrlG.ctrlC_mul,
  LinearQuerySynthesis.Refined.CtrlG.length_ctrlC_le,
  LinearQuerySynthesis.Refined.CtrlG.Impl.ctrlC,
  LinearQuerySynthesis.Refined.CtrlG.ctrlRound_impl,
  LinearQuerySynthesis.Refined.CtrlG.length_ctrlRound_le
]
