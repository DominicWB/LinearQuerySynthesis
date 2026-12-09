import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampD11.DefsW
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11j.RD
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11h.RD
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11h.Q
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10g.A1
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10h.EvalA2
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10h.A3
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowLayout
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements
import LinearQuerySynthesis.Consistency.PromiseA2WireProg
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW

/-! Supporting definitions and lemmas (`outR_ltD`, `rowSlotD_specW`, `oracleCircG_eval_at`, `oracleCircG_WF_at`, `oracleCircG_WF`, `oracleCircG_out`, ...). -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace WireD

open SLC SLC.WExp XC Exec Bin WireB

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

/-! ### The row slot with the Boolean-block decoder -/

/--  The output word of the row stage is a word of the program `progRD` (`outR_ltB`). -/
theorem outR_ltD (n p r : ℕ) : WireR.outR n p r < WireR.nIn n p r + (WireRD.progRD n p r).length := by
  have h1 := WireR.progR_length n p r
  have h2 := WireRS.progRS_length n p r
  have h3 := WireRD.progRD_length n p r
  omega

/--
 **The new row slot meets the slot interface with the base row value**
(`stage_circuitRD`, `GRS_out_w`).
-/
theorem rowSlotD_specW :
    (rowSlotD n p r).SpecW n p r (fun Uin a => WireRS.GRS n p r Uin a (WireR.outR n p r)) := by
  unfold rowSlotD
  have hl := outR_ltD n p r
  exact specW_mk (by have := WWrS_ge64 n p r; omega)
    (WireRD.stage_circuitRD (r := r) (idInB_admW n p) (fun _ => 0)).1
    fun Uin hA => ⟨fun k hk => WireR.srcR_lt hk, fun a => ⟨WireRS.GRS n p r Uin a,
      fun k hk => GRS_inpB a hk, (WireRD.stage_circuitRD hA a).2.1 _ hl,
      (WireRD.stage_circuitRD hA a).2.2.1 _ hl⟩⟩

/-! ### The generic assembly -/

/-- **Output evaluation of the four-slot generic assembly (`oracleCircG_eval_at`)** for slots satisfying
their respective admissibility predicates `AdT, AdC, AdR, AdQ` and `AddrP.AdmW`. -/
theorem oracleCircG_eval_at {T C R Q : Slot}
    {AdT AdC AdR AdQ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → Prop}
    {vT vC vR vQ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ}
    (hT : T.SpecA n p r AdT vT) (hC : C.SpecA n p r AdC vC) (hR : R.SpecA n p r AdR vR)
    (hQ : Q.SpecA n p r AdQ vQ) (hTA : AdT Uin) (hCA : AdC Uin) (hRA : AdR Uin) (hQA : AdQ Uin)
    (hA : AddrP.AdmW n p Uin) (a : Fin (OW.width n p r) → ZMod 2) :
    (oracleCircG n p r Uin T C R Q).eval a =
      ((vT Uin a : ℤ) : ZMod 2) + ((vC Uin a : ℤ) : ZMod 2) + ((vR Uin a : ℤ) : ZMod 2) +
        ((vQ Uin a : ℤ) : ZMod 2) := by
  -- the runs
  set w1 := WireM.w1run n p r Uin a with hw1
  set wT := run w1 (WireM.base2 n p r Uin) (gS n p r Uin T (WireM.base2 n p r Uin)) with hwT
  set wC := run wT (bC n p r Uin T) (gS n p r Uin C (bC n p r Uin T)) with hwC
  set wR := run wC (bR n p r Uin T C) (gS n p r Uin R (bR n p r Uin T C)) with hwR
  set wQ := run wR (bQG n p r Uin T C R) (gS n p r Uin Q (bQG n p r Uin T C R)) with hwQ
  have eC : bC n p r Uin T = WireM.base2 n p r Uin + (gS n p r Uin T (WireM.base2 n p r Uin)).length :=
    rfl
  have eR : bR n p r Uin T C = bC n p r Uin T + (gS n p r Uin C (bC n p r Uin T)).length := rfl
  have eQ : bQG n p r Uin T C R =
      bR n p r Uin T C + (gS n p r Uin R (bR n p r Uin T C)).length := rfl
  have eX : bXG n p r Uin T C R Q =
      bQG n p r Uin T C R + (gS n p r Uin Q (bQG n p r Uin T C R)).length := rfl
  have hbC : WireM.base2 n p r Uin ≤ bC n p r Uin T := by rw [eC]; omega
  have hbR : bC n p r Uin T ≤ bR n p r Uin T C := by rw [eR]; omega
  have hbQ : bR n p r Uin T C ≤ bQG n p r Uin T C R := by rw [eQ]; omega
  have hbX : bQG n p r Uin T C R ≤ bXG n p r Uin T C R Q := by rw [eX]; omega
  -- the four stages
  obtain ⟨vT', lT⟩ := hT.val hTA hA a w1 (WireM.base2 n p r Uin) le_rfl (fun t _ => rfl)
  obtain ⟨vC', lC⟩ := hC.val hCA hA a wT (bC n p r Uin T) hbC (fun t ht => run_lt _ _ _ ht)
  obtain ⟨vR', lR⟩ := hR.val hRA hA a wC (bR n p r Uin T C) (by omega)
    (fun t ht => by rw [hwC, run_lt _ _ _ (by omega), hwT, run_lt _ _ _ ht])
  obtain ⟨vQ', lQ⟩ := hQ.val hQA hA a wR (bQG n p r Uin T C R) (by omega)
    (fun t ht => by rw [hwR, run_lt _ _ _ (by omega), hwC, run_lt _ _ _ (by omega),
      hwT, run_lt _ _ _ ht])
  -- the output wires lie below the later stages
  rw [← eC] at lT
  rw [← eR] at lC
  rw [← eQ] at lR
  rw [← eX] at lQ
  -- the values at the end of the four stages
  have fT : wQ (oS n p r Uin T (WireM.base2 n p r Uin)) = ((vT Uin a : ℤ) : ZMod 2) := by
    rw [hwQ, run_lt _ _ _ (by omega), hwR, run_lt _ _ _ (by omega), hwC,
      run_lt _ _ _ (by omega)]
    exact vT'
  have fC : wQ (oS n p r Uin C (bC n p r Uin T)) = ((vC Uin a : ℤ) : ZMod 2) := by
    rw [hwQ, run_lt _ _ _ (by omega), hwR, run_lt _ _ _ (by omega)]
    exact vC'
  have fR : wQ (oS n p r Uin R (bR n p r Uin T C)) =
      ((vR Uin a : ℤ) : ZMod 2) := by
    rw [hwQ, run_lt _ _ _ (by omega)]
    exact vR'
  have fQ : wQ (oS n p r Uin Q (bQG n p r Uin T C R)) =
      ((vQ Uin a : ℤ) : ZMod 2) := vQ'
  -- the run of the circuit
  unfold BCirc.eval oracleCircG
  simp only []
  rw [run_append]
  show run (WireM.w1run n p r Uin a) (WireM.base2 n p r Uin)
    (gS n p r Uin T (WireM.base2 n p r Uin) ++ (gS n p r Uin C (bC n p r Uin T) ++
      (gS n p r Uin R (bR n p r Uin T C) ++
        (gS n p r Uin Q (bQG n p r Uin T C R) ++
          [Gt.xor (oS n p r Uin T (WireM.base2 n p r Uin)) (oS n p r Uin C (bC n p r Uin T)),
            Gt.xor (bXG n p r Uin T C R Q) (oS n p r Uin R (bR n p r Uin T C)),
            Gt.xor (bXG n p r Uin T C R Q + 1) (oS n p r Uin Q (bQG n p r Uin T C R))]))))
    (bXG n p r Uin T C R Q + 2) = _
  rw [run_append, ← hw1, ← hwT, ← eC, run_append, ← hwC, ← eR, run_append, ← hwR, ← eQ,
    run_append, ← hwQ, ← eX]
  rw [WireM.xor3_val wQ (by omega) lQ, fT, fC, fR, fQ]


/--
 **The generic gate list is well formed, for slots at any admissibility predicates** that the input
satisfies.
-/
theorem oracleCircG_WF_at {T C R Q : Slot}
    {AdT AdC AdR AdQ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → Prop}
    {vT vC vR vQ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ}
    (hT : T.SpecA n p r AdT vT) (hC : C.SpecA n p r AdC vC) (hR : R.SpecA n p r AdR vR)
    (hQ : Q.SpecA n p r AdQ vQ) (hTA : AdT Uin) (hCA : AdC Uin) (hRA : AdR Uin) (hQA : AdQ Uin)
    (hA : AddrP.AdmW n p Uin) :
    WF (OW.width n p r) (oracleCircG n p r Uin T C R Q).gates := by
  obtain ⟨a⟩ : Nonempty (Fin (OW.width n p r) → ZMod 2) := ⟨fun _ => 0⟩
  obtain ⟨p1, -, -⟩ := WireP.prog_circuit_w a hA
  have eC : bC n p r Uin T = WireM.base2 n p r Uin + (gS n p r Uin T (WireM.base2 n p r Uin)).length :=
    rfl
  have eR : bR n p r Uin T C = bC n p r Uin T + (gS n p r Uin C (bC n p r Uin T)).length := rfl
  have eQ : bQG n p r Uin T C R =
      bR n p r Uin T C + (gS n p r Uin R (bR n p r Uin T C)).length := rfl
  have eX : bXG n p r Uin T C R Q =
      bQG n p r Uin T C R + (gS n p r Uin Q (bQG n p r Uin T C R)).length := rfl
  have hbC : WireM.base2 n p r Uin ≤ bC n p r Uin T := by rw [eC]; omega
  have hbR : bC n p r Uin T ≤ bR n p r Uin T C := by rw [eR]; omega
  have hbQ : bR n p r Uin T C ≤ bQG n p r Uin T C R := by rw [eQ]; omega
  have hbX : bQG n p r Uin T C R ≤ bXG n p r Uin T C R Q := by rw [eX]; omega
  -- the output wires lie below the later stages
  have lT := (hT.val hTA hA a (WireM.w1run n p r Uin a) _ le_rfl (fun _ _ => rfl)).2
  have lC := (hC.val hCA hA a (WireM.w1run n p r Uin a) _ hbC (fun _ _ => rfl)).2
  have lR := (hR.val hRA hA a (WireM.w1run n p r Uin a) (bR n p r Uin T C) (by omega)
    (fun _ _ => rfl)).2
  have lQ := (hQ.val hQA hA a (WireM.w1run n p r Uin a) (bQG n p r Uin T C R) (by omega)
    (fun _ _ => rfl)).2
  rw [← eC] at lT
  rw [← eR] at lC
  rw [← eQ] at lR
  rw [← eX] at lQ
  -- the six parts
  have w1 : WF (OW.width n p r) (WireM.gates1 n p r Uin) :=
    relocate_WF (gs := WireM.wordCirc n p r Uin) p1 (fun _ => rfl)
  have wT : WF (OW.width n p r + (WireM.gates1 n p r Uin).length)
      (gS n p r Uin T (WireM.base2 n p r Uin)) := hT.wf hTA hA _ le_rfl
  have wC : WF (bC n p r Uin T) (gS n p r Uin C (bC n p r Uin T)) := hC.wf hCA hA _ hbC
  have wR : WF (bR n p r Uin T C) (gS n p r Uin R (bR n p r Uin T C)) :=
    hR.wf hRA hA _ (by omega)
  have wQ : WF (bQG n p r Uin T C R) (gS n p r Uin Q (bQG n p r Uin T C R)) :=
    hQ.wf hQA hA _ (by omega)
  have wX : WF (bXG n p r Uin T C R Q)
      [Gt.xor (oS n p r Uin T (WireM.base2 n p r Uin)) (oS n p r Uin C (bC n p r Uin T)),
        Gt.xor (bXG n p r Uin T C R Q) (oS n p r Uin R (bR n p r Uin T C)),
        Gt.xor (bXG n p r Uin T C R Q + 1) (oS n p r Uin Q (bQG n p r Uin T C R))] := by
    intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j
    · show oS n p r Uin T (WireM.base2 n p r Uin) < bXG n p r Uin T C R Q + 0 ∧
        oS n p r Uin C (bC n p r Uin T) < bXG n p r Uin T C R Q + 0
      exact ⟨by omega, by omega⟩
    · show bXG n p r Uin T C R Q < bXG n p r Uin T C R Q + 1 ∧
        oS n p r Uin R (bR n p r Uin T C) < bXG n p r Uin T C R Q + 1
      exact ⟨by omega, by omega⟩
    · show bXG n p r Uin T C R Q + 1 < bXG n p r Uin T C R Q + 2 ∧
        oS n p r Uin Q (bQG n p r Uin T C R) < bXG n p r Uin T C R Q + 2
      exact ⟨by omega, by omega⟩
  rw [eX] at wX
  rw [eQ] at wQ
  rw [eR] at wR
  rw [eC] at wC
  exact WF_append w1 (WF_append wT (WF_append wC (WF_append wR (WF_append wQ wX))))

/--  The generic gate list is well formed. -/
theorem oracleCircG_WF {T C R Q : Slot}
    {vT vC vR vQ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ}
    (hT : T.SpecW n p r vT) (hC : C.SpecW n p r vC) (hR : R.SpecW n p r vR) (hQ : Q.SpecW n p r vQ)
    (hA : AddrP.AdmW n p Uin) :
    WF (OW.width n p r) (oracleCircG n p r Uin T C R Q).gates := by
  exact oracleCircG_WF_at hT hC hR hQ hA hA hA hA hA

/--  Its output is its last wire. -/
theorem oracleCircG_out (T C R Q : Slot) :
    (oracleCircG n p r Uin T C R Q).out = OW.width n p r + (oracleCircG n p r Uin T C R Q).gates.length - 1 := by
  simp only [oracleCircG, bXG, bQG, bR, bC, WireM.base2, List.length_append, List.length_cons,
    List.length_nil]
  omega

/--  Its size is the sum of the sizes of its stages plus `3`. -/
theorem oracleCircG_length (T C R Q : Slot) :
    (oracleCircG n p r Uin T C R Q).gates.length = (WireM.gates1 n p r Uin).length + T.circ.length +
      C.circ.length + R.circ.length + Q.circ.length + 3 := by
  simp only [oracleCircG, gS, List.length_append, List.length_map,
    List.length_cons, List.length_nil]
  omega

/-! ### The circuit `oracleCircD` -/

/-- **The size of `oracleCircD`**: the first stage, the two slots, the new row stage, the permutation
stage and `3`. -/
theorem oracleCircD_length (T C : Slot) :
    (oracleCircD n p r Uin T C).gates.length = (WireM.gates1 n p r Uin).length + T.circ.length +
      C.circ.length + (WireRD.circRD n p r).length + (WireQ.circQ n p).length + 3 :=
  oracleCircG_length T C (rowSlotD n p r) (permSlot n p r)

/-- Its output is its last wire. -/
theorem oracleCircD_out (T C : Slot) :
    (oracleCircD n p r Uin T C).out = OW.width n p r + (oracleCircD n p r Uin T C).gates.length - 1 :=
  oracleCircG_out T C (rowSlotD n p r) (permSlot n p r)

/--  Its gate list is well formed (`oracleCircG_WF` with `rowSlotD_specW` and `permSlot_specW`). -/
theorem oracleCircD_WF {T C : Slot}
    {vT vC : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ}
    (hT : T.SpecW n p r vT) (hC : C.SpecW n p r vC) (hA : AddrP.AdmW n p Uin) :
    WF (OW.width n p r) (oracleCircD n p r Uin T C).gates :=
  oracleCircG_WF hT hC rowSlotD_specW permSlot_specW hA

/--
 **The output of `oracleCircD`, for terminal and column slots at any admissibility predicates** that
the input satisfies: the sum mod `2` of the four stage values, the row value matching the base row value
(`rowSlotD_specW`).
-/
theorem oracleCircD_eval_at {T C : Slot}
    {AdT AdC : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → Prop}
    {vT vC : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ}
    (hT : T.SpecA n p r AdT vT) (hC : C.SpecA n p r AdC vC) (hTA : AdT Uin) (hCA : AdC Uin)
    (hA : AddrP.AdmW n p Uin) (a : Fin (OW.width n p r) → ZMod 2) :
    (oracleCircD n p r Uin T C).eval a =
      ((vT Uin a : ℤ) : ZMod 2) + ((vC Uin a : ℤ) : ZMod 2) +
        ((WireRS.GRS n p r Uin a (WireR.outR n p r) : ℤ) : ZMod 2) +
        ((WireQ.GQ n p r Uin a (WireQ.outq n p) : ℤ) : ZMod 2) :=
  oracleCircG_eval_at hT hC rowSlotD_specW permSlot_specW hTA hCA hA hA hA a

/-- The output of `oracleCircD` at the target slot interface. -/
theorem oracleCircD_eval {T C : Slot}
    {vT vC : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ}
    (hT : T.SpecW n p r vT) (hC : C.SpecW n p r vC) (hA : AddrP.AdmW n p Uin)
    (a : Fin (OW.width n p r) → ZMod 2) :
    (oracleCircD n p r Uin T C).eval a =
      ((vT Uin a : ℤ) : ZMod 2) + ((vC Uin a : ℤ) : ZMod 2) +
        ((WireRS.GRS n p r Uin a (WireR.outR n p r) : ℤ) : ZMod 2) +
        ((WireQ.GQ n p r Uin a (WireQ.outq n p) : ℤ) : ZMod 2) :=
  oracleCircD_eval_at hT hC hA hA hA a


/-! ### Sizes: Eq. (A.9) and Eq. (H.26) -/

/-- `L + 1 ≤ 97 (N + p)`: `L = ⌊(p + 10 + ⌈log₂(J+1)⌉)/2⌋`, `⌈log₂(J+1)⌉ ≤ J + 1`, `J ≤ 180 n`, `n < N`. -/
theorem L_succ_le (n p : ℕ) : Prm.L n p + 1 ≤ 97 * (2 ^ n + p) := by
  have hc : Prm.cJ n ≤ Prm.J n + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hJ := Prm.J_le n
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  show (p + 10 + Prm.cJ n) / 2 + 1 ≤ 97 * (2 ^ n + p)
  omega

/-- **The first two terms of Eq. (H.26) are within `98 S_A2`** (the converse of `SA2_le_H26`):
`N³ b² ≤ S_A2 = N² (N + p) b²` and `N² (L + 1) b² ≤ 97 S_A2` (`L_succ_le`). -/
theorem H26_le_SA2 (n p : ℕ) :
    (2 ^ n) ^ 3 * (n + p + 1) ^ 2 + (2 ^ n) ^ 2 * (Prm.L n p + 1) * (n + p + 1) ^ 2 ≤ 98 * IBC.SA2 n p := by
  have hL := L_succ_le n p
  have e1 : (2 ^ n) ^ 3 * (n + p + 1) ^ 2 + (2 ^ n) ^ 2 * p * (n + p + 1) ^ 2 = IBC.SA2 n p := by
    unfold IBC.SA2; ring
  have h2 : (2 ^ n) ^ 2 * (Prm.L n p + 1) * (n + p + 1) ^ 2 ≤
      (2 ^ n) ^ 2 * (97 * (2 ^ n + p)) * (n + p + 1) ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL)
  have e2 : (2 ^ n) ^ 2 * (97 * (2 ^ n + p)) * (n + p + 1) ^ 2 = 97 * IBC.SA2 n p := by
    unfold IBC.SA2; ring
  rw [e2] at h2
  generalize (2 ^ n) ^ 2 * (Prm.L n p + 1) * (n + p + 1) ^ 2 = B at h2 ⊢
  generalize (2 ^ n) ^ 2 * p * (n + p + 1) ^ 2 = Y at e1
  generalize (2 ^ n) ^ 3 * (n + p + 1) ^ 2 = A at e1 ⊢
  omega

/--
 **Eq. (A.9)** (`oracle_synthesis_10-12-26.tex:875-878`) for `oracleCircD`, for any
terminal and column slots in table form, for every input (as `oracleCircB_table`; the row stage by
`circRD_H26`).
-/
theorem oracleCircD_table (T C : ℕ → ℕ → Slot)
    (hT : ∃ K : ℕ, ∀ n p : ℕ, 1 ≤ n → (T n p).circ.length ≤ K * IBC.SA2 n p)
    (hC : ∃ K : ℕ, ∀ n p : ℕ, 1 ≤ n → (C n p).circ.length ≤ K * IBC.SA2 n p) :
    ∃ K : ℕ, ∀ (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      1 ≤ n → (oracleCircD n p (RS.rCh n p) Uin (T n p) (C n p)).gates.length ≤ K * IBC.SA2 n p := by
  obtain ⟨KT, hKT⟩ := hT
  obtain ⟨KC, hKC⟩ := hC
  obtain ⟨K1, h1⟩ := gates1_H26
  obtain ⟨KQ, hQ⟩ := circQ_H26
  obtain ⟨KR, hR⟩ := WireRD.circRD_H26
  refine ⟨98 * K1 + KT + KC + 98 * KR + 98 * KQ + 3, fun n p Uin hn => ?_⟩
  rw [oracleCircD_length]
  have e := H26_le_SA2 n p
  have hS := WireS.SA2_pos n p
  have g1 := (h1 n p Uin hn).trans (Nat.mul_le_mul_left K1 e)
  have gQ := (hQ n p hn).trans (Nat.mul_le_mul_left KQ e)
  have gR := (hR n p hn).trans (Nat.mul_le_mul_left KR ((Nat.le_add_left _ _).trans e))
  have gT := hKT n p hn
  have gC := hKC n p hn
  generalize IBC.SA2 n p = S at *
  have e3 : (98 * K1 + KT + KC + 98 * KR + 98 * KQ + 3) * S =
      K1 * (98 * S) + KT * S + KC * S + KR * (98 * S) + KQ * (98 * S) + 3 * S := by ring
  rw [e3]
  omega


end WireD

namespace BitEval

open SLC Gen Exec RandomSubcubic Bin

/--
 **Theorem A.2's classical clauses for `oracleCircD`** under exactly the hypotheses
of `classicalA2F_oracleCircB` (same queried bit `f`: value via `WireD.oracleCircD_eval`,
size via `oracleCircD_table`, and evaluation via `classicalA2F_of`).
-/
theorem classicalA2F_oracleCircD (T C : ℕ → ℕ → WireB.Slot)
    (vT vC : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) →
      (Fin (OW.width n p (RS.rCh n p)) → ZMod 2) → ℤ)
    (hTs : ∀ n p : ℕ, (T n p).SpecW n p (RS.rCh n p) (vT n p))
    (hCs : ∀ n p : ℕ, (C n p).SpecW n p (RS.rCh n p) (vC n p))
    (hTt : ∃ K : ℕ, ∀ n p : ℕ, 1 ≤ n → (T n p).circ.length ≤ K * IBC.SA2 n p)
    (hCt : ∃ K : ℕ, ∀ n p : ℕ, 1 ≤ n → (C n p).circ.length ≤ K * IBC.SA2 n p)
    (f : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) →
      (Fin (OW.width n p (RS.rCh n p)) → ZMod 2) → ZMod 2)
    (hf : ∀ (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      AddrP.AdmW n p Uin → ∀ a,
        ((vT n p Uin a : ℤ) : ZMod 2) + ((vC n p Uin a : ℤ) : ZMod 2) +
          ((WireRS.GRS n p (RS.rCh n p) Uin a (WireR.outR n p (RS.rCh n p)) : ℤ) : ZMod 2) +
          ((WireQ.GQ n p (RS.rCh n p) Uin a (WireQ.outq n p) : ℤ) : ZMod 2) = f n p Uin a) :
    ClassicalA2F (fun n p => AddrP.AdmW n p) f
      (fun n p Uin => WireD.oracleCircD n p (RS.rCh n p) Uin (T n p) (C n p)) := by
  obtain ⟨K, hK⟩ := WireD.oracleCircD_table T C hTt hCt
  refine classicalA2F_of _ f _ (fun n p Uin hA a => ?_)
    (fun n p Uin hA => WireD.oracleCircD_WF (hTs n p) (hCs n p) hA)
    (fun n p Uin _ => WireD.oracleCircD_out _ _) (fun n p Uin _ => ?_)
    ⟨K, fun n p Uin hn _ => hK n p Uin hn⟩
  · rw [WireD.oracleCircD_eval (hTs n p) (hCs n p) hA a]
    exact hf n p Uin hA a
  · rw [WireD.oracleCircD_length]
    omega

end BitEval

end Refined

end LinearQuerySynthesis
