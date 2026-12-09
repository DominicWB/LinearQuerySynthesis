import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.RB
import LinearQuerySynthesis.Consistency.PromiseA2WireFull
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowLayout
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.ExactSize
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements
import LinearQuerySynthesis.Consistency.PromiseA2WirePermR
import LinearQuerySynthesis.Consistency.PromiseA2WireProg
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW

/-! # A1': the slot assembly `WireB.oracleCircB` -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace WireB

open SLC SLC.WExp XC Exec Bin

/--  The identity matrix on the dyadic grid (copy of `AddrP.idIn`). -/
def idInB (n p : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) :=
  fun i j => if i = j then ⟨2 ^ Prm.inExp n p, 0⟩ else ⟨0, 0⟩

/--
 **The identity is an admissible input** (exactly a unitary; copy of
`UC3W12h.idIn_adm`).
-/
theorem idInB_adm (n p : ℕ) : AddrP.Adm n p (idInB n p) := by
  refine ⟨1, fun i j => ?_⟩
  have hE : (0 : ℝ) < 2 ^ Prm.inExp n p := by positivity
  have hval : (idInB n p i j).toC =
      ((1 : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j := by
    show _ = (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j
    apply Complex.ext
    · rw [DyC.toC_re]
      by_cases h : i = j
      · subst h
        simp [idInB, hE.ne']
      · simp [idInB, h, Matrix.one_apply_ne h]
    · rw [DyC.toC_im]
      by_cases h : i = j
      · subst h
        simp [idInB]
      · simp [idInB, h, Matrix.one_apply_ne h]
  rw [hval, sub_self, norm_zero]
  positivity

/-- The identity is within the operator tolerance. -/
theorem idInB_admW (n p : ℕ) : AddrP.AdmW n p (idInB n p) := AddrP.Adm.admW (idInB_adm n p)

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

/-! ### A slot appended after the first stage -/

/-- **The output bit of a slot** with the interface at any predicate `Ad` that the input satisfies,
appended at `B ≥ base2` on wires that agree with the first stage below `base2`, is its value mod `2`,
and its output wire lies below the end of the slot (`WireM.stage_val_w`). -/
theorem Slot.SpecA.val {S : Slot}
    {Ad : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → Prop}
    {v : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ}
    (h : S.SpecA n p r Ad v) (hAd : Ad Uin) (hA : AddrP.AdmW n p Uin)
    (a : Fin (OW.width n p r) → ZMod 2) (w : ℕ → ZMod 2) (B : ℕ) (hB : WireM.base2 n p r Uin ≤ B)
    (hw : ∀ t < WireM.base2 n p r Uin, w t = WireM.w1run n p r Uin a t) :
    run w B (gS n p r Uin S B) (oS n p r Uin S B) = ((v Uin a : ℤ) : ZMod 2) ∧
      oS n p r Uin S B < B + (gS n p r Uin S B).length := by
  obtain ⟨hW, hwf, hS⟩ := h
  obtain ⟨hsrc, hval⟩ := hS Uin hAd
  obtain ⟨F, hF, hH, hBw⟩ := hval a
  have key := WireM.stage_val_w a hA hwf F S.src hsrc hF w B hB hw hH hBw hW
  unfold gS oS WireM.relAt
  rw [List.length_map]
  exact key

/-- `Slot.SpecA.val` for the target interface `Slot.SpecW`. -/
theorem Slot.SpecW.val {S : Slot}
    {v : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ}
    (h : S.SpecW n p r v) (hA : AddrP.AdmW n p Uin) (a : Fin (OW.width n p r) → ZMod 2)
    (w : ℕ → ZMod 2) (B : ℕ) (hB : WireM.base2 n p r Uin ≤ B)
    (hw : ∀ t < WireM.base2 n p r Uin, w t = WireM.w1run n p r Uin a t) :
    run w B (gS n p r Uin S B) (oS n p r Uin S B) = ((v Uin a : ℤ) : ZMod 2) ∧
      oS n p r Uin S B < B + (gS n p r Uin S B).length :=
  Slot.SpecA.val h hA hA a w B hB hw

/-- **The relocated gate list of a slot** with the interface at any predicate `Ad` that the input
satisfies, appended at `B ≥ base2`, is well formed from `B` (its sources lie in the first stage:
`WireM.srcW_lt_w`). -/
theorem Slot.SpecA.wf {S : Slot}
    {Ad : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → Prop}
    {v : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ}
    (h : S.SpecA n p r Ad v) (hAd : Ad Uin) (hA : AddrP.AdmW n p Uin) (B : ℕ)
    (hB : WireM.base2 n p r Uin ≤ B) :
    WF B (gS n p r Uin S B) := by
  obtain ⟨-, hwf, hS⟩ := h
  obtain ⟨hsrc, -⟩ := hS Uin hAd
  exact compose_WF hwf B _ (fun t ht => lt_of_lt_of_le (WireM.srcW_lt_w hA S.src hsrc ht) hB)

/-- `Slot.SpecA.wf` for the target interface `Slot.SpecW`. -/
theorem Slot.SpecW.wf {S : Slot}
    {v : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ}
    (h : S.SpecW n p r v) (hA : AddrP.AdmW n p Uin) (B : ℕ) (hB : WireM.base2 n p r Uin ≤ B) :
    WF B (gS n p r Uin S B) :=
  Slot.SpecA.wf h hA hA B hB

/-! ### The four stages as slots -/

/-- The target slot interface of a slot given by its fields (stated on the fields, so that the
projections of the constructor are never compared with the stage definitions by unfolding). -/
theorem specW_mk {circ : List Gt} {src : ℕ → ℕ} {W nIn : ℕ} {out : List ℕ}
    {v : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ}
    (h1 : 1 ≤ W) (h2 : WF (nIn * W) circ)
    (h3 : ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)), AddrP.AdmW n p Uin →
      (∀ k < nIn, src k < WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length) ∧
      ∀ a : Fin (OW.width n p r) → ZMod 2, ∃ F : ℕ → ℤ,
        (∀ k < nIn, F k = WireP.G n p r Uin a (src k)) ∧
        Holds (run (inBits W nIn F) (nIn * W) circ) out W (v Uin a) ∧
        Below (nIn * W + circ.length) out) :
    (Slot.mk circ src W nIn out).SpecW n p r v :=
  ⟨h1, h2, h3⟩

/--  The word length of the row stage is at least `64` (`WireRS.WWrS_ge`). -/
theorem WWrS_ge64 (n p r : ℕ) : 64 ≤ WireRS.WWrS n p r := by
  unfold WireRS.WWrS WireR.WWr
  omega

/--  The input words of the row stage are the variables `srcR q` of the first stage (`WireRS.GRS_inp`). -/
theorem GRS_inpB (a : Fin (OW.width n p r) → ZMod 2) {q : ℕ} (hq : q < WireR.nIn n p r) :
    WireRS.GRS n p r Uin a q = WireP.G n p r Uin a (WireR.srcR n p r q) := by
  rw [WireRS.GRS, xletsEval_lt _ _ _ hq, WireR.xR, ite_eq_left hq]

/-- The output word of the row stage is a word of the program `progRB`. -/
theorem outR_ltB (n p r : ℕ) : WireR.outR n p r < WireR.nIn n p r + (WireRB.progRB n p r).length := by
  have h1 := WireR.progR_length n p r
  have h2 := WireRS.progRS_length n p r
  have h3 := WireRB.progRB_length n p r
  omega

/--
 INTERFACE: the row stage and the permutation stage satisfy the slot interface at the
operator tolerance (`stage_circuitRB`, `WireRS.GRS_out_w` at `AdmW`; the shared permutation lemmas).
-/
theorem rowSlot_specW :
    (rowSlot n p r).SpecW n p r (fun Uin a => WireRS.GRS n p r Uin a (WireR.outR n p r)) := by
  unfold rowSlot
  have hl := outR_ltB n p r
  exact specW_mk (by have := WWrS_ge64 n p r; omega)
    (WireRB.stage_circuitRB (r := r) (idInB_admW n p) (fun _ => 0)).1
    fun Uin hA => ⟨fun k hk => WireR.srcR_lt hk, fun a => ⟨WireRS.GRS n p r Uin a,
      fun k hk => GRS_inpB a hk, (WireRB.stage_circuitRB hA a).2.1 _ hl,
      (WireRB.stage_circuitRB hA a).2.2.1 _ hl⟩⟩

theorem permSlot_specW :
    (permSlot n p r).SpecW n p r (fun Uin a => WireQ.GQ n p r Uin a (WireQ.outq n p)) := by
  unfold permSlot
  have hl : WireQ.outq n p < WireQ.nInq n p + (WireQ.progQ n p).length := by
    rw [WireQ.progQ_length]; unfold WireQ.outq; omega
  exact specW_mk WireM.Wh_pos (WireQ.stage_circuitQ_w (r := r) (fun _ => 0) (idInB_admW n p)).1
    fun Uin hA => ⟨fun k hk => WireQ.srcQ_lt hk, fun a => ⟨WireQ.GQ n p r Uin a,
      fun k hk => WireQ.GQ_inp a hk, (WireQ.stage_circuitQ_w a hA).2.1 _ hl,
      (WireQ.stage_circuitQ_w a hA).2.2.1 _ hl⟩⟩


/-- **The output of the assembled circuit, for slots at any admissibility predicates** (stronger
form of the target `oracleCircB_eval`): if the input satisfies the predicates `AdT`, `AdC` of the
terminal and column slots' interfaces and the operator tolerance, the output is the sum mod `2` of the
four stage values. The target form is the case `AdT = AdC = AddrP.AdmW`. -/
theorem oracleCircB_eval_at {T C : Slot}
    {AdT AdC : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → Prop}
    {vT vC : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ}
    (hT : T.SpecA n p r AdT vT) (hC : C.SpecA n p r AdC vC) (hTA : AdT Uin) (hCA : AdC Uin)
    (hA : AddrP.AdmW n p Uin)
    (a : Fin (OW.width n p r) → ZMod 2) :
    (oracleCircB n p r Uin T C).eval a =
      ((vT Uin a : ℤ) : ZMod 2) + ((vC Uin a : ℤ) : ZMod 2) +
        ((WireRS.GRS n p r Uin a (WireR.outR n p r) : ℤ) : ZMod 2) +
        ((WireQ.GQ n p r Uin a (WireQ.outq n p) : ℤ) : ZMod 2) := by
  have hR := rowSlot_specW (n := n) (p := p) (r := r)
  have hQ := permSlot_specW (n := n) (p := p) (r := r)
  -- the runs
  set w1 := WireM.w1run n p r Uin a with hw1
  set wT := run w1 (WireM.base2 n p r Uin) (gS n p r Uin T (WireM.base2 n p r Uin)) with hwT
  set wC := run wT (bC n p r Uin T) (gS n p r Uin C (bC n p r Uin T)) with hwC
  set wR := run wC (bR n p r Uin T C) (gS n p r Uin (rowSlot n p r) (bR n p r Uin T C)) with hwR
  set wQ := run wR (bQ n p r Uin T C) (gS n p r Uin (permSlot n p r) (bQ n p r Uin T C)) with hwQ
  have eC : bC n p r Uin T = WireM.base2 n p r Uin + (gS n p r Uin T (WireM.base2 n p r Uin)).length :=
    rfl
  have eR : bR n p r Uin T C = bC n p r Uin T + (gS n p r Uin C (bC n p r Uin T)).length := rfl
  have eQ : bQ n p r Uin T C =
      bR n p r Uin T C + (gS n p r Uin (rowSlot n p r) (bR n p r Uin T C)).length := rfl
  have eX : bX n p r Uin T C =
      bQ n p r Uin T C + (gS n p r Uin (permSlot n p r) (bQ n p r Uin T C)).length := rfl
  have hbC : WireM.base2 n p r Uin ≤ bC n p r Uin T := by rw [eC]; omega
  have hbR : bC n p r Uin T ≤ bR n p r Uin T C := by rw [eR]; omega
  have hbQ : bR n p r Uin T C ≤ bQ n p r Uin T C := by rw [eQ]; omega
  have hbX : bQ n p r Uin T C ≤ bX n p r Uin T C := by rw [eX]; omega
  -- the four stages
  obtain ⟨vT', lT⟩ := hT.val hTA hA a w1 (WireM.base2 n p r Uin) le_rfl (fun t _ => rfl)
  obtain ⟨vC', lC⟩ := hC.val hCA hA a wT (bC n p r Uin T) hbC (fun t ht => run_lt _ _ _ ht)
  obtain ⟨vR', lR⟩ := hR.val hA a wC (bR n p r Uin T C) (by omega)
    (fun t ht => by rw [hwC, run_lt _ _ _ (by omega), hwT, run_lt _ _ _ ht])
  obtain ⟨vQ', lQ⟩ := hQ.val hA a wR (bQ n p r Uin T C) (by omega)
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
  have fR : wQ (oS n p r Uin (rowSlot n p r) (bR n p r Uin T C)) =
      ((WireRS.GRS n p r Uin a (WireR.outR n p r) : ℤ) : ZMod 2) := by
    rw [hwQ, run_lt _ _ _ (by omega)]
    exact vR'
  have fQ : wQ (oS n p r Uin (permSlot n p r) (bQ n p r Uin T C)) =
      ((WireQ.GQ n p r Uin a (WireQ.outq n p) : ℤ) : ZMod 2) := vQ'
  -- the run of the circuit
  unfold BCirc.eval oracleCircB
  simp only []
  rw [run_append]
  show run (WireM.w1run n p r Uin a) (WireM.base2 n p r Uin)
    (gS n p r Uin T (WireM.base2 n p r Uin) ++ (gS n p r Uin C (bC n p r Uin T) ++
      (gS n p r Uin (rowSlot n p r) (bR n p r Uin T C) ++
        (gS n p r Uin (permSlot n p r) (bQ n p r Uin T C) ++
          [Gt.xor (oS n p r Uin T (WireM.base2 n p r Uin)) (oS n p r Uin C (bC n p r Uin T)),
            Gt.xor (bX n p r Uin T C) (oS n p r Uin (rowSlot n p r) (bR n p r Uin T C)),
            Gt.xor (bX n p r Uin T C + 1) (oS n p r Uin (permSlot n p r) (bQ n p r Uin T C))]))))
    (bX n p r Uin T C + 2) = _
  rw [run_append, ← hw1, ← hwT, ← eC, run_append, ← hwC, ← eR, run_append, ← hwR, ← eQ,
    run_append, ← hwQ, ← eX]
  rw [WireM.xor3_val wQ (by omega) lQ, fT, fC, fR, fQ]

/--
 INTERFACE: **the output of the assembled circuit** is the sum mod `2` of the four stage
values (`WireM.oracleCircW_eval` for slots; `stage_val_w` at the operator tolerance).
-/
theorem oracleCircB_eval {T C : Slot}
    {vT vC : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ}
    (hT : T.SpecW n p r vT) (hC : C.SpecW n p r vC) (hA : AddrP.AdmW n p Uin)
    (a : Fin (OW.width n p r) → ZMod 2) :
    (oracleCircB n p r Uin T C).eval a =
      ((vT Uin a : ℤ) : ZMod 2) + ((vC Uin a : ℤ) : ZMod 2) +
        ((WireRS.GRS n p r Uin a (WireR.outR n p r) : ℤ) : ZMod 2) +
        ((WireQ.GQ n p r Uin a (WireQ.outq n p) : ℤ) : ZMod 2) := by
  exact oracleCircB_eval_at hT hC hA hA hA a

/-- **The gate list of the assembled circuit is well formed, for slots at any admissibility
predicates** that the input satisfies (stronger form of the target `oracleCircB_WF`). -/
theorem oracleCircB_WF_at {T C : Slot}
    {AdT AdC : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → Prop}
    {vT vC : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ}
    (hT : T.SpecA n p r AdT vT) (hC : C.SpecA n p r AdC vC) (hTA : AdT Uin) (hCA : AdC Uin)
    (hA : AddrP.AdmW n p Uin) :
    WF (OW.width n p r) (oracleCircB n p r Uin T C).gates := by
  obtain ⟨a⟩ : Nonempty (Fin (OW.width n p r) → ZMod 2) := ⟨fun _ => 0⟩
  have hR := rowSlot_specW (n := n) (p := p) (r := r)
  have hQ := permSlot_specW (n := n) (p := p) (r := r)
  obtain ⟨p1, -, -⟩ := WireP.prog_circuit_w a hA
  have eC : bC n p r Uin T = WireM.base2 n p r Uin + (gS n p r Uin T (WireM.base2 n p r Uin)).length :=
    rfl
  have eR : bR n p r Uin T C = bC n p r Uin T + (gS n p r Uin C (bC n p r Uin T)).length := rfl
  have eQ : bQ n p r Uin T C =
      bR n p r Uin T C + (gS n p r Uin (rowSlot n p r) (bR n p r Uin T C)).length := rfl
  have eX : bX n p r Uin T C =
      bQ n p r Uin T C + (gS n p r Uin (permSlot n p r) (bQ n p r Uin T C)).length := rfl
  have hbC : WireM.base2 n p r Uin ≤ bC n p r Uin T := by rw [eC]; omega
  have hbR : bC n p r Uin T ≤ bR n p r Uin T C := by rw [eR]; omega
  have hbQ : bR n p r Uin T C ≤ bQ n p r Uin T C := by rw [eQ]; omega
  have hbX : bQ n p r Uin T C ≤ bX n p r Uin T C := by rw [eX]; omega
  -- the output wires lie below the later stages
  have lT := (hT.val hTA hA a (WireM.w1run n p r Uin a) _ le_rfl (fun _ _ => rfl)).2
  have lC := (hC.val hCA hA a (WireM.w1run n p r Uin a) _ hbC (fun _ _ => rfl)).2
  have lR := (hR.val hA a (WireM.w1run n p r Uin a) (bR n p r Uin T C) (by omega)
    (fun _ _ => rfl)).2
  have lQ := (hQ.val hA a (WireM.w1run n p r Uin a) (bQ n p r Uin T C) (by omega)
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
  have wR : WF (bR n p r Uin T C) (gS n p r Uin (rowSlot n p r) (bR n p r Uin T C)) :=
    hR.wf hA _ (by omega)
  have wQ : WF (bQ n p r Uin T C) (gS n p r Uin (permSlot n p r) (bQ n p r Uin T C)) :=
    hQ.wf hA _ (by omega)
  have wX : WF (bX n p r Uin T C)
      [Gt.xor (oS n p r Uin T (WireM.base2 n p r Uin)) (oS n p r Uin C (bC n p r Uin T)),
        Gt.xor (bX n p r Uin T C) (oS n p r Uin (rowSlot n p r) (bR n p r Uin T C)),
        Gt.xor (bX n p r Uin T C + 1) (oS n p r Uin (permSlot n p r) (bQ n p r Uin T C))] := by
    intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j
    · show oS n p r Uin T (WireM.base2 n p r Uin) < bX n p r Uin T C + 0 ∧
        oS n p r Uin C (bC n p r Uin T) < bX n p r Uin T C + 0
      exact ⟨by omega, by omega⟩
    · show bX n p r Uin T C < bX n p r Uin T C + 1 ∧
        oS n p r Uin (rowSlot n p r) (bR n p r Uin T C) < bX n p r Uin T C + 1
      exact ⟨by omega, by omega⟩
    · show bX n p r Uin T C + 1 < bX n p r Uin T C + 2 ∧
        oS n p r Uin (permSlot n p r) (bQ n p r Uin T C) < bX n p r Uin T C + 2
      exact ⟨by omega, by omega⟩
  rw [eX] at wX
  rw [eQ] at wQ
  rw [eR] at wR
  rw [eC] at wC
  exact WF_append w1 (WF_append wT (WF_append wC (WF_append wR (WF_append wQ wX))))

/--  INTERFACE: its gate list is well formed. -/
theorem oracleCircB_WF {T C : Slot}
    {vT vC : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ}
    (hT : T.SpecW n p r vT) (hC : C.SpecW n p r vC) (hA : AddrP.AdmW n p Uin) :
    WF (OW.width n p r) (oracleCircB n p r Uin T C).gates := by
  exact oracleCircB_WF_at hT hC hA hA hA

/--  INTERFACE: its output is its last wire. -/
theorem oracleCircB_out (T C : Slot) :
    (oracleCircB n p r Uin T C).out = OW.width n p r + (oracleCircB n p r Uin T C).gates.length - 1 := by
  simp only [oracleCircB, bX, bQ, bR, bC, WireM.base2, List.length_append, List.length_cons,
    List.length_nil]
  omega

/--  INTERFACE: its size is the sum of the sizes of its stages plus `3`. -/
theorem oracleCircB_length (T C : Slot) :
    (oracleCircB n p r Uin T C).gates.length = (WireM.gates1 n p r Uin).length + T.circ.length +
      C.circ.length + (WireRB.circRB n p r).length + (WireQ.circQ n p).length + 3 := by
  simp only [oracleCircB, gS, rowSlot, permSlot, List.length_append, List.length_map,
    List.length_cons, List.length_nil]
  omega

end WireB

end Refined

end LinearQuerySynthesis
