import LinearQuerySynthesis.Combined.BitEvaluation
import LinearQuerySynthesis.Consistency.PromiseA2ChanW

/-!
# Theorem A.2: evaluation of the oracle that the wire circuit queries

The general evaluation theorems assume the operator-norm promise `AddrP.AdmW`.
The original entrywise results follow by `AddrP.Adm.admW`.

* `Refined.BitEval.wireEval_val`, `wireEval_cost`: the evaluation-time clause of Theorem A.2 (`O(Sv)`)
  for the Boolean function the quantum circuit of the refined wire route queries,
  `WireM.oracleCircW` / `OW.oracleBitWire`, in the indexed bit-cost model of
  `Combined/BitEvaluation.lean`: at most `A (2v+2) + G (6v+8)` operations.
* `Refined.BitEval.wireEval_cost_fixed`: `O_p(N³ (n+1)³)` at the precision `rCh n p` and fixed `p`.
  Generation time and the arbitrary-accuracy size of Eq. (A.9) are not covered.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace WireM

open SLC SLC.WExp XC Exec Bin

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

/-- The first wire of a word that holds a value lies below the bound of the word. -/
theorem head_below {w : ℕ → ZMod 2} {ws : List ℕ} {W m : ℕ} {v : ℤ} (hH : Holds w ws W v)
    (hB : Below m ws) (hW : 1 ≤ W) : ws.headD 0 < m := by
  have hne : ws ≠ [] := by
    intro h; have := hH.1; rw [h] at this; simp at this; omega
  have hmem : ws.headD 0 ∈ ws := by
    cases ws with
    | nil => exact absurd rfl hne
    | cons x xs => simp
  exact hB _ hmem

/-- **The gate list of the classical circuit of the wire oracle is well formed**: every gate reads
only the address bits and the wires of earlier gates. -/
theorem oracleCircW_WF_w (hA : AddrP.AdmW n p Uin) :
    WF (OW.width n p r) (oracleCircW n p r Uin).gates := by
  obtain ⟨a⟩ : Nonempty (Fin (OW.width n p r) → ZMod 2) := ⟨fun _ => 0⟩
  obtain ⟨p1, -, -⟩ := WireP.prog_circuit_w a hA
  obtain ⟨t1, t2, t3, -⟩ := WireT.stage_circuit_w a hA
  obtain ⟨c1, c2, c3, -⟩ := WireC.stage_circuitC_w a hA
  obtain ⟨r1, r2, r3, -⟩ := WireR.stage_circuitR_w a hA
  obtain ⟨q1, q2, q3, -⟩ := WireQ.stage_circuitQ_w (r := r) a hA
  have hWT : 1 ≤ WireT.WT n p r := by have := WireT.WT_ge (n := n) (p := p) (r := r); omega
  have hWC : 1 ≤ WireC.WW n p r := by have := WireC.WW_ge (n := n) (p := p) (r := r); omega
  have hWR : 1 ≤ WireR.WWr n p r := by have := WireR.WWr_lin n p r; omega
  have hWQ : 1 ≤ WireQ.Wq n p := Wh_pos
  have oT_mem : WireT.outT n p r < WireT.nT n p r + (WireT.progT n p r).length :=
    WireT.outT_lt n p r
  have oC_mem : WireC.outC n p r < WireC.nC n p r + (WireC.progC n p r).length := by
    have := WireC.progC_length n p r; omega
  have oR_mem : WireR.outR n p r < WireR.nIn n p r + (WireR.progR n p r).length := by
    have := WireR.progR_length n p r; omega
  have oQ_mem : WireQ.outq n p < WireQ.nInq n p + (WireQ.progQ n p).length := by
    rw [WireQ.progQ_length]; unfold WireQ.outq; omega
  have hlT : (gT n p r Uin).length = (WireT.circT n p r).length := by simp [gT]
  have hlC : (gC n p r Uin).length = (WireC.circC n p r).length := by simp [gC]
  have hlR : (gR n p r Uin).length = (WireR.circR n p r).length := by simp [gR]
  have hlQ : (gQ n p r Uin).length = (WireQ.circQ n p).length := by simp [gQ]
  have eC : bC n p r Uin = base2 n p r Uin + (gT n p r Uin).length := rfl
  have eR : bR n p r Uin = bC n p r Uin + (gC n p r Uin).length := rfl
  have eQ : bQ n p r Uin = bR n p r Uin + (gR n p r Uin).length := rfl
  have eX : bX n p r Uin = bQ n p r Uin + (gQ n p r Uin).length := rfl
  -- the sources of the four stages lie in the first stage
  have sT : ∀ t < WireT.nT n p r * WireT.WT n p r,
      srcW n p r Uin (WireT.src1 n p r) (WireT.WT n p r) t < base2 n p r Uin :=
    fun t ht => srcW_lt_w hA _ (fun k hk => src1_lt hk) ht
  have sC : ∀ t < WireC.nC n p r * WireC.WW n p r,
      srcW n p r Uin (WireC.srcC n p r) (WireC.WW n p r) t < bC n p r Uin :=
    fun t ht => lt_of_lt_of_le (srcW_lt_w hA _ (fun k hk => WireC.srcC_lt hk) ht) (by omega)
  have sR : ∀ t < WireR.nIn n p r * WireR.WWr n p r,
      srcW n p r Uin (WireR.srcR n p r) (WireR.WWr n p r) t < bR n p r Uin :=
    fun t ht => lt_of_lt_of_le (srcW_lt_w hA _ (fun k hk => WireR.srcR_lt hk) ht) (by omega)
  have sQ : ∀ t < WireQ.nInq n p * WireQ.Wq n p,
      srcW n p r Uin (WireQ.srcQ n p r) (WireQ.Wq n p) t < bQ n p r Uin :=
    fun t ht => lt_of_lt_of_le (srcW_lt_w hA _ (fun k hk => WireQ.srcQ_lt hk) ht) (by omega)
  -- the output wires lie below the later stages
  have lT : oT n p r Uin < bC n p r Uin := by
    unfold oT relAt; rw [eC, hlT]
    exact AddrM.relocS_out_lt sT le_rfl (head_below (t2 _ oT_mem) (t3 _ oT_mem) hWT)
  have lC : oC n p r Uin < bR n p r Uin := by
    unfold oC relAt; rw [eR, hlC]
    exact AddrM.relocS_out_lt sC le_rfl (head_below (c2 _ oC_mem) (c3 _ oC_mem) hWC)
  have lR : oR n p r Uin < bQ n p r Uin := by
    unfold oR relAt; rw [eQ, hlR]
    exact AddrM.relocS_out_lt sR le_rfl (head_below (r2 _ oR_mem) (r3 _ oR_mem) hWR)
  have lQ : oQ n p r Uin < bX n p r Uin := by
    unfold oQ relAt; rw [eX, hlQ]
    exact AddrM.relocS_out_lt sQ le_rfl (head_below (q2 _ oQ_mem) (q3 _ oQ_mem) hWQ)
  -- the six parts
  have w1 : WF (OW.width n p r) (gates1 n p r Uin) :=
    relocate_WF (gs := wordCirc n p r Uin) p1 (fun _ => rfl)
  have wT : WF (OW.width n p r + (gates1 n p r Uin).length) (gT n p r Uin) := compose_WF t1 _ _ sT
  have wC : WF (bC n p r Uin) (gC n p r Uin) := compose_WF c1 _ _ sC
  have wR : WF (bR n p r Uin) (gR n p r Uin) := compose_WF r1 _ _ sR
  have wQ : WF (bQ n p r Uin) (gQ n p r Uin) := compose_WF q1 _ _ sQ
  have wX : WF (bX n p r Uin) (gX n p r Uin) := by
    unfold gX
    intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j
    · show oT n p r Uin < bX n p r Uin + 0 ∧ oC n p r Uin < bX n p r Uin + 0
      exact ⟨by omega, by omega⟩
    · show bX n p r Uin < bX n p r Uin + 1 ∧ oR n p r Uin < bX n p r Uin + 1
      exact ⟨by omega, by omega⟩
    · show bX n p r Uin + 1 < bX n p r Uin + 2 ∧ oQ n p r Uin < bX n p r Uin + 2
      exact ⟨by omega, by omega⟩
  rw [eX] at wX
  rw [eQ] at wQ
  rw [eR] at wR
  rw [eC] at wC
  exact WF_append w1 (WF_append wT (WF_append wC (WF_append wR (WF_append wQ wX))))

/-- Entrywise-promise specialization. -/
theorem oracleCircW_WF (hA : AddrP.Adm n p Uin) :
    WF (OW.width n p r) (oracleCircW n p r Uin).gates := oracleCircW_WF_w hA.admW

/-- The output wire of the circuit is its last wire. -/
theorem oracleCircW_out :
    (oracleCircW n p r Uin).out =
      OW.width n p r + (oracleCircW n p r Uin).gates.length - 1 := by
  simp only [oracleCircW, bX, bQ, bR, bC, base2, gX, List.length_append, List.length_cons,
    List.length_nil]
  omega

theorem oracleCircW_gates_pos : 0 < (oracleCircW n p r Uin).gates.length := by
  simp only [oracleCircW, gX, List.length_append, List.length_cons, List.length_nil]
  omega

/-- **The address of the wire oracle has at most `19 V⁴` bits**, `V = 16384 (n + p + 1) + r`. -/
theorem widthW_le (n p r : ℕ) : OW.width n p r ≤ 19 * V n p r ^ 4 := by
  have hK := RS.KM_le n p r
  have hA := RS.addrW_le n p r
  have hg := GateX.bgrid_le (n := n) (p := p)
  have hJ : Prm.J n ≤ V n p r := by
    have := (GateX.env n p).2.2.2.1; unfold V; omega
  have hU : GateX.U n p ≤ V n p r := by unfold V; omega
  have hV := V_big n p r
  obtain ⟨v, hv⟩ : ∃ v, V n p r = v := ⟨_, rfl⟩
  rw [hv] at hK hA hJ hU hV ⊢
  have h1 : Prm.J n * OW.gW n p ≤ v * (v + v * (v * v)) := by
    refine Nat.mul_le_mul hJ (hg.trans ?_)
    have := Nat.mul_le_mul hU (Nat.mul_le_mul hU hU)
    omega
  have h2 : v * (v + v * (v * v)) = v ^ 2 + v ^ 4 := by ring
  have h3 : v ≤ v ^ 4 := Nat.le_self_pow (by norm_num) v
  have h4 : v ^ 2 ≤ v ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  show OW.KM n p r + (OW.jW n + 3 + OW.locW n p + Prm.J n * OW.gW n p) ≤ 19 * v ^ 4
  omega

end WireM

namespace BitEval

open SLC Gen Exec RandomSubcubic Bin

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

section Defs

variable (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))

/-- The field width of the serialisation of the wire circuit: `3 + ⌈log₂(A + G + 1)⌉`. -/
noncomputable def wireWidth : ℕ :=
  EvaluateBit.width (OW.width n p r) (WireM.oracleCircW n p r Uin).gates.length

/-- **The serialised classical circuit of the wire oracle, evaluated in the indexed bit-cost
model** at the address `a`. -/
noncomputable def wireEval (a : Fin (OW.width n p r) → ZMod 2) : Cnt (ZMod 2) :=
  evalBits (wireWidth n p r Uin) (WireM.oracleCircW n p r Uin).gates.length (List.ofFn a)
    (ProductSerial.emit (wireWidth n p r Uin) (WireM.oracleCircW n p r Uin).gates).val

end Defs

theorem wire_fit :
    OW.width n p r + (WireM.oracleCircW n p r Uin).gates.length < 2 ^ wireWidth n p r Uin := by
  have hh := Nat.le_pow_clog (by decide : 1 < 2)
    (OW.width n p r + (WireM.oracleCircW n p r Uin).gates.length + 1)
  have hm : 2 ^ Nat.clog 2 (OW.width n p r + (WireM.oracleCircW n p r Uin).gates.length + 1) ≤
      2 ^ wireWidth n p r Uin :=
    Nat.pow_le_pow_right (by decide) (by unfold wireWidth EvaluateBit.width; omega)
  omega

theorem three_le_wireWidth : 3 ≤ wireWidth n p r Uin := by
  unfold wireWidth EvaluateBit.width; omega

theorem two_lt_wireWidth : 2 < 2 ^ wireWidth n p r Uin :=
  lt_of_lt_of_le (by decide : 2 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) three_le_wireWidth)

theorem reads_mono {g : Gt} {x y : ℕ} (h : g.Reads x) (hxy : x ≤ y) : g.Reads y := by
  cases g with
  | const b => trivial
  | not i => exact lt_of_lt_of_le h hxy
  | and i j => exact ⟨lt_of_lt_of_le h.1 hxy, lt_of_lt_of_le h.2 hxy⟩
  | xor i j => exact ⟨lt_of_lt_of_le h.1 hxy, lt_of_lt_of_le h.2 hxy⟩

/-- Every wire read by the wire circuit fits in a field. -/
theorem wire_reads_fit_w (hA : AddrP.AdmW n p Uin) :
    ∀ g ∈ (WireM.oracleCircW n p r Uin).gates, g.Reads (2 ^ wireWidth n p r Uin) := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  have hw := WireM.oracleCircW_WF_w (r := r) hA j hj
  have := wire_fit (n := n) (p := p) (r := r) (Uin := Uin)
  exact reads_mono hw (by omega)

/-- Entrywise-promise specialization. -/
theorem wire_reads_fit (hA : AddrP.Adm n p Uin) :
    ∀ g ∈ (WireM.oracleCircW n p r Uin).gates, g.Reads (2 ^ wireWidth n p r Uin) := wire_reads_fit_w hA.admW

/-- **The evaluator returns the wire oracle bit** at every address: the Boolean function that the
quantum circuit of `refined_wire_sharp_channel` queries. -/
theorem wireEval_val_w (hA : AddrP.AdmW n p Uin) (a : Fin (OW.width n p r) → ZMod 2) :
    (wireEval n p r Uin a).val = OW.oracleBitWire n p r Uin a := by
  obtain ⟨h1, -⟩ := evalBits_spec (wireWidth n p r Uin) (List.ofFn a)
    (WireM.oracleCircW n p r Uin).gates (by rw [List.length_ofFn]; exact wire_fit)
    (wire_reads_fit_w hA) two_lt_wireWidth WireM.oracleCircW_gates_pos
  unfold wireEval
  rw [h1, run_inputs, List.length_ofFn, ← WireM.oracleCircW_bit_w a hA, BCirc.eval,
    WireM.oracleCircW_out]

/-- Entrywise-promise specialization. -/
theorem wireEval_val (hA : AddrP.Adm n p Uin) (a : Fin (OW.width n p r) → ZMod 2) :
    (wireEval n p r Uin a).val = OW.oracleBitWire n p r Uin a := wireEval_val_w hA.admW a

/-- **The cost of the evaluation**: at most `A (2 v + 2) + G (6 v + 8)` indexed bit operations, `A`
the address bits, `G` the gates and `v` the field width of the serialisation. -/
theorem wireEval_cost_w (hA : AddrP.AdmW n p Uin) (a : Fin (OW.width n p r) → ZMod 2) :
    (wireEval n p r Uin a).cost ≤
      OW.width n p r * (2 * wireWidth n p r Uin + 2) +
        (WireM.oracleCircW n p r Uin).gates.length * (6 * wireWidth n p r Uin + 8) := by
  obtain ⟨-, h2⟩ := evalBits_spec (wireWidth n p r Uin) (List.ofFn a)
    (WireM.oracleCircW n p r Uin).gates (by rw [List.length_ofFn]; exact wire_fit)
    (wire_reads_fit_w hA) two_lt_wireWidth WireM.oracleCircW_gates_pos
  rw [List.length_ofFn] at h2
  exact h2

/-- Entrywise-promise specialization. -/
theorem wireEval_cost (hA : AddrP.Adm n p Uin) (a : Fin (OW.width n p r) → ZMod 2) :
    (wireEval n p r Uin a).cost ≤
      OW.width n p r * (2 * wireWidth n p r Uin + 2) +
        (WireM.oracleCircW n p r Uin).gates.length * (6 * wireWidth n p r Uin + 8) := wireEval_cost_w hA.admW a

/-- **At fixed `p`, at the precision of the channel theorems, the evaluation costs
`O(N³ (n + 1)³)`** indexed bit operations. -/
theorem wireEval_cost_fixed_w (p : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      AddrP.AdmW n p Uin → ∀ a : Fin (OW.width n p (RS.rCh n p)) → ZMod 2,
        (wireEval n p (RS.rCh n p) Uin a).cost ≤ C * ((2 ^ n) ^ 3 * (n + 1) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 49152 * (p + 1) + p + 97 := ⟨_, rfl⟩
  obtain ⟨CA, hCA⟩ : ∃ CA : ℕ, CA = 19 * c ^ 4 := ⟨_, rfl⟩
  obtain ⟨CG, hCG⟩ : ∃ CG : ℕ, CG = RS.Cch p := ⟨_, rfl⟩
  refine ⟨8 * (CA + CG + 4) * (CA + CG + 4 + 9), fun n Uin hA a => (wireEval_cost_w hA a).trans ?_⟩
  have hG : (WireM.oracleCircW n p (RS.rCh n p) Uin).gates.length ≤
      CG * ((2 ^ n) ^ 3 * (n + 1) ^ 2) := by rw [hCG]; exact RS.oracleCircW_gates_ch_w hA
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
  -- the envelope at the precision `rCh`
  have hcl : Nat.clog 2 (16384 * (n + p + 1)) ≤ 16384 * (n + p + 1) :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hpn : n + p + 1 ≤ (p + 1) * (n + 1) := by nlinarith
  have hV : WireM.V n p (RS.rCh n p) ≤ c * (n + 1) := by
    have : WireM.V n p (RS.rCh n p) =
        16384 * (n + p + 1) + (p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1))) := rfl
    rw [this]
    have e : c * (n + 1) = 49152 * ((p + 1) * (n + 1)) + (p + 97) * (n + 1) := by rw [hc]; ring
    rw [e]
    have := Nat.mul_le_mul_left 49152 hpn
    have h2 : p + 97 ≤ (p + 97) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (2 ^ n) ^ 3 * (n + 1) ^ 2 = m := ⟨_, rfl⟩
  rw [hm] at hG h4 hm5 hm1
  have hA' : OW.width n p (RS.rCh n p) ≤ CA * m := by
    calc OW.width n p (RS.rCh n p) ≤ 19 * WireM.V n p (RS.rCh n p) ^ 4 := WireM.widthW_le n p _
      _ ≤ 19 * (c * (n + 1)) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hV 4)
      _ = CA * (n + 1) ^ 4 := by rw [hCA]; ring
      _ ≤ CA * m := Nat.mul_le_mul_left _ h4
  have e1 : (CA + CG + 4) * m = CA * m + CG * m + 4 * m := by ring
  have hAG : OW.width n p (RS.rCh n p) +
      (WireM.oracleCircW n p (RS.rCh n p) Uin).gates.length + 4 ≤ (CA + CG + 4) * m := by
    omega
  -- the field width
  have hC : CA + CG + 4 ≤ 2 ^ (CA + CG + 4) := (Nat.lt_two_pow_self).le
  have hpow : OW.width n p (RS.rCh n p) +
      (WireM.oracleCircW n p (RS.rCh n p) Uin).gates.length + 1 ≤ 2 ^ (CA + CG + 4 + 5 * n) := by
    calc OW.width n p (RS.rCh n p) + (WireM.oracleCircW n p (RS.rCh n p) Uin).gates.length + 1
        ≤ (CA + CG + 4) * m := by omega
      _ ≤ 2 ^ (CA + CG + 4) * 2 ^ (5 * n) := Nat.mul_le_mul hC hm5
      _ = 2 ^ (CA + CG + 4 + 5 * n) := (pow_add 2 (CA + CG + 4) (5 * n)).symm
  have hcl' := Nat.clog_le_of_le_pow hpow
  have e : (CA + CG + 4 + 9) * (n + 1) = (CA + CG + 4) * n + (CA + CG + 4) + 9 * n + 9 := by ring
  have hw : wireWidth n p (RS.rCh n p) Uin + 1 ≤ (CA + CG + 4 + 9) * (n + 1) := by
    unfold wireWidth EvaluateBit.width
    omega
  have hw3 := three_le_wireWidth (n := n) (p := p) (r := RS.rCh n p) (Uin := Uin)
  set A := OW.width n p (RS.rCh n p)
  set G := (WireM.oracleCircW n p (RS.rCh n p) Uin).gates.length
  set v := wireWidth n p (RS.rCh n p) Uin
  set K := CA + CG + 4 + 9
  have e1' : A * (2 * v + 2) + G * (6 * v + 8) ≤ (A + G + 4) * (6 * v + 8) := by nlinarith
  have e2 : 6 * v + 8 ≤ 8 * (K * (n + 1)) := by omega
  calc A * (2 * v + 2) + G * (6 * v + 8) ≤ (A + G + 4) * (6 * v + 8) := e1'
    _ ≤ ((CA + CG + 4) * m) * (8 * (K * (n + 1))) := Nat.mul_le_mul hAG e2
    _ = 8 * (CA + CG + 4) * K * ((2 ^ n) ^ 3 * (n + 1) ^ 3) := by rw [← hm]; ring

/-- Entrywise-promise specialization. -/
theorem wireEval_cost_fixed (p : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      AddrP.Adm n p Uin → ∀ a : Fin (OW.width n p (RS.rCh n p)) → ZMod 2,
        (wireEval n p (RS.rCh n p) Uin a).cost ≤ C * ((2 ^ n) ^ 3 * (n + 1) ^ 3) := by
  obtain ⟨C, hC⟩ := wireEval_cost_fixed_w p
  exact ⟨C, fun n Uin hA a => hC n Uin hA.admW a⟩

end BitEval

end Refined

end LinearQuerySynthesis
