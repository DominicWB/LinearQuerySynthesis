import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bt.MuxMain
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bu.ConnMain
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5au.Check
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bq.PayAll
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5br.IdxAll
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bs.LayerAll
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.Kit

set_option autoImplicit false

/-! # Unconditional B3M (`W5bt`), B3C (`W5bu`), and `W5au` stage instantiation -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace B3MC

open IBC IBC.LP SLC TwinRC HornerTwin RecordColumn RecordColumn.Arrays ColumnWords

/-! ## Section definitions (`S_mux_twin`, `S_muxOut_twin`, `S_conn_twin`, `S_connOut_twin`) -/

/-- Auxiliary specification `S_mux_twin`. -/
abbrev S_mux_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (a d Q B K₁ K₂ b z o top f g aI aJ : ℕ) (I J : List ℕ),
    K₂ ≤ RecordTerminalPayload.width a →
    IsTwin T 16 (fun xs m => xs = muxArgs a d Q B K₁ K₂ b z o top f g aI I.length aJ J.length ∧
        HeapAt m aI (encL I) ∧ HeapAt m aJ (encL J))
      (fun _ _ => encGtL (muxC a d Q B K₁ K₂ b z o top f g I J).code)
      (fun _ => muxWork a d K₁ K₂ I.length J.length c j)
      (fun _ => (top + b + Q + B + muxWork a d K₁ K₂ I.length J.length c j).size + c)

/-- Auxiliary specification `S_muxOut_twin`. -/
abbrev S_muxOut_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (a d Q B K₁ K₂ b z o top f g aI aJ : ℕ) (I J : List ℕ),
    K₂ ≤ RecordTerminalPayload.width a →
    IsTwin T 16 (fun xs m => xs = muxArgs a d Q B K₁ K₂ b z o top f g aI I.length aJ J.length ∧
        HeapAt m aI (encL I) ∧ HeapAt m aJ (encL J))
      (fun _ _ => encL (muxC a d Q B K₁ K₂ b z o top f g I J).out)
      (fun _ => muxWork a d K₁ K₂ I.length J.length c j)
      (fun _ => (top + b + Q + B + muxWork a d K₁ K₂ I.length J.length c j).size + c)

/-- Auxiliary specification `S_conn_twin`. -/
abbrev S_conn_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA : ℕ)
    (Tw Nw : List ℕ) (F A : ℕ → List ℕ), K₂ ≤ RecordTerminalPayload.width a →
    IsTwin T 19 (fun xs m => xs = connArgs d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA ∧
        HeapAt m aT (encL Tw) ∧ HeapAt m aN (encL Nw) ∧ TabHeap d F A aF wF aA wA m)
      (fun _ _ => encGtL (RecordTerminalPort.connector d a Q B K₁ K₂ base z o q₁ q₂ Tw Nw F A).code)
      (fun _ => connWork d a K₁ K₂ c j) (fun _ => (base + Q + B + connWork d a K₁ K₂ c j).size + c)

/-- Auxiliary specification `S_connOut_twin`. -/
abbrev S_connOut_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA : ℕ)
    (Tw Nw : List ℕ) (F A : ℕ → List ℕ), K₂ ≤ RecordTerminalPayload.width a →
    IsTwin T 19 (fun xs m => xs = connArgs d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA ∧
        HeapAt m aT (encL Tw) ∧ HeapAt m aN (encL Nw) ∧ TabHeap d F A aF wF aA wA m)
      (fun _ _ => encL (RecordTerminalPort.connector d a Q B K₁ K₂ base z o q₁ q₂ Tw Nw F A).out)
      (fun _ => connWork d a K₁ K₂ c j) (fun _ => (base + Q + B + connWork d a K₁ K₂ c j).size + c)

/-! ## Unconditional B3M (`W5bt`) and B3C (`W5bu`) theorems -/

/-- **B3M (`muxOut_twin`)**, unconditional. -/
theorem muxOut_twin : S_muxOut_twin := W5bt.muxOut_twin

/-- **B3M (`mux_twin`)**, unconditional. -/
theorem mux_twin : S_mux_twin := W5bt.mux_twin_of W5bq.payCode_twin W5bq.payOut_twin

/-- **B3C (`connOut_twin`)**, unconditional. -/
theorem connOut_twin : S_connOut_twin :=
  W5bu.connOut_twin_of W5br.idxGates_twin W5br.idxRegs_twin W5bq.payCode_twin muxOut_twin

/-- **B3C (`conn_twin`)**, unconditional. -/
theorem conn_twin : S_conn_twin :=
  W5bu.conn_twin_of W5br.idxGates_twin W5br.idxRegs_twin W5bq.payCode_twin W5bs.layer_twin mux_twin

/-! ## Definitional equality checks against `W5auCheck` -/

example : S_conn_twin = W5auCheck.S_conn_twin := rfl
example : S_connOut_twin = W5auCheck.S_connOut_twin := rfl

/-!  ## `W5au` stage instantiation (conditional ONLY on peer rows) -/

/-- **Conditional `c1_twin_of_b12`** from the B1/B2 row hypotheses (with all connector sub-twins closed unconditionally). -/
theorem c1_twin_of_b12
    (h_floorsG : W5auCheck.S_floorsG_twin) (h_phaseG : W5auCheck.S_phaseG_twin)
    (h_massF : W5auCheck.S_massF_twin) (h_phaseAp : W5auCheck.S_phaseAp_twin)
    (h_F_len : W5auCheck.S_F_length) (h_Ap_len : W5auCheck.S_Ap_length) :
    W5auCheck.S_c1_twin :=
  W5auCheck.check_c1_twin h_floorsG h_phaseG h_massF h_phaseAp h_F_len h_Ap_len
    Kit.size_twin Kit.resize_twin conn_twin

/-- **Conditional `c1out_twin_of_b12`** from the B1/B2 row hypotheses (with all connector sub-twins closed unconditionally). -/
theorem c1out_twin_of_b12
    (h_floorsG : W5auCheck.S_floorsG_twin) (h_phaseG : W5auCheck.S_phaseG_twin)
    (h_massF : W5auCheck.S_massF_twin) (h_phaseAp : W5auCheck.S_phaseAp_twin)
    (h_F_len : W5auCheck.S_F_length) (h_Ap_len : W5auCheck.S_Ap_length) :
    W5auCheck.S_c1out_twin :=
  W5auCheck.check_c1out_twin h_floorsG h_phaseG h_massF h_phaseAp h_F_len h_Ap_len
    Kit.size_twin Kit.resize_twin connOut_twin

/-- **Conditional `c2_twin_of_b12`** from the B1/B2 row hypotheses (with all connector sub-twins closed unconditionally). -/
theorem c2_twin_of_b12
    (h_floorsG : W5auCheck.S_floorsG_twin) (h_phaseG : W5auCheck.S_phaseG_twin)
    (h_massF : W5auCheck.S_massF_twin) (h_phaseAp : W5auCheck.S_phaseAp_twin)
    (h_F_len : W5auCheck.S_F_length) (h_Ap_len : W5auCheck.S_Ap_length) :
    W5auCheck.S_c2_twin :=
  W5auCheck.check_c2_twin h_floorsG h_phaseG h_massF h_phaseAp h_F_len h_Ap_len
    Kit.size_twin Kit.resize_twin conn_twin

/-- **Conditional `c2out_twin_of_b12`** from the B1/B2 row hypotheses (with all connector sub-twins closed unconditionally). -/
theorem c2out_twin_of_b12
    (h_floorsG : W5auCheck.S_floorsG_twin) (h_phaseG : W5auCheck.S_phaseG_twin)
    (h_massF : W5auCheck.S_massF_twin) (h_phaseAp : W5auCheck.S_phaseAp_twin)
    (h_F_len : W5auCheck.S_F_length) (h_Ap_len : W5auCheck.S_Ap_length) :
    W5auCheck.S_c2out_twin :=
  W5auCheck.check_c2out_twin h_floorsG h_phaseG h_massF h_phaseAp h_F_len h_Ap_len
    Kit.size_twin Kit.resize_twin conn_twin connOut_twin

end B3MC

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
