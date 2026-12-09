import LinearQuerySynthesis.Consistency.TerminalRows.W5ae.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Lets
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Mux
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Pure
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0WF
import LinearQuerySynthesis.Consistency.RowLayout.W5bf.RowGsSplit
import LinearQuerySynthesis.Consistency.RowLayout.W5ag.Lib
set_option autoImplicit false

/-! Gate ordering and output-size bounds for the row layout. The shared gate compiler supplies its wire-order invariant. -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5bf

export LinearQuerySynthesis.IBC.LP.W5aeK (encGtL_length)
export LinearQuerySynthesis.RandomSubcubic.GateTwin (addSum_lt' below_append below_replicate compIns_len compIns_wf comp_WF encGtL_append mulAux_wf mulStep_wf out_le_work wcirc_drop_WF wwf_cons)


open SLC IBC IBC.LP TwinRC

/-!  ## The word compiler reads only earlier wires (`G0WF.lean`) -/











theorem reads_mono {g : Gt} {a b : ℕ} (h : g.Reads a) (hab : a ≤ b) : g.Reads b := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.SelC.reads_mono, *]

/-- **The gates of a compiled let-program and a final constant** read below `n W + |wcirc| + 1`. -/
theorem gateList_reads {W n : ℕ} {es : List WExp} (hW : 1 ≤ W) (hok : LetsOK es n) :
    ∀ g ∈ wcirc W n (letsProg n es) ++ [Gt.const 0],
      g.Reads (n * W + (wcirc W n (letsProg n es)).length + 1) := by
  have hwf : WWF n (letsProg n es) :=
    (letsComp_spec es id n n (fun _ => 0) (fun _ => 0) hok (fun u hu => ⟨hu, rfl⟩)).1
  have hr := (wcirc_drop_WF hW hwf).1
  have hlen : (wcirc W n (letsProg n es)).length = ((wcirc W n (letsProg n es)).drop 2).length + 2 := by
    simp [wcirc]
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · have e : wcirc W n (letsProg n es) = Gt.const 0 :: Gt.const 1 :: (wcirc W n (letsProg n es)).drop 2 := by
      simp [wcirc]
    rw [e] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · trivial
    rcases List.mem_cons.1 hg with rfl | hg
    · trivial
    exact reads_mono (hr g hg) (by omega)
  · rw [List.mem_singleton.1 hg]; trivial

/-! ## Twin facts -/


theorem heapAt_self (l : List ℤ) : HeapAt ⟨[], l⟩ 0 l := ⟨by simp, fun j _ => by simp⟩

theorem pt_maxB {P : LProg} {L : List ℤ} {Q : IBC.LP.Mem → Prop} {o : List ℤ} {W B : ℕ}
    (h : TW5.PT P L Q o W (max B B)) : TW5.PT P L Q o W B := by rwa [max_self] at h

theorem natAbs_lt_of {x S B Z : ℕ} (hx : x ≤ S) (hB : S.size ≤ B) (hZ : B ≤ Z) :
    ((x : ℤ)).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]
  exact W5ag.lt_pow_of_size_le ((W5ag.size_le_of_le hx).trans (hB.trans hZ))



theorem encL_length (l : List ℕ) : (encL l).length = l.length := by simp [encL]

end W5bf

end RandomSubcubic

end LinearQuerySynthesis
