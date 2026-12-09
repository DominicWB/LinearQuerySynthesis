import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bi.FrameCheck
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.ColPins
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aj.A1Main
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.Main
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.ReadPublic
import LinearQuerySynthesis.Consistency.SubcubicWriter.B3MC.CheckColSub
import LinearQuerySynthesis.Consistency.TerminalRows.W5r.AngTwin
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.KeptExport
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2Iface

set_option autoImplicit false

/-!
# Unconditional level-body assembly for the randomised subcubic compiler

Combines all proved column, front, payload, angle, and kept-block twin units into unconditional
proofs of `BodyTwin.colGates_twin_lt`, `BodyTwin.colPins_twin_lt`, `BodyTwin.body_twin`, and
`SubcubicJoin.bodyC_spec_uncond` using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SubcubicJoin

open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds ColTwin

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

noncomputable section

/-! ## Unconditional closure of all nine column-part component obligations -/

theorem a12Rows_proved : ColTwin.B3MCCheck.A12Rows :=
  { phase := ColTwin.A1.phase_twin
    refs := ColTwin.A1.refs_twin
    reads := ColTwin.A2Public.reads_checked
    idx := ColTwin.idx_twin_lt
    pinO := ColTwin.pinO_twin_lt
    pinL := ColTwin.pinL_twin_lt }

theorem w0_twin_uncond : ColTwin.B3MCCheck.S_w0_twin :=
  ColTwin.B3MCCheck.w0_twin a12Rows_proved TermTwin.FrontW5r.angEnc_twin

theorem w0c1_twin_uncond : ColTwin.B3MCCheck.S_w0c1_twin :=
  ColTwin.B3MCCheck.w0c1_twin a12Rows_proved TermTwin.FrontW5r.angEnc_twin

theorem w0c2_twin_uncond : ColTwin.B3MCCheck.S_w0c2_twin :=
  ColTwin.B3MCCheck.w0c2_twin a12Rows_proved TermTwin.FrontW5r.angEnc_twin

theorem adj_twin_uncond : ColTwin.B3MCCheck.S_adj_twin :=
  ColTwin.B3MCCheck.adj_twin a12Rows_proved TermTwin.FrontW5r.angEnc_twin

theorem w1c1_twin_uncond : ColTwin.B3MCCheck.S_w1c1_twin :=
  ColTwin.B3MCCheck.w1c1_twin a12Rows_proved TermTwin.FrontW5r.angEnc_twin

theorem w1c2_twin_uncond : ColTwin.B3MCCheck.S_w1c2_twin :=
  ColTwin.B3MCCheck.w1c2_twin a12Rows_proved TermTwin.FrontW5r.angEnc_twin

theorem kept_twin_uncond : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i q : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i q)
      (fun _ _ => encGtL (RecordColumnKept.block (final C₀ n p) (exponent C₀ n p) i q))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (q + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) :=
  KeptExport.kept_twin

theorem kept0_twin_uncond : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i q : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i q)
      (fun _ _ => encL (RecordColumnKept.pins0 (final C₀ n p) (exponent C₀ n p) i q))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (q + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) :=
  KeptExport.kept0_twin

theorem kept1_twin_uncond : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i q : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i q)
      (fun _ _ => encL (RecordColumnKept.pins1 (final C₀ n p) (exponent C₀ n p) i q))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (q + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) :=
  KeptExport.kept1_twin

/-! ## Unconditional column-part assembly -/

theorem goodAllJ_uncond :
    ∃ (P : ColTwin.Progs) (c j Cm Ca : ℕ), 1 ≤ j ∧ ∀ (C₀ n p i : ℕ)
      (H : ChildFrame C₀ n p i (final C₀ n p)) (b aC aπ : ℕ), i < (final C₀ n p).J →
      ColTwin.Good P C₀ n p i H b aC aπ (tailWork C₀ n p i c j) c Cm Ca := by
  obtain ⟨Tph, c1, j1, h1⟩ := ColTwin.A1.phase_twin
  obtain ⟨Trd, c2, j2, h2⟩ := ColTwin.A2Public.reads_checked
  obtain ⟨Tct, c3, j3, h3⟩ := ColTwin.ctl_twin_lt
  obtain ⟨Tw0, c4, j4, h4⟩ := w0_twin_uncond
  obtain ⟨T01, c5, j5, h5⟩ := w0c1_twin_uncond
  obtain ⟨T02, c6, j6, h6⟩ := w0c2_twin_uncond
  obtain ⟨Tad, c7, j7, h7⟩ := adj_twin_uncond
  obtain ⟨T11, c8, j8, h8⟩ := w1c1_twin_uncond
  obtain ⟨T12, c9, j9, h9⟩ := w1c2_twin_uncond
  obtain ⟨Tkp, c10, j10, h10⟩ := kept_twin_uncond
  obtain ⟨Tk0, c11, j11, h11⟩ := kept0_twin_uncond
  obtain ⟨Tk1, c12, j12, h12⟩ := kept1_twin_uncond
  obtain ⟨Tm, Cm, hm⟩ := GateTwin.muxW_twin
  obtain ⟨Ta, Ca, ha⟩ := GateTwin.affine_twin
  refine ⟨⟨Tph, Trd, Tct, Tw0, T01, T02, Tad, T11, T12, Tkp, Tk0, Tk1, Tm, Ta⟩,
    c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12,
    j1 + j2 + j3 + j4 + j5 + j6 + j7 + j8 + j9 + j10 + j11 + j12 + 1, Cm, Ca, by omega,
    fun C₀ n p i H b aC aπ hi => ?_⟩
  have a1 := fun b => h1 C₀ n p i b hi
  have a2 := fun b => h2 C₀ n p i b hi
  have a3 := fun b => h3 C₀ n p i b hi
  have a10 := fun q => h10 C₀ n p i q hi
  have a11 := fun q => h11 C₀ n p i q hi
  have a12 := fun q => h12 C₀ n p i q hi
  have b4 := fun b aC aπ => h4 C₀ n p i H b aC aπ hi
  have b5 := fun b aC aπ => h5 C₀ n p i H b aC aπ hi
  have b6 := fun b aC aπ => h6 C₀ n p i H b aC aπ hi
  have b7 := fun b aC aπ => h7 C₀ n p i H b aC aπ hi
  have b8 := fun b aC aπ => h8 C₀ n p i H b aC aπ hi
  have b9 := fun b aC aπ => h9 C₀ n p i H b aC aπ hi
  have wA : ∀ {T : LProg} {c' j' : ℕ} {v : ℕ → List ℤ},
      (∀ b : ℕ, IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b) (fun _ _ => v b)
        (fun _ => tailWork C₀ n p i c' j') (fun _ => (b + tailWork C₀ n p i c' j').size + c' * (tailSmall C₀ n p i + 1))) →
      c' ≤ c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 →
      j' ≤ j1 + j2 + j3 + j4 + j5 + j6 + j7 + j8 + j9 + j10 + j11 + j12 + 1 → ∀ b : ℕ,
      IsTwin T 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True) (fun _ _ => v b)
        (fun _ => tailWork C₀ n p i (c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12)
          (j1 + j2 + j3 + j4 + j5 + j6 + j7 + j8 + j9 + j10 + j11 + j12 + 1))
        (fun _ => (b + tailWork C₀ n p i (c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12)
          (j1 + j2 + j3 + j4 + j5 + j6 + j7 + j8 + j9 + j10 + j11 + j12 + 1)).size +
          (c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12) * (tailSmall C₀ n p i + 1)) := by
    intro T c' j' v h hc hj b
    have := ColTwin.tailWork_mono (C₀ := C₀) (n := n) (p := p) (i := i) hc hj
    refine IBC.LP.W5aeK.mono_K (IBC.LP.W5aeK.pureT (h b)) this ?_
    have e1 := Nat.size_le_size (Nat.add_le_add_left this b)
    have e2 := Nat.mul_le_mul_right (tailSmall C₀ n p i + 1) hc
    omega
  have wB : ∀ {T : LProg} {c' j' : ℕ} {v : ℕ → List ℤ},
      (∀ b aC aπ : ℕ, IsTwin T 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
        (fun _ _ => v b)
        (fun _ => tailWork C₀ n p i c' j') (fun _ => (b + tailWork C₀ n p i c' j').size + c' * (tailSmall C₀ n p i + 1))) →
      c' ≤ c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 →
      j' ≤ j1 + j2 + j3 + j4 + j5 + j6 + j7 + j8 + j9 + j10 + j11 + j12 + 1 → ∀ b aC aπ : ℕ,
      IsTwin T 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m) (fun _ _ => v b)
        (fun _ => tailWork C₀ n p i (c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12)
          (j1 + j2 + j3 + j4 + j5 + j6 + j7 + j8 + j9 + j10 + j11 + j12 + 1))
        (fun _ => (b + tailWork C₀ n p i (c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12)
          (j1 + j2 + j3 + j4 + j5 + j6 + j7 + j8 + j9 + j10 + j11 + j12 + 1)).size +
          (c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12) * (tailSmall C₀ n p i + 1)) := by
    intro T c' j' v h hc hj b aC aπ
    have := ColTwin.tailWork_mono (C₀ := C₀) (n := n) (p := p) (i := i) hc hj
    refine IBC.LP.W5aeK.mono_K (h b aC aπ) this ?_
    have e1 := Nat.size_le_size (Nat.add_le_add_left this b)
    have e2 := Nat.mul_le_mul_right (tailSmall C₀ n p i + 1) hc
    omega
  refine ⟨wA a1 (by omega) (by omega) b, wA a2 (by omega) (by omega) b, wA a3 (by omega) (by omega) b,
    wB b4 (by omega) (by omega) b aC aπ, wB b5 (by omega) (by omega) b aC aπ,
    wB b6 (by omega) (by omega) b aC aπ, wB b7 (by omega) (by omega) b aC aπ,
    wB b8 (by omega) (by omega) b aC aπ, wB b9 (by omega) (by omega) b aC aπ,
    wA a10 (by omega) (by omega), wA a11 (by omega) (by omega), wA a12 (by omega) (by omega), hm, ha,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ColTwin.lenB (wB b4 (by omega) (by omega) b 0 (encAP H.chosen).length)
  · exact ColTwin.lenB (wB b7 (by omega) (by omega) b 0 (encAP H.chosen).length)
  · exact ColTwin.lenB (wB b5 (by omega) (by omega) b 0 (encAP H.chosen).length)
  · exact ColTwin.lenB (wB b6 (by omega) (by omega) b 0 (encAP H.chosen).length)
  · exact ColTwin.lenB (wB b8 (by omega) (by omega) b 0 (encAP H.chosen).length)
  · exact ColTwin.lenB (wB b9 (by omega) (by omega) b 0 (encAP H.chosen).length)

theorem colGates_twin_lt_uncond : BodyTwin.colGates_twin_lt_stmt := by
  obtain ⟨P, c, j, Cm, Ca, hj, hG⟩ := goodAllJ_uncond
  exact ⟨P.gatesP, ColTwin.cT c Cm Ca, j, fun C₀ n p i H b aC aπ hi =>
    ColTwin.gates_inst P H b aC aπ c j Cm Ca hj (hG C₀ n p i H b aC aπ hi)⟩

theorem colPins_twin_lt_uncond : BodyTwin.colPins_twin_lt_stmt := by
  obtain ⟨P, c, j, Cm, Ca, hj, hG⟩ := goodAllJ_uncond
  exact ⟨P.pinsP, ColTwin.cT c Cm Ca, j, fun C₀ n p i H b aC aπ k hi =>
    ColTwin.pins_inst P H b aC aπ c j Cm Ca hj (hG C₀ n p i H b aC aπ hi) k⟩

/-! ## Unconditional level-body twin and machine specification -/

theorem body_twin_uncond : BodyTwin.body_twin_stmt :=
  BodyTwin.body_from_columns colGates_twin_lt_uncond colPins_twin_lt_uncond

open FrontTwin SubcubicFile in
theorem bodyC_spec_uncond :
    ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p : ℕ) (R : Recipe (final C₀ n p))
      (i aK aU Z : ℕ) (m : Mem) (s : St),
      FrontOK (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) → i < (final C₀ n p).J →
      Bilinear.BaseIdentity R.formula →
      FrontHeap (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU m →
      bodyFit R i c j ≤ Z → T.lmax ≤ Z → 3 + 64 + T.depth < 2 ^ Z →
      EnvB Z (frontArgs (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU ++ pubArgs C₀ n p i) →
      MemB Z m →
      m.buf.length + (c * (frontWork (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) + 1) +
        tailWork C₀ n p i c j) < 2 ^ Z →
      m.heap.length + (c * (frontWork (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) + 1) +
        tailWork C₀ n p i c j) < 2 ^ Z →
      Inv (frontArgs (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU ++ pubArgs C₀ n p i) m s →
      let xs := frontArgs (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU ++ pubArgs C₀ n p i
      (bodyC R i c j Z).val = bodies R i ∧
        (T.run xs m).buf = m.buf ++ encBody (bodyC R i c j Z).val ∧
        Inv xs (T.run xs m) ((comp 64 T).run s).val ∧ MemB Z (T.run xs m) ∧
        ((comp 64 T).run s).val.out = s.out ∧
        ((comp 64 T).run s).cost ≤ (bodyC R i c j Z).cost := by
  obtain ⟨T, c, j, h⟩ := body_twin_uncond
  refine ⟨T, c, j, fun C₀ n p R i aK aU Z m s hok hi idn hh hB hlit hd hE hM h1 h2 hI => ?_⟩
  have tw := h C₀ n p R i aK aU hok hi idn
  have hk : (frontArgs (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU ++
      pubArgs C₀ n p i).length = 64 := by
    rw [List.length_append, FrontTwin.frontArgs_length]; rfl
  obtain ⟨i1, i2, i3, i4, i5⟩ := GateTwin.twin_machine tw hk ⟨rfl, hh⟩ hB hlit hd hE hM h1 h2 hI
  exact ⟨rfl, i2, i1, i3, i4, i5⟩

end

end SubcubicJoin

end RandomSubcubic

end LinearQuerySynthesis

namespace LinearQuerySynthesis.RandomSubcubic.BodyTwin
theorem body_twin : body_twin_stmt := SubcubicJoin.body_twin_uncond
theorem colGates_twin_lt : colGates_twin_lt_stmt := SubcubicJoin.colGates_twin_lt_uncond
theorem colPins_twin_lt : colPins_twin_lt_stmt := SubcubicJoin.colPins_twin_lt_uncond
end LinearQuerySynthesis.RandomSubcubic.BodyTwin
