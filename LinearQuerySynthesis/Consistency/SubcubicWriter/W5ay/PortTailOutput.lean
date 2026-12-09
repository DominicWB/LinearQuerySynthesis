import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PortTailCells

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PortW
open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain IBC.LP.HorE Exec Gen
theorem out_twin {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ) (C : ℕ)
    (hC1 : 16 ≤ C) (hM : H.M ≤ frontNum H + C * frontWork H)
    (aR aG aX aS aM af aa aRf : ℕ) :
    IsTwin outP 92
      (fun ys m => ys = L92 H aK aU aR aG aX aS aM af aa aRf ∧ Q92 H aK aU aR aG aX aS aM af aa aRf m)
      (fun _ _ => [((H.base + H.front.length : ℕ) : ℤ), ((H.active : ℕ) : ℤ), ((H.flag : ℕ) : ℤ)] ++
        (encL H.winner ++ encL H.fullChild))
      (fun _ => 128 * frontWork H) (fun _ => bB H C) := by
  obtain ⟨-, -, W1, -, -, ex1, -, -, -, -, -, -, -, -, K12_1, -⟩ := pubs H
  obtain ⟨mW, -, -, -, -, -, -, -, -, -, -, -, mres, mvals, -, -, mdi⟩ := meas H
  change dim H.C i * dim H.C i * 2 * (bw H + 4) ≤ 10 * frontWork H at mres
  have f1 := fW1 H
  have hK : H.C.K₁ + H.C.K₂ ≤ frontWork H := cnt_le_work H (HorW.cnt_K H)
  have hB1 : 1 ≤ bB H C := le_trans (by omega) (bB_ge H C)
  have hCW : 16 * frontWork H ≤ C * frontWork H := Nat.mul_le_mul_right _ hC1
  have hP := hpQ92 H aK aU aR aG aX aS aM af aa aRf
  have hM_eq : H.M = H.flag + 1 + dim H.C i * dim H.C i * 2 * (bw H + 4) := by
    rw [M_flag]
    change H.flag + 1 + dim H.C i * (dim H.C i * 2) * (bw H + 4) = _
    ring
  -- 1. Three wires
  have hWires : IsTwin wiresP 92
      (fun ys m => ys = L92 H aK aU aR aG aX aS aM af aa aRf ∧ Q92 H aK aU aR aG aX aS aM af aa aRf m)
      (fun _ _ => [((H.base + H.front.length : ℕ) : ℤ), ((H.active : ℕ) : ℤ), ((H.flag : ℕ) : ℤ)])
      (fun _ => 6 * frontWork H) (fun _ => bB H C) :=
    wmono (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) (by simp only [L92, Lpre]; psimp))
      (by simp; omega) le_rfl
  -- 2. Winner word
  have hWin : IsTwin winP 92
      (fun ys m => ys = L92 H aK aU aR aG aX aS aM af aa aRf ∧ Q92 H aK aU aR aG aX aS aM af aa aRf m)
      (fun _ _ => encL H.winner) (fun _ => 12 * frontWork H) (fun _ => bB H C) := by
    have h0 : IsTwin winP 92
        (fun ys m => ys = L92 H aK aU aR aG aX aS aM af aa aRf ∧ Q92 H aK aU aR aG aX aS aM af aa aRf m)
        (fun _ _ => (List.range (H.C.K₁ + H.C.K₂)).flatMap (winCell H))
        (fun _ => 2 + (H.C.K₁ + H.C.K₂) * (8 + 2)) (fun _ => bB H C) := by
      refine loopE' 8 hP (L92_length H aK aU aR aG aX aS aM af aa aRf)
        (by simp [Atom.WS]) (by simp only [L92, Lpre]; psimp)
        (by simp [Atom.lmax]) (by simp [Atom.WS, LProg.WS, outsP]) (fun r hr => ?_)
      by_cases hlt : 1 + r < (pinsE H).length
      · have hlt' : 1 + r < (H.F.layout.mux (nxt H) H.ds).pins.length := by
          simpa only [pinsE, encL_len] using hlt
        refine ⟨8, ?_, le_rfl⟩
        refine bindE (WB := 7) (x := ((1 + r : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
          (by simp only [L92, Lpre]; psimp) (nb H (M := 0) (by omega) (fun _ _ => by omega)) ?_
        refine bindE (WB := 6) (x := ((1 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
          (lt_app1 _ _ _ _ (by simp only [L92, Lpre]; psimp) (by simp only [L92, Lpre]; psimp) hlt)
          (nb H (M := frontWork H) (by omega) (fun _ _ => by omega)) ?_
        refine iteTE (W := 5) (by simp [Atom.WS]) (by simp only [L92, Lpre]; psimp) ?_
          (by simp [LProg.WS, outsP])
        refine bindE (WB := 4) (x := ((aM + (1 + r) : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
          (by simp only [L92, Lpre]; psimp)
          (HorW.bda (fun m hm => (heap_cell hm.1.1.1.2 hlt').1)) ?_
        refine hgetE (WB := 2)
          (x := (((H.F.layout.mux (nxt H) H.ds).pins.getD (1 + r) 0 : ℕ) : ℤ))
          (by simp [Atom.WS]) (fun m hm => ?_) ?_
        · refine hget_cell_at hm.1.1.1.2 hlt' ?_
          simp only [L92, Lpre]; psimp
        · exact outsE (by simp [Atom.WS]) (by simp [Atom.lmax])
            (by simp only [winCell, ite_eq_left hlt', L92, Lpre]; psimp)
      · have hlt' : ¬ 1 + r < (H.F.layout.mux (nxt H) H.ds).pins.length := by
          simpa only [pinsE, encL_len] using hlt
        refine ⟨3, ?_, by omega⟩
        refine bindE (WB := 2) (x := ((1 + r : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
          (by simp only [L92, Lpre]; psimp) (nb H (M := 0) (by omega) (fun _ _ => by omega)) ?_
        refine bindE (WB := 1) (x := ((0 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
          (lt_app0 _ _ (1 + r) (pinsE H).length (by simp only [L92, Lpre]; psimp)
            (by simp only [L92, Lpre]; psimp) (Nat.le_of_not_gt hlt))
          (nb H (M := frontWork H) (by omega) (fun _ _ => by omega)) ?_
        refine iteFE (W := 0) (by simp [Atom.WS]) (by simp only [L92, Lpre]; psimp)
          (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) (by simp only [winCell, ite_eq_right hlt', List.map_nil]))
          (by simp [Atom.WS, LProg.WS, outsP])
    exact omono (wmono h0 (by omega) le_rfl) (win_cells H)
  -- 3. Child state constants [0, 1]
  have hConst : IsTwin fcConstP 92
      (fun ys m => ys = L92 H aK aU aR aG aX aS aM af aa aRf ∧ Q92 H aK aU aR aG aX aS aM af aa aRf m)
      (fun _ _ => encL [0, 1]) (fun _ => 4 * frontWork H) (fun _ => bB H C) :=
    wmono (outsE (by simp [Atom.WS]) (lmaxB _ (by simp [Atom.lmax]) hB1) (by simp [Atom.ev, encL]))
      (by simp; omega) le_rfl
  -- 4. Child tag word
  have hTag : IsTwin fcTagP 92
      (fun ys m => ys = L92 H aK aU aR aG aX aS aM af aa aRf ∧ Q92 H aK aU aR aG aX aS aM af aa aRf m)
      (fun _ _ => encL ((List.range H.W).map (fun j => H.tagW.getD j 0)))
      (fun _ => 7 * frontWork H) (fun _ => bB H C) := by
    have h0 : IsTwin fcTagP 92
        (fun ys m => ys = L92 H aK aU aR aG aX aS aM af aa aRf ∧ Q92 H aK aU aR aG aX aS aM af aa aRf m)
        (fun _ _ => (List.range H.W).flatMap (fun j => [((2 + j : ℕ) : ℤ)]))
        (fun _ => 2 + H.W * (3 + 2)) (fun _ => bB H C) := by
      refine loopE hP (L92_length H aK aU aR aG aX aS aM af aa aRf)
        (by simp [Atom.WS]) (by simp only [L92, Lpre]; psimp)
        (by simp [Atom.lmax]) (by simp [Atom.WS, LProg.WS, outsP]) (fun j hj => ?_)
      refine bindE (WB := 2) (x := ((2 + j : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
        (by simp only [L92, Lpre]; psimp) (nb H (M := 2 * frontWork H) (by omega) (fun _ _ => by omega)) ?_
      exact outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) (by simp only [L92, Lpre]; psimp)
    exact omono (wmono h0 (by omega) le_rfl) (tag_cells H)
  -- 5. Child register word (H.refs)
  have hReg : IsTwin fcRegP 92
      (fun ys m => ys = L92 H aK aU aR aG aX aS aM af aa aRf ∧ Q92 H aK aU aR aG aX aS aM af aa aRf m)
      (fun _ _ => encL ((List.range H.W).map (fun j => H.refs.getD j 0)))
      (fun _ => 11 * frontWork H) (fun _ => bB H C) := by
    have h0 : IsTwin fcRegP 92
        (fun ys m => ys = L92 H aK aU aR aG aX aS aM af aa aRf ∧ Q92 H aK aU aR aG aX aS aM af aa aRf m)
        (fun _ _ => (List.range H.W).flatMap (fun j => [((H.refs.getD j 0 : ℕ) : ℤ)]))
        (fun _ => 2 + H.W * (7 + 2)) (fun _ => bB H C) := by
      refine loopE' 7 hP (L92_length H aK aU aR aG aX aS aM af aa aRf)
        (by simp [Atom.WS]) (by simp only [L92, Lpre]; psimp)
        (by simp [Atom.lmax]) (by simp [Atom.WS, LProg.WS, outsP]) (fun j _ => ?_)
      by_cases hlt : j < H.refs.length
      · refine ⟨7, ?_, le_rfl⟩
        refine bindE (WB := 6) (x := ((1 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
          (lt_app1 _ _ j H.refs.length (by simp only [L92, Lpre]; psimp) (by simp only [L92, Lpre]; psimp) hlt)
          (nb H (M := frontWork H) (by omega) (fun _ _ => by omega)) ?_
        refine iteTE (W := 5) (by simp [Atom.WS]) (by simp only [L92, Lpre]; psimp) ?_
          (by simp [Atom.WS, LProg.WS, outsP])
        refine bindE (WB := 4) (x := ((aRf + j : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
          (by simp only [L92, Lpre]; psimp)
          (HorW.bda (fun m hm => (heap_cell hm.2 hlt).1)) ?_
        refine hgetE (WB := 2) (x := ((H.refs.getD j 0 : ℕ) : ℤ)) (by simp [Atom.WS]) (fun m hm => ?_) ?_
        · refine hget_cell_at hm.2 hlt ?_
          simp only [L92, Lpre]; psimp
        · exact outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) (by simp only [L92, Lpre]; psimp)
      · have hge : H.refs.length ≤ j := Nat.le_of_not_gt hlt
        refine ⟨4, ?_, by omega⟩
        refine bindE (WB := 3) (x := ((0 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
          (lt_app0 _ _ j H.refs.length (by simp only [L92, Lpre]; psimp) (by simp only [L92, Lpre]; psimp) hge)
          (nb H (M := frontWork H) (by omega) (fun _ _ => by omega)) ?_
        refine iteFE (W := 2) (by simp [Atom.WS]) (by simp only [L92, Lpre]; psimp)
          (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) ?_) (by simp [Atom.WS, LProg.WS, outsP])
        simp only [List.map_cons, List.map_nil, Atom.ev]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
        rfl
    exact omono (wmono h0 (by omega) le_rfl) (reg_cells H)
  -- 6. Child reset values (fcVals)
  have hVals : IsTwin fcValsP 92
      (fun ys m => ys = L92 H aK aU aR aG aX aS aM af aa aRf ∧ Q92 H aK aU aR aG aX aS aM af aa aRf m)
      (fun _ _ => encL (fcVals (dim H.C i) (exponent C₀ n p i) (bw H) H.flag))
      (fun _ => 85 * frontWork H) (fun _ => bB H C) := by
    have h0 : IsTwin fcValsP 92
        (fun ys m => ys = L92 H aK aU aR aG aX aS aM af aa aRf ∧ Q92 H aK aU aR aG aX aS aM af aa aRf m)
        (fun _ _ => (List.range (dim H.C i * dim H.C i * 2)).flatMap
          (fun q => (List.range (exponent C₀ n p i + 4)).flatMap fun l => [fcCell H q l]))
        (fun _ => 1 + (2 + (dim H.C i * dim H.C i * 2) * ((4 + 7 * (exponent C₀ n p i + 4)) + 2)))
        (fun _ => bB H C) := by
      refine bindE (x := ((exponent C₀ n p i + 4 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
        (by simp only [L92, Lpre]; psimp) (nb H (M := 4 * frontWork H) (by omega) (fun _ _ => by omega)) ?_
      refine loopE' (4 + 7 * (exponent C₀ n p i + 4)) hP
        (by simp only [List.length_append, L92_length, List.length_cons, List.length_nil])
        (by simp [Atom.WS]) (by simp only [L92, Lpre]; psimp)
        (by simp [Atom.lmax]) (by simp [Atom.WS, LProg.WS, outsP]) (fun q hq => ?_)
      have hq1 : q * (bw H + 4) ≤ dim H.C i * dim H.C i * 2 * (bw H + 4) := Nat.mul_le_mul_right _ hq.le
      have hq2 : q * (bw H + 4) + (bw H + 4) ≤ dim H.C i * dim H.C i * 2 * (bw H + 4) := by
        simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (bw H + 4) hq
      refine ⟨1 + (1 + (2 + (exponent C₀ n p i + 4) * (5 + 2))), ?_, by omega⟩
      refine bindE (x := ((q * (bw H + 4) : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
        (by simp only [L92, Lpre]; psimp) (nb H (M := 10 * frontWork H) (by omega) (fun _ _ => by omega)) ?_
      refine bindE (x := ((H.flag + 1 + q * (bw H + 4) : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
        (by simp only [L92, Lpre]; psimp) (nb H (M := C * frontWork H) le_rfl (fun _ _ => by omega)) ?_
      refine loopE' 5 hP
        (by simp only [List.length_append, L92_length, List.length_cons, List.length_nil])
        (by simp [Atom.WS]) (by simp only [L92, Lpre]; psimp)
        (by simp [Atom.lmax]) (by simp [Atom.WS, LProg.WS, outsP]) (fun l _ => ?_)
      by_cases hlt : l < bw H + 4
      · refine ⟨5, ?_, le_rfl⟩
        refine bindE (WB := 4) (x := ((1 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
          (lt_app1 _ _ l (bw H + 4) (by simp only [L92, Lpre]; psimp) (by simp only [L92, Lpre]; psimp) hlt)
          (nb H (M := frontWork H) (by omega) (fun _ _ => by omega)) ?_
        refine iteTE (W := 3) (by simp [Atom.WS]) (by simp only [L92, Lpre]; psimp) ?_
          (by simp [Atom.WS, LProg.WS, outsP])
        refine bindE (WB := 2) (x := ((H.flag + 1 + q * (bw H + 4) + l : ℕ) : ℤ))
          (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp only [L92, Lpre]; psimp)
          (nb H (M := C * frontWork H) le_rfl (fun _ _ => by omega)) ?_
        exact outsE (by simp [Atom.WS]) (by simp [Atom.lmax])
          (by simp only [fcCell, ite_eq_left hlt, L92, Lpre]; psimp)
      · refine ⟨4, ?_, by omega⟩
        refine bindE (WB := 3) (x := ((0 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
          (lt_app0 _ _ l (bw H + 4) (by simp only [L92, Lpre]; psimp) (by simp only [L92, Lpre]; psimp)
            (Nat.le_of_not_gt hlt))
          (nb H (M := frontWork H) (by omega) (fun _ _ => by omega)) ?_
        refine iteFE (W := 2) (by simp [Atom.WS]) (by simp only [L92, Lpre]; psimp)
          (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) (by simp only [fcCell, ite_eq_right hlt, List.map_cons, List.map_nil, Atom.ev]; rfl))
          (by simp [Atom.WS, LProg.WS, outsP])
    have hvw : 1 + (2 + (dim H.C i * dim H.C i * 2) * ((4 + 7 * (exponent C₀ n p i + 4)) + 2)) =
        3 + 6 * (dim H.C i * dim H.C i * 2) + 7 * (dim H.C i * dim H.C i * 2 * (exponent C₀ n p i + 4)) := by
      ring
    exact omono (wmono h0 (by rw [hvw]; omega) le_rfl) (fcVals_cells H)
  have hFc : IsTwin fcP 92
      (fun ys m => ys = L92 H aK aU aR aG aX aS aM af aa aRf ∧ Q92 H aK aU aR aG aX aS aM af aa aRf m)
      (fun _ _ => encL H.fullChild) (fun _ => 107 * frontWork H) (fun _ => bB H C) :=
    omono (wmono (seqE hP hConst (seqE hP hTag (seqE hP hReg hVals))) (by omega) le_rfl) (fc_out_eq H)
  exact wmono (seqE hP hWires (seqE hP hWin hFc)) (by omega) le_rfl


end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PortW
