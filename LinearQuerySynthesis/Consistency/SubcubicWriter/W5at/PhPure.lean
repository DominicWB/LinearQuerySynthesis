import LinearQuerySynthesis.Consistency.SubcubicWriter.W5at.Neg

set_option autoImplicit false

/-! # Pure facts on the phase residues -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5at

open IBC IBC.LP SLC TwinRC HornerTwin ColumnWords RecordColumn RecordColumn.Arrays

/-! ## Widths -/

theorem plan_e {P : Shape} {d : ℕ} (G : Plan P d) : G.e = max G.ea (max G.ez P.b) := rfl

theorem plan_w {P : Shape} {d : ℕ} (G : Plan P d) :
    G.w = 17 * ((G.n + G.e + G.va + G.vz + 1) + G.n + G.e + 1) +
      G.L * (G.n + 17 * ((G.n + G.e + G.va + G.vz + 1) + G.n + G.e + 1) + 2) + 3 := rfl

theorem plan_Wp (w prec bB : ℕ) : Wp w prec bB = 2 * w + (prec + 3) * (bB + 1) + 10 := rfl

theorem plan_D {P : Shape} {d : ℕ} (G : Plan P d) : G.D = (G.L + 1) * P.k := rfl

theorem max_eq_add (a b : ℕ) : max a b = b + (a - b) := by omega

/-! ## The plan heap -/

theorem planHeap_hmp {P : Shape} {d : ℕ} (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ) :
    HMP (PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR) := by
  intro m b t h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨heapAt_grow h1 b t, heapAt_grow h2 b t, heapAt_grow h3 b t, heapAt_grow h4 b t, heapAt_grow h5 b t,
    heapAt_grow h6 b t, heapAt_grow h7 b t, heapAt_grow h8 b t, h9, h10⟩

/-! ## Labels and live input words -/

theorem atLabel_fst (L k : ℕ) (t : Fin (RecordColumnMass.dim L k)) :
    (RecordColumnMass.atLabel L k t).1.val = t.val / k := by
  simp [RecordColumnMass.atLabel, Enum.equiv, finProdFinEquiv]
  rfl

theorem atLabel_snd (L k : ℕ) (t : Fin (RecordColumnMass.dim L k)) :
    (RecordColumnMass.atLabel L k t).2.val = t.val % k := by
  simp [RecordColumnMass.atLabel, Enum.equiv, finProdFinEquiv]
  rfl

theorem resize_replicate {w V z : ℕ} (hw : 1 ≤ w) :
    WiredScreen.resize (List.replicate w z) V = List.replicate V z := by
  rw [resize_eq]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.length_replicate, List.getElem_replicate]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp

/-- **A live input word of the angle block**: the selected seed word, or the zero wire at degree 0. -/
theorem inPins_eq (L k w prec bB zp : ℕ) (r : ℕ → Fin k → ℕ → List ℕ) {j q : ℕ}
    (hj : j < RecordColumnMass.dim L k) (hq : q < 2) (hw : 1 ≤ w) :
    ColumnWords.inPins L k w prec bB zp r (2 * j + q) =
      if j / k = 0 then List.replicate (Wp w prec bB) zp
      else WiredScreen.resize (r (j / k - 1) ⟨j % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => by
        simp [RecordColumnMass.dim, h] at hj))⟩ q) (Wp w prec bB) := by
  unfold ColumnWords.inPins RecordColumnMass.ports
  have := RecordColumnMass.select_at L k (List.replicate w zp) r ⟨j, hj⟩ q hq
  simp only at this
  rw [this, atLabel_fst]
  split
  · exact resize_replicate hw
  · congr 3

/-! ## The seed table -/

/--  **A seed word in the table** `encR G`. -/
theorem heapAt_encR {P : Shape} {d : ℕ} (G : Plan P d) {m : Mem} {a : ℕ}
    (hr : ∀ j < G.L, ∀ (c : Fin P.k) q, q < 2 → (G.r j c q).length = G.w) (h : HeapAt m a (encR G))
    {j : ℕ} (hj : j < G.L) (c : Fin P.k) {q : ℕ} (hq : q < 2) :
    HeapAt m (a + ((j * P.k + c.val) * 2 + q) * G.w) (encL (G.r j c q)) := by
  unfold encR at h
  simp only [encL_flatMap] at h
  have l2 : ∀ j, j < G.L → ∀ c : Fin P.k,
      ((List.range 2).flatMap fun q => encL (G.r j c q)).length = 2 * G.w := by
    intro j hj c
    rw [length_flatMap_const (n := G.w) _ _ (fun q hq => by simp [encL, hr j hj c q (List.mem_range.1 hq)])]
    simp
  have l1 : ∀ j, j < G.L → ((List.finRange P.k).flatMap fun c =>
      (List.range 2).flatMap fun q => encL (G.r j c q)).length = P.k * (2 * G.w) := by
    intro j hj
    rw [length_flatMap_const (n := 2 * G.w) _ _ (fun c _ => l2 j hj c)]; simp
  have h1 := heapAt_flatMap _ (List.range G.L) a (fun j hj => l1 j (List.mem_range.1 hj)) h j (by simpa using hj)
  simp only [List.getElem_range] at h1
  have h2 := heapAt_flatMap _ (List.finRange P.k) _ (fun c _ => l2 j hj c) h1 c.val (by simp)
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at h2
  have h3 := heapAt_flatMap (n := G.w) _ (List.range 2) _
    (fun q hq => by simp [encL, hr j hj c q (List.mem_range.1 hq)]) h2 q (by simpa using hq)
  simp only [List.getElem_range] at h3
  have e : a + j * (P.k * (2 * G.w)) + c.val * (2 * G.w) + q * G.w = a + ((j * P.k + c.val) * 2 + q) * G.w := by
    ring
  rw [e] at h3; exact h3

/-! ## The phase block -/

/-- **B2: the phase-residue ports have the angle module's width** (the target `Ap_length`). -/
theorem Ap_length {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) (t : ℕ) :
    (G.Ap t).length = Wp G.w G.prec G.bB := by
  simp [Plan.Ap, ColumnWords.pins, RecordTerminalJobs.Op.out, RecordTerminalJobs.phases,
    WiredTerminalPhase.out, wout_length]

theorem phases_size (w prec bB : ℕ) : (RecordTerminalJobs.phases w prec bB).size =
    2 * Wp w prec bB + (WiredTerminalPhase.code w prec bB).length + 1 := rfl

theorem phases_out (w prec bB b : ℕ) : (RecordTerminalJobs.phases w prec bB).out b 0 =
    (WiredTerminalPhase.out w prec bB).map
      (WiredProduct.port b (2 * Wp w prec bB + (WiredTerminalPhase.code w prec bB).length)) := rfl

/-- The phase block's output word is `compLetsOut_twin`'s value at the canonical layout. -/
theorem phaseOut_eq (w prec bB : ℕ) : WiredTerminalPhase.out w prec bB =
    [9 + 3 * (bB - 1)].flatMap fun u => (SLC.comp (Wp w prec bB) (2 * Wp w prec bB) (2 * Wp w prec bB + 1)
      (2 * Wp w prec bB + 2) (inWords (Wp w prec bB)) 2
        (letsProg 2 (AngC.Ang (Wp w prec bB) prec bB 0 1 2))).2
        (letsReg 2 (AngC.Ang (Wp w prec bB) prec bB 0 1 2) u) := by
  simp [WiredTerminalPhase.out, WiredTerminalPhase.regs, wout, AngC.nS]

theorem phaseCode_eq (w prec bB : ℕ) : WiredTerminalPhase.code w prec bB =
    wcirc (Wp w prec bB) 2 (letsProg 2 (AngC.Ang (Wp w prec bB) prec bB 0 1 2)) := rfl

theorem srcTab_two (W : ℕ) : GateTwin.srcTab 2 (inWords W) (2 * W) (2 * W + 1) =
    (List.range (2 * W + 2)).map fun i => 0 + 1 * i := srcTab_inWords W 2

theorem range2_flatMap {α : Type} (f : ℕ → List α) : (List.range 2).flatMap f = f 0 ++ f 1 := by
  simp [List.range_succ]

/-- `G.phaseG` as one link per negation job, then one link per angle job. -/
theorem phaseG_eq {P : Shape} {d : ℕ} (G : Plan P d) :
    encGtL G.phaseG =
      (List.range G.D).flatMap (fun j => encGtL (WiredProduct.link
        (G.base₁ + j * (Wp G.w G.prec G.bB + (wcirc (Wp G.w G.prec G.bB) 1 (letsProg 1 negE)).length + 1))
        (ColumnWords.inPins G.L P.k G.w G.prec G.bB G.zp G.r (2 * j + 1))
        (wcirc (Wp G.w G.prec G.bB) 1 (letsProg 1 negE)))) ++
      (List.range G.D).flatMap (fun j => encGtL (WiredProduct.link
        (ColumnWords.mid G.L P.k G.w G.prec G.bB G.base₁ +
          j * (2 * Wp G.w G.prec G.bB + (WiredTerminalPhase.code G.w G.prec G.bB).length + 1))
        (ColumnWords.inPins G.L P.k G.w G.prec G.bB G.zp G.r (2 * j) ++
          (wout (Wp G.w G.prec G.bB) 1 (letsProg 1 negE) (letsReg 1 negE 1)).map (WiredProduct.port
            (G.base₁ + j * (Wp G.w G.prec G.bB + (wcirc (Wp G.w G.prec G.bB) 1 (letsProg 1 negE)).length + 1))
            (Wp G.w G.prec G.bB + (wcirc (Wp G.w G.prec G.bB) 1 (letsProg 1 negE)).length)))
        (WiredTerminalPhase.code G.w G.prec G.bB))) := by
  have hW : ∀ u, (ColumnWords.inPins G.L P.k G.w G.prec G.bB G.zp G.r u).length = Wp G.w G.prec G.bB :=
    fun u => WiredScreen.resize_length _ _
  simp only [Plan.phaseG, ColumnWords.gates, ColumnWords.negG, ColumnWords.phG, encGtL_append]
  congr 1
  · rw [jobs_eq, encGtL_flatMap]
    apply List.flatMap_congr
    intro j _
    rw [negOp_one _ _ _ (hW _), negOp_size]
  · rw [jobs_eq, encGtL_flatMap]
    apply List.flatMap_congr
    intro j _
    simp only [RecordTerminalJobs.Op.one, RecordTerminalJobs.phases]
    rw [flat_eq _ 2 _ (fun q hq => by
      unfold ColumnWords.phIn; split
      · exact hW _
      · simp [negOp_out, wout_length])]
    have e0 : ColumnWords.phIn G.L P.k G.w G.prec G.bB G.base₁ G.zp G.r (2 * j + 0) =
        ColumnWords.inPins G.L P.k G.w G.prec G.bB G.zp G.r (2 * j) := by
      unfold ColumnWords.phIn; rw [ite_eq_left (by omega)]; rfl
    have e1 : ColumnWords.phIn G.L P.k G.w G.prec G.bB G.base₁ G.zp G.r (2 * j + 1) =
        (negOp (Wp G.w G.prec G.bB)).out (G.base₁ + j * (negOp (Wp G.w G.prec G.bB)).size) 0 := by
      unfold ColumnWords.phIn; rw [ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]
    rw [range2_flatMap, e0, e1, negOp_out, negOp_size]
    rfl

/-- `encA G` as the relocated output word of each angle job. -/
theorem encA_eq {P : Shape} {d : ℕ} (G : Plan P d) :
    encA G = (List.range G.D).flatMap fun t => encL ((WiredTerminalPhase.out G.w G.prec G.bB).map
      (WiredProduct.port (ColumnWords.mid G.L P.k G.w G.prec G.bB G.base₁ +
          t * (2 * Wp G.w G.prec G.bB + (WiredTerminalPhase.code G.w G.prec G.bB).length + 1))
        (2 * Wp G.w G.prec G.bB + (WiredTerminalPhase.code G.w G.prec G.bB).length))) := by
  unfold encA
  rw [encL_flatMap]
  rfl

end W5at

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
