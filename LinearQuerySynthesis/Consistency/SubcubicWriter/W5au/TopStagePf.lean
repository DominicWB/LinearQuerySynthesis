import LinearQuerySynthesis.Consistency.SubcubicWriter.W5au.TopStage

set_option autoImplicit false

/-! # The stage theorem (`stage_twin`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5au

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK IBC.LP.W5au SLC TwinRC ColumnWords

variable {P : RecordColumn.Shape} {d : ℕ}

/-- The inputs of the reader block of a stage. -/
def sOf (G : Plan P d) (sw : Bool) (b aT aL aF aA : ℕ) : SIn :=
  ⟨pmOf G, G.Q, b, G.zp, G.op, if sw then G.zp else G.op, if sw then G.op else G.zp, aT, aL, aF, aA, G.T, G.lb,
    G.F, G.Ap⟩

theorem sOf_conn (G : Plan P d) (sw : Bool) (b aT aL aF aA : ℕ) :
    (sOf G sw b aT aL aF aA).conn = RecordTerminalPort.connector G.D G.aw G.Q (2 ^ G.bB) G.K₁ G.K₂ b G.zp G.op
      (if sw then G.zp else G.op) (if sw then G.op else G.zp) G.Tp G.Lp G.F G.Ap := by
  simp only [SIn.conn, sOf, pmOf_D, pmOf_aw, pmOf_Wd, Plan.Tp, Plan.Lp]
  rfl

/-- The environment of the stage before the reader block. -/
abbrev E36 (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ) (pre : List Gt) : List ℤ :=
  planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ++ [((encGtL pre).length : ℤ)] ++ [(pre.length : ℤ)] ++
    [((G.base + pre.length : ℕ) : ℤ)]

theorem len_E36 (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ) (pre : List Gt) :
    (E36 G wa wz aA aZ aR aT aL aRR aDR aCR pre).length = 36 := by simp [len_planArgs]

theorem argsS_eval (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ) (pre : List Gt) (sw : Bool)
    (aF aA' : ℕ) :
    argVals (eM (eM (E36 G wa wz aA aZ aR aT aL aRR aDR aCR pre) (encF G) aF) (encA G) aA') (argsS sw) =
      (sOf G sw (G.base + pre.length) aT aL aF aA').args := by
  cases sw <;> simp [argVals, argsS, Atom.ev, planArgs, eM, SIn.args, sOf, Pm.args, pmOf]

theorem idArgs_eval (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ) (ys : List ℤ) :
    argVals (planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ++ ys) (idArgs 33) =
      planArgs G wa wz aA aZ aR aT aL aRR aDR aCR := argVals_idArgs (len_planArgs ..)

theorem encGtL_len : ∀ gs : List Gt, (encGtL gs).length = 3 * gs.length
  | [] => rfl
  | g :: gs => by
    have h1 : (encGt g).length = 3 := by cases g <;> rfl
    simp only [encGtL, List.flatMap_cons, List.length_append, List.length_cons] at h1 ⊢
    rw [h1, ← encGtL, encGtL_len gs]; ring

/-- Weaken work and fit width under the memory fact. -/
theorem pt_weakB {Pg : LProg} {L : List ℤ} {Q : Mem → Prop} {o : List ℤ} {W W' B B' : ℕ}
    (h : PT Pg L Q o W B) (hW : ∀ m, Q m → W ≤ W') (hB : ∀ m, Q m → B ≤ B') : PT Pg L Q o W' B' :=
  weaken h (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ m _ hp => hW m hp.2) (fun _ m _ hp => hB m hp.2)

theorem stage_twin {V : WiredChain.Circuit → List ℤ} (pre : ∀ {P : RecordColumn.Shape} {d : ℕ}, Plan P d → List Gt)
    (hPre : RowStage fun G => encGtL (pre G)) (hF : RowStage fun G => encF G) (hA : RowStage fun G => encA G)
    (hFl : RowFlen) (hAl : RowAplen) (hS : RowSize) (hR : RowResize) (hC : RowConn V) (sw : Bool) :
    RowStage fun G => V (RecordTerminalPort.connector G.D G.aw G.Q (2 ^ G.bB) G.K₁ G.K₂ (G.base + (pre G).length)
      G.zp G.op (if sw then G.zp else G.op) (if sw then G.op else G.zp) G.Tp G.Lp G.F G.Ap) := by
  obtain ⟨TP, cP, jP, hP⟩ := hPre
  obtain ⟨TF, cF, jF, hF'⟩ := hF
  obtain ⟨TA, cA, jA, hA'⟩ := hA
  obtain ⟨TS, cS, hS'⟩ := hS
  obtain ⟨TR, cR, hR'⟩ := hR
  obtain ⟨TC, cC, jC, hC'⟩ := hC
  refine ⟨stP TP TF TA (SP TS TR TC) sw,
    cP + 8 * cF + 8 * cA + 2 * cC * jC ^ jC * 1800 ^ jC + 3 * cS + 160001 * cR + cC + 1300000,
    jP + jF + jA + 2 * jC + 2, fun P d G wa wz aA aZ aR aT aL aRR aDR aCR => ?_⟩
  -- the measures
  have hS1 : 1 ≤ planSmall G wa wz + 1 := by omega
  have hY1 : 1 ≤ P.s + P.k + 1 := by omega
  have hj2 : 2 ≤ jP + jF + jA + 2 * jC + 2 := by omega
  have hPW : ∀ c' : ℕ, planWork G wa wz c' (jP + jF + jA + 2 * jC + 2) =
      c' * ((P.s + P.k + 1) ^ 2 * (planSmall G wa wz + 1) ^ (jP + jF + jA + 2 * jC + 2)) := fun c' => by
    simp only [planWork]; ring
  generalize hU : (P.s + P.k + 1) ^ 2 * (planSmall G wa wz + 1) ^ (jP + jF + jA + 2 * jC + 2) = U at hPW
  have hSj : ∀ e ≤ jP + jF + jA + 2 * jC + 2, (planSmall G wa wz + 1) ^ e ≤
      (planSmall G wa wz + 1) ^ (jP + jF + jA + 2 * jC + 2) := fun e he => Nat.pow_le_pow_right hS1 he
  have hYY : P.s + P.k + 1 ≤ (P.s + P.k + 1) ^ 2 := by nlinarith
  have hU1 : (planSmall G wa wz + 1) ^ 2 * (P.s + P.k + 1) ≤ U := by
    rw [← hU, Nat.mul_comm]; exact Nat.mul_le_mul hYY (hSj 2 hj2)
  have hUS : planSmall G wa wz + 1 ≤ U := by
    have : planSmall G wa wz + 1 ≤ (planSmall G wa wz + 1) ^ 2 * (P.s + P.k + 1) := by nlinarith
    omega
  have hUSY : (planSmall G wa wz + 1) * (P.s + P.k + 1) ≤ U := by
    have : (planSmall G wa wz + 1) * (P.s + P.k + 1) ≤ (planSmall G wa wz + 1) ^ 2 * (P.s + P.k + 1) :=
      Nat.mul_le_mul_right _ (by nlinarith)
    omega
  have hWX : ∀ cX jX : ℕ, jX ≤ jP + jF + jA + 2 * jC + 2 → planWork G wa wz cX jX ≤ cX * U := fun cX jX h =>
    (planWork_mono G wa wz le_rfl h).trans (hPW cX).le
  -- the plan numbers
  have hpm := pm_small G wa wz
  have hpk := pm_k G
  have hconn : connWork (pmOf G).D (pmOf G).aw (pmOf G).K₁ (pmOf G).K₂ cC jC ≤
      (2 * cC * jC ^ jC * 1800 ^ jC) * U := by
    refine (Pm.conn_le hpm hpk cC jC).trans ?_
    rw [← hU, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hSj _ (by omega)))
  have hXm : (pmOf G).Xmax ≤ 100000 * U := by
    refine (Pm.Xmax_le hpm hpk).trans ?_
    rw [← hU, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hSj 2 hj2))
  have hWd : (pmOf G).Wd + 1 ≤ 80000 * U := by
    refine (Pm.Wd_le hpm hpk).trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [← pow_two]; exact hU1)
  have hD1 : (pmOf G).D + 1 ≤ U := (Pm.D_le hpm hpk).trans hUSY
  have hsm : (pmOf G).L + (pmOf G).bB + (pmOf G).Qs + 1 ≤ planSmall G wa wz + 1 := by
    simp only [Pm.Small] at hpm; omega
  -- the length of the counted prefix, under the stage heap
  have hnp : ∀ m, PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m → (pre G).length ≤ cP * U := fun m hm => by
    have h1 := outLen' (hP P d G wa wz aA aZ aR aT aL aRR aDR aCR) (len_planArgs ..) ⟨rfl, hm⟩
    beta_reduce at h1
    rw [encGtL_len] at h1
    have h2 := hWX cP jP (by omega)
    omega
  have hcU : (cP + 8 * cF + 8 * cA + 2 * cC * jC ^ jC * 1800 ^ jC + 3 * cS + 160001 * cR + cC + 1300000) * U =
      cP * U + 8 * (cF * U) + 8 * (cA * U) + (2 * cC * jC ^ jC * 1800 ^ jC) * U + 3 * (cS * U) +
        160001 * (cR * U) + cC * U + 1300000 * U := by ring
  have hbig : ∀ m, PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m →
      G.base + (pre G).length ≤ G.base + planWork G wa wz
        (cP + 8 * cF + 8 * cA + 2 * cC * jC ^ jC * 1800 ^ jC + 3 * cS + 160001 * cR + cC + 1300000)
        (jP + jF + jA + 2 * jC + 2) := fun m hm => by
    have := hnp m hm
    rw [hPW, hcU]; omega
  have hpow : ∀ Z, planFit G wa wz
      (cP + 8 * cF + 8 * cA + 2 * cC * jC ^ jC * 1800 ^ jC + 3 * cS + 160001 * cR + cC + 1300000)
      (jP + jF + jA + 2 * jC + 2) ≤ Z → ∀ x, x ≤ G.base + planWork G wa wz
        (cP + 8 * cF + 8 * cA + 2 * cC * jC ^ jC * 1800 ^ jC + 3 * cS + 160001 * cR + cC + 1300000)
        (jP + jF + jA + 2 * jC + 2) → x < 2 ^ Z := fun Z hZ x hx => by
    refine (Nat.lt_of_le_of_lt hx (Nat.lt_size_self _)).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
    simp only [planFit] at hZ; omega
  -- the fit width of the reader block
  have hQ2 : G.Q + 2 ^ G.bB < 2 ^ (planSmall G wa wz + 1) := by
    have h0 : G.Q.size + G.bB + 1 ≤ planSmall G wa wz + 1 := by simp only [pmOf] at hsm; omega
    have h1 : G.Q < 2 ^ G.Q.size := Nat.lt_size_self _
    have h2 : 2 ^ G.Q.size ≤ 2 ^ planSmall G wa wz := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ G.bB ≤ 2 ^ planSmall G wa wz := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; omega
  have hfitS : ∀ m, PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m → ∀ aF' aA' : ℕ,
      (sOf G sw (G.base + (pre G).length) aT aL aF' aA').fit cS cR cC jC ≤ planFit G wa wz (cP + 8 * cF + 8 * cA + 2 * cC * jC ^ jC * 1800 ^ jC + 3 * cS + 160001 * cR + cC + 1300000) (jP + jF + jA + 2 * jC + 2) := by
    intro m hm aF' aA'
    have hn := hnp m hm
    have e1 : G.base + (pre G).length + G.Q + 2 ^ (pmOf G).bB +
        connWork (pmOf G).D (pmOf G).aw (pmOf G).K₁ (pmOf G).K₂ cC jC + (pmOf G).Xmax =
        (G.base + ((pre G).length + connWork (pmOf G).D (pmOf G).aw (pmOf G).K₁ (pmOf G).K₂ cC jC +
          (pmOf G).Xmax)) + (G.Q + 2 ^ G.bB) := by simp only [pmOf]; ring
    have h1 := size_add_le (G.base + ((pre G).length + connWork (pmOf G).D (pmOf G).aw (pmOf G).K₁ (pmOf G).K₂ cC jC +
          (pmOf G).Xmax)) (G.Q + 2 ^ G.bB)
    have h2 : (G.base + ((pre G).length + connWork (pmOf G).D (pmOf G).aw (pmOf G).K₁ (pmOf G).K₂ cC jC +
          (pmOf G).Xmax)).size ≤ (G.base + planWork G wa wz (cP + 8 * cF + 8 * cA + 2 * cC * jC ^ jC * 1800 ^ jC + 3 * cS + 160001 * cR + cC + 1300000) (jP + jF + jA + 2 * jC + 2)).size :=
      Nat.size_le_size (by rw [hPW, hcU]; omega)
    have h3 : (G.Q + 2 ^ G.bB).size ≤ planSmall G wa wz + 1 := Nat.size_le.2 hQ2
    have h4 : (pmOf G).bB + 1 ≤ planSmall G wa wz + 1 := by omega
    have h5 : (cS + cR + cC + 3) * (planSmall G wa wz + 1) ≤ (cP + 8 * cF + 8 * cA + 2 * cC * jC ^ jC * 1800 ^ jC + 3 * cS + 160001 * cR + cC + 1300000) * (planSmall G wa wz + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h6 : (cS + cR + cC + 3) * (planSmall G wa wz + 1) = cS * (planSmall G wa wz + 1) +
        cR * (planSmall G wa wz + 1) + cC * (planSmall G wa wz + 1) + 3 * (planSmall G wa wz + 1) := by ring
    have h7 : cS ≤ cS * (planSmall G wa wz + 1) := Nat.le_mul_of_pos_right _ hS1
    have h8 : cR ≤ cR * (planSmall G wa wz + 1) := Nat.le_mul_of_pos_right _ hS1
    have h9 : cC ≤ cC * (planSmall G wa wz + 1) := Nat.le_mul_of_pos_right _ hS1
    simp only [SIn.fit, sOf, planFit]
    rw [e1]
    omega
  -- the reader block
  have hMem : ∀ aF' aA' : ℕ, ∀ m, (PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m ∧ HeapAt m aF' (encF G)) ∧
      HeapAt m aA' (encA G) → (sOf G sw (G.base + (pre G).length) aT aL aF' aA').Mem0 m := by
    intro aF' aA' m hm
    refine ⟨hm.1.1.2.2.2.1, hm.1.1.2.2.2.2.1, hm.1.2, hm.2, fun t ht => ?_, fun t _ => ?_⟩
    · simp only [sOf]; rw [hFl G ht, pmOf_wp]
    · simp only [sOf]; rw [hAl G t, pmOf_wA]
  have h42 := fun aF' aA' : ℕ => pt_weakB (pt_eq (pt_callPN
    (L := eM (eM (E36 G wa wz aA aZ aR aT aL aRR aDR aCR (pre G)) (encF G) aF') (encA G) aA')
    (Q := fun m => (PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m ∧ HeapAt m aF' (encF G)) ∧ HeapAt m aA' (encA G))
    (S_pt hS' hR' hC' (sOf G sw (G.base + (pre G).length) aT aL aF' aA')) (argsS sw) 25 42
    (SIn.len_args _) (by simp [len_planArgs]) (by cases sw <;> rfl) (by cases sw <;> simp [argsS, Atom.WS])
    (argsS_eval G wa wz aA aZ aR aT aL aRR aDR aCR (pre G) sw aF' aA') (hMem aF' aA'))
    (congrArg V (sOf_conn G sw (G.base + (pre G).length) aT aL aF' aA')))
    (W' := (sOf G sw (G.base + (pre G).length) aT aL 0 0).work cS cR cC jC)
    (B' := planFit G wa wz (cP + 8 * cF + 8 * cA + 2 * cC * jC ^ jC * 1800 ^ jC + 3 * cS + 160001 * cR + cC + 1300000) (jP + jF + jA + 2 * jC + 2)) (fun _ _ => le_rfl)
    (fun m hm => by rw [argsLmax_argsS, Nat.max_zero]; exact hfitS m hm.1.1 aF' aA')
  -- the phase table
  have h39 := fun aF' : ℕ => pt_matN (L := eM (E36 G wa wz aA aZ aR aT aL aRR aDR aCR (pre G)) (encF G) aF')
    (Q := fun m => PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m ∧ HeapAt m aF' (encF G)) 39 (by simp [len_planArgs])
    (hmono_and (hmono_planHeap G wa wz aA aZ aR aT aL aRR aDR aCR) (hmono_heapAt _ _))
    (pt_callN (L := eM (E36 G wa wz aA aZ aR aT aL aRR aDR aCR (pre G)) (encF G) aF')
      (Q := fun m => PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m ∧ HeapAt m aF' (encF G)) (hA' P d G wa wz aA aZ aR aT aL aRR aDR aCR)
      (idArgs 33) 39 (by simp [len_planArgs]) (idArgs_length 33)
      (fun a ha => by simpa using idArgs_ws (k := 33) (e := 6) a ha)
      (fun m hm => ⟨by simp only [eM, E36, List.append_assoc]; exact idArgs_eval .., hm.1⟩) (fun _ _ => rfl)
      (o := encA G) (planFit G wa wz (cP + 8 * cF + 8 * cA + 2 * cC * jC ^ jC * 1800 ^ jC + 3 * cS + 160001 * cR + cC + 1300000) (jP + jF + jA + 2 * jC + 2))
      (by rw [argsLmax_idArgs, Nat.max_zero]; exact planFit_mono G wa wz (by omega) (by omega)))
    (fun aA' => h42 aF' aA')
  -- the floor table
  have h36 := pt_matN (L := E36 G wa wz aA aZ aR aT aL aRR aDR aCR (pre G)) (Q := PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR) 36 (len_E36 ..)
    (hmono_planHeap G wa wz aA aZ aR aT aL aRR aDR aCR)
    (pt_callN (L := E36 G wa wz aA aZ aR aT aL aRR aDR aCR (pre G)) (Q := PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR)
      (hF' P d G wa wz aA aZ aR aT aL aRR aDR aCR) (idArgs 33) 36 (len_E36 ..) (idArgs_length 33)
      (fun a ha => by simpa using idArgs_ws (k := 33) (e := 3) a ha)
      (fun m hm => ⟨by simp only [E36, List.append_assoc]; exact idArgs_eval .., hm⟩) (fun _ _ => rfl)
      (o := encF G) (planFit G wa wz (cP + 8 * cF + 8 * cA + 2 * cC * jC ^ jC * 1800 ^ jC + 3 * cS + 160001 * cR + cC + 1300000) (jP + jF + jA + 2 * jC + 2))
      (by rw [argsLmax_idArgs, Nat.max_zero]; exact planFit_mono G wa wz (by omega) (by omega)))
    (fun aF' => h39 aF')
  -- the base of the reader
  have h35 := pt_bind (L := planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ++ [((encGtL (pre G)).length : ℤ)] ++ [((pre G).length : ℤ)]) (Q := PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR)
    .add (.var 17) (.var 34) (by simp [len_planArgs, Atom.WS]) (by simp [len_planArgs, Atom.WS])
    (x := ((G.base + (pre G).length : ℕ) : ℤ)) (by simp [Atom.ev, Op.app, planArgs]) h36
    (fun Z m hZ _ _ hm _ => by rw [Int.natAbs_natCast]; exact hpow Z hZ _ (hbig m hm))
  have h34 := pt_bind (L := planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ++ [((encGtL (pre G)).length : ℤ)]) (Q := PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR)
    .div (.var 33) (.lit 3) (by simp [len_planArgs, Atom.WS]) (by simp [Atom.WS])
    (x := ((pre G).length : ℤ)) (by simp [Atom.ev, Op.app, planArgs, encGtL_len]) h35
    (fun Z m hZ _ _ hm _ => by
      rw [Int.natAbs_natCast]; exact hpow Z hZ _ (by have := hbig m hm; omega))
  -- the count of the gates before the reader
  have hp : IsTwin (TP.call 33 34 (idArgs 33)) 34 (fun ys m => (∃ t : ℤ, ys = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ++ [t]) ∧ PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => encGtL (pre G)) (fun _ => planWork G wa wz cP jP) (fun _ => planFit G wa wz (cP + 8 * cF + 8 * cA + 2 * cC * jC ^ jC * 1800 ^ jC + 3 * cS + 160001 * cR + cC + 1300000) (jP + jF + jA + 2 * jC + 2)) :=
    (hP P d G wa wz aA aZ aR aT aL aRR aDR aCR).callT (idArgs_length 33)
      (fun a ha => by simpa using idArgs_ws (k := 33) (e := 1) a ha) _
      (fun ys m _ hp => by obtain ⟨⟨t, rfl⟩, hm⟩ := hp; exact ⟨idArgs_eval .., hm⟩) _ _
      (fun _ _ _ _ => le_rfl)
      (fun Z ys m _ _ hZ => ⟨(planFit_mono G wa wz (by omega) (by omega)).trans hZ, fun a ha => by
        simp only [idArgs, List.mem_map] at ha; obtain ⟨i, _, rfl⟩ := ha; trivial⟩)
  have h33 := pt_count (L := planArgs G wa wz aA aZ aR aT aL aRR aDR aCR) (Q := PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR) (hmono_planHeap G wa wz aA aZ aR aT aL aRR aDR aCR) hp h34
  refine weaken h33 (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun xs m _ hpr => ?_) (fun _ _ _ _ => by simp)
  -- the work
  have hm := hpr.2
  have hWP := hWX cP jP (by omega)
  have hWF := hWX cF jF (by omega)
  have hWA := hWX cA jA (by omega)
  have hlF := outLen' (hF' P d G wa wz aA aZ aR aT aL aRR aDR aCR) (len_planArgs ..) ⟨rfl, hm⟩
  have hlA := outLen' (hA' P d G wa wz aA aZ aR aT aL aRR aDR aCR) (len_planArgs ..) ⟨rfl, hm⟩
  beta_reduce at hlF hlA
  have f1 : cS * ((pmOf G).D + 1) ≤ cS * U := Nat.mul_le_mul_left _ hD1
  have f2 : cS * ((pmOf G).L + 1) ≤ cS * U := Nat.mul_le_mul_left _ (by omega)
  have f3 : cR * ((pmOf G).Wd + 1) ≤ 80000 * (cR * U) := by
    calc cR * ((pmOf G).Wd + 1) ≤ cR * (80000 * U) := Nat.mul_le_mul_left _ hWd
      _ = 80000 * (cR * U) := by ring
  have f4 : 1 ≤ U := by omega
  simp only [SIn.work, sOf]
  rw [hPW, hcU]
  omega

end W5au

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
