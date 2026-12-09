import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bq.PayProg
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5z.DivMain

set_option autoImplicit false

/-!
# B3P: proofs of `payCode_twin` and `payOut_twin`

Mirrors `DivBits3` and `DivMain`:
* `payBits_pt`: `payBitsP` computes `wbits (width a) [payload (width a) a Q B]` in work `O(a + 1)`
  and fit `(Q + B + a + 2).size + 12`;
* `payEnc_pt`: `payEncP` writes the 196-number TwinLX encoding of the zeroed payload expression;
* `payCode_twin_of`: compiles the zeroed program (`wcircLets_twin`) and patches its constant gates
  (`wcirc_patch_stmt` / `wcirc_patch_pf`, `patchL_twin_stmt` / `patchL_twin_pf`);
* `payOut_twin_of`: extracts register word `3` (`wout_zeroCst_stmt` / `wout_zeroCst_pf`,
  `TwinLX.lprogOut_twin_statement`, `GateTwin` bridges).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5bq

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK SLC FrontTwin FrontTwin.DivZ RecordTerminalPayload

/-- Fit width of the B3P sub-programs. -/
def Bp (a Q B : ℕ) : ℕ := (Q + B + a + 2).size + 40

theorem bp_lt {a Q B Z y : ℕ} (hZ : Bp a Q B ≤ Z) (hy : y ≤ 4096 * (Q + B + a + 2)) : y < 2 ^ Z := by
  have h1 := Nat.lt_size_self (Q + B + a + 2)
  have h2 : 2 ^ ((Q + B + a + 2).size + 12) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by unfold Bp at hZ; omega)
  rw [pow_add] at h2
  have h3 : 4096 * (Q + B + a + 2) < 2 ^ (Q + B + a + 2).size * 2 ^ 12 := by
    rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_right h1 (by norm_num)
  omega

theorem bp_natAbs {a Q B Z y : ℕ} (hZ : Bp a Q B ≤ Z) (hy : y ≤ 4096 * (Q + B + a + 2)) :
    ((y : ℕ) : ℤ).natAbs < 2 ^ Z := by
  simp only [Int.natAbs_natCast]; exact bp_lt hZ hy

theorem size_B_le_bp (a Q B : ℕ) : (2 * B + 2).size + 2 ≤ Bp a Q B := by
  have h1 : 2 * B + 2 < 2 ^ ((Q + B + a + 2).size + 1) := by
    have := Nat.lt_size_self (Q + B + a + 2)
    rw [pow_succ]; omega
  have h2 := Nat.size_le.2 h1
  unfold Bp; omega

theorem size_Q1_le_bp (a Q B : ℕ) : (2 * (Q + 1) + 2).size + 2 ≤ Bp a Q B := by
  have h1 : 2 * (Q + 1) + 2 < 2 ^ ((Q + B + a + 2).size + 1) := by
    have := Nat.lt_size_self (Q + B + a + 2)
    rw [pow_succ]; omega
  have h2 := Nat.size_le.2 h1
  unfold Bp; omega

/-! ## Patch bits -/

theorem payDB_pt {Q : Mem → Prop} (hQ : HMono Q) (a m : ℕ) :
    PT dbP [(a : ℤ), (m : ℤ), ((width a : ℕ) : ℤ), ((5 * a : ℕ) : ℤ)] Q (encL (payDB a m))
      (42000 * (a + 1)) ((2 * m + 2).size + 2) := by
  have haW := a_le_width a
  have hS := hQ.stableM
  have h1 := pt_callP (L := [(a : ℤ), (m : ℤ), ((width a : ℕ) : ℤ), ((5 * a : ℕ) : ℤ)])
    (sh_pt hS m a (width a) haW) [.var 1, .var 0, .var 2] rfl (by simp [Atom.WS])
    (by simp [argVals, Atom.ev]) (fun _ h => h)
  have h2 := pt_callP (L := [(a : ℤ), (m : ℤ), ((width a : ℕ) : ℤ), ((5 * a : ℕ) : ℤ)])
    (k_pt hQ m (5 * a) (width a)) [.var 1, .var 3, .var 2] rfl (by simp [Atom.WS])
    (by simp [argVals, Atom.ev]) (fun _ h => h)
  have h3 := pt_callP (L := [(a : ℤ), (m : ℤ), ((width a : ℕ) : ℤ), ((5 * a : ℕ) : ℤ)])
    (sh_pt hS 1 a (width a) haW) [.lit 1, .var 0, .var 2] rfl (by simp [Atom.WS])
    (by simp [argVals, Atom.ev]) (fun _ h => h)
  refine pt_mono (pt_eq (pt_seq hS h1 (pt_seq hS h2 h3)) ?_) ?_ ?_
  · simp [payDB, encL]
  · rw [width_eq]; omega
  · simp [argsLmax, Atom.lmax]

/-- Environment of `payBitsP` after its 4 binds. -/
abbrev bEnv (a Q B : ℕ) : List ℤ :=
  [(a : ℤ), (Q : ℤ), (B : ℤ)] ++ [((1000 * a : ℕ) : ℤ)] ++ [((width a : ℕ) : ℤ)] ++
    [((5 * a : ℕ) : ℤ)] ++ [((Q + 1 : ℕ) : ℤ)]

theorem payBits_pt (a Q B : ℕ) :
    PT payBitsP [(a : ℤ), (Q : ℤ), (B : ℤ)] (fun _ => True)
      (encL (wbits (width a) [payload (width a) a Q B])) (220000 * (a + 1)) (Bp a Q B) := by
  have hS := stableM_true
  have h0W := Nat.zero_le (width a)
  have hBB := size_B_le_bp a Q B
  have hBQ := size_Q1_le_bp a Q B
  have hsB := pt_callP (L := bEnv a Q B) (Q := fun _ => True) (sh_pt hS B 0 (width a) h0W)
    [.var 2, .lit 0, .var 4] rfl (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun _ _ => trivial)
  have hs1 := pt_callP (L := bEnv a Q B) (Q := fun _ => True) (sh_pt hS 1 0 (width a) h0W)
    [.lit 1, .lit 0, .var 4] rfl (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun _ _ => trivial)
  have hsQ := pt_callP (L := bEnv a Q B) (Q := fun _ => True) (sh_pt hS (Q + 1) 0 (width a) h0W)
    [.var 6, .lit 0, .var 4] rfl (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun _ _ => trivial)
  have hdB := pt_callP (L := bEnv a Q B) (Q := fun _ => True) (payDB_pt hmono_true a B)
    [.var 0, .var 2, .var 4, .var 5] rfl (by simp [Atom.WS]) (by simp [argVals, Atom.ev])
    (fun _ _ => trivial)
  have hdQ := pt_callP (L := bEnv a Q B) (Q := fun _ => True) (payDB_pt hmono_true a (Q + 1))
    [.var 0, .var 6, .var 4, .var 5] rfl (by simp [Atom.WS]) (by simp [argVals, Atom.ev])
    (fun _ _ => trivial)
  have hbody :=
    pt_seq hS (pt_outs (L := bEnv a Q B) (Q := fun _ => True) [.lit 0, .lit 1] (by simp [Atom.WS]))
      (pt_seq hS hsB (pt_seq hS hdB (pt_seq hS hsB (pt_seq hS hs1 (pt_seq hS hsQ
        (pt_seq hS hs1 (pt_seq hS hdQ (pt_seq hS hsQ (pt_seq hS hsQ hdQ)))))))))
  have hinner : PT payBitsBody (bEnv a Q B) (fun _ => True)
      (encL (wbits (width a) [payload (width a) a Q B]))
      (4 + (12 * width a + 8 + (42000 * (a + 1) + (12 * width a + 8 + (12 * width a + 8 +
        (12 * width a + 8 + (12 * width a + 8 + (42000 * (a + 1) + (12 * width a + 8 +
        (12 * width a + 8 + 42000 * (a + 1))))))))))) (Bp a Q B) := by
    refine pt_mono (pt_eq hbody ?_) (by simp) ?_
    · rw [wbits_payload]; simp [payBits, encL, Atom.ev]
    · simp only [argsLmax, Atom.lmax, List.map, List.foldr]
      unfold Bp at hBB hBQ ⊢
      omega
  have htop : PT payBitsP [(a : ℤ), (Q : ℤ), (B : ℤ)] (fun _ => True)
      (encL (wbits (width a) [payload (width a) a Q B]))
      (1 + (1 + (1 + (1 + (4 + (12 * width a + 8 + (42000 * (a + 1) + (12 * width a + 8 +
        (12 * width a + 8 + (12 * width a + 8 + (12 * width a + 8 + (42000 * (a + 1) +
        (12 * width a + 8 + (12 * width a + 8 + 42000 * (a + 1))))))))))))))) (Bp a Q B) := by
    unfold payBitsP
    exact pt_bind .mul (.var 0) (.lit 1000) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((1000 * a : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring)
      (pt_bind .add (.var 3) (.lit 604) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((width a : ℕ) : ℤ)) (by simp [Atom.ev, Op.app, width_eq])
        (pt_bind .mul (.var 0) (.lit 5) (by simp [Atom.WS]) (by simp [Atom.WS])
          (x := ((5 * a : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring)
          (pt_bind .add (.var 1) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
            (x := ((Q + 1 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) hinner
            (fun Z _ hB _ _ _ _ => bp_natAbs hB (by omega)))
          (fun Z _ hB _ _ _ _ => bp_natAbs hB (by omega)))
        (fun Z _ hB _ _ _ _ => bp_natAbs hB (by rw [width_eq]; omega)))
      (fun Z _ hB _ _ _ _ => bp_natAbs hB (by omega))
  exact pt_mono htop (by rw [width_eq]; omega) le_rfl

/-! ## Zeroed TwinLX encoding -/

/-- Decidable check for `Atom.WS k`. -/
def atomWSB (k : ℕ) : Atom → Bool
  | .lit _ => true
  | .var i => decide (i < k)

theorem atomWS_of_bool {k : ℕ} {a : Atom} (h : atomWSB k a = true) : a.WS k := by
  cases a with
  | lit _ => trivial
  | var i => simpa [atomWSB, Atom.WS] using h

theorem allWS_of_bool {k : ℕ} {as : List Atom} (h : as.all (atomWSB k) = true) : ∀ a ∈ as, a.WS k :=
  fun a ha => atomWS_of_bool (List.all_eq_true.1 h a ha)

/-- Decidable check for `Atom.lmax ≤ n`. -/
def atomLmaxB (n : ℕ) : Atom → Bool
  | .lit k => decide (k.natAbs ≤ n)
  | .var _ => true

theorem argsLmax_of_bool {n : ℕ} {as : List Atom} (h : as.all (atomLmaxB n) = true) : argsLmax as ≤ n := by
  refine argsLmax_le n as fun a ha => ?_
  have := List.all_eq_true.1 h a ha
  cases a with
  | lit k => simpa [atomLmaxB, Atom.lmax] using this
  | var _ => simp [Atom.lmax]

theorem argsLmax_payEnc1 : argsLmax payEnc1 ≤ 40 := argsLmax_of_bool (by decide)
theorem argsLmax_payEnc2 : argsLmax payEnc2 ≤ 40 := argsLmax_of_bool (by decide)
theorem argsLmax_payEnc3 : argsLmax payEnc3 ≤ 40 := argsLmax_of_bool (by decide)

/-- Environment after the three binds of `payEncP`. -/
abbrev encEnv (a Q B : ℕ) : List ℤ :=
  [(a : ℤ), (Q : ℤ), (B : ℤ)] ++ [((5 * a : ℕ) : ℤ)] ++ [((1000 * a : ℕ) : ℤ)] ++
    [((1000 * a + 603 : ℕ) : ℤ)]

theorem payEnc1_out (a Q B : ℕ) :
    payEnc1.map (Atom.ev (encEnv a Q B)) =
      TwinLX.encWE (RowsTwin.zeroCst (remE a B (.var 2))) := by
  simp [payEnc1, encEnv, Atom.ev, TwinLX.encWE, TwinLX.opd, RowsTwin.zeroCst, remE, WExp.divE, WExp.size]

theorem payEnc2_out (a Q B : ℕ) :
    payEnc2.map (Atom.ev (encEnv a Q B)) =
      TwinLX.encWE (.cst 0) ++
        TwinLX.encWE (RowsTwin.zeroCst (remE a (Q + 1) (sat (width a) (.sub (.var 1) (.var 0))))) := by
  have hW1 : width a - 1 = 1000 * a + 603 := by rw [width_eq]; omega
  simp [payEnc2, encEnv, Atom.ev, TwinLX.encWE, TwinLX.opd, RowsTwin.zeroCst, remE, sat,
    WExp.divE, WExp.geZ, WExp.size, hW1]

theorem payEnc3_out (a Q B : ℕ) :
    payEnc3.map (Atom.ev (encEnv a Q B)) =
      TwinLX.encWE (.cst 0) ++
        TwinLX.encWE (RowsTwin.zeroCst (remE a (Q + 1) (.var 0))) ++
        [4, -11, -1, 0, 2, -13, -1, 0, 4, -36, -1, 0, 2, -38, -1, 0, 6, -1, 0, 0] := by
  simp [payEnc3, encEnv, Atom.ev, TwinLX.encWE, TwinLX.opd, RowsTwin.zeroCst, remE, WExp.divE, WExp.size]

theorem payEnc_out (a Q B : ℕ) :
    payEnc1.map (Atom.ev (encEnv a Q B)) ++
      (payEnc2.map (Atom.ev (encEnv a Q B)) ++ payEnc3.map (Atom.ev (encEnv a Q B))) =
      TwinLX.encLEs (([payload (width a) a Q B].map RowsTwin.zeroCst).map Refined.LX.LE.e) := by
  rw [payEnc1_out, payEnc2_out, payEnc3_out]
  have hs0 : (RowsTwin.zeroCst (remE a (Q + 1) (.var 0))).size = 10 := by
    simp [RowsTwin.zeroCst, remE, WExp.divE, WExp.size]
  have hs1 : (RowsTwin.zeroCst (remE a (Q + 1) (sat (width a) (.sub (.var 1) (.var 0))))).size = 22 := by
    simp [RowsTwin.zeroCst, remE, sat, WExp.divE, WExp.geZ, WExp.size]
  simp only [List.map_cons, List.map_nil, TwinLX.encLEs, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, TwinLX.encLE, payload, RowsTwin.zeroCst, TwinLX.encWE, TwinLX.opd,
    WExp.size, hs0, hs1]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  exact rfl

theorem lenE_pay (a Q B : ℕ) :
    (TwinLX.encLEs (([payload (width a) a Q B].map RowsTwin.zeroCst).map Refined.LX.LE.e)).length = 196 := by
  rw [← payEnc_out a Q B, List.length_append, List.length_append, List.length_map, List.length_map,
    List.length_map]
  rfl

theorem payEnc_pt (a Q B : ℕ) :
    PT payEncP [(a : ℤ), (Q : ℤ), (B : ℤ)] (fun _ => True)
      (TwinLX.encLEs (([payload (width a) a Q B].map RowsTwin.zeroCst).map Refined.LX.LE.e))
      395 (Bp a Q B) := by
  have h1 := pt_outs (L := encEnv a Q B) (Q := fun _ => True) payEnc1 (allWS_of_bool (k := 6) (by decide))
  have h2 := pt_outs (L := encEnv a Q B) (Q := fun _ => True) payEnc2 (allWS_of_bool (k := 6) (by decide))
  have h3 := pt_outs (L := encEnv a Q B) (Q := fun _ => True) payEnc3 (allWS_of_bool (k := 6) (by decide))
  have hseq := pt_seq stableM_true h1 (pt_seq stableM_true h2 h3)
  have hinner : PT (.seq (outs payEnc1) (.seq (outs payEnc2) (outs payEnc3)))
      (encEnv a Q B) (fun _ => True)
      (TwinLX.encLEs (([payload (width a) a Q B].map RowsTwin.zeroCst).map Refined.LX.LE.e))
      392 (Bp a Q B) := by
    refine pt_mono (pt_eq hseq (payEnc_out a Q B)) ?_ ?_
    · decide
    · have := argsLmax_payEnc1; have := argsLmax_payEnc2; have := argsLmax_payEnc3
      unfold Bp; omega
  unfold payEncP
  have htop :=
    pt_bind .mul (.var 0) (.lit 5) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((5 * a : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring)
      (pt_bind .mul (.var 0) (.lit 1000) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((1000 * a : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring)
        (pt_bind .add (.var 4) (.lit 603) (by simp [Atom.WS]) (by simp [Atom.WS])
          (x := ((1000 * a + 603 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) hinner
          (fun Z _ hB _ _ _ _ => bp_natAbs hB (by omega)))
        (fun Z _ hB _ _ _ _ => bp_natAbs hB (by omega)))
      (fun Z _ hB _ _ _ _ => bp_natAbs hB (by omega))
  exact pt_mono htop (by omega) le_rfl

/-! ## `payCode_twin` and `payOut_twin` -/

/-- Environment after the two binds of `payCodeP` / `payOutP`. -/
abbrev pE (a Q B W : ℕ) : List ℤ :=
  [(a : ℤ), (Q : ℤ), (B : ℤ)] ++ [((1000 * a : ℕ) : ℤ)] ++ [(W : ℤ)]

theorem payCode_twin_of (hwp : wcirc_patch_stmt) (hwc : type_of% @GateTwin.wcircLets_twin)
    (hpl : patchL_twin_stmt) :
    ∃ (T : LProg) (c : ℕ), ∀ (a Q B : ℕ),
      IsTwin T 3 (fun xs _ => xs = [(a : ℤ), (Q : ℤ), (B : ℤ)])
        (fun _ _ => TwinRC.encGtL (RecordTerminalPayload.code a Q B))
        (fun _ => c * (a + 1) ^ 2) (fun _ => (Q + B + a + 2).size + c) := by
  obtain ⟨TWC, C1, hWC⟩ := hwc
  obtain ⟨TP, C2, hP⟩ := hpl
  set A := C1 * 200 * 1000000 with hA
  refine ⟨payCodeP TWC TP, 40 + 395 + 7 * 196 + 8 * A + 8 * 220000 + C2 * A + C2 + 40 + C1 + C2,
    fun a Q B => ?_⟩
  set W := width a with hWd
  set es := [payload W a Q B] with hes
  set es0 := es.map RowsTwin.zeroCst with hes0
  set E := TwinLX.encLEs (es0.map Refined.LX.LE.e) with hE0
  set gs := wcirc W 3 (letsProg 3 es0) with hgs
  set G := TwinRC.encGtL gs with hG
  set bs := wbits W es with hbs
  set Bt := Bp a Q B + C1 + C2 with hBt
  have hok : LetsOK es 3 := ok_payload a Q B
  have hok0 : LetsOK es0 3 := letsOK_zeroCst hok
  have hW1 : 1 ≤ W := width_pos a
  have hGl : G.length = gs.length * 3 := encGtL_length gs
  have hBp12 : 12 ≤ Bp a Q B := by unfold Bp; omega
  -- step 5: patch
  have h5 : ∀ aE aG aB : ℕ, PT (TP.call 4 15 [.var 10, .var 14, .var 13, .var 11])
      (eMat (eMat (eMat (pE a Q B W) E.length aE) G.length aG) (encL bs).length aB ++ [(gs.length : ℤ)])
      (fun mm => ((True ∧ HeapAt mm aE E) ∧ HeapAt mm aG G) ∧ HeapAt mm aB (encL bs))
      (TwinRC.encGtL (RecordTerminalPayload.code a Q B)) (C2 * (gs.length + 1)) Bt := fun aE aG aB => by
    refine pt_mono (pt_call
      (L := eMat (eMat (eMat (pE a Q B W) E.length aE) G.length aG) (encL bs).length aB ++ [(gs.length : ℤ)])
      (Q := fun mm => ((True ∧ HeapAt mm aE E) ∧ HeapAt mm aG G) ∧ HeapAt mm aB (encL bs))
      (hP gs bs aG aB) [.var 10, .var 14, .var 13, .var 11] rfl (by simp [Atom.WS])
      (fun mm hq => ⟨by simp [argVals, Atom.ev, encL], hq.1.2, hq.2⟩)
      (fun _ _ => by rw [RecordTerminalPayload.code, hwp W 3 es])) le_rfl ?_
    simp [argsLmax, Atom.lmax, hBt]
  -- step 4: `|G| / 3`
  have h4 : ∀ aE aG aB : ℕ,
      PT (.bind .div (.var 8) (.lit 3) (TP.call 4 15 [.var 10, .var 14, .var 13, .var 11]))
      (eMat (eMat (eMat (pE a Q B W) E.length aE) G.length aG) (encL bs).length aB)
      (fun mm => ((True ∧ HeapAt mm aE E) ∧ HeapAt mm aG G) ∧ HeapAt mm aB (encL bs))
      (TwinRC.encGtL (RecordTerminalPayload.code a Q B)) (1 + C2 * (gs.length + 1)) Bt := fun aE aG aB =>
    pt_bind .div (.var 8) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := (gs.length : ℤ))
      (by simp [Atom.ev, Op.app, hGl]) (h5 aE aG aB)
      (fun Z mm _ _ hM hq _ => by
        have h1 := hq.1.2.1
        have h2 := hM.2.2.2
        simp only [Int.natAbs_natCast]; omega)
  -- step 3: patch bits to heap
  have h3 : ∀ aE aG : ℕ,
      PT (matP 11 (shiftP (payBitsP.call 3 11 [.var 0, .var 1, .var 2]) 11 1)
        (.bind .div (.var 8) (.lit 3) (TP.call 4 15 [.var 10, .var 14, .var 13, .var 11])))
      (eMat (eMat (pE a Q B W) E.length aE) G.length aG)
      (fun mm => (True ∧ HeapAt mm aE E) ∧ HeapAt mm aG G)
      (TwinRC.encGtL (RecordTerminalPayload.code a Q B))
      (220000 * (a + 1) + 7 * (encL bs).length + (1 + C2 * (gs.length + 1)) + 10) Bt := fun aE aG => by
    refine pt_mono (pt_mat (L := eMat (eMat (pE a Q B W) E.length aE) G.length aG)
      (hmono_and (hmono_and hmono_true (hmono_heapAt _ _)) (hmono_heapAt _ _))
      (pt_callP (L := eMat (eMat (pE a Q B W) E.length aE) G.length aG) (payBits_pt a Q B)
        [.var 0, .var 1, .var 2] rfl (by simp [Atom.WS]) (by simp [argVals, Atom.ev])
        (fun _ _ => trivial))
      (fun aB => h4 aE aG aB)) le_rfl ?_
    simp [argsLmax, Atom.lmax, hBt]; omega
  -- step 2: zeroed circuit to heap
  have h2 : ∀ aE : ℕ,
      PT (matP 8 (shiftP (TWC.call 4 8 [.var 4, .lit 3, .var 7, .var 5]) 8 1)
        (matP 11 (shiftP (payBitsP.call 3 11 [.var 0, .var 1, .var 2]) 11 1)
          (.bind .div (.var 8) (.lit 3) (TP.call 4 15 [.var 10, .var 14, .var 13, .var 11]))))
      (eMat (pE a Q B W) E.length aE)
      (fun mm => True ∧ HeapAt mm aE E)
      (TwinRC.encGtL (RecordTerminalPayload.code a Q B))
      (C1 * (3 + E.length + 1) * (W + 1) ^ 2 + 7 * G.length +
        (220000 * (a + 1) + 7 * (encL bs).length + (1 + C2 * (gs.length + 1)) + 10) + 10) Bt := fun aE => by
    refine pt_mono (pt_mat (L := eMat (pE a Q B W) E.length aE)
      (hmono_and hmono_true (hmono_heapAt _ _))
      (pt_call (L := eMat (pE a Q B W) E.length aE) (Q := fun mm => True ∧ HeapAt mm aE E)
        (hWC W 3 es0 aE) [.var 4, .lit 3, .var 7, .var 5] rfl (by simp [Atom.WS])
        (fun mm hq => ⟨by simp [argVals, Atom.ev, hE0], hq.2, hok0, hW1⟩) (fun _ _ => rfl))
      (fun aG => h3 aE aG)) le_rfl ?_
    simp [argsLmax, Atom.lmax, hBt]; omega
  -- step 1: encoding to heap
  have h1 :
      PT (matP 5 (shiftP (payEncP.call 3 5 [.var 0, .var 1, .var 2]) 5 1)
        (matP 8 (shiftP (TWC.call 4 8 [.var 4, .lit 3, .var 7, .var 5]) 8 1)
          (matP 11 (shiftP (payBitsP.call 3 11 [.var 0, .var 1, .var 2]) 11 1)
            (.bind .div (.var 8) (.lit 3) (TP.call 4 15 [.var 10, .var 14, .var 13, .var 11])))))
      (pE a Q B W) (fun _ => True)
      (TwinRC.encGtL (RecordTerminalPayload.code a Q B))
      (395 + 7 * E.length + (C1 * (3 + E.length + 1) * (W + 1) ^ 2 + 7 * G.length +
        (220000 * (a + 1) + 7 * (encL bs).length + (1 + C2 * (gs.length + 1)) + 10) + 10) + 10) Bt := by
    refine pt_mono (pt_mat (L := pE a Q B W) hmono_true
      (pt_callP (L := pE a Q B W) (payEnc_pt a Q B) [.var 0, .var 1, .var 2] rfl
        (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun _ _ => trivial))
      h2) le_rfl ?_
    simp [argsLmax, Atom.lmax, hBt]; omega
  -- step 0: width binds
  have h0 : PT (payCodeP TWC TP) [(a : ℤ), (Q : ℤ), (B : ℤ)] (fun _ => True)
      (TwinRC.encGtL (RecordTerminalPayload.code a Q B))
      (1 + (1 + (395 + 7 * E.length + (C1 * (3 + E.length + 1) * (W + 1) ^ 2 + 7 * G.length +
        (220000 * (a + 1) + 7 * (encL bs).length + (1 + C2 * (gs.length + 1)) + 10) + 10) + 10))) Bt := by
    unfold payCodeP
    exact pt_bind .mul (.var 0) (.lit 1000) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((1000 * a : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring)
      (pt_bind .add (.var 3) (.lit 604) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := (W : ℤ)) (by simp [Atom.ev, Op.app, hWd, width_eq]) h1
        (fun Z _ hBZ _ _ _ _ => bp_natAbs (a := a) (Q := Q) (B := B) (by omega)
          (by rw [hWd, width_eq]; omega)))
      (fun Z _ hBZ _ _ _ _ => bp_natAbs (a := a) (Q := Q) (B := B) (by omega) (by omega))
  -- bounds
  have hEn : E.length = 196 := lenE_pay a Q B
  have hGw : G.length ≤ C1 * (3 + E.length + 1) * (W + 1) ^ 2 :=
    out_le_work (hWC W 3 es0 0) (xs := [(W : ℤ), ((3 : ℕ) : ℤ), ((0 : ℕ) : ℤ), (E.length : ℤ)])
      (m := ⟨[], E⟩) rfl ⟨rfl, heapAt_self E, hok0, hW1⟩
  have hBw : (encL bs).length ≤ 220000 * (a + 1) :=
    out_le_work (payBits_pt a Q B) (m := ⟨[], []⟩) rfl ⟨rfl, trivial⟩
  have hX := width_sq a
  have hA1 : a + 1 ≤ (a + 1) ^ 2 := by nlinarith
  have hX1 : 1 ≤ (a + 1) ^ 2 := by nlinarith
  rw [hEn] at hGw h0
  have hCW : C1 * (3 + 196 + 1) * (W + 1) ^ 2 ≤ A * (a + 1) ^ 2 := by
    rw [hA, show 3 + 196 + 1 = 200 by omega, Nat.mul_assoc (C1 * 200) 1000000]
    exact Nat.mul_le_mul_left _ hX
  have hgs' : gs.length ≤ A * (a + 1) ^ 2 := by omega
  have hP2 : C2 * (gs.length + 1) ≤ C2 * A * (a + 1) ^ 2 + C2 * (a + 1) ^ 2 := by
    calc C2 * (gs.length + 1) ≤ C2 * (A * (a + 1) ^ 2 + (a + 1) ^ 2) := Nat.mul_le_mul_left _ (by omega)
      _ = C2 * A * (a + 1) ^ 2 + C2 * (a + 1) ^ 2 := by ring
  refine pt_true (pt_mono h0 ?_ ?_)
  · nlinarith
  · rw [hBt, Bp]; omega

theorem payOut_lpo_eq (hwz : wout_zeroCst_stmt)
    (hpm : type_of% @GateTwin.lletsProg_map_e) (hrm : type_of% @GateTwin.lletsReg_map_e)
    (hwm : type_of% @GateTwin.lwout_map_w) (W n : ℕ) (es : List WExp) (u : ℕ) :
    ((List.range W).map fun t => (u, t)).map
        (TwinLX.lpo W n ((es.map RowsTwin.zeroCst).map Refined.LX.LE.e)) =
      wout W n (letsProg n es) (letsReg n es u) := by
  rw [List.map_map]
  conv_rhs => rw [← map_range_getD (wout W n (letsProg n es) (letsReg n es u)), wout_len]
  refine List.map_congr_left (fun t _ => ?_)
  simp only [Function.comp, TwinLX.lpo]
  rw [hpm, hrm, hwm, hwz]

theorem payOut_twin_of (hwz : wout_zeroCst_stmt) (hlo : TwinLX.lprogOut_twin_statement)
    (hpm : type_of% @GateTwin.lletsProg_map_e) (hrm : type_of% @GateTwin.lletsReg_map_e)
    (hom : type_of% @GateTwin.lletsOK_map_e) (hwm : type_of% @GateTwin.lwout_map_w) :
    ∃ (T : LProg) (c : ℕ), ∀ (a Q B : ℕ),
      IsTwin T 3 (fun xs _ => xs = [(a : ℤ), (Q : ℤ), (B : ℤ)])
        (fun _ _ => encL (RecordTerminalPayload.out a Q B))
        (fun _ => c * (a + 1) ^ 3) (fun _ => (Q + B + a + 2).size + c) := by
  obtain ⟨TLO, C3, hLO⟩ := hlo
  set A := C3 * 1200 * 1000000 with hA
  refine ⟨payOutP TLO, 40 + 395 + 7 * 196 + 20010 + A + 45 + C3, fun a Q B => ?_⟩
  set W := width a with hWd
  set es := [payload W a Q B] with hes
  set es0 := es.map RowsTwin.zeroCst with hes0
  set xs0 := es0.map Refined.LX.LE.e with hxs0
  set E := TwinLX.encLEs xs0 with hE0
  set o := (List.range W).map fun t => (3, t) with ho
  set O := TwinRC.encPr o with hO
  set Bt := Bp a Q B + C3 + 3 with hBt
  have hok : LetsOK es 3 := ok_payload a Q B
  have hok0 : LetsOK es0 3 := letsOK_zeroCst hok
  have hW1 : 1 ≤ W := width_pos a
  have hBp12 : 12 ≤ Bp a Q B := by unfold Bp; omega
  have hol : o.length = W := by simp [ho]
  have hOl : O.length = 2 * W := by
    rw [hO, ← hol]
    induction o with
    | nil => rfl
    | cons q o ih => simp only [TwinRC.encPr, List.flatMap_cons, List.length_append] at ih ⊢; simp at ih ⊢; omega
  have hval : encL (o.map (TwinLX.lpo W 3 xs0)) = encL (RecordTerminalPayload.out a Q B) :=
    congrArg encL (payOut_lpo_eq hwz hpm hrm hwm W 3 es 3)
  -- step 2: output wires
  have h2 : ∀ aE aO : ℕ, PT (TLO.call 6 11 [.var 4, .lit 3, .var 7, .var 5, .var 10, .var 4])
      (eMat (eMat (pE a Q B W) E.length aE) O.length aO)
      (fun mm => (True ∧ HeapAt mm aE E) ∧ HeapAt mm aO O)
      (encL (RecordTerminalPayload.out a Q B))
      (C3 * (3 + E.length + o.length + 1) * (W + 1) ^ 2) Bt := fun aE aO => by
    refine pt_mono (pt_call (L := eMat (eMat (pE a Q B W) E.length aE) O.length aO)
      (Q := fun mm => (True ∧ HeapAt mm aE E) ∧ HeapAt mm aO O)
      (hLO W 3 xs0 o aE aO) [.var 4, .lit 3, .var 7, .var 5, .var 10, .var 4] rfl
      (by simp [Atom.WS])
      (fun mm hq => ⟨by simp [argVals, Atom.ev, hol, hE0], hq.1.2, hq.2, (hom es0 3).2 hok0, hW1,
        fun q hq' => by
          rw [ho, List.mem_map] at hq'
          obtain ⟨t, ht, rfl⟩ := hq'
          exact ⟨by simp [hxs0, hes0, hes], by simpa using ht⟩⟩)
      (fun _ _ => hval)) le_rfl ?_
    simp [argsLmax, Atom.lmax, hBt]; omega
  -- step 1: pairs to heap
  have h1 : ∀ aE : ℕ, PT (matP 8 (shiftP (toP.call 2 8 [.var 4, .lit 3]) 8 1)
      (TLO.call 6 11 [.var 4, .lit 3, .var 7, .var 5, .var 10, .var 4]))
      (eMat (pE a Q B W) E.length aE)
      (fun mm => True ∧ HeapAt mm aE E)
      (encL (RecordTerminalPayload.out a Q B))
      (6 * W + 2 + 7 * O.length + C3 * (3 + E.length + o.length + 1) * (W + 1) ^ 2 + 10) Bt := fun aE => by
    refine pt_mono (pt_mat (L := eMat (pE a Q B W) E.length aE)
      (hmono_and hmono_true (hmono_heapAt _ _))
      (pt_callP (L := eMat (pE a Q B W) E.length aE)
        (to_pt (hmono_and hmono_true (hmono_heapAt aE E)).stableM W 3) [.var 4, .lit 3] rfl
        (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun _ h => h))
      (fun aO => h2 aE aO)) le_rfl ?_
    simp [argsLmax, Atom.lmax, hBt]
  -- step 0
  have h0 : PT (payOutP TLO) [(a : ℤ), (Q : ℤ), (B : ℤ)] (fun _ => True)
      (encL (RecordTerminalPayload.out a Q B))
      (1 + (1 + (395 + 7 * E.length +
        (6 * W + 2 + 7 * O.length + C3 * (3 + E.length + o.length + 1) * (W + 1) ^ 2 + 10) + 10))) Bt := by
    have hm : PT (matP 5 (shiftP (payEncP.call 3 5 [.var 0, .var 1, .var 2]) 5 1)
        (matP 8 (shiftP (toP.call 2 8 [.var 4, .lit 3]) 8 1)
          (TLO.call 6 11 [.var 4, .lit 3, .var 7, .var 5, .var 10, .var 4])))
        (pE a Q B W) (fun _ => True) (encL (RecordTerminalPayload.out a Q B))
        (395 + 7 * E.length + (6 * W + 2 + 7 * O.length +
          C3 * (3 + E.length + o.length + 1) * (W + 1) ^ 2 + 10) + 10) Bt := by
      refine pt_mono (pt_mat (L := pE a Q B W) hmono_true
        (pt_callP (L := pE a Q B W) (payEnc_pt a Q B) [.var 0, .var 1, .var 2] rfl
          (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun _ _ => trivial))
        h1) le_rfl ?_
      simp [argsLmax, Atom.lmax, hBt]; omega
    unfold payOutP
    exact pt_bind .mul (.var 0) (.lit 1000) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((1000 * a : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring)
      (pt_bind .add (.var 3) (.lit 604) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := (W : ℤ)) (by simp [Atom.ev, Op.app, hWd, width_eq]) hm
        (fun Z _ hBZ _ _ _ _ => bp_natAbs (a := a) (Q := Q) (B := B) (by omega)
          (by rw [hWd, width_eq]; omega)))
      (fun Z _ hBZ _ _ _ _ => bp_natAbs (a := a) (Q := Q) (B := B) (by omega) (by omega))
  -- bounds
  have hEn : E.length = 196 := lenE_pay a Q B
  rw [hEn, hOl, hol] at h0
  have hX := width_sq a
  have hA1 : 1 ≤ a + 1 := by omega
  have hY : (a + 1) ^ 2 ≤ (a + 1) ^ 3 := Nat.pow_le_pow_right hA1 (by norm_num)
  have hY1 : 1 ≤ (a + 1) ^ 3 := Nat.one_le_pow _ _ hA1
  have hAY : a + 1 ≤ (a + 1) ^ 3 := by nlinarith
  have hWD : W ≤ 1000 * (a + 1) := by rw [hWd, width_eq]; omega
  have hLO' : C3 * (3 + 196 + W + 1) * (W + 1) ^ 2 ≤ A * (a + 1) ^ 3 := by
    have k1 : 3 + 196 + W + 1 ≤ 1200 * (a + 1) := by omega
    calc C3 * (3 + 196 + W + 1) * (W + 1) ^ 2
        ≤ C3 * (1200 * (a + 1)) * (1000000 * (a + 1) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ k1) hX
      _ = A * (a + 1) ^ 3 := by rw [hA]; ring
  refine pt_true (pt_mono h0 ?_ ?_)
  · nlinarith
  · rw [hBt, Bp]; omega

end W5bq

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
