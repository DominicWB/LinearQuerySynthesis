import LinearQuerySynthesis.Consistency.TerminalRows.W5r.FrontG
set_option autoImplicit false

/-! Supporting definitions and lemmas (`matP_ws`, `gBody_ws`, `front_PT`, `front_twin_strong`, `front_twin'`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FrontW5r

open IBC IBC.LP SLC TwinRC RecordTerminalFront RecordTerminalJobs

theorem matP_ws {d : ℕ} {T body : LProg} (hT : T.WS d) (hb : body.WS (d + 3)) :
    (matP d (shiftP T d 1) body).WS d := by
  have h1 : (shiftP T d 1).WS (d + 1) := ws_shiftP hT
  simp only [matP, copyBody, LProg.WS, Atom.WS]
  refine ⟨⟨h1, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega, by omega, hb⟩

theorem gBody_ws {TK : LProg} (hTK : TK.WS 5) : (gBody TK).WS 36 :=
  chain_ws 36 gSS5 _ (by simp [gSS5, cWS, Stp.WS, Atom.WS])
    (matP_ws (callWS (rsz_twin 0 0 0 0 0 0 (fun _ => []) (by simp) (by simp)).ws rfl (by simp [Atom.WS, gSS5]))
      (callWS hTK rfl (by simp [Atom.WS, gSS5])))

theorem front_PT {TF TP TK : LProg} {CF CP CK : ℕ}
    (hF : ∀ d Q E w : ℕ, IsTwin TF 4 (fun xs _ => xs = [(d : ℤ), (Q : ℤ), (E : ℤ), (w : ℤ)])
      (fun _ _ => encGtL (WiredTerminalFloor.code d Q E w)) (fun _ => CF * (d + w + 1) ^ 4)
      (fun _ => CF * (d + E + 1)))
    (hP : ∀ M prec b : ℕ, IsTwin TP 3 (fun xs _ => xs = [(M : ℤ), (prec : ℤ), (b : ℤ)])
      (fun _ _ => encGtL (WiredTerminalPhase.code M prec b))
      (fun _ => CP * (M + prec + b + 1) ^ 6) (fun _ => CP * (M + prec + b + 1)))
    (hK : ∀ (b top : ℕ) (pins : List ℕ) (gs : List Gt) (aP aG : ℕ), (∀ g ∈ gs, g.Reads top) →
      IsTwin TK 5 (fun xs m => xs = [(b : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
          HeapAt m aP (encL pins) ∧ HeapAt m aG (encGtL gs))
        (fun _ _ => encGtL (WiredProduct.link b pins gs))
        (fun _ => CK * (pins.length + gs.length + 1)) (fun _ => (b + top).size + CK))
    (d Q E M prec b wf base w a BF : ℕ) (ps : ℕ → List ℕ) (hps : ∀ i < 2 * d, (ps i).length = w)
    (hB1 : CF * (d + E + 1) ≤ BF) (hB2 : CP * (M + prec + b + 1) ≤ BF)
    (hB3 : (base + (2 * d * wf + (WiredTerminalFloor.code d Q E wf).length + 1) +
      d * (2 * WiredTerminalPhase.width M prec b + (WiredTerminalPhase.code M prec b).length + 1) +
      (2 * WiredTerminalPhase.width M prec b + (WiredTerminalPhase.code M prec b).length) +
      3 * (WiredTerminalFloor.code d Q E wf).length + 3 * (WiredTerminalPhase.code M prec b).length +
      2 * d * wf + 2 * d + 3 * b + 20 + 2 * M + (prec + 3) * (b + 1) +
      2 * WiredTerminalPhase.width M prec b).size + CK + 2 ≤ BF) :
    ∃ W, PT (frontGP TF TP TK) 10 (fArgs ⟨d, Q, E, M, prec, b, wf⟩ base ++ [(w : ℤ), (a : ℤ)])
        (fun m => HeapAt m a (encWords (2 * d) ps))
        (encGtL (Params.gates ⟨d, Q, E, M, prec, b, wf⟩ base ps)) W BF ∧
      W ≤ 300 + CF * (d + wf + 1) ^ 4 + 7 * (3 * (WiredTerminalFloor.code d Q E wf).length) +
        (2 + 2 * d * (2 + wf * 14 + 2)) + 7 * (2 * d * wf) +
        CK * (2 * d * wf + (WiredTerminalFloor.code d Q E wf).length + 1) + CP * (M + prec + b + 1) ^ 6 +
        7 * (3 * (WiredTerminalPhase.code M prec b).length) +
        d * (25 + 42 * WiredTerminalPhase.width M prec b + CK * (2 * WiredTerminalPhase.width M prec b +
          (WiredTerminalPhase.code M prec b).length + 1)) := by
  set pw := WiredTerminalPhase.width M prec b with hpw
  set fcode := WiredTerminalFloor.code d Q E wf with hfcode
  set pcode := WiredTerminalPhase.code M prec b with hpcode
  set fl := fcode.length with hfl
  set pl := pcode.length with hpl
  set fsize := 2 * d * wf + fl + 1 with hfsize
  set mid := base + fsize with hmid
  set NA := 2 * pw + pl with hNA
  set psize := NA + 1 with hpsize
  set pins1 := (List.range (2 * d)).flatMap fun i => WiredScreen.resize (ps (0 + i)) wf with hpins1
  set BIG := base + fsize + d * psize + NA + 3 * fl + 3 * pl + 2 * d * wf + 2 * d + 3 * b + 20 + 2 * M +
    (prec + 3) * (b + 1) + 2 * pw with hBIG
  have hpwz : (pw : ℤ) = 2 * (M : ℤ) + ((prec : ℤ) + 3) * ((b : ℤ) + 1) + 10 := by
    simp only [hpw, WiredTerminalPhase.width]; push_cast; ring
  have hpwn : pw = 2 * M + (prec + 3) * (b + 1) + 10 := rfl
  have hbigN : ∀ (v : ℕ) (Z : ℕ), v ≤ BIG → BF ≤ Z → ((v : ℤ)).natAbs < 2 ^ Z :=
    fun v Z hv hZ => natAbs_lt_of_size (by positivity) (by exact_mod_cast hv) (by omega)
  have hP0 : HMP (fun m => HeapAt m a (encWords (2 * d) ps)) := hmp_heapAt _ _
  have hfL : ((encGtL fcode).length : ℤ) / 3 = (fl : ℤ) := by rw [encGtL_length]; push_cast; omega
  have hpL : ((encGtL pcode).length : ℤ) / 3 = (pl : ℤ) := by rw [encGtL_length]; push_cast; omega
  have hp1L : pins1.length = 2 * d * wf := by rw [hpins1, rsz_len]
  set X10 : List ℤ := [(d : ℤ), (Q : ℤ), (E : ℤ), (M : ℤ), (prec : ℤ), (b : ℤ), (wf : ℤ), (base : ℤ)] ++
    [(w : ℤ), (a : ℤ)] with hX10
  have hBF2 : 2 ≤ BF := by omega
  have hbigK : ∀ v, v ≤ BIG → v.size + CK ≤ BF := fun v hv => by have := size_mono hv; omega
  -- the loop body at depth 35
  have hbody : ∀ h1 a1 h2 a2 h3 a3 k : ℕ, k < d →
      PT (gBody TK) (35 + 1)
        (X10 ++ [2 * (d : ℤ)] ++ [((encGtL fcode).length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++
          [((encL pins1).length : ℤ), (h2 : ℤ), (a2 : ℤ)] ++ [((encGtL fcode).length : ℤ) / 3] ++
          [2 * (M : ℤ), (prec : ℤ) + 3, (b : ℤ) + 1, ((prec : ℤ) + 3) * ((b : ℤ) + 1),
            2 * (M : ℤ) + ((prec : ℤ) + 3) * ((b : ℤ) + 1), (pw : ℤ), ((2 * d * wf : ℕ) : ℤ),
            ((2 * d * wf + fl : ℕ) : ℤ), (fsize : ℤ), (mid : ℤ)] ++
          [((encGtL pcode).length : ℤ), (h3 : ℤ), (a3 : ℤ)] ++ [(pl : ℤ), ((2 * pw : ℕ) : ℤ), (NA : ℤ), (psize : ℤ)] ++
          [(k : ℤ)])
        (fun m => (((HeapAt m a (encWords (2 * d) ps) ∧ HeapAt m a1 (encGtL fcode)) ∧ HeapAt m a2 (encL pins1)) ∧
          HeapAt m a3 (encGtL pcode)))
        (encGtL (WiredProduct.link (mid + k * psize)
          ((List.range 2).flatMap fun j => WiredScreen.resize (ps (2 * k + j)) pw) pcode))
        (3 + ((2 + 2 * (2 + pw * 14 + 2)) + 7 * (2 * pw) + CK * (2 * pw + pl + 1) + 10)) BF := by
    intro h1 a1 h2 a2 h3 a3 k hk
    set pinsk := (List.range 2).flatMap fun j => WiredScreen.resize (ps (2 * k + j)) pw with hpinsk
    have hpkL : pinsk.length = 2 * pw := by rw [hpinsk, rsz_len]
    set X39 : List ℤ := X10 ++ [2 * (d : ℤ)] ++ [((encGtL fcode).length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++
          [((encL pins1).length : ℤ), (h2 : ℤ), (a2 : ℤ)] ++ [((encGtL fcode).length : ℤ) / 3] ++
          [2 * (M : ℤ), (prec : ℤ) + 3, (b : ℤ) + 1, ((prec : ℤ) + 3) * ((b : ℤ) + 1),
            2 * (M : ℤ) + ((prec : ℤ) + 3) * ((b : ℤ) + 1), (pw : ℤ), ((2 * d * wf : ℕ) : ℤ),
            ((2 * d * wf + fl : ℕ) : ℤ), (fsize : ℤ), (mid : ℤ)] ++
          [((encGtL pcode).length : ℤ), (h3 : ℤ), (a3 : ℤ)] ++ [(pl : ℤ), ((2 * pw : ℕ) : ℤ), (NA : ℤ), (psize : ℤ)] ++
          [(k : ℤ)] ++ [(k : ℤ) * (psize : ℤ), (mid : ℤ) + (k : ℤ) * (psize : ℤ), 2 * (k : ℤ)] with hX39
    have hrsz := PT.call (k := 39) (X := X39)
      (P := fun m => (((HeapAt m a (encWords (2 * d) ps) ∧ HeapAt m a1 (encGtL fcode)) ∧
        HeapAt m a2 (encL pins1)) ∧ HeapAt m a3 (encGtL pcode)))
      (rsz_twin 2 pw w a (2 * k) (2 * d) ps hps (by omega)) [.lit 2, .var 23, .var 8, .var 9, .var 38] rfl
      (by simp [Atom.WS])
      (fun m hm => ⟨by simp [argVals, Atom.ev, hX39, hX10], hm.1.1.1⟩)
      (encL pinsk) (fun _ _ => rfl) (2 + 2 * (2 + pw * 14 + 2)) BF le_rfl
      (by simp [TW5.argsLmax, Atom.lmax]; exact hBF2)
    have hlink : ∀ h4 a4 : ℕ, PT (TK.call 5 42 [.var 37, .var 41, .var 39, .var 30, .var 31]) (39 + 3)
        (X39 ++ [((encL pinsk).length : ℤ), (h4 : ℤ), (a4 : ℤ)])
        (fun m => ((((HeapAt m a (encWords (2 * d) ps) ∧ HeapAt m a1 (encGtL fcode)) ∧
          HeapAt m a2 (encL pins1)) ∧ HeapAt m a3 (encGtL pcode)) ∧ HeapAt m a4 (encL pinsk)))
        (encGtL (WiredProduct.link (mid + k * psize) pinsk pcode)) (CK * (2 * pw + pl + 1)) BF := by
      intro h4 a4
      refine PT.call (hK (mid + k * psize) NA pinsk pcode a4 a3 (phase_reads M prec b))
        [.var 37, .var 41, .var 39, .var 30, .var 31] rfl (by simp [Atom.WS])
        (fun m hm => ⟨by
            simp only [argVals, Atom.ev, hX39, hX10, List.map_cons, List.map_nil, List.cons_append,
              List.nil_append, List.getD_cons_succ, List.getD_cons_zero, encL, List.length_map]
            push_cast; rfl, hm.2, hm.1.2⟩) _ (fun _ _ => rfl) _ _ (by rw [hpkL]) ?_
      have hkp : k * psize ≤ d * psize := Nat.mul_le_mul_right _ hk.le
      have := hbigK (mid + k * psize + NA) (by omega)
      simpa [TW5.argsLmax, Atom.lmax] using this
    have hlet := (PT.let (hmp_and (hmp_and (hmp_and hP0 (hmp_heapAt _ _)) (hmp_heapAt _ _)) (hmp_heapAt _ _))
      hrsz hlink).mono (fun _ h => h) rfl le_rfl (max_le le_rfl le_rfl)
    have hel : (encL pinsk).length = 2 * pw := by simp [encL, hpkL]
    refine (PT.chain (ss := gSS5) hlet (by simp [gSS5, cWS, Stp.WS, Atom.WS])
      (fun m _ => by simp [cEnv, gSS5, Stp.val, Atom.ev, Op.app, hX39, hX10]) (fun Z m _ hB _ _ => ?_)).mono
      (fun _ h => h) rfl (by simp only [cCost, gSS5, Stp.cost, hel]; omega) le_rfl
    simp only [gSS5, cOK, Stp.OK, Stp.val, Atom.ev, Op.app, hX10, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, and_true]
    have hkp : k * psize ≤ d * psize := Nat.mul_le_mul_right _ hk.le
    exact ⟨by exact_mod_cast hbigN (k * psize) Z (by omega) hB,
      by exact_mod_cast hbigN (mid + k * psize) Z (by omega) hB,
      by exact_mod_cast hbigN (2 * k) Z (by omega) hB⟩
  -- the phase part at depth 18
  have hphase : ∀ h1 a1 h2 a2 : ℕ,
      PT (chain gSS3 (matP 28 (shiftP (TP.call 3 28 [.var 3, .var 4, .var 5]) 28 1)
          (chain gSS4 (.loop (.var 0) (gBody TK))))) 18
        (X10 ++ [2 * (d : ℤ)] ++ [((encGtL fcode).length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++
          [((encL pins1).length : ℤ), (h2 : ℤ), (a2 : ℤ)] ++ [((encGtL fcode).length : ℤ) / 3])
        (fun m => ((HeapAt m a (encWords (2 * d) ps) ∧ HeapAt m a1 (encGtL fcode)) ∧ HeapAt m a2 (encL pins1)))
        ((List.range d).flatMap fun k => encGtL (WiredProduct.link (mid + k * psize)
          ((List.range 2).flatMap fun j => WiredScreen.resize (ps (2 * k + j)) pw) pcode))
        (10 + (CP * (M + prec + b + 1) ^ 6 + 7 * (encGtL pcode).length + (4 + (2 + d * ((3 + ((2 + 2 * (2 + pw * 14 + 2)) +
          7 * (2 * pw) + CK * (2 * pw + pl + 1) + 10)) + 2))) + 10)) BF := by
    intro h1 a1 h2 a2
    set X28 : List ℤ := X10 ++ [2 * (d : ℤ)] ++ [((encGtL fcode).length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++
          [((encL pins1).length : ℤ), (h2 : ℤ), (a2 : ℤ)] ++ [((encGtL fcode).length : ℤ) / 3] ++
          [2 * (M : ℤ), (prec : ℤ) + 3, (b : ℤ) + 1, ((prec : ℤ) + 3) * ((b : ℤ) + 1),
            2 * (M : ℤ) + ((prec : ℤ) + 3) * ((b : ℤ) + 1), (pw : ℤ), ((2 * d * wf : ℕ) : ℤ),
            ((2 * d * wf + fl : ℕ) : ℤ), (fsize : ℤ), (mid : ℤ)] with hX28
    have hTP := PT.call (k := 28) (X := X28)
      (P := fun m => ((HeapAt m a (encWords (2 * d) ps) ∧ HeapAt m a1 (encGtL fcode)) ∧ HeapAt m a2 (encL pins1)))
      (hP M prec b) [.var 3, .var 4, .var 5] rfl (by simp [Atom.WS])
      (fun _ _ => by simp [argVals, Atom.ev, hX28, hX10]) (encGtL pcode) (fun _ _ => rfl)
      (CP * (M + prec + b + 1) ^ 6) BF le_rfl (by simpa [TW5.argsLmax, Atom.lmax] using hB2)
    have hin : ∀ h3 a3 : ℕ, PT (chain gSS4 (.loop (.var 0) (gBody TK))) (28 + 3)
        (X28 ++ [((encGtL pcode).length : ℤ), (h3 : ℤ), (a3 : ℤ)])
        (fun m => (((HeapAt m a (encWords (2 * d) ps) ∧ HeapAt m a1 (encGtL fcode)) ∧ HeapAt m a2 (encL pins1)) ∧
          HeapAt m a3 (encGtL pcode)))
        ((List.range d).flatMap fun k => encGtL (WiredProduct.link (mid + k * psize)
          ((List.range 2).flatMap fun j => WiredScreen.resize (ps (2 * k + j)) pw) pcode))
        (4 + (2 + d * ((3 + ((2 + 2 * (2 + pw * 14 + 2)) + 7 * (2 * pw) + CK * (2 * pw + pl + 1) + 10)) + 2))) BF := by
      intro h3 a3
      have hloop := PT.loop (k := 35) (hmp_and (hmp_and (hmp_and hP0 (hmp_heapAt _ _)) (hmp_heapAt _ _))
        (hmp_heapAt a3 (encGtL pcode))) d (.var 0)
        (X := X28 ++ [((encGtL pcode).length : ℤ), (h3 : ℤ), (a3 : ℤ)] ++
          [(pl : ℤ), ((2 * pw : ℕ) : ℤ), (NA : ℤ), (psize : ℤ)])
        (by simp [Atom.WS]) rfl (by simp [hX28, hX10]) (by simp [Atom.ev, hX28, hX10])
        (gBody_ws (hK 0 0 [] [] 0 0 (by simp)).ws) _ _ BF
        (fun k hk => hbody h1 a1 h2 a2 h3 a3 k hk)
      refine PT.chain (ss := gSS4) hloop (by simp [gSS4, cWS, Stp.WS, Atom.WS]) (fun m _ => ?_)
        (fun Z m _ hB _ _ => ?_)
      · simp only [gSS4, cEnv, Stp.val, Atom.ev, Op.app, hX28, hX10, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero, hpL]
        simp only [List.cons.injEq, and_true, true_and]
        refine ⟨by push_cast; ring, by rw [hNA]; push_cast; ring, by rw [hpsize, hNA]; push_cast; ring⟩
      · simp only [gSS4, cOK, Stp.OK, Stp.val, Atom.ev, Op.app, hX28, hX10, List.cons_append, List.nil_append,
          List.getD_cons_succ, List.getD_cons_zero, hpL, and_true]
        refine ⟨by exact_mod_cast hbigN pl Z (by omega) hB, by exact_mod_cast hbigN (2 * pw) Z (by omega) hB,
          by exact_mod_cast hbigN NA Z (by omega) hB, by exact_mod_cast hbigN psize Z (by omega) hB⟩
    have hlet := (PT.let (hmp_and (hmp_and hP0 (hmp_heapAt _ _)) (hmp_heapAt _ _)) hTP hin).mono (fun _ h => h)
      rfl le_rfl (max_le le_rfl le_rfl)
    refine (PT.chain (ss := gSS3) hlet (by simp [gSS3, cWS, Stp.WS, Atom.WS]) (fun m _ => ?_)
      (fun Z m _ hB _ _ => ?_)).mono (fun _ h => h) rfl (by simp [cCost, gSS3, Stp.cost]) le_rfl
    · simp only [gSS3, cEnv, Stp.val, Atom.ev, Op.app, hX28, hX10, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, hfL]
      simp only [List.cons.injEq, and_true, true_and]
      refine ⟨by rw [hpwz], by push_cast; ring, by push_cast; ring,
        by rw [hfsize]; push_cast; ring, by rw [hmid, hfsize]; push_cast; ring⟩
    · simp only [gSS3, cOK, Stp.OK, Stp.val, Atom.ev, Op.app, hX10, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, hfL, and_true]
      have hpb : prec + 3 ≤ (prec + 3) * (b + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have e1 : ((prec : ℤ) + 3) * ((b : ℤ) + 1) = (((prec + 3) * (b + 1) : ℕ) : ℤ) := by push_cast; ring
      have e2 : 2 * (d : ℤ) * (wf : ℤ) = ((2 * d * wf : ℕ) : ℤ) := by push_cast; ring
      rw [e1, e2]
      refine ⟨by exact_mod_cast hbigN (2 * M) Z (by omega) hB,
        by exact_mod_cast hbigN (prec + 3) Z (by omega) hB,
        by exact_mod_cast hbigN (b + 1) Z (by omega) hB,
        by exact_mod_cast hbigN ((prec + 3) * (b + 1)) Z (by omega) hB,
        by exact_mod_cast hbigN (2 * M + (prec + 3) * (b + 1)) Z (by omega) hB,
        by exact_mod_cast hbigN (2 * M + (prec + 3) * (b + 1) + 10) Z (by omega) hB,
        by exact_mod_cast hbigN (2 * d * wf) Z (by omega) hB,
        by exact_mod_cast hbigN (2 * d * wf + fl) Z (by omega) hB,
        by exact_mod_cast hbigN (2 * d * wf + fl + 1) Z (by omega) hB,
        by exact_mod_cast hbigN (base + (2 * d * wf + fl + 1)) Z (by omega) hB⟩
  -- the floor link and the sequence at depth 18
  have hseq : ∀ h1 a1 h2 a2 : ℕ,
      PT (chain gSS2 (.seq (TK.call 5 18 [.var 7, .var 16, .var 14, .var 13, .var 17])
          (chain gSS3 (matP 28 (shiftP (TP.call 3 28 [.var 3, .var 4, .var 5]) 28 1)
            (chain gSS4 (.loop (.var 0) (gBody TK))))))) 17
        (X10 ++ [2 * (d : ℤ)] ++ [((encGtL fcode).length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++
          [((encL pins1).length : ℤ), (h2 : ℤ), (a2 : ℤ)])
        (fun m => ((HeapAt m a (encWords (2 * d) ps) ∧ HeapAt m a1 (encGtL fcode)) ∧ HeapAt m a2 (encL pins1)))
        (encGtL (WiredProduct.link base pins1 fcode) ++ (List.range d).flatMap fun k =>
          encGtL (WiredProduct.link (mid + k * psize)
            ((List.range 2).flatMap fun j => WiredScreen.resize (ps (2 * k + j)) pw) pcode))
        (1 + (CK * (2 * d * wf + fl + 1) + (10 + (CP * (M + prec + b + 1) ^ 6 + 7 * (encGtL pcode).length +
          (4 + (2 + d * ((3 + ((2 + 2 * (2 + pw * 14 + 2)) + 7 * (2 * pw) + CK * (2 * pw + pl + 1) + 10)) + 2))) + 10))))
        BF := by
    intro h1 a1 h2 a2
    have hA := PT.call (k := 18)
      (X := X10 ++ [2 * (d : ℤ)] ++ [((encGtL fcode).length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++
          [((encL pins1).length : ℤ), (h2 : ℤ), (a2 : ℤ)] ++ [((encGtL fcode).length : ℤ) / 3])
      (P := fun m => ((HeapAt m a (encWords (2 * d) ps) ∧ HeapAt m a1 (encGtL fcode)) ∧ HeapAt m a2 (encL pins1)))
      (hK base (2 * d * wf + fl) pins1 fcode a2 a1 (floor_reads d Q E wf))
      [.var 7, .var 16, .var 14, .var 13, .var 17] rfl (by simp [Atom.WS])
      (fun m hm => ⟨by
          simp only [argVals, Atom.ev, hX10, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero, encL, List.length_map, hfL]; rfl, hm.2, hm.1.2⟩)
      (encGtL (WiredProduct.link base pins1 fcode)) (fun _ _ => rfl) (CK * (2 * d * wf + fl + 1)) BF
      (by rw [hp1L])
      (by
        have := hbigK (base + (2 * d * wf + fl)) (by omega)
        simpa [TW5.argsLmax, Atom.lmax] using this)
    have h18 := PT.seq (hmp_and (hmp_and hP0 (hmp_heapAt _ _)) (hmp_heapAt _ _)) hA (hphase h1 a1 h2 a2)
    refine (PT.chain (ss := gSS2) h18 (by simp [gSS2, cWS, Stp.WS, Atom.WS])
      (fun m _ => by simp [cEnv, gSS2, Stp.val, Atom.ev, Op.app, hX10]) (fun Z m _ hB _ _ => ?_)).mono
      (fun _ h => h) rfl (by simp [cCost, gSS2, Stp.cost]) (by simp)
    simp only [gSS2, cOK, Stp.OK, Atom.ev, Op.app, hX10, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, hfL, and_true]
    exact_mod_cast hbigN fl Z (by omega) (le_trans (le_max_left _ _) hB)
  -- the resized floor words at depth 14
  have hlet2 : ∀ h1 a1 : ℕ,
      PT (matP 14 (shiftP (rszP.call 5 14 [.var 10, .var 6, .var 8, .var 9, .lit 0]) 14 1)
          (chain gSS2 (.seq (TK.call 5 18 [.var 7, .var 16, .var 14, .var 13, .var 17])
            (chain gSS3 (matP 28 (shiftP (TP.call 3 28 [.var 3, .var 4, .var 5]) 28 1)
              (chain gSS4 (.loop (.var 0) (gBody TK)))))))) 14
        (X10 ++ [2 * (d : ℤ)] ++ [((encGtL fcode).length : ℤ), (h1 : ℤ), (a1 : ℤ)])
        (fun m => (HeapAt m a (encWords (2 * d) ps) ∧ HeapAt m a1 (encGtL fcode)))
        (encGtL (WiredProduct.link base pins1 fcode) ++ (List.range d).flatMap fun k =>
          encGtL (WiredProduct.link (mid + k * psize)
            ((List.range 2).flatMap fun j => WiredScreen.resize (ps (2 * k + j)) pw) pcode))
        ((2 + 2 * d * (2 + wf * 14 + 2)) + 7 * (encL pins1).length +
          (1 + (CK * (2 * d * wf + fl + 1) + (10 + (CP * (M + prec + b + 1) ^ 6 + 7 * (encGtL pcode).length +
          (4 + (2 + d * ((3 + ((2 + 2 * (2 + pw * 14 + 2)) + 7 * (2 * pw) + CK * (2 * pw + pl + 1) + 10)) + 2))) +
            10)))) + 10) BF := by
    intro h1 a1
    have hr := PT.call (k := 14) (X := X10 ++ [2 * (d : ℤ)] ++ [((encGtL fcode).length : ℤ), (h1 : ℤ), (a1 : ℤ)])
      (P := fun m => (HeapAt m a (encWords (2 * d) ps) ∧ HeapAt m a1 (encGtL fcode)))
      (rsz_twin (2 * d) wf w a 0 (2 * d) ps hps (by omega)) [.var 10, .var 6, .var 8, .var 9, .lit 0] rfl
      (by simp [Atom.WS]) (fun m hm => ⟨by simp [argVals, Atom.ev, hX10], hm.1⟩) (encL pins1) (fun _ _ => rfl)
      (2 + 2 * d * (2 + wf * 14 + 2)) BF le_rfl (by simp [TW5.argsLmax, Atom.lmax]; exact hBF2)
    exact (PT.let (hmp_and hP0 (hmp_heapAt _ _)) hr (fun h2 a2 => hseq h1 a1 h2 a2)).mono (fun _ h => h) rfl
      le_rfl (max_le le_rfl le_rfl)
  -- the floor gates at depth 11
  have hTF := PT.call (k := 11) (X := X10 ++ [2 * (d : ℤ)]) (P := fun m => HeapAt m a (encWords (2 * d) ps))
    (hF d Q E wf) [.var 0, .var 1, .var 2, .var 6] rfl (by simp [Atom.WS])
    (fun _ _ => by simp [argVals, Atom.ev, hX10]) (encGtL fcode) (fun _ _ => rfl) (CF * (d + wf + 1) ^ 4) BF
    le_rfl (by simpa [TW5.argsLmax, Atom.lmax] using hB1)
  have hlet1 := (PT.let hP0 hTF hlet2).mono (fun _ h => h) rfl le_rfl (max_le le_rfl le_rfl)
  refine ⟨_, (PT.chain (ss := [.bd .mul (.lit 2) (.var 0)]) hlet1 (by simp [cWS, Stp.WS, Atom.WS])
    (fun m _ => by simp [cEnv, Stp.val, Atom.ev, Op.app, hX10, fArgs]) (fun Z m _ hB _ _ => ?_)).mono
    (fun _ h => h) (by rw [gates_eq, encGtL_append, encGtL_flatMap]) le_rfl le_rfl, ?_⟩
  · simp only [cOK, Stp.OK, Atom.ev, Op.app, fArgs, List.cons_append, List.nil_append,
      List.getD_cons_zero, and_true]
    exact_mod_cast hbigN (2 * d) Z (by omega) hB
  · have e : d * ((3 + ((2 + 2 * (2 + pw * 14 + 2)) + 7 * (2 * pw) + CK * (2 * pw + pl + 1) + 10)) + 2) =
        d * (25 + 42 * pw + CK * psize) := by rw [hpsize, hNA]; ring
    have e2 : CK * (2 * d * wf + fl + 1) = CK * fsize := by rw [hfsize]
    simp only [cCost, Stp.cost, encGtL_length, encL, List.length_map, hp1L, e, e2]
    omega


/-- **The gates of the front**, stronger form: the work does not depend on the input width `w`. -/
theorem front_twin_strong : ∃ (T : LProg) (C : ℕ), ∀ (s : Params) (base w : ℕ) (ps : ℕ → List ℕ) (a : ℕ),
    (∀ i < 2 * s.d, (ps i).length = w) →
    IsTwin T 10 (fun xs m => xs = fArgs s base ++ [(w : ℤ), (a : ℤ)] ∧ HeapAt m a (encWords (2 * s.d) ps))
      (fun _ _ => encGtL (s.gates base ps))
      (fun _ => C * (frontSize s + 1) ^ 8)
      (fun _ => (base + C * (frontSize s + 1) ^ 8).size + C * (frontSize s + 1)) := by
  obtain ⟨TF, CF, hF⟩ := fcode_twin
  obtain ⟨TP, CP, hP⟩ := pcode_twin
  obtain ⟨TK, CK, hK⟩ := GateTwin.link_twin
  refine ⟨frontGP TF TP TK, 10000 + 1000 * CF + 1000 * CP + 1000 * CK + 1000 * (CK * CF) + 1000 * (CK * CP),
    fun s base w ps a hps => ?_⟩
  obtain ⟨d, Q, E, M, prec, b, wf⟩ := s
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := frontSize_ge ⟨d, Q, E, M, prec, b, wf⟩
  obtain ⟨g7, g8, g9, g10⟩ := frontSize_sums ⟨d, Q, E, M, prec, b, wf⟩
  simp only at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 hps
  set F := frontSize ⟨d, Q, E, M, prec, b, wf⟩ with hF'
  set S := F + 1 with hS
  set K := 10000 + 1000 * CF + 1000 * CP + 1000 * CK + 1000 * (CK * CF) + 1000 * (CK * CP) with hK'
  set T := S ^ 8 with hT
  set pw := WiredTerminalPhase.width M prec b with hpw
  set fl := (WiredTerminalFloor.code d Q E wf).length with hfl
  set pl := (WiredTerminalPhase.code M prec b).length with hpl
  have hS1 : 1 ≤ S := by omega
  have hp : ∀ i, i ≤ 8 → S ^ i ≤ T := fun i hi => Nat.pow_le_pow_right hS1 hi
  have hS2 := hp 2 (by norm_num)
  have hS3 := hp 3 (by norm_num)
  have hS4 := hp 4 (by norm_num)
  have hS6 := hp 6 (by norm_num)
  have hS7 := hp 7 (by norm_num)
  have hS1T : S ≤ T := by simpa using hp 1 (by norm_num)
  have h12 : S ≤ S ^ 2 := Nat.le_self_pow (by norm_num) S
  have h24 : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by norm_num)
  have h1S2 : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ hS1
  have hpwS : pw + 1 ≤ 16 * S ^ 2 := le_trans (width_le_sq M prec b)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  -- code lengths
  have hfl3 : 3 * fl ≤ CF * S ^ 4 := by
    have := IsTwin.out_len_le (hF d Q E wf) _ ⟨[], []⟩ rfl rfl
    rw [encGtL_length] at this
    exact le_trans this (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))
  have hpl3 : 3 * pl ≤ CP * S ^ 6 := by
    have := IsTwin.out_len_le (hP M prec b) _ ⟨[], []⟩ rfl rfl
    rw [encGtL_length] at this
    exact le_trans this (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6))
  have hdw : d * wf ≤ S ^ 2 := by
    calc d * wf ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
      _ = S ^ 2 := by ring
  have h2dw : 2 * d * wf ≤ 2 * S ^ 2 := by
    calc 2 * d * wf = 2 * (d * wf) := by ring
      _ ≤ 2 * S ^ 2 := by omega
  have hpb : (prec + 3) * (b + 1) ≤ 3 * S ^ 2 := by
    calc (prec + 3) * (b + 1) ≤ (3 * S) * S := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * S ^ 2 := by ring
  have hfs : 2 * d * wf + fl + 1 ≤ 3 * S ^ 4 + CF * S ^ 4 := by omega
  have hpsz : 2 * pw + pl + 1 ≤ 33 * S ^ 2 + CP * S ^ 6 := by omega
  have hCKfs : CK * (2 * d * wf + fl + 1) ≤ 3 * (CK * T) + CK * CF * T := by
    calc CK * (2 * d * wf + fl + 1) ≤ CK * (3 * S ^ 4 + CF * S ^ 4) := Nat.mul_le_mul_left _ hfs
      _ = 3 * (CK * S ^ 4) + CK * CF * S ^ 4 := by ring
      _ ≤ 3 * (CK * T) + CK * CF * T := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS4))
          (Nat.mul_le_mul_left _ hS4)
  have hdps : d * (2 * pw + pl + 1) ≤ 33 * T + CP * T := by
    calc d * (2 * pw + pl + 1) ≤ S * (33 * S ^ 2 + CP * S ^ 6) := Nat.mul_le_mul (by omega) hpsz
      _ = 33 * S ^ 3 + CP * S ^ 7 := by ring
      _ ≤ 33 * T + CP * T := Nat.add_le_add (Nat.mul_le_mul_left _ hS3) (Nat.mul_le_mul_left _ hS7)
  have hdCK : d * (25 + 42 * pw + CK * (2 * pw + pl + 1)) ≤ 697 * T + 33 * (CK * T) + CK * CP * T := by
    calc d * (25 + 42 * pw + CK * (2 * pw + pl + 1)) ≤ S * (25 * S ^ 2 + 672 * S ^ 2 + CK * (33 * S ^ 2 + CP * S ^ 6)) :=
          Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.add_le_add (by omega) (by omega))
            (Nat.mul_le_mul_left _ hpsz))
      _ = 697 * S ^ 3 + 33 * (CK * S ^ 3) + CK * CP * S ^ 7 := by ring
      _ ≤ 697 * T + 33 * (CK * T) + CK * CP * T := Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul_left _ hS3) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS3)))
          (Nat.mul_le_mul_left _ hS7)
  have hKT : K * T = 10000 * T + 1000 * (CF * T) + 1000 * (CP * T) + 1000 * (CK * T) + 1000 * (CK * CF * T) +
      1000 * (CK * CP * T) := by rw [hK']; ring
  have hKS : K * S = 10000 * S + 1000 * (CF * S) + 1000 * (CP * S) + 1000 * (CK * S) + 1000 * (CK * CF * S) +
      1000 * (CK * CP * S) := by rw [hK']; ring
  have hCF4 : CF * S ^ 4 ≤ CF * T := Nat.mul_le_mul_left _ hS4
  have hCP6 : CP * S ^ 6 ≤ CP * T := Nat.mul_le_mul_left _ hS6
  have n1 := Nat.zero_le (CF * T)
  have n2 := Nat.zero_le (CP * T)
  have n3 := Nat.zero_le (CK * T)
  have n4 := Nat.zero_le (CK * CF * T)
  have n5 := Nat.zero_le (CK * CP * T)
  have hBIG : base + (2 * d * wf + fl + 1) + d * (2 * pw + pl + 1) + (2 * pw + pl) + 3 * fl + 3 * pl +
      2 * d * wf + 2 * d + 3 * b + 20 + 2 * M + (prec + 3) * (b + 1) + 2 * pw ≤ base + K * T := by
    clear_value F S K T pw fl pl
    linarith
  have hCFS : CF * (d + E + 1) ≤ CF * S := Nat.mul_le_mul_left _ (by omega)
  have hCPS : CP * (M + prec + b + 1) ≤ CP * S := Nat.mul_le_mul_left _ (by omega)
  have hCKS : CK ≤ CK * S := Nat.le_mul_of_pos_right _ hS1
  obtain ⟨W, hPT, hWle⟩ := front_PT hF hP hK d Q E M prec b wf base w a ((base + K * T).size + K * S) ps hps
    (by omega) (by omega) (le_trans (Nat.add_le_add_right (Nat.add_le_add_right (size_mono hBIG) CK) 2) (by omega))
  have hWle' : W ≤ 300 + CF * (d + wf + 1) ^ 4 + 7 * (3 * fl) + (2 + 2 * d * (2 + wf * 14 + 2)) + 7 * (2 * d * wf) +
      CK * (2 * d * wf + fl + 1) + CP * (M + prec + b + 1) ^ 6 + 7 * (3 * pl) +
      d * (25 + 42 * pw + CK * (2 * pw + pl + 1)) := hWle
  refine TW5.weaken hPT (fun _ _ _ hx => hx) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
  show W ≤ K * T
  have hCF' : CF * (d + wf + 1) ^ 4 ≤ CF * T :=
    Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) 4) hS4)
  have hCP' : CP * (M + prec + b + 1) ^ 6 ≤ CP * T :=
    Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) 6) hS6)
  have hrsz : 2 * d * (2 + wf * 14 + 2) ≤ 2 * (S * (18 * S)) := by
    calc 2 * d * (2 + wf * 14 + 2) = 2 * (d * (2 + wf * 14 + 2)) := by ring
      _ ≤ 2 * (S * (18 * S)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have hSS : S * (18 * S) = 18 * S ^ 2 := by ring
  clear_value F S K T pw fl pl
  linarith

/-- **The gates of the front** (the target `front_twin` with `fArgs = frontArgs`). -/
theorem front_twin' : ∃ (T : LProg) (C : ℕ), ∀ (s : Params) (base w : ℕ) (ps : ℕ → List ℕ) (a : ℕ),
    (∀ i < 2 * s.d, (ps i).length = w) →
    IsTwin T 10 (fun xs m => xs = fArgs s base ++ [(w : ℤ), (a : ℤ)] ∧ HeapAt m a (encWords (2 * s.d) ps))
      (fun _ _ => encGtL (s.gates base ps))
      (fun _ => C * (frontSize s + w + 1) ^ 8)
      (fun _ => (base + C * (frontSize s + 1) ^ 8).size + C * (frontSize s + 1)) := by
  obtain ⟨T, C, h⟩ := front_twin_strong
  refine ⟨T, C, fun s base w ps a hps => TW5.weaken (h s base w ps a hps) (fun _ _ _ hx => hx)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 8))
    (fun _ _ _ _ => le_rfl)⟩

end FrontW5r

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
