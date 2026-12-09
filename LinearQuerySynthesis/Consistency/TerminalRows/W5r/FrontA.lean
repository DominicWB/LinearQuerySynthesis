import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Main
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Out
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9LE
import LinearQuerySynthesis.Consistency.TerminalRows.W5r.FrontF
set_option autoImplicit false

/-!
`frontA_PT`: the program copies the floor block's gates (`fcode_twin`, for their number), the angle
block's encoding (`angEnc_twin`) and the phase block's gates (`wcircLets_twin`) to the heap,
writes the pairs `(9 + 3 (b - 1), t)`, the output wires of the phase block (TwinLX's `TwinLX.TW9.lprogOut_twin_of`),
and for each `k < d` maps them through `WiredProduct.port (s.mid base + k · s.phaseOp.size) (2 pw + |code|)`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FrontW5r

open IBC IBC.LP SLC TwinRC RecordTerminalFront RecordTerminalJobs

/-- The output word of the phase block through `lpo`. -/
theorem phase_out_lpo (M prec b : ℕ) :
    (pairsL (2 + 7 + 3 * AngC.nS b) 1 (WiredTerminalPhase.width M prec b)).map
        (TwinLX.lpo (WiredTerminalPhase.width M prec b) 2
          ((AngC.Ang (WiredTerminalPhase.width M prec b) prec b 0 1 2).map Refined.LX.LE.e)) =
      WiredTerminalPhase.out M prec b := by
  rw [lpo_pairs]; simp [WiredTerminalPhase.out, WiredTerminalPhase.regs]

theorem frontA_eq (s : Params) (base : ℕ) :
    encWords s.d (s.A base) = (List.range s.d).flatMap fun k => encL ((WiredTerminalPhase.out s.M s.prec s.b).map
      (WiredProduct.port (base + (2 * s.d * s.wf + (WiredTerminalFloor.code s.d s.Q s.E s.wf).length + 1) +
        k * (2 * WiredTerminalPhase.width s.M s.prec s.b + (WiredTerminalPhase.code s.M s.prec s.b).length + 1))
        (2 * WiredTerminalPhase.width s.M s.prec s.b + (WiredTerminalPhase.code s.M s.prec s.b).length))) := by
  simp only [encWords, encL, List.map_flatMap]
  rfl

def aSS1 : List Stp :=
  [.bd .mul (.lit 2) (.var 3), .bd .add (.var 4) (.lit 3), .bd .add (.var 5) (.lit 1), .bd .mul (.var 9) (.var 10),
    .bd .add (.var 8) (.var 11), .bd .add (.var 12) (.lit 10), .bd .monus (.var 5) (.lit 1),
    .bd .mul (.lit 3) (.var 14), .bd .add (.var 15) (.lit 9)]

def aSS2 : List Stp :=
  [.bd .div (.var 17) (.lit 3), .bd .mul (.lit 2) (.var 0), .bd .mul (.var 27) (.var 6), .bd .add (.var 28) (.var 26),
    .bd .add (.var 29) (.lit 1), .bd .add (.var 7) (.var 30), .bd .div (.var 23) (.lit 3),
    .bd .mul (.lit 2) (.var 13), .bd .add (.var 33) (.var 32), .bd .add (.var 34) (.lit 1)]

def aSS3 : List Stp := [.bd .mul (.var 42) (.var 35), .bd .add (.var 31) (.var 43)]

def aBody : LProg := chain aSS3 (portP.call 4 45 [.var 41, .var 39, .var 44, .var 34])

theorem callWS {P : LProg} {k d : ℕ} {args : List Atom} (hP : P.WS k) (hk : args.length = k)
    (hargs : ∀ a ∈ args, a.WS d) : (P.call k d args).WS d := by
  simpa using ws_call hk hargs P 0 (by simpa using hP)

theorem aBody_ws : aBody.WS 43 :=
  chain_ws 43 aSS3 _ (by simp [aSS3, cWS, Stp.WS, Atom.WS])
    (callWS (port_twin 0 0 0 []).ws rfl (by simp [Atom.WS, aSS3]))

def frontAP (TF TA TL TO : LProg) : LProg :=
  chain aSS1 (matP 17 (shiftP (TF.call 4 17 [.var 0, .var 1, .var 2, .var 6]) 17 1)
    (matP 20 (shiftP (TA.call 3 20 [.var 13, .var 4, .var 5]) 20 1)
      (matP 23 (shiftP (TL.call 4 23 [.var 13, .lit 2, .var 22, .var 20]) 23 1)
        (chain aSS2 (matP 36 (shiftP (pairsP.call 3 36 [.var 16, .lit 1, .var 13]) 36 1)
          (matP 39 (shiftP (TO.call 6 39 [.var 13, .lit 2, .var 22, .var 20, .var 38, .var 13]) 39 1)
            (.loop (.var 0) aBody)))))))


theorem frontA_PT {TF TA TL TO : LProg} {CF CA CL CO : ℕ}
    (hF : ∀ d Q E w : ℕ, IsTwin TF 4 (fun xs _ => xs = [(d : ℤ), (Q : ℤ), (E : ℤ), (w : ℤ)])
      (fun _ _ => encGtL (WiredTerminalFloor.code d Q E w)) (fun _ => CF * (d + w + 1) ^ 4)
      (fun _ => CF * (d + E + 1)))
    (hA : ∀ W prec b : ℕ, IsTwin TA 3 (fun xs _ => xs = [(W : ℤ), (prec : ℤ), (b : ℤ)])
      (fun _ _ => TwinLX.encLEs ((AngC.Ang W prec b 0 1 2).map Refined.LX.LE.e))
      (fun _ => CA * (prec + b + 1) ^ 4) (fun _ => CA * (prec + b + 1)))
    (hL : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin TL 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => CL * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => CL))
    (hO : ∀ (Wd n : ℕ) (xs : List Refined.LX.LE) (o : List (ℕ × ℕ)) (a aO : ℕ),
      IsTwin TO 6 (fun ys m => ys = [(Wd : ℤ), (n : ℤ), (a : ℤ), ((TwinLX.encLEs xs).length : ℤ), (aO : ℤ),
          (o.length : ℤ)] ∧ HeapAt m a (TwinLX.encLEs xs) ∧ HeapAt m aO (encPr o) ∧ Refined.LX.LLetsOK xs n ∧
          1 ≤ Wd ∧ ∀ q ∈ o, q.1 < n + xs.length ∧ q.2 < Wd)
        (fun _ _ => encL (o.map (TwinLX.lpo Wd n xs)))
        (fun _ => CO * (n + (TwinLX.encLEs xs).length + o.length + 1) * (Wd + 1) ^ 2) (fun _ => CO))
    (d Q E M prec b wf base BF : ℕ)
    (hB1 : CF * (d + E + 1) ≤ BF) (hB2 : CA * (prec + b + 1) ≤ BF) (hB3 : CL ≤ BF) (hB4 : CO ≤ BF)
    (hB5 : (2 + 7 + 3 * AngC.nS b + 1).size + 1 ≤ BF)
    (hB6 : (base + (2 * d * wf + (WiredTerminalFloor.code d Q E wf).length + 1) +
      d * (2 * WiredTerminalPhase.width M prec b + (WiredTerminalPhase.code M prec b).length + 1) +
      (2 * WiredTerminalPhase.width M prec b + (WiredTerminalPhase.code M prec b).length) +
      3 * (WiredTerminalFloor.code d Q E wf).length + 3 * (WiredTerminalPhase.code M prec b).length +
      2 * d * wf + 2 * d + 3 * b + 20 + 2 * M + (prec + 3) * (b + 1) +
      2 * WiredTerminalPhase.width M prec b).size + 1 ≤ BF) :
    ∃ W, PT (frontAP TF TA TL TO) 8 (fArgs ⟨d, Q, E, M, prec, b, wf⟩ base) (fun _ => True)
        (encWords d (Params.A ⟨d, Q, E, M, prec, b, wf⟩ base)) W BF ∧
      W ≤ 200 + CF * (d + wf + 1) ^ 4 + 7 * (3 * (WiredTerminalFloor.code d Q E wf).length) +
        CA * (prec + b + 1) ^ 4 +
        7 * (TwinLX.encLEs ((AngC.Ang (WiredTerminalPhase.width M prec b) prec b 0 1 2).map
          Refined.LX.LE.e)).length +
        CL * (2 + (TwinLX.encLEs ((AngC.Ang (WiredTerminalPhase.width M prec b) prec b 0 1 2).map
          Refined.LX.LE.e)).length + 1) * (WiredTerminalPhase.width M prec b + 1) ^ 2 +
        7 * (3 * (WiredTerminalPhase.code M prec b).length) + 30 * WiredTerminalPhase.width M prec b +
        CO * (2 + (TwinLX.encLEs ((AngC.Ang (WiredTerminalPhase.width M prec b) prec b 0 1 2).map
          Refined.LX.LE.e)).length + WiredTerminalPhase.width M prec b + 1) *
            (WiredTerminalPhase.width M prec b + 1) ^ 2 +
        d * (6 + WiredTerminalPhase.width M prec b * 12) := by
  set pw := WiredTerminalPhase.width M prec b with hpw
  set vidx := 2 + 7 + 3 * AngC.nS b with hvidx
  set fcode := WiredTerminalFloor.code d Q E wf with hfcode
  set enc := TwinLX.encLEs ((AngC.Ang pw prec b 0 1 2).map Refined.LX.LE.e) with henc
  set pcode := WiredTerminalPhase.code M prec b with hpcode
  set fsize := 2 * d * wf + fcode.length + 1 with hfsize
  set mid := base + fsize with hmid
  set NA := 2 * pw + pcode.length with hNA
  set psize := NA + 1 with hpsize
  set o := pairsL vidx 1 pw with ho
  set l := o.map (TwinLX.lpo pw 2 ((AngC.Ang pw prec b 0 1 2).map Refined.LX.LE.e)) with hl
  set BIG := base + fsize + d * psize + NA + 3 * fcode.length + 3 * pcode.length + 2 * d * wf + 2 * d +
    3 * b + 20 + 2 * M + (prec + 3) * (b + 1) + 2 * pw with hBIG
  have hpwz : (pw : ℤ) = 2 * (M : ℤ) + ((prec : ℤ) + 3) * ((b : ℤ) + 1) + 10 := by
    simp only [hpw, WiredTerminalPhase.width]; push_cast; ring
  have hpwn : pw = 2 * M + (prec + 3) * (b + 1) + 10 := rfl
  have hol : o.length = pw := by rw [ho, pairsL_length]; ring
  have hll : l.length = pw := by rw [hl, List.length_map, hol]
  have hlout : l = WiredTerminalPhase.out M prec b := phase_out_lpo M prec b
  have hbig : ∀ (v : ℤ) (Z : ℕ), 0 ≤ v → v ≤ (BIG : ℤ) → BF ≤ Z → v.natAbs < 2 ^ Z :=
    fun v Z h0 hv hZ => natAbs_lt_of_size h0 hv (by omega)
  have hbigN : ∀ (v : ℕ) (Z : ℕ), v ≤ BIG → BF ≤ Z → ((v : ℤ)).natAbs < 2 ^ Z :=
    fun v Z hv hZ => hbig _ Z (by positivity) (by exact_mod_cast hv) hZ
  have hP1 : ∀ a1, HMP (fun m => True ∧ HeapAt m a1 (encGtL fcode)) := fun a1 => hmp_and hmp_true (hmp_heapAt _ _)
  set X17 : List ℤ := [(d : ℤ), (Q : ℤ), (E : ℤ), (M : ℤ), (prec : ℤ), (b : ℤ), (wf : ℤ), (base : ℤ)] ++
    [2 * (M : ℤ), (prec : ℤ) + 3, (b : ℤ) + 1, ((prec : ℤ) + 3) * ((b : ℤ) + 1),
      2 * (M : ℤ) + ((prec : ℤ) + 3) * ((b : ℤ) + 1), (pw : ℤ), ((b - 1 : ℕ) : ℤ), 3 * ((b - 1 : ℕ) : ℤ),
      (vidx : ℤ)] with hX17
  -- the loop over k at depth 42
  have hloop : ∀ h1 a1 h2 a2 h3 a3 h4 a4 h5 a5 : ℕ,
      PT (.loop (.var 0) aBody) 42
        (X17 ++ [((encGtL fcode).length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++ [(enc.length : ℤ), (h2 : ℤ), (a2 : ℤ)] ++
          [((encGtL pcode).length : ℤ), (h3 : ℤ), (a3 : ℤ)] ++
          [(fcode.length : ℤ), 2 * (d : ℤ), ((2 * d * wf : ℕ) : ℤ), ((2 * d * wf + fcode.length : ℕ) : ℤ),
            (fsize : ℤ), (mid : ℤ), (pcode.length : ℤ), ((2 * pw : ℕ) : ℤ), (NA : ℤ), (psize : ℤ)] ++
          [((encPr o).length : ℤ), (h4 : ℤ), (a4 : ℤ)] ++ [((encL l).length : ℤ), (h5 : ℤ), (a5 : ℤ)])
        (fun m => (((((True ∧ HeapAt m a1 (encGtL fcode)) ∧ HeapAt m a2 enc) ∧ HeapAt m a3 (encGtL pcode)) ∧
          HeapAt m a4 (encPr o)) ∧ HeapAt m a5 (encL l)))
        ((List.range d).flatMap fun k => encL (l.map (WiredProduct.port (mid + k * psize) NA)))
        (2 + d * ((2 + (2 + l.length * 12)) + 2)) BF := by
    intro h1 a1 h2 a2 h3 a3 h4 a4 h5 a5
    refine PT.loop (k := 42) (hmp_and (hmp_and (hmp_and (hmp_and (hP1 a1) (hmp_heapAt _ _)) (hmp_heapAt _ _))
      (hmp_heapAt _ _)) (hmp_heapAt _ _)) d (.var 0) (by simp [Atom.WS]) rfl ?_ ?_ aBody_ws
      _ (2 + (2 + l.length * 12)) BF (fun k hk => ?_)
    · simp [hX17]
    · simp [Atom.ev, hX17]
    have hp := PT.call (k := 45) (P := fun m => (((((True ∧ HeapAt m a1 (encGtL fcode)) ∧ HeapAt m a2 enc) ∧
          HeapAt m a3 (encGtL pcode)) ∧ HeapAt m a4 (encPr o)) ∧ HeapAt m a5 (encL l)))
      (X := X17 ++ [((encGtL fcode).length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++ [(enc.length : ℤ), (h2 : ℤ), (a2 : ℤ)] ++
          [((encGtL pcode).length : ℤ), (h3 : ℤ), (a3 : ℤ)] ++
          [(fcode.length : ℤ), 2 * (d : ℤ), ((2 * d * wf : ℕ) : ℤ), ((2 * d * wf + fcode.length : ℕ) : ℤ),
            (fsize : ℤ), (mid : ℤ), (pcode.length : ℤ), ((2 * pw : ℕ) : ℤ), (NA : ℤ), (psize : ℤ)] ++
          [((encPr o).length : ℤ), (h4 : ℤ), (a4 : ℤ)] ++ [((encL l).length : ℤ), (h5 : ℤ), (a5 : ℤ)] ++
          [(k : ℤ)] ++ [(k : ℤ) * (psize : ℤ), (mid : ℤ) + (k : ℤ) * (psize : ℤ)])
      (port_twin a5 (mid + k * psize) NA l) [.var 41, .var 39, .var 44, .var 34] rfl (by simp [Atom.WS])
      (fun m hm => ⟨by
          simp only [argVals, Atom.ev, hX17, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero, encL, List.length_map]
          push_cast; rfl, hm.2⟩)
      (encL (l.map (WiredProduct.port (mid + k * psize) NA))) (fun _ _ => rfl) (2 + l.length * 12) BF le_rfl
      (by
        have hkp : k * psize ≤ d * psize := Nat.mul_le_mul_right _ hk.le
        have : (mid + k * psize + NA).size + 1 ≤ BF := le_trans (Nat.add_le_add_right (size_mono (by omega)) 1) hB6
        simpa [TW5.argsLmax, Atom.lmax] using this)
    refine (PT.chain (ss := aSS3) hp (by simp [aSS3, cWS, Stp.WS, Atom.WS])
      (fun m _ => by simp [cEnv, aSS3, Stp.val, Atom.ev, Op.app, hX17]) (fun Z m _ hB _ _ => ?_)).mono
      (fun _ h => h) rfl (by simp [cCost, aSS3, Stp.cost]) le_rfl
    simp only [aSS3, cOK, Stp.OK, Stp.val, Atom.ev, Op.app, hX17, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, and_true]
    have hkp : k * psize ≤ d * psize := Nat.mul_le_mul_right _ hk.le
    exact ⟨by exact_mod_cast hbigN (k * psize) Z (by omega) hB,
      by exact_mod_cast hbigN (mid + k * psize) Z (by omega) hB⟩
  have hBF2 : 2 ≤ BF := by have := Nat.size_pos.mpr (show 0 < vidx + 1 by omega); omega
  have hencE : enc.length = (TwinLX.encLEs ((AngC.Ang pw prec b 0 1 2).map Refined.LX.LE.e)).length := rfl
  have hoL : ((encPr o).length : ℤ) / 2 = (pw : ℤ) := by rw [encPr_length, hol]; push_cast; omega
  have hfL : ((encGtL fcode).length : ℤ) / 3 = (fcode.length : ℤ) := by rw [encGtL_length]; push_cast; omega
  have hpL : ((encGtL pcode).length : ℤ) / 3 = (pcode.length : ℤ) := by rw [encGtL_length]; push_cast; omega
  have hAng : (AngC.Ang pw prec b 0 1 2).length = 8 + 3 * AngC.nS b := AngC.Ang_length _ _ _ _ _ _
  -- the output wires at depth 39
  have hlet5 : ∀ h1 a1 h2 a2 h3 a3 h4 a4 : ℕ,
      PT (matP 39 (shiftP (TO.call 6 39 [.var 13, .lit 2, .var 22, .var 20, .var 38, .var 13]) 39 1)
          (.loop (.var 0) aBody)) 39
        (X17 ++ [((encGtL fcode).length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++ [(enc.length : ℤ), (h2 : ℤ), (a2 : ℤ)] ++
          [((encGtL pcode).length : ℤ), (h3 : ℤ), (a3 : ℤ)] ++
          [(fcode.length : ℤ), 2 * (d : ℤ), ((2 * d * wf : ℕ) : ℤ), ((2 * d * wf + fcode.length : ℕ) : ℤ),
            (fsize : ℤ), (mid : ℤ), (pcode.length : ℤ), ((2 * pw : ℕ) : ℤ), (NA : ℤ), (psize : ℤ)] ++
          [((encPr o).length : ℤ), (h4 : ℤ), (a4 : ℤ)])
        (fun m => ((((True ∧ HeapAt m a1 (encGtL fcode)) ∧ HeapAt m a2 enc) ∧ HeapAt m a3 (encGtL pcode)) ∧
          HeapAt m a4 (encPr o)))
        ((List.range d).flatMap fun k => encL (l.map (WiredProduct.port (mid + k * psize) NA)))
        (CO * (2 + enc.length + pw + 1) * (pw + 1) ^ 2 + 7 * (encL l).length +
          (2 + d * ((2 + (2 + l.length * 12)) + 2)) + 10) BF := by
    intro h1 a1 h2 a2 h3 a3 h4 a4
    have hTO := PT.call (k := 39) (P := fun m => ((((True ∧ HeapAt m a1 (encGtL fcode)) ∧ HeapAt m a2 enc) ∧
          HeapAt m a3 (encGtL pcode)) ∧ HeapAt m a4 (encPr o)))
      (X := X17 ++ [((encGtL fcode).length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++ [(enc.length : ℤ), (h2 : ℤ), (a2 : ℤ)] ++
          [((encGtL pcode).length : ℤ), (h3 : ℤ), (a3 : ℤ)] ++
          [(fcode.length : ℤ), 2 * (d : ℤ), ((2 * d * wf : ℕ) : ℤ), ((2 * d * wf + fcode.length : ℕ) : ℤ),
            (fsize : ℤ), (mid : ℤ), (pcode.length : ℤ), ((2 * pw : ℕ) : ℤ), (NA : ℤ), (psize : ℤ)] ++
          [((encPr o).length : ℤ), (h4 : ℤ), (a4 : ℤ)])
      (hO pw 2 ((AngC.Ang pw prec b 0 1 2).map Refined.LX.LE.e) o a2 a4)
      [.var 13, .lit 2, .var 22, .var 20, .var 38, .var 13] rfl (by simp [Atom.WS])
      (fun m hm => ⟨by
          simp only [argVals, Atom.ev, hX17, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero, hol]; rfl,
        hm.1.1.2, hm.2, (GateTwin.lletsOK_map_e _ 2).2 (AngC.Ang_ok _ prec b (by decide) (by decide)),
        by rw [hpwn]; omega, fun q hq => by
          obtain ⟨h1', h2', h3'⟩ := mem_pairsL hq
          simp only [List.length_map, hAng, hvidx] at h2' ⊢
          omega⟩)
      (encL l) (fun _ _ => rfl) (CO * (2 + enc.length + pw + 1) * (pw + 1) ^ 2) BF (by rw [hol])
      (by simp [TW5.argsLmax, Atom.lmax]; exact ⟨hB4, hBF2⟩)
    exact (PT.let (hmp_and (hmp_and (hmp_and (hP1 a1) (hmp_heapAt _ _)) (hmp_heapAt _ _)) (hmp_heapAt _ _)) hTO
      (fun h5 a5 => hloop h1 a1 h2 a2 h3 a3 h4 a4 h5 a5)).mono (fun _ h => h) rfl le_rfl (by simp)
  -- the pairs at depth 36 and the sizes at depth 26
  have hlet4 : ∀ h1 a1 h2 a2 h3 a3 : ℕ,
      PT (chain aSS2 (matP 36 (shiftP (pairsP.call 3 36 [.var 16, .lit 1, .var 13]) 36 1)
          (matP 39 (shiftP (TO.call 6 39 [.var 13, .lit 2, .var 22, .var 20, .var 38, .var 13]) 39 1)
            (.loop (.var 0) aBody)))) 26
        (X17 ++ [((encGtL fcode).length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++ [(enc.length : ℤ), (h2 : ℤ), (a2 : ℤ)] ++
          [((encGtL pcode).length : ℤ), (h3 : ℤ), (a3 : ℤ)])
        (fun m => (((True ∧ HeapAt m a1 (encGtL fcode)) ∧ HeapAt m a2 enc) ∧ HeapAt m a3 (encGtL pcode)))
        ((List.range d).flatMap fun k => encL (l.map (WiredProduct.port (mid + k * psize) NA)))
        (10 + ((2 + 1 * (2 + pw * 7 + 2)) + 7 * (encPr o).length + (CO * (2 + enc.length + pw + 1) * (pw + 1) ^ 2 +
          7 * (encL l).length + (2 + d * ((2 + (2 + l.length * 12)) + 2)) + 10) + 10)) BF := by
    intro h1 a1 h2 a2 h3 a3
    have hpairs := PT.call (k := 36) (P := fun m => (((True ∧ HeapAt m a1 (encGtL fcode)) ∧ HeapAt m a2 enc) ∧
          HeapAt m a3 (encGtL pcode)))
      (X := X17 ++ [((encGtL fcode).length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++ [(enc.length : ℤ), (h2 : ℤ), (a2 : ℤ)] ++
          [((encGtL pcode).length : ℤ), (h3 : ℤ), (a3 : ℤ)] ++
          [(fcode.length : ℤ), 2 * (d : ℤ), ((2 * d * wf : ℕ) : ℤ), ((2 * d * wf + fcode.length : ℕ) : ℤ),
            (fsize : ℤ), (mid : ℤ), (pcode.length : ℤ), ((2 * pw : ℕ) : ℤ), (NA : ℤ), (psize : ℤ)])
      (pairs_twin vidx 1 pw) [.var 16, .lit 1, .var 13] rfl (by simp [Atom.WS])
      (fun _ _ => by simp [argVals, Atom.ev, hX17]) (encPr o) (fun _ _ => rfl)
      (2 + 1 * (2 + pw * 7 + 2)) BF le_rfl (by simpa [TW5.argsLmax, Atom.lmax] using hB5)
    have h36 := (PT.let (hmp_and (hmp_and (hP1 a1) (hmp_heapAt _ _)) (hmp_heapAt _ _)) hpairs
      (fun h4 a4 => hlet5 h1 a1 h2 a2 h3 a3 h4 a4)).mono (fun _ h => h) rfl le_rfl (max_le le_rfl le_rfl)
    refine (PT.chain (ss := aSS2) h36 (by simp [aSS2, cWS, Stp.WS, Atom.WS]) (fun m _ => ?_)
      (fun Z m _ hB _ _ => ?_)).mono (fun _ h => h) rfl (by simp [cCost, aSS2, Stp.cost]) le_rfl
    · simp only [aSS2, cEnv, Stp.val, Atom.ev, Op.app, hX17, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, hfL, hpL]
      simp only [List.cons.injEq, and_true, true_and]
      refine ⟨by push_cast; ring, by push_cast; ring, by rw [hfsize]; push_cast; ring,
        by rw [hmid, hfsize]; push_cast; ring, by push_cast; ring, by rw [hNA]; push_cast; ring,
        by rw [hpsize, hNA]; push_cast; ring⟩
    · simp only [aSS2, cOK, Stp.OK, Stp.val, Atom.ev, Op.app, hX17, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, hfL, hpL, and_true]
      have hdp : d ≤ d * psize := Nat.le_mul_of_pos_right _ (by omega)
      refine ⟨by exact_mod_cast hbigN fcode.length Z (by omega) hB,
        by exact_mod_cast hbigN (2 * d) Z (by omega) hB,
        by exact_mod_cast hbigN (2 * d * wf) Z (by omega) hB,
        by exact_mod_cast hbigN (2 * d * wf + fcode.length) Z (by omega) hB,
        by exact_mod_cast hbigN fsize Z (by omega) hB,
        by exact_mod_cast hbigN mid Z (by omega) hB,
        by exact_mod_cast hbigN pcode.length Z (by omega) hB,
        by exact_mod_cast hbigN (2 * pw) Z (by omega) hB,
        by exact_mod_cast hbigN NA Z (by omega) hB,
        by exact_mod_cast hbigN psize Z (by omega) hB⟩
  -- the phase gates at depth 23
  have hlet3 : ∀ h1 a1 h2 a2 : ℕ,
      PT (matP 23 (shiftP (TL.call 4 23 [.var 13, .lit 2, .var 22, .var 20]) 23 1)
          (chain aSS2 (matP 36 (shiftP (pairsP.call 3 36 [.var 16, .lit 1, .var 13]) 36 1)
            (matP 39 (shiftP (TO.call 6 39 [.var 13, .lit 2, .var 22, .var 20, .var 38, .var 13]) 39 1)
              (.loop (.var 0) aBody))))) 23
        (X17 ++ [((encGtL fcode).length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++ [(enc.length : ℤ), (h2 : ℤ), (a2 : ℤ)])
        (fun m => ((True ∧ HeapAt m a1 (encGtL fcode)) ∧ HeapAt m a2 enc))
        ((List.range d).flatMap fun k => encL (l.map (WiredProduct.port (mid + k * psize) NA)))
        (CL * (2 + enc.length + 1) * (pw + 1) ^ 2 + 7 * (encGtL pcode).length +
          (10 + ((2 + 1 * (2 + pw * 7 + 2)) + 7 * (encPr o).length + (CO * (2 + enc.length + pw + 1) * (pw + 1) ^ 2 +
          7 * (encL l).length + (2 + d * ((2 + (2 + l.length * 12)) + 2)) + 10) + 10)) + 10) BF := by
    intro h1 a1 h2 a2
    have hTL := PT.call (k := 23) (P := fun m => ((True ∧ HeapAt m a1 (encGtL fcode)) ∧ HeapAt m a2 enc))
      (X := X17 ++ [((encGtL fcode).length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++ [(enc.length : ℤ), (h2 : ℤ), (a2 : ℤ)])
      (hL pw 2 (AngC.Ang pw prec b 0 1 2) a2) [.var 13, .lit 2, .var 22, .var 20] rfl (by simp [Atom.WS])
      (fun m hm => ⟨by simp [argVals, Atom.ev, hX17, henc], hm.2,
        AngC.Ang_ok _ prec b (by decide) (by decide), by rw [hpwn]; omega⟩)
      (encGtL pcode) (fun _ _ => rfl) (CL * (2 + enc.length + 1) * (pw + 1) ^ 2) BF le_rfl
      (by simp [TW5.argsLmax, Atom.lmax]; exact ⟨hB3, hBF2⟩)
    exact (PT.let (hmp_and (hP1 a1) (hmp_heapAt _ _)) hTL
      (fun h3 a3 => hlet4 h1 a1 h2 a2 h3 a3)).mono (fun _ h => h) rfl le_rfl (by simp)
  -- the angle block's encoding at depth 20
  have hlet2 : ∀ h1 a1 : ℕ,
      PT (matP 20 (shiftP (TA.call 3 20 [.var 13, .var 4, .var 5]) 20 1)
          (matP 23 (shiftP (TL.call 4 23 [.var 13, .lit 2, .var 22, .var 20]) 23 1)
          (chain aSS2 (matP 36 (shiftP (pairsP.call 3 36 [.var 16, .lit 1, .var 13]) 36 1)
            (matP 39 (shiftP (TO.call 6 39 [.var 13, .lit 2, .var 22, .var 20, .var 38, .var 13]) 39 1)
              (.loop (.var 0) aBody)))))) 20
        (X17 ++ [((encGtL fcode).length : ℤ), (h1 : ℤ), (a1 : ℤ)])
        (fun m => (True ∧ HeapAt m a1 (encGtL fcode)))
        ((List.range d).flatMap fun k => encL (l.map (WiredProduct.port (mid + k * psize) NA)))
        (CA * (prec + b + 1) ^ 4 + 7 * enc.length + (CL * (2 + enc.length + 1) * (pw + 1) ^ 2 +
          7 * (encGtL pcode).length +
          (10 + ((2 + 1 * (2 + pw * 7 + 2)) + 7 * (encPr o).length + (CO * (2 + enc.length + pw + 1) * (pw + 1) ^ 2 +
          7 * (encL l).length + (2 + d * ((2 + (2 + l.length * 12)) + 2)) + 10) + 10)) + 10) + 10) BF := by
    intro h1 a1
    have hTA := PT.call (k := 20) (P := fun m => (True ∧ HeapAt m a1 (encGtL fcode)))
      (X := X17 ++ [((encGtL fcode).length : ℤ), (h1 : ℤ), (a1 : ℤ)])
      (hA pw prec b) [.var 13, .var 4, .var 5] rfl (by simp [Atom.WS])
      (fun _ _ => by simp [argVals, Atom.ev, hX17]) enc (fun _ _ => rfl) (CA * (prec + b + 1) ^ 4) BF le_rfl
      (by simpa [TW5.argsLmax, Atom.lmax] using hB2)
    exact (PT.let (hP1 a1) hTA (fun h2 a2 => hlet3 h1 a1 h2 a2)).mono (fun _ h => h) rfl le_rfl (by simp)
  -- the floor gates at depth 17
  have hTF := PT.call (k := 17) (P := fun _ => True) (X := X17) (hF d Q E wf) [.var 0, .var 1, .var 2, .var 6]
    rfl (by simp [Atom.WS]) (fun _ _ => by simp [argVals, Atom.ev, hX17]) (encGtL fcode) (fun _ _ => rfl)
    (CF * (d + wf + 1) ^ 4) BF le_rfl (by simpa [TW5.argsLmax, Atom.lmax] using hB1)
  have hlet1 := (PT.let hmp_true hTF (fun h1 a1 => hlet2 h1 a1)).mono (fun _ h => h) rfl le_rfl
    (max_le le_rfl le_rfl)
  refine ⟨_, (PT.chain (ss := aSS1) hlet1 (by simp [aSS1, cWS, Stp.WS, Atom.WS]) (fun m _ => ?_)
    (fun Z m _ hB _ _ => ?_)).mono (fun _ h => h) (by rw [hlout]; exact (frontA_eq ⟨d, Q, E, M, prec, b, wf⟩ base).symm)
    le_rfl le_rfl, ?_⟩
  · simp only [aSS1, cEnv, Stp.val, Atom.ev, Op.app, hX17, fArgs, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
    simp only [List.cons.injEq, and_true, true_and]
    refine ⟨by rw [hpwz], by omega, by omega, by rw [hvidx]; simp only [AngC.nS]; omega⟩
  · simp only [aSS1, cOK, Stp.OK, Stp.val, Atom.ev, Op.app, fArgs, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, and_true]
    have hpb : prec + 3 ≤ (prec + 3) * (b + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hmax : max ((b : ℤ) - 1) 0 = ((b - 1 : ℕ) : ℤ) := by omega
    have e1 : ((prec : ℤ) + 3) * ((b : ℤ) + 1) = (((prec + 3) * (b + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [hmax, e1]
    refine ⟨by exact_mod_cast hbigN (2 * M) Z (by omega) hB,
      by exact_mod_cast hbigN (prec + 3) Z (by omega) hB,
      by exact_mod_cast hbigN (b + 1) Z (by omega) hB,
      by exact_mod_cast hbigN ((prec + 3) * (b + 1)) Z (by omega) hB,
      by exact_mod_cast hbigN (2 * M + (prec + 3) * (b + 1)) Z (by omega) hB,
      by exact_mod_cast hbigN (2 * M + (prec + 3) * (b + 1) + 10) Z (by omega) hB,
      by exact_mod_cast hbigN (b - 1) Z (by omega) hB,
      by exact_mod_cast hbigN (3 * (b - 1)) Z (by omega) hB,
      by exact_mod_cast hbigN (3 * (b - 1) + 9) Z (by omega) hB⟩
  · have e : d * ((2 + (2 + pw * 12)) + 2) = d * (6 + pw * 12) := by ring
    simp only [cCost, aSS1, Stp.cost, encGtL_length, encPr_length, hll, hol, encL, List.length_map, e]
    omega


theorem frontSize_sums (s : Params) :
    s.M + s.prec + s.b + 1 ≤ frontSize s ∧ s.d + s.wf + 1 ≤ frontSize s ∧ s.d + s.E + 1 ≤ frontSize s ∧
      s.prec + s.b + 1 ≤ frontSize s := by
  unfold frontSize; omega

theorem encAng_le_sq (W prec b S : ℕ) (hb : b + 1 ≤ S) :
    (TwinLX.encLEs ((AngC.Ang W prec b 0 1 2).map Refined.LX.LE.e)).length ≤ 1100 * S ^ 2 := by
  have h := encAng_length_le W prec b
  have : (3 * b + 8) * (3 * b + 20) ≤ (11 * S) * (23 * S) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **The phase output words** (uniform program; interface `frontA_twin'` with `fArgs = frontArgs`). -/
theorem frontA_twin' : ∃ (T : LProg) (C : ℕ), ∀ (s : Params) (base : ℕ),
    IsTwin T 8 (fun xs _ => xs = fArgs s base) (fun _ _ => encWords s.d (s.A base))
      (fun _ => C * (frontSize s + 1) ^ 8)
      (fun _ => (base + C * (frontSize s + 1) ^ 8).size + C * (frontSize s + 1)) := by
  obtain ⟨TF, CF, hF⟩ := fcode_twin
  obtain ⟨TA, CA, hA⟩ := angEnc_twin
  obtain ⟨TL, CL, hL⟩ := GateTwin.wcircLets_twin
  obtain ⟨TO, CO, hO⟩ := TwinLX.TW9.lprogOut_twin_of TwinLX.TW19.lletsProg_twin TwinLX.TW19.lletsReg_twin
  refine ⟨frontAP TF TA TL TO, 10000 + 1000 * CF + 1000 * CA + 10000000 * CL + 1000000 * CO,
    fun s base => ?_⟩
  obtain ⟨d, Q, E, M, prec, b, wf⟩ := s
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := frontSize_ge ⟨d, Q, E, M, prec, b, wf⟩
  obtain ⟨g7, g8, g9, g10⟩ := frontSize_sums ⟨d, Q, E, M, prec, b, wf⟩
  simp only at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
  set F := frontSize ⟨d, Q, E, M, prec, b, wf⟩ with hF'
  set S := F + 1 with hS
  set K := 10000 + 1000 * CF + 1000 * CA + 10000000 * CL + 1000000 * CO with hK
  set T := S ^ 8 with hT
  set pw := WiredTerminalPhase.width M prec b with hpw
  set enc := TwinLX.encLEs ((AngC.Ang pw prec b 0 1 2).map Refined.LX.LE.e) with henc
  have hS1 : 1 ≤ S := by omega
  have hp : ∀ i, i ≤ 8 → S ^ i ≤ T := fun i hi => Nat.pow_le_pow_right hS1 hi
  have hS2 := hp 2 (by norm_num)
  have hS3 := hp 3 (by norm_num)
  have hS4 := hp 4 (by norm_num)
  have hS6 := hp 6 (by norm_num)
  have hS1T : S ≤ T := by simpa using hp 1 (by norm_num)
  have hpwS : pw + 1 ≤ 16 * S ^ 2 := le_trans (width_le_sq M prec b)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hpw2 : (pw + 1) ^ 2 ≤ 256 * S ^ 4 := by
    calc (pw + 1) ^ 2 ≤ (16 * S ^ 2) ^ 2 := Nat.pow_le_pow_left hpwS 2
      _ = 256 * S ^ 4 := by ring
  have he : enc.length ≤ 1100 * S ^ 2 := encAng_le_sq pw prec b S (by omega)
  have hS2' : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ hS1
  -- the code lengths
  have hfl : (encGtL (WiredTerminalFloor.code d Q E wf)).length ≤ CF * (d + wf + 1) ^ 4 :=
    IsTwin.out_len_le (hF d Q E wf) _ ⟨[], []⟩ rfl rfl
  have hpl : (encGtL (WiredTerminalPhase.code M prec b)).length ≤ CL * (2 + enc.length + 1) * (pw + 1) ^ 2 :=
    IsTwin.out_len_le (hL pw 2 (AngC.Ang pw prec b 0 1 2) 0) _ ⟨[], enc⟩ rfl
      ⟨rfl, ⟨by simp [henc], fun j hj => by simp [henc]⟩, AngC.Ang_ok _ prec b (by decide) (by decide),
        by simp only [hpw, WiredTerminalPhase.width]; omega⟩
  rw [encGtL_length] at hfl hpl
  have hCF : CF * (d + wf + 1) ^ 4 ≤ CF * T :=
    Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) 4) hS4)
  have hCA : CA * (prec + b + 1) ^ 4 ≤ CA * T :=
    Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) 4) hS4)
  have hCL : CL * (2 + enc.length + 1) * (pw + 1) ^ 2 ≤ 282368 * (CL * T) := by
    calc CL * (2 + enc.length + 1) * (pw + 1) ^ 2 ≤ CL * (1103 * S ^ 2) * (256 * S ^ 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hpw2
      _ = 282368 * (CL * S ^ 6) := by ring
      _ ≤ 282368 * (CL * T) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS6)
  have hCO : CO * (2 + enc.length + pw + 1) * (pw + 1) ^ 2 ≤ 290000 * (CO * T) := by
    calc CO * (2 + enc.length + pw + 1) * (pw + 1) ^ 2 ≤ CO * (1120 * S ^ 2) * (256 * S ^ 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hpw2
      _ = 286720 * (CO * S ^ 6) := by ring
      _ ≤ 290000 * (CO * T) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ hS6)
  have hdpw : d * (6 + pw * 12) ≤ 198 * T := by
    calc d * (6 + pw * 12) ≤ S * (198 * S ^ 2) := Nat.mul_le_mul (by omega) (by nlinarith)
      _ = 198 * S ^ 3 := by ring
      _ ≤ 198 * T := Nat.mul_le_mul_left _ hS3
  have hKT : K * T = 10000 * T + 1000 * (CF * T) + 1000 * (CA * T) + 10000000 * (CL * T) + 1000000 * (CO * T) := by
    rw [hK]; ring
  -- the fit width
  set pl := (WiredTerminalPhase.code M prec b).length with hpl'
  set fl := (WiredTerminalFloor.code d Q E wf).length with hfl'
  have hplT : 3 * pl ≤ 282368 * (CL * T) := le_trans hpl hCL
  have hflT : 3 * fl ≤ CF * T := le_trans hfl hCF
  have hCL6 : CL * (2 + enc.length + 1) * (pw + 1) ^ 2 ≤ 282368 * (CL * S ^ 6) := by
    calc CL * (2 + enc.length + 1) * (pw + 1) ^ 2 ≤ CL * (1103 * S ^ 2) * (256 * S ^ 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hpw2
      _ = 282368 * (CL * S ^ 6) := by ring
  have hpl6 : 3 * pl ≤ 282368 * (CL * S ^ 6) := le_trans hpl hCL6
  have hpsize : 2 * pw + pl + 1 ≤ 32 * S ^ 2 + 94123 * (CL * S ^ 6) := by omega
  have hdps : d * (2 * pw + pl + 1) ≤ 32 * T + 94123 * (CL * T) := by
    calc d * (2 * pw + pl + 1) ≤ S * (32 * S ^ 2 + 94123 * (CL * S ^ 6)) := Nat.mul_le_mul (by omega) hpsize
      _ = 32 * S ^ 3 + 94123 * (CL * S ^ 7) := by ring
      _ ≤ 32 * T + 94123 * (CL * T) := Nat.add_le_add (Nat.mul_le_mul_left _ hS3)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hp 7 (by norm_num))))
  have hdw : d * wf ≤ S ^ 2 := by
    calc d * wf ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
      _ = S ^ 2 := by ring
  have h2dw : 2 * d * wf ≤ 2 * S ^ 2 := by
    calc 2 * d * wf = 2 * (d * wf) := by ring
      _ ≤ 2 * S ^ 2 := by omega
  have hpb : (prec + 3) * (b + 1) ≤ 3 * S ^ 2 := by
    calc (prec + 3) * (b + 1) ≤ (3 * S) * S := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * S ^ 2 := by ring
  have hKS : K * S = 10000 * S + 1000 * (CF * S) + 1000 * (CA * S) + 10000000 * (CL * S) + 1000000 * (CO * S) := by
    rw [hK]; ring
  have hCFS : CF * (d + E + 1) ≤ CF * S := Nat.mul_le_mul_left _ (by omega)
  have hCAS : CA * (prec + b + 1) ≤ CA * S := Nat.mul_le_mul_left _ (by omega)
  have hCLS : CL ≤ CL * S := Nat.le_mul_of_pos_right _ hS1
  have hCOS : CO ≤ CO * S := Nat.le_mul_of_pos_right _ hS1
  have hBIGK : base + (2 * d * wf + fl + 1) + d * (2 * pw + pl + 1) + (2 * pw + pl) + 3 * fl + 3 * pl +
      2 * d * wf + 2 * d + 3 * b + 20 + 2 * M + (prec + 3) * (b + 1) + 2 * pw ≤ base + K * T := by
    have : CL * S ^ 6 ≤ CL * T := Nat.mul_le_mul_left _ hS6
    omega
  obtain ⟨W, hPT, hWle⟩ := frontA_PT hF hA hL hO d Q E M prec b wf base ((base + K * T).size + K * S)
    (by omega) (by omega) (by omega) (by omega)
    (by have := size_le_self (2 + 7 + 3 * AngC.nS b + 1); simp only [AngC.nS] at this ⊢; omega)
    (le_trans (Nat.add_le_add_right (size_mono hBIGK) 1) (by omega))
  have hWle' : W ≤ 200 + CF * (d + wf + 1) ^ 4 + 7 * (3 * fl) + CA * (prec + b + 1) ^ 4 + 7 * enc.length +
      CL * (2 + enc.length + 1) * (pw + 1) ^ 2 + 7 * (3 * pl) + 30 * pw +
      CO * (2 + enc.length + pw + 1) * (pw + 1) ^ 2 + d * (6 + pw * 12) := hWle
  refine TW5.weaken hPT (fun _ _ _ hx => ⟨hx, trivial⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_)
    (fun _ _ _ _ => le_rfl)
  show W ≤ K * T
  have h1T : 1 ≤ T := le_trans hS2' hS2
  omega

end FrontW5r

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
