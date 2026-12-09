import LinearQuerySynthesis.BitCostBound
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Lets
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Main
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Out
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9LE
import LinearQuerySynthesis.Consistency.TerminalRows.W5r.FrontGlue
set_option autoImplicit false

/-!
`frontF_PT`: if `s.wf = 0` every floor word is empty; otherwise the program copies the floor block's
encoding (`fenc_twin`) and its gates (`wcircLets_twin`) to the heap, writes the pairs
`(2 d + j, t)` (`pairs_twin`), the output wires of those pairs (TwinLX's `TwinLX.TW9.lprogOut_twin_of`) and maps them
through `WiredProduct.port base (2 d wf + |code|)` (`port_twin`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FrontW5r

open IBC IBC.LP SLC TwinRC RecordTerminalFront RecordTerminalJobs

theorem encPr_length (o : List (ℕ × ℕ)) : (encPr o).length = 2 * o.length := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinRC.length_encPr, *]

theorem pairsL_length (n0 c w : ℕ) : (pairsL n0 c w).length = c * w := by
  induction c with
  | zero => simp [pairsL]
  | succ c ih => simp [pairsL, List.range_succ, Nat.succ_mul] at ih ⊢

theorem mem_pairsL {n0 c w : ℕ} {q : ℕ × ℕ} (h : q ∈ pairsL n0 c w) : n0 ≤ q.1 ∧ q.1 < n0 + c ∧ q.2 < w := by
  simp only [pairsL, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨j, hj, t, ht, rfl⟩ := h
  exact ⟨by simp, by simp; omega, ht⟩

/--  `frontArgs` of the interface statements (same body). -/
def fArgs (s : Params) (base : ℕ) : List ℤ :=
  [(s.d : ℤ), (s.Q : ℤ), (s.E : ℤ), (s.M : ℤ), (s.prec : ℤ), (s.b : ℤ), (s.wf : ℤ), (base : ℤ)]

def fSS1 : List Stp := [.bd .mul (.lit 2) (.var 0), .bd .add (.var 0) (.lit 1)]
def fSS2 : List Stp := [.bd .div (.var 13) (.lit 3), .bd .mul (.var 8) (.var 6), .bd .add (.var 17) (.var 16)]
def fSS3 : List Stp := [.bd .div (.var 19) (.lit 2)]

def frontFFull (TL TO : LProg) : LProg :=
  chain fSS1 (matP 10 (shiftP (fencP.call 3 10 [.var 0, .var 1, .var 2]) 10 1)
    (matP 13 (shiftP (TL.call 4 13 [.var 6, .var 8, .var 12, .var 10]) 13 1)
      (chain fSS2 (matP 19 (shiftP (pairsP.call 3 19 [.var 8, .var 9, .var 6]) 19 1)
        (chain fSS3 (matP 23 (shiftP (TO.call 6 23 [.var 6, .var 8, .var 12, .var 10, .var 21, .var 22]) 23 1)
          (portP.call 4 26 [.var 25, .var 23, .var 7, .var 18])))))))

/-- The program of the floor output words, parameters `frontArgs s base`. -/
def frontFP (TL TO : LProg) : LProg := .ite (.var 6) (frontFFull TL TO) .skip

theorem frontF_zero (s : Params) (base : ℕ) (h : s.wf = 0) : encWords (s.d + 1) (s.F base) = [] := by
  have : ∀ j, s.F base j = [] := fun j => List.length_eq_zero_iff.mp (by rw [frontF_length_all, h])
  simp [encWords, encL, this]

/-- The floor output words assembled from the compiled block's output wires. -/
theorem frontF_eq (s : Params) (base : ℕ) :
    encWords (s.d + 1) (s.F base) = encL (((pairsL (2 * s.d) (s.d + 1) s.wf).map
      (TwinLX.lpo s.wf (2 * s.d) ((WiredTerminalFloor.block s.d s.Q s.E).map Refined.LX.LE.e))).map
        (WiredProduct.port base (2 * s.d * s.wf + (WiredTerminalFloor.code s.d s.Q s.E s.wf).length))) := by
  rw [lpo_pairs, encWords, List.map_flatMap]
  rfl


theorem frontF_PT {TL TO : LProg} {CL CO : ℕ}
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
    (d Q E M prec b wf base BF : ℕ) (hw : 1 ≤ wf)
    (hB1 : fB d E ≤ BF) (hB2 : CL ≤ BF) (hB3 : CO ≤ BF) (hB4 : (3 * d + 1).size + 1 ≤ BF)
    (hB5 : (base + (2 * d * wf + (WiredTerminalFloor.code d Q E wf).length) +
      3 * (WiredTerminalFloor.code d Q E wf).length + 2 * d * wf + 2 * (d + 1) * wf + 3 * d + 3).size + 1 ≤ BF) :
    ∃ W, PT (frontFFull TL TO) 8 (fArgs ⟨d, Q, E, M, prec, b, wf⟩ base) (fun _ => True)
        (encWords (d + 1) (Params.F ⟨d, Q, E, M, prec, b, wf⟩ base)) W BF ∧
      W ≤ 50 + 100 * (d + 1) ^ 2 + 7 * (fenc d Q E).length +
        CL * (2 * d + (fenc d Q E).length + 1) * (wf + 1) ^ 2 +
        7 * (3 * (WiredTerminalFloor.code d Q E wf).length) + (2 + (d + 1) * (2 + wf * 7 + 2)) +
        7 * (2 * ((d + 1) * wf)) +
        CO * (2 * d + (fenc d Q E).length + (d + 1) * wf + 1) * (wf + 1) ^ 2 +
        7 * ((d + 1) * wf) + (2 + (d + 1) * wf * 12) := by
  set es := WiredTerminalFloor.block d Q E with hes
  set enc := fenc d Q E with henc
  set code := WiredTerminalFloor.code d Q E wf with hcode
  set o := pairsL (2 * d) (d + 1) wf with ho
  set l := o.map (TwinLX.lpo wf (2 * d) (es.map Refined.LX.LE.e)) with hl
  set N := 2 * d * wf + code.length with hN
  set BIG := base + N + 3 * code.length + 2 * d * wf + 2 * (d + 1) * wf + 3 * d + 3 with hBIG
  have hol : o.length = (d + 1) * wf := pairsL_length _ _ _
  have hll : l.length = (d + 1) * wf := by rw [hl, List.length_map, hol]
  have hbig : ∀ (v : ℤ) (Z : ℕ), 0 ≤ v → v ≤ (BIG : ℤ) → BF ≤ Z → v.natAbs < 2 ^ Z :=
    fun v Z h0 hv hZ => natAbs_lt_of_size h0 hv (by omega)
  have hP1 : ∀ a1, HMP (fun m => True ∧ HeapAt m a1 enc) := fun a1 => hmp_and hmp_true (hmp_heapAt _ _)
  set X10 : List ℤ := [(d : ℤ), (Q : ℤ), (E : ℤ), (M : ℤ), (prec : ℤ), (b : ℤ), (wf : ℤ), (base : ℤ)] ++
    [2 * (d : ℤ), (d : ℤ) + 1] with hX10
  -- the port map at depth 26
  have hport : ∀ h1 a1 h2 a2 h3 a3 h4 a4 : ℕ,
      PT (portP.call 4 26 [.var 25, .var 23, .var 7, .var 18]) 26
        (X10 ++ [(enc.length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++ [((encGtL code).length : ℤ), (h2 : ℤ), (a2 : ℤ)] ++
          [((encGtL code).length : ℤ) / 3, 2 * (d : ℤ) * (wf : ℤ), 2 * (d : ℤ) * (wf : ℤ) +
            ((encGtL code).length : ℤ) / 3] ++ [((encPr o).length : ℤ), (h3 : ℤ), (a3 : ℤ)] ++
          [((encPr o).length : ℤ) / 2] ++ [((encL l).length : ℤ), (h4 : ℤ), (a4 : ℤ)])
        (fun m => (((True ∧ HeapAt m a1 enc) ∧ HeapAt m a2 (encGtL code)) ∧ HeapAt m a3 (encPr o)) ∧
          HeapAt m a4 (encL l))
        (encL (l.map (WiredProduct.port base N))) (2 + l.length * 12) BF := by
    intro h1 a1 h2 a2 h3 a3 h4 a4
    refine PT.call (port_twin a4 base N l) [.var 25, .var 23, .var 7, .var 18] rfl (by simp [Atom.WS])
      (fun m hm => ⟨?_, hm.2⟩) _ (fun _ _ => rfl) _ _ le_rfl ?_
    · simp only [argVals, Atom.ev, hX10, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, encL, List.length_map, encGtL_length, hN]
      push_cast; simp
    · have hs : (base + N).size + 1 ≤ BF := le_trans (Nat.add_le_add_right (size_mono (by omega)) 1) hB5
      simpa [TW5.argsLmax, Atom.lmax] using hs
  have hencE : enc = TwinLX.encLEs (es.map Refined.LX.LE.e) := (fenc_eq d Q E).symm
  have hcodeL : ((encGtL code).length : ℤ) / 3 = (code.length : ℤ) := by rw [encGtL_length]; push_cast; omega
  have hoL : ((encPr o).length : ℤ) / 2 = (o.length : ℤ) := by rw [encPr_length]; push_cast; omega
  have hlL : (encL l).length = l.length := by simp [encL]
  -- the output wires at depth 23
  have hlet4 : ∀ h1 a1 h2 a2 h3 a3 : ℕ,
      PT (matP 23 (shiftP (TO.call 6 23 [.var 6, .var 8, .var 12, .var 10, .var 21, .var 22]) 23 1)
          (portP.call 4 26 [.var 25, .var 23, .var 7, .var 18])) 23
        (X10 ++ [(enc.length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++ [((encGtL code).length : ℤ), (h2 : ℤ), (a2 : ℤ)] ++
          [((encGtL code).length : ℤ) / 3, 2 * (d : ℤ) * (wf : ℤ), 2 * (d : ℤ) * (wf : ℤ) +
            ((encGtL code).length : ℤ) / 3] ++ [((encPr o).length : ℤ), (h3 : ℤ), (a3 : ℤ)] ++
          [((encPr o).length : ℤ) / 2])
        (fun m => ((True ∧ HeapAt m a1 enc) ∧ HeapAt m a2 (encGtL code)) ∧ HeapAt m a3 (encPr o))
        (encL (l.map (WiredProduct.port base N)))
        (CO * (2 * d + enc.length + o.length + 1) * (wf + 1) ^ 2 + 7 * (encL l).length +
          (2 + l.length * 12) + 10) BF := by
    intro h1 a1 h2 a2 h3 a3
    have hTO := PT.call (k := 23) (X := X10 ++ [(enc.length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++
          [((encGtL code).length : ℤ), (h2 : ℤ), (a2 : ℤ)] ++
          [((encGtL code).length : ℤ) / 3, 2 * (d : ℤ) * (wf : ℤ), 2 * (d : ℤ) * (wf : ℤ) +
            ((encGtL code).length : ℤ) / 3] ++ [((encPr o).length : ℤ), (h3 : ℤ), (a3 : ℤ)] ++
          [((encPr o).length : ℤ) / 2])
      (P := fun m => ((True ∧ HeapAt m a1 enc) ∧ HeapAt m a2 (encGtL code)) ∧ HeapAt m a3 (encPr o))
      (hO wf (2 * d) (es.map Refined.LX.LE.e) o a1 a3) [.var 6, .var 8, .var 12, .var 10, .var 21, .var 22] rfl
      (by simp [Atom.WS])
      (fun m hm => ⟨by
          simp only [argVals, Atom.ev, hX10, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero, hoL, hencE]
          push_cast; simp,
        by rw [← hencE]; exact hm.1.1.2, hm.2, (GateTwin.lletsOK_map_e es (2 * d)).2 (WiredTerminalFloor.valid d Q E).letsOK,
        hw, fun q hq => by
          obtain ⟨h1', h2', h3'⟩ := mem_pairsL hq
          simp only [List.length_map, hes, WiredTerminalFloor.block, List.length_ofFn]
          omega⟩)
      (encL l) (fun _ _ => rfl) (CO * (2 * d + enc.length + o.length + 1) * (wf + 1) ^ 2) BF
      (by rw [hencE]) (by simpa [TW5.argsLmax, Atom.lmax] using hB3)
    exact (PT.let (hmp_and (hmp_and (hP1 a1) (hmp_heapAt _ _)) (hmp_heapAt _ _)) hTO
      (fun h4 a4 => hport h1 a1 h2 a2 h3 a3 h4 a4)).mono (fun _ h => h) rfl le_rfl (by simp)
  -- the pair list at depth 19
  have hlet3 : ∀ h1 a1 h2 a2 : ℕ,
      PT (matP 19 (shiftP (pairsP.call 3 19 [.var 8, .var 9, .var 6]) 19 1)
          (chain fSS3 (matP 23 (shiftP (TO.call 6 23 [.var 6, .var 8, .var 12, .var 10, .var 21, .var 22]) 23 1)
            (portP.call 4 26 [.var 25, .var 23, .var 7, .var 18])))) 19
        (X10 ++ [(enc.length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++ [((encGtL code).length : ℤ), (h2 : ℤ), (a2 : ℤ)] ++
          [((encGtL code).length : ℤ) / 3, 2 * (d : ℤ) * (wf : ℤ), 2 * (d : ℤ) * (wf : ℤ) +
            ((encGtL code).length : ℤ) / 3])
        (fun m => (True ∧ HeapAt m a1 enc) ∧ HeapAt m a2 (encGtL code))
        (encL (l.map (WiredProduct.port base N)))
        ((2 + (d + 1) * (2 + wf * 7 + 2)) + 7 * (encPr o).length + (1 +
          (CO * (2 * d + enc.length + o.length + 1) * (wf + 1) ^ 2 + 7 * (encL l).length +
          (2 + l.length * 12) + 10)) + 10) BF := by
    intro h1 a1 h2 a2
    have hpairs := PT.call (k := 19) (X := X10 ++ [(enc.length : ℤ), (h1 : ℤ), (a1 : ℤ)] ++
          [((encGtL code).length : ℤ), (h2 : ℤ), (a2 : ℤ)] ++
          [((encGtL code).length : ℤ) / 3, 2 * (d : ℤ) * (wf : ℤ), 2 * (d : ℤ) * (wf : ℤ) +
            ((encGtL code).length : ℤ) / 3])
      (P := fun m => (True ∧ HeapAt m a1 enc) ∧ HeapAt m a2 (encGtL code))
      (pairs_twin (2 * d) (d + 1) wf) [.var 8, .var 9, .var 6] rfl (by simp [Atom.WS])
      (fun _ _ => by simp [argVals, Atom.ev, hX10]) (encPr o) (fun _ _ => rfl)
      (2 + (d + 1) * (2 + wf * 7 + 2)) BF le_rfl
      (by
        have : (2 * d + (d + 1)).size + 1 ≤ BF := by rw [show 2 * d + (d + 1) = 3 * d + 1 by ring]; exact hB4
        simpa [TW5.argsLmax, Atom.lmax] using this)
    refine (PT.let (hmp_and (hP1 a1) (hmp_heapAt _ _)) hpairs (fun h3 a3 => ?_)).mono (fun _ h => h) rfl le_rfl
      (max_le le_rfl le_rfl)
    refine (PT.chain (ss := fSS3) (hlet4 h1 a1 h2 a2 h3 a3) (by simp [fSS3, cWS, Stp.WS, Atom.WS])
      (fun m _ => by simp [cEnv, fSS3, Stp.val, Atom.ev, Op.app, hX10]) (fun Z m _ hB _ _ => ?_)).mono
      (fun _ h => h) rfl (by simp [cCost, fSS3, Stp.cost]) le_rfl
    simp only [fSS3, cOK, Stp.OK, Atom.ev, Op.app, hX10, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, and_true]
    rw [hoL]
    exact hbig _ Z (by positivity) (by rw [hol]; push_cast; nlinarith) hB
  -- the floor gates at depth 13
  have hlet2 : ∀ h1 a1 : ℕ,
      PT (matP 13 (shiftP (TL.call 4 13 [.var 6, .var 8, .var 12, .var 10]) 13 1)
          (chain fSS2 (matP 19 (shiftP (pairsP.call 3 19 [.var 8, .var 9, .var 6]) 19 1)
            (chain fSS3 (matP 23 (shiftP (TO.call 6 23 [.var 6, .var 8, .var 12, .var 10, .var 21, .var 22]) 23 1)
              (portP.call 4 26 [.var 25, .var 23, .var 7, .var 18])))))) 13
        (X10 ++ [(enc.length : ℤ), (h1 : ℤ), (a1 : ℤ)]) (fun m => True ∧ HeapAt m a1 enc)
        (encL (l.map (WiredProduct.port base N)))
        (CL * (2 * d + enc.length + 1) * (wf + 1) ^ 2 + 7 * (encGtL code).length + (3 +
          ((2 + (d + 1) * (2 + wf * 7 + 2)) + 7 * (encPr o).length + (1 +
          (CO * (2 * d + enc.length + o.length + 1) * (wf + 1) ^ 2 + 7 * (encL l).length +
          (2 + l.length * 12) + 10)) + 10)) + 10) BF := by
    intro h1 a1
    have hTL := PT.call (k := 13) (X := X10 ++ [(enc.length : ℤ), (h1 : ℤ), (a1 : ℤ)])
      (P := fun m => True ∧ HeapAt m a1 enc) (hL wf (2 * d) es a1) [.var 6, .var 8, .var 12, .var 10] rfl
      (by simp [Atom.WS])
      (fun m hm => ⟨by simp [argVals, Atom.ev, hX10, hencE], by rw [← hencE]; exact hm.2,
        (WiredTerminalFloor.valid d Q E).letsOK, hw⟩)
      (encGtL code) (fun _ _ => rfl) (CL * (2 * d + enc.length + 1) * (wf + 1) ^ 2) BF (by rw [hencE])
      (by simpa [TW5.argsLmax, Atom.lmax] using hB2)
    refine (PT.let (hP1 a1) hTL (fun h2 a2 => ?_)).mono (fun _ h => h) rfl le_rfl (max_le le_rfl le_rfl)
    refine (PT.chain (ss := fSS2) (hlet3 h1 a1 h2 a2) (by simp [fSS2, cWS, Stp.WS, Atom.WS])
      (fun m _ => by simp [cEnv, fSS2, Stp.val, Atom.ev, Op.app, hX10]) (fun Z m _ hB _ _ => ?_)).mono
      (fun _ h => h) rfl (by simp [cCost, fSS2, Stp.cost]) le_rfl
    simp only [fSS2, cOK, Stp.OK, Stp.val, Atom.ev, Op.app, hX10, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, and_true, hcodeL]
    have h2w : (0 : ℤ) ≤ 2 * (d : ℤ) * (wf : ℤ) := by positivity
    have h2w' : 2 * (d : ℤ) * (wf : ℤ) = ((2 * d * wf : ℕ) : ℤ) := by push_cast; ring
    refine ⟨hbig _ Z (by positivity) (by exact_mod_cast (show code.length ≤ BIG by omega)) hB,
      hbig _ Z h2w (by rw [h2w']; exact_mod_cast (show 2 * d * wf ≤ BIG by omega)) hB,
      hbig _ Z (by positivity) (by rw [h2w']; exact_mod_cast (show 2 * d * wf + code.length ≤ BIG by omega)) hB⟩
  -- the floor block's encoding at depth 10
  have hfenc := PT.call (k := 10) (X := X10) (P := fun _ => True) (fenc_twin d Q E) [.var 0, .var 1, .var 2] rfl
    (by simp [Atom.WS]) (fun _ _ => by simp [argVals, Atom.ev, hX10]) enc (fun _ _ => (fenc_eq d Q E))
    (100 * (d + 1) ^ 2) BF le_rfl (by simpa [TW5.argsLmax, Atom.lmax] using hB1)
  have hlet1 := (PT.let hmp_true hfenc (fun h1 a1 => hlet2 h1 a1)).mono (fun _ h => h) rfl le_rfl
    (max_le le_rfl le_rfl)
  refine ⟨_, (PT.chain (ss := fSS1) hlet1 (by simp [fSS1, cWS, Stp.WS, Atom.WS])
    (fun m _ => by simp [cEnv, fSS1, Stp.val, Atom.ev, Op.app, hX10, fArgs]) (fun Z m _ hB _ _ => ?_)).mono
    (fun _ h => h) (frontF_eq ⟨d, Q, E, M, prec, b, wf⟩ base).symm le_rfl le_rfl, ?_⟩
  · simp only [fSS1, cOK, Stp.OK, Stp.val, Atom.ev, Op.app, fArgs, List.cons_append, List.nil_append,
      List.getD_cons_zero, and_true]
    exact ⟨hbig _ Z (by positivity) (by exact_mod_cast (show 2 * d ≤ BIG by omega)) hB,
      hbig _ Z (by positivity) (by exact_mod_cast (show d + 1 ≤ BIG by omega)) hB⟩
  · simp only [cCost, fSS1, Stp.cost, encGtL_length, encPr_length, hlL, hll, hol]
    omega


/-- The output of a twin is at most its work. -/
theorem IsTwin.out_len_le {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (h : IsTwin T k pre out W B) (xs : List ℤ) (m : Mem) (hl : xs.length = k)
    (hp : pre xs m) : (out xs m).length ≤ W xs := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.out_le_work, *]

theorem size_le_self (n : ℕ) : n.size ≤ n := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Exec.size_le_self', *]

theorem sq_le_of_le {x S : ℕ} (h : x ≤ S) : x ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left h 2

/-- The size of the front's parameters bounds each of them. -/
theorem frontSize_ge (s : Params) :
    s.d + 1 ≤ frontSize s ∧ s.E + 1 ≤ frontSize s ∧ s.M + 1 ≤ frontSize s ∧ s.prec + 1 ≤ frontSize s ∧
      s.b + 1 ≤ frontSize s ∧ s.wf + 1 ≤ frontSize s := by
  unfold frontSize; omega

/-- **The floor output words** (uniform program; interface `frontF_twin'` with `fArgs = frontArgs`). -/
theorem frontF_twin' : ∃ (T : LProg) (C : ℕ), ∀ (s : Params) (base : ℕ),
    IsTwin T 8 (fun xs _ => xs = fArgs s base) (fun _ _ => encWords (s.d + 1) (s.F base))
      (fun _ => C * (frontSize s + 1) ^ 8)
      (fun _ => (base + C * (frontSize s + 1) ^ 8).size + C * (frontSize s + 1)) := by
  obtain ⟨TL, CL, hL⟩ := GateTwin.wcircLets_twin
  obtain ⟨TO, CO, hO⟩ := TwinLX.TW9.lprogOut_twin_of TwinLX.TW19.lletsProg_twin TwinLX.TW19.lletsReg_twin
  refine ⟨frontFP TL TO, 1000 + 1000 * CL + 1000 * CO, fun s base => ?_⟩
  obtain ⟨d, Q, E, M, prec, b, wf⟩ := s
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := frontSize_ge ⟨d, Q, E, M, prec, b, wf⟩
  simp only at g1 g2 g3 g4 g5 g6
  set F := frontSize ⟨d, Q, E, M, prec, b, wf⟩ with hF
  set S := F + 1 with hS
  set K := 1000 + 1000 * CL + 1000 * CO with hK
  have hS1 : 1 ≤ S := by omega
  have hS24 : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by norm_num)
  have hS48 : S ^ 4 ≤ S ^ 8 := Nat.pow_le_pow_right hS1 (by norm_num)
  have hS12 : S ≤ S ^ 2 := Nat.le_self_pow (by norm_num) S
  have hK8 : K * S ^ 8 ≥ 1000 * S ^ 4 + 1000 * (CL * S ^ 4) + 1000 * (CO * S ^ 4) := by
    have : K * S ^ 4 ≤ K * S ^ 8 := Nat.mul_le_mul_left _ hS48
    have e : K * S ^ 4 = 1000 * S ^ 4 + 1000 * (CL * S ^ 4) + 1000 * (CO * S ^ 4) := by rw [hK]; ring
    omega
  have hws : (frontFFull TL TO).WS 8 := by
    obtain ⟨W0, h0, -⟩ := frontF_PT hL hO 0 0 0 0 0 0 1 0
      ((0 + (2 * 0 * 1 + (WiredTerminalFloor.code 0 0 0 1).length) +
        3 * (WiredTerminalFloor.code 0 0 0 1).length + 2 * 0 * 1 + 2 * (0 + 1) * 1 + 3 * 0 + 3).size + CL + CO + 100)
      le_rfl (by unfold fB; omega) (by omega) (by omega) (by simp) (by omega)
    exact h0.ws
  rcases Nat.eq_zero_or_pos wf with rfl | hw
  · refine TW5.weaken (PT.ite_neg (c := .var 6) (p := frontFFull TL TO) (by simp [Atom.WS]) hws
      (by simp [fArgs, Atom.ev]) (PT.skip (X := fArgs ⟨d, Q, E, M, prec, b, 0⟩ base) (P := fun _ => True)))
      (fun _ _ _ hx => ⟨hx, trivial⟩) (fun _ _ _ _ => (frontF_zero _ base rfl).symm) (fun _ _ _ _ => ?_)
      (fun _ _ _ _ => Nat.zero_le _)
    have : 1 ≤ K * S ^ 8 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  · -- the code length
    have hcl : (encGtL (WiredTerminalFloor.code d Q E wf)).length ≤
        CL * (2 * d + (fenc d Q E).length + 1) * (wf + 1) ^ 2 := by
      have := IsTwin.out_len_le (hL wf (2 * d) (WiredTerminalFloor.block d Q E) 0) _
        ⟨[], TwinLX.encLEs ((WiredTerminalFloor.block d Q E).map Refined.LX.LE.e)⟩ rfl
        ⟨rfl, ⟨by simp, fun j hj => by simp⟩, (WiredTerminalFloor.valid d Q E).letsOK, hw⟩
      rwa [fenc_eq] at this
    rw [encGtL_length] at hcl
    have hf := fenc_length_le d Q E
    have hd2 : (d + 1) ^ 2 ≤ S ^ 2 := sq_le_of_le (by omega)
    have hw2 : (wf + 1) ^ 2 ≤ S ^ 2 := sq_le_of_le (by omega)
    have hdw : (d + 1) * wf ≤ S ^ 2 := by
      have := Nat.mul_le_mul (show d + 1 ≤ S by omega) (show wf ≤ S by omega); nlinarith
    have hTL : CL * (2 * d + (fenc d Q E).length + 1) * (wf + 1) ^ 2 ≤ 103 * (CL * S ^ 4) := by
      have : 2 * d + (fenc d Q E).length + 1 ≤ 103 * S ^ 2 := by nlinarith
      calc CL * (2 * d + (fenc d Q E).length + 1) * (wf + 1) ^ 2 ≤ CL * (103 * S ^ 2) * S ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ this) hw2
        _ = 103 * (CL * S ^ 4) := by ring
    have hTO : CO * (2 * d + (fenc d Q E).length + (d + 1) * wf + 1) * (wf + 1) ^ 2 ≤ 104 * (CO * S ^ 4) := by
      have : 2 * d + (fenc d Q E).length + (d + 1) * wf + 1 ≤ 104 * S ^ 2 := by nlinarith
      calc CO * (2 * d + (fenc d Q E).length + (d + 1) * wf + 1) * (wf + 1) ^ 2 ≤ CO * (104 * S ^ 2) * S ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ this) hw2
        _ = 104 * (CO * S ^ 4) := by ring
    have hpairs : 2 + (d + 1) * (2 + wf * 7 + 2) ≤ 13 * S ^ 2 := by nlinarith
    have h2dw : 2 * d * wf ≤ 2 * S ^ 2 := by
      have : d * wf ≤ S ^ 2 := le_trans (Nat.mul_le_mul_right _ (by omega)) hdw
      calc 2 * d * wf = 2 * (d * wf) := by ring
        _ ≤ 2 * S ^ 2 := by omega
    have h2dw' : 2 * (d + 1) * wf ≤ 2 * S ^ 2 := by
      calc 2 * (d + 1) * wf = 2 * ((d + 1) * wf) := by ring
        _ ≤ 2 * S ^ 2 := by omega
    have hcl' : (WiredTerminalFloor.code d Q E wf).length ≤ 103 * (CL * S ^ 4) := by omega
    have hbigK : 0 + (2 * d * wf + (WiredTerminalFloor.code d Q E wf).length) +
        3 * (WiredTerminalFloor.code d Q E wf).length + 2 * d * wf + 2 * (d + 1) * wf + 3 * d + 3 ≤ K * S ^ 8 := by
      omega
    set BF := (base + K * S ^ 8).size + K * S with hBF
    have hKS : CL + CO + 4 * d + 2 * E + 8 + 2 ≤ K * S := by
      have e : K * S = 1000 * S + 1000 * (CL * S) + 1000 * (CO * S) := by rw [hK]; ring
      have h1 : CL ≤ CL * S := Nat.le_mul_of_pos_right _ hS1
      have h2 : CO ≤ CO * S := Nat.le_mul_of_pos_right _ hS1
      omega
    obtain ⟨W, hPT, hWle⟩ := frontF_PT hL hO d Q E M prec b wf base BF hw
      (by unfold fB; omega) (by omega) (by omega)
      (by have := size_le_self (3 * d + 1); omega)
      (by
        have := size_mono (show base + (2 * d * wf + (WiredTerminalFloor.code d Q E wf).length) +
          3 * (WiredTerminalFloor.code d Q E wf).length + 2 * d * wf + 2 * (d + 1) * wf + 3 * d + 3 ≤
            base + K * S ^ 8 by omega)
        omega)
    refine TW5.weaken (PT.ite_pos (c := .var 6) (q := .skip) (by simp [Atom.WS]) trivial
      (by simp [fArgs, Atom.ev]; omega) hPT) (fun _ _ _ hx => ⟨hx, trivial⟩) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
    have : 3 * (WiredTerminalFloor.code d Q E wf).length ≤ 103 * (CL * S ^ 4) := le_trans hcl hTL
    show 1 + W ≤ K * S ^ 8
    omega

end FrontW5r

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
