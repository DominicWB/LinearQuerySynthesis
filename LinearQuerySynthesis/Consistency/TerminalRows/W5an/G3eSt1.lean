import LinearQuerySynthesis.Consistency.TerminalRows.W5an.G3eSt2
set_option autoImplicit false

/-!
`S1` runs after the prefix twin's output `recL … ++ encGtL pre` (e1) was copied to the heap at `h1`.
Parameters: `termArgs` (levels `0..8`), then `len1, h1 + len1, h1`. It reads the record (flag, tag-test
outputs, `base₆`, the three pin-list lengths), writes the prefix gates (copied from the heap), runs the
selection twin (e2) at `base₆` and `jP` under a copy to the heap, then stage 2.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermAsm

open IBC IBC.LP IBC.LP.TW5 TwinRC GuardTwin TermTwin

/-- The record of e1 (`TermTwin.preRec`), for any values. -/
def recL (fl q1 q2 b6 : ℕ) (jP tP nP : List ℕ) : List ℤ :=
  [(fl : ℤ), (q1 : ℤ), (q2 : ℤ), (b6 : ℤ), (jP.length : ℤ), (tP.length : ℤ), (nP.length : ℤ)] ++
    (encL jP ++ (encL tP ++ encL nP))

theorem recL_length (fl q1 q2 b6 : ℕ) (jP tP nP : List ℕ) :
    (recL fl q1 q2 b6 jP tP nP).length = 7 + jP.length + tP.length + nP.length := by
  simp [recL, encL_length]; omega

/-- The pieces of the copied record. -/
theorem heap_rec {m : Mem} {h1 fl q1 q2 b6 : ℕ} {jP tP nP : List ℕ} {pre : List SLC.Gt}
    (H : HeapAt m h1 (recL fl q1 q2 b6 jP tP nP ++ encGtL pre)) :
    HeapAt m (h1 + 7) (encL jP) ∧ HeapAt m (h1 + 7 + jP.length) (encL tP) ∧
      HeapAt m (h1 + 7 + jP.length + tP.length) (encL nP) ∧
      HeapAt m (h1 + 7 + jP.length + tP.length + nP.length) (encGtL pre) := by
  have hr := heapAt_take H
  have hc := heapAt_drop H
  rw [recL_length] at hc
  unfold recL at hr
  have a1 := heapAt_drop hr
  simp only [List.length_cons, List.length_nil] at a1
  have hJ := heapAt_take a1
  have a2 := heapAt_drop a1
  rw [encL_length] at a2
  have hT := heapAt_take a2
  have hN := heapAt_drop a2
  rw [encL_length] at hN
  refine ⟨hJ, hT, ?_, ?_⟩
  · simpa [Nat.add_assoc] using hN
  · simpa [Nat.add_assoc] using hc

/-- Reading a cell of a heap-held list. -/
theorem rd {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) (j : ℕ) (hj : j < l.length) {x : ℤ}
    (hx : l.getD j 0 = x) : m.heap.getD (a + j) 0 = x := by
  rw [heapAt_read h hj, hx]

/-- Stage 1. -/
def S1 (T2 T3 TM TA : LProg) : LProg :=
  .hget (.var 11) <|
  .bind .add (.var 11) (.lit 1) <| .hget (.var 13) <|
  .bind .add (.var 11) (.lit 2) <| .hget (.var 15) <|
  .bind .add (.var 11) (.lit 3) <| .hget (.var 17) <|
  .bind .add (.var 11) (.lit 4) <| .hget (.var 19) <|
  .bind .add (.var 11) (.lit 5) <| .hget (.var 21) <|
  .bind .add (.var 11) (.lit 6) <| .hget (.var 23) <|
  .bind .add (.var 11) (.lit 7) <|
  .bind .add (.var 25) (.var 20) <|
  .bind .add (.var 26) (.var 22) <|
  .bind .add (.var 27) (.var 24) <|
  .bind .sub (.var 10) (.var 28) <|
  .seq (outHP.call 2 30 [.var 28, .var 29])
    (matP 30 (shiftP (T2.call 12 30 [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7,
        .var 8, .var 18, .var 25, .var 20]) 30 1)
      ((S2 T3 TM TA).call 19 33 [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8,
        .var 12, .var 14, .var 16, .var 18, .var 26, .var 22, .var 27, .var 24, .var 30, .var 32]))

/-- The selection at `base` with the selector `idx`. -/
abbrev selC (C : OracleRecords.Config) (es : ℕ → ℕ) (base : ℕ) (idx : List ℕ) : WiredChain.Circuit :=
  RecordTerminalColumn.selection (RecordTerminalLeaf.mat C es) (es 0 + 4) (RecordTerminalLeaf.zP C es) base idx

theorem st1 {T2 T3 TM TA : LProg} {c2 j2 c3 j3 cM cA : ℕ}
    (h2g : ∀ (C : OracleRecords.Config) (es : ℕ → ℕ) (base : ℕ) (idx : List ℕ) (aJ : ℕ),
      idx.length = RecordTerminalLeaf.colBits C →
      IsTwin T2 12 (fun xs m => xs = termArgs C es ++ [(base : ℤ), (aJ : ℤ), (idx.length : ℤ)] ∧
          HeapAt m aJ (encL idx))
        (fun _ _ => encGtL (RecordTerminalColumn.selection (RecordTerminalLeaf.mat C es) (es 0 + 4)
            (RecordTerminalLeaf.zP C es) base idx).code ++
          encWords (2 * C.d₀) (RecordTerminalColumn.coord (RecordTerminalColumn.selection
            (RecordTerminalLeaf.mat C es) (es 0 + 4) (RecordTerminalLeaf.zP C es) base idx).out (es 0 + 4)))
        (fun _ => c2 * (termSize C es + 1) ^ j2)
        (fun _ => (base + c2 * (termSize C es + 1) ^ j2).size + c2 * (termSize C es + 1)))
    (h3g : ∀ (C : OracleRecords.Config) (es : ℕ → ℕ) (base z o q₁ q₂ : ℕ) (ps : ℕ → List ℕ)
      (Ts Ns : List ℕ) (aP aT aN : ℕ),
      C.Q = 2 ^ C.prec → (∀ i < 2 * C.d₀, (ps i).length = es 0 + 4) →
      Ts.length = RecordTerminalLeaf.idxW C → Ns.length = RecordTerminalLeaf.idxW C →
      IsTwin T3 19 (fun xs m => xs = termArgs C es ++ [(base : ℤ), (z : ℤ), (o : ℤ), (q₁ : ℤ), (q₂ : ℤ),
            (aP : ℤ), (aT : ℤ), (Ts.length : ℤ), (aN : ℤ), (Ns.length : ℤ)] ∧
          HeapAt m aP (encWords (2 * C.d₀) ps) ∧ HeapAt m aT (encL Ts) ∧ HeapAt m aN (encL Ns))
        (fun _ _ => encCirc (RecordTerminalStack.circuit (RecordTerminalLeaf.prm C es)
          (RecordTerminalLeaf.fexp C) C.K₁ C.K₂ base z o q₁ q₂ ps Ts Ns))
        (fun _ => c3 * (termSize C es + 1) ^ j3)
        (fun _ => (base + c3 * (termSize C es + 1) ^ j3).size + c3 * (termSize C es + 1)))
    (hM : ∀ (flag : ℕ) (ps : List ℕ) (a : ℕ),
      IsTwin TM 3 (fun xs m => xs = [(flag : ℤ), (a : ℤ), (ps.length : ℤ)] ∧ HeapAt m a (encL ps))
        (fun _ _ => encGtL (ps.map (SLC.Gt.and flag))) (fun _ => cM * (ps.length + 1)) (fun _ => cM))
    (hA : ∀ (a s m : ℕ), IsTwin TA 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i)) (fun _ => cA * (m + 1))
      (fun _ => (a + s * m).size + cA))
    (C : OracleRecords.Config) (es : ℕ → ℕ) (hQ : C.Q = 2 ^ C.prec)
    (fl q1 q2 b6 h1 : ℕ) (jP tP nP : List ℕ) (pre : List SLC.Gt)
    (hj : jP.length = RecordTerminalLeaf.colBits C) (ht : tP.length = RecordTerminalLeaf.idxW C)
    (hn : nP.length = RecordTerminalLeaf.idxW C) (Bf : ℕ)
    (hB2 : (b6 + c2 * (termSize C es + 1) ^ j2).size + c2 * (termSize C es + 1) ≤ Bf)
    (hB3 : (b6 + (selC C es b6 jP).code.length + c3 * (termSize C es + 1) ^ j3).size +
      c3 * (termSize C es + 1) ≤ Bf)
    (hBM : cM ≤ Bf) (hB1 : 1 ≤ Bf)
    (hBA : (b6 + (selC C es b6 jP).code.length +
      (stk C es (b6 + (selC C es b6 jP).code.length) q1 q2
        (RecordTerminalColumn.coord (selC C es b6 jP).out (es 0 + 4)) tP nP).code.length +
      1 * (C.K₁ + C.K₂)).size + cA ≤ Bf) :
    PT (S1 T2 T3 TM TA) (termArgs C es ++ [((recL fl q1 q2 b6 jP tP nP ++ encGtL pre).length : ℤ),
        ((h1 + (recL fl q1 q2 b6 jP tP nP ++ encGtL pre).length : ℕ) : ℤ), (h1 : ℤ)])
      (fun m => True ∧ HeapAt m h1 (recL fl q1 q2 b6 jP tP nP ++ encGtL pre))
      (encGtL pre ++ (encGtL (selC C es b6 jP).code ++
        (encGtL (stk C es (b6 + (selC C es b6 jP).code.length) q1 q2
            (RecordTerminalColumn.coord (selC C es b6 jP).out (es 0 + 4)) tP nP).code ++
          (encGtL (RecordWordMask.gates fl (stk C es (b6 + (selC C es b6 jP).code.length) q1 q2
            (RecordTerminalColumn.coord (selC C es b6 jP).out (es 0 + 4)) tP nP).out) ++
            encL (RecordWordMask.pins (b6 + (selC C es b6 jP).code.length +
              (stk C es (b6 + (selC C es b6 jP).code.length) q1 q2
                (RecordTerminalColumn.coord (selC C es b6 jP).out (es 0 + 4)) tP nP).code.length)
              (stk C es (b6 + (selC C es b6 jP).code.length) q1 q2
                (RecordTerminalColumn.coord (selC C es b6 jP).out (es 0 + 4)) tP nP).out.length)))))
      (25 + (7 * (encGtL pre).length + 2) + (c2 * (termSize C es + 1) ^ j2 +
        7 * (encGtL (selC C es b6 jP).code ++ encWords (2 * C.d₀)
          (RecordTerminalColumn.coord (selC C es b6 jP).out (es 0 + 4))).length +
        (7 + (7 * (encGtL (selC C es b6 jP).code).length + 2) + (c3 * (termSize C es + 1) ^ j3 +
          7 * (encCirc (stk C es (b6 + (selC C es b6 jP).code.length) q1 q2
            (RecordTerminalColumn.coord (selC C es b6 jP).out (es 0 + 4)) tP nP)).length +
          (7 + 21 * (stk C es (b6 + (selC C es b6 jP).code.length) q1 q2
            (RecordTerminalColumn.coord (selC C es b6 jP).out (es 0 + 4)) tP nP).code.length +
            (cM + cA) * (C.K₁ + C.K₂ + 1)) + 10)) + 10))
      Bf := by
  set R := recL fl q1 q2 b6 jP tP nP with hR
  set S := selC C es b6 jP with hS
  set ps := RecordTerminalColumn.coord S.out (es 0 + 4) with hps
  set o2 := encGtL S.code ++ encWords (2 * C.d₀) ps with ho2
  set K := stk C es (b6 + S.code.length) q1 q2 ps tP nP with hK
  have hQS : HS (fun m => True ∧ HeapAt m h1 (R ++ encGtL pre)) := hs_and hs_true (hs_heapAt _ _)
  have hlen : (R ++ encGtL pre).length = 7 + jP.length + tP.length + nP.length + 3 * pre.length := by
    rw [List.length_append, hR, recL_length, encGtL_length]
  have hH : ∀ m : Mem, True ∧ HeapAt m h1 (R ++ encGtL pre) →
      h1 + (7 + jP.length + tP.length + nP.length + 3 * pre.length) ≤ m.heap.length := by
    intro m hm; have := hm.2.1; rw [hlen] at this; exact this
  have hcell : ∀ (j : ℕ) (x : ℤ), j < 7 → R.getD j 0 = x → ∀ m : Mem, True ∧ HeapAt m h1 (R ++ encGtL pre) →
      m.heap.getD (h1 + j) 0 = x ∧ h1 + j < m.heap.length := by
    intro j x hj hx m hm
    have hjl : j < (R ++ encGtL pre).length := by rw [hlen]; omega
    refine ⟨rd hm.2 j hjl ?_, ?_⟩
    · rw [getD_append_lt (by rw [hR, recL_length]; omega), hx]
    · have := hH m hm; omega
  have hpsl : ∀ i < 2 * C.d₀, (ps i).length = es 0 + 4 := fun i _ => by simp [hps, RecordTerminalColumn.coord]
  refine pt_mono (W := 2 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 +
    (1 + (1 + (1 + (1 + (1 + ((7 * (encGtL pre).length + 2) + (c2 * (termSize C es + 1) ^ j2 +
      7 * o2.length +
      (7 + (7 * (encGtL S.code).length + 2) + (c3 * (termSize C es + 1) ^ j3 + 7 * (encCirc K).length +
        (7 + 21 * K.code.length + (cM + cA) * (C.K₁ + C.K₂ + 1)) + 10)) + 10)))))))))))))))))))) ?_
    (le_of_eq (by ring)) le_rfl
  -- the seven cells of the record
  refine pt_hgetN (x := (fl : ℤ)) (adr := h1 + 0) (.var 11) (by simp [Atom.WS, termArgs]) rfl
    (hcell 0 _ (by omega) (by simp [hR, recL])) ?_
  refine pt_bindH (x := h1 + 1) .add (.var 11) (.lit 1) (by simp [Atom.WS, termArgs]) (by simp [Atom.WS])
    (by simp [Atom.ev, Op.app, termArgs]) (fun m hm => by have := hH m hm; omega) ?_
  refine pt_hgetN (x := (q1 : ℤ)) (adr := h1 + 1) (.var 13) (by simp [Atom.WS, termArgs]) rfl
    (hcell 1 _ (by omega) (by simp [hR, recL])) ?_
  refine pt_bindH (x := h1 + 2) .add (.var 11) (.lit 2) (by simp [Atom.WS, termArgs]) (by simp [Atom.WS])
    (by simp [Atom.ev, Op.app, termArgs]) (fun m hm => by have := hH m hm; omega) ?_
  refine pt_hgetN (x := (q2 : ℤ)) (adr := h1 + 2) (.var 15) (by simp [Atom.WS, termArgs]) rfl
    (hcell 2 _ (by omega) (by simp [hR, recL])) ?_
  refine pt_bindH (x := h1 + 3) .add (.var 11) (.lit 3) (by simp [Atom.WS, termArgs]) (by simp [Atom.WS])
    (by simp [Atom.ev, Op.app, termArgs]) (fun m hm => by have := hH m hm; omega) ?_
  refine pt_hgetN (x := (b6 : ℤ)) (adr := h1 + 3) (.var 17) (by simp [Atom.WS, termArgs]) rfl
    (hcell 3 _ (by omega) (by simp [hR, recL])) ?_
  refine pt_bindH (x := h1 + 4) .add (.var 11) (.lit 4) (by simp [Atom.WS, termArgs]) (by simp [Atom.WS])
    (by simp [Atom.ev, Op.app, termArgs]) (fun m hm => by have := hH m hm; omega) ?_
  refine pt_hgetN (x := (jP.length : ℤ)) (adr := h1 + 4) (.var 19) (by simp [Atom.WS, termArgs]) rfl
    (hcell 4 _ (by omega) (by simp [hR, recL])) ?_
  refine pt_bindH (x := h1 + 5) .add (.var 11) (.lit 5) (by simp [Atom.WS, termArgs]) (by simp [Atom.WS])
    (by simp [Atom.ev, Op.app, termArgs]) (fun m hm => by have := hH m hm; omega) ?_
  refine pt_hgetN (x := (tP.length : ℤ)) (adr := h1 + 5) (.var 21) (by simp [Atom.WS, termArgs]) rfl
    (hcell 5 _ (by omega) (by simp [hR, recL])) ?_
  refine pt_bindH (x := h1 + 6) .add (.var 11) (.lit 6) (by simp [Atom.WS, termArgs]) (by simp [Atom.WS])
    (by simp [Atom.ev, Op.app, termArgs]) (fun m hm => by have := hH m hm; omega) ?_
  refine pt_hgetN (x := (nP.length : ℤ)) (adr := h1 + 6) (.var 23) (by simp [Atom.WS, termArgs]) rfl
    (hcell 6 _ (by omega) (by simp [hR, recL])) ?_
  -- addresses of the pin lists and of the prefix gates
  refine pt_bindH (x := h1 + 7) .add (.var 11) (.lit 7) (by simp [Atom.WS, termArgs]) (by simp [Atom.WS])
    (by simp [Atom.ev, Op.app, termArgs]) (fun m hm => by have := hH m hm; omega) ?_
  refine pt_bindH (x := h1 + 7 + jP.length) .add (.var 25) (.var 20) (by simp [Atom.WS, termArgs])
    (by simp [Atom.WS, termArgs]) (by simp [Atom.ev, Op.app, termArgs])
    (fun m hm => by have := hH m hm; omega) ?_
  refine pt_bindH (x := h1 + 7 + jP.length + tP.length) .add (.var 26) (.var 22)
    (by simp [Atom.WS, termArgs]) (by simp [Atom.WS, termArgs]) (by simp [Atom.ev, Op.app, termArgs])
    (fun m hm => by have := hH m hm; omega) ?_
  refine pt_bindH (x := h1 + 7 + jP.length + tP.length + nP.length) .add (.var 27) (.var 24)
    (by simp [Atom.WS, termArgs]) (by simp [Atom.WS, termArgs]) (by simp [Atom.ev, Op.app, termArgs])
    (fun m hm => by have := hH m hm; omega) ?_
  refine pt_bindH (x := 3 * pre.length) .sub (.var 10) (.var 28)
    (by simp [Atom.WS, termArgs]) (by simp [Atom.WS, termArgs])
    (by simp only [Atom.ev, Op.app, termArgs, List.cons_append, List.nil_append, List.getD_cons_succ,
          List.getD_cons_zero, hlen]; push_cast; ring)
    (fun m hm => by have := hH m hm; omega) ?_
  refine pt_seqB hQS ?_ ?_
  · refine pt_callB (outH_twin (encGtL pre) (h1 + 7 + jP.length + tP.length + nP.length))
      [.var 28, .var 29] rfl (by simp [termArgs]) ?_ ?_ le_rfl (Nat.zero_le _) ?_
    · simp [Atom.WS, termArgs]
    · intro m hm
      exact ⟨by simp [argVals, Atom.ev, termArgs, encGtL_length], (heap_rec hm.2).2.2.2⟩
    · exact argsLmax_le _ _ (by simp [Atom.lmax])
  · refine pt_matB (by simp [termArgs]) hQS ?_ ?_
    · refine pt_callB (h2g C es b6 jP (h1 + 7) hj) _ rfl (by simp [termArgs]) ?_ ?_ le_rfl hB2 ?_
      · simp [Atom.WS, termArgs]
      · intro m hm
        exact ⟨by simp [argVals, Atom.ev, termArgs], (heap_rec hm.2).1⟩
      · exact argsLmax_le _ _ (by simp [Atom.lmax])
    · intro h2
      refine pt_callB (st2 h3g hM hA C es hQ fl q1 q2 b6 (h1 + 7 + jP.length) (h1 + 7 + jP.length + tP.length)
        h2 S.code ps tP nP hpsl ht hn (fun m => (True ∧ HeapAt m h1 (R ++ encGtL pre)) ∧ HeapAt m h2 o2)
        (hs_and hQS (hs_heapAt h2 o2)) ?_ Bf hB3 hBM hB1 hBA)
        _ rfl (by simp [termArgs]) ?_ ?_ le_rfl le_rfl ?_
      · intro m hm
        exact ⟨hm.2, (heap_rec hm.1.2).2.1, (heap_rec hm.1.2).2.2.1⟩
      · simp [Atom.WS, termArgs]
      · intro m hm
        exact ⟨by simp [argVals, Atom.ev, termArgs, ho2], hm⟩
      · exact argsLmax_le _ _ (by simp [Atom.lmax])

end TermAsm

end RandomSubcubic

end LinearQuerySynthesis
