import LinearQuerySynthesis.Consistency.TerminalRows.W5an.G3eLib
set_option autoImplicit false

/-!
`S3` runs after the stack twin's output `encGtL code ++ encL out` was copied to the heap at `h3`.
Parameters `[K₁, K₂, flag, base₇, len3, h3]`. It writes the stack gates (copied from the heap),
the mask (G0 `mask_twin`) and the output pins (G0 `affine_twin`, `base₈ = base₇ + |code|`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermAsm

open IBC IBC.LP IBC.LP.TW5 TwinRC GuardTwin

/-- Stage 3, at the parameters `[K₁, K₂, flag, base₇, len3, h3]`. -/
def S3 (TM TA : LProg) : LProg :=
  .bind .add (.var 0) (.var 1) <|
  .bind .sub (.var 4) (.var 6) <|
  .bind .add (.var 5) (.var 7) <|
  .bind .div (.var 7) (.lit 3) <|
  .bind .add (.var 3) (.var 9) <|
  .seq (outHP.call 2 11 [.var 5, .var 7])
    (.seq (TM.call 3 11 [.var 2, .var 8, .var 6]) (TA.call 3 11 [.var 10, .lit 1, .var 6]))

theorem st3 {TM TA : LProg} {cM cA : ℕ}
    (hM : ∀ (flag : ℕ) (ps : List ℕ) (a : ℕ),
      IsTwin TM 3 (fun xs m => xs = [(flag : ℤ), (a : ℤ), (ps.length : ℤ)] ∧ HeapAt m a (encL ps))
        (fun _ _ => encGtL (ps.map (SLC.Gt.and flag))) (fun _ => cM * (ps.length + 1)) (fun _ => cM))
    (hA : ∀ (a s m : ℕ), IsTwin TA 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i)) (fun _ => cA * (m + 1))
      (fun _ => (a + s * m).size + cA))
    (k1 k2 fl b7 h3 : ℕ) (code : List SLC.Gt) (out : List ℕ) (hout : out.length = k1 + k2)
    (Q : Mem → Prop) (hQ : HS Q) (Bf : ℕ) (hBM : cM ≤ Bf)
    (hBA : (b7 + code.length + 1 * (k1 + k2)).size + cA ≤ Bf) (hB1 : 1 ≤ Bf) :
    PT (S3 TM TA) [(k1 : ℤ), (k2 : ℤ), (fl : ℤ), (b7 : ℤ), ((encGtL code ++ encL out).length : ℤ), (h3 : ℤ)]
      (fun m => Q m ∧ HeapAt m h3 (encGtL code ++ encL out))
      (encGtL code ++ (encGtL (RecordWordMask.gates fl out) ++
        encL (RecordWordMask.pins (b7 + code.length) out.length)))
      (7 + 21 * code.length + (cM + cA) * (k1 + k2 + 1)) Bf := by
  have hS : HS (fun m => Q m ∧ HeapAt m h3 (encGtL code ++ encL out)) := hs_and hQ (hs_heapAt _ _)
  have hlen : (encGtL code ++ encL out).length = 3 * code.length + (k1 + k2) := by
    rw [List.length_append, encGtL_length, encL_length, hout]
  have hH : ∀ m : Mem, Q m ∧ HeapAt m h3 (encGtL code ++ encL out) →
      h3 + (3 * code.length + (k1 + k2)) ≤ m.heap.length := by
    intro m hm; have := hm.2.1; rw [hlen] at this; exact this
  have hb8 : b7 + code.length < 2 ^ Bf := by
    have := lt_pow_of_size_le (le_trans (Nat.le_add_right _ _) hBA)
    omega
  refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + ((7 * (encGtL code).length + 2) +
    (cM * (out.length + 1) + cA * (k1 + k2 + 1)))))))) ?_ ?_ le_rfl
  · refine pt_bindH (x := k1 + k2) .add (.var 0) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp [Atom.ev, Op.app]) (fun m hm => by have := hH m hm; omega) ?_
    refine pt_bindH (x := 3 * code.length) .sub (.var 4) (.var 6) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
            List.getD_cons_zero, hlen]; push_cast; ring)
      (fun m hm => by have := hH m hm; omega) ?_
    refine pt_bindH (x := h3 + 3 * code.length) .add (.var 5) (.var 7) (by simp [Atom.WS])
      (by simp [Atom.WS])
      (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
            List.getD_cons_zero]; push_cast; ring)
      (fun m hm => by have := hH m hm; omega) ?_
    refine pt_bindH (x := code.length) .div (.var 7) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
            List.getD_cons_zero]; push_cast; omega)
      (fun m hm => by have := hH m hm; omega) ?_
    refine pt_bindB (x := b7 + code.length) .add (.var 3) (.var 9) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
            List.getD_cons_zero]; push_cast; ring) hb8 ?_
    refine pt_eq (o := encGtL code ++ (encGtL (out.map (SLC.Gt.and fl)) ++
      encL ((List.range (k1 + k2)).map fun i => b7 + code.length + 1 * i)))
      (pt_seqB hS ?_ (pt_seqB hS ?_ ?_)) ?_
    · refine pt_callB (outH_twin (encGtL code) h3) [.var 5, .var 7] rfl (by simp) ?_ ?_ le_rfl (Nat.zero_le _) ?_
      · simp [Atom.WS]
      · intro m hm
        exact ⟨by simp [argVals, Atom.ev, encGtL_length], heapAt_take hm.2⟩
      · exact argsLmax_le _ _ (by simp [Atom.lmax])
    · refine pt_callB (hM fl out (h3 + 3 * code.length)) [.var 2, .var 8, .var 6] rfl (by simp) ?_ ?_ le_rfl hBM ?_
      · simp [Atom.WS]
      · intro m hm
        refine ⟨by simp [argVals, Atom.ev, hout], ?_⟩
        have := heapAt_drop hm.2
        rwa [encGtL_length] at this
      · exact argsLmax_le _ _ (by simp [Atom.lmax])
    · refine pt_callB (hA (b7 + code.length) 1 (k1 + k2)) [.var 10, .lit 1, .var 6] rfl (by simp) ?_ ?_ le_rfl hBA ?_
      · simp [Atom.WS]
      · intro m hm
        simp [argVals, Atom.ev]
      · refine argsLmax_le _ _ ?_
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> simp [Atom.lmax, hB1]
    · simp [RecordWordMask.gates, RecordWordMask.pins, hout]
  · rw [encGtL_length, hout]
    ring_nf
    omega

end TermAsm

end RandomSubcubic

end LinearQuerySynthesis
