import LinearQuerySynthesis.Consistency.TerminalRows.W5ar.StackLen
import LinearQuerySynthesis.Consistency.TerminalRows.W5an.G3eSt3
set_option autoImplicit false

/-!
`S2` runs after the selection twin's output `encGtL code2 ++ encWords (2 d₀) ps` was copied to the
heap at `h2`. Parameters: `termArgs` (levels `0..8`), then `flag, q₁, q₂, base₆, aT, |Ts|, aN, |Ns|,
len2, h2`. It writes the selection gates (copied from the heap), then runs the stack twin (e3) at
`base₇ = base₆ + |code2|` under a copy to the heap, then stage 3.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermAsm

open IBC IBC.LP IBC.LP.TW5 TwinRC GuardTwin TermTwin

/-- The terminal stack at `base`, with the constant pins `0`, `1`. -/
abbrev stk (C : OracleRecords.Config) (es : ℕ → ℕ) (base q1 q2 : ℕ) (ps : ℕ → List ℕ) (Ts Ns : List ℕ) :
    WiredChain.Circuit :=
  RecordTerminalStack.circuit (RecordTerminalLeaf.prm C es) (RecordTerminalLeaf.fexp C) C.K₁ C.K₂ base 0 1
    q1 q2 ps Ts Ns

/-- Stage 2. -/
def S2 (T3 TM TA : LProg) : LProg :=
  .bind .mul (.var 0) (.lit 2) <|
  .bind .add (.var 7) (.lit 4) <|
  .bind .mul (.var 19) (.var 20) <|
  .bind .sub (.var 17) (.var 21) <|
  .bind .add (.var 18) (.var 22) <|
  .bind .div (.var 22) (.lit 3) <|
  .bind .add (.var 12) (.var 24) <|
  .seq (outHP.call 2 26 [.var 18, .var 22])
    (matP 26 (shiftP (T3.call 19 26 [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7,
        .var 8, .var 25, .lit 0, .lit 1, .var 10, .var 11, .var 23, .var 13, .var 14, .var 15, .var 16]) 26 1)
      ((S3 TM TA).call 6 29 [.var 3, .var 4, .var 9, .var 25, .var 26, .var 28]))

theorem st2 {T3 TM TA : LProg} {c3 j3 cM cA : ℕ}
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
    (fl q1 q2 b6 aT aN h2 : ℕ) (code2 : List SLC.Gt) (ps : ℕ → List ℕ) (Ts Ns : List ℕ)
    (hps : ∀ i < 2 * C.d₀, (ps i).length = es 0 + 4) (hTs : Ts.length = RecordTerminalLeaf.idxW C)
    (hNs : Ns.length = RecordTerminalLeaf.idxW C)
    (Q : Mem → Prop) (hQS : HS Q)
    (hQh : ∀ m, Q m → HeapAt m h2 (encGtL code2 ++ encWords (2 * C.d₀) ps) ∧ HeapAt m aT (encL Ts) ∧
      HeapAt m aN (encL Ns))
    (Bf : ℕ)
    (hB3 : (b6 + code2.length + c3 * (termSize C es + 1) ^ j3).size + c3 * (termSize C es + 1) ≤ Bf)
    (hBM : cM ≤ Bf) (hB1 : 1 ≤ Bf)
    (hBA : (b6 + code2.length + (stk C es (b6 + code2.length) q1 q2 ps Ts Ns).code.length +
      1 * (C.K₁ + C.K₂)).size + cA ≤ Bf) :
    PT (S2 T3 TM TA) (termArgs C es ++ [(fl : ℤ), (q1 : ℤ), (q2 : ℤ), (b6 : ℤ), (aT : ℤ), (Ts.length : ℤ),
        (aN : ℤ), (Ns.length : ℤ), ((encGtL code2 ++ encWords (2 * C.d₀) ps).length : ℤ), (h2 : ℤ)]) Q
      (encGtL code2 ++ (encGtL (stk C es (b6 + code2.length) q1 q2 ps Ts Ns).code ++
        (encGtL (RecordWordMask.gates fl (stk C es (b6 + code2.length) q1 q2 ps Ts Ns).out) ++
          encL (RecordWordMask.pins (b6 + code2.length + (stk C es (b6 + code2.length) q1 q2 ps Ts Ns).code.length)
            (stk C es (b6 + code2.length) q1 q2 ps Ts Ns).out.length))))
      (7 + (7 * (encGtL code2).length + 2) + (c3 * (termSize C es + 1) ^ j3 +
        7 * (encCirc (stk C es (b6 + code2.length) q1 q2 ps Ts Ns)).length +
        (7 + 21 * (stk C es (b6 + code2.length) q1 q2 ps Ts Ns).code.length + (cM + cA) * (C.K₁ + C.K₂ + 1)) + 10))
      Bf := by
  set K := stk C es (b6 + code2.length) q1 q2 ps Ts Ns with hK
  have hout : K.out.length = C.K₁ + C.K₂ := E3.stack_out_length C es _ _ _ _ _ ps Ts Ns
  have hd : 1 ≤ C.d₀ := C.positive
  have hwl : (encWords (2 * C.d₀) ps).length = 2 * C.d₀ * (es 0 + 4) := encWords_length _ _ _ hps
  have hlen : (encGtL code2 ++ encWords (2 * C.d₀) ps).length =
      3 * code2.length + 2 * C.d₀ * (es 0 + 4) := by
    rw [List.length_append, encGtL_length, hwl]
  have hH : ∀ m : Mem, Q m → h2 + (3 * code2.length + 2 * C.d₀ * (es 0 + 4)) ≤ m.heap.length := by
    intro m hm; have := (hQh m hm).1.1; rw [hlen] at this; exact this
  have hp1 : 2 * C.d₀ ≤ 2 * C.d₀ * (es 0 + 4) := Nat.le_mul_of_pos_right _ (by omega)
  have hp2 : es 0 + 4 ≤ 2 * C.d₀ * (es 0 + 4) := Nat.le_mul_of_pos_left _ (by omega)
  have hb7 : b6 + code2.length < 2 ^ Bf := by
    have := lt_pow_of_size_le (le_trans (Nat.le_add_right _ _) hB3)
    have e : b6 + code2.length ≤ b6 + code2.length + c3 * (termSize C es + 1) ^ j3 := Nat.le_add_right _ _
    omega
  refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + ((7 * (encGtL code2).length + 2) +
    (c3 * (termSize C es + 1) ^ j3 + 7 * (encCirc K).length +
      (7 + 21 * K.code.length + (cM + cA) * (C.K₁ + C.K₂ + 1)) + 10))))))))) ?_ (by omega) le_rfl
  refine pt_bindH (x := 2 * C.d₀) .mul (.var 0) (.lit 2) (by simp [Atom.WS, termArgs])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app, termArgs]; ring)
    (fun m hm => by have := hH m hm; omega) ?_
  refine pt_bindH (x := es 0 + 4) .add (.var 7) (.lit 4) (by simp [Atom.WS, termArgs])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app, termArgs])
    (fun m hm => by have := hH m hm; omega) ?_
  refine pt_bindH (x := 2 * C.d₀ * (es 0 + 4)) .mul (.var 19) (.var 20) (by simp [Atom.WS, termArgs])
    (by simp [Atom.WS, termArgs]) (by simp [Atom.ev, Op.app, termArgs])
    (fun m hm => by have := hH m hm; omega) ?_
  refine pt_bindH (x := 3 * code2.length) .sub (.var 17) (.var 21) (by simp [Atom.WS, termArgs])
    (by simp [Atom.WS, termArgs]) (by simp [Atom.ev, Op.app, termArgs, hlen])
    (fun m hm => by have := hH m hm; omega) ?_
  refine pt_bindH (x := h2 + 3 * code2.length) .add (.var 18) (.var 22) (by simp [Atom.WS, termArgs])
    (by simp [Atom.WS, termArgs]) (by simp [Atom.ev, Op.app, termArgs])
    (fun m hm => by have := hH m hm; omega) ?_
  refine pt_bindH (x := code2.length) .div (.var 22) (.lit 3) (by simp [Atom.WS, termArgs])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app, termArgs])
    (fun m hm => by have := hH m hm; omega) ?_
  refine pt_bindB (x := b6 + code2.length) .add (.var 12) (.var 24) (by simp [Atom.WS, termArgs])
    (by simp [Atom.WS, termArgs]) (by simp [Atom.ev, Op.app, termArgs]) hb7 ?_
  refine pt_seqB hQS ?_ ?_
  · refine pt_callB (outH_twin (encGtL code2) h2) [.var 18, .var 22] rfl (by simp [termArgs]) ?_ ?_ le_rfl
      (Nat.zero_le _) ?_
    · simp [Atom.WS, termArgs]
    · intro m hm
      exact ⟨by simp [argVals, Atom.ev, termArgs, encGtL_length], heapAt_take (hQh m hm).1⟩
    · exact argsLmax_le _ _ (by simp [Atom.lmax])
  · refine pt_matB (by simp [termArgs]) hQS ?_ ?_
    · refine pt_callB (h3g C es (b6 + code2.length) 0 1 q1 q2 ps Ts Ns (h2 + 3 * code2.length) aT aN hQ hps
        hTs hNs) _ rfl (by simp [termArgs]) ?_ ?_ le_rfl hB3 ?_
      · simp [Atom.WS, termArgs]
      · intro m hm
        obtain ⟨e1, e2, e3⟩ := hQh m hm
        refine ⟨by simp [argVals, Atom.ev, termArgs], ?_, e2, e3⟩
        have := heapAt_drop e1
        rwa [encGtL_length] at this
      · refine argsLmax_le _ _ ?_
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl <;> simp [Atom.lmax, hB1]
    · intro h3
      refine pt_callB (st3 hM hA C.K₁ C.K₂ fl (b6 + code2.length) h3 K.code K.out hout Q hQS Bf hBM hBA hB1)
        [.var 3, .var 4, .var 9, .var 25, .var 26, .var 28] rfl (by simp [termArgs]) ?_ ?_ le_rfl le_rfl ?_
      · simp [Atom.WS, termArgs]
      · intro m hm
        refine ⟨by simp [argVals, Atom.ev, termArgs, encCirc], hm.1, ?_⟩
        exact hm.2
      · exact argsLmax_le _ _ (by simp [Atom.lmax])

end TermAsm

end RandomSubcubic

end LinearQuerySynthesis
