import LinearQuerySynthesis.Consistency.TerminalRows.W5ar.StkTop
set_option autoImplicit false

/-! Supporting definitions and lemmas (`connSizeW`, `stack_twin_core`, `connSizeW_le`, `stack_twin_of`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace E3

open IBC IBC.LP TW5 ConnTwin TwinRC RecordTerminalFront

/-- **The proposed fit term of the connector**: `connSize` with the phase width `wA` counted by its bit
length (`wA` enters the connector only as a word length and through addresses). -/
def connSizeW (d a Q B K₁ K₂ nT nN wF wA : ℕ) : ℕ := d + a + Q.size + B.size + K₁ + K₂ + nT + nN + wF + wA.size + 1

/-- **The stack twin, generic fit term.** -/
theorem stack_twin_core {σ : Sig} {e : ℕ} (he : 1 ≤ e)
    (hσ : ∀ (C : OracleRecords.Config) (es : ℕ → ℕ), C.Q = 2 ^ C.prec →
      σ C.d₀ (RecordTerminalLeaf.fexp C) C.Q (2 ^ C.Bbits) C.K₁ C.K₂ (RecordTerminalLeaf.idxW C)
        (RecordTerminalLeaf.idxW C) (RecordTerminalLeaf.floorW C es)
        (WiredTerminalPhase.width (es 0 + 3) C.prec C.Bbits) ≤ 2 ^ 20 * (termSize C es + 1) ^ e)
    (hF : ∃ T C, FrontSpec T C) (hFF : ∃ T C, FrontFSpec T C) (hFA : ∃ T C, FrontASpec T C)
    (hC : ∃ T C, ConnSpec σ T C) :
    ∃ (T : LProg) (c j : ℕ), ∀ (C : OracleRecords.Config) (es : ℕ → ℕ)
      (base z o q₁ q₂ : ℕ) (ps : ℕ → List ℕ) (Ts Ns : List ℕ) (aP aT aN : ℕ),
      C.Q = 2 ^ C.prec → (∀ i < 2 * C.d₀, (ps i).length = es 0 + 4) →
      Ts.length = RecordTerminalLeaf.idxW C → Ns.length = RecordTerminalLeaf.idxW C →
      IsTwin T 19 (fun xs m => xs = termArgs C es ++ [(base : ℤ), (z : ℤ), (o : ℤ), (q₁ : ℤ), (q₂ : ℤ),
            (aP : ℤ), (aT : ℤ), (Ts.length : ℤ), (aN : ℤ), (Ns.length : ℤ)] ∧
          HeapAt m aP (encWords (2 * C.d₀) ps) ∧ HeapAt m aT (encL Ts) ∧ HeapAt m aN (encL Ns))
        (fun _ _ => encCirc (RecordTerminalStack.circuit (RecordTerminalLeaf.prm C es)
          (RecordTerminalLeaf.fexp C) C.K₁ C.K₂ base z o q₁ q₂ ps Ts Ns))
        (fun _ => c * (termSize C es + 1) ^ j)
        (fun _ => (base + c * (termSize C es + 1) ^ j).size + c * (termSize C es + 1) ^ e) := by
  obtain ⟨TF, CF, hF⟩ := hF
  obtain ⟨TFF, CFF, hFF⟩ := hFF
  obtain ⟨TFA, CFA, hFA⟩ := hFA
  obtain ⟨TC, CC, hC⟩ := hC
  exact ⟨topP TF TFF TFA TC, 2 ^ 70 * (CF + CFF + CFA + CC + 1), 12,
    fun C es base z o q₁ q₂ ps Ts Ns aP aT aN hQ hps hTs hNs =>
      top_twin he hσ hF hFF hFA hC C es base z o q₁ q₂ ps Ts Ns aP aT aN hQ hps hTs hNs⟩

/-! ### The two fit terms at the stack's arguments -/

theorem connSizeW_le (C : OracleRecords.Config) (es : ℕ → ℕ) (hQ : C.Q = 2 ^ C.prec) :
    connSizeW C.d₀ (RecordTerminalLeaf.fexp C) C.Q (2 ^ C.Bbits) C.K₁ C.K₂ (RecordTerminalLeaf.idxW C)
      (RecordTerminalLeaf.idxW C) (RecordTerminalLeaf.floorW C es)
      (WiredTerminalPhase.width (es 0 + 3) C.prec C.Bbits) ≤ 2 ^ 20 * (termSize C es + 1) ^ 1 := by
  have hts : termSize C es = C.d₀ + C.L + C.Q.size + C.K₁ + C.K₂ + C.prec + C.Bbits + es 0 +
    AssembledBit.W C := rfl
  have hQs : C.Q.size = C.prec + 1 := by rw [hQ]; exact Nat.size_pow
  have hBs : (2 ^ C.Bbits).size = C.Bbits + 1 := Nat.size_pow
  have hcl : Nat.clog 2 (xv C) ≤ C.d₀ + C.prec + 2 := clog_le C hQ
  have e2 : RecordTerminalLeaf.idxW C = (RecordTerminalLeaf.fexp C + 2) * 40 + 2 := rfl
  have e3 : RecordTerminalLeaf.fexp C = C.K₁ + C.K₂ + C.Bbits + Nat.clog 2 (xv C) + 1 := rfl
  have e4 : RecordTerminalLeaf.floorW C es = RecordTerminalLeaf.fexp C + 2 * (es 0 + 3) + 4 := rfl
  have hwA : (WiredTerminalPhase.width (es 0 + 3) C.prec C.Bbits).size ≤ 2 * (termSize C es + 1) + 5 := by
    have hpb := pb_le C es
    have e5 : WiredTerminalPhase.width (es 0 + 3) C.prec C.Bbits =
      2 * (es 0 + 3) + (C.prec + 3) * (C.Bbits + 1) + 10 := rfl
    have hTT : termSize C es + 1 ≤ (termSize C es + 1) * (termSize C es + 1) := Nat.le_mul_self _
    have h1 : termSize C es + 1 < 2 ^ (termSize C es + 1) := Nat.lt_two_pow_self
    have h3 : (termSize C es + 1) * (termSize C es + 1) ≤ 2 ^ (termSize C es + 1) * 2 ^ (termSize C es + 1) :=
      Nat.mul_le_mul h1.le h1.le
    have h4 : 2 ^ (2 * (termSize C es + 1) + 5) = 32 * (2 ^ (termSize C es + 1) * 2 ^ (termSize C es + 1)) := by
      rw [pow_add, two_mul, pow_add]; ring
    have h6 : WiredTerminalPhase.width (es 0 + 3) C.prec C.Bbits < 2 ^ (2 * (termSize C es + 1) + 5) := by
      rw [h4, e5]; omega
    exact Nat.size_le.2 h6
  have e1 : connSizeW C.d₀ (RecordTerminalLeaf.fexp C) C.Q (2 ^ C.Bbits) C.K₁ C.K₂ (RecordTerminalLeaf.idxW C)
      (RecordTerminalLeaf.idxW C) (RecordTerminalLeaf.floorW C es)
      (WiredTerminalPhase.width (es 0 + 3) C.prec C.Bbits) = C.d₀ + RecordTerminalLeaf.fexp C + C.Q.size +
      (2 ^ C.Bbits).size + C.K₁ + C.K₂ + RecordTerminalLeaf.idxW C + RecordTerminalLeaf.idxW C +
      RecordTerminalLeaf.floorW C es + (WiredTerminalPhase.width (es 0 + 3) C.prec C.Bbits).size + 1 := rfl
  rw [e1, pow_one]
  omega


/-! ### Conditional stack twin `stack_twin_of` -/

/-- **Terminal stack twin (`stack_twin_of`)**: derives `stack_twin_statement` from the front statements
and the connector statement with fit term `C * connSizeW` (`connector_twinW'`). -/
theorem stack_twin_of (hF : ∃ T C, FrontSpec T C) (hFF : ∃ T C, FrontFSpec T C) (hFA : ∃ T C, FrontASpec T C)
    (hC : ∃ T C, ConnSpec connSizeW T C) :
    ∃ (T : LProg) (c j : ℕ), ∀ (C : OracleRecords.Config) (es : ℕ → ℕ)
    (base z o q₁ q₂ : ℕ) (ps : ℕ → List ℕ) (Ts Ns : List ℕ) (aP aT aN : ℕ),
    C.Q = 2 ^ C.prec → (∀ i < 2 * C.d₀, (ps i).length = es 0 + 4) →
    Ts.length = RecordTerminalLeaf.idxW C → Ns.length = RecordTerminalLeaf.idxW C →
    IsTwin T 19 (fun xs m => xs = termArgs C es ++ [(base : ℤ), (z : ℤ), (o : ℤ), (q₁ : ℤ), (q₂ : ℤ),
          (aP : ℤ), (aT : ℤ), (Ts.length : ℤ), (aN : ℤ), (Ns.length : ℤ)] ∧
        HeapAt m aP (encWords (2 * C.d₀) ps) ∧ HeapAt m aT (encL Ts) ∧ HeapAt m aN (encL Ns))
      (fun _ _ => encCirc (RecordTerminalStack.circuit (RecordTerminalLeaf.prm C es)
        (RecordTerminalLeaf.fexp C) C.K₁ C.K₂ base z o q₁ q₂ ps Ts Ns))
      (fun _ => c * (termSize C es + 1) ^ j)
      (fun _ => (base + c * (termSize C es + 1) ^ j).size + c * (termSize C es + 1)) := by
  obtain ⟨T, c, j, h⟩ := stack_twin_core le_rfl connSizeW_le hF hFF hFA hC
  exact ⟨T, c, j, fun C es base z o q₁ q₂ ps Ts Ns aP aT aN hQ hps hTs hNs => by
    simpa only [pow_one] using h C es base z o q₁ q₂ ps Ts Ns aP aT aN hQ hps hTs hNs⟩

end E3

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis

