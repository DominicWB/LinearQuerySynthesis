import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10h.A2
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10g.A1
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10h.EvalA2
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW

/-! Supporting definitions and lemmas (`classicalA2F_of`, `classicalA2F_oracleCircB`). -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace WireB

open SLC SLC.WExp XC Exec Bin

variable {n p r : ℕ}


end WireB

namespace BitEval

open SLC Gen Exec RandomSubcubic Bin

/-- **The classical clauses of Theorem A.2 for any family of circuits, any admissibility predicate and
any queried bit**: if under `Ad` the circuit computes `f`, is well formed, outputs on its last wire and
has a gate, and it satisfies Eq. (A.9) under `Ad` (`n ≥ 1`), then `ClassicalA2F Ad f G`, with the
constant `C_G + 9 (2^51 + C_G + 4)(2^51 + C_G)` (instantiated below by `classicalA2F_oracleCircB`). -/
theorem classicalA2F_of
    (Ad : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → Prop)
    (f : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) →
      (Fin (OW.width n p (RS.rCh n p)) → ZMod 2) → ZMod 2)
    (G : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) →
      BCirc (OW.width n p (RS.rCh n p)))
    (hbit : ∀ (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      Ad n p Uin → ∀ a, (G n p Uin).eval a = f n p Uin a)
    (hwf : ∀ (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      Ad n p Uin → WF (OW.width n p (RS.rCh n p)) (G n p Uin).gates)
    (hout : ∀ (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      Ad n p Uin → (G n p Uin).out = OW.width n p (RS.rCh n p) + (G n p Uin).gates.length - 1)
    (hpos : ∀ (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      Ad n p Uin → 0 < (G n p Uin).gates.length)
    (htab : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      1 ≤ n → Ad n p Uin → (G n p Uin).gates.length ≤ C * IBC.SA2 n p) :
    ClassicalA2F Ad f G := by
  obtain ⟨CG, hCG⟩ := htab
  refine ⟨CG + 9 * (2 ^ 51 + CG + 4) * (2 ^ 51 + CG), fun n p Uin hn hA => ?_⟩
  have hG := hCG n p Uin hn hA
  refine ⟨hbit n p Uin hA, hG.trans (Nat.mul_le_mul_right _ (by omega)), fun a => ?_⟩
  obtain ⟨h1, h2⟩ := evalA2_bound (G n p Uin) hn (hwf n p Uin hA) (hout n p Uin hA) (hpos n p Uin hA)
    CG hG a
  exact ⟨h1.trans (hbit n p Uin hA a), h2.trans (Nat.mul_le_mul_right _ (by omega))⟩


/-- Auxiliary specification `classicalA2F_oracleCircB`. -/
theorem classicalA2F_oracleCircB (T C : ℕ → ℕ → WireB.Slot)
    (vT vC : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) →
      (Fin (OW.width n p (RS.rCh n p)) → ZMod 2) → ℤ)
    (hTs : ∀ n p : ℕ, (T n p).SpecW n p (RS.rCh n p) (vT n p))
    (hCs : ∀ n p : ℕ, (C n p).SpecW n p (RS.rCh n p) (vC n p))
    (hTt : ∃ K : ℕ, ∀ n p : ℕ, 1 ≤ n → (T n p).circ.length ≤ K * IBC.SA2 n p)
    (hCt : ∃ K : ℕ, ∀ n p : ℕ, 1 ≤ n → (C n p).circ.length ≤ K * IBC.SA2 n p)
    (f : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) →
      (Fin (OW.width n p (RS.rCh n p)) → ZMod 2) → ZMod 2)
    (hf : ∀ (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      AddrP.AdmW n p Uin → ∀ a,
        ((vT n p Uin a : ℤ) : ZMod 2) + ((vC n p Uin a : ℤ) : ZMod 2) +
          ((WireRS.GRS n p (RS.rCh n p) Uin a (WireR.outR n p (RS.rCh n p)) : ℤ) : ZMod 2) +
          ((WireQ.GQ n p (RS.rCh n p) Uin a (WireQ.outq n p) : ℤ) : ZMod 2) = f n p Uin a) :
    ClassicalA2F (fun n p => AddrP.AdmW n p) f
      (fun n p Uin => WireB.oracleCircB n p (RS.rCh n p) Uin (T n p) (C n p)) := by
  obtain ⟨K, hK⟩ := WireB.oracleCircB_table T C hTt hCt
  refine classicalA2F_of _ f _ (fun n p Uin hA a => ?_)
    (fun n p Uin hA => WireB.oracleCircB_WF (hTs n p) (hCs n p) hA)
    (fun n p Uin _ => WireB.oracleCircB_out _ _) (fun n p Uin _ => ?_)
    ⟨K, fun n p Uin hn _ => hK n p Uin hn⟩
  · rw [WireB.oracleCircB_eval (hTs n p) (hCs n p) hA a]
    exact hf n p Uin hA a
  · rw [WireB.oracleCircB_length]
    omega


end BitEval

end Refined

end LinearQuerySynthesis
