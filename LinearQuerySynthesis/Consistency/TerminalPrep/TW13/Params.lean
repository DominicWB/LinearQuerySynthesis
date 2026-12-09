import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Poly
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
TwinNum's `prmV_twin` writes all scalars of the chain (`2 K₁`, `4 qQ`, `5 Kh`, `6 rCh`, `8 d₀`); a
chain copies them to the heap once (`prmA`) and reads a cell (`readA`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

/-- Read cell `j` of a list copied to the heap at `h`. -/
theorem readK {m : Mem} {h : ℕ} {v : List ℤ} (hH : HeapAt m h v) (j : ℕ) (hj : j < v.length) :
    h + j < m.heap.length ∧ m.heap.getD (h + j) 0 = v.getD j 0 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinRC.HeapAt.read, *]

/-- **Read cell `i`** of the list `vP` copied to the heap at `hP` (its address the variable `4`). -/
theorem readA {body : LProg} {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop} {u : List ℤ} {Wb B : ℕ} {hP : ℕ}
    {vP : List ℤ} (ha : xs₀.getD 4 0 = (hP : ℤ)) (hk4 : 4 < k) (hQH : ∀ m, Q m → HeapAt m hP vP)
    (i : ℕ) (hi : i < vP.length)
    (hbody : IsTwin body (k + 1 + 1) (fun ys m => ys = (xs₀ ++ [((hP + i : ℕ) : ℤ)]) ++ [vP.getD i 0] ∧ Q m)
      (fun _ _ => u) (fun _ => Wb) (fun _ => B))
    (hk : xs₀.length = k := by rfl) :
    IsTwin (.bind .add (.var 4) (.lit i) (.hget (.var k) body)) k (fun xs m => xs = xs₀ ∧ Q m)
      (fun _ _ => u) (fun _ => 1 + (2 + Wb)) (fun _ => B) :=
  bind_K hk .add (show (Atom.var 4).WS k from hk4) trivial (x := ((hP + i : ℕ) : ℤ))
    (by show xs₀.getD 4 0 + (i : ℤ) = _; rw [ha]; push_cast; ring)
    (fun _ m _ hq hM => heapAt_addr (hQH m hq) hi hM)
    (hget_K (by simp [hk]) (show (Atom.var k).WS (k + 1) by simp [Atom.WS]) (A := hP + i)
      (by simp only [Atom.ev]; rw [getD_snoc_len hk.symm]; omega)
      (fun m hq => readK (hQH m hq) i hi) hbody)

theorem prmV_length (n p : ℕ) : 21 ≤ (prmV n p).length := by simp [prmV]

theorem prmV_q (n p : ℕ) : (prmV n p).getD 4 0 = (Prm.qQ n p : ℤ) := by simp [prmV]
theorem prmV_Kh (n p : ℕ) : (prmV n p).getD 5 0 = (Prm.Kh n p : ℤ) := by simp [prmV]
theorem prmV_r (n p : ℕ) : (prmV n p).getD 6 0 = (rCh n p : ℤ) := by simp [prmV]

/-- The linear envelopes of the scalars (the package's `GateX`, `LinW`, `CountE`). -/
theorem scal_le (n p : ℕ) :
    Prm.K₁ n p ≤ 195 * (n + p + 1) ∧ Prm.qQ n p ≤ 748 * (n + p + 1) ∧ Prm.Kh n p ≤ 748 * (n + p + 1) ∧
      rCh n p ≤ 127 * (n + p + 1) ∧ Prm.d₀ n ≤ 256 ∧ 2 ^ Prm.Kh n p ≤ 2 * Prm.qQ n p + 1 := by
  refine ⟨GateX.K₁_le n p, GateX.qQ_le n p, GateX.Kh_le n p, ?_, Elem.d₀_le n, ?_⟩
  · have := rCh_le n p; omega
  · exact Kh_pow_le n p

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
