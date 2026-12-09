import LinearQuerySynthesis.RandomSubcubic.QuantumRegisterSchedule
/-! The ledger for the two output conventions, with the dependence on dimension
and precision separated. V is affine in n and p; Gbit is a constant times
(n+1)^16 for the fixed walk. The cap applies to labelled registers. -/
namespace LinearQuerySynthesis.RandomSubcubic.QuantumRegisterCount
open OracleRecords RecursiveSchedule RecordRoot
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192
def envelope (C₀ n p : ℕ) := 1000000000*(n+1)*((1+V n p)^2+Gbit C₀ n)
theorem growth (C₀ n p : ℕ) : qubits C₀ n p ≤ envelope C₀ n p := by
  unfold qubits Kcap Acap Ground Gscr envelope
  generalize V n p=v
  generalize Gbit C₀ n=g
  ring_nf
  omega

theorem registers (C₀ n p : ℕ) :
    let C := final C₀ n p
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
    let g := ScheduledBank.steps (scheduled C₀ n p) C₀
    Nat.clog 2 (Fintype.card (one C PublicDepth.cutoff g)) ≤ envelope C₀ n p ∧
    Nat.clog 2 (Fintype.card (three C PublicDepth.cutoff g)) ≤ envelope C₀ n p := by
  obtain ⟨u,w⟩ := physical C₀ n p
  exact ⟨u.trans (growth ..),w.trans (growth ..)⟩
end
end LinearQuerySynthesis.RandomSubcubic.QuantumRegisterCount
