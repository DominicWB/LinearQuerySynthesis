import LinearQuerySynthesis.RandomSubcubic.QuantumRegisterCount
import LinearQuerySynthesis.RandomSubcubic.RecordRootWidth
/-! Instantiation of the physical query-circuit width by an explicit
polynomial. This is the register space of the fixed-matrix model. -/
namespace LinearQuerySynthesis.RandomSubcubic.QuantumRegisterCount
open OracleRecords RecursiveSchedule
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8192

def Kcap (C₀ n p : ℕ) := (2*RecordRoot.V n p+2)+(5*(4*RecordRoot.V n p+16)+2+RecordRoot.Gbit C₀ n)
def qubits (C₀ n p : ℕ) := (131072*n+1)*Kcap C₀ n p + 2*RecordRoot.Acap C₀ n p+4

theorem bound (C₀ n p : ℕ) : publicWidth (final C₀ n p) ≤ qubits C₀ n p := by
  let C := final C₀ n p
  have hj : C.J≤131072*n := PublicDepth.linear n
  have ha : precision n p ≤ RecordRoot.V n p := by
    have H := input_width n p
    have hJ := PublicDepth.linear n
    change PublicDepth.levels n≤131072*n at hJ
    have lg : Nat.clog 2 (PublicDepth.levels n+1)≤PublicDepth.levels n+1 :=
      Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    unfold precision RecordRoot.V
    omega
  have hm := ScheduledBank.wordBits_bound C₀ n
  have hK : AssembledBit.K C ≤ Kcap C₀ n p := by
    change 2*precision n p+2+max (5*RecordPrecision.bits (precision n p)+2) (ScheduledBank.wordBits C₀ n)≤_
    change ScheduledBank.wordBits C₀ n≤RecordRoot.Gbit C₀ n at hm
    unfold RecordPrecision.bits Kcap
    omega
  have a := (RecordRoot.sched_address C₀ n p).1
  have m := Nat.mul_le_mul hj hK
  change AssembledBit.K C+AssembledBit.A C+C.J*AssembledBit.K C+(AssembledBit.A C+1)+3≤_
  change AssembledBit.A C≤RecordRoot.Acap C₀ n p at a
  unfold qubits
  rw [Nat.add_mul,one_mul]; omega

theorem physical (C₀ n p : ℕ) :
    let C := final C₀ n p
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
    let g := ScheduledBank.steps (scheduled C₀ n p) C₀
    Nat.clog 2 (Fintype.card (one C PublicDepth.cutoff g)) ≤ qubits C₀ n p ∧
    Nat.clog 2 (Fintype.card (three C PublicDepth.cutoff g)) ≤ qubits C₀ n p := by
  dsimp only
  let _ : NeZero (final C₀ n p).Q := inferInstanceAs (NeZero (config n p).Q)
  exact ⟨(one_qubits ..).trans (bound C₀ n p),(three_qubits ..).trans (bound C₀ n p)⟩
end
end LinearQuerySynthesis.RandomSubcubic.QuantumRegisterCount
