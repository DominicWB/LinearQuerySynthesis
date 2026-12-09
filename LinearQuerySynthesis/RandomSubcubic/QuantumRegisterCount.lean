import LinearQuerySynthesis.RandomSubcubic.JointOutputSchedule
import LinearQuerySynthesis.RandomSubcubic.AssembledBit

/-! Physical label count, including the history-preserving scratch, all
undo-word buffers, the raw query wires, and both three-traversal ancillas.
Packing a finite register uses ceil(log2(card)) qubits. No gate decomposition
of the labelled-register operations is inferred from this cardinality bound. -/
namespace LinearQuerySynthesis.RandomSubcubic.QuantumRegisterCount
open OracleRecords RecursiveCircuit
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
noncomputable section
variable {C : Config} [NeZero C.Q]

theorem history (cut : ℕ) (g : ℕ → ℕ) (i : ℕ) :
    Fintype.card (build C cut g i).R = 2^(i*(C.K₁+C.K₂))*card C i := by
  induction i with
  | zero =>
    simp only [Nat.zero_mul,pow_zero,one_mul]
    exact Enum.card_eq (α:=FixedTerminal.Register C)
  | succ i ih =>
    let B := EncReg (2^C.K) C.L (C.drop (i+1)) (Fin (dim C i)) (WcT C.K₁ C.K₂ C.Q) (Scr C.K₁ C.K₂ C.Q)
    change Fintype.card (Code C × (B × (build C cut g i).R)) = _ * (Enum.card B*card C i)
    have hc : Fintype.card (Code C) = 2^(C.K₁+C.K₂) := by
      simp [Code]
    rw [Fintype.card_prod,Fintype.card_prod,hc,Enum.card_eq (α:=B),ih,Nat.succ_mul,pow_add 2 (i*(C.K₁+C.K₂)) (C.K₁+C.K₂)]
    ac_rfl

abbrev three (C : Config) [NeZero C.Q] (cut : ℕ) (g : ℕ → ℕ) :=
  (ProjectedAddress.Raw C × ZMod 2) × ((build C cut g C.J).R × QuantumAssembly.Aux)
abbrev one (C : Config) [NeZero C.Q] (cut : ℕ) (g : ℕ → ℕ) :=
  D C × ((ProjectedAddress.Raw C × ZMod 2) × (build C cut g C.J).R)
def publicWidth (C : Config) :=
  AssembledBit.K C+AssembledBit.A C+C.J*AssembledBit.K C+AssembledBit.D C+3

private theorem rawCard (C : Config) : Fintype.card (ProjectedAddress.Raw C) =
    2^(AssembledBit.K C+AssembledBit.A C) := by simp [ProjectedAddress.Raw,AssembledBit.K,AssembledBit.A,AssembledBit.Jt,AssembledBit.N,AssembledBit.R]

theorem three_qubits (cut : ℕ) (g : ℕ → ℕ) :
    Nat.clog 2 (Fintype.card (three C cut g)) ≤ publicWidth C := by
  apply Nat.clog_le_of_le_pow
  have h := (AssembledBit.caps C).2.2.2.1
  change Fintype.card ((ProjectedAddress.Raw C × ZMod 2) × ((build C cut g C.J).R × (Bool × Bool))) ≤ _
  simp only [Fintype.card_prod,rawCard,history,ZMod.card,Fintype.card_bool]
  calc
    _ ≤ (2^(AssembledBit.K C+AssembledBit.A C)*2)*
        ((2^(C.J*AssembledBit.K C)*2^(AssembledBit.D C))*(2*2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
    _ = _ := by unfold publicWidth; rw [pow_add,pow_add,pow_add]; ring

theorem one_qubits (cut : ℕ) (g : ℕ → ℕ) :
    Nat.clog 2 (Fintype.card (one C cut g)) ≤ publicWidth C := by
  apply Nat.clog_le_of_le_pow
  have h := (AssembledBit.caps C).2.2.1
  change Fintype.card (Fin (dim C C.J) × ((ProjectedAddress.Raw C × ZMod 2) × (build C cut g C.J).R))≤_
  simp only [Fintype.card_prod,Fintype.card_fin,rawCard,history,ZMod.card]
  change AssembledBit.N C * ((_*2)*(2^(C.J*AssembledBit.K C)*AssembledBit.R C))≤_
  calc
    _ = (2^(AssembledBit.K C+AssembledBit.A C)*2)* (2^(C.J*AssembledBit.K C)*(AssembledBit.N C*AssembledBit.R C)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ ≤ _ := by unfold publicWidth; rw [pow_add,pow_add,pow_add]; ring_nf; omega
end
end LinearQuerySynthesis.RandomSubcubic.QuantumRegisterCount
