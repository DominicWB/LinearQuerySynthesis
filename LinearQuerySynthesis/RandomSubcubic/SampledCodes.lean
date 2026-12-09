import LinearQuerySynthesis.RandomSubcubic.GateFields
import LinearQuerySynthesis.RandomSubcubic.PublicSelection

/-! Connecting the public fair-seed decoder to the same on-wire word whose
classical mixing and physical adjoint are used by the synthesis circuit.
Ranks are decoded in lexicographic order by `PublicWalk.unrank` (for a fair seed, `Screen.seedIndex` maps complete cycles uniformly and assigns the incomplete trailing cycle to rank `0`), whereas
the wire format stores the *first* instruction as its low-order digit.
The sampler and wire format need not assign the same number to a sequence. -/

namespace LinearQuerySynthesis.RandomSubcubic.SampledCodes
open PublicSelection GateFields WordNumerics

/-- For each adjacent pair sample eleven determinant-one generator slots,
but emit one of nine physical codes. The two extra slots are the inverse
lifts of the two CNOTs. A two-qubit CNOT has determinant -1, so a
determinant-one scalar lift is not its own inverse. Its inverse acts by the
same physical CNOT up to phase. The multiplicity is part of the random
law and is deliberately kept here, not in the on-wire code. -/
def slot (j : ℕ) : ℕ :=
  9*(j/11) + if j%11 < 9 then j%11 else j%11-3

def alphabet (m : ℕ) : List ℕ :=
  if m < 2 then [0] else (List.range (11*(m-1))).map slot

theorem slot_pair (edge : ℕ) (u : Fin 11) :
    slot (edge*11+u.val) = 9*edge + if u.val < 9 then u.val else u.val-3 := by
  dsimp [slot]
  have h := u.isLt
  have hd : (edge*11+u.val)/11 = edge := by omega
  have hm : (edge*11+u.val)%11 = u.val := by omega
  rw [hd, hm]

/-- Inverse pairing in the eleven SU(4) slots: H and idle are fixed,
T/T† exchange, and each CNOT exchanges with its extra conjugate-phase slot. -/
def inverseSlot (u : Fin 11) : Fin 11 :=
  ![0,1,4,5,2,3,9,10,8,6,7] u

theorem inverse_involutive (u : Fin 11) : inverseSlot (inverseSlot u) = u := by
  fin_cases u <;> decide

theorem duplicate_cnot (edge : ℕ) :
    slot (11*edge+9) = slot (11*edge+6) ∧ slot (11*edge+10) = slot (11*edge+7) := by
  have h (u : Fin 11) := slot_pair edge u
  simpa only [Nat.mul_comm 11 edge] using
    (show slot (edge*11+9) = slot (edge*11+6) ∧ slot (edge*11+10) = slot (edge*11+7)
     from ⟨(h 9).trans (h 6).symm, (h 10).trans (h 7).symm⟩)

theorem alphabet_length (m : ℕ) :
    (alphabet m).length = if m < 2 then 1 else 11*(m-1) := by
  unfold alphabet
  split <;> simp

theorem alphabet_valid {m x : ℕ} (hx : x ∈ alphabet m) : x < radix m := by
  unfold alphabet at hx
  split at hx
  · have h : x=0 := by simpa using hx
    rw [h]
    unfold radix
    omega
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have h := List.mem_range.mp hj
    have hk : j/11 < m-1 := by omega
    unfold radix slot
    split <;> omega

/-- The schedule is a function only of public qubit counts and lengths. -/
def schedule (qubits length : ℕ → ℕ) : Schedule ℕ where
  letters j := alphabet (qubits j)
  fallback := 0
  steps := length
  nonempty j := by rw [alphabet_length]; split <;> omega

theorem sample_valid (qubits length : ℕ → ℕ) (bits j seed : ℕ) :
    ∀ x ∈ candidate (schedule qubits length) bits j seed, x < radix (qubits j) := by
  intro x hx
  have h := PublicWalk.sample_letters _ _ _ _ _ ((schedule qubits length).nonempty j) x hx
  exact alphabet_valid h

theorem read_code (qubits length : ℕ → ℕ) (bits j seed K : ℕ)
    (fits : (radix (qubits j))^(length j) ≤ 2^K) :
    let w := candidate (schedule qubits length) bits j seed
    GateFields.decode (qubits j) (length j) (code (qubits j) K w) = w.filterMap (localGate (qubits j)) := by
  let w := candidate (schedule qubits length) bits j seed
  have hlen : w.length = length j := candidate_length .. 
  have h := decode_code (qubits j) K w (sample_valid qubits length bits j seed) (hlen ▸ fits)
  simpa only [hlen] using h

/-- Both the classical rows and the physical word are for the actual
fair-seed candidate, rather than an independently selected ideal word. -/
theorem sampled_action {d k t : ℕ} (qubits length : ℕ → ℕ) (bits j seed K : ℕ)
    (fits : (radix (qubits j))^(length j) ≤ 2^K)
    (e : Fin d ≃ Elem.St (Fin (qubits j)) ⊕ Fin t) (X : ArrayPair d k) :
    let w := candidate (schedule qubits length) bits j seed
    let cw := code (qubits j) K w
    value (run ((GateFields.decode (qubits j) (length j) cw).map (GateRows.row e)) X) =
      UndoBasis.eval (GateRows.physical e) (w.filterMap (localGate (qubits j))) * value X := by
  dsimp only
  rw [classical_quantum, read_code qubits length bits j seed K fits]

end LinearQuerySynthesis.RandomSubcubic.SampledCodes
