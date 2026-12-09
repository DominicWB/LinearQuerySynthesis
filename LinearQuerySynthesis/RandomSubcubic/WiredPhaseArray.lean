import LinearQuerySynthesis.RandomSubcubic.WiredPhase
import LinearQuerySynthesis.RandomSubcubic.WiredPhaseEnum
import LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackInput

/-! Physical adapter from a single word holding the numbered grid to the
ordinary complex-array port consumed by the feedback polynomial. It only
reindexes the appropriate bits of that word, with no coordinate or field
oracle. The public grid modulus is a power of two. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredPhase
open SLC Exec WiredProduct WiredPhaseGrid ComplexWireChain ComplexFeedbackInput
namespace Layout
variable (A : Layout)

def numberPin (K L : ℕ) (ws : List ℕ) (q u : ℕ) := ws.getD (offset K L q+u) 0

def numbered (ws : List ℕ) : Layout := {A with pin := numberPin A.K A.L ws}

theorem from_number (ws : List ℕ) (B : ℕ) (z : Grid (2^A.K) A.L) (mem : Mem)
    (hz : mem A.z₀=0) (hb : A.z₀<A.base) (wide : A.K*(A.L+1)≤B)
    (read : Holds mem ws B (number z:ℤ)) (bounded : Below A.base ws) :
    let F := A.numbered ws
    WF A.base F.gates ∧ F.gates.length≤A.cap ∧
      ArrayAtPins F.W (A.base+F.gates.length) F.e 1 (F.array z) F.refs (run mem A.base F.gates) := by
  let F := A.numbered ws
  let G := number z
  have gin : G<2^B := by
    exact (number_lt z).trans_le (Nat.pow_le_pow_right (by decide) wide)
  have bits (q : ℕ) (hq : q<A.L+1) (u : ℕ) (hu : u<A.K) :
      F.pin q u < F.base ∧ mem (F.pin q u) = ((data z q / 2^u % 2 : ℕ):ZMod 2) := by
    have off : offset A.K A.L q≤A.K*A.L := by
      unfold offset
      exact Nat.mul_le_mul_left _ (by split <;> omega)
    have ix : offset A.K A.L q+u<B := by rw [Nat.mul_succ] at wide;omega
    change ws.getD (offset A.K A.L q+u) 0 < A.base ∧ _
    refine ⟨bounded _ ?_,?_⟩
    · rw [List.getD_eq_getElem _ _ (read.1.symm ▸ ix)]; exact List.getElem_mem ..
    · change mem (ws.getD _ 0) = _
      rw [word_digit read _ ix,enum_digit z G rfl q hq u hu]
      have mod : (G:ℤ)%2^B=(G:ℤ) := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast gin)
      simp only [digit,mod,Int.toNat_natCast,G]
  obtain ⟨wf,size,fit,holds⟩ := F.circuit z mem hz hb bits
  refine ⟨wf,size,⟨by unfold W;omega,fit,?_⟩⟩
  intro i j a
  fin_cases a
  · exact holds i j 0
  · exact holds i j 1

end Layout
end LinearQuerySynthesis.RandomSubcubic.WiredPhase
