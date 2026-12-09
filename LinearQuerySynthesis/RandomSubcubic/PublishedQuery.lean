import LinearQuerySynthesis.RandomSubcubic.PublishedBit
import LinearQuerySynthesis.RandomSubcubic.RecursiveAccuracy

/-! The Boolean function obtained by streaming a physically serialized oracle
can be used in the very same cleaned quantum circuit. The statement records
the classical obligations locally; no oracle-equivalence or success premise
is added for the complete classical circuit. -/
namespace LinearQuerySynthesis.RandomSubcubic.PublishedQuery
noncomputable section
open Matrix OracleRecords RecordHistory SampledCodeBank RecursiveCircuit
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
variable {C : Config} [NeZero C.Q] {k rank : ℕ}
variable {sch : Bilinear.Scheme k rank} {hk : 1<k} {b : Bank C} {X : ArrayAt C C.J}

abbrev Raw (C : Config) := ProjectedAddress.Raw C → ZMod 2

def uses (C : Config) [NeZero C.Q] (length : ℕ → ℕ) (cut q p : ℕ)
    (f : Raw C) (U : Mat C C.J) : Prop :=
  let core := ext C cut length
  let E := outPort C cut length
  let fa := (routing C cut length).append ((false,false) : QuantumAssembly.Aux)
  let enc := Equiv.refl (Fin (card C C.J))
  let circuit := ProjectedAddress.recompile fa enc (QuantumAssembly.clean core E E)
  let A := ProjectedAddress.port fa enc * withAncillas E
  circuit.queries≤q ∧ Channels.DiamondNormLE (Channels.conjMap (circuit.eval f * A) -
    Channels.conjMap (A*U)) ((1/2:ℝ)^p)

theorem same (P : PublishedBit.Pieces sch hk b X) (length : ℕ → ℕ) (cut q p : ℕ)
    (U : Mat C C.J) :
    uses C length cut q p (fun addr => (PublishedBit.answer P addr).val) U ↔
      RecursiveAccuracy.Passes sch hk length b cut q p X U := by
  have answer := (PublishedBit.spec P).2.2.2.2.2
  have eq : (fun addr => (PublishedBit.answer P addr).val) = fastBit sch hk b X :=
    funext fun addr => (answer addr).1
  exact (congrArg (fun f : Raw C => uses C length cut q p f U) eq).to_iff

end
end LinearQuerySynthesis.RandomSubcubic.PublishedQuery
