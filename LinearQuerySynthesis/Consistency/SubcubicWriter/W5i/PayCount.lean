import LinearQuerySynthesis.Consistency.SubcubicWriter.W5h.Payload
import LinearQuerySynthesis.Consistency.SubcubicSchedule
import LinearQuerySynthesis.Consistency.SubcubicCounts.PayCount

/-! Supporting definitions and lemmas (`pc_sizeLe`, `pc_leOfMul`, `pc_cardSucc`). -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent RecordPayload
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

attribute [local instance] instQ
/-  As in `FieldRead`: the package's registers use `Enum.instPi`. -/
attribute [-instance] Refined.instEnumPiFin

namespace PayCount

/-! ### Arithmetic -/

theorem pc_sizeLe {x a : ℕ} (h : x ≤ 2^a) : x.size ≤ a+1 :=
  Nat.size_le.mpr (h.trans_lt (by have := Nat.two_pow_pos a; rw [pow_succ]; omega))

theorem pc_leOfMul {a b : ℕ} (h : 0<a*b) : b ≤ a*b :=
  Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero (by rintro rfl; simp at h))








/-! ### Register counts of a configuration -/

theorem pc_cardSucc (C : Config) (i : ℕ) :
    card C (i+1)=((dim C i+C.drop (i+1))+C.L)*Enum.card (RecordWordPermAddress.Rest C i)*card C i := rfl
























end PayCount

open PayCount





end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile

