import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ad.HMux
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ad.HClog

set_option autoImplicit false

/-!
The Horner layout `hlay H b grid = (H.F.stage.hor b grid).lay (next b grid) H.ds` and its numbers:
`next_eq` (phase gates counted), `offZ_eq` (bases, selector, two realification blocks), the field
equations (`z = 0`, `o = 1`, `e`, `m`, grid), and the bounds of the phase work and the public numbers
against `frontWork` and `frontNum`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorW

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open IBC.LP.HorE Exec Gen ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
open ComplexFeedbackFull

section Lay

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) (grid : List ℕ)

/-- The phase layout of the level at base `b`. -/
noncomputable def phA : WiredPhase.Layout := WiredScreenNumber.Stage.template H.F.layout b

/-- The first wire after the phase circuit. -/
noncomputable def nxt : ℕ := WiredScreenNumber.Stage.next H.F.layout b grid

/-- **The Horner layout** of the level. -/
noncomputable def hlay : ComplexFeedbackArrays.Layout (final C₀ n p) := (H.F.stage.hor b grid).lay (nxt H b grid) H.ds

theorem next_eq : nxt H b grid = b + ((phA H b).numbered grid).gates.length := rfl

theorem afterPins_eq : (H.F.stage.hor b grid).afterPins (nxt H b grid) H.ds H.V =
    fun i' j' k => outWord H.F.K (hlay H b grid).offZ 0 1 (hlay H b grid).e (hlay H b grid).m
      (hlay H b grid).b H.V (hlay H b grid).ports (H.F.stage.hor b grid).padded (decide (k ≠ 0)) i' j' :=
  rfl

theorem lay_e : (hlay H b grid).e =
    max (H.C.mixBits i) (Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1)) := rfl

theorem lay_m : (hlay H b grid).m = Exec.stepIters (H.C.tolerance i + 1) := rfl

theorem lay_b : (hlay H b grid).b = Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) := rfl

theorem lay_d : (hlay H b grid).d = dim H.C i := rfl

theorem lay_s : (hlay H b grid).s = H.C.drop (i + 1) := rfl

/-- **The wire after the two realification blocks.** -/
theorem offZ_eq : (hlay H b grid).offZ =
    bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length +
      (2 + 3 * (1 + (H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW) * H.ds.length) +
      H.d * H.d * (6 * H.F.K.W) + H.C.drop (i + 1) * H.C.drop (i + 1) * (6 * H.F.K.W) := by
  have h1 : (hlay H b grid).offZ = nxt H b grid + ((WiredScreenBank.batch H.F.layout.make (nxt H b grid) H.ds).gs.length +
      (2 + 3 * (1 + (H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW) * H.ds.length)) +
      H.d * H.d * (6 * H.F.K.W) + H.C.drop (i + 1) * H.C.drop (i + 1) * (6 * H.F.K.W) := by
    simp only [ComplexFeedbackArrays.Layout.offZ, ComplexFeedbackArrays.Layout.offA,
      ComplexFeedbackArrays.Layout.aGs, ComplexFeedbackArrays.Layout.zGs, gauss_length]
    simp only [hlay, WiredScreenChild.Horner.lay, WiredScreenCandidate.Public.mux, WiredScreenBank.choose,
      List.length_append]
    rw [muxGates_length _ _ _ (lanes_payload _ _ _), batch_lanes_length]
    rfl
  rw [h1, ← batch_len]
  omega

end Lay

/-! ## Bounds -/

section Bounds

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

theorem X_le_work : frontX H ≤ frontWork H := by
  rw [frontWork_eq]
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by have := cnt_four H; omega))

theorem cntX_le_work : frontCnt H * frontX H ≤ frontWork H := by
  have := cnt_four H
  calc frontCnt H * frontX H ≤ frontCnt H * frontCnt H * frontX H :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
    _ ≤ frontWork H := cntX_le H

theorem ker_le_X : frontKer H ≤ frontX H := by unfold frontX; omega

theorem wid_le_X : frontWid H ≤ frontX H := by
  have h1 : 1 ≤ frontDim H ^ 2 := Nat.one_le_pow _ _ (by unfold frontDim; omega)
  have h2 : frontWid H ≤ (frontWid H + 1) ^ 4 :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)
  have := Nat.mul_le_mul h1 h2
  unfold frontX; omega

theorem dimF_le_X : frontDim H ≤ frontX H := by
  have h1 : frontDim H ≤ frontDim H ^ 2 := Nat.le_self_pow (by norm_num) _
  have h2 : 1 ≤ (frontWid H + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have := Nat.mul_le_mul h1 h2
  unfold frontX; omega

theorem dimi_le : dim H.C i ≤ H.d := Nat.le_add_right _ _

theorem phWork_le (b : ℕ) : phWork (phA H b) ≤ frontWork H := by
  have hs : (phA H b).s + 1 ≤ frontDim H := by
    show H.C.drop (i + 1) + 1 ≤ frontDim H
    unfold frontDim; omega
  have hLK : (phA H b).L + (phA H b).K + 2 ≤ frontCnt H := by
    show H.C.L + H.C.K + 2 ≤ frontCnt H
    unfold frontCnt; omega
  have hW : (phA H b).W ≤ frontWid H := by
    show (WiredScreenNumber.Stage.template H.F.layout 0).W ≤ frontWid H
    unfold frontWid; omega
  have e1 : ((phA H b).s + 1) ^ 2 ≤ frontDim H ^ 2 := Nat.pow_le_pow_left hs 2
  have e2 : ((phA H b).W + 1) ^ 3 ≤ (frontWid H + 1) ^ 4 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have e3 : phWork (phA H b) ≤ frontDim H ^ 2 * frontCnt H * (frontWid H + 1) ^ 4 :=
    Nat.mul_le_mul (Nat.mul_le_mul e1 hLK) e2
  have e4 : frontDim H ^ 2 * frontCnt H * (frontWid H + 1) ^ 4 ≤ frontCnt H * frontX H := by
    have : frontDim H ^ 2 * (frontWid H + 1) ^ 4 ≤ frontX H := by unfold frontX; omega
    calc frontDim H ^ 2 * frontCnt H * (frontWid H + 1) ^ 4 =
          frontCnt H * (frontDim H ^ 2 * (frontWid H + 1) ^ 4) := by ring
      _ ≤ frontCnt H * frontX H := Nat.mul_le_mul_left _ this
  exact e3.trans (e4.trans (cntX_le_work H))

/-- The public numbers of the front, entry by entry, are at most their sum. -/
theorem pub_le (j : ℕ) : (frontPub H).getD j 0 ≤ frontNum H := by
  unfold frontNum
  rw [List.getD_eq_getElem?_getD]
  rcases h : (frontPub H)[j]? with _ | x
  · simp
  · simp only [Option.getD_some]
    exact List.le_sum_of_mem (List.mem_of_getElem? h)

theorem pub_two_le (j k : ℕ) (hjk : j < k) (hk : k < 36) :
    (frontPub H).getD j 0 + (frontPub H).getD k 0 ≤ frontNum H := by
  unfold frontNum
  have hl : (frontPub H).length = 36 := by simp [frontPub]
  have hj : j < (frontPub H).length := by omega
  have hk' : k < (frontPub H).length := by omega
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk']
  have e := List.sum_take_add_sum_drop (frontPub H) k
  have e1 : (frontPub H)[j] ≤ ((frontPub H).take k).sum :=
    List.le_sum_of_mem (List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩)
  have e2 : (frontPub H)[k] ≤ ((frontPub H).drop k).sum :=
    List.le_sum_of_mem (List.mem_iff_getElem.2 ⟨0, by simp; omega, by simp⟩)
  omega

end Bounds

/-! ## Address bounds -/

theorem bdaLe {P : Mem → Prop} {x B : ℕ} (h : ∀ m, P m → x ≤ m.heap.length) :
    ∀ Z m, P m → B ≤ Z → MemB Z m → ((x : ℤ)).natAbs < 2 ^ Z := fun Z m hp _ hM => by
  rw [Int.natAbs_natCast]; exact lt_of_le_of_lt (h m hp) hM.2.2.2

theorem bda {P : Mem → Prop} {x B : ℕ} (h : ∀ m, P m → x < m.heap.length) :
    ∀ Z m, P m → B ≤ Z → MemB Z m → ((x : ℤ)).natAbs < 2 ^ Z :=
  bdaLe (B := B) fun m hp => (h m hp).le

theorem one_le_work {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) : 1 ≤ frontWork H :=
  (frontX_pos H).trans (X_le_work H)

end HorW

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
