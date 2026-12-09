import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2BodyLib
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2Perm
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2Read
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2PayT

set_option autoImplicit false

/-!
* `bodies_fields`: the fields of `bodies R i` (front, payload, eight-way read; active wire, child
  flag, winner, read output, child pins), by the equations of `levelBody`, `body`, `install`.
* `winner_length`, `payPins_length`: the winner word and every payload pin list have length
  `AssembledBit.K` (from `ChildFrame.parent` and `payload_spec`, under `FrontOK`, `i < J`,
  `BaseIdentity`).
* `tag_take`: the first three tag pins of the canonical state are the wires `2, 3, 4`.
* `chosen_width`, `encAP_length`: pin-list width and encoded array-pin length identities.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload FrontTwin

section Frame
variable {C₀ n p : ℕ} (R : Recipe (final C₀ n p)) (i : ℕ)

/-- The read tree of the level body. -/
noncomputable abbrev readC : WiredChain.Circuit :=
  RecordDispatchKinds.mux (width (final C₀ n p) (exponent C₀ n p) (i+1) +
      ((⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)).front ++
        SubcubicFile.payGates (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p))).length)
    (tagPins (final C₀ n p) (exponent C₀ n p) (i+1))
    (SubcubicFile.payPins (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)))

theorem bodies_fields :
    (SubcubicFile.bodies R i).code = ((⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)).front ++
        SubcubicFile.payGates (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p))) ++ (readC R i).code ∧
      (SubcubicFile.bodies R i).active = (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)).active ∧
      (SubcubicFile.bodies R i).childOK = (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)).flag ∧
      (SubcubicFile.bodies R i).winner = (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)).winner ∧
      (SubcubicFile.bodies R i).payload = (readC R i).out ∧
      (SubcubicFile.bodies R i).child = (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)).fullChild := by
  simp only [SubcubicFile.bodies, RecordLevelBody.levelBody, RecordLevelBody.body,
    RecordDispatchKinds.install, RecordLevelBody.pre, readC]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> trivial

end Frame

theorem tag_idx (d W e t : ℕ) (ht : t < W) : RecordRoot.idx (@RecordRoot.tag d W e) t = 2 + t := by
  simp [RecordRoot.idx, ht, RecordRoot.num, Enum.equiv]
  rfl

theorem tag_take (d W e : ℕ) (hW : 3 ≤ W) :
    (RecordRoot.word (@RecordRoot.tag d W e)).take 3 = [2, 3, 4] ∧
      3 ≤ (RecordRoot.word (@RecordRoot.tag d W e)).length := by
  have h0 := tag_idx d W e 0 (by omega)
  have h1 := tag_idx d W e 1 (by omega)
  have h2 := tag_idx d W e 2 (by omega)
  obtain ⟨W', rfl⟩ : ∃ W', W = W' + 3 := ⟨W - 3, by omega⟩
  refine ⟨?_, by simp [RecordRoot.word, WiredScreen.wordPins]⟩
  simp only [RecordRoot.word, WiredScreen.wordPins, List.range'_succ, List.map_cons, List.take_succ_cons,
    List.take_zero]
  rw [h0, h1, h2]

theorem W_ge (C : Config) : 3 ≤ AssembledBit.W C := by
  unfold AssembledBit.W SignedDivision.width AssembledBit.D; omega

section Lengths
attribute [local instance] SubcubicFile.instQ
variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

/-- The winner word has the record word length (`ChildFrame.parent` on the zero state). -/
theorem winner_length (hi : i < H.C.J) (ct : ComplexWireChain.Certified H.F.K) :
    H.winner.length = AssembledBit.K H.C := by
  have h := (H.parent hi ct _ (RecordLevelBody.demo H)).2.2.2.2.2.2
  have l := congrArg List.length h
  rw [List.length_map, List.length_ofFn] at l
  exact l

/-- The child pins: one per state slot of level `i` (`ChildFrame.circuit`). -/
theorem fullChild_length (hi : i < H.C.J) (ct : ComplexWireChain.Certified H.F.K) :
    H.fullChild.length = 2 + 2 * AssembledBit.W H.C + 2 * dim H.C i * dim H.C i * (exponent C₀ n p i + 4) := by
  rw [← RecordRoot.length_formula]
  exact (H.circuit hi ct _ (RecordLevelBody.demo H)).2.2.2.2.1

/-- Every payload pin list has the record word length (`payload_spec`). -/
theorem payPins_length (hi : i < H.C.J) (ct : ComplexWireChain.Certified H.F.K)
    (idn : Bilinear.BaseIdentity H.recipe.formula) (rows : H.ds = H.F.bank.codes i)
    (perm : H.recipe.perm = GateFactor.front (final C₀ n p)) (j : Fin 8) :
    (SubcubicFile.payPins H j).length = AssembledBit.K H.C :=
  (SubcubicFile.payload_spec H hi ct idn rows perm).2.2.1 j

/-- The words of the chosen array have the slot width. -/
theorem chosen_width (a b : Fin H.F.layout.d) (c : Fin 2) : (H.chosen a b c).length = H.F.layout.outW := by
  simp only [ChildFrame.chosen, WiredScreenCandidate.Public.slices, WiredScreenCandidate.wordSlice,
    WiredScreen.wordPins, List.length_map, List.length_range']

end Lengths

/-- An array of pin words of a common width `w`. -/
theorem encAP_length {d w : ℕ} (P : ComplexFeedbackInput.ArrayPins d) (hw : ∀ a b c, (P a b c).length = w) :
    (encAP P).length = d * (d * (2 * w)) := by
  simp only [encAP, List.length_flatMap, encL, List.length_map, hw, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]


end BodyTwin

end RandomSubcubic

end LinearQuerySynthesis
