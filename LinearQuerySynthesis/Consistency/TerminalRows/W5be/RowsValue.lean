import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Out
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Pure
import LinearQuerySynthesis.Consistency.TerminalRows.W5be.RowBnd
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowTwin.ReadsR

open IBC IBC.LP TwinRC SLC OracleRecords
attribute [-instance] Refined.instEnumPiFin

section
noncomputable section

def pairs (D M : ℕ → ℕ) (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun j => [D j, M j]

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (flat_getD)

theorem pair_facts (D M : ℕ → ℕ) (n : ℕ) :
    (pairs D M n).length = 2 * n ∧ ∀ j < n, Dd (pairs D M n) j = D j ∧ Md (pairs D M n) j = M j := by
  let row := fun j => [D j, M j]
  obtain ⟨hlen, hpos⟩ := flat_getD 2 row n (fun _ _ => rfl)
  refine ⟨hlen.trans (Nat.mul_comm _ _), fun j hj => ?_⟩
  exact ⟨by simpa [Dd, pairs, row, Nat.mul_comm, List.getD_cons_zero] using hpos j hj 0 (by decide),
    by simpa [Md, pairs, row, Nat.mul_comm] using hpos j hj 1 (by decide)⟩

theorem rds_pairs (U : ℕ) (D M : ℕ → ℕ) (reg : List ℕ) (base n : ℕ) :
    ∀ k ≤ n, rds U (pairs D M n) reg base k = RecordRowKinds.reads U D M reg base k
  | 0, _ => rfl
  | k + 1, hk => by
    obtain ⟨hd, hm⟩ := (pair_facts D M n).2 k (by omega)
    rw [rds_succ, RecordRowKinds.reads, rds_pairs U D M reg base n k (by omega), hd, hm]

theorem cfg_row_reads (C : Config) (es : ℕ → ℕ) (i b : ℕ) :
    rds (AssembledBit.W C) (pairs (RecordRowKinds.divs C i) (RecordRowKinds.inMod C i) (C.L+2))
      (RecordRowKinds.regPins C es i) b (C.L+2) = RecordRowKinds.rowReads C es i b :=
  rds_pairs _ _ _ _ _ _ _ le_rfl

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (map_range_getD)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (flatMap_range_mul)

theorem flat_words (W n : ℕ) (P : ℕ → List ℕ) (hW : 0 < W) (hp : ∀ i < n, (P i).length = W) :
    RecordTerminalBatch.flat W n P = (List.range n).flatMap P := by
  have hf := flatMap_range_mul 0 P hW (List.range n) (fun i hi => hp i (List.mem_range.mp hi))
  rw [List.length_range] at hf
  rw [← hf]
  unfold RecordTerminalBatch.flat
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    have hq : j / W < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; simpa using hj)
    have he : (List.range n).getD (j / W) 0 = j / W := by
      rw [List.getD_eq_getElem _ _ (by simpa using hq), List.getElem_range]
    rw [he]

abbrev cfgPairs (C : Config) (i : ℕ) := pairs (RecordRowKinds.divs C i) (RecordRowKinds.inMod C i) (C.L + 2)

theorem cfg_row_pins (C : Config) (es : ℕ → ℕ) (i qQ b : ℕ) :
    (List.range (C.L+2)).flatMap (fun j =>
      FieldRead.pins (b + (rds (AssembledBit.W C) (cfgPairs C i) (RecordRowKinds.regPins C es i) b j).length)
        (AssembledBit.W C) (Dd (cfgPairs C i) j) (Md (cfgPairs C i) j)
        (RecordRowKinds.W C i qQ) (RecordRowKinds.regPins C es i)) =
    RecordRowKinds.inPins C i qQ (RecordRowKinds.rowInputs C es i qQ b) := by
  have hW : 0 < RecordRowKinds.W C i qQ := by unfold RecordRowKinds.W; omega
  unfold RecordRowKinds.inPins
  rw [flat_words _ _ _ hW (fun _ _ => ?_)]
  · apply List.flatMap_congr
    intro j hj
    have hj' := List.mem_range.mp hj
    obtain ⟨hd, hm⟩ := (pair_facts (RecordRowKinds.divs C i) (RecordRowKinds.inMod C i) (C.L+2)).2 j hj'
    change FieldRead.pins _ _ (Dd (cfgPairs C i) j) (Md (cfgPairs C i) j) _ _ = _
    rw [show Dd (cfgPairs C i) j = _ from hd, show Md (cfgPairs C i) j = _ from hm]
    rw [show rds (AssembledBit.W C) (cfgPairs C i) (RecordRowKinds.regPins C es i) b j =
      RecordRowKinds.reads _ (RecordRowKinds.divs C i) (RecordRowKinds.inMod C i) _ _ j from
      rds_pairs _ _ _ _ _ _ _ hj'.le]
    rfl
  · unfold RecordRowKinds.rowInputs RecordRowKinds.readPins FieldRead.pins
    exact WiredScreen.resize_length _ _

theorem cfgPairBounds (C : Config) [NeZero C.Q] {i : ℕ} (hi : i + 1 ≤ C.J) :
    2 * (C.L+2) ≤ (cfgPairs C i).length ∧ ∀ j < C.L + 2,
      Dd (cfgPairs C i) j < 2 ^ AssembledBit.W C ∧ Md (cfgPairs C i) j < 2 ^ AssembledBit.W C := by
  obtain ⟨hl, hv⟩ := pair_facts (RecordRowKinds.divs C i) (RecordRowKinds.inMod C i) (C.L+2)
  refine ⟨hl.ge, fun j hj => ?_⟩
  obtain ⟨hd, hm⟩ := hv j hj
  simpa only [cfgPairs, hd, hm] using dm_lt C hi hj

end
end
end LinearQuerySynthesis.RandomSubcubic.RowTwin.ReadsR
