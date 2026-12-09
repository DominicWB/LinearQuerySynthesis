import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bd.FRLib

set_option autoImplicit false

/-!
# The published record reader, value facts

`RecordTerminalRead.published d a Q B K₁ K₂ base z o q₁ q₂ w p` (the two writers of the kept block)
as the list the twin writes: the index block, the enable gate, the payload layer (one relocated payload
circuit per label), the two selection trees and the final selection. Its output pins are the
progression `base + |code| - 3 w + 2 + 3 t`, `t < w`, `w = K₁ + K₂` (`pub_out`). Every fact here is
proved directly from the package's definitions.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KeptTwin

open SLC WiredChain WiredProduct RecordTerminalRead

/-! ## Multiplexers and selection trees -/

theorem muxOut_prog : ∀ (k : ℕ) (as bs : List ℕ), as.length = bs.length →
    muxOut k as bs = (List.range as.length).map fun t => k + 2 + 3 * t
  | k, _ :: as, _ :: bs, h => by
    simp only [muxOut, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [muxOut_prog (k + 3) as bs (by simpa using h)]
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp]
    omega
  | _, [], [], _ => by simp [muxOut]
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h

theorem muxOut_len (k : ℕ) (as bs : List ℕ) (h : as.length = bs.length) :
    (muxOut k as bs).length = as.length := by
  rw [muxOut_prog k as bs h, List.length_map, List.length_range]

theorem emit_len (w : ℕ) : ∀ (as : List ℕ) (b : ℕ) (row : ℕ → List ℕ),
    (∀ i < 2 ^ as.length, (row i).length = w) →
    (RecordTerminalTable.emit b row as).code.length = 3 * w * (2 ^ as.length - 1) ∧
      (RecordTerminalTable.emit b row as).out.length = w
  | [], b, row, h => by simp [RecordTerminalTable.emit, h 0 (by simp)]
  | z :: zs, b, row, h => by
    have he := emit_len w zs b (fun i => row (2 * i)) (fun i hi => h _ (by
      simp only [List.length_cons, pow_succ]; omega))
    have ho := emit_len w zs (b + (RecordTerminalTable.emit b (fun i => row (2 * i)) zs).code.length)
      (fun i => row (2 * i + 1)) (fun i hi => h _ (by simp only [List.length_cons, pow_succ]; omega))
    dsimp only [RecordTerminalTable.emit]
    generalize RecordTerminalTable.emit (b + (RecordTerminalTable.emit b (fun i => row (2 * i)) zs).code.length)
      (fun i => row (2 * i + 1)) zs = o at ho ⊢
    generalize RecordTerminalTable.emit b (fun i => row (2 * i)) zs = e at he ho ⊢
    have h1 : 1 ≤ 2 ^ zs.length := Nat.one_le_two_pow
    have hl : (o.out).length = (e.out).length := by rw [ho.2, he.2]
    refine ⟨?_, ?_⟩
    · rw [List.length_append, List.length_append, muxW_length _ _ _ _ hl, he.1, ho.1, ho.2,
        List.length_cons, pow_succ]
      have : 2 ^ zs.length * 2 - 1 = (2 ^ zs.length - 1) + (2 ^ zs.length - 1) + 1 := by omega
      rw [this]; ring
    · rw [muxOut_len _ _ _ hl, ho.2]

theorem emit_out (w : ℕ) (z : ℕ) (zs : List ℕ) (b : ℕ) (row : ℕ → List ℕ)
    (h : ∀ i < 2 ^ (z :: zs).length, (row i).length = w) :
    (RecordTerminalTable.emit b row (z :: zs)).out =
      (List.range w).map fun t => b + 3 * w * (2 ^ (z :: zs).length - 2) + 2 + 3 * t := by
  have he := emit_len w zs b (fun i => row (2 * i)) (fun i hi => h _ (by
    simp only [List.length_cons, pow_succ]; omega))
  have ho := emit_len w zs (b + (RecordTerminalTable.emit b (fun i => row (2 * i)) zs).code.length)
    (fun i => row (2 * i + 1)) (fun i hi => h _ (by simp only [List.length_cons, pow_succ]; omega))
  dsimp only [RecordTerminalTable.emit]
  generalize RecordTerminalTable.emit (b + (RecordTerminalTable.emit b (fun i => row (2 * i)) zs).code.length)
    (fun i => row (2 * i + 1)) zs = o at ho ⊢
  generalize RecordTerminalTable.emit b (fun i => row (2 * i)) zs = e at he ho ⊢
  have hl : (o.out).length = (e.out).length := by rw [ho.2, he.2]
  rw [muxOut_prog _ _ _ hl, ho.2, he.1, ho.1]
  apply List.map_congr_left
  intro t _
  have h1 : 1 ≤ 2 ^ zs.length := Nat.one_le_two_pow
  simp only [List.length_cons, pow_succ]
  have e : 2 ^ zs.length * 2 - 2 = (2 ^ zs.length - 1) + (2 ^ zs.length - 1) := by omega
  rw [e]; ring

/-- The selection of two candidates: `6 w` gates, outputs `m + 3 w + 2 + 3 t`. -/
theorem sel2 (m w : ℕ) (fb : List ℕ) (c₁ c₂ : SelectArray.Candidate) (hfb : fb.length = w)
    (h₁ : c₁.bits.length = w) (h₂ : c₂.bits.length = w) :
    (SelectArray.gates (SelectArray.select m fb [c₁, c₂])).length = 6 * w ∧
      (SelectArray.select m fb [c₁, c₂]).out = (List.range w).map fun t => m + 3 * w + 2 + 3 * t := by
  have l2 : (muxOut m c₂.bits fb).length = w := by rw [muxOut_len _ _ _ (by rw [h₂, hfb]), h₂]
  have e : SelectArray.select m fb [c₁, c₂] =
      ⟨[muxW (m + 3 * c₂.bits.length) c₁.flag c₁.bits (muxOut m c₂.bits fb), muxW m c₂.flag c₂.bits fb],
        m + 3 * c₂.bits.length + 3 * c₁.bits.length,
        muxOut (m + 3 * c₂.bits.length) c₁.bits (muxOut m c₂.bits fb)⟩ := rfl
  rw [e]
  refine ⟨?_, ?_⟩
  · simp only [SelectArray.gates, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]
    rw [muxW_length _ _ _ _ (by rw [h₂, hfb]), muxW_length _ _ _ _ (by rw [h₁, l2]), h₁, h₂]
    ring
  · show muxOut (m + 3 * c₂.bits.length) c₁.bits (muxOut m c₂.bits fb) = _
    rw [muxOut_prog _ _ _ (by rw [h₁, l2]), h₁, h₂]

/-! ## The payload layer -/

theorem layer_eq (a Q B base : ℕ) (P : ℕ → ℕ → List ℕ) : ∀ k : ℕ,
    RecordTerminalBatch.layer a Q B base P k =
      (List.range k).flatMap fun j => RecordTerminalBatch.one a Q B (base + j * RecordTerminalBatch.cost a Q B) (P j)
  | 0 => rfl
  | k + 1 => by
    rw [RecordTerminalBatch.layer, layer_eq a Q B base P k, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]

/-! ## The published reader -/

section Pub

variable (d a Q B K₁ K₂ base z o q₁ q₂ : ℕ) (w : ℕ → List ℕ) (p : ℕ → ℕ → List ℕ)

/-- First wire after the index block. -/
def nP : ℕ := base + (Idx.G d a Q base w).length
/-- First wire of the payload layer. -/
def bL : ℕ := nP d a Q base w + 1
/-- First wire of the selection trees. -/
def bM : ℕ := bL d a Q base w + (RecordTerminalBatch.layer a Q B (bL d a Q base w) p (d + 1)).length
/-- The first selection tree. -/
def tL : Circuit :=
  RecordTerminalTable.emit (bM d a Q B base w p)
    (RecordTerminalWriter.row true a d Q B K₁ K₂ (bL d a Q base w) z o) (Idx.idword d a Q base 0)
/-- The second selection tree. -/
def tR : Circuit :=
  RecordTerminalTable.emit (bM d a Q B base w p + (tL d a Q B K₁ K₂ base z o w p).code.length)
    (RecordTerminalWriter.row false a d Q B K₁ K₂ (bL d a Q base w) z o) (Idx.idword d a Q base 2)
/-- First wire of the final selection. -/
def bS : ℕ := bM d a Q B base w p + (tL d a Q B K₁ K₂ base z o w p).code.length +
  (tR d a Q B K₁ K₂ base z o w p).code.length
/-- The final selection. -/
def sP : SelectArray.Plan :=
  SelectArray.select (bS d a Q B K₁ K₂ base z o w p) (List.replicate (K₁ + K₂) z)
    [⟨nP d a Q base w, (tL d a Q B K₁ K₂ base z o w p).out⟩, ⟨q₂, (tR d a Q B K₁ K₂ base z o w p).out⟩]

theorem pub_code : (published d a Q B K₁ K₂ base z o q₁ q₂ w p).code =
    Idx.G d a Q base w ++ ([Gt.and q₁ (Idx.enable d a Q base)] ++
      (RecordTerminalBatch.layer a Q B (bL d a Q base w) p (d + 1) ++
        ((tL d a Q B K₁ K₂ base z o w p).code ++ ((tR d a Q B K₁ K₂ base z o w p).code ++
          SelectArray.gates (sP d a Q B K₁ K₂ base z o q₂ w p))))) := rfl

theorem pub_out' : (published d a Q B K₁ K₂ base z o q₁ q₂ w p).out = (sP d a Q B K₁ K₂ base z o q₂ w p).out :=
  rfl

/-- The rows of the two trees have the record width when the payload word is at least `K₂` wide. -/
theorem row_len (fst : Bool) (b0 : ℕ) (hK : K₂ ≤ RecordTerminalPayload.width a) (k : ℕ) :
    (RecordTerminalWriter.row fst a d Q B K₁ K₂ b0 z o k).length = K₁ + K₂ := by
  have ho : (RecordTerminalPayload.out a Q B).length = RecordTerminalPayload.width a := by
    simp [RecordTerminalPayload.out, RowTwin.FRR.wout_length]
  cases fst <;>
    simp [RecordTerminalWriter.row, RecordTerminalWriter.labelPins, RecordTerminalBatch.loc, ho,
      Nat.min_eq_left hK]

/-- **The output pins of the reader**: a progression of step `3` ending at the last gate. -/
theorem pub_out (hK : K₂ ≤ RecordTerminalPayload.width a) :
    (published d a Q B K₁ K₂ base z o q₁ q₂ w p).out =
      (List.range (K₁ + K₂)).map fun t =>
        base + (published d a Q B K₁ K₂ base z o q₁ q₂ w p).code.length - 3 * (K₁ + K₂) + 2 + 3 * t := by
  have hr1 : ∀ i < 2 ^ (Idx.idword d a Q base 0).length,
      (RecordTerminalWriter.row true a d Q B K₁ K₂ (bL d a Q base w) z o i).length = K₁ + K₂ :=
    fun i _ => row_len d a Q B K₁ K₂ z o true _ hK i
  have hr2 : ∀ i < 2 ^ (Idx.idword d a Q base 2).length,
      (RecordTerminalWriter.row false a d Q B K₁ K₂ (bL d a Q base w) z o i).length = K₁ + K₂ :=
    fun i _ => row_len d a Q B K₁ K₂ z o false _ hK i
  have l1 := (emit_len (K₁ + K₂) _ (bM d a Q B base w p) _ hr1).2
  have l2 := (emit_len (K₁ + K₂) _ (bM d a Q B base w p + (tL d a Q B K₁ K₂ base z o w p).code.length) _ hr2).2
  obtain ⟨sl, so⟩ := sel2 (bS d a Q B K₁ K₂ base z o w p) (K₁ + K₂) (List.replicate (K₁ + K₂) z)
    ⟨nP d a Q base w, (tL d a Q B K₁ K₂ base z o w p).out⟩ ⟨q₂, (tR d a Q B K₁ K₂ base z o w p).out⟩
    (by simp) l1 l2
  rw [pub_out', sP, so]
  apply List.map_congr_left
  intro t _
  rw [pub_code]
  have e2 : (SelectArray.gates (sP d a Q B K₁ K₂ base z o q₂ w p)).length = 6 * (K₁ + K₂) := sl
  simp only [List.length_append, List.length_cons, List.length_nil, e2]
  simp only [bS, bM, bL, nP]
  omega

end Pub

end KeptTwin

end RandomSubcubic

end LinearQuerySynthesis

