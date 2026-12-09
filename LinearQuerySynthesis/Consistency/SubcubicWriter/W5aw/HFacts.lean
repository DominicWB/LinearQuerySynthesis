import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ad.HAfter
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ad.HSel

set_option autoImplicit false

/-!
The three facts the Horner-gates half of `circ_twin'` reads, and the field equations of the Horner
layout `hlay H b grid` (`HLay`):
1. **Phase-ref width** (`refs_length`): every word of `(A.numbered ws).refs` has `A.W` wires. Proved
 through the package's own `WiredPhase.Layout.circuit` at a layout with the same widths (base `1`,
 zero pins, zero grid): `raw` does not read the base or the pins.
2. **Kernel reads** (`kernel_reads`): `Certified K → ∀ g ∈ K.gs, g.Reads (K.p + |K.gs|)` (`kernel_wf`).
3. **The slice lemma** (`encAP_wordSlice`, `slices_heapAt`): the selector's slices are the pins
 `[1 + K, 1 + K + 2 d d W)`, row-major in `(i, j)`, then `a`, then the bit; so they sit in the heap
 at `aP + 1 + K` when the pins sit at `aP`.
Also: the selector's pin count, the word widths of the slices and of the aligned words, the four
progression tables of `rr`, `cc` (`FrontOK.perm`), heap sub-lists, and the port lengths.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorG

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open IBC.LP.HorE Exec Gen ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
open ComplexFeedbackFull HorW

/-! ## 1. The width of the phase refs -/

theorem data_zero (K L t : ℕ) : WiredPhaseGrid.data (0 : Grid (2 ^ K) L) t = 0 := by
  have key : ∀ x : Fin (L + 1), Fin.cases (motive := fun _ => ZMod (2 ^ K)) (0 : Grid (2 ^ K) L).1
      (0 : Grid (2 ^ K) L).2 x = 0 := by
    intro x
    refine Fin.cases ?_ (fun j => ?_) x
    · simp
    · simp
  unfold WiredPhaseGrid.data
  split
  · rw [key, ZMod.val_zero]
  · rfl

/-- The raw phase words have `A.W` wires (they read neither the base nor the pins). -/
theorem raw_length (A : WiredPhase.Layout) (i : Fin A.s) (a : Fin 2) : (A.raw i a).length = A.W := by
  let A' : WiredPhase.Layout := ⟨A.K, A.L, A.s, A.P, A.t, 1, 0, fun _ _ => 0⟩
  obtain ⟨-, -, -, h⟩ := A'.circuit 0 (fun _ => 0) rfl Nat.zero_lt_one (fun q _ u _ => by
    refine ⟨Nat.zero_lt_one, ?_⟩
    rw [data_zero]; simp)
  have h1 := (h i i a).1.1
  rw [WiredPhase.Layout.refs] at h1
  split at h1
  · rwa [List.length_map] at h1
  · exact absurd rfl ‹¬ i = i›

/-- **Fact 1.** Every word of the phase refs has `A.W` wires. -/
theorem refs_length (A : WiredPhase.Layout) (i j : Fin A.s) (a : Fin 2) : (A.refs i j a).length = A.W := by
  unfold WiredPhase.Layout.refs
  split
  · rw [List.length_map]; exact raw_length A i a
  · exact List.length_replicate

theorem numbered_refs_length (A : WiredPhase.Layout) (ws : List ℕ) (i j : Fin A.s) (a : Fin 2) :
    ((A.numbered ws).refs i j a).length = A.W :=
  refs_length (A.numbered ws) i j a

/-! ## 2. The kernel's gates read below `p + |gs|` -/

theorem reads_mono {g : Gt} {x y : ℕ} (h : g.Reads x) (hxy : x ≤ y) : g.Reads y := by
  cases g <;> simp only [Gt.Reads] at h ⊢ <;> omega

/-- **Fact 2.** -/
theorem kernel_reads (K : Kernel) (hc : Certified K) : ∀ g ∈ K.gs, g.Reads (K.p + K.gs.length) := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  exact reads_mono (kernel_wf K hc j hj) (by omega)

/-! ## 3. The slices of the selector pins -/

/-- Blocks of a range (lists). -/
theorem flatMap_range_blocks {α : Type} (W : ℕ) (F : ℕ → List α) :
    ∀ n : ℕ, (List.range n).flatMap (fun c => (List.range W).flatMap fun t => F (c * W + t)) =
      (List.range (n * W)).flatMap F
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_blocks W F n, Nat.succ_mul, List.range_add,
      List.flatMap_append, List.flatMap_map]
    simp

/-- Blocks of a range (entries). -/
theorem map_range_blocks {α : Type} (W : ℕ) (g : ℕ → α) :
    ∀ n : ℕ, (List.range n).flatMap (fun c => (List.range W).map fun t => g (c * W + t)) =
      (List.range (n * W)).map g
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, map_range_blocks W g n, Nat.succ_mul, List.range_add,
      List.map_append, List.map_map]
    simp [Function.comp_def]

theorem finRange_flatMap {α : Type} (n : ℕ) (F : ℕ → List α) :
    (List.finRange n).flatMap (fun i : Fin n => F (i : ℕ)) = (List.range n).flatMap F := by
  have e : List.range n = (List.finRange n).map (fun i : Fin n => (i : ℕ)) := by
    apply List.ext_getElem <;> simp
  calc (List.finRange n).flatMap (fun i : Fin n => F (i : ℕ)) =
        ((List.finRange n).map (fun i : Fin n => (i : ℕ))).flatMap F := (List.flatMap_map _ _ _).symm
    _ = (List.range n).flatMap F := by rw [← e]

/-- The row-major order of `encAP`: `(i, j, a) ↦ (i d + j) 2 + a`. -/
theorem triple_flatMap {α : Type} (d : ℕ) (G : ℕ → List α) :
    ((List.finRange d).flatMap fun i : Fin d => (List.finRange d).flatMap fun j : Fin d =>
      (List.finRange 2).flatMap fun a : Fin 2 => G (((i : ℕ) * d + j) * 2 + a)) =
      (List.range (d * d * 2)).flatMap G := by
  rw [← flatMap_range_blocks 2 G (d * d), ← flatMap_range_blocks d _ d]
  simp only [← List.map_coe_finRange_eq_range, List.flatMap_map]

/-- **Fact 3.** The slices of a pin list are its pins `[1 + K, 1 + K + 2 d d W)`. -/
theorem encAP_wordSlice (K W d : ℕ) (pins : List ℕ) (hl : 1 + K + 2 * d * d * W ≤ pins.length) :
    encAP (WiredScreenCandidate.wordSlice K W pins : ArrayPins d) =
      ((encL pins).drop (1 + K)).take (2 * d * d * W) := by
  have e1 : ∀ (i j : Fin d) (a : Fin 2), encL (WiredScreenCandidate.wordSlice K W pins i j a) =
      (fun c => (List.range W).map fun t => (((pins.getD (1 + K + (c * W + t)) 0 : ℕ) : ℤ)))
        (((i : ℕ) * d + j) * 2 + a) := by
    intro i j a
    simp only [WiredScreenCandidate.wordSlice, WiredScreen.wordPins, WiredScreenCandidate.componentIndex,
      encL, List.map_map, Function.comp_def, List.range_eq_range', Nat.add_assoc]
  have lhs : encAP (WiredScreenCandidate.wordSlice K W pins : ArrayPins d) =
      (List.range (2 * d * d * W)).map fun q => (((pins.getD (1 + K + q) 0 : ℕ) : ℤ)) := by
    simp only [encAP, e1]
    rw [triple_flatMap d (fun c => (List.range W).map fun t => (((pins.getD (1 + K + (c * W + t)) 0 : ℕ) : ℤ))),
      map_range_blocks W (fun q => (((pins.getD (1 + K + q) 0 : ℕ) : ℤ))) (d * d * 2)]
    congr 2; ring
  rw [lhs]
  apply List.ext_getElem
  · simp [encL]; omega
  · intro q h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [encL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 1 + K + q < pins.length by omega)]

/-- The selector's plan has `1 + K + m` output pins. -/
theorem plan_out_length {K : ℕ} (t m : ℕ) (ls : List (WiredChoice.Lane K))
    (hm : ∀ l ∈ ls, l.payload.length = m) : (WiredChoice.plan t m ls).out.length = 1 + K + m := by
  have h := (select_length (t + 2) (List.replicate (WiredChoice.width K m) t) (ls.map (WiredChoice.row t)) (by
    intro c hc
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hc
    simp [WiredChoice.row, WiredChoice.width, hm l hl]; omega)).2
  simp only [List.length_replicate, WiredChoice.width] at h
  exact h

/-- The selector has `1 + K + matrixWidth d outW` output pins. -/
theorem mux_pins_length {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (t : ℕ) :
    (H.F.layout.mux t H.ds).pins.length = 1 + (H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW := by
  simp only [WiredScreenCandidate.Public.mux, WiredScreenBank.choose]
  rw [plan_out_length _ _ _ (lanes_payload _ _ _)]
  rfl

/-- A sub-list of a heap list. -/
theorem heapAt_sub {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) (j k : ℕ) (hj : j ≤ l.length) :
    HeapAt m (a + j) ((l.drop j).take k) := by
  · have h1 : HeapAt m (a + j) (l.drop j) := by
      have := TW5.heapAt_drop (l₁ := l.take j) (l₂ := l.drop j) (by rwa [List.take_append_drop])
      rwa [List.length_take, min_eq_left hj] at this
    exact TW5.heapAt_take (l₁ := (l.drop j).take k) (l₂ := (l.drop j).drop k) (by rwa [List.take_append_drop])

/-- **The slices sit in the heap** right after the selector's flag and code pins. -/
theorem slices_heapAt {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) {m : Mem} {aP t : ℕ}
    (h : HeapAt m aP (encL (H.F.layout.mux t H.ds).pins)) :
    HeapAt m (aP + 1 + (H.C.K₁ + H.C.K₂)) (encAP (H.F.layout.slices t H.ds)) := by
  have hl := mux_pins_length H t
  have e : encAP (H.F.layout.slices t H.ds) =
      ((encL (H.F.layout.mux t H.ds).pins).drop (1 + (H.C.K₁ + H.C.K₂))).take (2 * H.d * H.d * H.F.layout.outW) :=
    encAP_wordSlice _ _ _ _ (le_of_eq (by rw [hl]; rfl))
  rw [e, Nat.add_assoc]
  refine heapAt_sub h _ _ ?_
  simp only [encL, List.length_map, hl]
  omega

/-! ## Word widths -/

theorem slices_length {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (t : ℕ) :
    ∀ x y a, (H.F.layout.slices t H.ds x y a).length = H.F.layout.outW := by
  intro x y a
  simp [WiredScreenCandidate.Public.slices, WiredScreenCandidate.wordSlice, WiredScreen.wordPins]

theorem aligned_length {d : ℕ} (e f V z : ℕ) (P : ArrayPins d) : ∀ x y a, (aligned e f V z P x y a).length = V := by
  intro x y a
  simp only [aligned, WiredGridRound.output, WiredScreen.resize_length]

/-! ## The fields of the Horner layout -/

section Fields

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) (grid : List ℕ)

theorem lay_kernel : (hlay H b grid).kernel = H.F.K := rfl
theorem lay_z : (hlay H b grid).z = 0 := rfl
theorem lay_o : (hlay H b grid).o = 1 := rfl
theorem lay_ea : (hlay H b grid).ea = H.C.mixBits i := rfl
theorem lay_ez : (hlay H b grid).ez = Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) := rfl
theorem lay_D : (hlay H b grid).D = H.d := rfl
theorem lay_ap : (hlay H b grid).ap = H.F.layout.slices (nxt H b grid) H.ds := rfl
theorem lay_zp : (hlay H b grid).zp = ((phA H b).numbered grid).refs := rfl
theorem lay_base : (hlay H b grid).base = nxt H b grid + (H.F.layout.mux (nxt H b grid) H.ds).gs.length := rfl
theorem lay_offA : (hlay H b grid).offA = (hlay H b grid).base + H.d * H.d * (6 * H.F.K.W) := by
  simp only [ComplexFeedbackArrays.Layout.offA, ComplexFeedbackArrays.Layout.aGs, gauss_length]; rfl
theorem lay_offZ : (hlay H b grid).offZ =
    (hlay H b grid).offA + H.C.drop (i + 1) * H.C.drop (i + 1) * (6 * H.F.K.W) := by
  simp only [ComplexFeedbackArrays.Layout.offZ, ComplexFeedbackArrays.Layout.zGs, gauss_length]; rfl

/-- The base of the feedback gates: the last candidate base, then the selector. -/
theorem base_eq : (hlay H b grid).base =
    bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length +
      (2 + 3 * (1 + (H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW) * H.ds.length) := by
  have h1 : (hlay H b grid).base = nxt H b grid + ((WiredScreenBank.batch H.F.layout.make (nxt H b grid) H.ds).gs.length +
      (2 + 3 * (1 + (H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW) * H.ds.length)) := by
    simp only [hlay, WiredScreenChild.Horner.lay, WiredScreenCandidate.Public.mux, WiredScreenBank.choose,
      List.length_append]
    rw [muxGates_length _ _ _ (lanes_payload _ _ _), batch_lanes_length]
    rfl
  rw [h1, ← batch_len]
  omega

theorem b_le_base : b ≤ (hlay H b grid).base := by
  rw [lay_base, next_eq]; omega

theorem base_le_offA : (hlay H b grid).base ≤ (hlay H b grid).offA := by rw [lay_offA]; omega

theorem offA_le_offZ : (hlay H b grid).offA ≤ (hlay H b grid).offZ := by rw [lay_offZ]; omega

end Fields

/-! ## The progression tables of the row and column maps (`FrontOK.perm`) -/

section Tables

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) (grid : List ℕ)

theorem rr_inl (hOK : FrontOK H) (x : Fin (dim H.C i)) :
    (((hlay H b grid).rr (Sum.inl x) : Fin _) : ℕ) = H.C.drop (i + 1) + x := by
  show ((finSumFinEquiv (H.recipe.perm i (Sum.inl x)) : Fin _) : ℕ) = _
  rw [hOK.perm]
  exact frontPerm_kept _ _ x

theorem rr_inr (hOK : FrontOK H) (x : Fin (H.C.drop (i + 1))) :
    (((hlay H b grid).rr (Sum.inr x) : Fin _) : ℕ) = x := by
  show ((finSumFinEquiv (H.recipe.perm i (Sum.inr x)) : Fin _) : ℕ) = _
  rw [hOK.perm]
  exact frontPerm_internal _ _ x

theorem cc_inl (x : Fin (dim H.C i)) : (((hlay H b grid).cc (Sum.inl x) : Fin _) : ℕ) = x := by
  show ((finSumFinEquiv (Sum.inl x : Fin (dim H.C i) ⊕ Fin (H.C.drop (i + 1))) : Fin _) : ℕ) = _
  simp

theorem cc_inr (x : Fin (H.C.drop (i + 1))) :
    (((hlay H b grid).cc (Sum.inr x) : Fin _) : ℕ) = dim H.C i + x := by
  show ((finSumFinEquiv (Sum.inr x : Fin (dim H.C i) ⊕ Fin (H.C.drop (i + 1))) : Fin _) : ℕ) = _
  simp

theorem ofFn_add (s k : ℕ) : List.ofFn (fun x : Fin k => s + (x : ℕ)) = List.range' s k := by
  apply List.ext_getElem <;> simp

/-- The four tables are sub-lists of `[0, 1, …, D - 1]`. -/
theorem tables (hOK : FrontOK H) :
    List.ofFn (fun x => (((hlay H b grid).rr ∘ Sum.inl) x : ℕ)) = List.range' (H.C.drop (i + 1)) (dim H.C i) ∧
    List.ofFn (fun x => (((hlay H b grid).rr ∘ Sum.inr) x : ℕ)) = List.range' 0 (H.C.drop (i + 1)) ∧
    List.ofFn (fun x => (((hlay H b grid).cc ∘ Sum.inl) x : ℕ)) = List.range' 0 (dim H.C i) ∧
    List.ofFn (fun x => (((hlay H b grid).cc ∘ Sum.inr) x : ℕ)) = List.range' (dim H.C i) (H.C.drop (i + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (congrArg List.ofFn (funext fun x => rr_inl H b grid hOK x)).trans (ofFn_add _ _)
  · exact (congrArg List.ofFn (funext fun x => (rr_inr H b grid hOK x).trans (Nat.zero_add _).symm)).trans
      (ofFn_add 0 _)
  · exact (congrArg List.ofFn (funext fun x => (cc_inl H b grid x).trans (Nat.zero_add _).symm)).trans
      (ofFn_add 0 _)
  · exact (congrArg List.ofFn (funext fun x => cc_inr H b grid x)).trans (ofFn_add _ _)

end Tables

/-! ## Port lengths -/

theorem encPort_length {a b : ℕ} (W : ℕ) (P : Port a b) : (encPort W P).length = a * b * W := by
  simp only [encPort, encL, List.length_map, List.length_flatMap, List.length_range, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]
  ring

end HorG

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

