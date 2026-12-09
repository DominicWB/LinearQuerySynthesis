import LinearQuerySynthesis.RandomSubcubic.RecordRootFront

/-!
**Input-agnostic shape of the live chosen-array pins** `ChildFrame.chosen`.

* `select_shape`: the package selector (`SelectArray.select`) on candidate rows of the fallback
  width ends at `base + |gates|`, keeps the width, and places its outputs below its end.
* `plan_shape`, `batch_payload`, `choose_shape`: the same for `WiredChoice.plan` and
  `WiredScreenBank.choose`, given candidate payloads of the matrix width.
* `slices_shape`: every slice of `Public.mux` has `outW` pins, each `0` or below the mux end.
* `mux_end_le`: the mux of a `ChildFrame` ends inside its guarded front.
* `chosen_shape`: `(H.chosen j l a).length = outW` and `Below (H.base + H.front.length)`.
No certificate, kernel property, state or tape is assumed.
-/
namespace LinearQuerySynthesis.RandomSubcubic.ColShape
open SLC OracleRecords WiredScreenCandidate

/-- **The selector, structurally.** -/
theorem select_shape (base width : ℕ) (fb : List ℕ) (hfb : fb.length=width) (hb : Below base fb) :
    ∀ cs : List SelectArray.Candidate, (∀ c ∈ cs, c.bits.length=width) →
      (SelectArray.select base fb cs).next=base+(SelectArray.gates (SelectArray.select base fb cs)).length ∧
      (SelectArray.select base fb cs).out.length=width ∧
      Below (SelectArray.select base fb cs).next (SelectArray.select base fb cs).out
  | [], _ => ⟨by simp [SelectArray.select,SelectArray.gates],hfb,hb⟩
  | c :: cs, h => by
    obtain ⟨hn,hl,hbo⟩ := select_shape base width fb hfb hb cs
      (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    have hc : c.bits.length=width := h c List.mem_cons_self
    have eqw : c.bits.length=(SelectArray.select base fb cs).out.length := hc.trans hl.symm
    have ex : SelectArray.select base fb (c :: cs)=SelectArray.extend c (SelectArray.select base fb cs) := rfl
    rw [ex]
    refine ⟨?_,?_,?_⟩
    · show (SelectArray.select base fb cs).next+3*c.bits.length=_
      rw [SelectArray.gates_extend,List.length_append,muxW_length _ _ _ _ eqw,hn]
      omega
    · show (muxOut _ c.bits _).length=width
      rw [Refined.XC.muxOut_length _ _ _ eqw,hc]
    · intro q hq
      have hq' := Refined.XC.muxOut_bound _ _ _ q hq
      show q<(SelectArray.select base fb cs).next+3*c.bits.length
      omega

/-- **The first-passing selector of a candidate bank, structurally.** -/
theorem plan_shape {K : ℕ} (base m : ℕ) (ls : List (WiredChoice.Lane K))
    (h : ∀ t ∈ ls, t.payload.length=m) :
    (WiredChoice.plan base m ls).out.length=WiredChoice.width K m ∧
      Below (base+(WiredChoice.gates base m ls).length) (WiredChoice.plan base m ls).out := by
  have hrow : ∀ c ∈ ls.map (WiredChoice.row base), c.bits.length=WiredChoice.width K m := by
    intro c hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    simp only [WiredChoice.row,WiredChoice.width,List.length_cons,List.length_append,
      List.length_map,List.length_ofFn,h t ht]
    omega
  obtain ⟨hn,hl,hb⟩ := select_shape (base+2) (WiredChoice.width K m)
    (List.replicate (WiredChoice.width K m) base) (List.length_replicate ..)
    (WiredChoice.filler_below base _) _ hrow
  refine ⟨hl,?_⟩
  have g : (WiredChoice.gates base m ls).length=2+(SelectArray.gates (SelectArray.select (base+2)
      (List.replicate (WiredChoice.width K m) base) (ls.map (WiredChoice.row base)))).length := by
    show (WiredChoice.prefixG++_).length=_
    rw [List.length_append]
    rfl
  have e : base+(WiredChoice.gates base m ls).length=
      (SelectArray.select (base+2) (List.replicate (WiredChoice.width K m) base)
        (ls.map (WiredChoice.row base))).next := by
    rw [hn,g]
    omega
  rw [e]
  exact hb

/-- Every lane of a candidate batch carries the payload of its builder. -/
theorem batch_payload {C : Config} (f : WiredScreenBank.Builder C) (m : ℕ)
    (hf : ∀ b u, (f b u).payload.length=m) :
    ∀ (us : List (Code C)) (base : ℕ), ∀ t ∈ (WiredScreenBank.batch f base us).lanes, t.payload.length=m
  | [], _ => by simp [WiredScreenBank.batch]
  | u :: us, base => by
    intro t ht
    have e : (WiredScreenBank.batch f base (u :: us)).lanes=
        (f base u).lane u :: (WiredScreenBank.batch f (base+(f base u).gs.length) us).lanes := rfl
    rw [e,List.mem_cons] at ht
    rcases ht with rfl|ht
    · exact hf base u
    · exact batch_payload f m hf us _ t ht

/-- **The candidate bank's selector, structurally.** -/
theorem choose_shape {C : Config} (f : WiredScreenBank.Builder C) (base m : ℕ) (us : List (Code C))
    (hf : ∀ b u, (f b u).payload.length=m) :
    (WiredScreenBank.choose f base m us).pins.length=WiredChoice.width (C.K₁+C.K₂) m ∧
      Below (base+(WiredScreenBank.choose f base m us).gs.length) (WiredScreenBank.choose f base m us).pins := by
  obtain ⟨hl,hb⟩ := plan_shape (K:=C.K₁+C.K₂) (base+(WiredScreenBank.batch f base us).gs.length) m _
    (batch_payload f m hf us base)
  refine ⟨hl,?_⟩
  have e : base+(WiredScreenBank.choose f base m us).gs.length=
      base+(WiredScreenBank.batch f base us).gs.length+
        (WiredChoice.gates (base+(WiredScreenBank.batch f base us).gs.length) m
          (WiredScreenBank.batch f base us).lanes).length := by
    show base+((WiredScreenBank.batch f base us).gs++_).length=_
    rw [List.length_append]
    omega
  rw [e]
  exact hb

/-- The candidate builder of a public stage writes payloads of the matrix width. -/
theorem make_payload {C : Config} (S : Public C) (b : ℕ) (u : Code C) :
    (S.make b u).payload.length=WiredChoice.matrixWidth S.d S.outW :=
  WiredScreenBank.payload_length S.d S.outW (S.feed b u).full

theorem getD_mem_or {l : List ℕ} {k d q : ℕ} (h : l.getD k d=q) : q ∈ l ∨ q=d := by
  subst h
  by_cases hk : k<l.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    exact List.getD_eq_default _ _ (by omega)

/-- **Word slices of the selector, structurally.** -/
theorem slices_shape {C : Config} (S : Public C) (base : ℕ) (us : List (Code C))
    (i j : Fin S.d) (a : Fin 2) :
    (S.slices base us i j a).length=S.outW ∧
      ∀ q ∈ S.slices base us i j a, q=0 ∨ q<base+(S.mux base us).gs.length := by
  obtain ⟨-,hb⟩ := choose_shape S.make base (WiredChoice.matrixWidth S.d S.outW) us (make_payload S)
  refine ⟨by simp [Public.slices,wordSlice,WiredScreen.wordPins],?_⟩
  intro q hq
  simp only [Public.slices,wordSlice,WiredScreen.wordPins,List.mem_map] at hq
  obtain ⟨t,-,hq⟩ := hq
  rcases getD_mem_or hq with h|h
  · exact Or.inr (hb _ h)
  · exact Or.inl h

section Frame
open RecordRoot RecursiveSchedule
variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

/-- **The selector of a level ends inside its guarded front.** -/
theorem mux_end_le : H.beginMux+(H.F.layout.mux H.beginMux H.ds).gs.length≤H.base+H.front.length := by
  have e1 : H.co=H.Q.qG++WiredScreenStep.gates H.F.stage (H.base+H.Q.qG.length) H.Q.qr H.ds H.V := rfl
  have e2 : H.front=H.co++H.tailG++(H.capG++[SLC.Gt.and H.capBit H.pass]) := rfl
  have e3 : H.beginMux=H.base+H.Q.qG.length+
      (WiredScreenNumber.Stage.phase H.F.layout (H.base+H.Q.qG.length) H.Q.qr).gates.length := rfl
  rw [e2,e1]
  simp only [List.length_append,WiredScreenStep.gates,WiredScreenNumber.Stage.gs,
    WiredScreenChild.Horner.circ]
  have e4 : WiredScreenNumber.Stage.next H.F.layout (H.base+H.Q.qG.length) H.Q.qr=H.beginMux := rfl
  rw [e4,e3]
  omega

theorem base_pos : 0<H.base :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (Enum.equiv (z H.d H.W H.e)).isLt

/-- **The live chosen-array pins, structurally (no certificate).** -/
theorem chosen_shape (j l : Fin (dim H.C (i+1))) (a : Fin 2) :
    (H.chosen j l a).length=H.F.layout.outW ∧ Below (H.base+H.front.length) (H.chosen j l a) := by
  obtain ⟨hl,hq⟩ := slices_shape H.F.layout H.beginMux H.ds j l a
  refine ⟨hl,fun q hmem => ?_⟩
  rcases hq q hmem with h|h
  · rw [h]; exact Nat.lt_of_lt_of_le (base_pos H) (Nat.le_add_right _ _)
  · exact Nat.lt_of_lt_of_le h (mux_end_le H)

/-- The slot width of a level is positive. -/
theorem outW_pos : 1≤H.F.layout.outW := by
  change 1≤WiredRowsFinish.width _ _ _
  unfold WiredRowsFinish.width
  omega

end Frame
end LinearQuerySynthesis.RandomSubcubic.ColShape
