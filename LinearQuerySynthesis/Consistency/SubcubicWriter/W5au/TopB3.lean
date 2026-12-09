import LinearQuerySynthesis.Consistency.SubcubicWriter.W5au.TopStagePf

set_option autoImplicit false

/-!
# Four column-stage connector twins from the stage theorem (`c1_twin_of` … `c2out_twin_of`)

The gates before a reader are counted: `G.floorsG ++ G.phaseG` for `G.c₁` (base `G.base₂`), and in
addition `G.c₁.code` for `G.c₂` (base `G.base₃`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5au

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK IBC.LP.W5au SLC TwinRC ColumnWords

theorem RowStage.congr {V V' : ∀ {P : RecordColumn.Shape} {d : ℕ}, Plan P d → List ℤ} (h : RowStage V)
    (e : ∀ {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d), V G = V' G) : RowStage V' := by
  obtain ⟨T, c, j, h⟩ := h
  exact ⟨T, c, j, fun P d G wa wz aA aZ aR aT aL aRR aDR aCR =>
    (h P d G wa wz aA aZ aR aT aL aRR aDR aCR).mono (fun _ _ _ hp => hp) (fun _ _ _ _ => e G)
      (fun _ => le_rfl) (fun _ => le_rfl)⟩

theorem RowStage.seq {V₁ V₂ : ∀ {P : RecordColumn.Shape} {d : ℕ}, Plan P d → List ℤ} (h₁ : RowStage V₁)
    (h₂ : RowStage V₂) : RowStage fun G => V₁ G ++ V₂ G := by
  obtain ⟨T₁, c₁, j₁, h₁⟩ := h₁
  obtain ⟨T₂, c₂, j₂, h₂⟩ := h₂
  refine ⟨.seq T₁ T₂, c₁ + c₂, j₁ + j₂, fun P d G wa wz aA aZ aR aT aL aRR aDR aCR => ?_⟩
  have m₁ := (h₁ P d G wa wz aA aZ aR aT aL aRR aDR aCR).mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl)
    (fun _ => planWork_mono G wa wz (c' := c₁) le_rfl (Nat.le_add_right j₁ j₂))
    (fun _ => planFit_mono G wa wz (Nat.le_add_right c₁ c₂) (Nat.le_add_right j₁ j₂))
  have m₂ := (h₂ P d G wa wz aA aZ aR aT aL aRR aDR aCR).mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl)
    (fun _ => planWork_mono G wa wz (c' := c₂) le_rfl (Nat.le_add_left j₂ j₁))
    (fun _ => planFit_mono G wa wz (Nat.le_add_left c₂ c₁) (Nat.le_add_left j₂ j₁))
  refine (m₁.seq m₂ (fun xs m _ hp => ⟨hp.1, ?_⟩)).mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl)
    (fun _ => le_of_eq (by simp only [planWork]; ring)) (fun _ => le_rfl)
  obtain ⟨t, ht⟩ := run_hprefix T₁ xs m
  exact hmono_planHeap G wa wz aA aZ aR aT aL aRR aDR aCR m _ hp.2 ⟨t, ht.symm⟩

theorem encGtL_append (a b : List Gt) : encGtL (a ++ b) = encGtL a ++ encGtL b := by
  simp [encGtL, List.flatMap_append]

theorem base₂_eq {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) :
    G.base₂ = G.base + (G.floorsG ++ G.phaseG).length := by
  simp only [Plan.base₂, Plan.base₁, List.length_append]; omega

theorem base₃_eq {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) :
    G.base₃ = G.base + (G.floorsG ++ G.phaseG ++ G.c₁.code).length := by
  simp only [Plan.base₃, base₂_eq, List.length_append]; omega

section Rows

variable (hFl0 : RowStage fun G => encGtL G.floorsG) (hPh : RowStage fun G => encGtL G.phaseG)
  (hF : RowStage fun G => encF G) (hA : RowStage fun G => encA G) (hFl : RowFlen) (hAl : RowAplen)
  (hS : RowSize) (hR : RowResize)

include hFl0 hPh in
theorem pre1 : RowStage fun G => encGtL (G.floorsG ++ G.phaseG) :=
  (hFl0.seq hPh).congr fun _ => (encGtL_append _ _).symm

include hFl0 hPh hF hA hFl hAl hS hR in
/-- **B3: the first-lookup reader's gates** `G.c₁.code`. -/
theorem c1_twin_of (hC : RowConn fun c => encGtL c.code) : RowStage fun G => encGtL G.c₁.code :=
  (stage_twin (fun G => G.floorsG ++ G.phaseG) (pre1 hFl0 hPh) hF hA hFl hAl hS hR hC false).congr
    fun G => by simp only [Bool.false_eq_true, ite_false, Plan.c₁, base₂_eq]

include hFl0 hPh hF hA hFl hAl hS hR in
/-- **B3: the first-lookup reader's output word** `G.c₁.out`. -/
theorem c1out_twin_of (hC : RowConn fun c => encL c.out) : RowStage fun G => encL G.c₁.out :=
  (stage_twin (fun G => G.floorsG ++ G.phaseG) (pre1 hFl0 hPh) hF hA hFl hAl hS hR hC false).congr
    fun G => by simp only [Bool.false_eq_true, ite_false, Plan.c₁, base₂_eq]

include hFl0 hPh hF hA hFl hAl hS hR in
/-- **B3: the second-lookup reader's gates** `G.c₂.code`. -/
theorem c2_twin_of (hC : RowConn fun c => encGtL c.code) : RowStage fun G => encGtL G.c₂.code :=
  (stage_twin (fun G => G.floorsG ++ G.phaseG ++ G.c₁.code)
    (((pre1 hFl0 hPh).seq (c1_twin_of hFl0 hPh hF hA hFl hAl hS hR hC)).congr
      fun G => (encGtL_append _ _).symm) hF hA hFl hAl hS hR hC true).congr
    fun G => by simp only [ite_true, Plan.c₂, base₃_eq]

include hFl0 hPh hF hA hFl hAl hS hR in
/-- **B3: the second-lookup reader's output word** `G.c₂.out`. -/
theorem c2out_twin_of (hC : RowConn fun c => encGtL c.code) (hO : RowConn fun c => encL c.out) :
    RowStage fun G => encL G.c₂.out :=
  (stage_twin (fun G => G.floorsG ++ G.phaseG ++ G.c₁.code)
    (((pre1 hFl0 hPh).seq (c1_twin_of hFl0 hPh hF hA hFl hAl hS hR hC)).congr
      fun G => (encGtL_append _ _).symm) hF hA hFl hAl hS hR hO true).congr
    fun G => by simp only [ite_true, Plan.c₂, base₃_eq]

end Rows

end W5au

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis

