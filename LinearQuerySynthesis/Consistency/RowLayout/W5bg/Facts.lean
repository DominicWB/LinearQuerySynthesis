import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Out
import LinearQuerySynthesis.Consistency.RowLayout.W5af.RowAsmJ
import LinearQuerySynthesis.Consistency.RowLayout.W5ag.Lib
import LinearQuerySynthesis.Consistency.RowLayout.W5bf.Kit
set_option autoImplicit false

/-! # The values of pieces 2d and 2e in the forms the twins write -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5bgF

open SLC RwC



/-- A prefix of a list read cell by cell. -/
theorem take_eq_map_getD (l : List ℕ) {K : ℕ} (h : K ≤ l.length) :
    l.take K = (List.range K).map (fun t => l.getD t 0) := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simp at h1; omega)]

namespace RowL

variable (L : RecordWordRow.Layout)

theorem letsOK : LetsOK L.es L.o := FbC.letsOK_ofFn (fun j =>
  L.R.preE_vars L.earlier.1 L.earlier.2.1 L.earlier.2.2.1 L.earlier.2.2.2 j.isLt)

theorem es_length : L.es.length = L.R.nPre := by simp [RecordWordRow.Layout.es]

theorem loc_length (j : ℕ) : (L.loc j).length = L.R.W := GateTwin.wout_len _ _ _ _

/-- Bit `t` of the output word `loc j` is TwinLX's `lpo` at `(o + oD + j, t)`. -/
theorem loc_getD (j t : ℕ) :
    (L.loc j).getD t 0 =
      TwinLX.lpo L.R.W L.o (L.es.map Refined.LX.LE.e) (L.o + L.R.oD + j, t) := by
  simp only [TwinLX.lpo, GateTwin.lletsProg_map_e, GateTwin.lwout_map_w, GateTwin.lletsReg_map_e,
    RecordWordRow.Layout.loc]

theorem loc_take (j K : ℕ) (hK : K ≤ L.R.W) :
    (L.loc j).take K = (List.range K).map (fun t =>
      TwinLX.lpo L.R.W L.o (L.es.map Refined.LX.LE.e) (L.o + L.R.oD + j, t)) := by
  rw [take_eq_map_getD _ (by rw [loc_length]; exact hK)]
  exact List.map_congr_left (fun t _ => loc_getD L j t)

/-- The pairs `(v, t)`, `t < K`, of one output word. -/
def prs (v K : ℕ) : List (ℕ × ℕ) := (List.range K).map fun t => (v, t)

theorem loc_take_prs (j K : ℕ) (hK : K ≤ L.R.W) :
    (L.loc j).take K =
      (prs (L.o + L.R.oD + j) K).map (TwinLX.lpo L.R.W L.o (L.es.map Refined.LX.LE.e)) := by
  rw [loc_take L j K hK, prs, List.map_map]; rfl

theorem leftPins_eq (h1 : L.R.K₁ ≤ L.R.W) (h2 : L.R.K₂ ≤ L.R.W) :
    L.leftPins = (prs (L.o + L.R.oD + 0) L.R.K₁).map (TwinLX.lpo L.R.W L.o (L.es.map Refined.LX.LE.e)) ++
      (prs (L.o + L.R.oD + 7) L.R.K₂).map (TwinLX.lpo L.R.W L.o (L.es.map Refined.LX.LE.e)) := by
  rw [RecordWordRow.Layout.leftPins, loc_take_prs L 0 _ h1, loc_take_prs L 7 _ h2]

theorem rightPins_eq (h2 : L.R.K₂ ≤ L.R.W) :
    L.rightPins = List.replicate L.R.K₁ (L.o * L.R.W + L.gs.length) ++
      (prs (L.o + L.R.oD + 8) L.R.K₂).map (TwinLX.lpo L.R.W L.o (L.es.map Refined.LX.LE.e)) := by
  rw [RecordWordRow.Layout.rightPins, loc_take_prs L 8 _ h2]; rfl


theorem lletsOK : Refined.LX.LLetsOK (L.es.map Refined.LX.LE.e) L.o :=
  (GateTwin.lletsOK_map_e L.es L.o).2 (letsOK L)

end RowL

namespace Joined

variable (S : RecordWordRowJoined.Layout)

theorem pins_length : S.pins.length = S.D.o * S.R.W := by
  simp [RecordWordRowJoined.Layout.pins, RecordTerminalBatch.flat]

theorem gateList_length : S.D.gateList.length = S.D.gs.length + 1 := by
  simp [RecordWordRow.Layout.gateList]

theorem gs_length :
    S.gs.length = S.F.gateList.length + (S.D.o * S.R.W + S.D.gs.length + 1) + 1 := by
  rw [RecordWordRowJoined.Layout.gs, List.length_append, WiredProduct.length, pins_length,
    gateList_length]
  omega

theorem freqEnd_eq : S.freqEnd = (S.R.L + 2) * S.R.W + S.F.gateList.length := rfl


end Joined

end W5bgF

end RandomSubcubic

end LinearQuerySynthesis
