import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.RowDX
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.EnvRBb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.EnvRB
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowBX
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.EnvR

set_option autoImplicit false

/-!
# An environment of the row stage and the template statements

* `envWRD n p r`: the **cut** environment `envWRBb n p r` (every table on the range the stage reads, zero
 elsewhere, `tnB` its largest entry) with the two tables of `ROKD`, cut likewise: number table `5`, the
 pivot-count widths `bR (t_j)` of the decoders (stride `L + 2`), and number table `6`, their size widths `bS`
 (tables `5`, `6` are zero in `envWRBb`); **`rOK_envWRD`**: it fits `ROKD`; **`envWRD_tabOK`**,
 **`envWRD_zero`**: `TabOK`, every table of index `≥ 98` zero (as `envWRBb`);
* **`progRDY_eval_envWRD`**: evaluation of the row-stage template `progRDY` in `envWRD n p r`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

namespace RowDY

open SLC Gen RT XC YC WRowBT DecY

section Params

variable (n p r : ℕ)

/--  The lengths of the cut number tables: `tnRng`, and `J (L + 2)`, `J` for the tables `5`, `6`. -/
def tnRngD (t : ℕ) : ℕ :=
  if t = 5 then Prm.J n * (Prm.L n p + 2) else if t = 6 then Prm.J n else tnRng n p r t

/--  The number tables of the stage, cut: `tnRb`, and the tables `5`, `6` of `ROKD` on their ranges. -/
def tnRDb (t y : ℕ) : ℕ :=
  if t = 5 then
    (if y < Prm.J n * (Prm.L n p + 2) then
      DecC.DPar.bR ((Dl n p r (y / (Prm.L n p + 2))).tt (y % (Prm.L n p + 2))) else 0)
  else if t = 6 then (if y < Prm.J n then (Dl n p r y).bS else 0)
  else tnRb n p r t y

/-- **The environment of the row stage with the Boolean-block decoder** from `(n, p, r)`, cut. -/
def envWRD : Env :=
  { envWRBb n p r with
    tn := tnRDb n p r
    tnB := fun t => lmax ((List.range (tnRngD n p r t)).map (tnRDb n p r t)) }

theorem tnRDb_of {t : ℕ} (h5 : t ≠ 5) (h6 : t ≠ 6) (y : ℕ) : tnRDb n p r t y = tnRb n p r t y := by
  unfold tnRDb
  rw [ite_eq_right h5, ite_eq_right h6]

/-- **The environment fits the row stage.** -/
theorem rOK_envWRD : ROKD n p r (envWRD n p r) :=
  have h := rOK_envWRBb n p r
  { h0 := h.h0, hJ := h.hJ, hL := h.hL, hK := h.hK, hKM := h.hKM, hnIn := h.hnIn, hcW := h.hcW,
    hqe := h.hqe, hq := h.hq, hb := h.hb, hwr := h.hwr, hwi := h.hwi, hpw := h.hpw, hrow := h.hrow,
    hpeu := h.hpeu, hrt := h.hrt, hbn := h.hbn, hca := h.hca, hcm := h.hcm, hmg := h.hmg, heu := h.heu,
    hoRd := h.hoRd, htt := h.htt, hpdR := h.hpdR
    hdec := fun i hi j hj => (tnRDb_of n p r (by omega) (by omega) i).trans (h.hdec i hi j hj)
    hrn := fun i hi j hj => (tnRDb_of n p r (by omega) (by omega) i).trans (h.hrn i hi j hj)
    hc1 := fun i hi j hj => (tnRDb_of n p r (by omega) (by omega) i).trans (h.hc1 i hi j hj)
    hc2 := fun i hi j hj => (tnRDb_of n p r (by omega) (by omega) i).trans (h.hc2 i hi j hj)
    hbk := fun i hi j hj => (tnRDb_of n p r (by omega) (by omega) i).trans (h.hbk i hi j hj)
    hbS := fun i hi => by
      show tnRDb n p r 6 i = _
      unfold tnRDb
      rw [ite_eq_right (show (6 : ℕ) ≠ 5 by decide), ite_eq_left rfl, ite_eq_left hi]
    hbR := fun i hi j hj => by
      show tnRDb n p r 5 (i * (Prm.L n p + 2) + j) = _
      unfold tnRDb
      rw [ite_eq_left rfl, ite_eq_left (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt hi (by omega : j < Prm.L n p + 2)),
        (_root_.LinearQuerySynthesis.Refined.WRowT.rd_eq n p (i := i) (by omega : j < Prm.L n p + 2)).1,
        (_root_.LinearQuerySynthesis.Refined.WRowT.rd_eq n p (i := i) (by omega : j < Prm.L n p + 2)).2] }

/-- **The template of the row stage, in the environment from `(n, p, r)`, is `WireRD.progRD n p r`.** -/
theorem progRDY_eval_envWRD : progRDY.eval (envWRD n p r) [] = WireRD.progRD n p r :=
  progRDY_eval (rOK_envWRD n p r)

/-- The cut tables are zero outside their ranges. -/
theorem tnRDb_out {t y : ℕ} (hy : ¬y < tnRngD n p r t) : tnRDb n p r t y = 0 := by
  unfold tnRngD at hy
  unfold tnRDb
  by_cases h5 : t = 5
  · rw [ite_eq_left h5] at hy
    rw [ite_eq_left h5, ite_eq_right hy]
  · rw [ite_eq_right h5] at hy ⊢
    by_cases h6 : t = 6
    · rw [ite_eq_left h6] at hy
      rw [ite_eq_left h6, ite_eq_right hy]
    · rw [ite_eq_right h6] at hy ⊢
      unfold tnRb
      rw [ite_eq_right hy]

/-- **The cut environment meets `TabOK`.** -/
theorem envWRD_tabOK : (envWRD n p r).TabOK := by
  intro t y
  show tnRDb n p r t y ≤ lmax ((List.range (tnRngD n p r t)).map (tnRDb n p r t))
  by_cases hy : y < tnRngD n p r t
  · have h := getD_le_lmax ((List.range (tnRngD n p r t)).map (tnRDb n p r t)) y
    rwa [getD_map_range _ _ hy] at h
  · rw [tnRDb_out n p r hy]; exact Nat.zero_le _

/-- **Every table of the cut environment of index `≥ 98` is zero** (as `envWRBb`). -/
theorem envWRD_zero : ∀ t, 98 ≤ t → ∀ y, (envWRD n p r).tz t y = 0 ∧ (envWRD n p r).tn t y = 0 := by
  intro t ht y
  refine ⟨(envWRBb_zero n p r t ht y).1, ?_⟩
  show tnRDb n p r t y = 0
  rw [tnRDb_of n p r (by omega) (by omega)]
  exact (envWRBb_zero n p r t ht y).2

end Params

end RowDY

end YGen

end Refined

end LinearQuerySynthesis
