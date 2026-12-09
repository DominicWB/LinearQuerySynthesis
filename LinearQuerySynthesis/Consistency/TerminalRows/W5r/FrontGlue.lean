import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Out
import LinearQuerySynthesis.SelCirc.Input
import LinearQuerySynthesis.Consistency.TerminalRows.W5r.FrontRsz
set_option autoImplicit false

/-!
Lengths of gate encodings, the output wires of a compiled let-program through TwinLX's `lpo` (
bridges), the jobs of `RecordTerminalJobs.Op` as a concatenation, and the fit-width arithmetic.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FrontW5r

open IBC IBC.LP SLC TwinRC RecordTerminalFront RecordTerminalJobs

theorem encGtL_length : type_of% @_root_.LinearQuerySynthesis.TwinRC.length_encGtL :=
  @_root_.LinearQuerySynthesis.TwinRC.length_encGtL

theorem map_range_getD_nat : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.map_range_getD :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.map_range_getD

/-- **The output wires of a compiled let-program, through `lpo`.** -/
theorem lpo_pairs (W n n0 c : ℕ) (es : List WExp) :
    (pairsL n0 c W).map (TwinLX.lpo W n (es.map Refined.LX.LE.e)) =
      (List.range c).flatMap fun j => wout W n (letsProg n es) (letsReg n es (n0 + j)) := by
  simp only [pairsL, List.map_flatMap, List.map_map]
  apply List.flatMap_congr
  intro j _
  have e : ∀ t, TwinLX.lpo W n (es.map Refined.LX.LE.e) (n0 + j, t) =
      (wout W n (letsProg n es) (letsReg n es (n0 + j))).getD t 0 := by
    intro t
    simp only [TwinLX.lpo, GateTwin.lletsProg_map_e, GateTwin.lletsReg_map_e, GateTwin.lwout_map_w]
  simp only [Function.comp_def, e]
  have := map_range_getD_nat (wout W n (letsProg n es) (letsReg n es (n0 + j)))
  rwa [wout_length] at this

theorem jobs_eq (A : RecordTerminalJobs.Op) (base : ℕ) (p : ℕ → ℕ → List ℕ) :
    ∀ n : ℕ, A.jobs base p n = (List.range n).flatMap fun k => A.one (base + k * A.size) (p k)
  | 0 => rfl
  | n + 1 => by rw [RecordTerminalJobs.Op.jobs, jobs_eq A base p n, List.range_succ, List.flatMap_append]; simp

theorem lt_of_size {v B Z : ℕ} (hv : v ≤ B) (hZ : B.size ≤ Z) : v < 2 ^ Z :=
  lt_of_le_of_lt hv (lt_of_lt_of_le (Nat.lt_size_self B) (Nat.pow_le_pow_right (by norm_num) hZ))

theorem natAbs_lt_of_size {v : ℤ} {B Z : ℕ} (h0 : 0 ≤ v) (hv : v ≤ (B : ℤ)) (hZ : B.size ≤ Z) :
    v.natAbs < 2 ^ Z := by
  have := lt_of_size (v := v.natAbs) (B := B) (by omega) hZ
  exact this

theorem size_mono : type_of% @_root_.LinearQuerySynthesis.SelC.size_le_of_le :=
  @_root_.LinearQuerySynthesis.SelC.size_le_of_le

end FrontW5r

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
