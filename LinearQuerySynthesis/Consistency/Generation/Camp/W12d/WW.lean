import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.C2Inter
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.RowBnd
import LinearQuerySynthesis.Refined.LinW
import LinearQuerySynthesis.Refined.WireColZ

set_option autoImplicit false

/-!
# The word length of the row stage is linear in `n + p + 1`

The `W` field of `TStageInB` and `TStageInV` asks `1 ≤ S.W ≤ c (n + p + 1)`. For the row stage with
the bit-level decoder (`IBC.W1m.SRB`, word length `WireRS.WWrS n p (rCh n p)`, the corrected row stage:
`WireR.WWr` with the quadratic term `t_D (11 L + 26)` replaced by `32 t_D`) the subtraction cancels exactly
(`WWr = t_D (11 L + 26) + rest`), so the word length is `32 t_D + rest`, linear:

* **`WWrS_eq`**: `WWrS n p r = 32 t_D + 3 (q + 14) + 34 + 2 J + 4 jW + (4 b_P + 2 r + 3 q + 3 K_h + 62) + 64`;
* **`WWrS_le_lin`** (every `r`): `WWrS n p r ≤ 4400000 (n + p + 1) + 300 r`;
* **`SRB_W`**: `1 ≤ SRB.W n p Uin ≤ 4438100 (n + p + 1)` for every `n, p, Uin` (no promise needed).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12d

open Refined Refined.Bin

/-- **The corrected row word length without the subtraction.** -/
theorem WWrS_eq (n p r : ℕ) : WireRS.WWrS n p r =
    32 * WireR.tDw n p r + 3 * (Prm.qQ n p + 14) + 34 + 2 * Prm.J n + 4 * OW.jW n +
      (4 * CfB.bP r (Prm.bB n p) + 2 * r + 3 * Prm.qQ n p + 3 * Prm.Kh n p + 62) + 64 := by
  have hKs : GtC.Ks (Prm.qQ n p) 1 = Prm.qQ n p + 14 := rfl
  have hpF : GtC.pF 1 = 14 := rfl
  unfold WireRS.WWrS WireR.WWr
  rw [hKs, hpF]
  omega

/-- `jW = size J ≤ J`. -/
theorem jW_le (n : ℕ) : OW.jW n ≤ Prm.J n  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Refined.WireP.jW_le, *]

/-- **The corrected row word length is linear**, at every precision `r`. -/
theorem WWrS_le_lin (n p r : ℕ) : WireRS.WWrS n p r ≤ 4400000 * (n + p + 1) + 300 * r := by
  have hK2 : WireC.K2w n p r ≤ 4 * WireM.V n p r := WireC.K2w_le n p r
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hU : GateX.U n p = 16384 * (n + p + 1) := rfl
  have hq := GateX.qQ_le n p
  have hK1 := GateX.K₁_le n p
  have hL := GateX.L_le n p
  have hm := GateX.m_le n p
  have hJ := GateX.J_le n p
  have hKh := GateX.Kh_le n p
  have hb := GateX.bB_le n p
  have hjW := jW_le n
  have hbP : CfB.bP r (Prm.bB n p) = r + 2 * Prm.bB n p + 10 := rfl
  have htD : WireR.tDw n p r =
      2 * (Prm.qQ n p + WireC.K2w n p r + 3 * Prm.K₁ n p + Prm.L n p + fieldDeg n + 2) + 2 := rfl
  rw [WWrS_eq, hbP, htD]
  omega

/-- `1 ≤ WWrS`. -/
theorem one_le_WWrS (n p r : ℕ) : 1 ≤ WireRS.WWrS n p r := by
  rw [WWrS_eq]; omega

/--
 **The `W` field of the row stage** (`TStageInB.W`, `TStageInV.W`): `1 ≤ W ≤ c (n + p + 1)`,
for every input (stronger: no promise).
-/
theorem SRB_W : ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p),
    1 ≤ W1m.SRB.W n p Uin ∧ W1m.SRB.W n p Uin ≤ c * (n + p + 1) := by
  refine ⟨4438100, fun n p _ => ⟨one_le_WWrS n p _, ?_⟩⟩
  have h1 := WWrS_le_lin n p (RS.rCh n p)
  have h2 : RS.rCh n p ≤ 2 * n + 3 * p + 127 := RS.rCh_le n p
  show WireRS.WWrS n p (RS.rCh n p) ≤ _
  omega

/-- The same at the promise, in the form of the `W` fields. -/
theorem SRB_W_adm : ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
    1 ≤ W1m.SRB.W n p Uin ∧ W1m.SRB.W n p Uin ≤ c * (n + p + 1) := by
  obtain ⟨c, h⟩ := SRB_W
  exact ⟨c, fun n p Uin _ => h n p Uin⟩

end W12d

end D12

end IBC

end LinearQuerySynthesis

