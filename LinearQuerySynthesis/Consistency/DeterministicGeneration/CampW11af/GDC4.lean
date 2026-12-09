import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD4
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.IfcD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.RowDX
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCMInst
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.GenDecB
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowBX
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.Rel
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Pass
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.EnvRBb

set_option autoImplicit false

/-!
# Cost-conjunct bounds for the Boolean-block row stage `SRD` (`srd_cost4`)

Proves `ypBg_progRDY_leX`, `QB_cBTb_leX`, and `srd_cost4` (which takes the environment-congruence
hypothesis `hcong` and wide-constant count hypothesis `hcnt` and exports the existential
`∃ c C, 1 ≤ c ∧ ...`, instantiated in the proof with witness `c = 157286401`); the row-stage input
implication `srd_inputs4_verified` (deriving `TStageInVY4 BdA2 vA2 SRD T` from `98 ≤ T` and
`W1k.TStageInV2W BdA2 vA2 W1m.SRB T`) is proved in `DeterministicGeneration/NewDH/InputsRow.lean`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GDC4

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 Refined.YGen

theorem sum_map_le_of {l : List ℕ} {f g : ℕ → ℕ} (h : ∀ u, f u ≤ g u) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a) ih

/-- **Wide-constant comparison (`ypBg_progRDY_leX`)**: the wide constants of `RowDY.progRDY` are at most
those of `WRowBT.progRBX`. -/
theorem ypBg_progRDY_leX (E : Env) (Zs : ℕ) :
    ypBg E Zs [] RowDY.progRDY ≤ xpBg E Zs [] WRowBT.progRBX := by
  have hblk : ∀ u : ℕ, ypBg E Zs [u] RowDY.blkRDY ≤ xpBg E Zs [u] WRowBT.blkRBX := by
    intro u
    rw [ypBg_blkRDY]
    show xpBg E Zs [u] RowDY.preRX + xpBg E Zs [u] RowDY.postRX ≤
      xpBg E Zs [u] RowDY.preRX + (xpBg E Zs [u] (RelT.XP.rel WRowBT.relD GenS.DecT.levBX) +
        xpBg E Zs [u] RowDY.postRX)
    omega
  show ypBg E Zs [] (YP.ofXP RowDY.pre3X) + (ypBg E Zs [] (YP.loop WRowBT.jN RowDY.blkRDY) +
      ypBg E Zs [] (YP.one (YT.wd (RT.XT.e WRowBT.finRT)))) ≤
    xpBg E Zs [] RowDY.pre3X + (xpBg E Zs [] (RT.XP.loop WRowBT.jN WRowBT.blkRBX) +
      xpBg E Zs [] (RT.XP.one (RT.XT.e WRowBT.finRT)))
  rw [ypBg_ofXP]
  have hl : ypBg E Zs [] (YP.loop WRowBT.jN RowDY.blkRDY) ≤ xpBg E Zs [] (RT.XP.loop WRowBT.jN WRowBT.blkRBX) := by
    simp only [ypBg, xpBg, List.nil_append]
    exact sum_map_le_of hblk
  have hf : ypBg E Zs [] (YP.one (YT.wd (RT.XT.e WRowBT.finRT))) =
      xpBg E Zs [] (RT.XP.one (RT.XT.e WRowBT.finRT)) := rfl
  omega

/-- **`QB_cBTb_leX`**: `N² (N + p) vA2² · cB Tb ≤ 64032004 BdA2`. -/
theorem QB_cBTb_leX (n p : ℕ) :
    (2 ^ n) ^ 2 * (2 ^ n + p) * vA2 n p ^ 2 * cB (Prm.Tb n p) ≤ 64032004 * BdA2 n p := by
  have h : cB (Prm.Tb n p) ≤ 64032004 * (n + p + 1) ^ 2 := by
    unfold cB
    show 4 * (2 * (2000 * (n + p + 1)) + 1) ^ 2 ≤ 64032004 * (n + p + 1) ^ 2
    have h1 : 2 * (2000 * (n + p + 1)) + 1 ≤ 4001 * (n + p + 1) := by omega
    calc 4 * (2 * (2000 * (n + p + 1)) + 1) ^ 2 ≤ 4 * (4001 * (n + p + 1)) ^ 2 := by gcongr
      _ = 64032004 * (n + p + 1) ^ 2 := by ring
  calc (2 ^ n) ^ 2 * (2 ^ n + p) * vA2 n p ^ 2 * cB (Prm.Tb n p)
      ≤ (2 ^ n) ^ 2 * (2 ^ n + p) * vA2 n p ^ 2 * (64032004 * (n + p + 1) ^ 2) := Nat.mul_le_mul_left _ h
    _ = 64032004 * BdA2 n p := by unfold BdA2 SA2; ring

/-- **The cost conjunct of `TStageInVY4.tmpl` for `SRD` (`srd_cost4`)**: given the environment
congruence `hcong` and the row-template wide-constant count `hcnt`, exports `∃ c C, 1 ≤ c ∧ ...`
(proved with witness `c = 157286401`). -/
theorem srd_cost4
    (hcong : ∀ n p Zs : ℕ, xpBg (RowDY.envWRD n p (RS.rCh n p)) Zs [] WRowBT.progRBX =
      xpBg (WRowBT.envWRBb n p (RS.rCh n p)) Zs [] WRowBT.progRBX)
    (hcnt : ∀ n p : ℕ, xpBg (WRowBT.envWRBb n p (RS.rCh n p)) (157286401 * vA2 n p) [] WRowBT.progRBX ≤
      11000000 * ((2 ^ n) ^ 2 * (2 ^ n + p) * vA2 n p ^ 2)) :
    ∃ c C : ℕ, 1 ≤ c ∧ ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
      stepCostVY ycm (RowDY.envWRD n p (RS.rCh n p)) RowDY.progRDY (SRD.W n p Uin) (c * vA2 n p)
          (Prm.Tb n p) ≤
        C * (((SRD.circ n p Uin).length + SRD.sz n p Uin) * cB (vA2 n p) + BdA2 n p) := by
  obtain ⟨C1, hC1⟩ := srd_traffic_ob 157286401
  refine ⟨157286401, C1 + 24358 * 11000000 * 64032004, by norm_num, fun n p Uin hA => ?_⟩
  have h1 := hC1 n p Uin
  have hbg : ycm.bgY (RowDY.envWRD n p (RS.rCh n p)) (157286401 * vA2 n p) RowDY.progRDY ≤
      11000000 * ((2 ^ n) ^ 2 * (2 ^ n + p) * vA2 n p ^ 2) :=
    (ypBg_progRDY_leX _ _).trans (by rw [hcong]; exact hcnt n p)
  have hQ := QB_cBTb_leX n p
  have hsz : ycm.szY RowDY.progRDY = 24358 := ycm_szY_progRDY
  have h2 : ycm.szY RowDY.progRDY * ycm.bgY (RowDY.envWRD n p (RS.rCh n p)) (157286401 * vA2 n p)
      RowDY.progRDY * cB (Prm.Tb n p) ≤ 24358 * 11000000 * 64032004 * BdA2 n p := by
    rw [hsz]
    calc 24358 * ycm.bgY (RowDY.envWRD n p (RS.rCh n p)) (157286401 * vA2 n p) RowDY.progRDY *
          cB (Prm.Tb n p)
        ≤ 24358 * (11000000 * ((2 ^ n) ^ 2 * (2 ^ n + p) * vA2 n p ^ 2)) * cB (Prm.Tb n p) := by gcongr
      _ = 24358 * 11000000 * ((2 ^ n) ^ 2 * (2 ^ n + p) * vA2 n p ^ 2 * cB (Prm.Tb n p)) := by ring
      _ ≤ 24358 * 11000000 * (64032004 * BdA2 n p) := Nat.mul_le_mul_left _ hQ
      _ = 24358 * 11000000 * 64032004 * BdA2 n p := by ring
  have h3 : (C1 + 24358 * 11000000 * 64032004) * BdA2 n p ≤
      (C1 + 24358 * 11000000 * 64032004) * (((SRD.circ n p Uin).length + SRD.sz n p Uin) * cB (vA2 n p) +
        BdA2 n p) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have h4 : (C1 + 24358 * 11000000 * 64032004) * BdA2 n p = C1 * BdA2 n p + 24358 * 11000000 * 64032004 * BdA2 n p := by
    ring
  calc stepCostVY ycm (RowDY.envWRD n p (RS.rCh n p)) RowDY.progRDY (SRD.W n p Uin) (157286401 * vA2 n p)
        (Prm.Tb n p)
      = (ycm.szY RowDY.progRDY * (ycm.obY (RowDY.envWRD n p (RS.rCh n p)) RowDY.progRDY + 1) + SRD.W n p Uin + 1) *
          cB (157286401 * vA2 n p) + ycm.szY RowDY.progRDY * ycm.bgY (RowDY.envWRD n p (RS.rCh n p))
          (157286401 * vA2 n p) RowDY.progRDY * cB (Prm.Tb n p) := rfl
    _ ≤ C1 * BdA2 n p + 24358 * 11000000 * 64032004 * BdA2 n p := Nat.add_le_add h1 h2
    _ ≤ _ := by rw [← h4]; exact h3


end GDC4

end D11G

end IBC

end LinearQuerySynthesis
