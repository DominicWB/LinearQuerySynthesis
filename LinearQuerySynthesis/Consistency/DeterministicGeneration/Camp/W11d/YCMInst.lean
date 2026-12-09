import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCMRow
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.IfcD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.LevDT
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.RowDX
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.Rel

set_option autoImplicit false

/-! Supporting definitions and lemmas (`YT.noWd`, `YP.noWd`, `ytBg_noWd`, `ypBg_noWd`, `YT.noWd_rel`, `YP.noWd_rel`, ...). -/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

open Gen RT

/-! ### Templates without word entries -/

/-- An entry template without word entries. -/
def YT.noWd : YT → Bool
  | .wd _ => false
  | .ite _ _ _ a b => a.noWd && b.noWd
  | _ => true

/-- A program template without word entries. -/
def YP.noWd : YP → Bool
  | .nil => true
  | .one t => t.noWd
  | .app p q => p.noWd && q.noWd
  | .ofFn _ t => t.noWd
  | .loop _ q => q.noWd
  | .letN _ q => q.noWd

theorem ytBg_noWd (E : Env) (Zs : ℕ) : ∀ (t : YT) (ctx : List ℕ), t.noWd = true → ytBg E Zs ctx t = 0
  | .wd _, _, h => by simp [YT.noWd] at h
  | .bc1 _ _, _, _ => rfl
  | .bcE _ _, _, _ => rfl
  | .bcH _ _ _, _, _ => rfl
  | .raw _ _, _, _ => rfl
  | .ite _ _ _ a b, ctx, h => by
    simp only [YT.noWd, Bool.and_eq_true] at h
    simp only [ytBg, ytBg_noWd E Zs a ctx h.1, ytBg_noWd E Zs b ctx h.2, ite_self]

/-- **A template without word entries has no wide constant.** -/
theorem ypBg_noWd (E : Env) (Zs : ℕ) : ∀ (q : YP) (ctx : List ℕ), q.noWd = true → ypBg E Zs ctx q = 0
  | .nil, _, _ => rfl
  | .one t, ctx, h => ytBg_noWd E Zs t ctx h
  | .app p q, ctx, h => by
    simp only [YP.noWd, Bool.and_eq_true] at h
    simp only [ypBg, ypBg_noWd E Zs p ctx h.1, ypBg_noWd E Zs q ctx h.2]
  | .ofFn _ t, ctx, h => by
    simp only [ypBg]
    rw [List.map_congr_left fun u _ => ytBg_noWd E Zs t _ h]
    simp
  | .loop _ q, ctx, h => by
    simp only [ypBg]
    rw [List.map_congr_left fun u _ => ypBg_noWd E Zs q _ h]
    simp
  | .letN _ q, ctx, h => ypBg_noWd E Zs q _ h

theorem YT.noWd_rel (R : RelT.Rel) : ∀ t : YT, (YT.rel R t).noWd = t.noWd
  | .wd _ => rfl
  | .bc1 _ _ => rfl
  | .bcE _ _ => rfl
  | .bcH _ _ _ => rfl
  | .raw _ _ => rfl
  | .ite _ _ _ a b => by simp only [YT.rel, YT.noWd, YT.noWd_rel R a, YT.noWd_rel R b]

theorem YP.noWd_rel (R : RelT.Rel) : ∀ q : YP, (YP.rel R q).noWd = q.noWd
  | .nil => rfl
  | .one t => YT.noWd_rel R t
  | .app p q => by simp only [YP.rel, YP.noWd, YP.noWd_rel R p, YP.noWd_rel R q]
  | .ofFn _ t => YT.noWd_rel R t
  | .loop _ q => YP.noWd_rel R q
  | .letN _ q => YP.noWd_rel R q

/-- The decoder template has only Boolean blocks. -/
theorem levDY_noWd : DecY.levDY.noWd = true := by decide +kernel

/-- **A level of the row stage has the wide constants of its two word parts.** -/
theorem ypBg_blkRDY (E : Env) (Zs i : ℕ) :
    ypBg E Zs [i] RowDY.blkRDY = IBC.D12.xpBg E Zs [i] RowDY.preRX + IBC.D12.xpBg E Zs [i] RowDY.postRX := by
  have h0 : ypBg E Zs [i] (YP.rel RowDY.relDD DecY.levDY) = 0 :=
    ypBg_noWd E Zs _ _ (by rw [YP.noWd_rel]; exact levDY_noWd)
  show ypBg E Zs [i] (YP.ofXP RowDY.preRX) +
      (ypBg E Zs [i] (YP.rel RowDY.relDD DecY.levDY) + ypBg E Zs [i] (YP.ofXP RowDY.postRX)) = _
  rw [ypBg_ofXP, ypBg_ofXP, h0, Nat.zero_add]

end YGen

end Refined

namespace IBC

namespace D11G

open Gen Refined Refined.RT Refined.YGen

/--
 **The Boolean-block template cost model**: the sizes, the operation count `ob`, the two-width
bound `ypLtV` and the wide constants `ypBg` of a template with Boolean blocks.
-/
noncomputable def ycm : YCM where
  szY := szYP
  obY E q := q.ob E []
  LtY E Zs Zb q := ypLtV E Zs Zb [] q
  bgY E Zs q := ypBg E Zs [] q


theorem ycm_szY_progRDY : ycm.szY RowDY.progRDY = 24358 := szYP_progRDY


/-- **The first term of `stepCostVY` for the row stage at `c · v_{A.2}`** (template `progRDY`, environment
`envWRD`, word length `W = SRD.W`): at most `C · BdA2`. -/
theorem srd_traffic_ob (c : ℕ) : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p),
    (ycm.szY RowDY.progRDY * (ycm.obY (RowDY.envWRD n p (RS.rCh n p)) RowDY.progRDY + 1) + SRD.W n p Uin + 1) *
      cB (c * vA2 n p) ≤ C * D12.BdA2 n p := by
  obtain ⟨C, hC⟩ := RowDY.progRDY_trafficOb c
  exact ⟨C, fun n p _ => hC n p⟩


end D11G

end IBC

end LinearQuerySynthesis
