import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ad.GlParam
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ad.ParamD
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1aD.Code
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen IBC.F1bW1i

/-- **The F1a parameter record** at width `Z`: a call is valid when its template is below `2^Z` (all
intermediate values, F1a's `Lt`) and its size is below `2^Z`; it costs `25 szNE e · cB Z` (`29 szZE z · cB Z`
for a table test). -/
def gparF (E : Env) (Z : ℕ) : GPar where
  E := E
  Z := Z
  okN e ctx := e.Lt E ctx Z ∧ szNE e < 2 ^ Z
  okT z ctx := z.Lt E ctx Z ∧ szZE z < 2 ^ Z
  cN e := 25 * szNE e * cB Z
  cT z := 29 * szZE z * cB Z

/-- **The layout with the F1a programs** as its parameter calls (at the call base `BB`). -/
def fLay (g T b a D L0 : ℕ) : GLay where
  g := g
  T := T
  b := b
  a := a
  D := D
  L0 := L0
  PN L e c := F1aD.TmplM.neP g T L c e (b + 22 + 21 * D + L0)
  PT L z c := F1aD.testP g T L c z (b + 22 + 21 * D + L0)

theorem fLay_PN (g T b a D L0 : ℕ) :
    ∀ L e c, (fLay g T b a D L0).PN L e c = F1aD.TmplM.neP g T L c e (fLay g T b a D L0).BB := fun _ _ _ => rfl

theorem fLay_PT (g T b a D L0 : ℕ) :
    ∀ L z c, (fLay g T b a D L0).PT L z c = F1aD.testP g T L c z (fLay g T b a D L0).BB := fun _ _ _ => rfl

/-- **The number calls** (`CallN`) for any layout whose `PN` is F1a's program at `BB`. -/
theorem callN_F (Y : GLay) (hPN : ∀ L e c, Y.PN L e c = F1aD.TmplM.neP Y.g Y.T L c e Y.BB) (E : Env) (Z : ℕ)
    (hga : Y.g + 2 + 2 * Y.T ≤ Y.AA) (hfit : Y.BB + Y.AA < 2 ^ Z) : CallN Y (gparF E Z) := by
  intro L c e ctx s hL hcL hok henv hc
  obtain ⟨hlt, hsz⟩ := hok
  have hsz' : F1aD.neSz e < 2 ^ (Z + 1) := by
    have := F1aD.neSz_le_szNE e; rw [pow_succ]; omega
  rw [hPN]
  obtain ⟨h1, h2, h3, h4, h5⟩ := F1aD.neP_pureW e hcL hga hL hfit hlt hsz' henv hc
  refine ⟨h1, NE.lt_root hlt, h2, h3, h4, h5.trans ?_⟩
  have hob := F1aD.NE.ob_lt_szNE e
  have hns := F1aD.neSz_le_szNE e
  exact Nat.mul_le_mul_right _ (by omega)

/-- **The table tests** (`CallT`) for any layout whose `PT` is F1a's test at `BB`. -/
theorem callT_F (Y : GLay) (hPT : ∀ L z c, Y.PT L z c = F1aD.testP Y.g Y.T L c z Y.BB) (E : Env) (Z : ℕ)
    (hga : Y.g + 2 + 2 * Y.T ≤ Y.AA) (hfit : Y.BB + Y.AA < 2 ^ Z) : CallT Y (gparF E Z) := by
  intro L c z ctx s hL hcL hok henv hc
  obtain ⟨hlt, hsz⟩ := hok
  have hsz' : F1aD.zeSz z < 2 ^ (Z + 1) := by
    have := F1aD.zeSz_le_szZE z; rw [pow_succ]; omega
  rw [hPT]
  obtain ⟨h1, h2, h3, h4, h5⟩ := F1aD.testP_pureW z hcL hga hL hfit hlt hsz' henv hc
  refine ⟨h1, h2, h3, h4, h5.trans ?_⟩
  have hob := F1aD.ZE.ob_lt_szZE z
  have hzs := F1aD.zeSz_le_szZE z
  exact Nat.mul_le_mul_right _ (by omega)

/-- **The hypotheses of the interpreter** with the F1a calls. -/
theorem ghyp_F (Y : GLay) (hPN : ∀ L e c, Y.PN L e c = F1aD.TmplM.neP Y.g Y.T L c e Y.BB)
    (hPT : ∀ L z c, Y.PT L z c = F1aD.testP Y.g Y.T L c z Y.BB) (E : Env) (Z : ℕ) (hZ : 3 ≤ Z)
    (hga : Y.g + 2 + 2 * Y.T ≤ Y.a) (hfit : Y.BB + Y.AA < 2 ^ Z) : GHyp Y (gparF E Z) :=
  by
  have ha : Y.g + 2 + 2*Y.T ≤ Y.AA := by unfold GLay.AA; omega
  exact ⟨callN_F Y hPN E Z ha hfit, callT_F Y hPT E Z ha hfit, hZ, hfit, hga⟩

/-- **`fLay`'s hypotheses**: the environment arrays below the interpreter's (`g + 2 + 2T ≤ a`), `BB + AA`
below `2^Z`, `Z ≥ 3`. -/
theorem ghyp_fLay (g T b a D L0 : ℕ) (E : Env) (Z : ℕ) (hZ : 3 ≤ Z) (hga : g + 2 + 2 * T ≤ a)
    (hfit : (fLay g T b a D L0).BB + (fLay g T b a D L0).AA < 2 ^ Z) : GHyp (fLay g T b a D L0) (gparF E Z) :=
  ghyp_F _ (fLay_PN g T b a D L0) (fLay_PT g T b a D L0) E Z hZ hga hfit

end GLM

end D11G

end IBC

end LinearQuerySynthesis
