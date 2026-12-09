import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.GenAB

set_option autoImplicit false

/-!
`PhT.phX` reads table `0` only, so cutting the phase environment to its table `0` (`cut1`, as the level
loader `EnvGenLvB` writes it) changes neither its entries nor, therefore, the first stage's steps:
`runSteps (firstSteps n p Uin) = runSteps (pwSteps (FirstWT.pWEnvs n p (RS.rCh n p) Uin))`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS

theorem phX_cut1 (E : Env) : PhT.phX.eval (cut1 E) [] = PhT.phX.eval E [] := rfl

/-- One level with its phase environment cut gives the same entries. -/
theorem lvSteps_cut (V : LvT.LvEnvs) (c : ℕ) :
    runSteps (lvSteps { V with st := { V.st with Eph := cut1 V.st.Eph } } c) = runSteps (lvSteps V c) :=
  rfl

/-- **The cut chain gives the same entries.** -/
theorem chSteps_cut (n p : ℕ) : ∀ (i c : ℕ),
    runSteps (chSteps (chCut n p) i c) = runSteps (chSteps (PrmC.chEnvsOf (PrmC.lvDs n p)) i c)
  | 0, _ => rfl
  | i + 1, c => by
    simp only [chSteps, runSteps_append, runSteps_cons]
    rw [chSteps_cut n p i]
    exact congrArg (· ++ _) (lvSteps_cut _ _)

/-- **The steps the machine runs give the first stage's entries.** -/
theorem firstSteps_run (n p : ℕ) (Uin : UM n p) :
    runSteps (firstSteps n p Uin) = runSteps (pwSteps (FirstWT.pWEnvs n p (RS.rCh n p) Uin)) := by
  simp only [firstSteps, pwSteps, runSteps_cons]
  exact congrArg (_ ++ ·) (congrArg (_ ++ ·) (chSteps_cut n p _ _))

/-- **The machine's steps compile to the first stage's gates and final state.** -/
theorem firstSteps_fold (n p : ℕ) (Uin : UM n p) (W z0 z1 : ℕ) (σ : CSt) :
    foldS W z0 z1 (firstSteps n p Uin) σ = foldS W z0 z1 (pwSteps (FirstWT.pWEnvs n p (RS.rCh n p) Uin)) σ := by
  obtain ⟨k, R, vm, t, nv⟩ := σ
  rw [foldS_eq, foldS_eq, firstSteps_run]

end W1k

end IBC

end LinearQuerySynthesis

