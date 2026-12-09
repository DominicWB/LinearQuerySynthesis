import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.EnvBd
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.RowBnd
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvStmtB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1d.FirstW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1d.PermQ
import LinearQuerySynthesis.Refined.GenCostV
import LinearQuerySynthesis.Refined.StageBd

set_option autoImplicit false

/-!
Added below the copy: the `W1jB.EnvOKA` forms (`EnvStmtB.lean`) at every table count from the environment's
own (`envOKA_envQ'`, `envOKA_envSrcQ'`, `envOKA_envDecW'`, `envOKA_envAdW'`), with witness `c = 4·10⁶`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12bOK

open Exec Gen Gen.PrmC Refined Refined.GenS Refined.Bin Prm

/-! ### Environments from lists -/



section Bounds

variable (n p : ℕ)







theorem width_le_Mg : type_of% @_root_.LinearQuerySynthesis.IBC.W12fE.width_le_Mg :=
  @_root_.LinearQuerySynthesis.IBC.W12fE.width_le_Mg












end Bounds














/-!  ### The `W1jB.EnvOKA` forms -/

theorem envOKA_envQ' (T : ℕ) (hT : 2 ≤ T) : W1jB.EnvOKA (fun n p _ => PermQT.envQ n p) T := by
  refine ⟨4000000, fun n p _ _ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := _root_.LinearQuerySynthesis.IBC.W12fE.envQ_ok n p
  rw [_root_.LinearQuerySynthesis.IBC.W12fE.Mg_eq] at h1
  exact ⟨h1, h2, fun t ht i => h3 t (by omega) i⟩

theorem envOKA_envSrcQ' (T : ℕ) (hT : 3 ≤ T) :
    W1jB.EnvOKA (fun n p _ => PermQT.envSrcQ n p (RS.rCh n p)) T := by
  refine ⟨4000000, fun n p _ _ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := _root_.LinearQuerySynthesis.IBC.W12fE.envSrcQ_ok n p (RS.rCh n p) (_root_.LinearQuerySynthesis.IBC.W12fE.rCh_le n p)
  rw [_root_.LinearQuerySynthesis.IBC.W12fE.Mg_eq] at h1
  exact ⟨h1, h2, fun t ht i => h3 t (by omega) i⟩

theorem envOKA_envDecW' (T : ℕ) (hT : 1 ≤ T) :
    W1jB.EnvOKA (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) T := by
  refine ⟨4000000, fun n p _ _ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := _root_.LinearQuerySynthesis.IBC.W12fE.envDecW_ok n p (RS.rCh n p) (_root_.LinearQuerySynthesis.IBC.W12fE.rCh_le n p)
  rw [_root_.LinearQuerySynthesis.IBC.W12fE.Mg_eq] at h1
  exact ⟨h1, h2, fun t ht i => h3 t (by omega) i⟩

theorem envOKA_envAdW' (T : ℕ) (hT : 2 ≤ T) :
    W1jB.EnvOKA (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) T := by
  refine ⟨4000000, fun n p Uin hA => ?_⟩
  obtain ⟨h1, h2, h3⟩ := _root_.LinearQuerySynthesis.IBC.W12fE.envAdW_ok n p (RS.rCh n p) (_root_.LinearQuerySynthesis.IBC.W12fE.rCh_le n p) Uin hA
  rw [_root_.LinearQuerySynthesis.IBC.W12fE.Mg_eq] at h1
  exact ⟨h1, h2, fun t ht i => h3 t (by omega) i⟩

end W12bOK

end IBC

end LinearQuerySynthesis

