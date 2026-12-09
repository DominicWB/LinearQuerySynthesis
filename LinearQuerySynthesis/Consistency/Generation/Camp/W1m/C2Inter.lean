import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.C2Stmt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.GenAB

set_option autoImplicit false

/-! # INTERMEDIATE generation time of Theorem A.2, `O(S_{A.2} (n + p + 1)²)` — not the target -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1m

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin

/-!  ### The four later stages as the stage records -/

/-- Auxiliary specification `STA`. -/
noncomputable def STA : W1k.TStage :=
  ⟨fun n p _ => WireTA.progTA n p (RS.rCh n p), fun n p _ => WireT.src1 n p (RS.rCh n p),
    fun n p _ => WireTA.WTA n p (RS.rCh n p), fun n p _ => WireT.nT n p (RS.rCh n p),
    fun n p _ => WireTA.outTA n p (RS.rCh n p)⟩

/-- Auxiliary specification `SCA`. -/
noncomputable def SCA : W1k.TStage :=
  ⟨fun n p _ => WireCA.progCA n p (RS.rCh n p), fun n p _ => WireC.srcC n p (RS.rCh n p),
    fun n p _ => WireCA.WWA n p (RS.rCh n p), fun n p _ => WireC.nC n p (RS.rCh n p),
    fun n p _ => WireCA.outCA n p (RS.rCh n p)⟩

/-- Auxiliary specification `SRB`. -/
noncomputable def SRB : W1k.TStage :=
  ⟨fun n p _ => WireRB.progRB n p (RS.rCh n p), fun n p _ => WireR.srcR n p (RS.rCh n p),
    fun n p _ => WireRS.WWrS n p (RS.rCh n p), fun n p _ => WireR.nIn n p (RS.rCh n p),
    fun n p _ => WireR.outR n p (RS.rCh n p)⟩

/-- The permutation stage `WireB.permSlot`. -/
noncomputable def SQ : W1k.TStage :=
  ⟨fun n p _ => WireQ.progQ n p, fun n p _ => WireQ.srcQ n p (RS.rCh n p), fun n p _ => WireQ.Wq n p,
    fun n p _ => WireQ.nInq n p, fun n p _ => WireQ.outq n p⟩

/--  **The gate list of the Theorem A.2 circuit is the generic circuit** at these four stages. -/
theorem GwB_eq (n p : ℕ) (Uin : UM n p) : GwB n p Uin = W1k.GwG STA SCA SRB SQ n p Uin := rfl

/--  The width factor of the bound: `cB (c · Tb) ≤ 4 (4000 c + 1)² (n + p + 1)²`. -/
theorem cB_Tb_le (c n p : ℕ) : cB (c * Prm.Tb n p) ≤ 4 * (4000 * c + 1) ^ 2 * (n + p + 1) ^ 2 := by
  have h : 2 * (c * Prm.Tb n p) + 1 ≤ (4000 * c + 1) * (n + p + 1) := by
    unfold Prm.Tb; nlinarith
  calc cB (c * Prm.Tb n p) = 4 * (2 * (c * Prm.Tb n p) + 1) ^ 2 := rfl
    _ ≤ 4 * ((4000 * c + 1) * (n + p + 1)) ^ 2 := by gcongr
    _ = 4 * (4000 * c + 1) ^ 2 * (n + p + 1) ^ 2 := by ring

/-- **Intermediate generation-time proposition** (`C · S_{A.2} · (n + p + 1)²`, i.e. `O(S b²)` with `b = Θ(n + p)`):
the sharper `C · S_{A.2} · v_{A.2}²` bound `IBC.genA2_time_oracleCircB` is proved in `Generation/AFExtra/Frozen.lean`. -/
def GenTimeA2b (A : ℕ → ℕ → ℕ) (G : (n p : ℕ) → UM n p → List Gt) : Prop :=
  ∃ (P : Prog) (C : ℕ), ∀ (n p : ℕ) (Uin : UM n p), 1 ≤ n → AddrP.Adm n p Uin →
    Writes P (inU n p Uin) (serial (EvaluateBit.width (A n p) (G n p Uin).length) (G n p Uin))
      (C * (SA2 n p * (n + p + 1) ^ 2))


end W1m

end IBC

end LinearQuerySynthesis

