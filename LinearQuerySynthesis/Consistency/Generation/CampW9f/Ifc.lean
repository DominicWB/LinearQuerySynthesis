import LinearQuerySynthesis.Consistency.Generation.CampW9f.TermAX
import LinearQuerySynthesis.Consistency.Generation.CampW9f.ColAX
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Stmt

set_option autoImplicit false

/-! # The template statements of the terminal and column stages -/

namespace LinearQuerySynthesis

namespace Refined

open Gen RT XC SLC

/-! ## The size and the bound pairs -/

theorem progTAX_cdA : WTA9.progTAX.cdA [] = (37, 2) := by decide
theorem progCAX_cdA : WCA9.progCAX.cdA [] = (37, 3) := by decide
theorem progTAX_szXP : IBC.F1bW1i.szXP WTA9.progTAX = 6984 := by decide +kernel
theorem progCAX_szXP : IBC.F1bW1i.szXP WCA9.progCAX = 11307 := by decide +kernel

/-- The bounds of the terminal template (the hypothesis `RT.XP.Lt E Z [] q` of `F1bStmtT'`). -/
theorem progTAX_Lt {E : Env} {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (h : 37 * M ^ 2 < 2 ^ Z) :
    WTA9.progTAX.Lt E Z [] :=
  XP.lt_of_cdA hM hE WTA9.progTAX [] [] (BndCD.nil M) (by rw [progTAX_cdA]; exact h)

/-- The bounds of the column template. -/
theorem progCAX_Lt {E : Env} {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (h : 37 * M ^ 3 < 2 ^ Z) :
    WCA9.progCAX.Lt E Z [] :=
  XP.lt_of_cdA hM hE WCA9.progCAX [] [] (BndCD.nil M) (by rw [progCAX_cdA]; exact h)

/-- The counted cost of the terminal template: at most its operation count times `cB Z`. -/
theorem progTAX_cost_le {E : Env} {M Z b : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (hT : E.TabOK) (hZ : 1 ≤ Z)
    (hb : b < 2 ^ Z) (h : 37 * M ^ 2 < 2 ^ Z) :
    (WTA9.progTAX.evalC E b []).cost ≤ WTA9.progTAX.ob E [] * cB Z :=
  XP.cost_le_of_cdA WTA9.progTAX hM hE hT hZ hb (by rw [progTAX_cdA]; exact h)

/-- The counted cost of the column template. -/
theorem progCAX_cost_le {E : Env} {M Z b : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (hT : E.TabOK) (hZ : 1 ≤ Z)
    (hb : b < 2 ^ Z) (h : 37 * M ^ 3 < 2 ^ Z) :
    (WCA9.progCAX.evalC E b []).cost ≤ WCA9.progCAX.ob E [] * cB Z :=
  XP.cost_le_of_cdA WCA9.progCAX hM hE hT hZ hb (by rw [progCAX_cdA]; exact h)

/-- The number of words emitted (`F1bStmtT'`'s `t + |q.eval E []| < 2^Z`). -/
theorem progTAX_eval_length {n p r : ℕ} {E : Env} (hE : WTA9.TOKA n p r E) :
    (WTA9.progTAX.eval E []).length = (WireTA.progTA n p r).length := by
  rw [WTA9.progTAX_eval hE]

theorem progCAX_eval_length (n p r : ℕ) :
    (WCA9.progCAX.eval (WCA9.envCA n p r) []).length = (WireCA.progCA n p r).length := by
  rw [WCA9.progCAX_eval]

/-! ## The output variables (`TStageInB.uoLt`) -/



/--  The number of words of the level blocks: the first entry of level `J` is `n_C + 2` plus them. -/
theorem oc_eq (n p r W : ℕ) : ∀ J, WireCA.oc n p r J = WireC.nC n p r + 2 + (WireCA.blksW n p r W J).length
  | 0 => rfl
  | J + 1 => by
    rw [WireCA.oc, WireCA.blksW, List.length_append, oc_eq n p r W J, WireCA.blkW]
    simp only [List.length_append, List.length_cons, List.length_nil, ClA.ColA_length, WireCA.nE,
      WireCA.nCWL]
    have e : ClA.nCW (WireC.cP n p r W J) (Prm.qQ n p) = ClA.nCW (WireC.cP n p r 0 J) (Prm.qQ n p) := rfl
    omega

/--  **The output variable of the column stage is a variable of the stage.** -/
theorem outCA_lt (n p r : ℕ) : WireCA.outCA n p r < WireC.nC n p r + (WireCA.progCA n p r).length := by
  simp only [WireCA.outCA, oc_eq n p r (WireCA.WWA n p r), WireCA.progCA, List.length_append,
    List.length_cons, List.length_nil]
  omega

end Refined

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-! ## The template statements -/

/-- **F2T9 (stronger form)**: one constant template, its bound pair and size, its value `WireTA.progTA n p r`
in every environment meeting `TOKA`, and an environment meeting it (`TabOK`, zero beyond table `1`). -/
theorem F2T9_tmplS : ∃ q : RT.XP, q.cdA [] = (37, 2) ∧ IBC.F1bW1i.szXP q = 6984 ∧
    (∀ (n p r : ℕ) (E : Env), WTA9.TOKA n p r E → RT.XP.eval E [] q = WireTA.progTA n p r) ∧
    ∀ n p r : ℕ, WTA9.TOKA n p r (WTA9.envTA n p r) ∧ (WTA9.envTA n p r).TabOK ∧
      ∀ t, 1 ≤ t → ∀ i, (WTA9.envTA n p r).tz t i = 0 ∧ (WTA9.envTA n p r).tn t i = 0 :=
  ⟨WTA9.progTAX, progTAX_cdA, progTAX_szXP, fun _ _ _ _ hE => WTA9.progTAX_eval hE,
    fun n p r => ⟨WTA9.tOK_envTA n p r, WTA9.envTA_tabOK n p r, WTA9.envTA_zero n p r⟩⟩

/-- **F2C9 (stronger form)**: one constant template, its bound pair and size, its value
`WireCA.progCA n p r` in `envCA n p r`, which meets `TabOK` and is zero from table `4 · 73` on. -/
theorem F2C9_tmplS : ∃ q : RT.XP, q.cdA [] = (37, 3) ∧ IBC.F1bW1i.szXP q = 11307 ∧
    ∀ n p r : ℕ, RT.XP.eval (WCA9.envCA n p r) [] q = WireCA.progCA n p r ∧ (WCA9.envCA n p r).TabOK ∧
      ∀ t, 4 * 73 ≤ t → ∀ i, (WCA9.envCA n p r).tz t i = 0 ∧ (WCA9.envCA n p r).tn t i = 0 :=
  ⟨WCA9.progCAX, progCAX_cdA, progCAX_szXP,
    fun n p r => ⟨WCA9.progCAX_eval n p r, WCA9.envCA_tabOK n p r, WCA9.envCA_zero n p r⟩⟩

/--
**F2T9**: a constant template whose interpretation is the terminal stage program
`WireTA.progTA` (no angle block).
-/
theorem F2T9_tmpl : ∃ (q : RT.XP) (E : ℕ → ℕ → ℕ → Env), ∀ n p r : ℕ,
    RT.XP.eval (E n p r) [] q = WireTA.progTA n p r :=
  ⟨WTA9.progTAX, WTA9.envTA, fun n p r => WTA9.progTAX_eval_envTA n p r⟩

/--
**F2C9**: a constant template whose interpretation is the column stage program
`WireCA.progCA` (no angle block).
-/
theorem F2C9_tmpl : ∃ (q : RT.XP) (E : ℕ → ℕ → ℕ → Env), ∀ n p r : ℕ,
    RT.XP.eval (E n p r) [] q = WireCA.progCA n p r :=
  ⟨WCA9.progCAX, WCA9.envCA, fun n p r => WCA9.progCAX_eval n p r⟩

end IBC

end LinearQuerySynthesis

