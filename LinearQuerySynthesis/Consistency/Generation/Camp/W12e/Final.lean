import LinearQuerySynthesis.Consistency.Generation.Camp.W12e.EnvBC

set_option autoImplicit false

/-! # The template field of `TStageInV2` for the term and column slots -/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12e

open Exec Gen SLC Refined Refined.XC Refined.RT RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k

/-- **The `TStageInV2` template field of the terminal slot** (all but the generator `hgen` proved). -/
theorem tmplV2_term (hEV : EVC2) {T : ℕ} (hT : 1 ≤ T)
    (hgen : ∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => WTA9.envTA n p (RS.rCh n p)) g T)
    (S : TStage) (hp : ∀ n p Uin, S.prog n p Uin = WireTA.progTA n p (RS.rCh n p))
    (hW : ∀ n p Uin, S.W n p Uin = WireTA.WTA n p (RS.rCh n p))
    (hn : ∀ n p Uin, S.nIn n p Uin = WireT.nT n p (RS.rCh n p)) :
    ∃ (q : RT.XP) (E : (n p : ℕ) → UM n p → Env),
      (∀ n p Uin, AddrP.Adm n p Uin → q.eval (E n p Uin) [] = S.prog n p Uin) ∧
      (∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 E g T) ∧ W1jB.EnvOKA E T ∧
      (∃ c : ℕ, ∀ n p Uin, AddrP.Adm n p Uin → xpLtV (E n p Uin) (c * vA2 n p) (c * Prm.Tb n p) [] q) ∧
      ∃ c C : ℕ, ∀ n p Uin, AddrP.Adm n p Uin →
        stepsCostV (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1) (c * vA2 n p)
            (Prm.Tb n p) [(q, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
          C * (((S.circ n p Uin).length + S.sz n p Uin) * cB (vA2 n p) + BdA2 n p) := by
  have hok := envOKA_envTA hT
  have hTO : ∀ n p (Uin : UM n p), AddrP.AdmW n p Uin →
      WTA9.TOKA n p (RS.rCh n p) ((fun n p (_ : UM n p) => WTA9.envTA n p (RS.rCh n p)) n p Uin) :=
    fun n p _ _ => WTA9.tOK_envTA n p _
  exact ⟨WTA9.progTAX, fun n p _ => WTA9.envTA n p (RS.rCh n p),
    fun n p Uin _ => by rw [hp]; exact WTA9.progTAX_eval_envTA n p _, hgen, hok,
    let ⟨c, hc⟩ := term_ltv _ hTO hok; ⟨c, fun n p Uin hA => hc n p Uin hA.admW⟩,
    term_cost2 hEV _ hTO hok S hW hn⟩

/-- **The `TStageInV2` template field of the column slot** (all but the generator `hgen` proved). -/
theorem tmplV2_col (hEV : EVC2) {T : ℕ} (hT : 4 * 73 ≤ T)
    (hgen : ∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => WCA9.envCA n p (RS.rCh n p)) g T)
    (S : TStage) (hp : ∀ n p Uin, S.prog n p Uin = WireCA.progCA n p (RS.rCh n p))
    (hW : ∀ n p Uin, S.W n p Uin = WireCA.WWA n p (RS.rCh n p))
    (hn : ∀ n p Uin, S.nIn n p Uin = WireC.nC n p (RS.rCh n p)) :
    ∃ (q : RT.XP) (E : (n p : ℕ) → UM n p → Env),
      (∀ n p Uin, AddrP.Adm n p Uin → q.eval (E n p Uin) [] = S.prog n p Uin) ∧
      (∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 E g T) ∧ W1jB.EnvOKA E T ∧
      (∃ c : ℕ, ∀ n p Uin, AddrP.Adm n p Uin → xpLtV (E n p Uin) (c * vA2 n p) (c * Prm.Tb n p) [] q) ∧
      ∃ c C : ℕ, ∀ n p Uin, AddrP.Adm n p Uin →
        stepsCostV (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1) (c * vA2 n p)
            (Prm.Tb n p) [(q, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
          C * (((S.circ n p Uin).length + S.sz n p Uin) * cB (vA2 n p) + BdA2 n p) := by
  have hok := envOKA_envCA hT
  exact ⟨WCA9.progCAX, fun n p _ => WCA9.envCA n p (RS.rCh n p),
    fun n p Uin _ => by rw [hp]; exact WCA9.progCAX_eval n p _, hgen, hok,
    let ⟨c, hc⟩ := col_ltv_envCA hok; ⟨c, fun n p Uin hA => hc n p Uin hA.admW⟩,
    col_cost2 hEV _ (fun _ _ _ _ => agreeC_refl _) (fun n p _ _ => WCA9.progCAX_eval n p _) hok S hW hn⟩

/-- The target `TStageInV` template field of the terminal slot (cost at `Zw`). -/
theorem tmplV_term (hEV : EVC2) {T : ℕ} (hT : 1 ≤ T)
    (hgen : ∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => WTA9.envTA n p (RS.rCh n p)) g T)
    (S : TStage) (hp : ∀ n p Uin, S.prog n p Uin = WireTA.progTA n p (RS.rCh n p))
    (hW : ∀ n p Uin, S.W n p Uin = WireTA.WTA n p (RS.rCh n p))
    (hn : ∀ n p Uin, S.nIn n p Uin = WireT.nT n p (RS.rCh n p)) :
    ∃ (q : RT.XP) (E : (n p : ℕ) → UM n p → Env),
      (∀ n p Uin, AddrP.Adm n p Uin → q.eval (E n p Uin) [] = S.prog n p Uin) ∧
      (∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 E g T) ∧ W1jB.EnvOKA E T ∧
      (∃ c : ℕ, ∀ n p Uin, AddrP.Adm n p Uin → xpLtV (E n p Uin) (c * vA2 n p) (c * Prm.Tb n p) [] q) ∧
      ∃ C : ℕ, ∀ n p Uin, AddrP.Adm n p Uin →
        stepsCostV (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1) (vA2 n p)
            (Prm.Tb n p) [(q, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
          C * (((S.circ n p Uin).length + S.sz n p Uin) * cB (vA2 n p) + BdA2 n p) := by
  have hok := envOKA_envTA hT
  have hTO : ∀ n p (Uin : UM n p), AddrP.AdmW n p Uin →
      WTA9.TOKA n p (RS.rCh n p) ((fun n p (_ : UM n p) => WTA9.envTA n p (RS.rCh n p)) n p Uin) :=
    fun n p _ _ => WTA9.tOK_envTA n p _
  exact ⟨WTA9.progTAX, fun n p _ => WTA9.envTA n p (RS.rCh n p),
    fun n p Uin _ => by rw [hp]; exact WTA9.progTAX_eval_envTA n p _, hgen, hok,
    let ⟨c, hc⟩ := term_ltv _ hTO hok; ⟨c, fun n p Uin hA => hc n p Uin hA.admW⟩,
    let ⟨C, hC⟩ := term_cost hEV _ hTO hok S hW hn; ⟨C, fun n p Uin hA => hC n p Uin hA.admW⟩⟩

/-- The target `TStageInV` template field of the column slot (cost at `Zw`). -/
theorem tmplV_col (hEV : EVC2) {T : ℕ} (hT : 4 * 73 ≤ T)
    (hgen : ∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => WCA9.envCA n p (RS.rCh n p)) g T)
    (S : TStage) (hp : ∀ n p Uin, S.prog n p Uin = WireCA.progCA n p (RS.rCh n p))
    (hW : ∀ n p Uin, S.W n p Uin = WireCA.WWA n p (RS.rCh n p))
    (hn : ∀ n p Uin, S.nIn n p Uin = WireC.nC n p (RS.rCh n p)) :
    ∃ (q : RT.XP) (E : (n p : ℕ) → UM n p → Env),
      (∀ n p Uin, AddrP.Adm n p Uin → q.eval (E n p Uin) [] = S.prog n p Uin) ∧
      (∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 E g T) ∧ W1jB.EnvOKA E T ∧
      (∃ c : ℕ, ∀ n p Uin, AddrP.Adm n p Uin → xpLtV (E n p Uin) (c * vA2 n p) (c * Prm.Tb n p) [] q) ∧
      ∃ C : ℕ, ∀ n p Uin, AddrP.Adm n p Uin →
        stepsCostV (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1) (vA2 n p)
            (Prm.Tb n p) [(q, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
          C * (((S.circ n p Uin).length + S.sz n p Uin) * cB (vA2 n p) + BdA2 n p) := by
  have hok := envOKA_envCA hT
  exact ⟨WCA9.progCAX, fun n p _ => WCA9.envCA n p (RS.rCh n p),
    fun n p Uin _ => by rw [hp]; exact WCA9.progCAX_eval n p _, hgen, hok,
    let ⟨c, hc⟩ := col_ltv_envCA hok; ⟨c, fun n p Uin hA => hc n p Uin hA.admW⟩,
    let ⟨C, hC⟩ := col_cost hEV _ (fun _ _ _ _ => agreeC_refl _) (fun n p _ _ => WCA9.progCAX_eval n p _) hok S hW hn;
      ⟨C, fun n p Uin hA => hC n p Uin hA.admW⟩⟩

end W12e

end D12

end IBC

end LinearQuerySynthesis

