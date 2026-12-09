import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.CostR

set_option autoImplicit false

/-! # The template component of `TStageInV2` for the row stage -/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12d

open Exec Gen SLC Refined Refined.XC Refined.Bin Refined.WRowBT W1k

/-- **The `tmpl` field of `TStageInV2` for the row stage**, given its environment generator. -/
theorem SRB_tmplV2
    (hgen : ∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p (_ : UM n p) => envWRBb n p (RS.rCh n p)) g 98) :
    ∃ (q : RT.XP) (E : (n p : ℕ) → UM n p → Env),
      (∀ n p Uin, AddrP.Adm n p Uin → q.eval (E n p Uin) [] = W1m.SRB.prog n p Uin) ∧
      (∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 E g 98) ∧ W1jB.EnvOKA E 98 ∧
      (∃ c : ℕ, ∀ n p Uin, AddrP.Adm n p Uin → xpLtV (E n p Uin) (c * vA2 n p) (c * Prm.Tb n p) [] q) ∧
      ∃ c C : ℕ, ∀ n p Uin, AddrP.Adm n p Uin →
        stepsCostV (W1m.SRB.W n p Uin) (W1m.SRB.nIn n p Uin * W1m.SRB.W n p Uin)
            (W1m.SRB.nIn n p Uin * W1m.SRB.W n p Uin + 1) (c * vA2 n p) (Prm.Tb n p) [(q, E n p Uin, 0)]
            (initS (W1m.SRB.W n p Uin) (W1m.SRB.nIn n p Uin)) ≤
          C * (((W1m.SRB.circ n p Uin).length + W1m.SRB.sz n p Uin) * cB (vA2 n p) + BdA2 n p) :=
  ⟨progRBX, fun n p _ => envWRBb n p (RS.rCh n p),
    fun n p _ _ => progRBX_eval_envWRBb n p (RS.rCh n p), hgen, W1m.envOKA_envWRBb,
    let ⟨c, hc⟩ := SRB_ltv; ⟨c, fun n p Uin hA => hc n p Uin hA.admW⟩, SRB_costV2⟩

end W12d

end D12

end IBC

end LinearQuerySynthesis

