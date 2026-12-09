import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.FirstCost

set_option autoImplicit false

/-! # The first stage inputs assembled (type check of the fields) -/

namespace LinearQuerySynthesis

namespace IBC

namespace W12f

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

/--  **`CoreInV` at `(BdA2, vA2)`** from the fields of the other units. -/
theorem coreInV_A2 {T : ℕ} (hT : 1 ≤ T) (f1b : F1bV) (f1a : F1aNETmpl)
    (dec : (∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) g T) ∧
      W1jB.EnvOKA (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) T)
    (ad : (∀ g, 4 ≤ g →
        W1jB.EnvGenZAB BdA2 (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) g T) ∧
      W1jB.EnvOKA (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) T)
    (lv : ∃ BdL : ℕ → ℕ → ℕ, (∀ g, 4 ≤ g → EnvGenLvB BdL g T) ∧
      ∃ C : ℕ, ∀ n p, Prm.J n * BdL n p ≤ C * BdA2 n p)
    (nums : W1jB.NumsInB BdA2 5 (fun n p _ j => [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
      WireP.oA n p (RS.rCh n p), Aw n p].getD j 0) T) :
    CoreInV BdA2 vA2 T :=
  ⟨hT, f1b, f1a, dec, ad, lv, fun n p => W12fE.chFit_wire_rCh n p, nums, let ⟨c, hc⟩ := coreInV_ltv; ⟨c, fun n p Uin hA => hc n p Uin hA.admW⟩, coreInV_cost⟩

/--  **`CoreInV2` at `(BdA2, vA2)`** from the fields of the other units. -/
theorem coreInV2_A2 {T : ℕ} (hT : 1 ≤ T) (f1b : F1bV) (f1a : F1aNETmpl)
    (dec : (∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) g T) ∧
      W1jB.EnvOKA (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) T)
    (ad : (∀ g, 4 ≤ g →
        W1jB.EnvGenZAB BdA2 (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) g T) ∧
      W1jB.EnvOKA (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) T)
    (lv : ∃ BdL : ℕ → ℕ → ℕ, (∀ g, 4 ≤ g → EnvGenLvB BdL g T) ∧
      ∃ C : ℕ, ∀ n p, Prm.J n * BdL n p ≤ C * BdA2 n p)
    (nums : W1jB.NumsInB BdA2 5 (fun n p _ j => [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
      WireP.oA n p (RS.rCh n p), Aw n p].getD j 0) T) :
    CoreInV2 BdA2 vA2 T :=
  ⟨hT, f1b, f1a, dec, ad, lv, fun n p => W12fE.chFit_wire_rCh n p, nums, let ⟨c, hc⟩ := coreInV_ltv; ⟨c, fun n p Uin hA => hc n p Uin hA.admW⟩, coreInV2_cost⟩

end W12f

end IBC

end LinearQuerySynthesis

