import LinearQuerySynthesis.Consistency.UniformQGen.TW13.Progs
import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.ProgL

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`loopA`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

-- encLEs_append mulSteps_succ divSteps_succ




/-! ### Generic: templates, loops, powers of two inside a chain -/



/--  `loopK`, the length check last (the chain style). -/
theorem loopA {body : LProg} {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop}
    (hQ : StableH Q) {c : Atom} (hc : c.WS k) {K : ℕ} (hK : (c.ev xs₀).toNat = K) {f : ℕ → List ℤ}
    {Wb B : ℕ} (hws : body.WS (k + 1))
    (hb : ∀ j < K, IsTwin body (k + 1) (fun ys m => ys = xs₀ ++ [(j : ℤ)] ∧ Q m) (fun _ _ => f j)
      (fun _ => Wb) (fun _ => B)) (hk : xs₀.length = k := by rfl) :
    IsTwin (.loop c body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => (List.range K).flatMap f)
      (fun _ => 2 + K * (Wb + 2)) (fun _ => B) := loopK hk hQ hc hK hws hb





























end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
