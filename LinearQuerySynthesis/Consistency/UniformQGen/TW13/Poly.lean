import LinearQuerySynthesis.Consistency.UniformQGen.TW13.ProgL
import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Poly

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `Poly f`: `f n p ≤ C (n + p + 1)^j`; closed under sums, constants, envelopes of linear sizes;
* **`np_of_chain`**: a twin over `[n, p]` at every `n p`, with work below a polynomial and width
  `Cb (n + p + 1)`, is an `NPTwin`;
* `np_at`: an `NPTwin` at one `n p`, with any larger width.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW










/-- A constant-width twin raised to a larger width. -/
theorem twin_wide {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W : List ℤ → ℕ} {B B' : ℕ} (h : IsTwin T k pre out W (fun _ => B)) (hB : B ≤ B') :
    IsTwin T k pre out W (fun _ => B') :=
  h.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => hB)

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
