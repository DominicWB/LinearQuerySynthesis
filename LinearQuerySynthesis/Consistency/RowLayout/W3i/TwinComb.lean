import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinComb
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinGlue
set_option autoImplicit false

/-!
* `IsTwin.ext`: a twin under one binding (a value `f xs m` appended to the parameters); its instances
  `IsTwin.bind`, `IsTwin.hget`, `IsTwin.bget`, `IsTwin.hlen`, `IsTwin.blen`.
* `IsTwin.callT`: a twin called on arguments (any atoms) is a twin over the caller's parameters.
* `isTwin_skip`, `isTwin_out`, `isTwin_push`, `isTwin_outs` (`outsP`): constant templates of atoms.
* `IsTwin.ite`: a branch.
* `IsTwin.revLoop` (`revLoopP`): the body at the indices `K - 1, K - 2, …, 0`, in that order.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen


section Ext

variable {P body : LProg} {k : ℕ} {pre preB : List ℤ → Mem → Prop} {outB : List ℤ → Mem → List ℤ}
  {WB BB : List ℤ → ℕ}


/-- `hlen body`: the heap length. -/
theorem IsTwin.hlen (h : IsTwin body (k + 1) preB outB WB BB)
    (hpre : ∀ xs m, xs.length = k → pre xs m → preB (xs ++ [(m.heap.length : ℤ)]) m)
    (W B : List ℤ → ℕ) (hW : ∀ xs m, xs.length = k → pre xs m → 1 + WB (xs ++ [(m.heap.length : ℤ)]) ≤ W xs)
    (hB : ∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m →
      m.buf.length + W xs < 2 ^ Z → m.heap.length + W xs < 2 ^ Z → BB (xs ++ [(m.heap.length : ℤ)]) ≤ Z) :
    IsTwin (.hlen body) k pre (fun xs m => outB (xs ++ [(m.heap.length : ℤ)]) m) W B :=
  h.ext (P := .hlen body) (f := fun _ m => (m.heap.length : ℤ)) (c := 1) (cond := fun _ _ _ => True)
    h.ws (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ F => F) hpre W B hW
    (fun Z xs m hl hp hBZ hE hM h1 h2 =>
      ⟨trivial, by simpa using hM.2.2.2, hB Z xs m hl hp hBZ hE hM h1 h2⟩)


end Ext




section Const

variable {k : ℕ} {pre : List ℤ → Mem → Prop} {B : List ℤ → ℕ}


end Const





end LP

end IBC

end LinearQuerySynthesis

