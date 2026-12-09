import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinGlue
import LinearQuerySynthesis.Consistency.RowLayout.W3i.TwinComb
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinComb
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinComb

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







end Ext

/-! ### Calls on arguments -/


theorem argVals_length (ys : List ℤ) (args : List Atom) : (argVals ys args).length = args.length := by
  simp [argVals]


/-! ### Constant templates -/

section Const

variable {k : ℕ} {pre : List ℤ → Mem → Prop} {B : List ℤ → ℕ}



/-- **One heap cell.** -/
theorem isTwin_push {a : Atom} (ha : a.WS k) (hlit : ∀ xs Z, B xs ≤ Z → a.Lit Z) :
    IsTwin (.push a) k pre (fun _ _ => []) (fun _ => 2) B where
  ws := ha
  run _ m _ _ := by simp [LProg.run]
  work _ _ _ _ := le_refl _
  fits Z xs m _ _ hB hE hM _ h2 := by
    have F : (LProg.push a).Fits Z xs m := by show m.heap.length + 1 < 2 ^ Z; omega
    exact ⟨F, memB_run _ xs m (hlit xs Z hB) hE hM F⟩




end Const

/-! ### Branches -/

theorem IsTwin.ite {p q : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {outP outQ : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (hp : IsTwin p k pre outP W B) (hq : IsTwin q k pre outQ W B) {c : Atom}
    (hc : c.WS k) :
    IsTwin (.ite c p q) k pre (fun xs m => if c.ev xs ≠ 0 then outP xs m else outQ xs m)
      (fun xs => 1 + W xs) B where
  ws := ⟨hc, hp.ws, hq.ws⟩
  run xs m hl hpr := by
    simp only [LProg.run]
    split
    · exact hp.run xs m hl hpr
    · exact hq.run xs m hl hpr
  work xs m hl hpr := by
    simp only [LProg.work]
    split
    · have := hp.work xs m hl hpr; omega
    · have := hq.work xs m hl hpr; omega
  fits Z xs m hl hpr hB hE hM h1 h2 := by
    simp only [LProg.Fits, LProg.run]
    split
    · exact hp.fits Z xs m hl hpr hB hE hM (by omega) (by omega)
    · exact hq.fits Z xs m hl hpr hB hE hM (by omega) (by omega)














end LP

end IBC

end LinearQuerySynthesis

