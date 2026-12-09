import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinComb
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinGlue
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinDefs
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




section Const

variable {k : ℕ} {pre : List ℤ → Mem → Prop} {B : List ℤ → ℕ}


end Const



/-! ### Descending loops -/

theorem take_of_len {k : ℕ} {xs : List ℤ} (zs : List ℤ) (h : xs.length = k) : (xs ++ zs).take k = xs := by
  subst h; simp

theorem argVals_snocArg {k : ℕ} {xs : List ℤ} (zs : List ℤ) (hx : xs.length = k) (a : Atom) :
    argVals (xs ++ zs) (idArgs k ++ [a]) = xs ++ [a.ev (xs ++ zs)] := by
  rw [argVals, List.map_append, ← argVals, argVals_idArgs hx]
  rfl

/-- The body of `revLoopP` at index `i` (level `k`): `c - i` (level `k + 1`), `c - i - 1` (level
`k + 2`), then `T` on the parameters and `c - 1 - i`. -/
def revBody (c : Atom) (k : ℕ) (T : LProg) : LProg :=
  .bind .sub c (.var k) (.bind .sub (.var (k + 1)) (.lit 1) (T.call (k + 1) (k + 3) (idArgs k ++ [.var (k + 2)])))

/-- **A descending loop**: `T` at the indices `c - 1, c - 2, …, 0`. -/
def revLoopP (c : Atom) (k : ℕ) (T : LProg) : LProg := .loop c (revBody c k T)

theorem revBody_args_ws {k : ℕ} : ∀ a ∈ idArgs k ++ [Atom.var (k + 2)], a.WS (k + 3) := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · exact idArgs_ws (e := 3) a ha
  · rw [List.mem_singleton.1 ha]; show k + 2 < k + 3; omega

theorem getD_three {xs : List ℤ} {k : ℕ} (hl : xs.length = k) (a b c : ℤ) :
    (xs ++ ([a] ++ ([b] ++ [c]))).getD (k + 2) 0 = c := by
  subst hl; simp [List.getD_eq_getElem?_getD]

theorem argVals_revBody {c : Atom} {k : ℕ} {xs : List ℤ} (hl : xs.length = k) (i : ℤ) :
    argVals (xs ++ [i] ++ [c.ev xs - i] ++ [c.ev xs - i - 1]) (idArgs k ++ [.var (k + 2)]) =
      xs ++ [c.ev xs - i - 1] := by
  have e : xs ++ [i] ++ [c.ev xs - i] ++ [c.ev xs - i - 1] =
      xs ++ ([i] ++ ([c.ev xs - i] ++ [c.ev xs - i - 1])) := by
    simp only [List.append_assoc]
  rw [e, argVals_snocArg _ hl, ev_var_eq, getD_three hl]

/-- The bindings of `revBody` at index `i`. -/
theorem revBody_env {c : Atom} {k : ℕ} (hc : c.WS k) {xs : List ℤ} (hl : xs.length = k) (i : ℤ) :
    Op.sub.app (c.ev (xs ++ [i])) ((Atom.var k).ev (xs ++ [i])) = c.ev xs - i ∧
      Op.sub.app ((Atom.var (k + 1)).ev (xs ++ [i] ++ [c.ev xs - i]))
        ((Atom.lit 1).ev (xs ++ [i] ++ [c.ev xs - i])) = c.ev xs - i - 1 := by
  have g1 : (xs ++ [i]).getD k 0 = i := getD_snoc_len (by simp [hl])
  have g2 : (xs ++ [i] ++ [c.ev xs - i]).getD (k + 1) 0 = c.ev xs - i := getD_snoc_len (by simp [hl])
  refine ⟨?_, ?_⟩
  · rw [atom_ev_append hl hc, ev_var_eq, g1]; rfl
  · rw [ev_var_eq, g2, ev_lit_eq]; rfl

theorem run_revBody {c : Atom} {k : ℕ} (hc : c.WS k) (T : LProg) {xs : List ℤ} (hl : xs.length = k)
    (i : ℤ) (m : Mem) : (revBody c k T).run (xs ++ [i]) m = T.run (xs ++ [c.ev xs - i - 1]) m := by
  obtain ⟨e1, e2⟩ := revBody_env hc hl i
  show (LProg.bind _ _ _ _).run _ _ = _
  rw [LProg.run, e1, LProg.run, e2, run_call (by simp [hl]) (by simp [idArgs_length]) revBody_args_ws,
    argVals_revBody hl]

theorem work_revBody {c : Atom} {k : ℕ} (hc : c.WS k) (T : LProg) {xs : List ℤ} (hl : xs.length = k)
    (i : ℤ) (m : Mem) : (revBody c k T).work (xs ++ [i]) m = 2 + T.work (xs ++ [c.ev xs - i - 1]) m := by
  obtain ⟨e1, e2⟩ := revBody_env hc hl i
  show (LProg.bind _ _ _ _).work _ _ = _
  rw [LProg.work, e1, LProg.work, e2, work_call (by simp [hl]) (by simp [idArgs_length]) revBody_args_ws,
    argVals_revBody hl]
  omega

theorem fits_revBody {c : Atom} {k : ℕ} (hc : c.WS k) (T : LProg) {xs : List ℤ} (hl : xs.length = k)
    (i : ℤ) (Z : ℕ) (m : Mem) : (revBody c k T).Fits Z (xs ++ [i]) m ↔
      (c.ev xs - i).natAbs < 2 ^ Z ∧ (c.ev xs - i - 1).natAbs < 2 ^ Z ∧
        T.Fits Z (xs ++ [c.ev xs - i - 1]) m := by
  obtain ⟨e1, e2⟩ := revBody_env hc hl i
  show (LProg.bind _ _ _ _).Fits _ _ _ ↔ _
  rw [LProg.Fits, e1, LProg.Fits, e2, fits_call (by simp [hl]) (by simp [idArgs_length]) revBody_args_ws,
    argVals_revBody hl]

theorem ws_revBody {c : Atom} {k : ℕ} (hc : c.WS k) {T : LProg} (hT : T.WS (k + 1)) :
    (revBody c k T).WS (k + 1) :=
  ⟨atom_ws_mono (by omega) hc, show k < k + 1 by omega, show k + 1 < k + 2 by omega, trivial,
    by simpa using ws_call (by simp [idArgs_length]) revBody_args_ws T 0 (by simpa using hT)⟩

end LP

end IBC

end LinearQuerySynthesis

