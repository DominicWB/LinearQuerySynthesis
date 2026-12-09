/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.Basic
import Mathlib.Tactic.Linarith

/-!
# Counted generation: a tactic for cost bounds

`cn_bound Z` adds, for every term `cN a b` of the goal, the bound `cN a b ≤ cB Z` (by
`cN_le_cB`, the two operands bounded below `2^Z` by `omega`); the bounds it cannot prove are
skipped. `cost_close Z` then replaces every cost term (`cN a b`, `x.cost`) by a variable, so that
the arithmetic inside them is invisible, and closes the goal by `linarith` (`omega` is very slow
on long sums).
-/

namespace LinearQuerySynthesis

namespace Gen

open Lean Elab Tactic Meta

/-- The terms `cN a b` of an expression. -/
partial def collectCN (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := if e.isAppOfArity ``Exec.cN 2 && !acc.contains e then acc.push e else acc
  match e with
  | .app f a => collectCN a (collectCN f acc)
  | .lam _ t b _ => collectCN b (collectCN t acc)
  | .forallE _ t b _ => collectCN b (collectCN t acc)
  | .letE _ t v b _ => collectCN b (collectCN v (collectCN t acc))
  | .mdata _ b => collectCN b acc
  | .proj _ _ b => collectCN b acc
  | _ => acc

/-- `cn_bound Z`: the bound `cN a b ≤ cB Z` for every `cN a b` of the goal. -/
elab "cn_bound " Zs:term : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let cns := collectCN tgt #[]
  for e in cns do
    let a := e.appFn!.appArg!
    let b := e.appArg!
    let aS ← Term.exprToSyntax a
    let bS ← Term.exprToSyntax b
    try
      evalTactic (← `(tactic| have := cN_le_cB (Z := $Zs) (a := $aS) (b := $bS) (by omega)
        (by omega)))
    catch _ => pure ()

/-- The cost terms (`cN a b`, `x.cost`) of an expression. -/
partial def collectAtoms (e : Expr) (acc : Array Expr) : Array Expr :=
  let isAtom := e.isAppOfArity ``Exec.cN 2 || e.isAppOfArity ``Exec.Cnt.cost 2 ||
    (match e with | .proj ``Exec.Cnt 1 _ => true | _ => false)
  if isAtom then (if acc.contains e then acc else acc.push e) else
  match e with
  | .app f a => collectAtoms a (collectAtoms f acc)
  | .lam _ t b _ => collectAtoms b (collectAtoms t acc)
  | .forallE _ t b _ => collectAtoms b (collectAtoms t acc)
  | .letE _ t v b _ => collectAtoms b (collectAtoms v (collectAtoms t acc))
  | .mdata _ b => collectAtoms b acc
  | _ => acc

/-- Every cost term of the goal replaced by a variable (in the goal and the hypotheses). -/
elab "cost_gen" : tactic => do
  let tgt ← withMainContext do instantiateMVars (← getMainTarget)
  let atoms := collectAtoms tgt #[]
  for e in atoms do
    withMainContext do
      let eS ← Term.exprToSyntax e
      evalTactic (← `(tactic| generalize $eS = _x at *))

/-- `cost_close Z`: the bounds of `cn_bound Z`, every cost term replaced by a variable, then
`linarith`. -/
elab "cost_close " Zs:term : tactic => do
  evalTactic (← `(tactic| cn_bound $Zs))
  let tgt ← withMainContext do instantiateMVars (← getMainTarget)
  let atoms := collectAtoms tgt #[]
  for e in atoms do
    withMainContext do
      let eS ← Term.exprToSyntax e
      evalTactic (← `(tactic| generalize $eS = _x at *))
  evalTactic (← `(tactic| linarith))

end Gen

end LinearQuerySynthesis
