/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import Lean.Util.CollectAxioms

/-! Commands used by the release checks. No synthesis result imports or uses these commands
in its proof. -/

open Lean Elab Command

register_option lqs.verboseChecks : Bool := {
  defValue := false
  descr := "print detailed dependency and endpoint reports in the release checks"
}

/-- Check the actual transitive axiom dependencies of each named declaration. Ordinary
theorem hypotheses are part of its type; they are not additional global axioms. -/
elab "#audit_axioms " "[" ns:ident,* "]" : command => do
  let ids := ns.getElems
  if ids.isEmpty then throwError "no declarations supplied to the axiom audit"
  let verbose := lqs.verboseChecks.get (← getOptions)
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let deps ← collectAxioms name
    for dep in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwErrorAt id m!"{name} depends on an unapproved axiom: {dep}"
    if verbose then logInfo m!"{name} depends on axioms: {deps.toList}"
  logInfo m!"Axiom audit passed for {ids.size} declarations."

/-- Elaborate the original command in both modes. In quiet mode discard only its
informational messages. Warnings and errors still reach the caller. -/
elab "#lqs_detail " cmd:command : command => do
  if lqs.verboseChecks.get (← getOptions) then
    elabCommand cmd
  else
    elabCommand (← `(#guard_msgs (drop info, pass warning, pass error) in $cmd:command))
