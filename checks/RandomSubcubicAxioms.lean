import LinearQuerySynthesis.RandomSubcubic
import Lean.Util.CollectAxioms

/-! Fail, rather than just print a warning, on any non-foundational axiom in
any public theorem of this optional namespace. The external published inputs
are propositions in theorem types and are documented separately. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if (`LinearQuerySynthesis.RandomSubcubic).isPrefixOf name then
      match info with
      | .axiomInfo _ => throwError "unexpected axiom declaration: {name}"
      | .thmInfo _ =>
        let deps ← Lean.collectAxioms name
        for dep in deps do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
            throwError "{name} depends on an unapproved axiom: {dep}"
        checked := checked + 1
      | _ => pure ()
  if checked == 0 then throwError "no randomised appendix theorems were audited"
  logInfo m!"Audited {checked} theorem declarations in the randomised appendix namespace."
