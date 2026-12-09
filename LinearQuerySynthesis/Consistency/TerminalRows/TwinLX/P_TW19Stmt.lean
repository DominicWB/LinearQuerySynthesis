import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.Iface
set_option autoImplicit false

/-!
`LLetsRegTwin`: a twin of the register table of a let-program,
`E = encL ((List.range xs.length).map fun u => lletsReg nIn xs (nIn + u))` (the register of every
variable defined by the program), from the same parameters, heap and hypotheses as `lletsProg_twin`.
Proved as `TW19.lletsReg_twin` (file `P_TW19Main.lean`).
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW19

open IBC IBC.LP Elem SLC Refined Refined.LX

/-- **The register table of a let-program**, as a twin (statement). -/
def LLetsRegTwin : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (nIn : ℕ) (xs : List LE) (a : ℕ),
    IsTwin T 3 (fun ys m => ys = [(nIn : ℤ), (a : ℤ), ((encLEs xs).length : ℤ)] ∧
        HeapAt m a (encLEs xs) ∧ LLetsOK xs nIn)
      (fun _ _ => encL ((List.range xs.length).map fun u => lletsReg nIn xs (nIn + u)))
      (fun _ => C * (nIn + (encLEs xs).length + 1)) (fun _ => C)

end TW19

end TwinLX

end LinearQuerySynthesis
