import LinearQuerySynthesis.Consistency.TerminalRows.TwinRC.Iface
import LinearQuerySynthesis.Consistency.GenA2KillC5X
import LinearQuerySynthesis.Consistency.GenA2Statements
set_option autoImplicit false

/-!
Inputs and outputs are written in the encodings of unit TwinRC (`Iface`), so that the
outputs here feed its twins (`bennett_twin`, `perm_twin`, `phase_twin`) unchanged: straight-line
gates as `encGtL`, position maps as `tbl N pos`, pairs as `encPr`. New encodings, four numbers per
token or instruction:

* **let-programs** `encLEs xs`: each entry in postorder, an operand given by `opd` (a variable `t`
 as `t ≥ 0`, an instruction `d` places back as `-d`), every entry closed by an end token or written
 as one selection or shift token (`encWE`, `encLE`);
* **word programs** `encLIs prog` (`encWI`, `encLI`).

Every twin has a constant bit width `C`: the values it computes are read from the parameters or the
heap, or are at most its work bound. The `port0`/`swp0` twins need no injectivity of `ν`: the
circuit is lowered on the enumeration indices of its own wires and then relabelled through the table
`encL ((Enum.labels _).map ν)` (TwinNum's `gOutT`, `gInT`, `gSwT` are such tables).
-/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP Elem SLC Refined Refined.LX Refined.RS.GenA2 TwinRC

/-! ### Encodings -/

/-- **An operand**: a variable `t` as `t`; any other expression as `-d`, its result being the
instruction `d` places before the current one. -/
def opd (d : ℕ) : WExp → ℤ
  | .var t => (t : ℤ)
  | _ => -(d : ℤ)

/-- **An expression in postorder**, four numbers per instruction: `cst c ↦ [1, c, 0, 0]`,
`add a b ↦ … [2, opd (1 + |b|) a, opd 1 b, 0]` (`sub` `3`, `mul` `4`), `sar a c ↦ … [5, opd 1 a, c, 0]`;
a variable writes nothing. -/
def encWE : WExp → List ℤ
  | .var _ => []
  | .cst c => [1, c, 0, 0]
  | .add a b => encWE a ++ encWE b ++ [2, opd (1 + b.size) a, opd 1 b, 0]
  | .sub a b => encWE a ++ encWE b ++ [3, opd (1 + b.size) a, opd 1 b, 0]
  | .mul a b => encWE a ++ encWE b ++ [4, opd (1 + b.size) a, opd 1 b, 0]
  | .sar a c => encWE a ++ [5, opd 1 a, (c : ℤ), 0]

/-- **An entry of a let-program**: an expression and the end token `[6, opd 1 x, 0, 0]`; a selection
`[7, c, i, j]`; a shift `[8, i, s, 0]`. -/
def encLE : LE → List ℤ
  | .e x => encWE x ++ [6, opd 1 x, 0, 0]
  | .sel c i j => [7, (c : ℤ), (i : ℤ), (j : ℤ)]
  | .shl i s => [8, (i : ℤ), (s : ℤ), 0]

/-- **A let-program**, entry after entry. -/
def encLEs (xs : List LE) : List ℤ := xs.flatMap encLE

/-- **A word instruction** as four numbers: `cst c ↦ [0, c, 0, 0]`, `add i j ↦ [1, i, j, 0]`,
`sub ↦ 2`, `mul ↦ 3`, `sar i c ↦ [4, i, c, 0]`. -/
def encWI : WIns → List ℤ
  | .cst c => [0, c, 0, 0]
  | .add i j => [1, (i : ℤ), (j : ℤ), 0]
  | .sub i j => [2, (i : ℤ), (j : ℤ), 0]
  | .mul i j => [3, (i : ℤ), (j : ℤ), 0]
  | .sar i c => [4, (i : ℤ), (c : ℤ), 0]

/-- **An instruction with selections**: a word instruction, `sel c i j ↦ [5, c, i, j]`,
`shl i s ↦ [6, i, s, 0]`. -/
def encLI : LIns → List ℤ
  | .w x => encWI x
  | .sel c i j => [5, (c : ℤ), (i : ℤ), (j : ℤ)]
  | .shl i s => [6, (i : ℤ), (s : ℤ), 0]

/-- **A word program**, four numbers per instruction. -/
def encLIs (prog : List LIns) : List ℤ := prog.flatMap encLI

/-- **The output wire of bit `q.2` of variable `q.1`** in the compiled circuit (`lprogOut` at one
pair: `lprogOut Wd n xs o q = lpo Wd n xs (o q)`). -/
def lpo (Wd n : ℕ) (xs : List LE) (q : ℕ × ℕ) : ℕ :=
  (lwout Wd n (lletsProg n xs) (lletsReg n xs q.1)).getD q.2 0


/-! ### The compilers -/

abbrev lletsProg_twin_statement : Prop := ∃ (T : LProg) (C : ℕ), ∀ (nIn : ℕ) (xs : List LE) (a : ℕ), IsTwin T 3 (fun ys m => ys = [(nIn : ℤ), (a : ℤ), ((encLEs xs).length : ℤ)] ∧ HeapAt m a (encLEs xs) ∧ LLetsOK xs nIn) (fun _ _ => encLIs (lletsProg nIn xs)) (fun _ => C * (nIn + (encLEs xs).length + 1)) (fun _ => C)


abbrev lprogOut_twin_statement : Prop := ∃ (T : LProg) (C : ℕ), ∀ (Wd n : ℕ) (xs : List LE) (o : List (ℕ × ℕ)) (a aO : ℕ), IsTwin T 6 (fun ys m => ys = [(Wd : ℤ), (n : ℤ), (a : ℤ), ((encLEs xs).length : ℤ), (aO : ℤ), (o.length : ℤ)] ∧ HeapAt m a (encLEs xs) ∧ HeapAt m aO (encPr o) ∧ LLetsOK xs n ∧ 1 ≤ Wd ∧ ∀ q ∈ o, q.1 < n + xs.length ∧ q.2 < Wd) (fun _ _ => encL (o.map (lpo Wd n xs))) (fun _ => C * (n + (encLEs xs).length + o.length + 1) * (Wd + 1) ^ 2) (fun _ => C)




end TwinLX

end LinearQuerySynthesis
