/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.Section6

/-!
# Circuit template for preparing labelled columns

Defines the register layout, stage circuits and their specifications. The template assembles entry arithmetic, the data-controlled flag rotation, amplification, uncomputation and the inverse Walsh transform.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Sec6

open LinearQuerySynthesis.Machine (LinProg LinOp)

namespace Col

open Matrix Gates

/-! ### Enumerations, templates and relabelling -/

/-- The `2^m` labels `Fin m → Bool`, each once: the codes `binCode m v`, `v < 2^m`. -/
def labels (m : ℕ) : List (Fin m → Bool) := (List.finRange (2 ^ m)).map fun v => binCode m v

/-- The `2n` bits of a complex word, real part first. -/
def wordBits (n : ℕ) : List (CWord n) :=
  (List.finRange n).map (fun i => (false, i)) ++ (List.finRange n).map (fun i => (true, i))

/-- A plain circuit as a template (no memory control). -/
def lift {W M : Type*} (c : Circ W) : MCirc W M := c.map MGate.gate

/-- A template gate with its wires relabelled. -/
def mgMap {W W' M : Type*} (f : W → W') : MGate W M → MGate W' M
  | .gate g => .gate (g.map f)
  | .ctl a g => .ctl a (g.map f)

/-- A template with its wires relabelled. -/
def mrelabel {W W' M : Type*} (f : W → W') (T : MCirc W M) : MCirc W' M := T.map (mgMap f)

/-! ### Reversible building blocks (block B) -/

/-- **Multi-controlled X** with clean ancillas (the Toffoli ladder): `mcx cs t as` flips `t`
exactly when every control in `cs` is one, using the first `|cs| - 1` wires of `as` as clean
ancillas, which it restores; `2 (|cs| - 1)` Toffolis for `|cs| ≥ 1` (`mcxC`). With fewer
ancillas the circuit is the identity: the exhausted recursive branch returns `[]`, and each
enclosing level emits a Toffoli before and the same Toffoli (its own adjoint) after it. That case
never arises in the template: every call has enough ancillas (`eqF` and `refl0T` pass `m`
controls and the `m` wires of `ancs`; `nonClifford_mcx`). -/
def mcx {W : Type*} : List W → W → List W → Circ W
  | [], t, _ => [Gate.X t]
  | [c], t, _ => [Gate.CNOT c t]
  | c₁ :: c₂ :: cs, t, a :: as => Gate.CCX c₁ c₂ a :: (mcx (a :: cs) t as ++ [Gate.CCX c₁ c₂ a])
  | _ :: _ :: _, _, [] => []

/-- `X` on the wires of a register where the constant `c` is zero. -/
def xIfZero {W : Type*} {m : ℕ} (reg : Fin m → W) (c : Fin m → Bool) : Circ W :=
  (List.finRange m).filterMap fun i => if c i then none else some (Gate.X (reg i))

/-- **Equality flag with a constant** ("compute a flag testing equality with `j`"): `e`
is flipped exactly when the register `reg` holds `c` (X conjugation of a multi-controlled X). -/
def eqFlag {W : Type*} {m : ℕ} (reg : Fin m → W) (c : Fin m → Bool) (e : W) (anc : List W) :
    Circ W :=
  xIfZero reg c ++ mcx (List.ofFn reg) e anc ++ xIfZero reg c

/-! ### Wires -/

/-- The word length of the arithmetic registers: `P` fractional bits and `P + 2` further bits
(two's complement), so every value of modulus below `2^{P+1}` is represented. -/
abbrev wl (P : ℕ) : ℕ := 2 * P + 2

/-- The names of the arithmetic word registers: `C_j` (`s`), `Ā_{:,j}` (`2^m`), the
sign-extended phases (`s`), the iterates `Z v⁽τ⁾` (`τ ≤ t`), `Yᴴ Z v⁽τ⁾` (`τ < t`), `v⁽τ⁾`
(`τ ≤ t`), the loaded row `B̄_{a,:}` (`s`), and four single words: the loaded coefficient, the
entry `y_a`, the scaled entry `γ√k' y_a` and the constant `γ√k'`. -/
abbrev WordReg (s h m t : ℕ) :=
  Fin s ⊕ (Fin m → Bool) ⊕ Fin s ⊕ (Fin (t + 1) × Fin s) ⊕ (Fin t × Fin h) ⊕
    (Fin (t + 1) × Fin s) ⊕ Fin s ⊕ Fin 4

/-- The work wires: the flag, `m + 1` ancillas, the word registers, the phase words, and the
phase, multiply–accumulate and rotation scratch. -/
abbrev Work (s h m P t wM wR wP : ℕ) :=
  Unit ⊕ Fin (m + 1) ⊕ (WordReg s h m t × CWord (wl P)) ⊕ (Fin s × CWord (P + 2)) ⊕ Fin wP ⊕
    Fin wM ⊕ Fin wR

/-- All wires: label `λ`, column index `j`, output index `a`, work. -/
abbrev Wire (b s h m P t wM wR wP : ℕ) := Fin b ⊕ Fin m ⊕ Fin m ⊕ Work s h m P t wM wR wP

set_option synthInstance.maxSize 8192 in
/-- Cached: the default instance search exceeds its size limit on the nested sums. -/
instance (priority := high) instDecidableEqWordReg (s h m t : ℕ) :
    DecidableEq (WordReg s h m t) := inferInstance

set_option synthInstance.maxSize 8192 in
/-- Cached, as `instDecidableEqWordReg`. -/
instance (priority := high) instDecidableEqWork (s h m P t wM wR wP : ℕ) :
    DecidableEq (Work s h m P t wM wR wP) := inferInstance

set_option synthInstance.maxSize 8192 in
/-- Cached, as `instDecidableEqWordReg`. -/
instance (priority := high) instDecidableEqWire (b s h m P t wM wR wP : ℕ) :
    DecidableEq (Wire b s h m P t wM wR wP) := inferInstance

/-- The templates of Theorem F.1 on the structured wires. -/
abbrev TM (b k s h m P t wM wR wP : ℕ) :=
  MCirc (Wire b s h m P t wM wR wP) (ColMem k s h m P)

section Names

variable {s h m t : ℕ}

/-- `C_j`, entry `i`. -/
def rCj (i : Fin s) : WordReg s h m t := Sum.inl i
/-- `Ā_{:,j}`, entry `a`. -/
def rAj (a : Fin m → Bool) : WordReg s h m t := Sum.inr (Sum.inl a)
/-- The sign-extended phase `ẑ_i`. -/
def rZx (i : Fin s) : WordReg s h m t := Sum.inr (Sum.inr (Sum.inl i))
/-- `(Z v⁽τ⁾)_i`. -/
def rZv (τ : Fin (t + 1)) (i : Fin s) : WordReg s h m t :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (τ, i))))
/-- `(Yᴴ Z v⁽τ⁾)_l`. -/
def rU (τ : Fin t) (l : Fin h) : WordReg s h m t :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (τ, l)))))
/-- `v⁽τ⁾_i`. -/
def rV (τ : Fin (t + 1)) (i : Fin s) : WordReg s h m t :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (τ, i))))))
/-- The loaded row `B̄_{a,i}`. -/
def rBr (i : Fin s) : WordReg s h m t :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))
/-- The four single words. -/
def rMisc (u : Fin 4) : WordReg s h m t :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr u))))))
/-- The loaded coefficient (`X_{il}` or `Yᴴ_{li}`). -/
def rCoef : WordReg s h m t := rMisc 0
/-- The entry `y_a` of (F.9). -/
def rY : WordReg s h m t := rMisc 1
/-- The scaled entry `γ√k' y_a`. -/
def rYs : WordReg s h m t := rMisc 2
/-- The constant `γ√k'`. -/
def rCst : WordReg s h m t := rMisc 3

end Names

section Wires

variable {b s h m P t wM wR wP : ℕ}

/-- A work wire. -/
def wk (ω : Work s h m P t wM wR wP) : Wire b s h m P t wM wR wP := Sum.inr (Sum.inr (Sum.inr ω))
/-- Bit `i` of the label `λ`. -/
def wLam (i : Fin b) : Wire b s h m P t wM wR wP := Sum.inl i
/-- Bit `i` of the column index `j`. -/
def wJ (i : Fin m) : Wire b s h m P t wM wR wP := Sum.inr (Sum.inl i)
/-- Bit `i` of the output index `a`. -/
def wA (i : Fin m) : Wire b s h m P t wM wR wP := Sum.inr (Sum.inr (Sum.inl i))
/-- The flag. -/
def wFlag : Wire b s h m P t wM wR wP := wk (Sum.inl ())
/-- Ancilla `i` (`anc 0` is the equality flag). -/
def wAnc (i : Fin (m + 1)) : Wire b s h m P t wM wR wP := wk (Sum.inr (Sum.inl i))
/-- Bit `c` of the word register `r`. -/
def wWd (r : WordReg s h m t) (c : CWord (wl P)) : Wire b s h m P t wM wR wP :=
  wk (Sum.inr (Sum.inr (Sum.inl (r, c))))
/-- Bit `c` of the phase word `i`. -/
def wPh (i : Fin s) (c : CWord (P + 2)) : Wire b s h m P t wM wR wP :=
  wk (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, c)))))
/-- Phase scratch. -/
def wPhS (i : Fin wP) : Wire b s h m P t wM wR wP :=
  wk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
/-- Multiply–accumulate scratch. -/
def wMulS (i : Fin wM) : Wire b s h m P t wM wR wP :=
  wk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))
/-- Rotation scratch. -/
def wRotS (i : Fin wR) : Wire b s h m P t wM wR wP :=
  wk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))

/-- The ladder ancillas `anc 1, …, anc m`. -/
def ancs : List (Wire b s h m P t wM wR wP) := (List.finRange m).map fun i => wAnc i.succ

/-- The equality flag of a register with a constant, into `anc 0`. -/
def eqF (reg : Fin m → Wire b s h m P t wM wR wP) (c : Fin m → Bool) :
    Circ (Wire b s h m P t wM wR wP) :=
  eqFlag reg c (wAnc 0) ancs

end Wires

/-! ### Memory addresses -/

section Mem

variable {k s h m P : ℕ}

/-- The address of `Ā_{aj}`. -/
def eA (a : Fin m → Bool) (j : Fin k) : ColEntry k s h m := Sum.inl (a, j)
/-- The address of `B̄_{ai}`. -/
def eB (a : Fin m → Bool) (i : Fin s) : ColEntry k s h m := Sum.inr (Sum.inl (a, i))
/-- The address of `C_{ij}`. -/
def eC (i : Fin s) (j : Fin k) : ColEntry k s h m := Sum.inr (Sum.inr (Sum.inl (i, j)))
/-- The address of `X_{il}`. -/
def eX (i : Fin s) (l : Fin h) : ColEntry k s h m := Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, l))))
/-- The address of `Yᴴ_{li}`. -/
def eY (l : Fin h) (i : Fin s) : ColEntry k s h m := Sum.inr (Sum.inr (Sum.inr (Sum.inr (l, i))))

/-- Sign extension: bit `c` of a `wl P`-bit word reads bit `min c (P + 1)` of a `P + 2`-bit word
(two's complement). -/
def sx (c : CWord (wl P)) : CWord (P + 2) := (c.1, ⟨min (c.2 : ℕ) (P + 1), by omega⟩)

/-- The memory bit read for bit `c` of the sign-extended word of entry `e`. -/
def mBit (e : ColEntry k s h m) (c : CWord (wl P)) : ColMem k s h m P := Sum.inl (e, sx c)

end Mem

/-! ### The stages of the template -/

section Stages

variable {b k s h m P t wM wR wP : ℕ}

/-- The wires of the multiply–accumulate circuit of `MulAddCircuits` at word length `wl P`. -/
abbrev MW (P wM : ℕ) := CWord (wl P) ⊕ CWord (wl P) ⊕ CWord (wl P) ⊕ Fin wM

/-- The wires of the flag-rotation circuit of `FlagRotCircuits`. -/
abbrev RW (P wR : ℕ) := CWord (P + 2) ⊕ Unit ⊕ Fin wR

/-- **Memory scan**: for each column `j₀ < k`, the equality flag `[j = j₀]`, a
memory-controlled CNOT from it to every bit of `C_j` and `Ā_{:,j}` whose stored bit is one, and
the flag uncomputed. -/
def scanCol : TM b k s h m P t wM wR wP :=
  (List.finRange k).flatMap fun j₀ : Fin k =>
    lift (eqF wJ (binCode m j₀)) ++
      ((List.finRange s).flatMap fun i => (wordBits (wl P)).map fun c =>
        MGate.ctl (mBit (eC i j₀) c) (Gate.CNOT (wAnc 0) (wWd (rCj i) c))) ++
      ((labels m).flatMap fun a₀ => (wordBits (wl P)).map fun c =>
        MGate.ctl (mBit (eA a₀ j₀) c) (Gate.CNOT (wAnc 0) (wWd (rAj a₀) c))) ++
      lift (eqF wJ (binCode m j₀))

/-- The phase circuit of index `i` on the label, the phase word `i` and the phase scratch. -/
def phEmb (i : Fin s) {w : ℕ} (hw : w ≤ wP) :
    (Fin b ⊕ CWord (P + 2)) ⊕ Fin w → Wire b s h m P t wM wR wP :=
  Sum.elim (Sum.elim wLam (wPh i)) fun j => wPhS (Fin.castLE hw j)

/-- Sign-extended copy of the phase word `i` into the arithmetic word `ẑ_i` (CNOTs). -/
def sextCopy (i : Fin s) : Circ (Wire b s h m P t wM wR wP) :=
  (wordBits (wl P)).map fun c => Gate.CNOT (wPh i (sx c)) (wWd (rZx i) c)

/-- **The phases**: the `s` phase circuits, each at precision `P` once, with the
sign-extended copies. -/
def phaseT (phW : Fin s → ℕ) (phLe : ∀ i, phW i ≤ wP)
    (phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i))) :
    TM b k s h m P t wM wR wP :=
  lift ((List.finRange s).flatMap fun i => (phC i).relabel (phEmb i (phLe i)) ++ sextCopy i)

/-- The multiply–accumulate circuit on the word registers `rx, ry, ra`:
`|x, y, acc⟩ ↦ |x, y, acc ⊞ g(x,y)⟩`. -/
def mulEmb (rx ry ra : WordReg s h m t) : MW P wM → Wire b s h m P t wM wR wP :=
  Sum.elim (wWd rx) (Sum.elim (wWd ry) (Sum.elim (wWd ra) wMulS))

/-- The multiply–accumulate circuit relabelled onto `rx, ry, ra`. -/
def mulT (mul : Circ (MW P wM)) (rx ry ra : WordReg s h m t) :
    Circ (Wire b s h m P t wM wR wP) :=
  mul.relabel (mulEmb rx ry ra)

/-- **Direct classical-address load**: memory-controlled `X` on every bit of the
register `r` whose (sign-extended) stored bit of entry `e` is one; self-inverse, no Toffoli. -/
def loadM (e : ColEntry k s h m) (r : WordReg s h m t) : TM b k s h m P t wM wR wP :=
  (wordBits (wl P)).map fun c => MGate.ctl (mBit e c) (Gate.X (wWd r c))

/-- Copy (XOR) a word register into another (CNOTs). -/
def copyW (src dst : WordReg s h m t) : Circ (Wire b s h m P t wM wR wP) :=
  (wordBits (wl P)).map fun c => Gate.CNOT (wWd src c) (wWd dst c)

/-- **One step of the recurrence** `v ← C_j + X(Yᴴ Z v)`, from `v⁽τ⁾` to `v⁽τ+1⁾`:
`Z v⁽τ⁾` (`s` products), `Yᴴ Z v⁽τ⁾` (`hs` products, each coefficient loaded and cleared), and
`v⁽τ+1⁾ = C_j + X (Yᴴ Z v⁽τ⁾)` (`sh` products). -/
def stepT (mul : Circ (MW P wM)) (τ : Fin t) : TM b k s h m P t wM wR wP :=
  lift ((List.finRange s).flatMap fun i => mulT mul (rZx i) (rV τ.castSucc i) (rZv τ.castSucc i)) ++
    ((List.finRange h).flatMap fun l => (List.finRange s).flatMap fun i =>
      loadM (eY l i) rCoef ++ lift (mulT mul rCoef (rZv τ.castSucc i) (rU τ l)) ++
        loadM (eY l i) rCoef) ++
    ((List.finRange s).flatMap fun i => lift (copyW (rCj i) (rV τ.succ i)) ++
      (List.finRange h).flatMap fun l =>
        loadM (eX i l) rCoef ++ lift (mulT mul rCoef (rU τ l) (rV τ.succ i)) ++
          loadM (eX i l) rCoef)

/-- **The recurrence**: `t` steps from `v⁽⁰⁾ = 0`, then `w = Z v⁽t⁾`
(register `rZv t`). -/
def recT (mul : Circ (MW P wM)) : TM b k s h m P t wM wR wP :=
  (List.finRange t).flatMap (stepT mul) ++
    lift ((List.finRange s).flatMap fun i =>
      mulT mul (rZx i) (rV (Fin.last t) i) (rZv (Fin.last t) i))

/-- **The classical stage** outside the amplification loop: load `C_j` and
`Ā_{:,j}`, evaluate the phases, run the recurrence. -/
def loadT (mul : Circ (MW P wM)) (phW : Fin s → ℕ) (phLe : ∀ i, phW i ≤ wP)
    (phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i))) :
    TM b k s h m P t wM wR wP :=
  scanCol ++ phaseT phW phLe phC ++ recT mul

/-- `H^{⊗m}` on the output index (the Hadamards of `W` and `W†`). -/
def hadT : Circ (Wire b s h m P t wM wR wP) := (List.finRange m).map fun i => Gate.H (wA i)

/-- **Selection of `Ā_{aj}`** from the loaded column ("`O(k)` controlled operations on
precision registers"): for each label `a₀`, a Toffoli from the flag `[a = a₀]` and each bit of
`Ā_{a₀ j}` into the entry word. -/
def selT : Circ (Wire b s h m P t wM wR wP) :=
  (labels m).flatMap fun a₀ => eqF wA a₀ ++
    (wordBits (wl P)).map (fun c => Gate.CCX (wAnc 0) (wWd (rAj a₀) c) (wWd rY c)) ++ eqF wA a₀

/-- **Row scan** ("a transformed row `B̄_{a,:}` can be loaded and cleared in
`O(k log(k+1))` Toffolis"): self-inverse. -/
def rowT : TM b k s h m P t wM wR wP :=
  (labels m).flatMap fun a₀ => lift (eqF wA a₀) ++
    ((List.finRange s).flatMap fun i => (wordBits (wl P)).map fun c =>
      MGate.ctl (mBit (eB a₀ i) c) (Gate.CNOT (wAnc 0) (wWd (rBr i) c))) ++
    lift (eqF wA a₀)

/-- The row dot product `y_a += B̄_{a,:} w` (`s` products). -/
def dotT (mul : Circ (MW P wM)) : Circ (Wire b s h m P t wM wR wP) :=
  (List.finRange s).flatMap fun i => mulT mul (rBr i) (rZv (Fin.last t) i) rY

/-- Load (or clear) the constant word. -/
def cstT (cst : CWord (wl P) → Bool) : Circ (Wire b s h m P t wM wR wP) :=
  (wordBits (wl P)).filterMap fun c => if cst c then some (Gate.X (wWd rCst c)) else none

/-- The scaled entry `γ√k' y_a`, one product with the constant word. -/
def scaleT (mul : Circ (MW P wM)) (cst : CWord (wl P) → Bool) :
    Circ (Wire b s h m P t wM wR wP) :=
  cstT cst ++ mulT mul rCst rY rYs ++ cstT cst

/-- **The entry** `y_a = Ā_{aj} + B̄_{a,:} w` of (F.9) and its scaled word. -/
def entryT (mul : Circ (MW P wM)) (cst : CWord (wl P) → Bool) : TM b k s h m P t wM wR wP :=
  lift selT ++ rowT ++ lift (dotT mul) ++ rowT ++ lift (scaleT mul cst)

/-- The flag-rotation circuit on the low `P + 2` bits of the scaled entry, the flag and the
rotation scratch. -/
def rotEmb : RW P wR → Wire b s h m P t wM wR wP :=
  Sum.elim (fun c => wWd rYs (c.1, Fin.castLE (show P + 2 ≤ 2 * P + 2 by omega) c.2))
    (Sum.elim (fun _ => wFlag) wRotS)

/-- **The controlled flag rotation**. -/
def rotT (rot : Circ (RW P wR)) : Circ (Wire b s h m P t wM wR wP) := rot.relabel rotEmb

/-- **The preparation `𝒫`**: uniform output index, entry, flag rotation, entry
uncomputed. -/
def prepT (mul : Circ (MW P wM)) (rot : Circ (RW P wR)) (cst : CWord (wl P) → Bool) :
    TM b k s h m P t wM wR wP :=
  lift hadT ++ entryT mul cst ++ lift (rotT rot) ++ (entryT mul cst).adjoint

/-- `S_Π = I - 2Π` (flag one): `Z = S S` on the flag. -/
def piT : Circ (Wire b s h m P t wM wR wP) := [Gate.S wFlag, Gate.S wFlag]

/-- `X` on the flag and the output index. -/
def xAll : Circ (Wire b s h m P t wM wR wP) :=
  Gate.X wFlag :: (List.finRange m).map fun i => Gate.X (wA i)

/-- The zero reflection `I - 2|0⟩⟨0|` on the output index and the flag only: a multi-controlled
`Z` on the flag, controlled by the output index through the Toffoli ladder on the clean ancillas,
conjugated by `X` on the output index and the flag (`xAll`). It tests only those wires. On the
clean local subspace, where the local work is zero, it agrees with the reflection that also tests
the local work: on the embedded states `JL` (ancillas and scratch zero) it acts as
`1 - 2 • (iota0 * iota0ᴴ)` (`Spec_B_exact`, second conjunct), and `round_intw` (`S5/Assembly.lean`)
uses only that identity, at the states `Jd` after the classical stage. Leakage out of that subspace
is carried by the telescope in `compose_all`, through unitarity. Off it the two can differ: with
`a = 0`, flag zero and a nonzero bit of the entry word `rY`, this gives `-1`, the other `+1`. -/
def refl0T : Circ (Wire b s h m P t wM wR wP) :=
  xAll ++ [Gate.H wFlag] ++ mcx (List.ofFn wA) wFlag ancs ++ [Gate.H wFlag] ++ xAll

/-- The sign `-1` of the signed round (`(ZX)² = -I` on the flag). -/
def negT : Circ (Wire b s h m P t wM wR wP) :=
  [Gate.S wFlag, Gate.S wFlag, Gate.X wFlag, Gate.S wFlag, Gate.S wFlag, Gate.X wFlag]

/-- The flag flip. -/
def flipT : Circ (Wire b s h m P t wM wR wP) := [Gate.X wFlag]

/-- **The signed round** `-𝒫 S₀ 𝒫† S_Π`, first gate first. -/
def roundT (mul : Circ (MW P wM)) (rot : Circ (RW P wR)) (cst : CWord (wl P) → Bool) :
    TM b k s h m P t wM wR wP :=
  lift piT ++ (prepT mul rot cst).adjoint ++ lift refl0T ++ prepT mul rot cst ++ lift negT

/-- **The sign phase** `S_σ` ("a scan of the `k'` output labels applies the fixed sign
phase"): for each label, the equality flag and a memory-controlled `Z = S S` on it. -/
def signT : TM b k s h m P t wM wR wP :=
  (labels m).flatMap fun a₀ => lift (eqF wA a₀) ++
    [MGate.ctl (Sum.inr a₀) (Gate.S (wAnc 0)), MGate.ctl (Sum.inr a₀) (Gate.S (wAnc 0))] ++
    lift (eqF wA a₀)

/-- **The amplitude stage**: `𝒫`, `q` signed rounds, the flag flip, and `W† = S_σ H^{⊗m}`. -/
def ampT (q : ℕ) (mul : Circ (MW P wM)) (rot : Circ (RW P wR)) (cst : CWord (wl P) → Bool) :
    TM b k s h m P t wM wR wP :=
  prepT mul rot cst ++ (List.replicate q (roundT mul rot cst)).flatten ++ lift flipT ++
    lift hadT ++ signT

/-- **The template of Theorem F.1** on the structured wires: the classical stage, the amplitude
stage, the classical stage uncomputed ("Finally apply `W†` and uncompute the stored values"). -/
def tmplT (q : ℕ) (mul : Circ (MW P wM)) (rot : Circ (RW P wR)) (cst : CWord (wl P) → Bool)
    (phW : Fin s → ℕ) (phLe : ∀ i, phW i ≤ wP)
    (phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i))) :
    TM b k s h m P t wM wR wP :=
  loadT mul phW phLe phC ++ ampT q mul rot cst ++ (loadT mul phW phLe phC).adjoint

end Stages

/-- The structured wires onto the wires `ColWire b m w` of the root, `w = |Work|`. -/
noncomputable def colEquiv (b s h m P t wM wR wP : ℕ) :
    Wire b s h m P t wM wR wP → ColWire b m (Fintype.card (Work s h m P t wM wR wP)) :=
  Sum.map id (Sum.map id (Sum.map id (Fintype.equivFin (Work s h m P t wM wR wP))))

/-- **The template of Theorem F.1 on the wires of the root**, `w = |Work|`. -/
noncomputable def colTmpl {b k s h m P t wM wR wP : ℕ} (q : ℕ) (mul : Circ (MW P wM))
    (rot : Circ (RW P wR)) (cst : CWord (wl P) → Bool) (phW : Fin s → ℕ) (phLe : ∀ i, phW i ≤ wP)
    (phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i))) :
    MCirc (ColWire b m (Fintype.card (Work s h m P t wM wR wP))) (ColMem k s h m P) :=
  mrelabel (colEquiv b s h m P t wM wR wP) (tmplT q mul rot cst phW phLe phC)

/-! ### Small facts on templates -/

section Facts

variable {W W' M : Type*}

theorem inst_append' (T₁ T₂ : MCirc W M) (mem : M → Bool) :
    (T₁ ++ T₂).inst mem = T₁.inst mem ++ T₂.inst mem := by
  simp [MCirc.inst, List.flatMap_append]

theorem inst_lift (c : Circ W) (mem : M → Bool) : (lift c : MCirc W M).inst mem = c := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    change MGate.inst mem (MGate.gate g) ++ (lift c : MCirc W M).inst mem = _
    rw [ih]; rfl

theorem WF_append' {T₁ T₂ : MCirc W M} (h₁ : T₁.WF) (h₂ : T₂.WF) : (T₁ ++ T₂).WF := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  exacts [h₁ g hg, h₂ g hg]

theorem WF_lift {c : Circ W} (hc : c.WF) : (lift c : MCirc W M).WF := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
  exact hc g₀ hg₀

theorem nonClifford_append' (T₁ T₂ : MCirc W M) :
    (T₁ ++ T₂).nonClifford = T₁.nonClifford + T₂.nonClifford := by
  simp [MCirc.nonClifford]

theorem nonClifford_lift (c : Circ W) : (lift c : MCirc W M).nonClifford = c.nonClifford := by
  simp only [MCirc.nonClifford, lift, List.map_map, Circ.nonClifford]
  rfl

theorem inst_flatten_replicate (q : ℕ) (T : MCirc W M) (mem : M → Bool) :
    MCirc.inst (List.replicate q T).flatten mem = (List.replicate q (T.inst mem)).flatten := by
  induction q with
  | zero => rfl
  | succ q ih => rw [List.replicate_succ, List.flatten_cons, inst_append', ih]; rfl

theorem WF_flatten_replicate (q : ℕ) {T : MCirc W M} (hT : T.WF) :
    MCirc.WF (List.replicate q T).flatten := by
  induction q with
  | zero => intro g hg; simp at hg
  | succ q ih => rw [List.replicate_succ, List.flatten_cons]; exact WF_append' hT ih

theorem nonClifford_flatten_replicate (q : ℕ) (T : MCirc W M) :
    MCirc.nonClifford (List.replicate q T).flatten = q * T.nonClifford := by
  induction q with
  | zero => simp [MCirc.nonClifford]
  | succ q ih => rw [List.replicate_succ, List.flatten_cons, nonClifford_append', ih]; ring

theorem eval_flatten_replicate [Fintype W] [DecidableEq W] (q : ℕ) (c : Circ W) :
    Circ.eval (List.replicate q c).flatten = c.eval ^ q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [List.replicate_succ, List.flatten_cons, Circ.eval_append, ih, pow_succ]

theorem inst_mrelabel (f : W → W') (T : MCirc W M) (mem : M → Bool) :
    (mrelabel f T).inst mem = (T.inst mem).relabel f := by
  induction T with
  | nil => rfl
  | cons g T ih =>
    change (mgMap f g).inst mem ++ (mrelabel f T).inst mem = Circ.relabel f (g.inst mem ++ MCirc.inst T mem)
    rw [ih]
    cases g with
    | gate g₀ => rfl
    | ctl a g₀ =>
      simp only [mgMap, MGate.inst]
      split_ifs <;> rfl

theorem WF_map {f : W → W'} (hf : Function.Injective f) {g : Gate W} (hg : g.WF) :
    (g.map f).WF := by
  cases g <;> simp_all [Gate.map, Gate.WF, hf.ne_iff]

theorem WF_relabel {f : W → W'} (hf : Function.Injective f) {c : Circ W} (hc : c.WF) :
    (c.relabel f).WF := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
  exact WF_map hf (hc g₀ hg₀)

theorem WF_mrelabel {f : W → W'} (hf : Function.Injective f) {T : MCirc W M} (hT : T.WF) :
    (mrelabel f T).WF := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
  have h := hT g₀ hg₀
  cases g₀ with
  | gate g₁ => exact WF_map hf h
  | ctl a g₁ => exact ⟨WF_map hf h.1, by rw [Gate.nonClifford_map]; exact h.2⟩

theorem nonClifford_mrelabel (f : W → W') (T : MCirc W M) :
    (mrelabel f T).nonClifford = T.nonClifford := by
  induction T with
  | nil => rfl
  | cons g T ih =>
    change (mgMap f g).nonClifford + (mrelabel f T).nonClifford = g.nonClifford + MCirc.nonClifford T
    rw [ih]
    cases g <;> simp [mgMap, MGate.nonClifford, Gate.nonClifford_map]

end Facts

/-! ### Classical gates on basis columns -/

section Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The matrix whose column `p` is the basis state `|f p⟩`. -/
def basisCols {ι : Type*} (f : ι → W → Bool) : Matrix (W → Bool) ι ℂ :=
  Matrix.of fun x p => if x = f p then 1 else 0

/-- `X`, CNOT and Toffoli act classically on basis states. -/
def IsCl : Gate W → Prop
  | .X _ => True
  | .CNOT _ _ => True
  | .CCX _ _ _ => True
  | _ => False

/-- The classical action of a gate (the identity on the gates that are not classical). -/
def clFun : Gate W → (W → Bool) → W → Bool
  | .X i, y => Function.update y i (!y i)
  | .CNOT c t, y => Gate.cnotFun c t y
  | .CCX c₁ c₂ t, y => Gate.ccxFun c₁ c₂ t y
  | _, y => y

/-- A circuit run on a basis state, first gate first. -/
def clRun : Circ W → (W → Bool) → W → Bool
  | [], y => y
  | g :: c, y => clRun c (clFun g y)

omit [Fintype W] in
theorem clRun_append (c₁ c₂ : Circ W) (y : W → Bool) :
    clRun (c₁ ++ c₂) y = clRun c₂ (clRun c₁ y) := by
  induction c₁ generalizing y with
  | nil => rfl
  | cons g c ih => exact ih _

theorem mat_mul_basisCols {ι : Type*} {g : Gate W} (hg : IsCl g) (f : ι → W → Bool) :
    g.mat * basisCols f = basisCols (fun p => clFun g (f p)) := by
  ext x p
  simp only [Matrix.mul_apply, basisCols, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  cases g with
  | X i =>
    simp only [Gate.mat, Gate.onWire, Gate.matX, Matrix.of_apply, clFun]
    by_cases hx : x = Function.update (f p) i (!f p i)
    · subst hx
      have h1 : ∀ w, w ≠ i → Function.update (f p) i (!f p i) w = f p w :=
        fun w hw => Function.update_of_ne hw _ _
      rw [ite_eq_left h1, Function.update_self]
      have e : ((!f p i) = f p i) ↔ False := by cases f p i <;> simp
      simp only [e, ite_false, ite_true]
    · simp only [hx, ite_false]
      by_cases h : ∀ w, w ≠ i → x w = f p w
      · have hxi : x i = f p i := by
          by_contra hne
          apply hx; funext w
          by_cases hw : w = i
          · subst hw; simp only [Function.update_self]
            cases hxi : x w <;> cases hfi : f p w <;> simp_all
          · rw [Function.update_of_ne hw]; exact h w hw
        simp [hxi]
      · simp [h]
  | CNOT c t => simp only [Gate.mat, Gate.basisMap, clFun, Matrix.of_apply]; exact if_congr Iff.rfl rfl rfl
  | CCX c₁ c₂ t => simp only [Gate.mat, Gate.basisMap, clFun, Matrix.of_apply]; exact if_congr Iff.rfl rfl rfl
  | H i => exact absurd hg id
  | S i => exact absurd hg id
  | T i => exact absurd hg id
  | Tdg i => exact absurd hg id

/-- **A classical circuit maps basis columns to basis columns.** -/
theorem eval_mul_basisCols {ι : Type*} {c : Circ W} (hc : ∀ g ∈ c, IsCl g)
    (f : ι → W → Bool) : Circ.eval c * basisCols f = basisCols (fun p => clRun c (f p)) := by
  induction c generalizing f with
  | nil => simp [Circ.eval, clRun]
  | cons g c ih =>
    change Circ.eval c * g.mat * basisCols f = _
    rw [Matrix.mul_assoc, mat_mul_basisCols (hc g List.mem_cons_self),
      ih (fun g' hg' => hc g' (List.mem_cons_of_mem _ hg'))]
    rfl

end Classical

theorem colEquiv_injective (b s h m P t wM wR wP : ℕ) :
    Function.Injective (colEquiv b s h m P t wM wR wP) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.map_injective.2 ⟨Function.injective_id,
    Sum.map_injective.2 ⟨Function.injective_id, (Fintype.equivFin _).injective⟩⟩⟩

/-! ### Counts (block G) -/

/-- The Toffolis of `mcx` with `n` controls (and enough ancillas). -/
def mcxC (n : ℕ) : ℕ := 2 * (n - 1)

/-- **The non-Clifford count of `tmplT`**, in terms of the counts `mulC` of the
multiply–accumulate circuit, `rotC` of the rotation circuit and `phC` of all `s` phase circuits:
the classical stage twice (computed and uncomputed: scan `k · 2 mcxC m`, phases, recurrence
`(t(s + 2hs) + s)` products), and the amplitude stage (`2q + 1` preparations, `q` reflections,
the sign scan). A preparation has two entries (selection `2^m (2 mcxC m + 2 wl P)`, two row
scans, `s + 1` products) and one rotation. -/
def tmplCount (k s h m P t q mulC rotC phC : ℕ) : ℕ :=
  let eqC := mcxC m
  let loadC := k * (2 * eqC) + phC + (t * (s + 2 * (h * s)) + s) * mulC
  let entryC := 2 ^ m * (2 * eqC + 2 * wl P) + 2 * (2 ^ m * (2 * eqC)) + s * mulC + mulC
  let prepC := 2 * entryC + rotC
  let roundC := 2 * prepC + mcxC m
  2 * loadC + (prepC + q * roundC + 2 ^ m * (2 * eqC))

/-! ### The count of the template (block G) -/

section Count

variable {W M : Type*}

theorem cnc_flatMap {α : Type*} (l : List α) (f : α → Circ W) :
    Circ.nonClifford (l.flatMap f) = (l.map fun x => Circ.nonClifford (f x)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, Circ.nonClifford_append, ih, List.map_cons, List.sum_cons]

theorem mnc_flatMap {α : Type*} (l : List α) (f : α → MCirc W M) :
    MCirc.nonClifford (l.flatMap f) = (l.map fun x => MCirc.nonClifford (f x)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, nonClifford_append', ih, List.map_cons, List.sum_cons]

@[simp] theorem cnc_nil : Circ.nonClifford ([] : Circ W) = 0 := rfl
@[simp] theorem mnc_nil : MCirc.nonClifford ([] : MCirc W M) = 0 := rfl
theorem mnc_cons (g : MGate W M) (T : MCirc W M) :
    MCirc.nonClifford (g :: T) = g.nonClifford + MCirc.nonClifford T := by
  simp [MCirc.nonClifford]

theorem cnc_map {α : Type*} (l : List α) (f : α → Gate W) :
    Circ.nonClifford (l.map f) = (l.map fun x => (f x).nonClifford).sum := by
  simp [Circ.nonClifford, Function.comp_def]

theorem mnc_map {α : Type*} (l : List α) (f : α → MGate W M) :
    MCirc.nonClifford (l.map f) = (l.map fun x => (f x).nonClifford).sum := by
  simp [MCirc.nonClifford, Function.comp_def]

theorem nonClifford_mcx (cs : List W) (t : W) (as : List W) (h : cs.length ≤ as.length + 1) :
    Circ.nonClifford (mcx cs t as) = mcxC cs.length := by
  induction as generalizing cs with
  | nil =>
    match cs, h with
    | [], _ => rfl
    | [c], _ => rfl
  | cons a as ih =>
    match cs, h with
    | [], _ => rfl
    | [c], _ => rfl
    | c₁ :: c₂ :: cs, h =>
      simp only [mcx, Circ.nonClifford_cons, Circ.nonClifford_append, Gate.nonClifford]
      rw [ih (a :: cs) (by simp at h ⊢; omega)]
      simp [mcxC, Circ.nonClifford]
      omega

theorem nonClifford_xIfZero {m : ℕ} (reg : Fin m → W) (c : Fin m → Bool) :
    Circ.nonClifford (xIfZero reg c) = 0 := by
  unfold xIfZero Circ.nonClifford
  induction (List.finRange m) with
  | nil => rfl
  | cons i l ih =>
    rw [List.filterMap_cons]
    split_ifs <;> simp_all [Gate.nonClifford]

theorem nonClifford_eqFlag {m : ℕ} (reg : Fin m → W) (c : Fin m → Bool) (e : W) (anc : List W)
    (h : m ≤ anc.length + 1) : Circ.nonClifford (eqFlag reg c e anc) = mcxC m := by
  rw [eqFlag, Circ.nonClifford_append, Circ.nonClifford_append, nonClifford_xIfZero,
    nonClifford_mcx _ _ _ (by simpa using h)]
  simp

end Count

section Stages

variable {b k s h m P t wM wR wP : ℕ}

theorem nc_eqF (reg : Fin m → Wire b s h m P t wM wR wP) (c : Fin m → Bool) :
    Circ.nonClifford (eqF reg c) = mcxC m :=
  nonClifford_eqFlag _ _ _ _ (by simp [ancs])

theorem length_labels : (labels m).length = 2 ^ m := by simp [labels]

theorem length_wordBits (n : ℕ) : (wordBits n).length = 2 * n := by simp [wordBits]; ring

end Stages


section Stages2

variable {b k s h m P t wM wR wP : ℕ}

attribute [local simp] MGate.nonClifford Gate.nonClifford

theorem nc_scanCol : (scanCol : TM b k s h m P t wM wR wP).nonClifford = k * (2 * mcxC m) := by
  simp [scanCol, mnc_flatMap, nonClifford_append', nonClifford_lift, nc_eqF, mnc_map]
  ring_nf; simp

theorem nc_phaseT (phW : Fin s → ℕ) (phLe : ∀ i, phW i ≤ wP)
    (phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i))) :
    (phaseT phW phLe phC : TM b k s h m P t wM wR wP).nonClifford = ∑ i, (phC i).nonClifford := by
  simp [phaseT, nonClifford_lift, cnc_flatMap, Circ.nonClifford_append, Circ.nonClifford_relabel,
    sextCopy, cnc_map]
  rw [Fin.sum_univ_def]

theorem nc_mulT (mul : Circ (MW P wM)) (rx ry ra : WordReg s h m t) :
    (mulT mul rx ry ra : Circ (Wire b s h m P t wM wR wP)).nonClifford = mul.nonClifford :=
  Circ.nonClifford_relabel _ _

theorem nc_loadM (e : ColEntry k s h m) (r : WordReg s h m t) :
    (loadM e r : TM b k s h m P t wM wR wP).nonClifford = 0 := by
  simp [loadM, mnc_map]

theorem nc_copyW (src dst : WordReg s h m t) :
    (copyW src dst : Circ (Wire b s h m P t wM wR wP)).nonClifford = 0 := by
  simp [copyW, cnc_map]

theorem nc_recT (mul : Circ (MW P wM)) :
    (recT mul : TM b k s h m P t wM wR wP).nonClifford = (t * (s + 2 * (h * s)) + s) * mul.nonClifford := by
  simp [recT, stepT, mnc_flatMap, cnc_flatMap, nonClifford_append', nonClifford_lift, nc_mulT,
    nc_loadM, nc_copyW]
  ring

theorem nc_loadT (mul : Circ (MW P wM)) (phW : Fin s → ℕ) (phLe : ∀ i, phW i ≤ wP)
    (phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i))) :
    (loadT mul phW phLe phC : TM b k s h m P t wM wR wP).nonClifford =
      k * (2 * mcxC m) + ∑ i, (phC i).nonClifford + (t * (s + 2 * (h * s)) + s) * mul.nonClifford := by
  rw [loadT, nonClifford_append', nonClifford_append', nc_scanCol, nc_phaseT, nc_recT]

theorem nc_selT : (selT : Circ (Wire b s h m P t wM wR wP)).nonClifford =
    2 ^ m * (2 * mcxC m + 2 * wl P) := by
  simp [selT, cnc_flatMap, Circ.nonClifford_append, nc_eqF, cnc_map, length_wordBits,
    length_labels]
  ring

theorem nc_rowT : (rowT : TM b k s h m P t wM wR wP).nonClifford = 2 ^ m * (2 * mcxC m) := by
  simp [rowT, mnc_flatMap, nonClifford_append', nonClifford_lift, nc_eqF, mnc_map,
    length_labels]
  ring

theorem nc_entryT (mul : Circ (MW P wM)) (cst : CWord (wl P) → Bool) :
    (entryT mul cst : TM b k s h m P t wM wR wP).nonClifford =
      2 ^ m * (2 * mcxC m + 2 * wl P) + 2 * (2 ^ m * (2 * mcxC m)) + s * mul.nonClifford +
        mul.nonClifford := by
  have hc : (cstT cst : Circ (Wire b s h m P t wM wR wP)).nonClifford = 0 := by
    unfold cstT Circ.nonClifford
    induction (wordBits (wl P)) with
    | nil => rfl
    | cons c l ih =>
      rw [List.filterMap_cons]
      split_ifs <;> simp_all
  simp [entryT, nonClifford_append', nonClifford_lift, nc_selT, nc_rowT, dotT, cnc_flatMap,
    nc_mulT, scaleT, Circ.nonClifford_append, hc]
  ring

theorem nc_signT : (signT : TM b k s h m P t wM wR wP).nonClifford = 2 ^ m * (2 * mcxC m) := by
  simp [signT, mnc_flatMap, nonClifford_append', nonClifford_lift, nc_eqF, length_labels,
    mnc_cons]
  ring

theorem nc_refl0T : (refl0T : Circ (Wire b s h m P t wM wR wP)).nonClifford = mcxC m := by
  have hx : (xAll : Circ (Wire b s h m P t wM wR wP)).nonClifford = 0 := by
    simp [xAll, Circ.nonClifford_cons, cnc_map]
  rw [refl0T, Circ.nonClifford_append, Circ.nonClifford_append, Circ.nonClifford_append,
    Circ.nonClifford_append, hx, nonClifford_mcx _ _ _ (by simp [ancs])]
  simp [Circ.nonClifford]

/-- **The count of the template** is `tmplCount` of the kit counts. -/
theorem nonClifford_tmplT (q : ℕ) (mul : Circ (MW P wM)) (rot : Circ (RW P wR))
    (cst : CWord (wl P) → Bool) (phW : Fin s → ℕ) (phLe : ∀ i, phW i ≤ wP)
    (phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i))) :
    (tmplT q mul rot cst phW phLe phC : TM b k s h m P t wM wR wP).nonClifford =
      tmplCount k s h m P t q mul.nonClifford rot.nonClifford (∑ i, (phC i).nonClifford) := by
  have hpre : (prepT mul rot cst : TM b k s h m P t wM wR wP).nonClifford =
      2 * (2 ^ m * (2 * mcxC m + 2 * wl P) + 2 * (2 ^ m * (2 * mcxC m)) + s * mul.nonClifford +
        mul.nonClifford) + rot.nonClifford := by
    simp [prepT, nonClifford_append', nonClifford_lift, MCirc.nonClifford_adjoint, nc_entryT,
      hadT, cnc_map, rotT, Circ.nonClifford_relabel]
    ring
  have hround : (roundT mul rot cst : TM b k s h m P t wM wR wP).nonClifford =
      2 * (2 * (2 ^ m * (2 * mcxC m + 2 * wl P) + 2 * (2 ^ m * (2 * mcxC m)) + s * mul.nonClifford +
        mul.nonClifford) + rot.nonClifford) + mcxC m := by
    simp [roundT, nonClifford_append', nonClifford_lift, MCirc.nonClifford_adjoint, hpre,
      nc_refl0T, piT, negT, Circ.nonClifford_cons]
    ring
  simp [tmplT, ampT, nonClifford_append', nonClifford_lift, MCirc.nonClifford_adjoint, nc_loadT,
    hpre, hround, nonClifford_flatten_replicate, nc_signT, flipT, hadT, cnc_map,
    Circ.nonClifford_cons, tmplCount]
  ring

end Stages2

/-! ### The classical shadow: the words computed by the classical stage (block C) -/

section Shadow

variable {b k s h m P : ℕ}

/-- The zero word. -/
abbrev zw (n : ℕ) : CWord n → Bool := zeros (CWord n)

/-- Sign extension of a `P + 2`-bit word to `wl P` bits. -/
def sextW (x : CWord (P + 2) → Bool) : CWord (wl P) → Bool := fun c => x (sx c)

/-- The low `P + 2` bits of a `wl P`-bit word (read by the flag rotation). -/
def lowBits (x : CWord (wl P) → Bool) : CWord (P + 2) → Bool :=
  fun c => x (c.1, Fin.castLE (show P + 2 ≤ 2 * P + 2 by omega) c.2)

/-- The sign-extended stored word of entry `e`. -/
def mWord (mem : ColMem k s h m P → Bool) (e : ColEntry k s h m) : CWord (wl P) → Bool :=
  fun c => mem (mBit e c)

variable (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ)
  (mem : ColMem k s h m P → Bool)

/-- The words of `Z v`: `0 ⊞ g(ẑ_i, v_i)`. -/
def zvOf (zx v : Fin s → CWord (wl P) → Bool) : Fin s → CWord (wl P) → Bool :=
  fun i => cwAdd (wl P) (zw _) (g (zx i) (v i))

/-- The words of `Yᴴ Z v`: `u_l = ⊞_i g(Yᴴ_{li}, (Zv)_i)` in the order of the circuit. -/
def uOf (zv : Fin s → CWord (wl P) → Bool) : Fin h → CWord (wl P) → Bool := fun l =>
  (List.finRange s).foldl (fun acc i => cwAdd (wl P) acc (g (mWord mem (eY l i)) (zv i))) (zw _)

/-- The words of `C_j + X u`. -/
def vOf (j : Fin k) (u : Fin h → CWord (wl P) → Bool) : Fin s → CWord (wl P) → Bool := fun i =>
  (List.finRange h).foldl (fun acc l => cwAdd (wl P) acc (g (mWord mem (eX i l)) (u l)))
    (mWord mem (eC i j))

/-- The iterates `v⁽τ⁾` of the recurrence `v ← C_j + X(Yᴴ Z v)` from zero, as words. -/
def iterV (j : Fin k) (zx : Fin s → CWord (wl P) → Bool) : ℕ → Fin s → CWord (wl P) → Bool
  | 0 => fun _ => zw _
  | τ + 1 => vOf g mem j (uOf g mem (zvOf g zx (iterV j zx τ)))

variable (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool)

/-- The sign-extended phase words of the label `λ`. -/
def zxOf (l : Fin b → Bool) : Fin s → CWord (wl P) → Bool := fun i => sextW (yph l i)

/-- The computed `w = Z v⁽t⁾`. -/
def wHat (t : ℕ) (l : Fin b → Bool) (j : Fin k) : Fin s → CWord (wl P) → Bool :=
  zvOf g (zxOf yph l) (iterV g mem j (zxOf yph l) t)

/-- **The data words after the classical stage**, for the label `λ` and the column `j`. -/
def ldWords (t : ℕ) (l : Fin b → Bool) (j : Fin k) : WordReg s h m t → CWord (wl P) → Bool :=
  Sum.elim (fun i => mWord mem (eC i j)) <| Sum.elim (fun a => mWord mem (eA a j)) <|
    Sum.elim (zxOf yph l) <|
    Sum.elim (fun p => zvOf g (zxOf yph l) (iterV g mem j (zxOf yph l) p.1) p.2) <|
    Sum.elim (fun p => uOf g mem (zvOf g (zxOf yph l) (iterV g mem j (zxOf yph l) p.1)) p.2) <|
    Sum.elim (fun p => iterV g mem j (zxOf yph l) p.1 p.2) fun _ => zw _

/-- The computed entry `ŷ_a = Â_{aj} ⊞ ⊞_i g(B̂_{ai}, ŵ_i)` of (F.9). -/
def yHat (t : ℕ) (l : Fin b → Bool) (j : Fin k) (a : Fin m → Bool) : CWord (wl P) → Bool :=
  (List.finRange s).foldl
    (fun acc i => cwAdd (wl P) acc (g (mWord mem (eB a i)) (wHat g mem yph t l j i)))
    (mWord mem (eA a j))

/-- The computed scaled entry `0 ⊞ g(cst, ŷ_a)` (`cst` the word of `γ√k'`). -/
def ysHat (cst : CWord (wl P) → Bool) (t : ℕ) (l : Fin b → Bool) (j : Fin k) (a : Fin m → Bool) :
    CWord (wl P) → Bool :=
  cwAdd (wl P) (zw _) (g cst (yHat g mem yph t l j a))

/-- The words after the entry stage: the data words, the entry and the scaled entry. -/
def entWords (cst : CWord (wl P) → Bool) (t : ℕ) (l : Fin b → Bool) (j : Fin k)
    (a : Fin m → Bool) : WordReg s h m t → CWord (wl P) → Bool :=
  Function.update (Function.update (ldWords g mem yph t l j) rY (yHat g mem yph t l j a)) rYs
    (ysHat g mem yph cst t l j a)

/-- **The computed flag amplitude**: the value read by the rotation, the low `P + 2` bits of the
scaled entry. -/
noncomputable def ampHat (cst : CWord (wl P) → Bool) (t : ℕ) (l : Fin b → Bool) (j : Fin k)
    (a : Fin m → Bool) : ℂ :=
  cwVal (P + 2) P (lowBits (ysHat g mem yph cst t l j a))

end Shadow

/-! ### Basis states and embeddings of the small space -/

/-- The labels `(λ, j)` of the columns. -/
abbrev Lab (b k : ℕ) := (Fin b → Bool) × Fin k

/-- The small space: a label `(λ, j)`, an output index `a` and a flag value. -/
abbrev Sm (b k m : ℕ) := Lab b k × ((Fin m → Bool) × Bool)

section States

variable {b k s h m P t wM wR wP : ℕ}

/-- The basis state with label `λ`, column code `jc`, output index `a`, flag `f`, word registers
`wd`, phase words `pw`, and every ancilla and scratch wire zero. -/
def mkState (l : Fin b → Bool) (jc a : Fin m → Bool) (f : Bool)
    (wd : WordReg s h m t → CWord (wl P) → Bool) (pw : Fin s → CWord (P + 2) → Bool) :
    Wire b s h m P t wM wR wP → Bool :=
  Sum.elim l <| Sum.elim jc <| Sum.elim a <| Sum.elim (fun _ => f) <| Sum.elim (fun _ => false) <|
    Sum.elim (fun p => wd p.1 p.2) <| Sum.elim (fun p => pw p.1 p.2) fun _ => false

/-- **The embedding of the small space** with data `wd, pw`: column `((λ, j), (a, f))` is the
basis state `|λ, j, a, f, wd, pw, 0⟩` (an isometry for `k ≤ 2^m`, `JW_isometry`). -/
def JW (wd : Sm b k m → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Sm b k m → Fin s → CWord (P + 2) → Bool) :
    Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ :=
  Matrix.of fun x p => if x = mkState p.1.1 (binCode m p.1.2) p.2.1 p.2.2 (wd p) (pw p) then 1 else 0

/-- The embedding with data depending only on the label. -/
def JL (wd : Lab b k → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Lab b k → Fin s → CWord (P + 2) → Bool) :
    Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ :=
  JW (fun p => wd p.1) (fun p => pw p.1)

/-- The clean inputs, every register zero. -/
def J0 : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ :=
  JL (fun _ _ => zw _) (fun _ _ => zeros _)

/-- The data words after the memory scan: `C_j` and `Ā_{:,j}` loaded, every other register
zero. -/
def scWords (mem : ColMem k s h m P → Bool) (j : Fin k) : WordReg s h m t → CWord (wl P) → Bool :=
  Sum.elim (fun i => mWord mem (eC i j)) <| Sum.elim (fun a => mWord mem (eA a j)) fun _ => zw _

/-- The data words after the phases: also the sign-extended phase words `ẑ_i` of `λ`. -/
def phWords (mem : ColMem k s h m P → Bool) (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool)
    (l : Fin b → Bool) (j : Fin k) : WordReg s h m t → CWord (wl P) → Bool :=
  Sum.elim (fun i => mWord mem (eC i j)) <| Sum.elim (fun a => mWord mem (eA a j)) <|
    Sum.elim (zxOf yph l) fun _ => zw _

/-- The states after the memory scan. -/
def Js (mem : ColMem k s h m P → Bool) : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ :=
  JL (fun p => scWords mem p.2) (fun _ _ => zeros _)

/-- The states after the phases. -/
def Jp (mem : ColMem k s h m P → Bool) (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) :
    Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ :=
  JL (fun p => phWords mem yph p.1 p.2) (fun p => yph p.1)

/-- The states after the classical stage. -/
def Jd (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ) (mem : ColMem k s h m P → Bool)
    (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) :
    Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ :=
  JL (fun p => ldWords g mem yph t p.1 p.2) (fun p => yph p.1)

/-- The states after the entry stage. -/
def Je (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ) (mem : ColMem k s h m P → Bool)
    (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) (cst : CWord (wl P) → Bool) :
    Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ :=
  JW (fun p => entWords g mem yph cst t p.1.1 p.1.2 p.2.1) (fun p => yph p.1.1)

/-- **The embeddings are isometries** for `k ≤ 2^m`: distinct points of the small space are
distinct basis states (the label, the column code, the output index and the flag are read off). -/
theorem JW_isometry (hk : k ≤ 2 ^ m) (wd : Sm b k m → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Sm b k m → Fin s → CWord (P + 2) → Bool) :
    (JW wd pw : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ)ᴴ *
      (JW wd pw : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) = 1 := by
  have hinj : ∀ p p' : Sm b k m,
      (mkState p.1.1 (binCode m p.1.2) p.2.1 p.2.2 (wd p) (pw p) :
          Wire b s h m P t wM wR wP → Bool) =
        mkState p'.1.1 (binCode m p'.1.2) p'.2.1 p'.2.2 (wd p') (pw p') → p = p' := by
    intro p p' e
    have h1 : p.1.1 = p'.1.1 := funext fun i => by simpa [mkState] using congrFun e (Sum.inl i)
    have h2 : binCode m p.1.2 = binCode m p'.1.2 := funext fun i => by
      simpa [mkState] using congrFun e (Sum.inr (Sum.inl i))
    have h3 : p.2.1 = p'.2.1 := funext fun i => by
      simpa [mkState] using congrFun e (Sum.inr (Sum.inr (Sum.inl i)))
    have h4 : p.2.2 = p'.2.2 := by
      simpa [mkState] using congrFun e (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    exact Prod.ext (Prod.ext h1
      (Fin.ext (binCode_injective (p.1.2.2.trans_le hk) (p'.1.2.2.trans_le hk) h2)))
      (Prod.ext h3 h4)
  ext p p'
  simp only [JW, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (mkState p.1.1 (binCode m p.1.2) p.2.1 p.2.2 (wd p) (pw p))]
  · simp only [ite_true, star_one, one_mul]
    by_cases hp : p = p'
    · subst hp; simp
    · rw [ite_eq_right, ite_eq_right hp]
      intro e
      exact hp (hinj _ _ e)
  · intro x _ hx; simp [hx]
  · simp

end States

/-! ### Operators on the small space (block E) -/

section Small

variable {b k m : ℕ}

/-- `H^{⊗m}` on the output index. -/
noncomputable def hadS : Matrix (Sm b k m) (Sm b k m) ℂ :=
  Matrix.of fun p p' => if p.1 = p'.1 ∧ p.2.2 = p'.2.2 then walshSigned (fun _ => false) p.2.1 p'.2.1
    else 0

/-- The flag flip. -/
def flipS : Matrix (Sm b k m) (Sm b k m) ℂ :=
  Matrix.of fun p p' => if p.1 = p'.1 ∧ p.2.1 = p'.2.1 ∧ p.2.2 = !p'.2.2 then 1 else 0

/-- The sign diagonal `S_σ` on the output index. -/
def signS (σ : (Fin m → Bool) → Bool) : Matrix (Sm b k m) (Sm b k m) ℂ :=
  diagonal fun p => if σ p.2.1 then -1 else 1

/-- The input port `ι`: output index zero, flag zero. -/
def iota0 : Matrix (Sm b k m) (Lab b k) ℂ :=
  Matrix.of fun p l => if p.1 = l ∧ p.2.1 = zeros (Fin m) ∧ p.2.2 = false then 1 else 0

/-- The success port `υ`: flag one. -/
def ups : Matrix (Sm b k m) (Lab b k × (Fin m → Bool)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2.1 = q.2 ∧ p.2.2 = true then 1 else 0

/-- **The flag rotation controlled by the output index**: `flagRot (amp (λ,j) a)` on the flag of
the block `((λ, j), a)`. Always unitary (the clipped rotation). -/
noncomputable def rotBlock (amp : Lab b k → (Fin m → Bool) → ℂ) : Matrix (Sm b k m) (Sm b k m) ℂ :=
  Matrix.of fun p p' => if p.1 = p'.1 ∧ p.2.1 = p'.2.1 then flagRot (amp p.1 p.2.1) p.2.2 p'.2.2
    else 0

/-- The sign diagonal is unitary. -/
theorem signS_mem_unitaryGroup (σ : (Fin m → Bool) → Bool) :
    (signS σ : Matrix (Sm b k m) (Sm b k m) ℂ) ∈ unitaryGroup (Sm b k m) ℂ :=
  diagonal_mem_unitaryGroup fun p => by split_ifs <;> simp

/-- The input port is an isometry. -/
theorem iota0_isometry :
    (iota0 : Matrix (Sm b k m) (Lab b k) ℂ)ᴴ * (iota0 : Matrix (Sm b k m) (Lab b k) ℂ) = 1 := by
  ext l l'
  simp only [iota0, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (l, (zeros (Fin m), false))]
  · by_cases h : l = l' <;> simp [h]
  · rintro ⟨l₀, a, f⟩ _ hne
    by_cases h1 : l₀ = l ∧ a = zeros (Fin m) ∧ f = false
    · obtain ⟨rfl, rfl, rfl⟩ := h1; exact absurd rfl hne
    · simp [h1]
  · simp

/-- The success port is an isometry. -/
theorem ups_isometry : (ups : Matrix (Sm b k m) (Lab b k × (Fin m → Bool)) ℂ)ᴴ *
    (ups : Matrix (Sm b k m) (Lab b k × (Fin m → Bool)) ℂ) = 1 := by
  ext q q'
  simp only [ups, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (q.1, (q.2, true))]
  · by_cases h : q = q'
    · subst h; simp
    · have h' : ¬ (q.1 = q'.1 ∧ q.2 = q'.2) := fun e => h (Prod.ext e.1 e.2)
      simp [h, h']
  · rintro ⟨l₀, a, f⟩ _ hne
    by_cases h1 : l₀ = q.1 ∧ a = q.2 ∧ f = true
    · obtain ⟨rfl, rfl, rfl⟩ := h1; exact absurd rfl hne
    · simp [h1]
  · simp

/-- The flag flip is unitary (a permutation). -/
theorem flipS_mem_unitaryGroup :
    (flipS : Matrix (Sm b k m) (Sm b k m) ℂ) ∈ unitaryGroup (Sm b k m) ℂ := by
  have key : (flipS : Matrix (Sm b k m) (Sm b k m) ℂ) * flipS = 1 := by
    ext p p'
    simp only [flipS, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (p.1, (p.2.1, !p.2.2))]
    · by_cases h : p = p'
      · subst h; simp
      · have h' : ¬ (p.1 = p'.1 ∧ p.2.1 = p'.2.1 ∧ p.2.2 = p'.2.2) := fun e =>
          h (Prod.ext e.1 (Prod.ext e.2.1 e.2.2))
        rw [ite_eq_right h, ite_eq_left ⟨rfl, rfl, by simp⟩, one_mul, ite_eq_right]
        intro e; exact h' ⟨e.1, e.2.1, by simpa using e.2.2⟩
    · rintro ⟨l₀, a, f⟩ _ hne
      by_cases h1 : p.1 = l₀ ∧ p.2.1 = a ∧ p.2.2 = !f
      · exfalso; apply hne; obtain ⟨rfl, rfl, e⟩ := h1; simp [e]
      · rw [ite_eq_right h1, zero_mul]
    · simp
  have hst : star (flipS : Matrix (Sm b k m) (Sm b k m) ℂ) = flipS := by
    rw [star_eq_conjTranspose]
    ext p p'
    simp only [flipS, conjTranspose_apply, Matrix.of_apply]
    by_cases h : p'.1 = p.1 ∧ p'.2.1 = p.2.1 ∧ p'.2.2 = !p.2.2
    · have h' : p.1 = p'.1 ∧ p.2.1 = p'.2.1 ∧ p.2.2 = !p'.2.2 :=
        ⟨h.1.symm, h.2.1.symm, by rw [h.2.2, Bool.not_not]⟩
      rw [ite_eq_left h, ite_eq_left h', star_one]
    · have h' : ¬ (p.1 = p'.1 ∧ p.2.1 = p'.2.1 ∧ p.2.2 = !p'.2.2) := fun e =>
        h ⟨e.1.symm, e.2.1.symm, by rw [e.2.2, Bool.not_not]⟩
      rw [ite_eq_right h, ite_eq_right h', star_zero]
  exact ⟨by rw [hst, key], by rw [hst, key]⟩

variable {s : ℕ}

/-- **The target on the small space**: `|λ, j⟩ ↦ |λ, j⟩ ⊗ (padded F(Z_λ)|j⟩) ⊗ |0⟩_flag`. -/
noncomputable def tgtS (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (z : (Fin b → Bool) → Fin s → ℂ) : Matrix (Sm b k m) (Lab b k) ℂ :=
  Matrix.of fun p l => if p.1 = l ∧ p.2.2 = false then
    (padRows m k * feedback V (diagonal (z l.1))) p.2.1 l.2 else 0

/-- **The ideal flag amplitude** `γ√k' y_a`, `y_a = (W F(Z_λ))_{aj}`. -/
noncomputable def ampStar (σ : (Fin m → Bool) → Bool) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (z : (Fin b → Bool) → Fin s → ℂ) (cS : ℝ) : Lab b k → (Fin m → Bool) → ℂ :=
  fun l a => (cS : ℂ) * (walshSigned σ * padRows m k * feedback V (diagonal (z l.1))) a l.2

/-- **The ideal internal vector** `w = Z_λ (I - D Z_λ)⁻¹ C_j`. -/
noncomputable def wIdeal (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (z : (Fin b → Bool) → Fin s → ℂ) (l : Fin b → Bool) (j : Fin k) (i : Fin s) : ℂ :=
  (diagonal (z l) * ((1 - blkD V * diagonal (z l))⁻¹ * blkC V)) i j

end Small

/-! ### Parameters -/

/-- `q = ⌈8√B_λ⌉ = ⌈2M₀⌉` with `M₀ = 4√B_λ`, so that `sin(π/(4q+2)) ≤ 1/(2M₀)`. -/
noncomputable def colQ (b k : ℕ) (δ : ℝ) : ℕ := ⌈8 * Real.sqrt (Blam b k δ)⌉₊

/-- `γ = sin(π/(4q+2))`. -/
noncomputable def colGam (q : ℕ) : ℝ := Real.sin (Real.pi / (4 * q + 2))

/-- The scale `γ√k'` of the flag amplitude. -/
noncomputable def colCst (q m : ℕ) : ℝ := colGam q * Real.sqrt (2 ^ m)

/-- The logarithmic parameter `L = log₂(d+1) + log₂(B_λ+1) + log₂(1/ε)` of the root. -/
noncomputable def colL (k s b : ℕ) (δ ε : ℝ) : ℝ :=
  Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (Blam b k δ + 1) + Real.logb 2 (1 / ε)

/-- **The working precision** `P = c₀ (⌈L⌉ + 1)` ("polynomially many bits in the
logarithmic parameters suffice"), the constant `c₀` depending on `r` only. -/
noncomputable def colP (c₀ k s b : ℕ) (δ ε : ℝ) : ℕ := c₀ * (⌈colL k s b δ ε⌉₊ + 1)

/-- **The number of Neumann steps** `t = c₀ (P + 1)` ("logarithmically many Neumann
terms"). -/
def colT (c₀ P : ℕ) : ℕ := c₀ * (P + 1)

/-- The rotation tolerance `ξ = ε / (2(2q+1))` ("An operator error `O(ε/(q+1))` per
preparation or reflection gives `O(ε)` total by telescoping"). -/
noncomputable def colXi (q : ℕ) (ε : ℝ) : ℝ := ε / (2 * (2 * q + 1))

/-- The amplitude tolerance `η = ε / (12(2q+1))`: with the `3`-Lipschitz block rotation,
the preparation and the `q` iterates move by at most `(4q+1) · 3η ≤ ε/2`. -/
noncomputable def colEta (q : ℕ) (ε : ℝ) : ℝ := ε / (12 * (2 * q + 1))

/-- The word of a real constant: `round(2^P c)` in the real part, zero imaginary part. -/
noncomputable def cstWord (P : ℕ) (c : ℝ) : CWord (wl P) → Bool :=
  fun p => if p.1 then false else intWord (wl P) (round ((2 : ℝ) ^ P * c)) p.2

/-! ### Interfaces of the kit -/

/-- The semantics of a multiply–accumulate circuit (last conjunct of `MulAddCircuits`). -/
def MulSem {n wM : ℕ} (mul : Circ (CWord n ⊕ CWord n ⊕ CWord n ⊕ Fin wM))
    (g : (CWord n → Bool) → (CWord n → Bool) → ℤ × ℤ) : Prop :=
  ∀ x y acc : CWord n → Bool,
    mul.eval * ket (Sum.elim x (Sum.elim y (Sum.elim acc (zeros (Fin wM))))) =
      ket (Sum.elim x (Sum.elim y (Sum.elim (cwAdd n acc (g x y)) (zeros (Fin wM)))))

/-- The rounding error of the products (fourth conjunct of `MulAddCircuits`). -/
def MulErr {n : ℕ} (P : ℕ) (g : (CWord n → Bool) → (CWord n → Bool) → ℤ × ℤ) : Prop :=
  ∀ x y, ‖(⟨((g x y).1 : ℝ) / 2 ^ P, ((g x y).2 : ℝ) / 2 ^ P⟩ : ℂ) -
    cwVal n P x * cwVal n P y‖ ≤ 2 / 2 ^ P

/-- The semantics of the phase circuits (`PhaseCircuits.spec`), with the computed words `yph`. -/
def PhSem {b s P : ℕ} {phW : Fin s → ℕ}
    (phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i)))
    (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) : Prop :=
  ∀ i l, (phC i).eval * ket (Sum.elim (Sum.elim l (zeros _)) (zeros (Fin (phW i)))) =
    ket (Sum.elim (Sum.elim l (yph l i)) (zeros (Fin (phW i))))

/-- The accuracy of the computed phase words (`PhaseCircuits.spec`). -/
def PhErr {b s P : ℕ} (z : (Fin b → Bool) → Fin s → ℂ)
    (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) : Prop :=
  ∀ l i, ‖cwVal (P + 2) P (yph l i) - z l i‖ ≤ 1 / 2 ^ P

/-- The accuracy of the rotation circuit (last conjunct of `FlagRotCircuits`). -/
def RotSem {P wR : ℕ} (rot : Circ (RW P wR)) (ξ : ℝ) : Prop :=
  ‖rot.eval * rotIn P wR - rotOut P wR‖ ≤ ξ

/-! ## The block interfaces

Each `Spec_*` below is one obligation of the proof of Theorem F.1, stated for an arbitrary kit
where possible. `Spec_D_spread` and `Spec_F_walsh` are the statements of
`Prob.walsh_spread_unitary_M0` (`S5/Probability.lean`) and `Walsh.walsh_preprocessing`
(`S5/Walsh.lean`), quoted. -/

/-! ### Block D and block F (proved in `S5/Probability.lean`, `S5/Walsh.lean`) -/

/-- **Block D**, the statement of `Prob.walsh_spread_unitary_M0`: for a family of
unitaries, with probability at least `1 - δ` over the signs, every transformed entry obeys
`√k' |(W · pad · U_λ)_{aj}| ≤ M₀ = 4√B_λ`. -/
def Spec_D_spread : Prop :=
  ∀ (b k : ℕ), 1 ≤ k → ∀ (δ : ℝ), 0 < δ → δ < 1 / 2 →
    ∀ U : (Fin b → Bool) → Matrix (Fin k) (Fin k) ℂ, (∀ l, U l ∈ unitaryGroup (Fin k) ℂ) →
      1 - δ ≤ unifProb ((Fin (Nat.clog 2 k) → Bool) → Bool) (fun σ =>
        ∀ l j a, Real.sqrt (2 ^ Nat.clog 2 k) *
            ‖(walshSigned σ * padRows (Nat.clog 2 k) k * U l) a j‖ ≤
          4 * Real.sqrt (Blam b k δ))

/-- **Block F**, the statement of `Walsh.walsh_preprocessing`: the first two
conjuncts of `labelled_columns`. -/
def Spec_F_walsh : Prop :=
  ∃ K : ℝ, ∀ k s : ℕ, 1 ≤ k →
    (2 ^ Nat.clog 2 k ≤ 2 * k) ∧
    ∀ σ : (Fin (Nat.clog 2 k) → Bool) → Bool,
      ∃ p : LinProg ((Fin k × Fin k) ⊕ (Fin k × Fin s))
          (((Fin (Nat.clog 2 k) → Bool) × Fin k) ⊕ ((Fin (Nat.clog 2 k) → Bool) × Fin s)),
        p.WF ∧ (p.addCount : ℝ) ≤ K * k * (k + s) * Real.logb 2 (k + 1) ∧
          ∀ x, p.eval x = walshOut σ x

/-! ### Block A: transport to the wires of the root -/

/-- **Block A (transport).** Relabelling the structured work wires onto `Fin |Work|` turns the
clean inputs `colIn` and the target `colTarget` of the root into `J₀ ι` and `J₀ tgtS`: the error
of a template is the same operator norm on either wire set (`colEquiv` is a bijection, and the
clean states `colState` correspond to `mkState` with every work wire zero). -/
def Spec_A_transport : Prop :=
  ∀ (b k s h m P t wM wR wP : ℕ) (T : TM b k s h m P t wM wR wP) (mem : ColMem k s h m P → Bool)
    (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (z : (Fin b → Bool) → Fin s → ℂ),
    ‖((mrelabel (colEquiv b s h m P t wM wR wP) T).inst mem).eval *
          colIn b m (Fintype.card (Work s h m P t wM wR wP)) k -
        colTarget b m (Fintype.card (Work s h m P t wM wR wP)) V z‖ =
      ‖(T.inst mem).eval * ((J0 : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) * iota0 (b := b) (k := k) (m := m)) -
        (J0 : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) * tgtS (m := m) V z‖

/-! ### Block B: the exact stages -/

/-- **Block B (memory scan)**: on every clean input `|λ, j, a, f, 0⟩` (`a, f`
arbitrary, `j < k ≤ 2^m`), the scan writes the stored `C_j` and `Ā_{:,j}` into their registers
(the equality flag `[j = j₀]` fires for `j₀ = j` only) and returns the equality flag and the ladder
ancillas to zero. -/
def Spec_B_scan : Prop :=
  ∀ (b k s h m P t wM wR wP : ℕ) (mem : ColMem k s h m P → Bool), k ≤ 2 ^ m →
    ((scanCol : TM b k s h m P t wM wR wP).inst mem).eval *
        (J0 : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) =
      (Js mem : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ)

/-- **Block B (phases)**: after the scan, the `s` phase circuits (each relabelled onto
the label, its phase word and the shared phase scratch) write the phase words `yph λ i` and return
the scratch to zero, and the sign-extended copies write `ẑ_i`. Uses the semantics of the phase
circuits on clean scratch only. -/
def Spec_B_phase : Prop :=
  ∀ (b k s h m P t wM wR wP : ℕ) (phW : Fin s → ℕ) (phLe : ∀ i, phW i ≤ wP)
    (phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i)))
    (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) (mem : ColMem k s h m P → Bool),
    PhSem phC yph →
    ((phaseT phW phLe phC : TM b k s h m P t wM wR wP).inst mem).eval *
        (Js mem : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) =
      (Jp mem yph : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ)

/-- **Block B (recurrence)**: after the phases, the `t` steps of
`v ← C_j + X(Yᴴ Z v)` from zero and the final `w = Z v⁽ᵗ⁾` write every iterate word as computed by
`iterV`, `zvOf`, `uOf` from the products `g` (each coefficient loaded from memory and cleared), and
return the coefficient register and the multiply scratch to zero. Uses the semantics of the
multiply–accumulate circuit on clean scratch only. -/
def Spec_B_rec : Prop :=
  ∀ (b k s h m P t wM wR wP : ℕ) (mul : Circ (MW P wM))
    (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ)
    (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) (mem : ColMem k s h m P → Bool),
    MulSem mul g →
    ((recT mul : TM b k s h m P t wM wR wP).inst mem).eval *
        (Jp mem yph : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) =
      (Jd g mem yph : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ)

/-- **Block B (classical stage)**, 646: the composite of the scan, the phases and
the recurrence (derived in `S5/Assembly.lean` from `Spec_B_scan`, `Spec_B_phase`, `Spec_B_rec`;
not a separate obligation). -/
def Spec_B_load : Prop :=
  ∀ (b k s h m P t wM wR wP : ℕ) (mul : Circ (MW P wM)) (phW : Fin s → ℕ)
    (phLe : ∀ i, phW i ≤ wP) (phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i)))
    (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ)
    (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) (mem : ColMem k s h m P → Bool),
    k ≤ 2 ^ m → MulSem mul g → PhSem phC yph →
    ((loadT mul phW phLe phC : TM b k s h m P t wM wR wP).inst mem).eval *
        (J0 : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) =
      (Jd g mem yph : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ)

/-- **Block B (entry stage)**, 646: after the classical stage, the entry stage writes
the entry `ŷ_a` (selection of `Ā_{aj}`, row scan for `B̄_{a,:}`, dot product with `ŵ`, row
cleared) and the scaled entry `0 ⊞ g(cst, ŷ_a)`, as computed by `yHat` and `ysHat`, and returns
every ancilla, the row register, the constant register and the scratch to zero. -/
def Spec_B_entry : Prop :=
  ∀ (b k s h m P t wM wR wP : ℕ) (mul : Circ (MW P wM)) (cst : CWord (wl P) → Bool)
    (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ)
    (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) (mem : ColMem k s h m P → Bool),
    MulSem mul g →
    ((entryT mul cst : TM b k s h m P t wM wR wP).inst mem).eval *
        (Jd g mem yph : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) =
      (Je g mem yph cst : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ)

/-- **Block B (exact small stages)**, on states whose data depend only on the label:
`H^{⊗m}` acts as `hadS`; the zero-input reflection as `I - 2ιιᴴ` (output index and flag zero; the
ladder ancillas clean); `S_Π` as `I - 2υυᴴ`; the sign gadget as `-I`; the flag flip as `flipS`;
and the sign scan, with the sign bits of the memory equal to `σ`, as `S_σ`. -/
def Spec_B_exact : Prop :=
  ∀ (b k s h m P t wM wR wP : ℕ) (wd : Lab b k → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Lab b k → Fin s → CWord (P + 2) → Bool),
    (hadT : Circ (Wire b s h m P t wM wR wP)).eval * JL wd pw = JL wd pw * hadS ∧
    (refl0T : Circ (Wire b s h m P t wM wR wP)).eval * JL wd pw =
      JL wd pw * (1 - (2 : ℂ) • (iota0 (b := b) (k := k) (m := m) * (iota0 (b := b) (k := k) (m := m))ᴴ)) ∧
    (piT : Circ (Wire b s h m P t wM wR wP)).eval * JL wd pw =
      JL wd pw * (1 - (2 : ℂ) • (ups (b := b) (k := k) (m := m) * (ups (b := b) (k := k) (m := m))ᴴ)) ∧
    (negT : Circ (Wire b s h m P t wM wR wP)).eval * JL wd pw = -JL wd pw ∧
    (flipT : Circ (Wire b s h m P t wM wR wP)).eval * JL wd pw = JL wd pw * flipS ∧
    ∀ (σ : (Fin m → Bool) → Bool) (mem : ColMem k s h m P → Bool), (∀ a, mem (Sum.inr a) = σ a) →
      ((signT : TM b k s h m P t wM wR wP).inst mem).eval * JL wd pw = JL wd pw * signS σ

/-! ### Block E: the rotation, the small space and the ideal rounds -/

/-- **Block E (rotation)**, with the orthogonality of if the rotation
circuit is within `ξ` of `flagRot` on clean inputs of every value word, then on the states
`|λ, j, a, f, wd, pw, 0⟩` (data depending on `(λ, j, a)` only, `k ≤ 2^m`) the relabelled circuit
is within `ξ` in operator norm of the block rotation with amplitude the value of the low
`P + 2` bits of the scaled-entry register. -/
def Spec_E_rot : Prop :=
  ∀ (b k s h m P t wM wR wP : ℕ) (rot : Circ (RW P wR)) (ξ : ℝ)
    (wd : Lab b k → (Fin m → Bool) → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Lab b k → (Fin m → Bool) → Fin s → CWord (P + 2) → Bool),
    k ≤ 2 ^ m → RotSem rot ξ →
    ‖(rotT rot : Circ (Wire b s h m P t wM wR wP)).eval *
          (JW (fun p => wd p.1 p.2.1) (fun p => pw p.1 p.2.1) :
            Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) -
        (JW (fun p => wd p.1 p.2.1) (fun p => pw p.1 p.2.1) :
            Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) *
          rotBlock (fun l a => cwVal (P + 2) P (lowBits (wd l a rYs)))‖ ≤ ξ

/-- **Block E (small space)**: `hadS` and every block rotation are unitary, and the block
rotation is `3`-Lipschitz in its amplitudes (`clipAmp` is `1`-Lipschitz, `rotMat` is
`3`-Lipschitz on the disk of radius `3/4`, and the norm of a block-diagonal matrix is the largest
block norm). The flag flip, the sign diagonal and the ports are proved above
(`flipS_mem_unitaryGroup`, `signS_mem_unitaryGroup`, `iota0_isometry`, `ups_isometry`). -/
def Spec_E_small : Prop :=
  ∀ (b k m : ℕ),
    (hadS : Matrix (Sm b k m) (Sm b k m) ℂ) ∈ unitaryGroup (Sm b k m) ℂ ∧
    (∀ amp : Lab b k → (Fin m → Bool) → ℂ, rotBlock amp ∈ unitaryGroup (Sm b k m) ℂ) ∧
    ∀ (amp amp' : Lab b k → (Fin m → Bool) → ℂ) (η : ℝ), 0 ≤ η → (∀ l a, ‖amp l a - amp' l a‖ ≤ η) →
      ‖(rotBlock amp - rotBlock amp' : Matrix (Sm b k m) (Sm b k m) ℂ)‖ ≤ 3 * η

/-- **Block E (the ideal signed rounds)**: with the ideal amplitudes
`γ√k' (W F(Z_λ))_{aj}` (`γ = sin(π/(4q+2))`, `q = ⌈8√B_λ⌉`), on the success event of block D
the selected block of the ideal preparation is `γ` times an isometry (`|γ√k' y_a| ≤ 1/2`, no
clipping), so `q` signed rounds, the flag flip and `W† = S_σ H` prepare exactly the padded column
with the flag zero (`signed_rounds_flip`, `walshSigned = H S_σ`). -/
def Spec_E_ideal : Prop :=
  ∀ (b k s : ℕ) (δ : ℝ) (σ : (Fin (Nat.clog 2 k) → Bool) → Bool)
    (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (z : (Fin b → Bool) → Fin s → ℂ),
    1 ≤ k → 0 < δ → δ < 1 / 2 → (∀ l, feedback V (diagonal (z l)) ∈ unitaryGroup (Fin k) ℂ) →
    (∀ l j a, Real.sqrt (2 ^ Nat.clog 2 k) *
        ‖(walshSigned σ * padRows (Nat.clog 2 k) k * feedback V (diagonal (z l))) a j‖ ≤
      4 * Real.sqrt (Blam b k δ)) →
    signS σ * hadS * flipS *
        (-groverIterate (rotBlock (ampStar σ V z (colCst (colQ b k δ) (Nat.clog 2 k))) * hadS)
          iota0 ups) ^ colQ b k δ *
        (rotBlock (ampStar σ V z (colCst (colQ b k δ) (Nat.clog 2 k))) * hadS * iota0) =
      (tgtS V z : Matrix (Sm b k (Nat.clog 2 k)) (Lab b k) ℂ)

/-! ### Block C: the fixed-point error analysis -/

/-- **Block C (the recurrence)**, 650 ("bound every transformed entry error … including
error in `w`"; "for fixed `r`, logarithmically many Neumann terms and polynomially many bits in the
logarithmic parameters suffice"): for fixed `r` there are `c₁, C_w` such that for every
`c₀ ≥ c₁`, at precision `P = colP c₀ …` and `t = colT c₀ P` steps, the computed `ŵ = Z v⁽t⁾`
(stored data within `2^{-P}`, phase words within `2^{-P}`, products within `2 · 2^{-P}`, modular
words) is within `C_w (d+1)³ 2^{-P}` of `w = Z(I - DZ)⁻¹ C_j` entrywise and bounded by `C_w`. -/
def Spec_C_rec : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ (c₁ : ℕ) (Cw : ℝ), ∀ c₀ : ℕ, c₁ ≤ c₀ →
    ∀ (k s h b : ℕ), 1 ≤ k → h ≤ s → ∀ (δ ε : ℝ), 0 < δ → δ < 1 / 2 → 0 < ε → ε ≤ 1 →
    ∀ (m P t : ℕ), m = Nat.clog 2 k → P = colP c₀ k s b δ ε → t = colT c₀ P →
    ∀ (σ : (Fin m → Bool) → Bool) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
      (X Y : Matrix (Fin s) (Fin h) ℂ) (z : (Fin b → Bool) → Fin s → ℂ)
      (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ)
      (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) (mem : ColMem k s h m P → Bool),
      V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ → blkD V = X * Yᴴ → ‖X‖ ≤ Real.sqrt r →
      ‖Y‖ ≤ Real.sqrt r → (∀ l i, ‖z l i‖ = 1) →
      MemWithin P (walshSigned σ * padRows m k * blkA V) (walshSigned σ * padRows m k * blkB V)
        (blkC V) X Yᴴ σ mem →
      PhErr z yph → MulErr P g →
      ∀ l j i, ‖cwVal (wl P) P (wHat g mem yph t l j i) - wIdeal V z l j i‖ ≤
          Cw * ((k + s : ℝ) + 1) ^ 3 / 2 ^ P ∧
        ‖cwVal (wl P) P (wHat g mem yph t l j i)‖ ≤ Cw

/-- **Block C (the entry and its word)**, 650: for every bound `C_w` on the
computed `ŵ` there is `c₂` such that for every `c₀ ≥ c₂`, on the success event of block D, the
value read by the rotation (the low `P + 2` bits of `0 ⊞ g(cst, ŷ_a)`, `cst` the word of
`γ√k'`) is within `η = ε/(12(2q+1))` of the ideal amplitude `γ√k' (W F(Z_λ))_{aj}`. -/
def Spec_C_entry : Prop :=
  ∀ Cw : ℝ, ∃ c₂ : ℕ, ∀ c₀ : ℕ, c₂ ≤ c₀ →
    ∀ (k s h b : ℕ), 1 ≤ k → h ≤ s → ∀ (δ ε : ℝ), 0 < δ → δ < 1 / 2 → 0 < ε → ε ≤ 1 →
    ∀ (m P t : ℕ), m = Nat.clog 2 k → P = colP c₀ k s b δ ε → t = colT c₀ P →
    ∀ (σ : (Fin m → Bool) → Bool) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
      (X Y : Matrix (Fin s) (Fin h) ℂ) (z : (Fin b → Bool) → Fin s → ℂ)
      (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ)
      (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) (mem : ColMem k s h m P → Bool),
      V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ →
      MemWithin P (walshSigned σ * padRows m k * blkA V) (walshSigned σ * padRows m k * blkB V)
        (blkC V) X Yᴴ σ mem →
      MulErr P g →
      (∀ l j a, Real.sqrt (2 ^ m) *
          ‖(walshSigned σ * padRows m k * feedback V (diagonal (z l))) a j‖ ≤
        4 * Real.sqrt (Blam b k δ)) →
      (∀ l j i, ‖cwVal (wl P) P (wHat g mem yph t l j i) - wIdeal V z l j i‖ ≤
          Cw * ((k + s : ℝ) + 1) ^ 3 / 2 ^ P ∧
        ‖cwVal (wl P) P (wHat g mem yph t l j i)‖ ≤ Cw) →
      ∀ l j a, ‖ampHat g mem yph (cstWord P (colCst (colQ b k δ) m)) t l j a -
          ampStar σ V z (colCst (colQ b k δ) m) (l, j) a‖ ≤ colEta (colQ b k δ) ε

/-! ### Block G: well-formedness, counts and the regime -/

/-- **Well-formedness** of every stage, for well-formed kit circuits (distinct wires: the
registers of each relabelled circuit are distinct, the ladder ancillas are disjoint from their
controls and targets; memory-controlled gates are CNOT, X or S). -/
def Spec_WF : Prop :=
  ∀ (b k s h m P t wM wR wP : ℕ) (mul : Circ (MW P wM)) (rot : Circ (RW P wR))
    (cst : CWord (wl P) → Bool) (phW : Fin s → ℕ) (phLe : ∀ i, phW i ≤ wP)
    (phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i))),
    mul.WF → rot.WF → (∀ i, (phC i).WF) →
      (loadT mul phW phLe phC : TM b k s h m P t wM wR wP).WF ∧
      (entryT mul cst : TM b k s h m P t wM wR wP).WF ∧
      (hadT : Circ (Wire b s h m P t wM wR wP)).WF ∧
      (rotT rot : Circ (Wire b s h m P t wM wR wP)).WF ∧
      (refl0T : Circ (Wire b s h m P t wM wR wP)).WF ∧
      (piT : Circ (Wire b s h m P t wM wR wP)).WF ∧
      (negT : Circ (Wire b s h m P t wM wR wP)).WF ∧
      (flipT : Circ (Wire b s h m P t wM wR wP)).WF ∧
      (signT : TM b k s h m P t wM wR wP).WF

/-- **Block G (count arithmetic and precision)**, (F.5) and for the kit bounds of
`MulAddCircuits` (`c_M (n+1)^{e_M}`) and `FlagRotCircuits` (`c_R (P + log₂(1/ξ) + 1)^{e_R}`)
and every `c₀`, there are `K, e` with `P ≤ K L^e` and
`tmplCount ≤ K (sh + s C_Z + (k+s)√B_λ) L^e`. -/
def Spec_G_bound : Prop :=
  ∀ (cM cR : ℝ) (eM eR c₀ : ℕ), ∃ (K : ℝ) (e : ℕ),
    ∀ (k s h b : ℕ), 1 ≤ k → h ≤ s → ∀ (δ ε : ℝ), 0 < δ → δ < 1 / 2 → 0 < ε → ε ≤ 1 →
      ((colP c₀ k s b δ ε : ℕ) : ℝ) ≤ K * colL k s b δ ε ^ e ∧
      ∀ (mulC rotC phC Cz : ℕ),
        (mulC : ℝ) ≤ cM * (((wl (colP c₀ k s b δ ε) : ℕ) : ℝ) + 1) ^ eM →
        (rotC : ℝ) ≤ cR * ((colP c₀ k s b δ ε : ℝ) +
          Real.logb 2 (1 / colXi (colQ b k δ) ε) + 1) ^ eR →
        phC ≤ s * Cz →
        (tmplCount k s h (Nat.clog 2 k) (colP c₀ k s b δ ε) (colT c₀ (colP c₀ k s b δ ε))
            (colQ b k δ) mulC rotC phC : ℝ) ≤
          K * ((s : ℝ) * h + (s : ℝ) * Cz + ((k + s : ℝ)) * Real.sqrt (Blam b k δ)) *
            colL k s b δ ε ^ e

/-- **Block G (the polylogarithmic regime)**: with `h, b_λ, log₂(1/δ)` at most
`c (log₂(d+1) + 1)^c` and `C_Z ≤ c L'^c`, `L' = log₂(d+1) + log₂(1/ε) + 1`, the count, the total
quantum width `b + 2m + |Work|` (with the kit's work sizes: `MulAddCircuits`, `FlagRotCircuits`,
and the compacted phase scratch `≤ 3 · KZ (1 + b + ⌈log₂(d+1)⌉ + P)^cZ`) and the stored matrix and
sign data are `Õ(d)`, `Õ(d)`, `Õ(d²)`. -/
def Spec_G_regime : Prop :=
  ∀ (cM cR : ℝ) (eM eR c₀ : ℕ), ∃ (Kreg : ℕ → ℕ → ℕ → ℝ) (ereg : ℕ → ℕ → ℕ → ℕ),
    ∀ (c KZ cZ k s h b : ℕ), 1 ≤ k → h ≤ s → ∀ (δ ε : ℝ), 0 < δ → δ < 1 / 2 → 0 < ε → ε ≤ 1 →
      (h : ℝ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + 1) ^ c →
      (b : ℝ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + 1) ^ c →
      Real.logb 2 (1 / δ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + 1) ^ c →
      ∀ (mulC rotC phC Cz wM wR wP : ℕ),
        (mulC : ℝ) ≤ cM * (((wl (colP c₀ k s b δ ε) : ℕ) : ℝ) + 1) ^ eM →
        (wM : ℝ) ≤ cM * (((wl (colP c₀ k s b δ ε) : ℕ) : ℝ) + 1) ^ eM →
        (rotC : ℝ) ≤ cR * ((colP c₀ k s b δ ε : ℝ) +
          Real.logb 2 (1 / colXi (colQ b k δ) ε) + 1) ^ eR →
        (wR : ℝ) ≤ cR * ((colP c₀ k s b δ ε : ℝ) +
          Real.logb 2 (1 / colXi (colQ b k δ) ε) + 1) ^ eR →
        phC ≤ s * Cz →
        (Cz : ℝ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ c →
        wP ≤ 3 * (KZ * (1 + b + Nat.clog 2 (k + s + 1) + colP c₀ k s b δ ε) ^ cZ) →
        (tmplCount k s h (Nat.clog 2 k) (colP c₀ k s b δ ε) (colT c₀ (colP c₀ k s b δ ε))
            (colQ b k δ) mulC rotC phC : ℝ) ≤ Kreg c KZ cZ * (k + s : ℝ) *
          (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ ereg c KZ cZ ∧
        ((b + 2 * Nat.clog 2 k + Fintype.card (Work s h (Nat.clog 2 k) (colP c₀ k s b δ ε)
            (colT c₀ (colP c₀ k s b δ ε)) wM wR wP) : ℕ) : ℝ) ≤ Kreg c KZ cZ * (k + s : ℝ) *
          (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ ereg c KZ cZ ∧
        (Fintype.card (ColMem k s h (Nat.clog 2 k) (colP c₀ k s b δ ε)) : ℝ) ≤
          Kreg c KZ cZ * (k + s : ℝ) ^ 2 *
          (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ ereg c KZ cZ

end Col

end Sec6

end LinearQuerySynthesis
