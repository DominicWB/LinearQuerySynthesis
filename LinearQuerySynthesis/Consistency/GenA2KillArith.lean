import LinearQuerySynthesis.Consistency.GenA2KillG5
import LinearQuerySynthesis.Elem.WordPerm
import LinearQuerySynthesis.Gen.CompileCost

/-! # Theorem A.2, generation: compiled arithmetic on numbered wires (standalone check) -/

/-!
Most gates of a stage and of the terminal are compiled arithmetic: the phase oracles `phaseC` and
the Bennett circuits `bennett` of let-programs (`wordPhaseC`, `wordActC`, the port tests `portC`),
whose Boolean gates are `wcirc Wd n (letsProg n es)`. The package already has counted compilers
with value theorems (`Gen.letsProgC_val`, `Gen.wcircC_val`) and cost bounds
(`Gen.letsProgC_cost_le`, `Gen.wcircC_cost_le`). This file shows that they generate the quantum
gate list on numbered wires.

* Naturality: `gateRC_map`, `fwdRC_map`, `bennett_map`, `zW_map`, **`phaseC_map`**: the numbered
  image of `phaseC pos k gs o a` is `phaseC (f ∘ pos) k gs o (f a)`.
* `emitA`: write a list, charged `emit b + c₀ · arith b` per entry (the entry and the at most `c₀`
  operations on `b`-bit numbers that compute its wire numbers).
* **`phaseN_val`**: the counted program `phaseN` (counted compilation, then the gates on the numbered
  positions `posN`) returns the numbered image of the circuit `phaseC pos (n Wd) (wcirc Wd n
  (letsProg n es)) o a` whenever `posN = f ∘ pos`.
* **`phaseN_cost`**: its cost is the cost of the two counted compilers plus
  `(emit b + c₀ arith b)` per written gate; with `Gen.letsProgC_cost_le` and `Gen.wcircC_cost_le`
  this is polynomial.
-/

namespace LinearQuerySynthesis

namespace Elem

namespace GenQ

open Exec Gen SLC

section Nat

variable {W W' : Type*}

theorem gateRC_map (f : W → W') (pos : ℕ → W) (k : ℕ) (g : Gt) :
    (gateRC pos k g).map (RG.map f) = gateRC (f ∘ pos) k g := by
  cases g <;> simp only [gateRC] <;> (try split_ifs) <;> rfl

theorem fwdRC_map (f : W → W') (pos : ℕ → W) : ∀ (k : ℕ) (gs : List Gt),
    (fwdRC pos k gs).map (RG.map f) = fwdRC (f ∘ pos) k gs
  | _, [] => rfl
  | k, g :: gs => by
    rw [fwdRC, List.map_append, gateRC_map, fwdRC_map f pos (k + 1) gs, fwdRC]

theorem bennett_map (f : W → W') (pos : ℕ → W) (k : ℕ) (gs : List Gt) (l : List (ℕ × W)) :
    (bennett pos k gs l).map (RG.map f) = bennett (f ∘ pos) k gs (l.map (Prod.map id f)) := by
  simp only [bennett, List.map_append, fwdRC_map, copyRC, RCirc.rev, List.map_reverse,
    List.map_map]
  rfl

theorem zW_map (f : W → W') (a : W) : ECirc.map f (zW a) = zW (f a) := rfl

variable [DecidableEq W] [DecidableEq W']

/-- **The numbered image of a phase oracle is the phase oracle on the numbers.** -/
theorem phaseC_map {f : W → W'} (hf : Function.Injective f) (pos : ℕ → W) (k : ℕ)
    (gs : List Gt) (o : ℕ) (a : W) :
    ECirc.map f (phaseC pos k gs o a) = phaseC (f ∘ pos) k gs o (f a) := by
  simp only [phaseC, map_append, RCirc.lower_map hf, bennett_map, zW_map, List.map_cons,
    List.map_nil, Prod.map, id]

end Nat

/-- **Writing a list with the computation of its wire numbers**: `emit b + c₀ · arith b` per
entry. -/
def emitA {α : Type} (cm : CostIface) (b c₀ : ℕ) (c : List α) : Cnt (List α) :=
  ⟨c, c.length * (cm.emit b + c₀ * cm.arith b)⟩

@[simp] theorem emitA_val {α : Type} (cm : CostIface) (b c₀ : ℕ) (c : List α) :
    (emitA cm b c₀ c).val = c := rfl

@[simp] theorem emitA_cost {α : Type} (cm : CostIface) (b c₀ : ℕ) (c : List α) :
    (emitA cm b c₀ c).cost = c.length * (cm.emit b + c₀ * cm.arith b) := rfl

/-- **The counted phase oracle of a let-program on numbered wires**: the counted compilers of the
package, then the gates on the numbered positions `posN` (at most `c₀ = 8` operations per entry for
`wordPos`: a comparison, a remainder, a quotient, a test and the offsets). -/
def phaseN (cm : CostIface) (b Wd n : ℕ) (posN : ℕ → ℕ) (es : List WExp) (o aN : ℕ) :
    Cnt (ECirc ℕ) := do
  let prog ← letsProgC n es
  let gs ← wcircC Wd n prog
  emitA cm b 8 (phaseC posN (n * Wd) gs o aN)

/--  **standalone check, value: the counted program writes the compiled phase oracle on numbered wires.** -/
theorem phaseN_val (cm : CostIface) (b Wd n : ℕ) {W : Type*} [DecidableEq W] {f : W → ℕ}
    (hf : Function.Injective f) (pos : ℕ → W) {posN : ℕ → ℕ} (hpos : posN = f ∘ pos)
    (es : List WExp) (o : ℕ) (a : W) :
    (phaseN cm b Wd n posN es o (f a)).val =
      ECirc.map f (phaseC pos (n * Wd) (wcirc Wd n (letsProg n es)) o a) := by
  simp only [phaseN, val_bind, letsProgC_val, wcircC_val, emitA_val, phaseC_map hf, hpos]

/--  **standalone check, cost: the counted compilers plus `emit b + 8 arith b` per written gate.** -/
theorem phaseN_cost (cm : CostIface) (b Wd n : ℕ) (posN : ℕ → ℕ) (es : List WExp) (o aN : ℕ) :
    (phaseN cm b Wd n posN es o aN).cost = (letsProgC n es).cost +
      ((wcircC Wd n (letsProg n es)).cost +
        (phaseC posN (n * Wd) (wcirc Wd n (letsProg n es)) o aN).length *
          (cm.emit b + 8 * cm.arith b)) := by
  simp only [phaseN, cost_bind, letsProgC_val, wcircC_val, emitA_cost]

theorem length_gateRC_le' {W : Type*} (pos : ℕ → W) (k : ℕ) (g : Gt) :
    (gateRC pos k g).length ≤ 2 := by
  cases g <;> simp only [gateRC] <;> (try split_ifs) <;> simp

theorem length_fwdRC_le' {W : Type*} (pos : ℕ → W) : ∀ (k : ℕ) (gs : List Gt),
    (fwdRC pos k gs).length ≤ 2 * gs.length
  | _, [] => by simp [fwdRC]
  | k, g :: gs => by
    rw [fwdRC, List.length_append, List.length_cons]
    have := length_gateRC_le' pos k g
    have := length_fwdRC_le' pos (k + 1) gs
    omega

theorem length_phaseC_le' {W : Type*} [DecidableEq W] (pos : ℕ → W) (k : ℕ) (gs : List Gt)
    (o : ℕ) (a : W) : (phaseC pos k gs o a).length ≤ 2 * (19 * (4 * gs.length + 1)) + 4 := by
  have h1 := RCirc.length_lower_le' (bennett pos k gs [(o, a)])
  have h2 : (bennett pos k gs [(o, a)]).length ≤ 4 * gs.length + 1 := by
    have := length_fwdRC_le' pos k gs
    simp only [bennett, List.length_append, copyRC, List.length_map, RCirc.rev, List.length_reverse,
      List.length_cons, List.length_nil]
    omega
  simp only [phaseC, List.length_append, zW, List.length_cons, List.length_nil]
  omega

/--
 **standalone check, polynomial cost** from the package's bounds on the counted compilers: at most
`(|es|_size + |es|) cB Z + (Wd + 1 + n (Wd + 1) + |prog| · 25 (Wd + 1)² + 4) cB Zc` plus
`(2·19·(4 |gs| + 1) + 4)` written gates.
-/
theorem phaseN_cost_le (cm : CostIface) {b Wd n Z : ℕ} (posN : ℕ → ℕ) (es : List WExp)
    (o aN : ℕ) (hn : n + letsSize es < 2 ^ Z) (ht : n + es.length < 2 ^ Z)
    {Cw : ℕ} (hw : (wcircC Wd n (letsProg n es)).cost ≤ Cw) :
    (phaseN cm b Wd n posN es o aN).cost ≤ (letsSize es + es.length) * cB Z + (Cw +
      (2 * (19 * (4 * (wcirc Wd n (letsProg n es)).length + 1)) + 4) *
        (cm.emit b + 8 * cm.arith b)) := by
  rw [phaseN_cost]
  have h1 := letsProgC_cost_le (Z := Z) es hn ht
  have h2 := Nat.mul_le_mul_right (cm.emit b + 8 * cm.arith b)
    (length_phaseC_le' posN (n * Wd) (wcirc Wd n (letsProg n es)) o aN)
  omega

end GenQ

end Elem

end LinearQuerySynthesis
