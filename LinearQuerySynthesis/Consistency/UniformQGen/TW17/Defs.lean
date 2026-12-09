import LinearQuerySynthesis.Consistency.UniformQGen.W3h.Iface
import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.D

set_option autoImplicit false

/-!
The value of row T-core5 (`encC (ECirc.map num (c5E n p i))`) written on wire numbers, in the
shape the twin writes it:

* `fN E O`: the numbering of the wires `Xg ℕ E` of the transforms (data wires keep their number,
  workspace wire `j` is `O + j`);
* `blkN E O w m`: one Hadamard step of the phase-gradient transform on the wire `w` with `m` later
  wires (the controlled adder `addRC`, a permutation circuit, lowered, then `H w`);
* `swN w r`: one cyclic shift of the bit reversal (`r` exchanges, three CNOTs each);
* `wsN E O s len`: the transform `qftWS` of the register `s, …, s + len - 1`;
* `coreN E O o nR L es`: the product transform of the grid registers (`gridListsN L nR o`, the
  register sizes `es = eusL L`), last register first.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW17

open Elem Elem.GenQ SLC

/-- **The numbering of the wires of the transforms**: data wire `x ↦ x`, workspace wire `j ↦ O + j`. -/
def fN (E O : ℕ) : GradG.Xg ℕ E → ℕ := Sum.elim id fun j => O + (j : ℕ)

/-- The top `m + 1` reference wires, numbered. -/
def inWN (E O m : ℕ) : Fin (m + 1) ↪ ℕ :=
  ⟨fun j => O + (E - (m + 1)) + (j : ℕ), by
    intro a b h
    exact Fin.ext (by simpa using h)⟩

/-- The copy wires, numbered. -/
def outWN (E O m : ℕ) : Fin (m + 1) ↪ ℕ :=
  ⟨fun j => O + E + (j : ℕ), by
    intro a b h
    exact Fin.ext (by simpa using h)⟩

/-- The positions of the forward adder, numbered. -/
def posFN (E O w m : ℕ) (n : ℕ) : ℕ := fN E O (GradG.posF E w (List.range' (w + 1) m) n)

/-- The positions of the inverse adder, numbered. -/
def posIN (E O w m : ℕ) (n : ℕ) : ℕ := fN E O (GradG.posI E w (List.range' (w + 1) m) n)

/-- The output wires of the forward adder. -/
def oFN (m : ℕ) (j : Fin (m + 1)) : ℕ := (GradG.fwdOut m).getD j 0

/-- The output wires of the inverse adder. -/
def oIN (m : ℕ) (j : Fin (m + 1)) : ℕ := (GradG.invOut m).getD j 0

/-- **The controlled modular adder on numbered wires** (`addRC` at `m + 1 ≤ E`). -/
def permN (E O w m : ℕ) : RCirc ℕ :=
  permRC (inWN E O m) (outWN E O m) (posFN E O w m) (2 * m + 2) (GradG.fwdG m) (oFN m)
    (posIN E O w m) (2 * m + 2) (GradG.invG m) (oIN m)

/-- **One Hadamard step** of the transform: the adder (when it fits the reference), then `H w`. -/
def blkN (E O w m : ℕ) : ECirc ℕ :=
  (if m + 1 ≤ E then RCirc.lower (permN E O w m) else []) ++ [EG.H w]

/-- **One cyclic shift** of the bit reversal: the exchanges of `w + t` and `w + t + 1`, `t < r`. -/
def swN (w r : ℕ) : ECirc ℕ :=
  (List.range r).flatMap fun t =>
    [EG.CNOT (w + t) (w + t + 1), EG.CNOT (w + t + 1) (w + t), EG.CNOT (w + t) (w + t + 1)]

/-- **The transform of the register `s, …, s + len - 1`** (`qftWS`), numbered. -/
def wsN (E O s len : ℕ) : ECirc ℕ :=
  ((List.range len).flatMap fun i => blkN E O (s + (len - 1 - i)) i) ++
    ((List.range len).flatMap fun i => swN (s + (len - 1 - i)) i)

/-- The first wire of the register `h` of block `u` of the grid. -/
def startN (E o nR : ℕ) (es : List ℕ) (u h : ℕ) : ℕ :=
  o + E + ((List.range u).map fun v => nR * es.getD v 0).sum + es.getD u 0 * h

/-- **The product transform of the grid registers**, last register first. -/
def coreN (E O o nR L : ℕ) (es : List ℕ) : ECirc ℕ :=
  ((List.range L).flatMap fun i => (List.range nR).flatMap fun j =>
      wsN E O (startN E o nR es (L - 1 - i) (nR - 1 - j)) (es.getD (L - 1 - i) 0)) ++
    wsN E O o E

end TW17

end GenA2

end RS

end Refined

end LinearQuerySynthesis
