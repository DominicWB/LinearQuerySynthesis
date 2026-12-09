import LinearQuerySynthesis.Consistency.UniformQGen.TW18.Lets
import LinearQuerySynthesis.Consistency.GenA2U5a
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Iface

set_option autoImplicit false

/-!
The value of row T-pref is `encC (prefN r L ab (fun q => o + num q))` at `r = rCh n p`,
`L = Prm.L n p`, `ab = abE r (estar L)`: for each reference qubit `j < estar L`, the gadget
`PrefGen.oneQ r (ab j).1 (ab j).2 = [H] ++ setRC↓ ++ roundW ++ setRC↓` on the wires
`ρ_j = (o + num ·) ∘ ιJQ r L j`. With `gW = 9 e_* + 1` and `base = o + gW`:
`ρ_j (inl i) = base + i` (`i < 2r + 4`), `ρ_j (inl (iT r)) = o + j`, `ρ_j (inr k) = base + 2r + 4 + k`.

Programs (parameters in brackets, levels in comments):

* `bitsP` `[w0, v, c]`: for `i < c`, `xW (w0 + i)` when bit `i` of `v ≥ 0` is set (halving state on
  the heap top);
* `setP` `[base, A, B, r]`: `setRC r A B` lowered, on the wires `base + i`;
* `rngP` `[s, c]`: the numbers `s, …, s + c - 1`; `tabP` `[base, oj, r]`: the tables `tblC ++ tblG`
  of the round;
* `oneP` `[o, a, r, E, j]`: one reference qubit (reads `ab j` at `a + 2j`, `a + 2j + 1`);
* `prefP TP` `[n, p, o, a]`: the scalar vector `prmV n p` (program `TP`) to the heap, `r`, `e_*` read
  from it, then `oneP` for `j < e_*`.
-/

namespace LinearQuerySynthesis

namespace TW18

open IBC IBC.LP TwinRC Elem Elem.GenQ
open Refined Refined.RS Refined.RS.GenA2

/-! ### Programs -/

/-- One bit at index `i` (level `3`; parameters `[w0, v, c]`): reads the heap top `x`, writes
`xW (w0 + i)` if `x` is odd, pushes `x / 2`. -/
def bitsB : LProg :=
  .hlen <| .bind .sub (V 4) (L 1) <| .hget (V 5) <| .bind .mod (V 6) (L 2) <|
    .bind .add (V 0) (V 3) <| .bind .div (V 6) (L 2) <|
    .seq (.ite (V 7) (emit (tXW (V 8))) .skip) (.push (V 9))

/-- **The bits of `v`** (`[w0, v, c]`): `xW (w0 + i)` for each set bit `i < c`. -/
def bitsP : LProg := .seq (.push (V 1)) (.loop (V 2) bitsB)

/-- The binders of `setP` (`[base, A, B, r]`). Levels: `4` `[A < 0]`, `7` `|A|`, `8` `[B < 0]`,
`11` `|B|`, `12` `r + 1`, `13` `base + r + 1`, `15` `base + 2r + 2`, `16` `base + 2r + 3`. -/
def setL : List Stp :=
  [(.lt, V 1, L 0), (.mul, V 4, L 2), (.sub, L 1, V 5), (.mul, V 1, V 6),
    (.lt, V 2, L 0), (.mul, V 8, L 2), (.sub, L 1, V 9), (.mul, V 2, V 10),
    (.add, V 3, L 1), (.add, V 0, V 12), (.add, V 12, V 12), (.add, V 0, V 14), (.add, V 15, L 1)]

/-- The body of `setP` (level `17`). -/
def setS : LProg :=
  .seq (bitsP.call 3 17 [V 0, V 7, V 12]) <| .seq (bitsP.call 3 17 [V 13, V 11, V 12]) <|
    .seq (.ite (V 4) (emit (tXW (V 15))) .skip) (.ite (V 8) (emit (tXW (V 16))) .skip)

/-- **`setRC r A B`, lowered** (`[base, A, B, r]`), on the wires `base + i`. -/
def setP : LProg := letsP setL setS

/-- One number of `rngP` (level `2`). -/
def rngB : LProg := .bind .add (V 0) (V 2) (.out (V 3))

/-- **A range of numbers** (`[s, c]`): `s, s + 1, …, s + c - 1`. -/
def rngP : LProg := .loop (V 1) rngB

/-- The binders of `tabP` (`[base, oj, r]`): `3` `2r`, `4` `2r + 4`, `5` `base + 2r + 4`, `6` `10 r`,
`7` `10 r + 13`. -/
def tabL : List Stp :=
  [(.add, V 2, V 2), (.add, V 3, L 4), (.add, V 0, V 4), (.mul, V 2, L 10), (.add, V 6, L 13)]

/-- The body of `tabP` (level `8`). -/
def tabS : LProg := .seq (rngP.call 2 8 [V 0, V 4]) (.seq (.out (V 1)) (rngP.call 2 8 [V 5, V 7]))

/-- **The tables of the round** (`[base, oj, r]`): `base + i` (`i < 2r + 4`), `oj`, then
`base + 2r + 4 + k` (`k < 10 r + 13`). -/
def tabP : LProg := letsP tabL tabS

/-- The binders of the round (level `17`; `16` the table address): `17` `2r`, `18` `2r + 5`,
`19` `aG = aC + 2r + 5`. -/
def rndL : List Stp := [(.mul, V 2, L 2), (.add, V 17, L 5), (.add, V 16, V 18)]

/-- The round after the tables. -/
def rndB : LProg := letsP rndL (roundWP.call 4 20 [V 2, L 1, V 16, V 19])

/-- The binders of `oneP` (`[o, a, r, E, j]`): `5` `9E`, `6` `gW = 9E + 1`, `7` `base = o + gW`,
`8` `o + j`, `9` `2j`, `10` `a + 2j`, `11` `a + 2j + 1`. -/
def oneL : List Stp :=
  [(.mul, V 3, L 9), (.add, V 5, L 1), (.add, V 0, V 6), (.add, V 0, V 4), (.mul, V 4, L 2),
    (.add, V 1, V 9), (.add, V 10, L 1)]

/-- The gadget after the reads (level `14`; `12` `A`, `13` `B`). -/
def oneS : LProg :=
  .seq (emit (tH (V 8))) <| .seq (setP.call 4 14 [V 7, V 12, V 13, V 2]) <|
    .seq (matP 14 (shiftP (tabP.call 3 14 [V 7, V 8, V 2]) 14 1) rndB) (setP.call 4 14 [V 7, V 12, V 13, V 2])

/-- **One reference qubit** (`[o, a, r, E, j]`). -/
def oneP : LProg := letsP oneL (.hget (V 10) (.hget (V 11) oneS))

/-- The binders after `prmV` (level `7`; `6` its address): `7` `A + 6`, `8` `A + 10`. -/
def prefL : List Stp := [(.add, V 6, L 6), (.add, V 6, L 10)]

/-- The loop after the parameters: `r` at `9`, `e_*` at `10`, `j` at `11`. -/
def prefB : LProg :=
  letsP prefL (.hget (V 7) (.hget (V 8) (.loop (V 10) (oneP.call 5 12 [V 2, V 3, V 9, V 10, V 11]))))

/-- **The twin of row T-pref** (`[n, p, o, a]`), from a program `TP` writing `prmV n p`. -/
def prefP (TP : LProg) : LProg := matP 4 (shiftP (TP.call 2 4 [V 0, V 1]) 4 1) prefB

/-! ### Values -/

/-- The wires of reference qubit `j`: `ρ_j = (o + num ·) ∘ ιJQ r L j`. -/
def rhoJ (r L o : ℕ) (j : Fin (estar L)) : CoefG.Wg (RefP.Xq r) r → ℕ :=
  fun w => o + num (ιJQ r L j w)

/-- **The output of one reference qubit** (empty past `e_*`). -/
def oneOut (r L : ℕ) (ab : Fin (estar L) → ℤ × ℤ) (o j : ℕ) : List ℤ :=
  if hj : j < estar L then
    encC (ECirc.map (rhoJ r L o ⟨j, hj⟩) (PrefGen.oneQ r (ab ⟨j, hj⟩).1 (ab ⟨j, hj⟩).2))
  else []

/-- The output of `bitsP`. -/
def bitsOut (w0 v c : ℕ) : List ℤ :=
  (List.range c).flatMap fun i => if v / 2 ^ i % 2 = 1 then encC (xW (w0 + i)) else []

/-- The output of `setP`. -/
def setOut (base : ℕ) (A B : ℤ) (r : ℕ) : List ℤ :=
  bitsOut base A.natAbs (r + 1) ++ bitsOut (base + r + 1) B.natAbs (r + 1) ++
    (if A < 0 then encC (xW (base + 2 * r + 2)) else []) ++
    (if B < 0 then encC (xW (base + 2 * r + 3)) else [])

/-- The output of `rngP`. -/
def rngOut (s c : ℕ) : List ℤ := (List.range c).map fun i => ((s + i : ℕ) : ℤ)

/-- The output of `tabP`. -/
def tabOut (base oj r : ℕ) : List ℤ := rngOut base (2 * r + 4) ++ [(oj : ℤ)] ++ rngOut (base + 2 * r + 4) (10 * r + 13)

end TW18

end LinearQuerySynthesis
