import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue2
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.Glue2
import LinearQuerySynthesis.RandomSubcubic.SampledCodeBank
import LinearQuerySynthesis.RandomSubcubic.PhysicalBank
import LinearQuerySynthesis.RandomSubcubic.RecursiveGrid
import LinearQuerySynthesis.RandomSubcubic.RecursiveTape

set_option autoImplicit false

/-! Supporting definitions and lemmas (`sampled`, `encCode`, `encCodes`, `tbl`, `codesW`, `codesB`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SampleTwin

open IBC IBC.LP

/-! ## Reference value and encodings -/

/-- **The generic sampled code lists**: level `i < J` has `ms i` qubits and walk length `gs i`;
its codes are those of the seeds of depth `J - (i + 1)` of the tape. -/
def sampled (J K sb : ℕ) (ms gs : ℕ → ℕ) (tape : Pipeline.SeedPrefix) : List (List (Fin K → ZMod 2)) :=
  (List.range J).map fun i => (SampledCodeBank.seedsAt tape (J - (i + 1))).map fun a =>
    GateFields.code (ms i) K (PublicWalk.sample (SampledCodes.alphabet (ms i)) 0 (2 ^ sb) (gs i) a)

/-- A code word on the output: its `K` bits as `0`/`1`, bit `0` first. -/
def encCode {K : ℕ} (w : Fin K → ZMod 2) : List ℤ := (List.finRange K).map fun t => ((w t).val : ℤ)

/-- **The code lists on the output**: per level, the number of its codes, then their bits. -/
def encCodes {K : ℕ} (ls : List (List (Fin K → ZMod 2))) : List ℤ :=
  ls.flatMap fun l => (l.length : ℤ) :: l.flatMap encCode

/-- **The public table** on the heap: per level `i < J`, the qubit count `ms i` and the walk length
`gs i`. -/
def tbl (J : ℕ) (ms gs : ℕ → ℕ) : List ℤ := encL ((List.range J).flatMap fun i => [ms i, gs i])

/-- **Work bound** of the decoder (machine steps; each costs at most `Kc Z`). -/
def codesW (J K sb R : ℕ) (gs : ℕ → ℕ) : ℕ :=
  64 * (sb + 1 + ∑ i ∈ Finset.range J, (R + 1) * (gs i + K + 2))

/-- **Fit width** of the decoder: every value it computes is below `2 ^ codesB` (the seeds and the
code numbers are machine integers of the indexed bit-cost model, charged by their length). -/
def codesB (J sb : ℕ) (ms gs : ℕ → ℕ) : ℕ :=
  sb + 8 + (Finset.range J).sup fun i => (gs i + 1) * (16 * ms i + 16).size

/-! ## The list program -/

section Prog

open TW5

/-- Multiply the top of the heap by `a` and push the product (body of a power loop at depth `d`). -/
def stepP (d : ℕ) (a : Atom) : LProg :=
  .hlen (.bind .sub (av d) (al 1) (.hget (av (d + 1)) (.bind .mul (av (d + 2)) a (.push (av (d + 3))))))

/-- One digit step at depth `44`: from the state `(idx, V)` on top of the heap, push
`(idx / L, V r + x)` with `x` the letter of the digit `idx % L` (`slot`, or `0` if `m < 2`). -/
def digP : LProg :=
  .hlen (.bind .sub (av 44) (al 2) (.hget (av 45) (.bind .sub (av 44) (al 1) (.hget (av 47)
  (.bind .mod (av 46) (av 24) (.bind .div (av 46) (av 24)
  (.bind .div (av 49) (al 11) (.bind .mod (av 49) (al 11) (.bind .lt (av 52) (al 9)
  (.bind .sub (al 1) (av 53) (.bind .mul (av 54) (al 3) (.bind .sub (av 52) (av 55)
  (.bind .mul (av 51) (al 9) (.bind .add (av 57) (av 56) (.bind .mul (av 20) (av 58)
  (.bind .mul (av 48) (av 27) (.bind .add (av 60) (av 59)
  (.seq (.push (av 50)) (.push (av 61))))))))))))))))))))

/-- One bit step at depth `44`: write the low bit of the top of the heap, push the rest. -/
def bitP : LProg :=
  .hlen (.bind .sub (av 44) (al 1) (.hget (av 45) (.bind .mod (av 46) (al 2)
  (.seq (.out (av 47)) (.bind .div (av 46) (al 2) (.push (av 48)))))))

/-- One seed at depth `34` (seed counter at level `33`): read the seed, its residue `idx`, then
`gs i` digit steps and `K` bit steps. -/
def seedP : LProg :=
  .bind .sub (av 4) (al 1) (.bind .sub (av 34) (av 17) (.bind .mul (av 35) (av 3)
  (.bind .add (av 5) (av 36) (.bind .add (av 37) (av 33) (.hget (av 38)
  (.bind .lt (av 39) (av 32) (.bind .mod (av 39) (av 30) (.bind .mul (av 40) (av 41)
  (.seq (.push (av 42)) (.seq (.push (al 0))
  (.seq (.loop (av 15) digP) (.loop (av 1) bitP))))))))))))

/-- A level whose depth is on the tape, at depth `19`: write `R`, then the alphabet size `L`, the
radix `r`, `M = L ^ g`, `Bq = 2^sb / M * M`, and the `R` seeds. -/
def presentP : LProg :=
  .seq (.out (av 3))
  (.bind .lt (av 13) (al 2) (.bind .sub (al 1) (av 19) (.bind .sub (av 13) (al 1)
  (.bind .mul (av 21) (al 11) (.bind .mul (av 20) (av 22) (.bind .add (av 23) (av 19)
  (.bind .mul (av 21) (al 9) (.bind .mul (av 20) (av 25) (.bind .add (av 26) (av 19)
  (.seq (.push (al 1)) (.seq (.loop (av 15) (stepP 29 (av 24)))
  (.hlen (.bind .sub (av 28) (al 1) (.hget (av 29)
  (.bind .div (av 9) (av 30) (.bind .mul (av 31) (av 30)
  (.loop (av 3) seedP)))))))))))))))))

/-- One level at depth `11` (level counter at `10`): read `ms i`, `gs i`, the depth `j`, and write the
level (or `0` if depth `j` is not on the tape). -/
def levelP : LProg :=
  .bind .mul (av 10) (al 2) (.bind .add (av 6) (av 11) (.hget (av 12)
  (.bind .add (av 12) (al 1) (.hget (av 14) (.bind .sub (av 0) (av 10) (.bind .sub (av 16) (al 1)
  (.bind .lt (av 17) (av 4) (.ite (av 18) presentP (.out (al 0))))))))))

/-- **The decoder.** Parameters `[J, K, sb, R, t, aT, aW]`: levels, code width, seed bits, seeds per
depth, tape length, heap addresses of the tape (`encL tape.flatten`) and of the table (`tbl`). -/
def codesP : LProg :=
  .seq (.push (al 1)) (.seq (.loop (av 2) (stepP 8 (al 2)))
  (.hlen (.bind .sub (av 7) (al 1) (.hget (av 8) (.loop (av 0) levelP)))))

end Prog

end SampleTwin

end RandomSubcubic

end LinearQuerySynthesis
