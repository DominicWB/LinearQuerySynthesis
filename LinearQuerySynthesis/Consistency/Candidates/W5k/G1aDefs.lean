import LinearQuerySynthesis.Consistency.Candidates.W3i.TwinDefs
import LinearQuerySynthesis.RandomSubcubic.WiredRowsInput
import LinearQuerySynthesis.RandomSubcubic.GateBank
import LinearQuerySynthesis.Consistency.Candidates.W5m.G1cIface
set_option autoImplicit false

/-!
Shared candidate-row encoding definitions (`RowsTwin`) used by the proof modules in `Candidates/W5k/`
(including `G1aRho4.lean` for `rhoBits_twin`).

**Scope.** One candidate `u` of a screening level contributes the gates
`WiredRowsCandidate.Layout.front = rowG ++ gaussG` of `WiredScreenCandidate.Public.layout`, the full
words `L.full` and the port `L.P` (`Public.feed`). `rowG` is the word circuit
`WiredRowsPort.portList` of the let-program `WiredRowsFinish.complete d b E rs` on the rows
`rs = (GateFields.decode m g u).map (GateRows.row (GateRows.layout m _))` of the code word `u`
(`GateBank.bank`); `gaussG` is `WiredRowsGaussian.gates` on the coarsened corner words.

**Cost model.** A twin is a list program with `IBC.LP.IsTwin`, lowered to the machine by
`GateTwin.twin_machine` at cost `work · Kc Z`.

**Constants.** `WiredRowsFinish.fExpr` contains the
constants `2^b` and `rho b` with `b = mixBits ≥ 4p`, which do not fit a machine word of
`Z ≤ c (n + log (n+p+r+2) + 1)` bits (`MemB Z`). The twins therefore never hold them: the program is
compiled with every constant zeroed (`zeroCst`, `compLets_twin`), and the constant gates of the
result are patched in order (`patch`, `finBit`; `portList_patch`) from the bits of `2^b` and of
`rho b`, the latter computed by a bit-level integer square root (`rhoBits_twin`, work `O(b^2)`).
`patch_twin` and `rhoBits_twin` state the work and fit of the patch step on their own.

**Encodings.** Code words `encBits` (one `0/1` per bit); gate words `encGs` (`encC` of the
gates numbered by `Fin.val`); word tables indexed by `ℕ` (`L.pins`, `Public.source`) `encWords`;
arrays of pin words `HornerTwin.encAP`; ports `HornerTwin.encPort`; straight-line gates
`TwinRC.encGtL`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

/-! ## Definitions -/

/-- **A code word**, one number (`0` or `1`) per bit. -/
def encBits {K : ℕ} (w : Fin K → ZMod 2) : List ℤ := List.ofFn fun t => ((w t).val : ℤ)

/--  **A gate word on `m` wires** (`encC` of the gates numbered by `Fin.val`). -/
def encGs {m : ℕ} (gs : List (EG (Fin m))) : List ℤ := encC (gs.map (EG.map Fin.val))

/-- **The words `f 0, …, f (n - 1)`**, concatenated. -/
def encWords (n : ℕ) (f : ℕ → List ℕ) : List ℤ := encL ((List.range n).flatMap f)

/-- Every constant of an expression replaced by `0`. -/
def zeroCst : WExp → WExp
  | .var t => .var t
  | .cst _ => .cst 0
  | .add a b => .add (zeroCst a) (zeroCst b)
  | .sub a b => .sub (zeroCst a) (zeroCst b)
  | .mul a b => .mul (zeroCst a) (zeroCst b)
  | .sar a c => .sar (zeroCst a) c

/-- **The constant gates patched in order**: the `j`-th constant gate (counted from `j₀`) becomes
`const (f j)`; every other gate is kept. -/
def patch (f : ℕ → ZMod 2) : ℕ → List Gt → List Gt
  | _, [] => []
  | j, .const _ :: gs => .const (f j) :: patch f (j + 1) gs
  | j, g :: gs => g :: patch f j gs

/-- **The bit of constant gate `j` of `WiredRowsFinish.complete`**: the constants are
`2^b, rho b, 2^b, rho b, …`, each written by `W` constant gates, low bit first. -/
def finBit (W b j : ℕ) : ZMod 2 :=
  (((if j / W % 2 = 0 then 2 ^ b else WiredRowsFinish.rho b) / 2 ^ (j % W) % 2 : ℕ) : ZMod 2)

/-- The low `W` bits of `rho b`, one number each. -/
def rhoBits (b W : ℕ) : List ℕ := (List.range W).map fun t => WiredRowsFinish.rho b / 2 ^ t % 2

/-! ### One candidate -/

/-- **The parameters of one candidate**, in this order: `d, m, g, K, s, dim level, b, e, E, w, V,
base, z₀, z₁, w₀` and the addresses of the code word, of the source words and of the row table. -/
def candArgs {Cf : Config} (L : WiredRowsCandidate.Layout Cf) (m g w₀ aU aP aR : ℕ) : List ℤ :=
  [(L.d : ℤ), (m : ℤ), (g : ℤ), ((Cf.K₁ + Cf.K₂ : ℕ) : ℤ), (L.s : ℤ), (dim Cf L.level : ℤ),
    (L.b : ℤ), (L.e : ℤ), (L.E : ℤ), (L.w : ℤ), (L.V : ℤ), (L.base : ℤ), (L.z₀ : ℤ), (L.z₁ : ℤ),
    (w₀ : ℤ), (aU : ℤ), (aP : ℤ), (aR : ℤ)]

/-- **The heap of one candidate**: its code word, its `cells d d` source words and the table of its
row map `WiredRowsPort.row`. -/
def CandHeap {Cf : Config} (L : WiredRowsCandidate.Layout Cf) (src : ℕ → List ℕ) (aU aP aR : ℕ)
    (mm : Mem) : Prop :=
  HeapAt mm aU (encBits L.code) ∧ HeapAt mm aP (encWords (WiredRows.cells L.d L.d) src) ∧
    HeapAt mm aR (encL (List.ofFn fun x : Fin L.s => ((WiredRowsPort.row L.bank L.level x : Fin L.d) : ℕ)))

/-- **What the twins of one candidate assume**: the rows are the decoded gate word of the code
(`GateBank.bank`), and the input words are the source words resized to the working width
(`WiredScreenCandidate.Public.layout`), all source words of width `w₀`. -/
structure CandOK {Cf : Config} (L : WiredRowsCandidate.Layout Cf) (m g w₀ : ℕ) (src : ℕ → List ℕ) :
    Prop where
  pow : 2 ^ m ≤ L.d
  rows : L.rs = (GateFields.decode m g L.code).map (GateRows.row (GateRows.layout m pow))
  pins : ∀ j < WiredRows.cells L.d L.d, L.pins j = WiredScreen.resize (src j) L.W
  width : ∀ j < WiredRows.cells L.d L.d, (src j).length = w₀

/-- The work measure of one candidate. -/
def candWork {Cf : Config} (L : WiredRowsCandidate.Layout Cf) (g : ℕ) : ℕ :=
  (g + 1) * (Cf.K₁ + Cf.K₂ + L.d * L.d + L.s * L.s + 1) * (L.W + L.V + 1) ^ 3

/-- The numbers of one candidate a fit width must cover beyond its work measure. -/
def candNums {Cf : Config} (L : WiredRowsCandidate.Layout Cf) (w₀ : ℕ) : ℕ :=
  L.base + L.z₀ + L.z₁ + L.E + L.e + dim Cf L.level + w₀

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
