import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.BSubDefs

set_option autoImplicit false

/-!
**The reader.** `G.c₁ = connector G.D G.aw G.Q (2^G.bB) G.K₁ G.K₂ G.base₂ G.zp G.op G.op G.zp G.Tp
G.Lp G.F G.Ap` (`ColumnWords.Plan`, `ColWords.lean`), `G.c₂` the same at `G.base₃` with the two
flags swapped. A connector (`RecordTerminalPort.connector`) is the block

`natG W Q ++ (Idx.G ++ ([.and q₁ enable] ++ (layer ++ (write …).code)))`

with `W = RecordTerminalPayload.width a`: the bits of `Q` (`natG`); the index circuit
`RecordTerminalIndex.gates d a Q` linked at `base + W` to the resized words of `T`, `N`, `F 0 … F d`
(`RecordTerminalRead.Idx.G`); the enable gate; `d + 1` payload modules `RecordTerminalPayload.code a Q B`
linked to the fields `RecordTerminalPort.data` (`RecordTerminalBatch.layer`); the two selection trees
and the final selection (`RecordTerminalMux.write` with the rows `RecordTerminalWriter.row`).

**Widths.** Every twin is uniform in all sizes. Its fit width is `(cap).size + c` where `cap` bounds the
wire numbers it computes and the data words `Q`, `B` (and `b0`, the connector base the payload fields
read through `List.range' b0 W`). The payload constants `2^a B`, `⌈2^{5a}/B⌉`, `2^a`, `2^a (Q+1)`,
`⌈2^{5a}/(Q+1)⌉` are `O(a)` bits wide: they are never held in a word. Compile the constant-zeroed
program and patch its constant gates (`wcirc_patch_pf`, `patchL_twin_pf`; `wout_zeroCst_pf` for the
register word) from bits computed bit-serially (`shB`, `kB`, `bqP`: halving, the long division
of `5a` ones by `m` and a carry pass; every intermediate value at most `2m + 2`).

**Work.** The connector's work is `c (d + 1) (a + K₁ + K₂ + d.size + 1)^j`: linear in the label count
`d` (one payload module per label, selection trees with `2^(clog 2 (d+1)) ≤ 2d + 1` rows), polynomial
in the reader width `a` and the label widths; the stages bound `(d.size + 1)^j` by `2 j^j (d + 1)`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

open IBC IBC.LP SLC TwinRC

/-! ## Definitions -/

/-- The floor table `F 0, …, F d` (each word of width `wF`), as `ColumnWords.Plan`'s `encF`. -/
def encFT (d : ℕ) (F : ℕ → List ℕ) : List ℤ := encL ((List.range (d + 1)).flatMap F)

/-- The phase table `A 0, …, A (d-1)` (each word of width `wA`), as `ColumnWords.Plan`'s `encA`. -/
def encAT (d : ℕ) (A : ℕ → List ℕ) : List ℤ := encL ((List.range d).flatMap A)

/-- **The heap of the tables**: the floor table at `aF`, the phase table at `aA`, the word widths. -/
def TabHeap (d : ℕ) (F A : ℕ → List ℕ) (aF wF aA wA : ℕ) (m : Mem) : Prop :=
  HeapAt m aF (encFT d F) ∧ HeapAt m aA (encAT d A) ∧ (∀ t ≤ d, (F t).length = wF) ∧
    ∀ t < d, (A t).length = wA

/-- The parameters of the payload layer. -/
def layArgs (a d Q B z b b0 aF wF aA wA : ℕ) : List ℤ :=
  [(a : ℤ), (d : ℤ), (Q : ℤ), (B : ℤ), (z : ℤ), (b : ℤ), (b0 : ℤ), (aF : ℤ), (wF : ℤ), (aA : ℤ), (wA : ℤ)]

/-- The parameters of the selection (`I`, `J` on the heap at `aI`, `aJ`). -/
def muxArgs (a d Q B K₁ K₂ b z o top f g aI lI aJ lJ : ℕ) : List ℤ :=
  [(a : ℤ), (d : ℤ), (Q : ℤ), (B : ℤ), (K₁ : ℤ), (K₂ : ℤ), (b : ℤ), (z : ℤ), (o : ℤ), (top : ℤ),
    (f : ℤ), (g : ℤ), (aI : ℤ), (lI : ℤ), (aJ : ℤ), (lJ : ℤ)]

/-- The work of the selection: rows `2^|I| + 2^|J|`, labels `d + 1`. -/
def muxWork (a d K₁ K₂ lI lJ c j : ℕ) : ℕ :=
  c * (d + 2 ^ lI + 2 ^ lJ + 1) * (a + K₁ + K₂ + lI + lJ + 1) ^ j

/-- The selection of a terminal reader: both trees and the final selection. -/
def muxC (a d Q B K₁ K₂ b z o top f g : ℕ) (I J : List ℕ) : WiredChain.Circuit :=
  RecordTerminalMux.write top (K₁ + K₂) z f g I J (RecordTerminalWriter.row true a d Q B K₁ K₂ b z o)
    (RecordTerminalWriter.row false a d Q B K₁ K₂ b z o)

/-- The parameters of a connector (`T`, `N` on the heap at `aT`, `aN` with their lengths). -/
def connArgs (d a Q B K₁ K₂ base z o q₁ q₂ aT lT aN lN aF wF aA wA : ℕ) : List ℤ :=
  [(d : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), (K₁ : ℤ), (K₂ : ℤ), (base : ℤ), (z : ℤ), (o : ℤ), (q₁ : ℤ),
    (q₂ : ℤ), (aT : ℤ), (lT : ℤ), (aN : ℤ), (lN : ℤ), (aF : ℤ), (wF : ℤ), (aA : ℤ), (wA : ℤ)]

/-- The work of a connector. -/
def connWork (d a K₁ K₂ c j : ℕ) : ℕ := c * (d + 1) * (a + K₁ + K₂ + d.size + 1) ^ j

/-! Constant-patched payload module (`RecordTerminalPayload`) is assembled via `W5au/TopB3.lean`. -/

/-! Index circuit (`RecordTerminalIndex`) is assembled via `W5au/TopB3.lean`. -/

/-! Payload layer (`RecordTerminalBatch.layer`) is assembled via `W5au/TopB3.lean`. -/

/-! Selection trees (`RecordTerminalMux.write` / `RecordTerminalWriter`) are assembled via `W5au/TopB3.lean`. -/

/-! Terminal-reader connectors (`RecordTerminalPort.connector`: `c1_twin_of`, `c1out_twin_of`, `c2_twin_of`, `c2out_twin_of`) are proved in `W5au/TopB3.lean`. -/

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
