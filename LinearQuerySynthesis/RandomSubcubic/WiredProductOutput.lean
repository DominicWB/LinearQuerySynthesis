import LinearQuerySynthesis.RandomSubcubic.WiredProductTables

/-! Output wire IDs and actual product list in a single compiler pass. The
two cached arrays give constant many indexed reads per selected matrix cell. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredProductOutput
open SLC Exec Gen WiredProductTables WiredProduct Bilinear BilinearEmit BooleanLower ExactProduct IndexCost

def compiler {k r : ℕ} (q : Scheme k r) (hk : 0<k) (hr : 0<r)
    (C h w s Z : ℕ) : Cnt Result := do
  let L ← ProductSetup.build k r h
  let p ← ProductSetup.parameters q.den (guard k r C) h w s L.cells L.out
  let pre ← prefixC hk hr (asCoefs q) L.levels p.base 0 L.cells L.count
  let post ← ProductEmitter.tailC p.d p.den p.first L.cells
  lower Z p.W p.base (pre++post)

theorem compiler_spec {k r : ℕ} (q : Scheme k r) (hk : 0<k) (hr : 0<r)
    (C h w s Z : ℕ) :
    let n := regs k h
    let W := localWidth q h C w s
    let es := program q h n w C s (contiguous k h 0) (contiguous k h (cells k h))
    let R := compiler q hk hr C h w s Z
    R.val.code = (ProductSetup.compiler q hk hr C h w s).val ∧
    (∀ i j, let m := n+count k r h+xy k h i j
            view R.val.wires (inWords W) (view R.val.ids id m) = localOutputs q h C w s i j) ∧
    R.cost = (ProductSetup.compiler q hk hr C h w s).cost +
      ((rangeC 0 n).cost+(2*(letsSize es+es.length)*cB Z+letsSize es*(5*cB Z))) := by
  dsimp only
  let n := regs k h
  let W := localWidth q h C w s
  let es := program q h n w C s (contiguous k h 0) (contiguous k h (cells k h))
  obtain ⟨code,ids,cost⟩ := lower_spec Z W n es
  have e : (prefixC hk hr (asCoefs q) (table k r h) n 0 (cells k h) (count k r h)).val ++
      (ProductEmitter.tailC (divideBits q C w s h) (denominator q h) (outBase k r h n) (cells k h)).val = es := by
    rw [ProductEmitter.tail_val,show (prefixC hk hr (asCoefs q) (table k r h) n 0
      (cells k h) (count k r h)).val = _ from rootPrefix_val q hk hr h]
    rfl
  simp only [compiler, ProductSetup.compiler,ProductEmitter.assemble,val_bind,cost_bind,
    ProductSetup.build_value,ProductSetup.std,ProductSetup.parameters_val,ProductSetup.pstd]
  rw [e]
  refine ⟨code.trans (PhysicalEmission.emit_val ..).symm,fun i j => ids _,?_⟩
  rw [cost]; dsimp only [es,n,W,localWidth,regs]; omega

/-- The register numbers are determined by the output coordinates, not handed
to the caller as a table. The local cycle and row/column layout supply xy in
row-major order; rank formulas use the identical convention.
Scope note on `readC`/`read_cost`: see the docstring on `read_cost` below and
`SubcubicFile.G6.wiredProductOutput_read_hits` (`Consistency/SubcubicWriter/W5w/G6Final.lean:166-180`). -/
def readC (Z W first rowSize row col : ℕ) (R : Result) : Cnt (List ℕ) := do
  let v ← mulN rowSize row
  let j ← addN v col
  let m ← addN first j
  let z : ℕ ← ⟨view R.ids id m,cB Z⟩
  (⟨view R.wires (inWords W) z,cB Z⟩ : Cnt (List ℕ))

theorem read_value (Z W first rowSize row col : ℕ) (R : Result) :
    (readC Z W first rowSize row col R).val =
      view R.wires (inWords W) (view R.ids id (first+(rowSize*row+col))) := rfl

/-- **Accounting cost of `readC` (`≤ 5 * cB Z`)**: on arbitrary `R` or out-of-range coordinates
(e.g., empty arrays at `Z = 1`, or `first = R.ids.size, rowSize = 1, row = col = 0`), this bounds only the
`Exec.Cnt` annotation and does not charge fallback construction of `inWords W`. For compiler-produced tables
`WiredProductOutput.compiler` at canonical digit-derived coordinates `(BilinearEmit.idx k h i, BilinearEmit.idx k h j)`
with `first = n + BilinearEmit.count k r h` and `rowSize = k^h`, `SubcubicFile.G6.wiredProductOutput_read_hits`
(`Consistency/SubcubicWriter/W5w/G6Final.lean:166-180`) proves both lookups hit (`some`) so neither fallback is
reached, and proves `< 2^Z` fits under `n + letsSize es < 2^Z` and `n + BilinearEmit.count k r h + k^h * k^h < 2^Z`. -/
theorem read_cost (Z W first rowSize row col : ℕ) (R : Result)
    (fit : max (max rowSize row) (max first (rowSize*row+col)) < 2^Z) :
    (readC Z W first rowSize row col R).cost ≤ 5*cB Z := by
  have h1 : cN rowSize row ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h2 : cN (rowSize*row) col ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 : cN first (rowSize*row+col) ≤ cB Z := cN_le_cB (by omega) (by omega)
  change cN rowSize row + (cN (rowSize*row) col + (cN first (rowSize*row+col) + (cB Z+cB Z))) ≤ _
  omega

/-- Access the actual cached port list as seen by the signed-product theorem;
the public row and column are ordinary integer indices. -/
theorem entry {k r : ℕ} (q : Scheme k r) (hk : 0<k) (hr : 0<r)
    (C h w s Z : ℕ) (i j : Digits k h) :
    let n := regs k h
    let W := localWidth q h C w s
    let R := compiler q hk hr C h w s Z
    (readC Z W (n+count k r h) (k^h) (idx k h i) (idx k h j) R.val).val =
      localOutputs q h C w s i j := by
  dsimp only
  rw [read_value,Nat.mul_comm (k^h) (idx k h i)]
  exact (compiler_spec q hk hr C h w s Z).2.1 i j

end LinearQuerySynthesis.RandomSubcubic.WiredProductOutput
