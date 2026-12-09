import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.G1dSub
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5g.Adjoint

set_option autoImplicit false

/-!
**Shape.** One list program per statement (`∃ T c j, ∀ …, IsTwin …`), uniform in every size. A stage
twin takes the 33 numbers `planArgs` (shape, array dimension, numeric plan fields, `G.Q.size`, the word
widths `wa`, `wz` of the two arrays, heap addresses and lengths) and reads from the heap (`PlanHeap`)
the array `encAP G.a` (every word of width `wa`), the phase array `encAP G.z` (width `wz`), the pins
`G.reg`, `G.T`, `G.lb`, and the route tables `G.R.rr`, `G.R.dr`, `G.R.cr`. Work
`planWork = c (P.s + P.k + 1)^2 (planSmall + 1)^j`: quadratic in the shape, polynomial in the small
fields; it does not grow with the array dimension `d`, the plan base, `G.Q` itself or the lengths of
`G.reg`, `G.T`, `G.lb` (a resize reads at most its target width and the top wire). Fit width
`planFit = (G.base + planWork).size + c (planSmall + 1)`: a stage holds wire numbers up to
`G.base + planWork`, data words of `O(planSmall)` bits (for example `2^e`, `2^bB`, `G.Q`), and nothing
wider.

**Hints.**
* Every stage is a composition of `SLC.comp` of let-programs at a first free wire (`compLets_twin`, `compLetsOut_twin`, inputs as `srcTab` on the heap), primitive circuits linked at a
 wire (`RecordTerminalJobs.Op.jobs`: `wcircLets_twin`, `link_twin`), selection trees (`table_twin`), and wire aliases (`WiredScreen.resize`, `ComplexFeedbackInput.aligned`,
 `Seed.gather`, `RecordColumnMass.select`, `WiredProduct.port`).
* Later positions (`G.base₁`, `G.base₂`, `G.base₃`) are found by `count` over the earlier stages'
 twins (`posP` pattern: count, divide by 3, add).
* Payload constants: the payload program `RecordTerminalPayload.payload` holds the constants `2^a`, `2^a m` and
 `⌈2^{5a}/m⌉` at `a = G.aw`, which is quadratic in the small fields: they do NOT fit `planFit`.
 Compile with zeroed constants and patch the constant gates (`wcirc_patch_pf`, `patchL_twin_pf`;
 `comp_patch`), the bits by a loop (long division of `2^{5a}` by `m`).
* The register words of a compiled program have the program's width (`GateTwin.comp_len` in
 `TerminalRows/W5j/G0Out.lean:54-55`, retaining `∀ i, (R i).length = W` on every input register,
 and `GateTwin.wout_len` at `:64-65`, discharging that premise for `inWords`).
* `G.Q.size` is a parameter (no loop over `G.Q` is cheap); `size_twin` computes other sizes from a bound.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

open IBC IBC.LP SLC TwinRC HornerTwin RecordColumn RecordColumn.Arrays ColumnWords

/-! ## Definitions -/

section Defs

variable {P : RecordColumn.Shape} {d : ℕ}

/-- A route table: the targets of `f` in order. -/
def encRoute {m : ℕ} (f : Fin m → Fin d) : List ℤ := encL (List.ofFn fun j => (f j : ℕ))

/-- **The 33 parameters of a plan stage**: the shape `P.s, P.k, P.E, P.b`, the array dimension `d`, the
numeric fields of the plan with `G.Q.size` after `G.Q`, the word widths `wa` (of `G.a`) and `wz` (of
`G.z`), then the heap addresses of the input pins (each list followed by its length) and of the three
route tables. -/
def planArgs (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ) : List ℤ :=
  [(P.s : ℤ), (P.k : ℤ), (P.E : ℤ), (P.b : ℤ), (d : ℤ), (G.n : ℤ), (G.L : ℤ), (G.Q : ℤ),
    (G.Q.size : ℤ), (G.ea : ℤ), (G.ez : ℤ), (G.va : ℤ), (G.vz : ℤ), (G.prec : ℤ), (G.bB : ℤ),
    (G.K₁ : ℤ), (G.K₂ : ℤ), (G.base : ℤ), (G.zp : ℤ), (G.op : ℤ), (wa : ℤ), (wz : ℤ),
    (aA : ℤ), (aZ : ℤ), (aR : ℤ), (G.reg.length : ℤ), (aT : ℤ), (G.T.length : ℤ), (aL : ℤ),
    (G.lb.length : ℤ), (aRR : ℤ), (aDR : ℤ), (aCR : ℤ)]

/-- **The heap of a plan stage**: the array `G.a` (words of width `wa`), the phase array `G.z` (words of
width `wz`), the pins `G.reg`, `G.T`, `G.lb`, and the route tables. -/
def PlanHeap (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ) (m : Mem) : Prop :=
  HeapAt m aA (encAP G.a) ∧ HeapAt m aZ (encAP G.z) ∧ HeapAt m aR (encL G.reg) ∧
    HeapAt m aT (encL G.T) ∧ HeapAt m aL (encL G.lb) ∧ HeapAt m aRR (encRoute G.R.rr) ∧
    HeapAt m aDR (encRoute G.R.dr) ∧ HeapAt m aCR (encRoute G.R.cr) ∧
    (∀ i j k, (G.a i j k).length = wa) ∧ (∀ i j k, (G.z i j k).length = wz)

/-- The small fields of a plan stage. -/
def planSmall (G : Plan P d) (wa wz : ℕ) : ℕ :=
  P.E + P.b + G.n + G.L + G.Q.size + G.ea + G.ez + G.va + G.vz + G.prec + G.bB + G.K₁ + G.K₂ + wa + wz

/-- The work of a plan stage. -/
def planWork (G : Plan P d) (wa wz c j : ℕ) : ℕ :=
  c * (P.s + P.k + 1) ^ 2 * (planSmall G wa wz + 1) ^ j

/-- The fit width of a plan stage. -/
def planFit (G : Plan P d) (wa wz c j : ℕ) : ℕ :=
  (G.base + planWork G wa wz c j).size + c * (planSmall G wa wz + 1)

/-- The seed-port table: `G.r j c q` for `j < G.L`, `c < P.k`, `q < 2`, in this order. -/
def encR (G : Plan P d) : List ℤ :=
  encL ((List.range G.L).flatMap fun j => (List.finRange P.k).flatMap fun c =>
    (List.range 2).flatMap fun q => G.r j c q)

/-- The floor-port table: `G.F t` for `t ≤ G.D`. -/
def encF (G : Plan P d) : List ℤ := encL ((List.range (G.D + 1)).flatMap G.F)

/-- The phase-residue table: `G.Ap t` for `t < G.D`. -/
def encA (G : Plan P d) : List ℤ := encL ((List.range G.D).flatMap G.Ap)

end Defs






end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
