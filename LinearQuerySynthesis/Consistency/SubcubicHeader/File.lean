import LinearQuerySynthesis.RandomSubcubic.RecordCostOracle

/-!
# The self-describing oracle file: header, evaluator and writer

The format, the header evaluator `evaluateH` (inputs: the file and the address only) and the
counted header writer of `LinearQuerySynthesis.Consistency.SubcubicHeader`, with their value and
`Exec.Cnt` cost theorems; the Theorem J.1 endpoints are in that module.
Appendix J.3, “Full cost and coherent execution”.
-/

namespace LinearQuerySynthesis.RandomSubcubic.SubcubicHeader

open SLC Exec Gen ProductSerial WiredEvaluation

/-! ### The header and the file -/

/-- **The file header** for operand-index width `v` and gate count `G`: `v` one-bits, one zero
bit, then the `v` little-endian bits of `G` that `ProductSerial.bitsC v G` writes. It is
self-delimiting: the unary part gives `v`, and `v` gives the length of the binary part. The binary
part holds `G` modulo `2 ^ v`, so `G` is recovered exactly when `G < 2 ^ v` (`readC_bits`), which
`lt_two_pow_width` proves for `v = EvaluateBit.width k G`. A list of bits; no cost is attached here
(the counted writer is `headerC`). -/
def header (v G : ℕ) : List Bool :=
  List.replicate v true ++ false :: (bitsC v G []).val

/-- **The self-describing file**: `header v gs.length` followed by exactly the gate bitstream
`(ProductSerial.emit v gs).val` (the bits of `RecordDispatchStage.encoded`, `PublishedBit.file` and
`RecordCostOracle.write`). The gate count is recovered exactly when `gs.length < 2 ^ v`, as for
`header`. A list of bits; no cost is attached here. -/
def fileH (v : ℕ) (gs : List Gt) : List Bool :=
  header v gs.length ++ (emit v gs).val

/-! ### Reading the header -/

/-- **Counted unary reader**: the number of leading one-bits and the list after the first zero
bit. As in `WiredEvaluation.readC`, each bit read is charged `2` and reaching the end of the list is
charged `1`; each one-bit is also charged the counted increment `addN` of the counter (`cN`). -/
def readU : List Bool → Cnt (ℕ × List Bool)
  | [] => ⟨(0, []), 1⟩
  | false :: bs => ⟨(0, bs), 2⟩
  | true :: bs => do
    let r ← readU bs
    let c ← addN r.1 1
    (⟨(c, r.2), 2⟩ : Cnt _)

/-- **The header evaluator.** Its only inputs are the file `data` and the address `a`. It reads
the width `v` with `readU`, then the gate count `G` with `WiredEvaluation.readC v` (the counted
reader `EvaluateBit.evaluate` uses for every gate field), and runs `EvaluateBit.evaluate v G` on the
rest of the file. Charged in `Exec.Cnt`: every header bit read and every counter step (`readU`,
`readC`), plus everything `EvaluateBit.evaluate` charges (allocating the wire file, reading every gate
field, applying every gate, reading the answer). -/
def evaluateH (data : List Bool) (a : Cells) : Cnt (ZMod 2) := do
  let h ← readU data
  let g ← readC h.1 h.2
  EvaluateBit.evaluate h.1 g.1 g.2 a

/-- **The header reading charge** for width `v`: `2 (v + 1) + v cB v` for the unary part
(`readU_unary_cost`) and `WiredEvaluation.readCharge v v` for the `v` bits of the gate count
(`WiredEvaluation.read_cost`). A number; it bounds `Exec.Cnt` costs below. -/
def headerCharge (v : ℕ) : ℕ := 2 * (v + 1) + v * cB v + readCharge v v

/-- `ProductSerial.bitsC` writes in front of its tail: its value is the bits of `x` followed by
the tail. A statement about values; no cost. -/
theorem bitsC_val_append (v x : ℕ) (tail : List Bool) :
    (bitsC v x tail).val = (bitsC v x []).val ++ tail := by
  induction v generalizing x with
  | zero => simp [bitsC]
  | succ v ih =>
    simp only [bitsC, val_bind, modN_val, divN_val, bitsC.pureB, List.cons_append, ih]

/-- Reading `v` one-bits and a zero bit with `readU` returns `v` and the rest. A statement about
values; no cost. -/
theorem readU_unary_val (v : ℕ) (tail : List Bool) :
    (readU (List.replicate v true ++ false :: tail)).val = (v, tail) := by
  induction v with
  | zero => rfl
  | succ v ih =>
    simp only [List.replicate_succ, List.cons_append, readU, val_bind, addN_val, ih]

/-- **Cost of the unary read** in `Exec.Cnt`: at most `2 (v + 1) + v cB Z` when `v ≤ Z` (`v + 1`
bits read at `2` each and `v` counted increments of a counter below `2^Z`). -/
theorem readU_unary_cost (v Z : ℕ) (hv : v ≤ Z) (tail : List Bool) :
    (readU (List.replicate v true ++ false :: tail)).cost ≤ 2 * (v + 1) + v * cB Z := by
  induction v with
  | zero => simp [readU]
  | succ v ih =>
    have prev := ih (by omega)
    have two := Nat.lt_two_pow_self (n := Z)
    have c := cN_le_cB (by omega : v < 2 ^ Z) (Nat.one_lt_two_pow (by omega : Z ≠ 0))
    simp only [List.replicate_succ, List.cons_append, readU, cost_bind, addN_cost, readU_unary_val]
    have e : (v + 1) * cB Z = v * cB Z + cB Z := by ring
    omega

/-- Reading the `v` bits of `G < 2^v` written by `ProductSerial.bitsC` with
`WiredEvaluation.readC v` returns `G` and the rest. A statement about values; no cost. -/
theorem readC_bits (v G : ℕ) (hG : G < 2 ^ v) (rest : List Bool) :
    (readC v ((bitsC v G []).val ++ rest)).val = (G, rest) := by
  rw [← bitsC_val_append, read_value, bits_roundtrip v G rest hG]

/-- **Evaluating a header file** in `Exec.Cnt`: on `header v G ++ rest` with `G < 2^v` and
`0 < v`, `evaluateH` returns the value of `EvaluateBit.evaluate v G rest`, at a cost at most that
evaluation's cost plus `headerCharge v` for the charged header reads. -/
theorem evaluateH_header (v G : ℕ) (hG : G < 2 ^ v) (hv : 0 < v) (rest : List Bool) (a : Cells) :
    (evaluateH (header v G ++ rest) a).val = (EvaluateBit.evaluate v G rest a).val ∧
    (evaluateH (header v G ++ rest) a).cost ≤
      (EvaluateBit.evaluate v G rest a).cost + headerCharge v := by
  have e : header v G ++ rest = List.replicate v true ++ false :: ((bitsC v G []).val ++ rest) := by
    simp [header]
  have hu := readU_unary_val v ((bitsC v G []).val ++ rest)
  have hc := readU_unary_cost v v le_rfl ((bitsC v G []).val ++ rest)
  have hr := readC_bits v G hG rest
  have hrc := read_cost (le_refl v) hv ((bitsC v G []).val ++ rest)
  rw [e]
  constructor
  · simp only [evaluateH, val_bind, hu, hr]
  · simp only [evaluateH, cost_bind, hu, hr]
    unfold headerCharge
    omega

/-- The width `EvaluateBit.width k G = 3 + ⌈log₂(k + G + 1)⌉` is at least `3`. A statement about
numbers; no cost. -/
theorem three_le_width (k G : ℕ) : 3 ≤ EvaluateBit.width k G := by
  unfold EvaluateBit.width
  omega

/-- The gate count is below `2^(EvaluateBit.width k G)`, so it fits the binary header field. A
statement about numbers; no cost. -/
theorem lt_two_pow_width (k G : ℕ) : G < 2 ^ EvaluateBit.width k G := by
  unfold EvaluateBit.width
  have h1 := Nat.le_pow_clog (by decide : 1 < 2) (k + G + 1)
  have h2 : 2 ^ Nat.clog 2 (k + G + 1) ≤ 2 ^ (3 + Nat.clog 2 (k + G + 1)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Value and cost of the header evaluator** (extends `EvaluateBit.correct_cost`, with its
hypotheses). For a well-formed gate list `gs` on an address of `a.size` cells and
`v = EvaluateBit.width a.size gs.length`, `evaluateH` on the file `fileH v gs` (the header, then the
emitted gate bits) returns the last wire of the circuit, at an `Exec.Cnt` cost at most the bound of
`EvaluateBit.correct_cost` plus `headerCharge v`. Charged: everything `EvaluateBit.evaluate` charges,
plus every header bit read and counter step. -/
theorem correct_cost_header (a : Cells) (gs : List Gt) (h : WF a.size gs) :
    let v := EvaluateBit.width a.size gs.length
    let ans := evaluateH (fileH v gs) a
    ans.val = run (load a) a.size gs (a.size + gs.length - 1) ∧
    ans.cost ≤ (a.size + gs.length + 4) * cB v + gs.length * (1024 * (v + 1) ^ 3) +
      headerCharge v := by
  have E := EvaluateBit.correct_cost a gs h
  dsimp only at E ⊢
  have H := evaluateH_header (EvaluateBit.width a.size gs.length) gs.length
    (lt_two_pow_width _ _) (lt_of_lt_of_le (by norm_num) (three_le_width a.size gs.length))
    (emit (EvaluateBit.width a.size gs.length) gs).val a
  exact ⟨H.1.trans E.1, H.2.trans (Nat.add_le_add_right E.2 _)⟩

/-- **The header charge is lower order**: for `v = EvaluateBit.width k G`,
`headerCharge v ≤ 3 (k + G + 4) cB v`, three times the first term of the bound of
`EvaluateBit.correct_cost`. A statement about numbers; no cost. -/
theorem headerCharge_le (k G : ℕ) :
    headerCharge (EvaluateBit.width k G) ≤ 3 * ((k + G + 4) * cB (EvaluateBit.width k G)) := by
  have hvle : EvaluateBit.width k G ≤ k + G + 3 := by
    have hc : Nat.clog 2 (k + G + 1) ≤ k + G :=
      Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := k + G))
    unfold EvaluateBit.width
    omega
  generalize EvaluateBit.width k G = v at hvle ⊢
  have h1 : v * cB v ≤ (k + G + 3) * cB v := Nat.mul_le_mul_right _ hvle
  have h2 : 3 + 4 * v ≤ cB v := by
    have := Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) (2 * v + 1)
    unfold cB
    omega
  have e1 : 3 * ((k + G + 4) * cB v) = 3 * ((k + G + 3) * cB v) + 3 * cB v := by ring
  have e2 : readCharge v v = 1 + 2 * v + 2 * (v * cB v) := by unfold readCharge; ring
  unfold headerCharge
  rw [e1, e2]
  omega

/-- **A lower bound on the existing evaluation cost**: `EvaluateBit.evaluate v G data a` is
charged at least `(a.size + G + 4) cB v` in `Exec.Cnt` (allocating the wire file and reading the
answer), whatever `data` is. -/
theorem evaluate_cost_ge (v G : ℕ) (data : List Bool) (a : Cells) :
    (a.size + G + 4) * cB v ≤ (EvaluateBit.evaluate v G data a).cost := by
  change _ ≤ (a.size + G + 1) * cB v +
    ((stream v G a.size data (EvaluateBit.workspace a G)).cost + 3 * cB v)
  have e : (a.size + G + 4) * cB v = (a.size + G + 1) * cB v + 3 * cB v := by ring
  omega

/-- **The header evaluator costs at most four times the existing evaluator** in `Exec.Cnt`: on
`header v G ++ rest` with the canonical width `v = EvaluateBit.width k G` and an address of `k`
cells, `evaluateH` returns the value of `EvaluateBit.evaluate v G rest` at a cost at most four times
that evaluation's cost, for every `rest`. -/
theorem evaluateH_width (k G : ℕ) (rest : List Bool) (a : Cells) (hk : a.size = k) :
    (evaluateH (header (EvaluateBit.width k G) G ++ rest) a).val =
      (EvaluateBit.evaluate (EvaluateBit.width k G) G rest a).val ∧
    (evaluateH (header (EvaluateBit.width k G) G ++ rest) a).cost ≤
      4 * (EvaluateBit.evaluate (EvaluateBit.width k G) G rest a).cost := by
  have H := evaluateH_header (EvaluateBit.width k G) G (lt_two_pow_width k G)
    (lt_of_lt_of_le (by norm_num) (three_le_width k G)) rest a
  have lo := evaluate_cost_ge (EvaluateBit.width k G) G rest a
  have hc := headerCharge_le k G
  rw [hk] at lo
  exact ⟨H.1, by omega⟩

/-- Transfer of a real-valued evaluation bound to the header evaluator: if
`EvaluateBit.evaluate (width k G) G rest a` returns `b` at `Exec.Cnt` cost at most `E`, then
`evaluateH` on the header file returns `b` at cost at most `4 E`. -/
theorem header_transfer {k G : ℕ} (rest : List Bool) (a : Cells) (hk : a.size = k) {b : ZMod 2}
    {E : ℝ} (hv : (EvaluateBit.evaluate (EvaluateBit.width k G) G rest a).val = b)
    (hc : ((EvaluateBit.evaluate (EvaluateBit.width k G) G rest a).cost : ℝ) ≤ E) :
    (evaluateH (header (EvaluateBit.width k G) G ++ rest) a).val = b ∧
    ((evaluateH (header (EvaluateBit.width k G) G ++ rest) a).cost : ℝ) ≤ 4 * E := by
  obtain ⟨h1, h2⟩ := evaluateH_width k G rest a hk
  refine ⟨h1.trans hv, ?_⟩
  have h2' : ((evaluateH (header (EvaluateBit.width k G) G ++ rest) a).cost : ℝ) ≤
      4 * ((EvaluateBit.evaluate (EvaluateBit.width k G) G rest a).cost : ℝ) := by
    exact_mod_cast h2
  linarith

/-- A nonnegative quantity at most `K X Y` is at most `4 K X Y`. Real arithmetic; no cost. -/
theorem four_mul_le {g K X Y : ℝ} (h0 : 0 ≤ g) (h : g ≤ K * X * Y) : g ≤ 4 * K * X * Y := by
  have e : 4 * K * X * Y = 4 * (K * X * Y) := by ring
  rw [e]
  linarith

/-! ### Writing the header -/

/-- **Counted unary writer**: `unaryC k tail = true^k ++ tail`, written in front of the tail.
Each written bit is charged one counted decrement of the loop counter (`subN`, cost `cN`) and `3`
for the cell, as `ProductSerial.bitsC` charges `3` per written cell. -/
def unaryC : ℕ → List Bool → Cnt (List Bool)
  | 0, tail => pure tail
  | k + 1, tail => do
    let _ ← subN (k + 1) 1
    let out ← unaryC k tail
    bitsC.pureB (true :: out)

/-- **Counted header writer**: writes `header v G` in front of `tail` with the suffix-buffer
writers of `ProductSerial`: the `v` bits of `G` by `ProductSerial.bitsC` (charged as there), the
zero bit (charged `3`), then the `v` one-bits by `unaryC` (charged as there). -/
def headerC (v G : ℕ) (tail : List Bool) : Cnt (List Bool) := do
  let t ← bitsC v G tail
  let t ← bitsC.pureB (false :: t)
  unaryC v t

/-- **The header writing charge** for width `v`: `v (2 cB v + 3)` for the bits of `G`
(`ProductSerial.bits_cost`), `3` for the zero bit and `v (cB v + 3)` for the unary part
(`unaryC_cost`). A number; it bounds `Exec.Cnt` costs below. -/
def headerWriteCharge (v : ℕ) : ℕ := v * (2 * cB v + 3) + 3 + v * (cB v + 3)

/-- `unaryC k tail` is `k` one-bits followed by the tail. A statement about values; no cost. -/
theorem unaryC_val (k : ℕ) (tail : List Bool) :
    (unaryC k tail).val = List.replicate k true ++ tail := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [unaryC, val_bind, bitsC.pureB, ih, List.replicate_succ, List.cons_append]

/-- **Cost of the unary writer** in `Exec.Cnt`: at most `k (cB Z + 3)` when `k < 2^Z` and
`1 < 2^Z` (one counted decrement and one cell per written bit). -/
theorem unaryC_cost (k Z : ℕ) (hk : k < 2 ^ Z) (hZ : 1 < 2 ^ Z) (tail : List Bool) :
    (unaryC k tail).cost ≤ k * (cB Z + 3) := by
  induction k with
  | zero => simp [unaryC]
  | succ k ih =>
    have prev := ih (by omega)
    have c := cN_le_cB hk hZ
    simp only [unaryC, cost_bind, subN_cost, bitsC.pureB]
    have e : (k + 1) * (cB Z + 3) = k * (cB Z + 3) + cB Z + 3 := by ring
    omega

/-- `headerC v G tail` is `header v G` followed by the tail. A statement about values; no cost. -/
theorem headerC_val (v G : ℕ) (tail : List Bool) :
    (headerC v G tail).val = header v G ++ tail := by
  simp only [headerC, val_bind, bitsC.pureB, unaryC_val]
  rw [bitsC_val_append v G tail]
  simp [header]

/-- **Cost of the header writer** in `Exec.Cnt`: at most `headerWriteCharge v` when `G < 2^v` and
`2 ≤ v`. -/
theorem headerC_cost (v G : ℕ) (hG : G < 2 ^ v) (hv : 2 ≤ v) (tail : List Bool) :
    (headerC v G tail).cost ≤ headerWriteCharge v := by
  have h2 : 2 < 2 ^ v :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hv)
  have b := bits_cost v G v tail hG h2
  have u := unaryC_cost v v (Nat.lt_two_pow_self (n := v)) (by omega)
    (false :: (bitsC v G tail).val)
  simp only [headerC, cost_bind, bitsC.pureB]
  unfold headerWriteCharge
  omega

/-- **The counted header-file writer** (`RecordCostOracle.write` plus the header). It runs the
gate-list producer `body`, computes `n = K + A`, the gate count `g` (`lenC`, one counted increment
per gate) and the width `w = 3 + ⌈log₂(n + g + 1)⌉` exactly as `RecordCostOracle.write` does, emits
the gate bits with `ProductSerial.emit w`, and then writes `header w g` in front of them with
`headerC`. Charged in `Exec.Cnt`: everything `RecordCostOracle.write` charges, plus `headerC`. -/
def writeH (K A : ℕ) (body : Cnt (List Gt)) : Cnt (List Bool) := do
  let gs ← body
  let n ← addN K A
  let g ← lenC gs
  let s ← addN n g
  let u ← addN s 1
  let v ← clogC u
  let w ← addN 3 v
  let file ← emit w gs
  headerC w g file

/-- `writeH` costs exactly what `RecordCostOracle.write` costs plus the header writer on its
output (`Exec.Cnt`). -/
theorem writeH_cost_eq (K A : ℕ) (body : Cnt (List Gt)) :
    (writeH K A body).cost = (RecordCostOracle.write K A body).cost +
      (headerC (3 + Nat.clog 2 (K + A + body.val.length + 1)) body.val.length
        (emit (3 + Nat.clog 2 (K + A + body.val.length + 1)) body.val).val).cost := by
  simp only [writeH, RecordCostOracle.write, cost_bind, addN_val, addN_cost, lenC_val, clogC_val]
  omega

/-! ### The published file and its writer -/

section Published

open OracleRecords AssembledBit WiredChain

variable {C : Config} [NeZero C.Q] {k rank : ℕ} {sch : Bilinear.Scheme k rank} {hk : 1 < k}
  {b : Bank C} {X : ArrayAt C C.J}

/-- **The published header file evaluates to the oracle bit** (extends the evaluation clause of
`PublishedBit.spec`, with its hypothesis `P`). At every raw address `a`, `evaluateH` on
`header (v P) (G P) ++ (PublishedBit.file P).val` (the bits `writeH` writes, `writeH_val`) returns
`fastBit`, at an `Exec.Cnt` cost at most the bound of `PublishedBit.spec` plus
`headerCharge (v P)`. Charged as in `correct_cost_header`. -/
theorem spec_header (P : PublishedBit.Pieces sch hk b X) :
    ∀ a, let ans := evaluateH (header (PublishedBit.v P) (PublishedBit.G P) ++
        (PublishedBit.file P).val) (PublishedBit.cells a)
      ans.val = fastBit sch hk b X a ∧
      ans.cost ≤ (K C + A C + PublishedBit.G P + 4) * cB (PublishedBit.v P) +
        PublishedBit.G P * (1024 * (PublishedBit.v P + 1) ^ 3) +
        headerCharge (PublishedBit.v P) := by
  intro a
  have S := (PublishedBit.spec P).2.2.2.2.2 a
  have H := evaluateH_header (PublishedBit.v P) (PublishedBit.G P)
    (lt_two_pow_width (K C + A C) (PublishedBit.G P))
    (lt_of_lt_of_le (by norm_num) (three_le_width (K C + A C) (PublishedBit.G P)))
    (PublishedBit.file P).val (PublishedBit.cells a)
  exact ⟨H.1.trans S.1, H.2.trans (Nat.add_le_add_right S.2 _)⟩

/-- **The header-file writer writes the header file** (extends `RecordCostOracle.write_val`, with
its hypotheses): `writeH` produces `header (v P) (G P)` followed by exactly
`(PublishedBit.file P).val`, the bits `RecordCostOracle.write` produces. A statement about values;
no cost. -/
theorem writeH_val (P : PublishedBit.Pieces sch hk b X) (gs : Cnt (List Gt))
    (h : gs.val = PublishedBit.gates P) :
    (writeH (K C) (A C) gs).val =
      header (PublishedBit.v P) (PublishedBit.G P) ++ (PublishedBit.file P).val := by
  simp only [writeH, val_bind, addN_val, lenC_val, clogC_val, headerC_val, h]
  rfl

/-- **Writing cost of the header file** (extends `RecordCostOracle.write_cost`, with its
hypotheses). In `Exec.Cnt`, the model of `RecordCostOracle.write_cost`: at most that bound plus
`headerWriteCharge (v P)`. Charged: everything `RecordCostOracle.write` charges (the gate-list
producer, the width computation, `lenC`, the emitted gate bits), plus every header bit written and
every counter step of `headerC`. -/
theorem writeH_cost (P : PublishedBit.Pieces sch hk b X) {Z : ℕ} (hZ : 3 ≤ Z)
    (ha : K C + A C + PublishedBit.G P + 1 < 2 ^ Z)
    (gs : Cnt (List Gt)) (h : gs.val = PublishedBit.gates P) :
    (writeH (K C) (A C) gs).cost ≤ gs.cost +
      (PublishedBit.G P + 3 * Z + 6) * cB Z + PublishedBit.G P * gateCharge (PublishedBit.v P) +
      headerWriteCharge (PublishedBit.v P) := by
  have hw := RecordCostOracle.write_cost P hZ ha gs h
  have hh : (headerC (PublishedBit.v P) (PublishedBit.G P) (PublishedBit.file P).val).cost ≤
      headerWriteCharge (PublishedBit.v P) :=
    headerC_cost _ _ (lt_two_pow_width (K C + A C) (PublishedBit.G P))
      (le_trans (by norm_num) (three_le_width (K C + A C) (PublishedBit.G P))) _
  have e := writeH_cost_eq (K C) (A C) gs
  rw [h] at e
  change (writeH (K C) (A C) gs).cost = (RecordCostOracle.write (K C) (A C) gs).cost +
    (headerC (PublishedBit.v P) (PublishedBit.G P) (PublishedBit.file P).val).cost at e
  omega

end Published

end LinearQuerySynthesis.RandomSubcubic.SubcubicHeader
