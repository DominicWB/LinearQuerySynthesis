import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.G1kIface

set_option autoImplicit false

/-!
* Gates: the division block of the kernel compiles to `cells` blocks of `blk W` gates each; the constant
  gates of a block sit at offsets `[0, W)`, `[6W, 7W)`, `[7W + mulLen W, 8W + mulLen W)` (`cIdx`). The
  patched tail `ptail` replaces them by the bits `btab` of the three division constants.
* Bits: bit-serial stages (`stage`, `stepG`); `Dbits` (the binary digits of `den^σ`, by `σ`
  multiplications by `den`), `Fbits` (of `⌊(2^E - 1) / den^σ⌋`, by `σ` divisions by `den`) and `Ibits`
  (one increment).
* Let-program: `encLine`, the encoding of line `x` of the bilinear recursion, by descent; `dstep` and
  `emitT`, its iterative form.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP SLC TwinRC Bilinear BilinearEmit BooleanLower ComplexWireChain HornerTwin

/-! ## Parameters of a kernel -/

/-- The input registers `b = 2 cells k h`. -/
def kb (K : Kernel) : ℕ := 2 * cells K.k K.h

/-- The division width `d`. -/
def kd (K : Kernel) : ℕ := ExactProduct.divideBits K.q K.C K.w K.s K.h

/-- The divisor `den^(3h)`. -/
def kD (K : Kernel) : ℕ := ExactProduct.denominator K.q K.h

/-! ## Gates of the division block -/

/-- The gates of the schoolbook multiplier `mulG` at width `W`. -/
def mulLen (W : ℕ) : ℕ := W * (W + 1) / 2 + 5 * W ^ 2

/-- The gates of one zeroed division line. -/
def blk (W : ℕ) : ℕ := 14 * W + mulLen W

/-- The three constants of a division line. -/
def c1 (d D : ℕ) : ℕ := 2 ^ d * D
def c2 (d D : ℕ) : ℕ := (2 ^ (5 * d) + D - 1) / D
def c3 (d : ℕ) : ℕ := 2 ^ d

/-- **The bits of the constant gates of one division line**: the low `W` bits of each constant. -/
def btab (W d D : ℕ) : List ℕ :=
  (List.range W).map (fun s => c1 d D / 2 ^ s % 2) ++ (List.range W).map (fun s => c2 d D / 2 ^ s % 2) ++
    (List.range W).map (fun s => c3 d / 2 ^ s % 2)

/-- The constant gate at offset `o` of a division block, as its index in `btab`. -/
def cIdx (W o : ℕ) : Option ℕ :=
  if o < W then some o
  else if 6 * W ≤ o ∧ o < 7 * W then some (o - 5 * W)
  else if 7 * W + mulLen W ≤ o ∧ o < 8 * W + mulLen W then some (o - 5 * W - mulLen W)
  else none

/-- One gate of the patched division block. -/
def pgate (W : ℕ) (bt : List ℕ) (gs : List Gt) (i : ℕ) : Gt :=
  match cIdx W (i % blk W) with
  | some j => .const ((bt.getD j 0 : ℕ) : ZMod 2)
  | none => gs.getD i (.const 0)

/-- **The patched division block.** -/
def ptail (W : ℕ) (bt : List ℕ) (gs : List Gt) : List Gt :=
  (List.range gs.length).map (pgate W bt gs)

/-- The zeroed word circuit of a kernel. -/
def gates0 (K : Kernel) : List Gt := wcirc K.W (kb K) (letsProg (kb K) (prog0 K))

/-- The gates before the division block. -/
def npre (K : Kernel) : ℕ := (gates0 K).length - cells K.k K.h * blk K.W

/-! ## Bit-serial arithmetic -/

/-- One step `v = α s + β a`, output `o₁ v γ`, next state `o₂ v γ`. -/
def stepG (α β γ : ℤ) (o₁ o₂ : IBC.Op) (s a : ℤ) : ℤ × ℤ :=
  (o₁.app (α * s + β * a) γ, o₂.app (α * s + β * a) γ)

/-- **A bit-serial stage**: state `s`, digits `as`; the pairs (output, next state). -/
def stage (f : ℤ → ℤ → ℤ × ℤ) : ℤ → List ℤ → List (ℤ × ℤ)
  | _, [] => []
  | s, a :: as => f s a :: stage f (f s a).2 as

/-- `n` stages from the initial state `s₀`, each on the outputs of the previous one. -/
def iterStage (f : ℤ → ℤ → ℤ × ℤ) (s₀ : ℤ) : ℕ → List ℤ → List ℤ
  | 0, A => A
  | n + 1, A => (stage f s₀ (iterStage f s₀ n A)).map Prod.fst

/-- Multiplication by `β` (least significant digit first). -/
def stepMul (β : ℤ) : ℤ → ℤ → ℤ × ℤ := stepG 1 β 2 .mod .div

/-- Division by `μ` (most significant digit first). -/
def stepDiv (μ : ℤ) : ℤ → ℤ → ℤ × ℤ := stepG 2 1 μ .div .mod

/-- The low `N` bits of `X`, least significant first. -/
def bitsL (N X : ℕ) : List ℤ := (List.range N).map fun p => ((X / 2 ^ p % 2 : ℕ) : ℤ)

/-- The low `N` bits of `X`, most significant first. -/
def bitsM (N X : ℕ) : List ℤ := (List.range N).map fun p => ((X / 2 ^ (N - 1 - p) % 2 : ℕ) : ℤ)

/-- The bits of `den^σ` (`d` of them, least significant first), by `σ` multiplications. -/
def Dbits (d den σ : ℕ) : List ℤ := iterStage (stepMul den) 0 σ (bitsL d 1)

/-- The bits of `⌊(2^E - 1) / den^σ⌋` (`E + 1`, most significant first), by `σ` divisions. -/
def Fbits (E den σ : ℕ) : List ℤ := iterStage (stepDiv den) 0 σ (bitsM (E + 1) (2 ^ E - 1))

/-- The bits of `⌊(2^E - 1) / den^σ⌋ + 1` (`E + 1`, least significant first), by one increment. -/
def Ibits (E den σ : ℕ) : List ℤ := (stage (stepMul 1) 1 (Fbits E den σ).reverse).map Prod.fst

/-- **The bit table from the stages**: `c1 = 2^d den^σ` from `Dbits`, `c2` from `Ibits`, `c3 = 2^d`. -/
def btabS (W d den σ : ℕ) : List ℤ :=
  (List.range W).map (fun s => if d ≤ s ∧ s < 2 * d then (Dbits d den σ).getD (s - d) 0 else 0) ++
    (List.range W).map (fun s => if s < 5 * d + 1 then (Ibits (5 * d) den σ).getD s 0 else 0) ++
    (List.range W).map (fun s => if s = d then 1 else 0)

/-! ## The let-program, line by line -/

section Lines

variable {k r : ℕ} (q : Scheme k r)

/-- A left coefficient, `0` out of range. -/
def qL (t i j : ℕ) : ℤ := if h : t < r ∧ i < k ∧ j < k then q.left ⟨t, h.1⟩ ⟨i, h.2.1⟩ ⟨j, h.2.2⟩ else 0
/-- A right coefficient, `0` out of range. -/
def qR (t i j : ℕ) : ℤ := if h : t < r ∧ i < k ∧ j < k then q.right ⟨t, h.1⟩ ⟨i, h.2.1⟩ ⟨j, h.2.2⟩ else 0
/-- An output coefficient, `0` out of range. -/
def qO (i j t : ℕ) : ℤ := if h : i < k ∧ j < k ∧ t < r then q.out ⟨i, h.1⟩ ⟨j, h.2.1⟩ ⟨t, h.2.2⟩ else 0

/-- `c · x` in postorder. -/
def termEnc (c : ℤ) (x : ℕ) : List ℤ := [1, c, 0, 0, 4, -1, (x : ℤ), 0]

/-- The `n` additions of a sum of terms of size `σ - 1`: operand offsets `-(2 + σ m)`. -/
def addsEnc (n σ : ℕ) : List ℤ := (List.range n).flatMap fun m => [2, -(2 + σ * m : ℕ), -1, 0]

/-- A sum `Σ_{t<n} c t · x t`. -/
def dotEnc (n : ℕ) (c : ℕ → ℤ) (x : ℕ → ℕ) : List ℤ :=
  (List.range n).flatMap (fun t => termEnc (c t) (x t)) ++ [1, 0, 0, 0] ++ addsEnc n 3

/-- A double sum `Σ_{i<n} Σ_{j<n} c i j · x i j`. -/
def formEnc (n : ℕ) (c : ℕ → ℕ → ℤ) (x : ℕ → ℕ → ℕ) : List ℤ :=
  (List.range n).flatMap (fun i => dotEnc n (c i) (x i)) ++ [1, 0, 0, 0] ++ addsEnc n (3 * n + 2)

/-- The end of an entry whose expression is not a variable. -/
def endEnc : List ℤ := [6, -1, 0, 0]

/-- A product line `x · y`. -/
def mulEnc (x y : ℕ) : List ℤ := [4, (x : ℤ), (y : ℤ), 0, 6, -1, 0, 0]

/-- **A form line** `y < 2 r cells k H` of a node of height `H + 1` with origins `oa`, `ob`. -/
def formLineEnc (H oa ob y : ℕ) : List ℤ :=
  let t := y / (2 * cells k H)
  let sd := y / cells k H % 2
  let z := y % cells k H
  let U := z / k ^ H
  let V := z % k ^ H
  formEnc k (fun i j => if sd = 0 then qL q t i j else qR q t i j)
      (fun i j => (if sd = 0 then oa else ob) + (i * k ^ H + U) * k ^ (H + 1) + j * k ^ H + V) ++ endEnc

/-- **An output line** `y < cells k (H + 1)` of a node of height `H + 1` at `base`. -/
def outLineEnc (H base y : ℕ) : List ℤ :=
  let I := y / k ^ (H + 1)
  let J := y % k ^ (H + 1)
  dotEnc r (fun t => qO q (I / k ^ H) (J / k ^ H) t)
      (fun t => outBase k r H (childBase k r H base t) + (I % k ^ H) * k ^ H + J % k ^ H) ++ endEnc

/-- **Line `x` of `generate q H base (contiguous oa) (contiguous ob)`, encoded.** -/
def encLine : ℕ → ℕ → ℕ → ℕ → ℕ → List ℤ
  | 0, _, oa, ob, _ => mulEnc oa ob
  | H + 1, base, oa, ob, x =>
    if x < 2 * r * cells k H then formLineEnc q H oa ob x
    else if x < 2 * r * cells k H + r * count k r H then
      encLine H (childBase k r H base ((x - 2 * r * cells k H) / count k r H))
        (leftBase k H base ((x - 2 * r * cells k H) / count k r H))
        (rightBase k H base ((x - 2 * r * cells k H) / count k r H))
        ((x - 2 * r * cells k H) % count k r H)
    else outLineEnc q H base (x - 2 * r * cells k H - r * count k r H)

/-- **One descent step** at total height `h` on the state `(lev, x, oa, ob, base)`. -/
def dstep (h : ℕ) (st : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let lev := st.1
  let x := st.2.1
  let base := st.2.2.2.2
  let H := h - lev - 1
  if lev < h ∧ 2 * r * cells k H ≤ x ∧ x < 2 * r * cells k H + r * count k r H then
    (lev + 1, (x - 2 * r * cells k H) % count k r H,
      leftBase k H base ((x - 2 * r * cells k H) / count k r H),
      rightBase k H base ((x - 2 * r * cells k H) / count k r H),
      childBase k r H base ((x - 2 * r * cells k H) / count k r H))
  else st

/-- **The line at a terminal state.** -/
def emitT (h : ℕ) (st : ℕ × ℕ × ℕ × ℕ × ℕ) : List ℤ :=
  let lev := st.1
  let x := st.2.1
  let oa := st.2.2.1
  let ob := st.2.2.2.1
  let base := st.2.2.2.2
  let H := h - lev - 1
  if h ≤ lev then mulEnc oa ob
  else if x < 2 * r * cells k H then formLineEnc q H oa ob x
  else outLineEnc q H base (x - 2 * r * cells k H - r * count k r H)

end Lines

/-- A zeroed division line on the variable `i`, shift `t`. -/
def divEnc (i t : ℕ) : List ℤ :=
  [1, 0, 0, 0, 2, (i : ℤ), -1, 0, 1, 0, 0, 0, 4, -2, -1, 0, 5, -1, (t : ℤ), 0, 1, 0, 0, 0, 3, -2, -1, 0,
    6, -1, 0, 0]

/-- **The encoding of `prog0 K` by lines.** -/
def progEnc (K : Kernel) : List ℤ :=
  (List.range (count K.k K.r K.h)).flatMap
      (fun x => emitT K.q K.h ((dstep (k := K.k) (r := K.r) K.h)^[K.h] (0, x, 0, cells K.k K.h, kb K))) ++
    (List.range (cells K.k K.h)).flatMap
      (fun l => divEnc (outBase K.k K.r K.h (kb K) + l) (5 * kd K))

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis
