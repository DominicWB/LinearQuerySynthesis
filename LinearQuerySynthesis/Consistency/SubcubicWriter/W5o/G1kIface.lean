import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cIface
import LinearQuerySynthesis.RandomSubcubic.ProductSetup

set_option autoImplicit false

/-!
# A counted twin of the kernel emission

**The scheme is fixed.** The twin `T` depends on the scheme `q` (its radix `k`, rank `r` and
coefficients are literals of `T`); the height `h`, the guard `C`, the input width `w` and the coefficient
width `s` are its parameters. In J.1 (`ComplexStageExponent.linked`) the scheme is fixed and the kernel of
level `i` is `Shape.kernel A q hk hr C S = kern q _ hr (Nat.clog k A.sideCap) C A.w S`.

**Constants.** The three constants of every division line, `2^d · den^(3h)`, `⌈2^(5d) / den^(3h)⌉` and
`2^d` (`d = divideBits`), do not fit a machine word of `Z ≤ c (n + log (n+p+r+2) + 1)` bits
(`MemB Z`). As in the candidate-row twins, these twins never hold them: the
let-program is written with these constants zeroed (`prog0`, `prog_twin_proved`), compiled by
`wcircLets_twin`, and the constant gates of the division block are then patched in order with the bits of
the three constants, computed by bit-serial arithmetic (multiplication and division of bit strings by
`den`). The scheme coefficients stay literals.

**Cost model.** A twin is a list program with `IBC.LP.IsTwin`, lowered to the machine by
`GateTwin.twin_machine` at cost `work · Kc Z`. The work measure is `kWork K`, the fit width the size of
`Cst · kWork K` plus a constant (`Cst` depends on the scheme only).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP SLC TwinRC Bilinear BilinearEmit BooleanLower ComplexWireChain HornerTwin

/-! ## Definitions -/

/-- **The kernel of the scheme `q`** at height `h`, guard `C`, input width `w`, coefficient width `s`. -/
def kern {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r) (h C w s : ℕ) : Kernel :=
  ⟨k, r, q, hk, hr, h, C, w, s⟩

/-- **The work measure of a kernel**: its let-variables times the cube of its word width. -/
def kWork (K : Kernel) : ℕ := (count K.k K.r K.h + cells K.k K.h + 1) * (K.W + 1) ^ 3

/-- Every constant of an expression replaced by `0`. -/
def zeroCst : WExp → WExp
  | .var t => .var t
  | .cst _ => .cst 0
  | .add a b => .add (zeroCst a) (zeroCst b)
  | .sub a b => .sub (zeroCst a) (zeroCst b)
  | .mul a b => .mul (zeroCst a) (zeroCst b)
  | .sar a c => .sar (zeroCst a) c

/-- **The kernel's let-program with the constants of its divisions zeroed**: the bilinear part of
`ExactProduct.program` unchanged, its division block through `zeroCst`. -/
def prog0 (K : Kernel) : List WExp :=
  expressions (generate K.q K.h (2 * cells K.k K.h) (IndexCost.contiguous K.k K.h 0)
      (IndexCost.contiguous K.k K.h (cells K.k K.h))) ++
    (ExactProduct.divs (ExactProduct.divideBits K.q K.C K.w K.s K.h) (ExactProduct.denominator K.q K.h)
      (outBase K.k K.r K.h (2 * cells K.k K.h)) (cells K.k K.h)).map zeroCst






end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis
