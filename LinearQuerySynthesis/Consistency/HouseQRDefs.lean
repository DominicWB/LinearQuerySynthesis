/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.HouseQRDefs` (`refl`, `sqrtG`, `sgnQ`, `hhNu`, `hhPhase`, `QRState`, ...). -/
import LinearQuerySynthesis.Exec.QC
import LinearQuerySynthesis.Refined.Coeffs

/-! ## Proposition G.1: the exact reflection and the fixed-point Householder QR (definitions) -/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Kronecker

set_option synthInstance.maxSize 8192

namespace LinearQuerySynthesis

namespace Householder

open Matrix Exec

section Exact

variable {N : ℕ}

/-- The Householder reflection `I - 2ww†/‖w‖²` of Eq. (G.3) (`eq:housereflection`); the identity
for `w = 0` ("a zero stored vector gives the identity", Appendix G.1, after Eq. (G.12)). -/
noncomputable def refl (w : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  1 - ((2 / ∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) • Matrix.of fun i j => w i * star (w j)

end Exact

section QR

variable {N : ℕ}

/-- `⌊2^t √q⌋ / 2^t` for a nonnegative rational `q` ("taking a square root to grid accuracy"). -/
def sqrtG (t : ℕ) (q : ℚ) : ℚ := (Refined.Coeffs.sqrtRatio t q.num.natAbs q.den : ℚ) / 2 ^ t

/-- The sign of a rational, as `±1` (`+1` at zero). -/
def sgnQ (x : ℚ) : ℚ := if x < 0 then -1 else 1

/-- The computed norm `ν` of the active column (Appendix G.1, before Eq. (G.8)): "rounding each `|x_i|²` nonnegatively to
the grid, summing, and taking a square root to grid accuracy". -/
def hhNu (t : ℕ) (x : Fin N → QC) : ℚ := sqrtG t (∑ i, rndQ t (QC.normSq (x i)))

/-- The pivot phase of Eq. (G.8) (`eq:housepivotphase`): components
`sgn(ω)√(ω²/|z|²)` with "the exact rational inside the square root and rounding only the root";
"phase one at a zero pivot". -/
def hhPhase (t : ℕ) (z : QC) : QC :=
  if QC.normSq z = 0 then 1
  else ⟨sgnQ z.re * sqrtG t (z.re ^ 2 / QC.normSq z), sgnQ z.im * sqrtG t (z.im ^ 2 / QC.normSq z)⟩

/-- The state of the elimination: the current matrix `M_QR` and the stored vectors (column `j` of
`V` is the vector `v_*` stored at step `j`, zero above the pivot). -/
structure QRState (N : ℕ) where
  M : Matrix (Fin N) (Fin N) QC
  V : Matrix (Fin N) (Fin N) QC

/-- **One elimination step** (Eqs. (G.9)–(G.12)) at the pivot `j`, on the grid of
spacing `2^{-t}`: the stored vector `v_* = x + s₀e₁`, the pivot column set to `-s₀e₁`, and each
later column `b ← b - round(c_b v_*)` with `β̂ = round(2/(v_*†v_*))`, `c_b = round(β̂ v_*†b)`, the
dot products accumulated exactly. A zero stored vector gives the identity. -/
def qrStep (t : ℕ) (st : QRState N) (j : Fin N) : QRState N :=
  let x : Fin N → QC := fun i => if j ≤ i then st.M i j else 0
  let s₀ : QC := rndC t (hhPhase t (st.M j j) * QC.ofQ (hhNu t x))
  let v : Fin N → QC := fun i => if i = j then x i + s₀ else x i
  let vv : ℚ := ∑ i, QC.normSq (v i)
  if vv = 0 then st else
    let β : ℚ := rndQ t (2 / vv)
    let c : Fin N → QC := fun b => rndC t (QC.ofQ β * ∑ i, star (v i) * st.M i b)
    { M := fun i b =>
        if b < j then st.M i b
        else if b = j then (if i = j then -s₀ else if j < i then 0 else st.M i b)
        else st.M i b - rndC t (c b * v i)
      V := fun i b => if b = j then v i else st.V i b }

/-- **The fixed-point Householder QR**: the steps at the pivots `0, …, N-1` in order. -/
def qrRun (t : ℕ) (M : Matrix (Fin N) (Fin N) QC) : QRState N :=
  (List.finRange N).foldl (qrStep t) ⟨M, 0⟩

/-- The comparison product `Q_H = H_1 ⋯ H_N` of Eq. (G.16) (`eq:housecomparisonproduct`): the
exact reflections about the stored vectors, in the order in which the steps apply them. -/
noncomputable def qH (V : Matrix (Fin N) (Fin N) QC) : Matrix (Fin N) (Fin N) ℂ :=
  ((List.finRange N).map fun j => refl fun i => QC.toC (V i j)).prod

end QR

end Householder

end LinearQuerySynthesis
