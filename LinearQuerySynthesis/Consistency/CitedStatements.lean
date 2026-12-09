import LinearQuerySynthesis.Consistency.ColumnPrecision
import LinearQuerySynthesis.Consistency.RzGenEquiv
import LinearQuerySynthesis.Consistency.CitedSources
import LinearQuerySynthesis.Consistency.CitedMulAddArith
import LinearQuerySynthesis.Consistency.CitedAngleArith
import LinearQuerySynthesis.Consistency.CitedPublished
import LinearQuerySynthesis.Consistency.GateBoundRz
import LinearQuerySynthesis.Consistency.CitedBennettGate
import LinearQuerySynthesis.Consistency.CitedSlc
import LinearQuerySynthesis.Consistency.CitedMulAddMain
import LinearQuerySynthesis.Consistency.CitedU3
import LinearQuerySynthesis.Consistency.CitedU4
import LinearQuerySynthesis.Consistency.CitedU5
import LinearQuerySynthesis.Consistency.CitedU6
import LinearQuerySynthesis.Consistency.CitedU7

/-!
# Theorem F.1 published-statement interfaces and examples

Re-exports and verifies the statements connecting published hypotheses (`CitedSources`,
`CitedDefs`, `CitedPublished`, `CitedU3`–`CitedU7`) to the Theorem F.1 primitives and
`Elem.thm11_elementary_bit_ms_rz4` on standard Lean axioms.
-/

/-!
## Summary of imported proofs and named corollaries

* `CitedSlc`: `Gates.slcIn`, `Gates.exists_circ_of_slc`;
* `CitedMulAddArith`, `CitedMulAddMain`: `Sec6.MulAddProof.cwAdd_cwAdd_neg`, `exists_fwd`,
  `exists_bwd`, `exists_mulAdd`, `Sec6.mulAddCircuits`;
* `CitedAngleArith`, `CitedU4`, `CitedU3`: angle-word definitions, `angOut_lt`, `angW_binCode`,
  `acute_err`, `clip_err`, `exists_angle_circ`;
* `CitedU5`: `Sec6.FlagRotProof.rzSynthesis_of_rzSynth`;
* `CitedDefs`, `CitedU6`, `CitedU7`: `Cited.DawsonNielsen_Sec3`, `Cited.RankBigO`, `Cited.omegaQ`,
  `Cited.AVZ_Theorem_1_1`, `Cited.rzSynthWith_four_of_published` (and `'`), `Cited.rankBigO_three`,
  `Cited.rationalNineQuarters_of_published`.

This module keeps signature-pinning `example` declarations together with `Cited.rzGen_of_published`,
`Sec6.FlagRotProof.flagAngleArith`, the six Theorem F.1 endpoint examples, and the uniform
elementary gate-bound example. Named corollaries live in `CitedExplicit`, `CitedEndpointsRz`,
`CitedIntervalExplicit`, `CitedEndpoints`, and `CitedNineQuarters`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

/-! ## S. Shared definition: a straight-line Boolean circuit as a clean Appendix F circuit -/

namespace Gates

open SLC

/-- **The input assignment of a straight-line circuit read from qubits.** Input wire `t < k` of
the straight-line circuit holds the bit of the qubit `src t`, or `0` when `src t = none`. One qubit
may feed several wires (fan-out: this is how an `n`-bit two's complement word is sign-extended to
the word size of the let-program). -/
--
example {I : Type*} {k : ℕ} (src : Fin k → Option I) (x : I → Bool) : slcIn src x = (fun t =>
  if h : t < k then
    (match src ⟨t, h⟩ with
      | some i => if x i then 1 else 0
      | none => 0)
  else 0 : ℕ → ZMod 2) := rfl

/-- **Bennett's construction in the gate model of Appendix F** (shared by items 1 and 2, and usable
for any classical reversible step, for example a witness of `PhaseCircuits`).

For a well-formed straight-line circuit `gs` on `k` input wires (`SLCircuit.lean`), input qubits
`I`, output qubits `O` and `k + |gs|` work qubits: copy the inputs into the work wires (CNOT), run
the gates into clean wires (`X`, CNOT, Toffoli: `Elem.gateRC`), add the chosen wires `out o` into
the output qubits (CNOT), and undo. The circuit is well formed, has at most `2 |gs|` non-Clifford
gates (one Toffoli per `and` gate, twice), and on clean work maps
`|x, y, 0⟩ ↦ |x, y ⊕ f(x), 0⟩` with `f(x)_o = run (slcIn src x) k gs (out o)`.

Manuscript clause: `oracle_synthesis_10-12-26.tex:2055`, "The same registers can hold the loaded
arrays and the fixed-point arithmetic throughout the procedure. With reversible uncomputation,
this uses near-linear workspace". No hypothesis beyond well-formedness. -/
--
example {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {k : ℕ} {gs : List Gt} (hwf : WF k gs) (src : Fin k → Option I)
    (out : O → ℕ) (hout : ∀ o, out o < k + gs.length) : ∃ C : Circ (I ⊕ O ⊕ Fin (k + gs.length)),
      C.WF ∧ C.nonClifford ≤ 2 * gs.length ∧
      ∀ (x : I → Bool) (y : O → Bool),
        C.eval * ket (Sum.elim x (Sum.elim y (zeros (Fin (k + gs.length))))) =
          ket (Sum.elim x (Sum.elim
            (fun o => xor (y o) (decide (run (slcIn src x) k gs (out o) = 1)))
            (zeros (Fin (k + gs.length))))) :=
  exists_circ_of_slc hwf src out hout

end Gates

/-!  ## 3. The cited rotation synthesis, as published, and the package forms derived -/

namespace Cited

open Matrix Elem

/--
 **`Elem.RzGen` from the published statements**: the costed interface is equivalent to
`RzSynth`, so it
leaves the endpoints with `RzSynth`. Within the bare `Elem.RzGen` interface, `cost_le` carries no machine-time constraint; the
machine-level `IBC` hypotheses `Cited.VMW_Theorem_4_3_IBC` and `Cited.VMW_PolyTimeGen` on supplied
fixed-point matrix approximations (with dyadic-angle matrix conversion outside the charged run)
are defined and specialised in `Consistency/VMWPolyTimeGen.lean`.
-/
theorem rzGen_of_published (hV : VMW_Theorem_4_3) (hB : Boykin_Sec3) : Nonempty RzGen :=
  rzGen_of_rzSynth (rzSynth_of_published hV hB)

/-- **[sk] (Dawson and Nielsen), the length of Sec. 3, as published.** Definition 1:
"An instruction set `G` for a `d`-dimensional qudit is a finite set of quantum gates satisfying:
1. All gates `g ∈ G` are in `SU(d)` … 2. For each `g ∈ G` the inverse operation `g†` is also in
`G`. 3. `G` is a universal set for `SU(d)`, i.e., the group generated by `G` is dense in `SU(d)`.
This means that given any quantum gate `U ∈ SU(d)` and any accuracy `ε > 0` there exists a product
`S ≡ g_1 … g_m` of gates from `G` which is an `ε`-approximation to `U`." (`‖U - S‖ < ε` in operator
norm, lines 202-206.) Sec. 3: "`l_ε = O(ln^{ln 5/ln(3/2)}(1/ε))` … These are the desired
expressions for the length … the exponent in the first expression is `ln 5/ln(3/2) ≈ 3.97`"
(Section 3 of Dawson and Nielsen), for one qubit (`d = 2`).

Reading: `l_ε` is the length of the sequence the algorithm returns for every `U ∈ SU(2)`; the
`O(·)` is as `ε → 0`, with a constant depending on `G`. The time bound of Sec. 3 (exact arithmetic)
is not part of this proposition. This is the published statement that carries an exponent (at most
`4`); [vmw, Theorems 4.3 and 4.5] state `polylog(1/ε)` only, and the recursion parameters of
[vmw, Sec. 4.2.1 and Algorithm 1] (length `5^ℓ m`, `ε_ℓ = b ε_{ℓ-1}^{1.5}`) are in a proof, not
in a statement. -/
--
example : DawsonNielsen_Sec3 = (∀ G : Set (Matrix (ZMod 2) (ZMod 2) ℂ), G.Finite →
    (∀ g ∈ G, g ∈ specialUnitaryGroup (ZMod 2) ℂ) → (∀ g ∈ G, gᴴ ∈ G) →
    (∀ U ∈ specialUnitaryGroup (ZMod 2) ℂ, ∀ ε : ℝ, 0 < ε →
      ∃ l : List (Matrix (ZMod 2) (ZMod 2) ℂ), (∀ g ∈ l, g ∈ G) ∧ ‖U - l.prod‖ < ε) →
    ∃ (C ε₀ : ℝ), 0 < ε₀ ∧ ∀ U ∈ specialUnitaryGroup (ZMod 2) ℂ, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ l : List (Matrix (ZMod 2) (ZMod 2) ℂ), (∀ g ∈ l, g ∈ G) ∧
        (l.length : ℝ) ≤ C * Real.log (1 / ε) ^ (Real.log 5 / Real.log (3 / 2)) ∧
        ‖U - l.prod‖ < ε : Prop) := rfl

/--
**Rotation words of length `O((1 + log(1/η))⁴)` from the published statements** (the
word-length exponent of Eq. (`eq:synthesislength`), `oracle_synthesis_10-12-26.tex:1732`:
"`O((1+log(1/ξ))^{log 5/log(3/2)}) = O((1+log(1/ξ))^4)`"), in the form `Elem.RzSynthWith c 4`
consumed by `Elem.thm11_elementary_bit_ms_rz4`.

Derivation (the manuscript's step, to be stated there): the instruction set
`G = {iH, -iH, e^{-iπ/8} T, e^{iπ/8} T†}` lies in `SU(2)` and is closed under inverse; it is dense
in `SU(2)` without phase: a word of `H, T` (`Boykin_Sec3`) is a phase times the word of `G` of the
same length, two elements of `SU(2)` within `δ ≤ 1/4` up to a phase are within `3δ` up to a sign
(`Cited.su2_sign`, compiled), and `-1 = (iH)²`; `R_z(β) ∈ SU(2)`; a word of `G` is a phase times
the word of `H, T, T†` of the same length; `log(1/η) ≤ log₂(1/η) + 1` and
`log 5/log(3/2) ≤ 4` since `5 ≤ (3/2)⁴`; for `η ≥ ε₀` one word at accuracy `ε₀/2` serves.
-/
--
example (hD : DawsonNielsen_Sec3) (hB : Boykin_Sec3) : ∃ c : ℝ, RzSynthWith c 4 :=
  rzSynthWith_four_of_published hD hB

/-- The constant of `rzSynthWith_four_of_published` is nonnegative (the form taken by
`Elem.thm11_elementary_bit_ms_rz4`). -/
--
example (hD : DawsonNielsen_Sec3) (hB : Boykin_Sec3) : ∃ c : ℝ, 0 ≤ c ∧ RzSynthWith c 4 :=
  rzSynthWith_four_of_published' hD hB

/-!  ## 4. `RationalNineQuarters` from [amanovMatrixPolynomials], Theorem 1.1, as published -/

/-- **`R_ℚ(⟨k,k,k⟩) = O(k^τ)`**: for all large `k` the matrix multiplication tensor `⟨k,k,k⟩` has
a rational decomposition into at most `c k^τ` products (`Rational.Formula`,
`Rational.TensorIdentity`, which is exactly `⟨k,k,k⟩ = Σ_{t<r} u_t ⊗ v_t ⊗ w_t` with the third
factor indexed by the output entry `(i, j)`; the source's `⟨n,n,n⟩ = Σ E_ij ⊗ E_jk ⊗ E_ki` has it
transposed, which does not change the rank); since the tensor rank `R_ℚ` is the least such `r`,
`R_ℚ(⟨k,k,k⟩) ≤ c k^τ` is the existence of such a decomposition. -/
--
example (τ : ℝ) : RankBigO τ = (∃ (c : ℝ) (k₀ : ℕ), ∀ k : ℕ, k₀ ≤ k →
    ∃ (r : ℕ) (f : RandomSubcubic.Rational.Formula k r),
      (r : ℝ) ≤ c * (k : ℝ) ^ τ ∧ RandomSubcubic.Rational.TensorIdentity f : Prop) := rfl

/-- **The exponent of matrix multiplication over `ℚ`**, as defined in [amanovMatrixPolynomials],
Sec. 2.2: "`ω_F := inf{τ ∈ ℝ : R_F(⟨n,n,n⟩) = O(n^τ)}`", with the tensor rank `R_F(T)` "the least
integer `r ≥ 0` such that `T = Σ_{i=1}^r u_i ⊗ v_i ⊗ w_i`", at `F = ℚ`. -/
--
example : omegaQ = (sInf {τ : ℝ | RankBigO τ} : ℝ) := rfl

/-- **[amanovMatrixPolynomials], Theorem 1.1 at `F = ℚ`, as published**: "For every field `F`,
`ω_F ≤ 9/4`" (Theorem 1.1). -/
--
example : AVZ_Theorem_1_1 = (omegaQ ≤ 9 / 4 : Prop) := rfl

/-- The schoolbook formula (rank `k³`): the set of `omegaQ` is nonempty, so `omegaQ` is a genuine
infimum. -/
--
example : RankBigO 3 :=
  rankBigO_three

/-- **`RationalNineQuarters` from the published theorem** (`oracle_synthesis_10-12-26.tex:2755`,
"Such a `k` exists by the definition of the exponent in terms of exact tensor rank, taking a
slightly smaller exponent slack before choosing `k`"): an exponent `τ' < 9/4 + γ/2` of the set
(`rankBigO_three`, `exists_lt_of_csInf_lt`), a side `k ≥ max(2, k₀)` with `c k^{τ'} ≤ k^{9/4+γ}`
and `k² ≤ k^{9/4+γ}`, and padding with zero products to rank at least `k²`
(`Cited.formula_pad`). -/
--
example (h : AVZ_Theorem_1_1) : RandomSubcubic.Exponent.RationalNineQuarters :=
  rationalNineQuarters_of_published h

end Cited

namespace Sec6

open Matrix Gates

/-! ## 1. `MulAddCircuits` (Theorem F.1, `thm:columns`): a proof -/

namespace MulAddProof

/-- Subtracting what was added returns the accumulator (the bijection behind the in-place
update). -/
--
example (n : ℕ) (acc : CWord n → Bool) (u : ℤ × ℤ) : cwAdd n (cwAdd n acc u) (-u.1, -u.2) = acc :=
  cwAdd_cwAdd_neg n acc u

/-- **First pass**: `|x, y, acc; t; 0⟩ ↦ |x, y, acc; t ⊕ (acc ⊞ g(x,y)); 0⟩`. `Gates.exists_circ_of_slc`
for the compiled `fwdProg P` at word size `2n + 2` (`fwd_circ`), the six input words sign-extended
by fan-out, the outputs the low `n` wires of variables `6` and `7`. -/
--
example (n P : ℕ) : ∃ (w : ℕ) (C : Circ ((CWord n ⊕ CWord n ⊕ CWord n) ⊕ CWord n ⊕ Fin w)),
      C.WF ∧ C.nonClifford ≤ 2 * (2 + 240 * (n + 1) ^ 2) ∧
      w ≤ 12 * (n + 1) + (2 + 240 * (n + 1) ^ 2) ∧
      ∀ x y acc t : CWord n → Bool,
        C.eval * ket (Sum.elim (Sum.elim x (Sum.elim y acc)) (Sum.elim t (zeros (Fin w)))) =
          ket (Sum.elim (Sum.elim x (Sum.elim y acc))
            (Sum.elim (fun p => xor (t p) (cwAdd n acc (g n P x y) p)) (zeros (Fin w)))) :=
  exists_fwd n P

/-- **Second pass**: the same with `bwdProg P`, which adds `acc ⊞ (-g(x,y))`. -/
--
example (n P : ℕ) : ∃ (w : ℕ) (C : Circ ((CWord n ⊕ CWord n ⊕ CWord n) ⊕ CWord n ⊕ Fin w)),
      C.WF ∧ C.nonClifford ≤ 2 * (2 + 240 * (n + 1) ^ 2) ∧
      w ≤ 12 * (n + 1) + (2 + 240 * (n + 1) ^ 2) ∧
      ∀ x y acc t : CWord n → Bool,
        C.eval * ket (Sum.elim (Sum.elim x (Sum.elim y acc)) (Sum.elim t (zeros (Fin w)))) =
          ket (Sum.elim (Sum.elim x (Sum.elim y acc))
            (Sum.elim (fun p => xor (t p)
              (cwAdd n acc (-(g n P x y).1, -(g n P x y).2) p)) (zeros (Fin w)))) :=
  exists_bwd n P

/-- **The multiply–accumulate circuit, explicit.** For every word length `n` and every `P`: a
well-formed circuit on `x, y, acc` and `w ≤ 600 (n+1)²` work qubits with at most `1000 (n+1)²`
non-Clifford gates and `|x, y, acc, 0⟩ ↦ |x, y, acc ⊞ g(x,y), 0⟩`, `g = MulAddProof.g n P` the
exact complex product with each component divided by `2^P` and rounded down.

Construction: first pass into a fresh word `t`; second pass with the roles of `acc` and `t`
exchanged, which clears `acc` (`cwAdd_cwAdd_neg`); exchange `t` and `acc` by CNOTs.

Manuscript clause (`oracle_synthesis_10-12-26.tex:2055`): "For the products we use an exact
full-product reversible multiplier: schoolbook shift-and-add, with `b_mult` controlled additions into a
`2b_mult`-bit register for `b_mult`-bit operands, hence `O(b_mult²)` Toffolis; a complex product takes four real
products and two sums, is rounded once into the accumulator and is then uncomputed." -/
--
example (n P : ℕ) : ∃ (w : ℕ) (C : Circ (CWord n ⊕ CWord n ⊕ CWord n ⊕ Fin w)),
      C.WF ∧ C.nonClifford ≤ 1000 * (n + 1) ^ 2 ∧ w ≤ 600 * (n + 1) ^ 2 ∧
      ∀ x y acc : CWord n → Bool,
        C.eval * ket (Sum.elim x (Sum.elim y (Sum.elim acc (zeros (Fin w))))) =
          ket (Sum.elim x (Sum.elim y (Sum.elim (cwAdd n acc (g n P x y)) (zeros (Fin w))))) :=
  exists_mulAdd n P

end MulAddProof

/-- **`MulAddCircuits` holds** (item 1): the hypothesis of Theorem F.1 is a theorem, with
`c = 1000`, `e = 2`. -/
--
example : MulAddCircuits :=
  mulAddCircuits

/-!  ## 2. `FlagAngleArith`: a proof -/

namespace FlagAngleProof

open Exec FlagRotProof

/-- Extra fractional bits of the square roots. -/
--
example (m : ℕ) : tQ m = (m + 8 : ℕ) := rfl

/-- Resolution bits of the angle search (in turns). -/
--
example (m : ℕ) : bA m = (m + 7 : ℕ) := rfl

/-- Precision of the roots of the angle search. -/
--
example (m : ℕ) : precA m = (2 * m + 24 : ℕ) := rfl

/-- Fractional bits of the constant `2π`. -/
--
example (m : ℕ) : qPi m = (m + 4 : ℕ) := rfl

/-- The constant `⌊2π 2^q⌋` (an integer constant of the circuit; `π` to `q` bits is computable in
polynomial time, which the existence statement does not need). -/
--
example (m : ℕ) : twoPiNum m = (⌊2 * Real.pi * 2 ^ qPi m⌋₊ : ℕ) := rfl

/-- **From the floor residue `k` (in units of `2π/2^B`) to the `m`-bit radian word**: multiply by
`⌊2π 2^q⌋`, round to the nearest multiple of `2^{-m}`, and cap at the largest word. -/
--
example (m k : ℕ) : angOut m k = (min (2 ^ m - 1)
    ((k * twoPiNum m + 2 ^ (bA m + qPi m - m - 1)) / 2 ^ (bA m + qPi m - m)) : ℕ) := rfl

/-- The point `max(|X|,|Y|) + i min(|X|,|Y|)`, whose argument is the acute angle. -/
--
example (X Y : ℤ) : acutePt X Y = (⟨((max |X| |Y| : ℤ) : ℚ), ((min |X| |Y| : ℤ) : ℚ)⟩ : QC) := rfl

/-- The clipped modulus at scale `2^(P + t)`: `min(⌊2^t |X + iY|⌋, (3/4) 2^(P+t))`. -/
--
example (P m : ℕ) (X Y : ℤ) : sInt P m X Y =
    (min (Nat.sqrt ((X.natAbs ^ 2 + Y.natAbs ^ 2) * 4 ^ tQ m)) (3 * 2 ^ (P + tQ m - 2)) : ℕ) := rfl

/-- The cosine at the same scale: `⌊√(4^(P+t) - s²)⌋`. -/
--
example (P m : ℕ) (X Y : ℤ) : cInt P m X Y =
    (Nat.sqrt (4 ^ (P + tQ m) - sInt P m X Y ^ 2) : ℕ) := rfl

/-- The point `c + i s`, whose argument is the clipped angle up to the rounding of `c` and `s`. -/
--
example (P m : ℕ) (X Y : ℤ) : clipPt P m X Y =
    (⟨((cInt P m X Y : ℕ) : ℚ), ((sInt P m X Y : ℕ) : ℚ)⟩ : QC) := rfl

/-- The numerator of the acute-angle word (zero at the origin, as the manuscript sets it). -/
--
example (m : ℕ) (X Y : ℤ) : alNum m X Y =
    (if X = 0 ∧ Y = 0 then 0 else angOut m (angleFloor (precA m) (bA m) (acutePt X Y)) : ℕ) := rfl

/-- The numerator of the clipped-angle word. -/
--
example (P m : ℕ) (X Y : ℤ) : thNum P m X Y =
    (angOut m (angleFloor (precA m) (bA m) (clipPt P m X Y)) : ℕ) := rfl

--
example (m k : ℕ) : angOut m k < 2 ^ m :=
  angOut_lt m k

/-- An `m`-bit word read as an angle. -/
--
example {m v : ℕ} (hv : v < 2 ^ m) : angW m (binCode m v) = (v : ℝ) / 2 ^ m :=
  angW_binCode hv

/-- **The acute angle is computed to `2^{-m}`** (pure arithmetic and analysis; uses
`angleFloor_arg`, `Complex.arg_of_re_nonneg` and the error budget
`2π/2^(m+7) + E + 2^{-(m+4)} + 2^{-(m+1)} ≤ 2^{-m}`).

Manuscript clause (Appendix F.1, following `eq:columnflagunitary`): computes the acute angle
`arcsin(min{|a_re|,|a_im|}/|a_re + i a_im|)` from rescaled dyadic components to precision `2^{-m}`. -/
--
example (P m : ℕ) (X Y : ℤ) :
    |(alNum m X Y : ℝ) / 2 ^ m - acuteAngle (⟨(X : ℝ) / 2 ^ P, (Y : ℝ) / 2 ^ P⟩ : ℂ)| ≤
      1 / 2 ^ m :=
  acute_err P m X Y

/-- **The clipped angle is computed to `2^{-m}`** (uses `sqrt_step`, `abs_arcsin_sub_le`,
`angleFloor_arg`). Manuscript clause (Appendix F.1, following `eq:columnflagunitary`): computes the clipped angle
`θ := arcsin min{|a_re + i a_im|, 3/4}` to precision `2^{-m}` using the `3/4` amplitude clip. -/
--
example (P m : ℕ) (X Y : ℤ) :
    |(thNum P m X Y : ℝ) / 2 ^ m - clipAngle (⟨(X : ℝ) / 2 ^ P, (Y : ℝ) / 2 ^ P⟩ : ℂ)| ≤
      1 / 2 ^ m :=
  clip_err P m X Y

/-- **The angle circuit, explicit.** For every `P` and `m` a clean reversible circuit writes the
words of `alNum`, `thNum` and the order bit, with non-Clifford count and scratch polynomial in
`P + m + 1`.

Construction: one let-program at word size `W = O(P + m²)` on the two sign-extended input words:
`|X|`, `|Y|`, the order bit (`geZ`), maximum and minimum (multiplexed by the order bit), the angle
block `AngC.Ang` on `(max, min)`, the square root block `SqC.Sq` on `(X² + Y²) 4^t`, the clip, the
square root block on `4^Q - s²`, the angle block on `(c, s)`, and the two output words
(`angOut` as one multiplication, one addition, one shift and a `geZ`-multiplexed cap); values by
`SqC.SIn.sqrt_val` and `AngC.AIn.floor_val`, ranges by `SqC.MO_sq` and `AngC.AIn.allIn`, size by
`SqC.letsSize_Sq` and `AngC.letsSize_Ang`; then `Gates.exists_circ_of_slc`. -/
--
example : ∃ (c : ℝ) (e : ℕ), ∀ (P m : ℕ), ∃ (w : ℕ)
        (A : Circ (CWord (P + 2) ⊕ (((Fin m ⊕ Fin m) ⊕ Unit) ⊕ Fin w))),
      A.WF ∧ (A.nonClifford : ℝ) ≤ c * ((P : ℝ) + m + 1) ^ e ∧
      (w : ℝ) ≤ c * ((P : ℝ) + m + 1) ^ e ∧
      ∀ x : CWord (P + 2) → Bool, A.eval * ket (Sum.elim x (zeros _)) =
        ket (Sum.elim x (Sum.elim (Sum.elim
          (Sum.elim (binCode m (alNum m (cwInt x).1 (cwInt x).2))
            (binCode m (thNum P m (cwInt x).1 (cwInt x).2)))
          fun _ => decide (|(cwInt x).1| < |(cwInt x).2|)) (zeros (Fin w)))) :=
  exists_angle_circ

end FlagAngleProof

namespace FlagRotProof

open FlagAngleProof

/--  **`FlagAngleArith` holds**. -/
theorem flagAngleArith : FlagAngleArith := by
  obtain ⟨c, e, h⟩ := exists_angle_circ
  refine ⟨c, e, fun P m => ?_⟩
  obtain ⟨w, A, hwf, hnc, hw, hsem⟩ := h P m
  refine ⟨w, A, fun x => binCode m (alNum m (cwInt x).1 (cwInt x).2),
    fun x => binCode m (thNum P m (cwInt x).1 (cwInt x).2), hwf, hnc, hw, fun x => ?_, fun x => ?_,
    hsem⟩
  · have hlt : alNum m (cwInt x).1 (cwInt x).2 < 2 ^ m := by
      unfold alNum
      split_ifs
      · exact Nat.two_pow_pos m
      · exact angOut_lt m _
    rw [angW_binCode hlt]
    exact acute_err P m _ _
  · have hlt : thNum P m (cwInt x).1 (cwInt x).2 < 2 ^ m := angOut_lt m _
    show |angW m (binCode m (thNum P m (cwInt x).1 (cwInt x).2)) - _| ≤ _
    rw [angW_binCode hlt]
    exact clip_err P m _ _

/-- **`RzSynthesis` (gate model of Appendix F) from `Elem.RzSynth`**: the word of `H, T, T†` as a
circuit on one wire; the two one-qubit conventions (`ZMod 2` and `Bool`) agree entrywise and the
operator norm is invariant under the relabelling; the non-Clifford count is at most the length. -/
--
example (h : Elem.RzSynth) : RzSynthesis :=
  rzSynthesis_of_rzSynth h

end FlagRotProof

/-! ## Endpoints: Theorem F.1 examples from the two published statements (four distinct applications; the final two `example` declarations repeat the first two ordinary-primitive applications as aliases; named corollaries are in `CitedEndpoints.lean`) -/

section Endpoints

variable (hV : Cited.VMW_Theorem_4_3) (hB : Cited.Boykin_Sec3)

example := labelled_columns_one_event_of_primitives mulAddCircuits FlagRotProof.flagAngleArith
  (FlagRotProof.rzSynthesis_of_rzSynth (Cited.rzSynth_of_published hV hB))
example := labelled_columns_main_of_primitives mulAddCircuits FlagRotProof.flagAngleArith
  (FlagRotProof.rzSynthesis_of_rzSynth (Cited.rzSynth_of_published hV hB))
example := labelled_columns_one_event_of_primitives_lin mulAddCircuits FlagRotProof.flagAngleArith
  (FlagRotProof.rzSynthesis_of_rzSynth (Cited.rzSynth_of_published hV hB))
example := labelled_columns_main_of_primitives_lin mulAddCircuits FlagRotProof.flagAngleArith
  (FlagRotProof.rzSynthesis_of_rzSynth (Cited.rzSynth_of_published hV hB))
example := labelled_columns_one_event_of_primitives mulAddCircuits
  FlagRotProof.flagAngleArith
  (FlagRotProof.rzSynthesis_of_rzSynth (Cited.rzSynth_of_published hV hB))
example := labelled_columns_main_of_primitives mulAddCircuits FlagRotProof.flagAngleArith
  (FlagRotProof.rzSynthesis_of_rzSynth (Cited.rzSynth_of_published hV hB))

end Endpoints

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- Uniform Eq. (`eq:elementarygatebound`) from the two published statements: one constant `c ≥ 0`
of `Cited.rzSynthWith_four_of_published'` serves `Elem.thm11_elementary_bit_ms_rz4` at every `n, p`. -/
example (hD : Cited.DawsonNielsen_Sec3) (hB : Cited.Boykin_Sec3) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (Elem.EOp Unit 1 (Elem.CW Wr (Elem.Kq n p) (Elem.Aq n))))
      (dW : Fin n ↪ Elem.CW Wr (Elem.Kq n p) (Elem.Aq n))
      (nIn Wd : ℕ) (eIn : Fin nIn ≃ Elem.Aq n ⊕ Wr)
      (adC : List SLC.Gt) (adO : Fin (Elem.awq n p) → ℕ),
      Elem.EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧
      Fintype.card (Elem.CW Wr (Elem.Kq n p) (Elem.Aq n)) ≤ Elem.widthE n p ∧
      Elem.EOps.gates ops ≤ 11000000000 * (⌈256 * c⌉₊ + 1) *
        ((Prm.J n + 1) * ((Prm.J n + 1) * Elem.XE n p + Elem.XE n p ^ 2)) * Elem.bE n p ^ 4 ∧
      nIn ≤ Elem.widthE n p ∧ Wd = Elem.awq n p + 1 ∧ SLC.WF (nIn * Wd) adC ∧
      adC.length ≤ Elem.convG nIn Wd ∧
      ∀ U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (SLC.WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            SLC.run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((Elem.EOps.eval (Elem.qWord (Elem.qOracle n p Wd eIn adC adO Uin)) ops).submatrix
              (Elem.dataSplit dW).symm (Elem.dataSplit dW).symm * basisEmb fun u : Fin (2 ^ n) =>
                (u, (0 : {x : Elem.CW Wr (Elem.Kq n p) (Elem.Aq n) // ∀ j, dW j ≠ x} → ZMod 2)))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨c, hc, h⟩ := Cited.rzSynthWith_four_of_published' hD hB
  exact ⟨c, hc, fun n p => Elem.thm11_elementary_bit_ms_rz4 h le_rfl n p⟩

end Sec6

end LinearQuerySynthesis
