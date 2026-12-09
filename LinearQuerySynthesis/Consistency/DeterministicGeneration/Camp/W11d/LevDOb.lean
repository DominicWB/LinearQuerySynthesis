import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YRelOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.LevDT
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl

set_option autoImplicit false

/-!
# The operation count of the decoder template `levDY`

* `envB5`: the loop bounds of the bit-level decoder replaced by bounds `s` (labels), `L` (rounds), `m` (field
 bits), `L m` (registers), `A` (rows, table `2`), `B` (the size width `bS`), `R` (the pivot-count widths,
 table `4`), `e` (the register widths `e_{u+1}`, table `0`), `X` (`e_*`);
* `levDY_ob_envB5`: the exact count there (`ring`);
* **`levDY_ob_le`**: `ob levDY E [] ≤ obDY s L m A B R e X`, a sharp form linear in `L` (up to the power-sum
 bits `L²`), cubic in `A`, the field products `O(m²)` per bit and `O(m⁴)` for the inverses: the shape of
 `levBX_ob_le4`;
* `levDY_ypsz`: the size of the template (for `YP.ob_rel_nil`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

namespace DecY

open Gen RT GenS.DecT

/-- The environment with the loop bounds of the bit-level decoder replaced by bounds. -/
def envB5 (E : Env) (s L m A B R e X : ℕ) : Env :=
  { E with
    en := fun i => if i = 1 then s else if i = 7 then L * m else if i = 2 then L else if i = 3 then m
      else if i = 10 then B else if i = 4 then X else E.en i
    tnB := fun t => if t = 2 then A else if t = 4 then R else if t = 0 then e else E.tnB t }

set_option maxRecDepth 16384 in
/-- **The exact operation count of the decoder template** at the bounds of `envB5`. -/
theorem levDY_ob_envB5 (E : Env) (s L m A B R e X : ℕ) :
    levDY.ob (envB5 E s L m A B R e X) [] =
      18 * s * L ^ 2 * m * A + 3 * s * L ^ 2 + 69 * s * L * m ^ 2 * A ^ 2 + 138 * s * L * m ^ 2 * A +
      69 * s * L * m ^ 2 + s * L * m * A ^ 2 + 182 * s * L * m * A + 9 * s * L * m * e +
      99 * s * L * m + 67 * s * L * A + 127 * s * L + 69 * s * m ^ 2 * A ^ 2 + 138 * s * m ^ 2 * A +
      69 * s * m ^ 2 + s * m * A ^ 2 + 164 * s * m * A + 77 * s * m + 67 * s * A + 7 * s * B +
      142 * s + 28 * L ^ 2 * m * A + 96 * L * m ^ 4 * A + 96 * L * m ^ 4 + 48 * L * m ^ 3 * A ^ 3 +
      144 * L * m ^ 3 * A ^ 2 + 422 * L * m ^ 3 * A + 326 * L * m ^ 3 + 171 * L * m ^ 2 * A ^ 3 +
      461 * L * m ^ 2 * A ^ 2 + 577 * L * m ^ 2 * A + 259 * L * m ^ 2 + 230 * L * m * A ^ 3 +
      535 * L * m * A ^ 2 + 508 * L * m * A + 23 * L * m * e + 96 * L * m + 3 * L * A ^ 3 +
      4 * L * A ^ 2 * R + 52 * L * A ^ 2 + 12 * L * A * R + 325 * L * A + 8 * L * R + 344 * L +
      96 * m ^ 4 * A + 96 * m ^ 4 + 48 * m ^ 3 * A ^ 3 + 144 * m ^ 3 * A ^ 2 + 422 * m ^ 3 * A +
      326 * m ^ 3 + 171 * m ^ 2 * A ^ 3 + 461 * m ^ 2 * A ^ 2 + 577 * m ^ 2 * A + 259 * m ^ 2 +
      230 * m * A ^ 3 + 535 * m * A ^ 2 + 480 * m * A + 59 * m + 3 * A ^ 3 + 4 * A ^ 2 * R +
      52 * A ^ 2 + 12 * A * R + 325 * A + 19 * B + 8 * R + 12 * X + 396 := by
  simp only [levDY, wvY, d0Y, rdsY, roundY, bodyY, sY, zeroY, colsY, colY, colBY, isrY, geY, candY, npY,
    fsY, fdY, prY, rrY, ivY, nrY, srY, elY, nwY, pcY, apY, fnY, e2Y, zY, hY, dY, finY, fAY, fBY, fCY, cuY,
    fDY, fFY, euN, bnC, bnS, bRN, rtZ, rdZ, yE2B, yE2, pdL, rtI, nMT, nXT, oPRAt, oRRAt, oIvAt, oNRAt, oSrAt,
    oElAt, oNwAt, oRoAt, oFdAt, pMT, ivA, nST, nColT, oClT, oTT, oFnT, oE2T, oZT, oHT, bnI, caI, cmI, sA,
    YP.ob, YT.ob, AT.ob, G1.ob, GC.ob, NE.ob, NE.vb, ZE.ob, List.getD_cons_zero, List.getD_cons_succ,
    List.nil_append, List.cons_append, envB5]
  simp only [show (2 : ℕ) = 1 ↔ False by decide, show (3 : ℕ) = 1 ↔ False by decide,
    show (7 : ℕ) = 1 ↔ False by decide, show (2 : ℕ) = 7 ↔ False by decide,
    show (3 : ℕ) = 7 ↔ False by decide, show (3 : ℕ) = 2 ↔ False by decide,
    show (10 : ℕ) = 1 ↔ False by decide, show (10 : ℕ) = 7 ↔ False by decide,
    show (10 : ℕ) = 2 ↔ False by decide, show (10 : ℕ) = 3 ↔ False by decide,
    show (4 : ℕ) = 1 ↔ False by decide, show (4 : ℕ) = 7 ↔ False by decide,
    show (4 : ℕ) = 2 ↔ False by decide, show (4 : ℕ) = 3 ↔ False by decide,
    show (4 : ℕ) = 10 ↔ False by decide, show (0 : ℕ) = 2 ↔ False by decide,
    show (0 : ℕ) = 4 ↔ False by decide, ↓reduceIte]
  ring

/-- **The bound of the decoder's count**: `L + 1` rounds of `O((A+1)³ (m+1)⁴ + (s+1)(A+1)²(m+1)²)`, the
power-sum bits `(L+1)(s+1)(A+1)(m+1)` per round, the registers `(m+1)(s+1)(e+1)`, the pivot counts
`(A+1)² (R+1)`; the size `(s+1)(B+1)` and `e_*` once. -/
def obDY (s L m A B R e X : ℕ) : ℕ :=
  (L + 1) * (600 * ((A + 1) ^ 3 * (m + 1) ^ 4) + 200 * ((s + 1) * (A + 1) ^ 2 * (m + 1) ^ 2) +
      30 * ((L + 1) * (s + 1) * (A + 1) * (m + 1)) + 25 * ((m + 1) * (s + 1) * (e + 1)) +
      12 * ((A + 1) ^ 2 * (R + 1))) +
    20 * ((s + 1) * (B + 1)) + 12 * (X + 1)

/-- **The operations of the decoder template**, for bounds of its numbers and tables. -/
theorem levDY_ob_le {E : Env} {s L m A B R e X : ℕ} (h1 : E.en 1 ≤ s) (h2 : E.en 2 ≤ L) (h3 : E.en 3 ≤ m)
    (h7 : E.en 7 ≤ L * m) (h10 : E.en 10 ≤ B) (h4 : E.en 4 ≤ X) (hA : E.tnB 2 ≤ A) (hR : E.tnB 4 ≤ R)
    (he : E.tnB 0 ≤ e) : levDY.ob E [] ≤ obDY s L m A B R e X := by
  have hle : EnvLe E (envB5 E s L m A B R e X) := by
    refine ⟨fun i => ?_, fun t => ?_⟩
    · simp only [envB5]
      split_ifs with i1 i7 i2 i3 i10 i4
      · subst i1; exact h1
      · subst i7; exact h7
      · subst i2; exact h2
      · subst i3; exact h3
      · subst i10; exact h10
      · subst i4; exact h4
      · exact le_rfl
    · simp only [envB5]
      split_ifs with t2 t4 t0
      · subst t2; exact hA
      · subst t4; exact hR
      · subst t0; exact he
      · exact le_rfl
  have h := YP.ob_mono hle Bnd.nil levDY
  rw [levDY_ob_envB5] at h
  refine h.trans (Nat.le.intro (k :=
    12 * s * L ^ 2 * m * A + 30 * s * L ^ 2 * m + 30 * s * L ^ 2 * A + 27 * s * L ^ 2 +
    131 * s * L * m ^ 2 * A ^ 2 + 262 * s * L * m ^ 2 * A + 131 * s * L * m ^ 2 +
    399 * s * L * m * A ^ 2 + 678 * s * L * m * A + 16 * s * L * m * e + 386 * s * L * m +
    200 * s * L * A ^ 2 + 393 * s * L * A + 25 * s * L * e + 158 * s * L + 131 * s * m ^ 2 * A ^ 2 +
    262 * s * m ^ 2 * A + 131 * s * m ^ 2 + 399 * s * m * A ^ 2 + 666 * s * m * A + 25 * s * m * e +
    378 * s * m + 200 * s * A ^ 2 + 363 * s * A + 13 * s * B + 25 * s * e + 133 * s +
    2 * L ^ 2 * m * A + 30 * L ^ 2 * m + 30 * L ^ 2 * A + 30 * L ^ 2 + 600 * L * m ^ 4 * A ^ 3 +
    1800 * L * m ^ 4 * A ^ 2 + 1704 * L * m ^ 4 * A + 504 * L * m ^ 4 + 2352 * L * m ^ 3 * A ^ 3 +
    7056 * L * m ^ 3 * A ^ 2 + 6778 * L * m ^ 3 * A + 2074 * L * m ^ 3 + 3429 * L * m ^ 2 * A ^ 3 +
    10539 * L * m ^ 2 * A ^ 2 + 10623 * L * m ^ 2 * A + 3541 * L * m ^ 2 + 2170 * L * m * A ^ 3 +
    7065 * L * m * A ^ 2 + 7552 * L * m * A + 2 * L * m * e + 2789 * L * m + 597 * L * A ^ 3 +
    8 * L * A ^ 2 * R + 1960 * L * A ^ 2 + 12 * L * A * R + 1959 * L * A + 4 * L * R + 25 * L * e +
    553 * L + 600 * m ^ 4 * A ^ 3 + 1800 * m ^ 4 * A ^ 2 + 1704 * m ^ 4 * A + 504 * m ^ 4 +
    2352 * m ^ 3 * A ^ 3 + 7056 * m ^ 3 * A ^ 2 + 6778 * m ^ 3 * A + 2074 * m ^ 3 +
    3429 * m ^ 2 * A ^ 3 + 10539 * m ^ 2 * A ^ 2 + 10623 * m ^ 2 * A + 3541 * m ^ 2 +
    2170 * m * A ^ 3 + 7065 * m * A ^ 2 + 7550 * m * A + 25 * m * e + 2796 * m + 597 * A ^ 3 +
    8 * A ^ 2 * R + 1960 * A ^ 2 + 12 * A * R + 1929 * A + B + 4 * R + 25 * e + 503) ?_)
  unfold obDY
  ring

/-- The size of the decoder template. -/
theorem levDY_ypsz : ypsz levDY = 2266 := by decide +kernel

end DecY

end YGen

end Refined

end LinearQuerySynthesis
