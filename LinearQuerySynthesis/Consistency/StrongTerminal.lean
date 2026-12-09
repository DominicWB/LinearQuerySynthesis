import LinearQuerySynthesis.Consistency.FlaggedTermF

/-! # Theorem J.1, flagged terminal bounds: stronger forms without `1 <= d`, `0 <= e` -/

/-!
* `hd1: 1 ≤ d` of `termCF_boundR`, `termCF_bound`, `termCF_boundR_26`, `termCF_bound_26` is the instance
  `[NeZero d]` the statements already carry (`NeZero.pos d`, as `termCF_cutoff` uses it).
* `he: 0 ≤ e` of `termCF_bound`, `termCF_bound_26` follows from `hUe: ‖U' - U‖ ≤ e`.

Each `_strong` theorem drops these; the integrated statements are the corollaries `_of_strong`, checked equal
to them by elaboration.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis.FreeTerminalF

open Matrix RandomSubcubic

section Bound

variable {T : Type*} [DecidableEq T] {d L K₁ KW Q : ℕ} [NeZero d] [NeZero Q] {B : ℕ} [NeZero B]
  (F : PrepFam KW Q B)

/-- `termCF_boundR` without `1 ≤ d` (the instance `NeZero d`). -/
theorem termCF_boundR_strong (q : ℕ) (hq : Real.pi * Real.sqrt d / 2 ≤ q)
    {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) (hKT : 2 * d ≤ 2 ^ K₁)
    {rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)}
    (hv : ∀ j, (rt (Sum.inl j)).Valid Q B) {ν : ℝ} (hν : 0 ≤ ν)
    (hacc : ∀ j, ∑ i, ‖recAmp Q B (rt (Sum.inl j)) (Sum.inl i) - U i j / 2‖ ^ 2 ≤ ν ^ 2)
    {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))ᴴ *
        (termCF F (FixedTerminal.atten d q) t₁ t₂ q).evalW (termWordRF F rt t₁ t₂) *
        tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) - U‖ ≤ ampLip q * ν :=
  termCF_boundR F (NeZero.pos d) q hq hU hKT hv hν hacc ht

/-- `termCF_bound` without `1 ≤ d` (the instance `NeZero d`) and without `0 ≤ e` (from `hUe`). -/
theorem termCF_bound_strong (q : ℕ) (hq : Real.pi * Real.sqrt d / 2 ≤ q)
    {U U' : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) {e : ℝ} (he1 : e ≤ 1) (hUe : ‖U' - U‖ ≤ e)
    {δ : ℝ} (hδ : 0 < δ) (hKT : 2 * d ≤ 2 ^ K₁) (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q)
    (hBB : 2 * Real.pi / δ ≤ B) {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))ᴴ *
        (termCF F (FixedTerminal.atten d q) t₁ t₂ q).evalW (termWordF F U' t₁ t₂) *
        tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) - U‖ ≤
      ampLip q * (δ + e / 2) :=
  termCF_bound F (NeZero.pos d) q hq hU ((norm_nonneg _).trans hUe) he1 hUe hδ hKT hQ hBB ht

theorem termCF_boundR_of_strong (_hd1 : 1 ≤ d) (q : ℕ) (hq : Real.pi * Real.sqrt d / 2 ≤ q)
    {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) (hKT : 2 * d ≤ 2 ^ K₁)
    {rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)}
    (hv : ∀ j, (rt (Sum.inl j)).Valid Q B) {ν : ℝ} (hν : 0 ≤ ν)
    (hacc : ∀ j, ∑ i, ‖recAmp Q B (rt (Sum.inl j)) (Sum.inl i) - U i j / 2‖ ^ 2 ≤ ν ^ 2)
    {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))ᴴ *
        (termCF F (FixedTerminal.atten d q) t₁ t₂ q).evalW (termWordRF F rt t₁ t₂) *
        tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) - U‖ ≤ ampLip q * ν :=
  termCF_boundR_strong F q hq hU hKT hv hν hacc ht

theorem termCF_bound_of_strong (_hd1 : 1 ≤ d) (q : ℕ) (hq : Real.pi * Real.sqrt d / 2 ≤ q)
    {U U' : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) {e : ℝ} (_he : 0 ≤ e) (he1 : e ≤ 1) (hUe : ‖U' - U‖ ≤ e)
    {δ : ℝ} (hδ : 0 < δ) (hKT : 2 * d ≤ 2 ^ K₁) (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q)
    (hBB : 2 * Real.pi / δ ≤ B) {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))ᴴ *
        (termCF F (FixedTerminal.atten d q) t₁ t₂ q).evalW (termWordF F U' t₁ t₂) *
        tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) - U‖ ≤
      ampLip q * (δ + e / 2) :=
  termCF_bound_strong F q hq hU he1 hUe hδ hKT hQ hBB ht

example : @termCF_boundR_of_strong = @termCF_boundR := rfl
example : @termCF_bound_of_strong = @termCF_bound := rfl

end Bound

section Package

variable {T : Type*} {d L K₁ KW Q B : ℕ} [NeZero d] [NeZero Q] (F : PrepFam KW Q B)

variable [DecidableEq T] [NeZero B]

/-- `termCF_boundR_26` without `1 ≤ d` (the instance `NeZero d`). -/
theorem termCF_boundR_26_strong (hd : d < 256) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) (hKT : 2 * d ≤ 2 ^ K₁)
    {rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)}
    (hv : ∀ j, (rt (Sum.inl j)).Valid Q B) {ν : ℝ} (hν : 0 ≤ ν)
    (hacc : ∀ j, ∑ i, ‖recAmp Q B (rt (Sum.inl j)) (Sum.inl i) - U i j / 2‖ ^ 2 ≤ ν ^ 2)
    {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))ᴴ *
        (LinearQuerySynthesis.termCF F t₁ t₂ 26).evalW (termWordRF F rt t₁ t₂) *
        tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) - U‖ ≤ ampLip 26 * ν :=
  termCF_boundR_26 F (NeZero.pos d) hd hU hKT hv hν hacc ht

/-- `termCF_bound_26` without `1 ≤ d` (the instance `NeZero d`) and without `0 ≤ e` (from `hUe`). -/
theorem termCF_bound_26_strong (hd : d < 256) {U U' : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) {e : ℝ} (he1 : e ≤ 1) (hUe : ‖U' - U‖ ≤ e)
    {δ : ℝ} (hδ : 0 < δ) (hKT : 2 * d ≤ 2 ^ K₁) (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q)
    (hBB : 2 * Real.pi / δ ≤ B) {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))ᴴ *
        (LinearQuerySynthesis.termCF F t₁ t₂ 26).evalW (termWordF F U' t₁ t₂) *
        tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) - U‖ ≤
      ampLip 26 * (δ + e / 2) :=
  termCF_bound_26 F (NeZero.pos d) hd hU ((norm_nonneg _).trans hUe) he1 hUe hδ hKT hQ hBB ht

theorem termCF_boundR_26_of_strong (_hd1 : 1 ≤ d) (hd : d < 256) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) (hKT : 2 * d ≤ 2 ^ K₁)
    {rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)}
    (hv : ∀ j, (rt (Sum.inl j)).Valid Q B) {ν : ℝ} (hν : 0 ≤ ν)
    (hacc : ∀ j, ∑ i, ‖recAmp Q B (rt (Sum.inl j)) (Sum.inl i) - U i j / 2‖ ^ 2 ≤ ν ^ 2)
    {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))ᴴ *
        (LinearQuerySynthesis.termCF F t₁ t₂ 26).evalW (termWordRF F rt t₁ t₂) *
        tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) - U‖ ≤ ampLip 26 * ν :=
  termCF_boundR_26_strong F hd hU hKT hv hν hacc ht

theorem termCF_bound_26_of_strong (_hd1 : 1 ≤ d) (hd : d < 256) {U U' : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) {e : ℝ} (_he : 0 ≤ e) (he1 : e ≤ 1) (hUe : ‖U' - U‖ ≤ e)
    {δ : ℝ} (hδ : 0 < δ) (hKT : 2 * d ≤ 2 ^ K₁) (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q)
    (hBB : 2 * Real.pi / δ ≤ B) {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))ᴴ *
        (LinearQuerySynthesis.termCF F t₁ t₂ 26).evalW (termWordF F U' t₁ t₂) *
        tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) - U‖ ≤
      ampLip 26 * (δ + e / 2) :=
  termCF_bound_26_strong F hd hU he1 hUe hδ hKT hQ hBB ht

example : @termCF_boundR_26_of_strong = @termCF_boundR_26 := rfl
example : @termCF_bound_26_of_strong = @termCF_bound_26 := rfl

end Package

end LinearQuerySynthesis.FreeTerminalF
