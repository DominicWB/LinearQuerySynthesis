import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9a.K1Rows
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.OracleA

-- Amplitude companion evaluator and wire oracle definitions (`CampW9a.K1Rows`).

/-!
# The amplitude companion of the evaluator and the new wire oracle

The words of the new oracle are `CoefA.cwA ρ z` for the evaluator's record `ρ` of a label and that
label's amplitude `z`: the evaluator keeps its records (`Bin.qTreeB`, unchanged, residues included
as a proof-only index), and a companion tree `qAmpB`, built by the same recursion, keeps the
amplitudes whose phases the manuscript encodes (H.4, `oracle_synthesis_10-12-26.tex:2588`, l.2675):
the terminal entries `Uq i j` (`Exec.termRecsQ`: residue `angleIdx (Uq i j)`) and the conjugated
column entries `star g̃` (`Exec.colPhQ`: residue `angleIdx (star g̃)`); `0` (unit phase `1`) on the
kept-mass, failure and row records (residue `0`).

Imported from `LinearQuerySynthesis/Consistency/Generation/Camp/D9/OracleA.lean`:
* `StageAmp`, `AmpTree`, `termAmpQ`, `colAmpsQB`, `qAmpOutB`, `qAmpB`, `wordA₁`, `wordA₂`,
  `termWordRA`, `stageWordRA`, `OWA.termWA`, `OWA.stageWA`, `OWA.wordWA`, `OWA.wordAtA`,
  `OWA.oracleBitWireA`, and `AmpGoodT`.

Proved locally in this module:
* `ampOK_ampRecs`, `ampOK_term`, `ampOK_col`, **`qAmpB_ok`**, and **`qAmp_ok`**: every record of
  a nonempty interval has its residue within `θ_B = π/2^{b_B} + 2(b_B-1)π·28·2^{-prec}` of its
  amplitude's phase (`thetaB_le`);
* `oracleBitWireA_rowperm`: row-permutation compatibility of `OWA.oracleBitWireA`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker


namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix Exec CoefA


section Amp

variable (L nR : ℕ)


end Amp

section AmpDefs

variable {L nR : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]


end AmpDefs

/-!
 ### The evaluator records carry the companion phases

The companion `qAmpB` follows the recursion of `qTreeB`, so the two trees are compared node by node:

* `lensAux_zero_mass`: a label of mass `0` gets an empty interval, for every scan order and every
  running mass (no sign condition on the other masses; the failure mass `1 - ∑ m` of `ampRecs` may be
  negative for an arbitrary supplied matrix);
* `ampOK_ampRecs`: records `ampRecs` are within `θ` of amplitudes `am` when the failure amplitude is
  `0` and every success label has mass `0` or its residue within `θ` of the amplitude's phase;
* `ampOK_term`, `ampOK_col`: the terminal and column records (`Exec.termRecsQ`, `colRecsQB`) against
  `termAmpQ`, `colAmpsQB`, by `Exec.angleIdx_err` (nonzero amplitudes) and `lensAux_zero_mass`
  (zero amplitudes: their mass is `0`);
* **`qAmpB_ok`**: `AmpGoodT` along the whole tree, for every selector, code family, schedule and
  supplied matrix (no hypothesis on the matrix), at every resolution `2^{b_B}` and angle precision
  with the hypotheses of `Exec.angleIdx_err`.
-/

section AmpProof

theorem lensAux_zero_mass {X : Type*} [DecidableEq X] {Q : ℕ} {m : X → ℚ} {x : X} (hx : m x = 0) :
    ∀ (ys : List X) (acc : ℚ), lensAux Q m ys acc x = 0
  | [], _ => rfl
  | y :: ys, acc => by
    simp only [lensAux]
    split_ifs with h
    · subst h
      rw [hx, add_zero, Nat.sub_self]
    · exact lensAux_zero_mass hx ys _

theorem uA_zero' : CoefA.uA 0 = 1 := by simp [CoefA.uA]

theorem uA_ne' {z : QC} (hz : z ≠ 0) :
    CoefA.uA z = QC.toC z / ((‖QC.toC z‖ : ℝ) : ℂ) := by
  simp only [CoefA.uA, hz, ↓reduceIte]

theorem binPhase_uA_zero (B : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) :
    ‖LinearQuerySynthesis.binPhase B ((0 : ℕ) : ℤ) - CoefA.uA 0‖ ≤ θ := by
  rw [uA_zero', Nat.cast_zero, binPhase_zero, sub_self, norm_zero]
  exact hθ

/-- **Records from masses and residues against amplitudes.** -/
theorem ampOK_ampRecs {ι : Type*} [Fintype ι] [DecidableEq ι] {Q B : ℕ} {xs : List (ι ⊕ Unit)}
    {mass : ι → ℚ} {ph : ι → ℕ} {am : ι ⊕ Unit → QC} {θ : ℝ} (hθ : 0 ≤ θ)
    (hfail : am (Sum.inr ()) = 0)
    (hlab : ∀ i, mass i = 0 ∨
      ‖LinearQuerySynthesis.binPhase B ((ph i : ℕ) : ℤ) - CoefA.uA (am (Sum.inl i))‖ ≤ θ) :
    CoefA.AmpOK B (ampRecs Q xs mass ph) am θ := by
  intro x hx
  rcases x with i | ⟨⟩
  · rcases hlab i with h | h
    · exfalso
      have h0 : (ampRecs Q xs mass ph).len (Sum.inl i) = 0 :=
        lensAux_zero_mass (Q := Q) (m := Sum.elim mass fun _ => 1 - ∑ i, mass i) (x := Sum.inl i) h
          xs 0
      omega
    · exact h
  · show ‖LinearQuerySynthesis.binPhase B ((0 : ℕ) : ℤ) - CoefA.uA (am (Sum.inr ()))‖ ≤ θ
    rw [hfail]
    exact binPhase_uA_zero B θ hθ

variable {L nR : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]

/-- **The terminal records against the terminal amplitudes.** -/
theorem ampOK_term {d Q prec bB : ℕ} (hprec : 7 ≤ prec) (hbB : 1 ≤ bB)
    (hbε : (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) ≤ Real.pi / 8)
    (hε1 : 28 * (1 / 2 : ℝ) ^ prec ≤ 1 / 2) (Uq : Matrix (Fin d) (Fin d) QC) (c : Fin d ⊕ Fin L) :
    CoefA.AmpOK (2 ^ bB) (termRecsQ (L := L) Q prec bB Uq c) (termAmpQ Uq c)
      (Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec))) := by
  have hθ : 0 ≤ Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) := by
    have := Real.pi_pos
    positivity
  rcases c with j | l
  · refine ampOK_ampRecs (Q := Q) (xs := labelsOf (List.finRange d))
      (mass := fun i => QC.normSq (Uq i j) / 4) (ph := fun i => angleIdx prec bB (Uq i j))
      (am := Sum.elim (fun i => Uq i j) fun _ => 0) hθ rfl fun i => ?_
    by_cases hz : Uq i j = 0
    · left
      simp [hz, QC.normSq]
    · right
      show ‖LinearQuerySynthesis.binPhase (2 ^ bB) ((angleIdx prec bB (Uq i j) : ℕ) : ℤ) -
        CoefA.uA (Uq i j)‖ ≤ _
      rw [uA_ne' hz]
      exact angleIdx_err hprec hbB hz hbε hε1
  · exact ampOK_ampRecs (Q := Q) (xs := labelsOf (List.finRange d)) (mass := fun _ => 0)
      (ph := fun _ => 0) (am := fun _ => 0) hθ rfl fun _ => Or.inl rfl

/-- **The column records against the column amplitudes** (for `V` and, applied to `Vᴴ`, for
`V†`). -/
theorem ampOK_col {k s Q prec bB bR bZ : ℕ} (hprec : 7 ≤ prec) (hbB : 1 ≤ bB)
    (hbε : (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) ≤ Real.pi / 8)
    (hε1 : 28 * (1 / 2 : ℝ) ^ prec ≤ 1 / 2) (Kc : Code 𝔽 s nR)
    (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (x : (Fin k ⊕ Fin s) ⊕ Fin L)
    (z : BGrid L nR) :
    CoefA.AmpOK (2 ^ bB) (colRecsQB Q prec bB bR bZ Kc Vq x z) (colAmpsQB bR bZ Kc Vq x z)
      (Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec))) := by
  have hθ : 0 ≤ Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) := by
    have := Real.pi_pos
    positivity
  rcases x with (b | i) | l
  · exact ampOK_ampRecs (Q := Q) (xs := colLabels L k) (mass := keptMass b) (ph := fun _ => 0)
      (am := fun _ => 0) hθ rfl fun _ => Or.inr (binPhase_uA_zero _ _ hθ)
  · refine ampOK_ampRecs (Q := Q) (xs := colLabels L k)
      (mass := colMassQ bR (phaseQB bZ Kc z) (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get))
        (QArr.ofMat Vq.toBlocks₂₁) i)
      (ph := colPhQ prec bB bR (phaseQB bZ Kc z) (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get))
        (QArr.ofMat Vq.toBlocks₂₁) i)
      (am := Sum.elim (fun ma => if (ma.1 : ℕ) = 0 then 0 else
        star ((colRow bR (phaseQB bZ Kc z) (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get))
          (QArr.ofMat Vq.toBlocks₂₁) i ma.1).get 0 ma.2)) (fun _ => 0)) hθ rfl fun ma => ?_
    by_cases h0 : (ma.1 : ℕ) = 0
    · right
      simp only [colPhQ, h0, ↓reduceIte, Sum.elim_inl]
      exact binPhase_uA_zero _ _ hθ
    · simp only [colMassQ, colPhQ, h0, ↓reduceIte, Sum.elim_inl]
      generalize (colRow bR (phaseQB bZ Kc z) (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get))
        (QArr.ofMat Vq.toBlocks₂₁) i ma.1).get 0 ma.2 = g
      by_cases hg : g = 0
      · left
        subst hg
        simp [QC.normSq]
      · right
        have hsg : star g ≠ 0 := by
          intro h
          apply hg
          have h1 := congrArg QC.re h
          have h2 := congrArg QC.im h
          simp only [QC.star_re, QC.star_im, QC.zero_re, QC.zero_im, neg_eq_zero] at h1 h2
          exact QC.ext h1 h2
        rw [uA_ne' hsg]
        exact angleIdx_err hprec hbB hsg hbε hε1
  · exact ampOK_ampRecs (Q := Q) (xs := colLabels L k) (mass := fun _ => 0) (ph := fun _ => 0)
      (am := fun _ => 0) hθ rfl fun _ => Or.inl rfl

/-- **The records of the evaluator are within `θ_B` of the phases of its amplitude companion**
along the whole tree (`qAmpB_ok`): for every selector, code family, schedule and supplied
matrix, at the resolution `2^{b_B}` with the hypotheses of `Exec.angleIdx_err`. -/
theorem qAmpB_ok (sel : RowSelector) {Q prec bB bR bZ Dτ : ℕ} (Kf : (s : ℕ) → Code 𝔽 s nR)
    {d₀ : ℕ} (hd0 : 1 ≤ d₀) (s : ℕ → ℕ) (hprec : 7 ≤ prec) (hbB : 1 ≤ bB)
    (hbε : (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) ≤ Real.pi / 8)
    (hε1 : 28 * (1 / 2 : ℝ) ^ prec ≤ 1 / 2) :
    ∀ (i : ℕ) (Uq : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) QC),
      AmpGoodT (2 ^ bB) (Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)))
        i (qTreeB (L := L) sel Q prec bB bR bZ Dτ Kf d₀ hd0 s i Uq)
        (qAmpB (L := L) sel bR bZ Dτ Kf d₀ hd0 s i Uq)
  | 0, Uq => fun c => ampOK_term hprec hbB hbε hε1 Uq c
  | i + 1, Uq =>
    ⟨fun x z =>
      ⟨ampOK_col hprec hbB hbε hε1 (Kf (s (i + 1)))
          (permRowsQ (sel.perm (Uq.submatrix finSumFinEquiv finSumFinEquiv)
            (Sum.inl ⟨0, dimR_pos s hd0 i⟩)) (Uq.submatrix finSumFinEquiv finSumFinEquiv)) x z,
        ampOK_col hprec hbB hbε hε1 (Kf (s (i + 1)))
          (permRowsQ (sel.perm (Uq.submatrix finSumFinEquiv finSumFinEquiv)
            (Sum.inl ⟨0, dimR_pos s hd0 i⟩)) (Uq.submatrix finSumFinEquiv finSumFinEquiv))ᴴ x z⟩,
      fun z => qAmpB_ok sel Kf hd0 s hprec hbB hbε hε1 i
        (childQB (Uq.submatrix finSumFinEquiv finSumFinEquiv)
          (sel.perm (Uq.submatrix finSumFinEquiv finSumFinEquiv) (Sum.inl ⟨0, dimR_pos s hd0 i⟩))
          (Kf (s (i + 1))) (Dτ + 5 * (i + 1)) z).get⟩

end AmpProof

namespace PrmB

variable (n p : ℕ)


/--
 **The records of the evaluator carry the phases of the companion's
amplitudes** within `θ_B`: on every record of a nonempty interval of every node, the residue is
`angleIdx` of the amplitude (`Exec.termRecsQ`, `Exec.colPhQ`), or `0` with amplitude `0`, and
`Exec.angleIdx_err` bounds the distance. The residue is the package's; the manuscript has none
(H.4 encodes the amplitude's phase directly), so this is the one Lean-internal step of the route.
-/
theorem qAmp_ok (Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC) :
    AmpGoodT (Prm.B n p) (thetaB n p) (Prm.J n) (qEval n p Uq) (qAmp n p Uq) := by
  have hB : Prm.B n p = 2 ^ Prm.bB n p := rfl
  rw [hB]
  exact qAmpB_ok RowSelector.onePass (Q := Prm.Q n p) (prec := Prm.prec n p) (bB := Prm.bB n p)
    (bR := Prm.bR n p) (bZ := bZ n p) (Dτ := Prm.Dτ n p) (Kf n) (Prm.ok n p).hd0 (Prm.s n)
    (by unfold Prm.prec; omega) (by unfold Prm.bB; omega) (angle_budget (Prm.D n p)).1
    (angle_budget (Prm.D n p)).2 (Prm.J n) (Prm.toTopQ n Uq)

/-- Auxiliary specification `thetaB_le_pow`. -/
theorem thetaB_le_pow : thetaB n p ≤ (1 / 2 : ℝ) ^ Prm.D n p / 2 := by
  have h := theta_budget (Prm.D n p)
  have hu0 : (0 : ℝ) ≤ (1 / 2) ^ Prm.D n p := by positivity
  have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hu0
  have e : thetaB n p = Real.pi / 2 ^ (Prm.D n p + 3) + 2 * ((Prm.D n p + 3 - 1 : ℕ) : ℝ) *
      (Real.pi * (28 * (1 / 2 : ℝ) ^ (2 * Prm.D n p + 20))) := rfl
  rw [e]
  linarith

/--  `θ_B ≤ 2^{-D}/2 ≤ δ/2` (the residue accuracy fits the budget). -/
theorem thetaB_le : thetaB n p ≤ Prm.δ n p / 2 := by
  have h := thetaB_le_pow n p
  have hδ := (Prm.ok n p).hδD
  linarith

end PrmB

/-! ### The words with amplitudes -/

section WordsA

variable {T : Type*} {Tg : Type*} {K₁ KW Q B : ℕ} [NeZero Q] [NeZero B] {X : Type*} [Fintype X]
  [DecidableEq X]


end WordsA

section TermA

variable {T : Type*} [DecidableEq T] {d L K₁ KW Q B : ℕ} [NeZero d] [NeZero Q] [NeZero B]
  (cw : RecT Q B → QC → Fin KW → ZMod 2)


end TermA

section StageA

variable {T : Type*} [DecidableEq T] {L nR s K₁ KW Q B : ℕ} [NeZero Q] [NeZero B] {κ CW : Type*}
  [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ] (cw : RecT Q B → QC → Fin KW → ZMod 2)


end StageA

/-! ### The new wire oracle -/

namespace OWA

open OW

section Word

variable {KW Q B : ℕ} [NeZero Q] [NeZero B] (cw : RecT Q B → QC → Fin KW → ZMod 2)
  (L m K₁ d₀ : ℕ) (hd0 : 1 ≤ d₀)
  (s : ℕ → ℕ) (RR : (s k : ℕ) → BGrid L m × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))


end Word

variable (n p r : ℕ)


/-!
 ### The row and permutation kinds

`termWA_c2`, `wordA₁_zero`, `wordA₂_zero`, `stageWordRA_rp`, `stageWA_rp`, `termWA_rp`,
**`wordWA_rowperm`**: on the row and permutation kinds (`2, 3, 6, 7`) the words of `wordWA` are
those of `OW.wordW` for every family whose words agree with `cw` at amplitude `0` on the row
records. The readers of the new oracle are in `CampW9d/OracleARead.lean`.
-/

section ReadA

variable {KW Q B : ℕ} [NeZero Q] [NeZero B] (cw : RecT Q B → QC → Fin KW → ZMod 2)
  (L m K₁ d₀ : ℕ) (hd0 : 1 ≤ d₀)
  (s : ℕ → ℕ) (RR : (s k : ℕ) → BGrid L m × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))

/-- The terminal word of a kind other than the two lookups is `0`. -/
theorem termWA_c2 (rt : TermOut L d₀) (ta : Fin d₀ ⊕ Fin L → Fin d₀ ⊕ Unit → QC) (x : ℕ)
    (off : Fin Q) (lab : Fin K₁ → ZMod 2) {c : Fin 8} (hc : 2 ≤ (c : ℕ)) :
    termWA cw L K₁ d₀ hd0 rt ta x off lab c = 0 := by
  unfold termWA
  split_ifs with hx
  · unfold termWordRA
    have h0' : c ≠ 0 := fun h => by rw [h] at hc; exact absurd hc (by decide)
    have h1' : c ≠ 1 := fun h => by rw [h] at hc; exact absurd hc (by decide)
    rw [ite_eq_right h0', ite_eq_right h1']
  · rfl

/-! #### The row and permutation kinds -/

section RowPerm

variable {cw} (F : PrepFam KW Q B)

/-- The first lookup's word of records whose words at amplitude `0` are the family's words. -/
theorem wordA₁_zero {X Tg : Type*} [Fintype X] [DecidableEq X] [Enum X] {K₁' : ℕ}
    (code : Tg → Fin K₁' → ZMod 2) (r : Recs X) (lg : X → Tg) (t : Fin Q)
    (hr : ∀ y, cw (recOfR Q B r y) 0 = F.cw (recOfR Q B r y)) :
    wordA₁ cw code r (fun _ => 0) lg t = wordF₁ F code r lg t := by
  unfold wordA₁ wordF₁
  split_ifs with h
  · rw [hr]
  · rfl

/-- The second lookup's word of records whose words at amplitude `0` are the family's words. -/
theorem wordA₂_zero {X : Type*} [Fintype X] [DecidableEq X] [Enum X] {K₁' : ℕ}
    (dec : (Fin K₁' → ZMod 2) → X) (r : Recs X) (lb : Fin K₁' → ZMod 2)
    (hr : ∀ y, cw (recOfR Q B r y) 0 = F.cw (recOfR Q B r y)) :
    wordA₂ cw dec r (fun _ => 0) lb = wordF₂ F dec r lb := by
  unfold wordA₂ wordF₂
  rw [hr]

/-- **The stage words of the row and permutation kinds** do not see the amplitudes. -/
theorem stageWordRA_rp {T : Type*} [DecidableEq T] {L' nR s'' K₁' : ℕ} {κ CW : Type*}
    [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ] (tg : Fin 8 → T) (a₀ : κ)
    (rcIn rcOut : (κ ⊕ Fin s'') ⊕ Fin L' → BGrid L' nR → Recs ((Fin (L' + 1) × κ) ⊕ Unit))
    (amIn amOut : (κ ⊕ Fin s'') ⊕ Fin L' → BGrid L' nR → (Fin (L' + 1) × κ) ⊕ Unit → QC)
    (rr : BGrid L' nR × (Fin (L' + 1) × κ) → Recs (TgR L' s'' κ))
    (hr : ∀ t y, cw (recOfR Q B (rr t) y) 0 = F.cw (recOfR Q B (rr t) y))
    (π : Equiv.Perm (κ ⊕ Fin s'')) (Gch : BGrid L' nR → T → CW → Fin (K₁' + KW) → ZMod 2)
    {t : T} (h0 : t ≠ tg 0) (h1 : t ≠ tg 1) (h4 : t ≠ tg 4) (h5 : t ≠ tg 5)
    (y : SRegF L' nR s'' K₁' KW Q κ CW) :
    stageWordRA cw tg a₀ rcIn rcOut amIn amOut rr π Gch t y =
      stageWordRF F tg a₀ rcIn rcOut rr π Gch t y := by
  unfold stageWordRA stageWordRF
  simp only [h0, h1, h4, h5, ↓reduceIte]
  split_ifs
  · exact wordA₁_zero F _ _ _ _ (hr _)
  · exact wordA₂_zero F _ _ _ (hr _)
  · rfl
  · rfl
  · rfl

/-- **The stage words of the row and permutation kinds** of `stageWA` and `OW.stageW` agree. -/
theorem stageWA_rp {d s' : ℕ} [NeZero d] (o : StageOut L m d s') (a : StageAmp L m d s')
    (rr : BGrid L m × (Fin (L + 1) × Fin d) → Recs (TgR L s' (Fin d)))
    (hr : ∀ t y, cw (recOfR Q B (rr t) y) 0 = F.cw (recOfR Q B (rr t) y)) (z : BGrid L m)
    (x mm aa : ℕ) (off : Fin Q) (lab : Fin K₁ → ZMod 2) {c : Fin 8} (hc : 2 ≤ (c : ℕ))
    (hc4 : (c : ℕ) ≠ 4) (hc5 : (c : ℕ) ≠ 5) :
    stageWA cw L m K₁ o a rr z x mm aa off lab c = OW.stageW F L m K₁ o rr z x mm aa off lab c := by
  have h0 : c ≠ id 0 := fun h => by rw [h] at hc; exact absurd hc (by decide)
  have h1 : c ≠ id 1 := fun h => by rw [h] at hc; exact absurd hc (by decide)
  have h4 : c ≠ id 4 := fun h => hc4 (by rw [h]; rfl)
  have h5 : c ≠ id 5 := fun h => hc5 (by rw [h]; rfl)
  unfold stageWA OW.stageW
  split_ifs <;>
    first
    | rfl
    | exact stageWordRA_rp F id _ _ _ _ _ _ hr _ _ h0 h1 h4 h5 _

/-- The terminal words of the row and permutation kinds are `0` for both oracles. -/
theorem termWA_rp (rt : TermOut L d₀) (ta : Fin d₀ ⊕ Fin L → Fin d₀ ⊕ Unit → QC) (x : ℕ)
    (off : Fin Q) (lab : Fin K₁ → ZMod 2) {c : Fin 8} (hc : 2 ≤ (c : ℕ)) :
    termWA cw L K₁ d₀ hd0 rt ta x off lab c = OW.termW F L K₁ d₀ hd0 rt x off lab c := by
  rw [termWA_c2 cw L K₁ d₀ hd0 rt ta x off lab hc]
  unfold OW.termW
  split_ifs with hx
  · unfold termWordRF
    have h0' : c ≠ 0 := fun h => by rw [h] at hc; exact absurd hc (by decide)
    have h1' : c ≠ 1 := fun h => by rw [h] at hc; exact absurd hc (by decide)
    rw [ite_eq_right h0', ite_eq_right h1']
  · rfl

/-- **On the row and permutation kinds the words of `wordWA` are those of `OW.wordW`**, for every
family `F` whose words agree with `cw` at amplitude `0` on the records of `RR`, every amplitude
companion and every history. -/
theorem wordWA_rowperm
    (hcw : ∀ (s' k : ℕ) (t : BGrid L m × (Fin (L + 1) × Fin k)) (y : TgR L s' (Fin k)),
      cw (recOfR Q B (RR s' k t) y) 0 = F.cw (recOfR Q B (RR s' k t) y))
    (zs : ℕ → BGrid L m) (x mm aa : ℕ) (off : Fin Q) (lab : Fin K₁ → ZMod 2) {c : Fin 8}
    (hc : 2 ≤ (c : ℕ)) (hc4 : (c : ℕ) ≠ 4) (hc5 : (c : ℕ) ≠ 5) (j : ℕ) :
    ∀ (i : ℕ) (o : EvalTree L m d₀ s i) (am : AmpTree L m d₀ s i),
      wordWA cw L m K₁ d₀ hd0 s RR zs x mm aa off lab c j i o am =
        OW.wordW F L m K₁ d₀ hd0 s RR zs x mm aa off lab c j i o
  | 0, rt, ta => by
    simp only [wordWA, OW.wordW]
    split_ifs
    · exact termWA_rp L K₁ d₀ hd0 F rt ta x off lab hc
    · rfl
  | i + 1, o, a => by
    have : NeZero (dimR d₀ s i) := ⟨by have := dimR_pos s hd0 i; omega⟩
    simp only [wordWA, OW.wordW]
    split_ifs
    · exact stageWA_rp L m K₁ F o.1 a.1 _ (fun t y => hcw _ _ t y) _ x mm aa off lab hc hc4 hc5
    · exact wordWA_rowperm hcw zs x mm aa off lab hc hc4 hc5 j i _ _

end RowPerm

end ReadA
/--
 **The row and permutation kinds of the new oracle are those of
`OW.oracleBitWire`** (row records have residue and amplitude `0`, `CoefA.cwA_zero_eq`); so the row stage `WireRS.circRS` and the permutation stage compute the new oracle's bits there.
-/
theorem oracleBitWireA_rowperm (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (OW.width n p r) → ZMod 2) (hk : 2 ≤ (kindW a : ℕ)) (hk' : (kindW a : ℕ) ≠ 4)
    (hk'' : (kindW a : ℕ) ≠ 5) :
    oracleBitWireA n p r Uin a = OW.oracleBitWire n p r Uin a := by
  unfold oracleBitWireA OW.oracleBitWire wordAtA OW.wordAt
  split_ifs
  · congr 1
    exact wordWA_rowperm (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.d₀ n) (Prm.ok n p).hd0
      (Prm.s n) (PrmB.RR n p) (OW.famW n p r) (fun s' k t y => PrmB.cwA_RR n p r s' k t y)
      (zAt a) _ _ _ _ _ hk hk' hk'' _ _ _ _
  · rfl

end OWA

end Bin

end Refined

end LinearQuerySynthesis
