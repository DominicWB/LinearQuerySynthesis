import LinearQuerySynthesis.Consistency.DeterministicQuantum.Camp.D9.OracleA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.OracleA

/-! # The readers of the new wire oracle -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker


namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix Exec CoefA

namespace OWA

open OW

variable {n p r : ℕ}

/-!
 ### What the new oracle reads

Copies of the readers of `OW.oracleBitWire` (`WireOracle.lean`: `wordW_gt`, `wordW_congr`,
`wordW_qTreeB`, `oracleBitWire_suffix`, `oracleBitWire_term`; `WireColO.lean`: `stageW_c0` …
`stageW_cX`, `oracleBitWire_stage`) for `wordWA`, which descends the evaluator's tree and its
amplitude companion together:

* `wordWA_gt`, `wordWA_congr`: a site above the current level has word `0`; a word of level `j`
  reads the history of the levels `max j 1, …, i` only;
* `wordWA_desc`: the descent of both trees along a history (`qTreeB`, `qAmpB`, `AddrS.histM`);
* `oracleBitWireA_term`, `oracleBitWireA_stage`: at depth `0` and at depth `i + 1 ≤ J`, the oracle
  bit is the parity of the mask with the terminal or stage word of both trees at the reached matrix;
* `stageWA_c0`, `stageWA_c1`, `stageWA_c4`, `stageWA_c5`, `stageWA_cX`: stage-word evaluations by kind.
-/

section ReadA

variable {KW Q B : ℕ} [NeZero Q] [NeZero B] (cw : RecT Q B → QC → Fin KW → ZMod 2)
  (L m K₁ d₀ : ℕ) (hd0 : 1 ≤ d₀)
  (s : ℕ → ℕ) (RR : (s k : ℕ) → BGrid L m × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))

/-- The word of a site above the current level is `0`. -/
theorem wordWA_gt {zs : ℕ → BGrid L m} (x mm aa : ℕ) (off : Fin Q) (lab : Fin K₁ → ZMod 2)
    (c : Fin 8) (j : ℕ) :
    ∀ (i : ℕ) (o : EvalTree L m d₀ s i) (am : AmpTree L m d₀ s i), i < j →
      wordWA cw L m K₁ d₀ hd0 s RR zs x mm aa off lab c j i o am = 0
  | 0, rt, ta, h => by simp only [wordWA]; rw [ite_eq_right (by omega)]
  | i + 1, o, a, h => by
    have : NeZero (dimR d₀ s i) := ⟨by have := dimR_pos s hd0 i; omega⟩
    simp only [wordWA]
    rw [ite_eq_right (by omega)]
    exact wordWA_gt x mm aa off lab c j i _ _ (by omega)

/-- **The words of a level read only the history down to that level** (both trees). -/
theorem wordWA_congr {zs zs' : ℕ → BGrid L m} (x mm aa : ℕ) (off : Fin Q)
    (lab : Fin K₁ → ZMod 2) (c : Fin 8) (j : ℕ) :
    ∀ (i : ℕ) (o : EvalTree L m d₀ s i) (am : AmpTree L m d₀ s i),
      (∀ l, 1 ≤ l → j ≤ l → l ≤ i → zs l = zs' l) →
      wordWA cw L m K₁ d₀ hd0 s RR zs x mm aa off lab c j i o am =
        wordWA cw L m K₁ d₀ hd0 s RR zs' x mm aa off lab c j i o am
  | 0, rt, ta, _ => rfl
  | i + 1, o, a, h => by
    have : NeZero (dimR d₀ s i) := ⟨by have := dimR_pos s hd0 i; omega⟩
    by_cases hji : i + 1 < j
    · rw [wordWA_gt cw L m K₁ d₀ hd0 s RR x mm aa off lab c j (i + 1) o a hji,
        wordWA_gt cw L m K₁ d₀ hd0 s RR x mm aa off lab c j (i + 1) o a hji]
    simp only [wordWA]
    by_cases hj : j = i + 1
    · rw [ite_eq_left hj, ite_eq_left hj, h (i + 1) (by omega) (by omega) le_rfl]
    · rw [ite_eq_right hj, ite_eq_right hj, h (i + 1) (by omega) (by omega) le_rfl]
      exact wordWA_congr x mm aa off lab c j i _ _ fun l h1 h2 h3 => h l h1 h2 (by omega)

/-! #### The words of the kinds -/


section StageColA

variable {d s' : ℕ} [NeZero d] (o : StageOut L m d s') (a : StageAmp L m d s')
  (rr : BGrid L m × (Fin (L + 1) × Fin d) → Recs (TgR L s' (Fin d))) (z : BGrid L m)
  (x mm aa : ℕ) (off : Fin Q) (lab : Fin K₁ → ZMod 2)

theorem stageWA_c0 (hx : x < d + s' + L) :
    stageWA cw L m K₁ o a rr z x mm aa off lab 0 =
      wordA₁ cw (codeCol (L := L) (K₁ := K₁) (0 : Fin d)) (o.colIn (idxOf d s' L x hx) z)
        (a.colIn (idxOf d s' L x hx) z) (lgC 0) off := by
  simp only [stageWA, show ¬((0 : Fin 8) = 2 ∨ (0 : Fin 8) = 3) from by decide, ite_false,
    dite_eq_left hx]
  simp only [stageWordRA, id, ite_true]
  rfl

theorem stageWA_c1 (hx : x < d + s' + L) :
    stageWA cw L m K₁ o a rr z x mm aa off lab 1 =
      wordA₂ cw (decCol (L := L) (K₁ := K₁) (0 : Fin d)) (o.colIn (idxOf d s' L x hx) z)
        (a.colIn (idxOf d s' L x hx) z) lab := by
  simp only [stageWA, show ¬((1 : Fin 8) = 2 ∨ (1 : Fin 8) = 3) from by decide, ite_false,
    dite_eq_left hx]
  simp only [stageWordRA, id, show ¬((1 : Fin 8) = 0) from by decide, ite_false, ite_true]
  rfl

theorem stageWA_c4 (hx : x < d + s' + L) :
    stageWA cw L m K₁ o a rr z x mm aa off lab 4 =
      wordA₁ cw (codeCol (L := L) (K₁ := K₁) (0 : Fin d)) (o.colOut (idxOf d s' L x hx) z)
        (a.colOut (idxOf d s' L x hx) z) (lgC 0) off := by
  simp only [stageWA, show ¬((4 : Fin 8) = 2 ∨ (4 : Fin 8) = 3) from by decide, ite_false,
    dite_eq_left hx]
  simp only [stageWordRA, id, show ¬((4 : Fin 8) = 0) from by decide,
    show ¬((4 : Fin 8) = 1) from by decide, show ¬((4 : Fin 8) = 2) from by decide,
    show ¬((4 : Fin 8) = 3) from by decide, ite_false, ite_true]
  rfl

theorem stageWA_c5 (hx : x < d + s' + L) :
    stageWA cw L m K₁ o a rr z x mm aa off lab 5 =
      wordA₂ cw (decCol (L := L) (K₁ := K₁) (0 : Fin d)) (o.colOut (idxOf d s' L x hx) z)
        (a.colOut (idxOf d s' L x hx) z) lab := by
  simp only [stageWA, show ¬((5 : Fin 8) = 2 ∨ (5 : Fin 8) = 3) from by decide, ite_false,
    dite_eq_left hx]
  simp only [stageWordRA, id, show ¬((5 : Fin 8) = 0) from by decide,
    show ¬((5 : Fin 8) = 1) from by decide, show ¬((5 : Fin 8) = 2) from by decide,
    show ¬((5 : Fin 8) = 3) from by decide, show ¬((5 : Fin 8) = 4) from by decide, ite_false,
    ite_true]
  rfl

/-- The stage word of a kind that reads the index is `0` when the column number is not an index. -/
theorem stageWA_cX {c : Fin 8} (hc : c ≠ 2 ∧ c ≠ 3) (hx : ¬ x < d + s' + L) :
    stageWA cw L m K₁ o a rr z x mm aa off lab c = 0 := by
  simp only [stageWA, show ¬(c = 2 ∨ c = 3) from fun h => h.elim hc.1 hc.2, ite_false,
    dite_eq_right hx]

end StageColA

end ReadA

/-! #### The descent of both trees -/

section DescendA

variable {L nR : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] (Kf : (s : ℕ) → Code 𝔽 s nR)
  {Qr prec bB bR bZ Dτ d₀ : ℕ} (hd0 : 1 ≤ d₀) {s : ℕ → ℕ} {KW Q B : ℕ} [NeZero Q] [NeZero B]
  (cw : RecT Q B → QC → Fin KW → ZMod 2) {K₁ : ℕ}
  (RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))

/-- **The descent of the evaluator's tree and its companion**: the word of a site of level `j` at
the trees of level `i` of a matrix `U` is the word at the trees of level `j` of the matrix `histM`
reached along the history. -/
theorem wordWA_desc (zs : ℕ → BGrid L nR) (x mm aa : ℕ) (off : Fin Q) (lab : Fin K₁ → ZMod 2)
    (c : Fin 8) (j : ℕ) :
    ∀ (i : ℕ), j ≤ i → ∀ U : ChainC.Mat d₀ s i,
      wordWA cw L nR K₁ d₀ hd0 s RR zs x mm aa off lab c j i
          (qTreeB (L := L) RowSelector.onePass Qr prec bB bR bZ Dτ Kf d₀ hd0 s i U)
          (qAmpB (L := L) RowSelector.onePass bR bZ Dτ Kf d₀ hd0 s i U) =
        wordWA cw L nR K₁ d₀ hd0 s RR zs x mm aa off lab c j j
          (qTreeB (L := L) RowSelector.onePass Qr prec bB bR bZ Dτ Kf d₀ hd0 s j
            (AddrS.histM L nR d₀ Dτ s Kf zs i U j))
          (qAmpB (L := L) RowSelector.onePass bR bZ Dτ Kf d₀ hd0 s j
            (AddrS.histM L nR d₀ Dτ s Kf zs i U j))
  | 0, hj, U => by
    obtain rfl : j = 0 := by omega
    rw [AddrS.histM_self]
  | i + 1, hj, U => by
    rcases Nat.lt_or_ge i j with hij | hij
    · obtain rfl : j = i + 1 := by omega
      rw [AddrS.histM_self]
    · have ih := wordWA_desc zs x mm aa off lab c j i hij
        (ChainC.stepM L nR d₀ Dτ s Kf i U (zs (i + 1)))
      rw [AddrS.histM_succ Kf zs i U hij, ← ih]
      have hne : j ≠ i + 1 := by omega
      simp only [wordWA, ite_eq_right hne]
      rfl

end DescendA

/-! #### The oracle at the parameters of Theorem A.2 -/

section OracleRead


/-- **The new oracle at a terminal address**: at depth `0` the bit is the parity of the mask with
the terminal word of the level-`0` records and amplitudes of the matrix reached along the history
of the address. -/
theorem oracleBitWireA_term (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (width n p r) → ZMod 2) (h0 : depthW a = 0) :
    oracleBitWireA n p r Uin a =
      dot (termWA (cwP n p r) (Prm.L n p) (Prm.K₁ n p) (Prm.d₀ n) (Prm.ok n p).hd0
        (qTreeB (L := Prm.L n p) RowSelector.onePass (Prm.Q n p) (Prm.prec n p) (Prm.bB n p)
          (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p) (PrmB.Kf n) (Prm.d₀ n) (Prm.ok n p).hd0
          (Prm.s n) 0
          (AddrS.histM (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
            (zAt a) (Prm.J n) (Prm.toTopQ n (Prm.inQC n p Uin)) 0))
        (qAmpB (L := Prm.L n p) RowSelector.onePass (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p)
          (PrmB.Kf n) (Prm.d₀ n) (Prm.ok n p).hd0 (Prm.s n) 0
          (AddrS.histM (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
            (zAt a) (Prm.J n) (Prm.toTopQ n (Prm.inQC n p Uin)) 0))
        (fieldV a (pX n p r) (Prm.K₁ n p)) (offW a) (labW a) (kindW a)) (maskW a) := by
  unfold oracleBitWireA wordAtA
  rw [ite_eq_left (by omega)]
  congr 1
  rw [PrmB.qEval, PrmB.qAmp, h0, wordWA_desc (PrmB.Kf n) (Prm.ok n p).hd0 (cwP n p r)
    (PrmB.RR n p) (zAt a) _ _ _ _ _ _ 0 (Prm.J n) (Nat.zero_le _)]
  simp only [wordWA, ↓reduceIte]

/-- **The new oracle at a stage address**: at depth `i + 1 ≤ J` the bit is the parity of the mask
with the stage word of the level-`(i + 1)` outputs of both trees for the matrix reached along the
history of the address. -/
theorem oracleBitWireA_stage (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (width n p r) → ZMod 2) {i : ℕ} (hi : i < Prm.J n) (hd : depthW a = i + 1)
    [NeZero (dimR (Prm.d₀ n) (Prm.s n) i)] :
    oracleBitWireA n p r Uin a =
      dot (stageWA (cwP n p r) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)
        (qTreeB (L := Prm.L n p) RowSelector.onePass (Prm.Q n p) (Prm.prec n p) (Prm.bB n p)
          (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p) (PrmB.Kf n) (Prm.d₀ n) (Prm.ok n p).hd0
          (Prm.s n) (i + 1)
          (AddrS.histM (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
            (zAt a) (Prm.J n) (Prm.toTopQ n (Prm.inQC n p Uin)) (i + 1))).1
        (qAmpB (L := Prm.L n p) RowSelector.onePass (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p)
          (PrmB.Kf n) (Prm.d₀ n) (Prm.ok n p).hd0 (Prm.s n) (i + 1)
          (AddrS.histM (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
            (zAt a) (Prm.J n) (Prm.toTopQ n (Prm.inQC n p Uin)) (i + 1))).1
        (PrmB.RR n p (Prm.s n (i + 1)) (dimR (Prm.d₀ n) (Prm.s n) i)) (zAt a (i + 1))
        (fieldV a (pX n p r) (Prm.K₁ n p)) (fieldV a (pM n p r) (Prm.K₁ n p))
        (fieldV a (pA n p r) (Prm.K₁ n p)) (offW a) (labW a) (kindW a)) (maskW a) := by
  unfold oracleBitWireA wordAtA
  rw [ite_eq_left (by omega)]
  congr 1
  rw [PrmB.qEval, PrmB.qAmp, hd, wordWA_desc (PrmB.Kf n) (Prm.ok n p).hd0 (cwP n p r)
    (PrmB.RR n p) (zAt a) _ _ _ _ _ _ (i + 1) (Prm.J n) (by omega)]
  simp only [wordWA, ↓reduceIte]

end OracleRead


end OWA

end Bin

end Refined

end LinearQuerySynthesis
