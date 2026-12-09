import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.SrcT7

set_option autoImplicit false

/-!
The environment `W1kSrcC.envSrcC n p (rCh n p)` (four numbers, six natural tables) from seven writers of one
array each, composed by the block steps of `StepsC.lean` (the framework for a block of six tables): the
numbers `K_M, n_in, iB 0, p_Lb` over `aG` (`numW`), the level table (`tab0`), the level bases (`tab1`), the stage
bases (`tab2`), `nWL`, `dL²`, `phC` (`tab3`, `tab4`, `tab5`). The integer numbers and tables of `envSrcC` are
empty, so their arrays stay zero.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

aeL_def numS (n p : ℕ) : (aG n p) ↦
  [OW.KM n p (RS.rCh n p), WireP.nIn n p (RS.rCh n p), WireC.iB n p (RS.rCh n p) 0, OW.pLb n p (RS.rCh n p)]

theorem numS_ok : wfL 1 caG numS = true ∧ mxL caG numS ≤ 50000 ∧ opsL numS ≤ 1000 ∧ numS.length ≤ 20 := by
  decide

/-- The environment of the column-stage source map. -/
abbrev ESC (n p : ℕ) : Env := W1kSrcC.envSrcC n p (RS.rCh n p)

theorem tabN : TabW (fun n p i => (((W1kSrcC.prmSrcC n p (RS.rCh n p)).getD i 0 : ℕ) : ℤ)) := by
  have h := numW numS numS_ok.1 numS_ok.2.1 numS_ok.2.2.1 numS_ok.2.2.2
  have e : (fun n p i => (((numS.map (AE.eval (aG n p))).getD i 0 : ℕ) : ℤ)) =
      (fun n p i => (((W1kSrcC.prmSrcC n p (RS.rCh n p)).getD i 0 : ℕ) : ℤ)) := by
    funext n p i; rw [numS_val]; rfl
  rwa [e] at h

theorem blkC_tn (n p g t i : ℕ) : blk (ESC n p) g (g + 3 + 2 * t) i = ((tSC n p t i : ℕ) : ℤ) := by
  rw [blk_tn]; rfl

/-- **The block of `envSrcC`, written.** -/
theorem stepC (g : ℕ) : Step g (fun _ _ _ _ => 0)
    (sig ESC g (fun B => ((((((B = g ∨ B = g + 3) ∨ B = g + 5) ∨ B = g + 7) ∨ B = g + 9) ∨ B = g + 11) ∨
      B = g + 13))) := by
  rw [← sig_none ESC g]
  have s0 := Step.tab (E := ESC) (g := g) (A := g) (D := fun _ => False) tabN le_rfl (by omega) (by simp)
    (fun n p i => by rw [blk_en]; rfl)
  have s1 := Step.tab (E := ESC) (g := g) (A := g + 3) (D := fun B => False ∨ B = g) tab0 (by omega) (by omega)
    (by simp) (fun n p i => (blkC_tn n p g 0 i).symm)
  have s2 := Step.tab (E := ESC) (g := g) (A := g + 5) (D := fun B => (False ∨ B = g) ∨ B = g + 3) tab1
    (by omega) (by omega) (by simp) (fun n p i => (blkC_tn n p g 1 i).symm)
  have s3 := Step.tab (E := ESC) (g := g) (A := g + 7) (D := fun B => ((False ∨ B = g) ∨ B = g + 3) ∨ B = g + 5)
    tab2 (by omega) (by omega) (by simp) (fun n p i => (blkC_tn n p g 2 i).symm)
  have s4 := Step.tab (E := ESC) (g := g) (A := g + 9)
    (D := fun B => (((False ∨ B = g) ∨ B = g + 3) ∨ B = g + 5) ∨ B = g + 7)
    tab3 (by omega) (by omega) (by simp) (fun n p i => (blkC_tn n p g 3 i).symm)
  have s5 := Step.tab (E := ESC) (g := g) (A := g + 11)
    (D := fun B => ((((False ∨ B = g) ∨ B = g + 3) ∨ B = g + 5) ∨ B = g + 7) ∨ B = g + 9)
    tab4 (by omega) (by omega) (by simp) (fun n p i => (blkC_tn n p g 4 i).symm)
  have s6 := Step.tab (E := ESC) (g := g) (A := g + 13)
    (D := fun B => (((((False ∨ B = g) ∨ B = g + 3) ∨ B = g + 5) ∨ B = g + 7) ∨ B = g + 9) ∨ B = g + 11)
    tab5 (by omega) (by omega) (by simp) (fun n p i => (blkC_tn n p g 5 i).symm)
  refine Step.congrD (fun B => ?_) (s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))))
  simp only [false_or]

/-- **`GenSrcC` at the generator budget `BdG`**, proved. -/
theorem genSrcC_G : W12jG.GenSrcC BdG := by
  intro T hT g _
  refine genOf (E := ESC) hT (stepC g) (fun n p A hA hA' hDA i => ?_) (fun n p t ht i => ⟨?_, ?_⟩)
  · simp only [not_or] at hDA
    obtain ⟨⟨⟨⟨⟨⟨h0, h3⟩, h5⟩, h7⟩, h9⟩, h11⟩, h13⟩ := hDA
    rcases (show A = g + 1 ∨ ∃ t, A = g + 2 + 2 * t by
      rcases Nat.even_or_odd (A - g) with ⟨m, hm⟩ | ⟨m, hm⟩
      · right; exact ⟨m - 1, by omega⟩
      · left; omega) with h | ⟨t, rfl⟩
    · subst h; rw [blk_ez]; rfl
    · rw [blk_tz]; simp [ESC, W1kSrcC.envSrcC, envG]
  · simp [ESC, W1kSrcC.envSrcC, envG]
  · show (((W1kSrcC.tabSrcC n p (RS.rCh n p)).getD t []).getD i 0) = 0
    rw [show (W1kSrcC.tabSrcC n p (RS.rCh n p)).getD t [] = [] from
      List.getD_eq_default _ _ (by simp [W1kSrcC.tabSrcC]; omega)]; rfl

end W12p

end IBC

end LinearQuerySynthesis

