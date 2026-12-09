import LinearQuerySynthesis.Consistency.PromiseWSelCircTop

/-!
# Manuscript input-promise endpoints (`SelCirc.Top`)

Provides the `_tau`, `_coord_tau`, and `_of_w` endpoint variants.
-/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace SelC

open SLC Exec Matrix

/-- `SelC.top_stage_circuit` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `top_stage_circuit_w`. -/
theorem top_stage_circuit_tau (n p : ℕ) {k s : ℕ} (e : Fin k ⊕ Fin s ≃ Fin (2 ^ n))
    (hd : 256 ≤ k + s) (hs : s = (k + s) / 128) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU' : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) (dflt : Fin k ⊕ Fin s) :
    (List.range s).map (fun j => (allRows k s).getD
        ((stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).pos
          (frameNum ((Prm.inQC n p Uin).submatrix e e) dflt (Prm.inExp n p)) j) dflt) =
        execRows ((Prm.inQC n p Uin).submatrix e e) dflt ∧
      (∀ r < k + s, ∃ t < k + s, Holds (run (inBits (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).W
          (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).nIn
          (frameNum ((Prm.inQC n p Uin).submatrix e e) dflt (Prm.inExp n p)))
          ((stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).nIn *
            (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).W)
          (stageCirc (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p))))
        (stageWord (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p))
          ((stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).dI r))
        (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).W t ∧
        (permList (execRows ((Prm.inQC n p Uin).submatrix e e) dflt)).getD t dflt =
          (allRows k s).getD r dflt) ∧
      (stageCirc (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p))).length ≤
        2 ^ 36 * (n + 800 * (n + p + 1) + 8) ^ 3 * (2 ^ n) ^ 4 := by
  exact top_stage_circuit_w (n := n) (p := p) (k := k) (s := s) (e := e) (hd := hd) (hs := hs) (U := U) (Uin := Uin) (hU' := Prm.tolW_of_tauMs n p hU') (dflt := dflt)

/-- `SelC.top_stage_circuit` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `top_stage_circuit_w`. -/
theorem top_stage_circuit_coord_tau (n p : ℕ) {k s : ℕ} (e : Fin k ⊕ Fin s ≃ Fin (2 ^ n))
    (hd : 256 ≤ k + s) (hs : s = (k + s) / 128) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU' : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) (dflt : Fin k ⊕ Fin s) :
    (List.range s).map (fun j => (allRows k s).getD
        ((stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).pos
          (frameNum ((Prm.inQC n p Uin).submatrix e e) dflt (Prm.inExp n p)) j) dflt) =
        execRows ((Prm.inQC n p Uin).submatrix e e) dflt ∧
      (∀ r < k + s, ∃ t < k + s, Holds (run (inBits (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).W
          (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).nIn
          (frameNum ((Prm.inQC n p Uin).submatrix e e) dflt (Prm.inExp n p)))
          ((stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).nIn *
            (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).W)
          (stageCirc (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p))))
        (stageWord (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p))
          ((stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).dI r))
        (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).W t ∧
        (permList (execRows ((Prm.inQC n p Uin).submatrix e e) dflt)).getD t dflt =
          (allRows k s).getD r dflt) ∧
      (stageCirc (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p))).length ≤
        2 ^ 36 * (n + 800 * (n + p + 1) + 8) ^ 3 * (2 ^ n) ^ 4 := by
  exact top_stage_circuit_w (n := n) (p := p) (k := k) (s := s) (e := e) (hd := hd) (hs := hs) (U := U) (Uin := Uin) (hU' := Prm.tolW_of_coord n p _ Uin hU') (dflt := dflt)

/-- `SelC.top_stage_circuit` (the package's statement), as a corollary: from `top_stage_circuit_w`. -/
theorem top_stage_circuit_of_w (n p : ℕ) {k s : ℕ} (e : Fin k ⊕ Fin s ≃ Fin (2 ^ n))
    (hd : 256 ≤ k + s) (hs : s = (k + s) / 128) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU' : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) (dflt : Fin k ⊕ Fin s) :
    (List.range s).map (fun j => (allRows k s).getD
        ((stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).pos
          (frameNum ((Prm.inQC n p Uin).submatrix e e) dflt (Prm.inExp n p)) j) dflt) =
        execRows ((Prm.inQC n p Uin).submatrix e e) dflt ∧
      (∀ r < k + s, ∃ t < k + s, Holds (run (inBits (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).W
          (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).nIn
          (frameNum ((Prm.inQC n p Uin).submatrix e e) dflt (Prm.inExp n p)))
          ((stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).nIn *
            (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).W)
          (stageCirc (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p))))
        (stageWord (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p))
          ((stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).dI r))
        (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).W t ∧
        (permList (execRows ((Prm.inQC n p Uin).submatrix e e) dflt)).getD t dflt =
          (allRows k s).getD r dflt) ∧
      (stageCirc (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p))).length ≤
        2 ^ 36 * (n + 800 * (n + p + 1) + 8) ^ 3 * (2 ^ n) ^ 4 := by
  exact top_stage_circuit_w (n := n) (p := p) (k := k) (s := s) (e := e) (hd := hd) (hs := hs) (U := U) (Uin := Uin) (hU' := Prm.tolW_of_entry n p _ Uin hU') (dflt := dflt)

end SelC

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.SelC.top_stage_circuit := @LinearQuerySynthesis.SelC.top_stage_circuit_of_w
