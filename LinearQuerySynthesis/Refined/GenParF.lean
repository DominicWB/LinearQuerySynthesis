/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenParE
import LinearQuerySynthesis.Refined.GenRowS
import LinearQuerySynthesis.Refined.GenAsm

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the shared tables and the terminal stage

* `shE`, `shRC`: the shared tables (the powers of two, the roots of the angle searches at the precision `prec` and of
  the gate-field blocks), counted; `tabTC`, `tabRC` the tables of the terminal and column blocks and of the row
  blocks, with `termTabs_ok`, `colTabs_ok`, `rowTabs_ok`;
* `termPE`, `termBE`, `termNE`: the numbers of the terminal stage over the atoms `aT n p`;
* **`stageTR`**, **`stageTR_val`**: the counted program of the terminal stage, its numbers and the numbers of its
  source map.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

variable (n p : ℕ)

/-! ### The shared tables -/

/-- The length of the table of powers of two (enough for every block and decoder of the stages). -/
abbrev PW : ℕ :=
  GtC.Ks (qQ n p) (bF n p) + AngC.nS (bB n p) + AngC.nS (bF n p) + qQ n p + K₂ n p + 2 * K₁ n p + L n p +
    estar (L n p) + 4

/-- **The numbers of the shared tables.** -/
aeL_def shE (n p : ℕ) : ([n, p, J n]) ↦
  [PW n p, prec n p, AngC.nS (bB n p), GtC.pF (bF n p), AngC.nS (bF n p)]

theorem shE_ops : opsL shE ≤ 400 := by decide
theorem shE_wf : wfL 1 ca0 shE = true := by decide
theorem shE_mx : mxL ca0 shE ≤ 600 := by decide

/-- The shared tables. -/
structure ShR where
  pw : List ℤ
  ar : List ℤ
  ai : List ℤ
  gr : List ℤ
  gi : List ℤ

/-- **The shared tables**, counted from their numbers `sh`. -/
def shRC (sh : List ℕ) : Cnt ShR := do
  let pw ← powLC (sh.getD 0 0)
  let a ← rootsC (sh.getD 1 0) (sh.getD 2 0)
  let g ← rootsC (sh.getD 3 0) (sh.getD 4 0)
  pure ⟨pw, a.map Prod.fst, a.map Prod.snd, g.map Prod.fst, g.map Prod.snd⟩

/-- The shared tables. -/
def shVR : ShR :=
  ⟨AsmT.powL (PW n p), AsmT.rreL (prec n p) (bB n p), AsmT.rimL (prec n p) (bB n p),
    AsmT.rreL (GtC.pF (bF n p)) (bF n p), AsmT.rimL (GtC.pF (bF n p)) (bF n p)⟩

theorem shRC_val : (shRC (shE.map (AE.eval [n, p, J n]))).val = shVR n p := by
  simp only [shRC, shE_val, val_bind, val_pure, powLC_val, rootsC_val, List.map_map, List.getD_cons_zero,
    List.getD_cons_succ]
  rfl

/-- The tables of the terminal and the column blocks: the powers, the roots of the angle searches, the roots of
the gate-field blocks. -/
def tabTC (S : ShR) : ℕ → ℕ → ℤ
  | 0, i => S.pw.getD i 0
  | 1, i => S.ar.getD i 0
  | 2, i => S.ai.getD i 0
  | 3, i => S.gr.getD i 0
  | 4, i => S.gi.getD i 0
  | _, _ => 0

/-- The tables of the row blocks: the powers and the roots of the gate-field blocks. -/
def tabRC (S : ShR) : ℕ → ℕ → ℤ
  | 0, i => S.pw.getD i 0
  | 1, i => S.gr.getD i 0
  | 2, i => S.gi.getD i 0
  | _, _ => 0

theorem pw_get {i : ℕ} (hi : i < PW n p) : (shVR n p).pw.getD i 0 = 2 ^ i := AsmT.powL_get hi

theorem termTabs_ok : TermT.Tabs (AddrT.T n p) (tabTC (shVR n p)) where
  ang _ _ _ _ _ _ _ := ⟨fun s hs => by simp only [TermT.tz_eq, tabTC, shVR]; exact AsmT.rreL_get hs,
    fun s hs => by simp only [TermT.tz_eq, tabTC, shVR]; exact AsmT.rimL_get hs,
    fun i hi => by simp only [TermT.tz_eq, tabTC]; exact pw_get n p (by unfold PW; simp [AddrT.T, AddrT.tP] at hi; omega)⟩
  gate _ _ _ _ _ _ _ := ⟨fun i hi => by
      simp only [TermT.tz_eq, tabTC]; exact pw_get n p (by unfold PW; simp [AddrT.T, AddrT.tP] at hi; omega),
    ⟨fun s hs => by simp only [TermT.tz_eq, tabTC, shVR]; exact AsmT.rreL_get hs,
      fun s hs => by simp only [TermT.tz_eq, tabTC, shVR]; exact AsmT.rimL_get hs,
      fun i hi => by
        simp only [TermT.tz_eq, tabTC]
        exact pw_get n p (by unfold PW; simp [AddrT.T, AddrT.tP] at hi ⊢; omega)⟩⟩

theorem colTabs_ok (W i : ℕ) : ColT.Tabs (AddrC.cP n p W i) (tabTC (shVR n p)) where
  pw j hj := by simp only [tabTC]; exact pw_get n p (by unfold PW; simp [AddrC.cP] at hj; omega)
  pwa j hj := by simp only [tabTC]; exact pw_get n p (by unfold PW; simp [AddrC.cP] at hj; omega)
  are s hs := by simp only [tabTC, shVR]; exact AsmT.rreL_get hs
  aim s hs := by simp only [tabTC, shVR]; exact AsmT.rimL_get hs
  gre s hs := by simp only [tabTC, shVR]; exact AsmT.rreL_get hs
  gim s hs := by simp only [tabTC, shVR]; exact AsmT.rimL_get hs

theorem rowTabs_ok (W i : ℕ) : RowT.Tabs (AddrR.rP n p W i) (tabRC (shVR n p)) where
  pw j hj := by simp only [tabRC]; exact pw_get n p (by unfold PW; simp [AddrR.rP] at hj; omega)
  re s hs := by simp only [tabRC, shVR]; exact AsmT.rreL_get hs
  im s hs := by simp only [tabRC, shVR]; exact AsmT.rimL_get hs

/-! ### The terminal stage -/

/-- The atoms of the numbers of the terminal stage. -/
def aT : List ℕ := [n, p, J n, d₀ n, s n 1]

/-- The bounds of the atoms. -/
def caT : List SB := [(1, 1, 1, 1), (1, 1, 1, 1), (1, 1, 1, 1), (255, 0, 8, 0), (0, dInf, 1, 1)]

/-- **The numbers of the words of the terminal stage.** -/
aeL_def termPE (n p : ℕ) : (aT n p) ↦ GenS.prmTP n p

/-- **The numbers of the terminal block.** -/
aeL_def termBE (n p : ℕ) : (aT n p) ↦ GenS.prmTB n p

/-- **The word length, the number of inputs and the output of the terminal stage.** -/
aeL_def termNE (n p : ℕ) : (aT n p) ↦ [AddrT.WT n p, AddrT.nT n p, AddrT.outT n p]

theorem termPE_wf : wfL 1 caT termPE = true := by decide
theorem termBE_wf : wfL 1 caT termBE = true := by decide
theorem termNE_wf : wfL 1 caT termNE = true := by decide
theorem termPE_mx : mxL caT termPE ≤ 600 := by decide
theorem termBE_mx : mxL caT termBE ≤ 600 := by decide
theorem termNE_mx : mxL caT termNE ≤ 600 := by decide

/-- **The counted terminal stage**: its program, its numbers (`W_T`, `n_T`, the output) and the numbers of its source
map, from its atoms `a`, the numbers `g` of the first stage, the base `b0` of level `0` in the chain and the shared
tables. -/
def stageTR (a g : List ℕ) (b0 : ℕ) (S : ShR) : Cnt (List XC.XE × List ℕ × List ℕ) := do
  let lp ← evalLC a termPE
  let lt ← evalLC a termBE
  let ln ← evalLC a termNE
  let P ← GenS.progTC lp lt (fun _ i => S.pw.getD i 0) (tabTC S)
  pure (P, ln, [g.getD 3 0, g.getD 20 0, g.getD 18 0, g.getD 19 0, g.getD 23 0, g.getD 24 0, g.getD 25 0,
    g.getD 16 0, b0])

theorem stageTR_val : (stageTR (aT n p) (gls n p) (AddrT.b0 n p) (shVR n p)).val =
    (AddrT.progT n p, [AddrT.WT n p, AddrT.nT n p, AddrT.outT n p], GenS.prmTS n p) := by
  simp only [stageTR, val_bind, val_pure, evalLC_val, termPE_val, termBE_val, termNE_val]
  rw [GenS.progTC_val (fun i hi => pw_get n p (by unfold PW AddrT.eSc at *; omega)) (termTabs_ok n p),
    gls_eq]
  rfl

end PrmC

end Gen

end LinearQuerySynthesis
