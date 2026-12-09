/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.StgAsm
import LinearQuerySynthesis.Elem.CostPr

/-!
# Gate counts: a stage

For rotation words of length at most `Lw`:

* `length_qftM_le`, `length_gridQft_le`: the grid Fourier transform, `qG k L Lw` gates.
* `length_dtC_le'`, `length_negC_le'`: the degree test and the grid negation (without range
  conditions).
* the encoder gates and the preparations: `gates_colOps_le`, `gates_rowOps_le`,
  `gates_unInOps_le`, `gates_unOutOps_le`; the amplification `gates_ampOps_le` with the port tests
  `length_rOutC_le`, `length_rInC_le`; the child call `gates_chOps_le`; the row permutation
  `gates_permOps_le`.
* **`gates_stOps_le`**: the stage has at most `stG … + gates eCh` gates, `eCh` the child's
  operations; `stG` depends on the child only through the number of tested register wires.
-/

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### The grid Fourier transform -/

section Grid

variable {W : Type*} [DecidableEq W] [Fintype W] {wd : ℝ → List OG} {Lw : ℕ}

theorem length_qftM_le (hL : ∀ β, (wd β).length ≤ Lw) {k : ℕ} :
    ∀ ls : List (List W), (∀ l ∈ ls, l.length = k) →
      (qftM wd ls).length ≤ ls.length * (k * k * (2 * Lw + 59) + k)
  | [], _ => by simp [qftM]
  | l :: ls, h => by
    have h1 := length_qftS_le hL l
    have h2 := length_qftM_le hL ls (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))
    rw [h l List.mem_cons_self] at h1
    simp only [qftM, List.length_append, List.length_cons]
    nlinarith

end Grid

/-- The gates of the grid Fourier transform. -/
abbrev qG (k L Lw : ℕ) : ℕ := (L + 1) * (k * k * (2 * Lw + 59) + k)

theorem length_gridQft_le (k L : ℕ) {wd : ℝ → List OG} {Lw : ℕ}
    (hL : ∀ β, (wd β).length ≤ Lw) : (gridQft k L wd).length ≤ qG k L Lw := by
  have hk : ∀ l ∈ gridLists k L, l.length = k := by
    intro l hl
    simp only [gridLists, List.mem_cons, List.mem_ofFn] at hl
    rcases hl with rfl | ⟨i, rfl⟩ <;> simp
  have h := length_qftM_le hL (gridLists k L) hk
  have hl : (gridLists k L).length = L + 1 := by simp [gridLists]
  rw [hl] at h
  exact h

/-! ### The degree test and the negation -/

/-- The gates of the degree test. -/
abbrev dtB (k mb : ℕ) : ℕ := 19 * (8 * dtG k mb + 5 * (k + mb + 1))

/-- The gates of the grid negation. -/
abbrev negB (k L : ℕ) : ℕ := 19 * (8 * negG k L + 5 * ((L + 1) * k))

theorem length_dtC_le' (k L mb : ℕ) {Wκ : Type*} [Fintype Wκ] [DecidableEq Wκ] :
    (dtC k L mb (Wκ := Wκ)).length ≤ dtB k mb :=
  length_lowerPerm_le _ _ _ _ _ _ _ _ _ _ (by rw [letsSize_dtProg]; unfold dtG; exact le_rfl)
    (by rw [letsSize_dtProg]; unfold dtG; exact le_rfl)

theorem length_negC_le' (k L : ℕ) : (negC k L).length ≤ negB k L :=
  length_lowerPerm_le _ _ _ _ _ _ _ _ _ _ (by unfold negG; exact le_rfl)
    (by unfold negG; exact le_rfl)

/-! ### The pieces of a stage -/

/-- The gates of the mixed exchange. -/
abbrev mixB (pp : PPar) (mX mY : ℕ) : ℕ := 19 * (8 * pMixG pp mX mY + 5 * pMixN pp mX mY)

/-- The gates of the binary exchange of a preparation. -/
abbrev decB (pp : PPar) : ℕ := 19 * (8 * pDecG pp + 5 * (pp.K₁ + pp.K₁))

/-- The gates of a port test. -/
abbrev portB (n K Wd : ℕ) : ℕ := 2 * (19 * (4 * ptG n K Wd + 1)) + 4

/-- The gates of a binary exchange. -/
abbrev bsB (K : ℕ) : ℕ := 19 * (8 * bsG K + 5 * (K + K))

section Stage

variable (pp : PPar) (k L s mb : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] [Enum κ]
  (Wch : Type*) [Fintype Wch] [DecidableEq Wch] (WP : Type*) [Fintype WP] [DecidableEq WP]
  {wd : ℝ → List OG} {Lw : ℕ} {T : Type*}

omit [DecidableEq Wch] in
theorem length_g5C_le (hL : ∀ β, (wd β).length ≤ Lw) :
    (g5C pp k L mb Wch WP wd).length ≤ qG k L Lw := by
  unfold g5C
  simp only [ECirc.length_map]
  exact length_gridQft_le k L hL

omit [DecidableEq Wch] in
theorem length_g2C_le (hL : ∀ β, (wd β).length ≤ Lw) :
    (g2C pp k L mb Wch WP wd).length ≤ qG k L Lw := by
  unfold g2C
  simp only [ECirc.length_map, ECirc.length_adj]
  exact length_gridQft_le k L hL

omit [DecidableEq Wch] in
theorem length_g4C_le : (g4C pp k L mb Wch WP).length ≤ dtB k mb := by
  unfold g4C
  simp only [ECirc.length_map]
  exact length_dtC_le' k L mb

omit [DecidableEq Wch] in
theorem length_g6C_le : (g6C pp k L mb Wch WP).length ≤ negB k L := by
  unfold g6C
  simp only [ECirc.length_map]
  exact length_negC_le' k L

omit [Fintype κ] [DecidableEq κ] in
theorem gates_colOps_le (hL : ∀ β, (wd β).length ≤ Lw) (t₁ t₂ : T) :
    EOps.gates (colOps pp k L mb κ Wch WP wd t₁ t₂) ≤
      qG k L Lw + (prepG pp Lw + mixB pp mb pp.K₁) := by
  unfold colOps
  rw [EOps.gates_append, EOps.gates_ofCirc, EOps.gates_map]
  exact Nat.add_le_add (length_g5C_le pp k L mb Wch WP hL)
    ((gates_pOps_le pp _ hL _ _ t₁ t₂).trans (Nat.add_le_add_left (length_pMixC_le pp _ _ _ _ _) _))

omit [Fintype κ] [DecidableEq κ] [DecidableEq Wch] in
theorem gates_rowOps_le (hL : ∀ β, (wd β).length ≤ Lw) (t₁ t₂ : T) :
    EOps.gates (rowOps pp k L s mb κ Wch WP wd t₁ t₂) ≤ prepG pp Lw + decB pp := by
  unfold rowOps
  rw [EOps.gates_map]
  exact (gates_pOps_le pp _ hL _ _ t₁ t₂).trans (Nat.add_le_add_left (length_pDecC_le pp _ _) _)

/-- The gates of the unamplified input encoder. -/
abbrev unInB (pp : PPar) (k L mb Lw : ℕ) : ℕ :=
  qG k L Lw + (prepG pp Lw + mixB pp mb pp.K₁) +
    (qG k L Lw + (prepG pp Lw + decB pp + (dtB k mb + qG k L Lw)))

/-- The gates of the unamplified output encoder. -/
abbrev unOutB (pp : PPar) (k L mb Lw : ℕ) : ℕ := unInB pp k L mb Lw + negB k L

omit [Fintype κ] [DecidableEq κ] in
theorem gates_unInOps_le (hL : ∀ β, (wd β).length ≤ Lw) (tc₁ tc₂ tr₁ tr₂ : T) :
    EOps.gates (unInOps pp k L s mb κ Wch WP wd tc₁ tc₂ tr₁ tr₂) ≤ unInB pp k L mb Lw := by
  unfold unInOps
  simp only [EOps.gates_append, EOps.gates_ofCirc, EOps.gates_adj]
  have h1 := gates_colOps_le pp k L mb κ Wch WP hL tc₁ tc₂
  have h2 := length_g2C_le pp k L mb Wch WP hL
  have h3 := gates_rowOps_le pp k L s mb κ Wch WP hL tr₁ tr₂
  have h4 := length_g4C_le pp k L mb Wch WP
  have h5 := length_g5C_le pp k L mb Wch WP hL
  unfold unInB
  omega

omit [Fintype κ] [DecidableEq κ] in
theorem gates_unOutOps_le (hL : ∀ β, (wd β).length ≤ Lw) (tc₁ tc₂ tr₁ tr₂ : T) :
    EOps.gates (unOutOps pp k L s mb κ Wch WP wd tc₁ tc₂ tr₁ tr₂) ≤ unOutB pp k L mb Lw := by
  unfold unOutOps
  simp only [EOps.gates_append, EOps.gates_ofCirc, EOps.gates_adj]
  have h1 := gates_colOps_le pp k L mb κ Wch WP hL tc₁ tc₂
  have h2 := length_g2C_le pp k L mb Wch WP hL
  have h3 := gates_rowOps_le pp k L s mb κ Wch WP hL tr₁ tr₂
  have h4 := length_g4C_le pp k L mb Wch WP
  have h5 := length_g5C_le pp k L mb Wch WP hL
  have h6 := length_g6C_le pp k L mb Wch WP
  unfold unOutB unInB
  omega

variable {PS : Type*} [Fintype PS] [DecidableEq PS]

theorem length_rOutC_le (pa : PtA (nOut pp k L mb Wch) 0 (wdOut pp k L mb Wch) ↪ PS) :
    (rOutC pa).length ≤ portB (nOut pp k L mb Wch) 0 (wdOut pp k L mb Wch) := by
  unfold rOutC
  exact length_portC_le _ _ _ _ _ _ _

omit [Fintype κ] [DecidableEq κ] in
theorem length_rInC_le [Nonempty κ]
    (pa : PtA (nIn pp k L mb Wch) pp.K₁ (wdIn pp k L mb Wch) ↪ PS) :
    (rInC (κ := κ) (s := s) pa).length ≤
      portB (nIn pp k L mb Wch) pp.K₁ (wdIn pp k L mb Wch) := by
  unfold rInC
  exact length_portC_le _ _ _ _ _ _ _

/-- The gates of the port tests of one round of amplification. -/
abbrev portsB (pp : PPar) (nO wO nI wI : ℕ) : ℕ := portB nO 0 wO + portB nI pp.K₁ wI

omit [Fintype κ] [DecidableEq κ] in
theorem gates_ampOps_le [Nonempty κ] (u : List (EOp T (pp.K₁ + pp.KW) (StWq pp k L mb Wch WP))) :
    EOps.gates (ampOps pp k L s mb κ Wch WP u) ≤ 3 * EOps.gates u +
      portsB pp (nOut pp k L mb Wch) (wdOut pp k L mb Wch) (nIn pp k L mb Wch)
        (wdIn pp k L mb Wch) := by
  unfold ampOps
  simp only [EOps.gates_append, EOps.gates_ofCirc, EOps.gates_adj]
  have h1 := length_rOutC_le pp k L mb Wch
    (pqTo (pp := pp) (k := k) (L := L) (mb := mb) (Wch := Wch) (WP := WP))
  have h2 := length_rInC_le pp k L s mb κ Wch
    (pqTi (pp := pp) (k := k) (L := L) (mb := mb) (Wch := Wch) (WP := WP))
  unfold portsB
  omega

variable {CW : Type*} [Fintype CW] [DecidableEq CW] {NCh : NumEnc CW Wch} {CWr : Type*}
  {idxEq : CW ≃ (κ ⊕ Fin L) × CWr}

omit [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW] in
theorem length_swC_le (ci : ChildIdx NCh idxEq pp.K₁) :
    (swC pp k L mb κ Wch WP ci).length ≤ bsB pp.K₁ := by
  unfold swC
  exact length_binSwapC_le _ _ _ _ _

omit [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW] in
theorem gates_chOps_le (ci : ChildIdx NCh idxEq pp.K₁)
    (eCh : List (EOp T (pp.K₁ + pp.KW) (Wch ⊕ WP))) :
    EOps.gates (chOps pp k L mb κ Wch WP ci eCh) ≤ 2 * bsB pp.K₁ + EOps.gates eCh := by
  unfold chOps
  simp only [EOps.gates_append, EOps.gates_ofCirc, EOps.gates_map]
  have h := length_swC_le pp k L mb κ Wch WP ci
  omega

omit [Fintype PS] [DecidableEq PS] in
theorem gates_permOps_le [Fintype PS] [DecidableEq PS] (pa : PDecA pp ↪ PS) (D : ℕ) (t₁ t₂ : T) :
    EOps.gates (permOps pp pa D t₁ t₂) ≤ decB pp := by
  unfold permOps
  simp only [EOps.gates_append, EOps.gates_ofCirc, EOps.gates]
  have h := length_pDecC_le pp D pa
  unfold decB
  omega

/-- **The gates of a stage, apart from the child's.** -/
abbrev stG (pp : PPar) (k L mb Lw nO wO nI wI : ℕ) : ℕ :=
  3 * unInB pp k L mb Lw + portsB pp nO wO nI wI + 2 * bsB pp.K₁ +
    (3 * unOutB pp k L mb Lw + portsB pp nO wO nI wI) + decB pp

omit [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW] in
/-- **The gate count of the elementary word circuit of a stage.** -/
theorem gates_stOps_le [Nonempty κ] (hL : ∀ β, (wd β).length ≤ Lw) (tg : Fin 8 → T)
    (ci : ChildIdx NCh idxEq pp.K₁) (eCh : List (EOp T (pp.K₁ + pp.KW) (Wch ⊕ WP))) :
    EOps.gates (stOps pp k L s mb κ Wch WP wd tg ci eCh) ≤
      stG pp k L mb Lw (nOut pp k L mb Wch) (wdOut pp k L mb Wch) (nIn pp k L mb Wch)
        (wdIn pp k L mb Wch) + EOps.gates eCh := by
  unfold stOps
  simp only [EOps.gates_append, EOps.gates_adj, EOps.gates_map]
  have h1 := gates_ampOps_le pp k L s mb κ Wch WP
    (unInOps pp k L s mb κ Wch WP wd (tg 0) (tg 1) (tg 2) (tg 3))
  have h2 := gates_unInOps_le pp k L s mb κ Wch WP hL (tg 0) (tg 1) (tg 2) (tg 3)
  have h3 := gates_chOps_le pp k L mb κ Wch WP ci eCh
  have h4 := gates_ampOps_le pp k L s mb κ Wch WP
    (unOutOps pp k L s mb κ Wch WP wd (tg 4) (tg 5) (tg 2) (tg 3))
  have h5 := gates_unOutOps_le pp k L s mb κ Wch WP hL (tg 4) (tg 5) (tg 2) (tg 3)
  have h6 := gates_permOps_le pp (PS := StPoolW pp k L mb Wch WP)
    pqDc (Enum.card (TgR L s κ)) (tg 6) (tg 7)
  unfold stG
  omega

end Stage

end Elem

end LinearQuerySynthesis
