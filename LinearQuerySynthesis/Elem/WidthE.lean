/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.CostTrm

/-!
# Wire counts of a stage

A stage adds its encoder registers `StEW` to the child's register wires, and its pool `StPool` to
the child's pool. The pool depends on the child only through the port tests, which test the
register wires (not the pools):

* `card_StEW`: `6 K₁ + 2 K_W + 2 q + (L + 1) k + m_b + 4` encoder wires.
* `nOut_le`, `nIn_le`, `wdOut_le`, `wdIn_le`: the tested wires and the widths of the port tests,
  for a child with at most `nR` register wires (`nTB`, `wOB`, `wIB`).
* **`card_StPool_le`**: at most `poolB pp k L mb nR` pool wires.
* `stG_mono`, **`gates_stOps_le'`**: the gates of a stage, apart from the child's, at most
  `stGB pp k L mb Lw nR`.
-/

set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

section Width

variable (pp : PPar) (k L mb : ℕ)

/-- The encoder wires of a stage. -/
noncomputable abbrev cEW : ℕ := Fintype.card (StEW pp k L mb)

theorem card_StEW :
    Fintype.card (StEW pp k L mb) = 6 * pp.K₁ + 2 * pp.KW + 2 * pp.q + (L + 1) * k + mb + 4 := by
  simp only [StEW, EncW, SW, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- A bound on the wires of a port test. -/
abbrev ptCard (n K Wd : ℕ) : ℕ := (n + K) * Wd + ptG n K Wd + 1

theorem card_PtA_le (n K Wd : ℕ) : Fintype.card (PtA n K Wd) ≤ ptCard n K Wd := by
  simp only [PtA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have : (n + K) * (Wd - 1) ≤ (n + K) * Wd := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  unfold ptCard
  omega

theorem ptCard_mono {n n' K Wd Wd' : ℕ} (hn : n ≤ n') (hW : Wd ≤ Wd') :
    ptCard n K Wd ≤ ptCard n' K Wd' := by
  unfold ptCard ptG
  gcongr

/-- The bound on the tested wires of the ports, for a child with at most `nR` register wires. -/
noncomputable abbrev nTB (nR : ℕ) : ℕ := cEW pp k L mb + nR

/-- The width of the output port test. -/
noncomputable abbrev wOB (nR : ℕ) : ℕ := Nat.clog 2 (nTB pp k L mb nR + 1) + 2

/-- The width of the input port test. -/
noncomputable abbrev wIB (nR : ℕ) : ℕ := Nat.clog 2 (nTB pp k L mb nR + 1) + pp.K₁ + 2

variable {Wch : Type*} [Fintype Wch] [DecidableEq Wch] {nR : ℕ}

omit [DecidableEq Wch] in
theorem nOut_le (h : Fintype.card Wch ≤ nR) : nOut pp k L mb Wch ≤ nTB pp k L mb nR := by
  have := Fintype.card_subtype_le (fun w : StEW pp k L mb ⊕ Wch => frOutR pp k L mb Wch w = false)
  rw [Fintype.card_sum] at this
  show Fintype.card {w // frOutR pp k L mb Wch w = false} ≤ Fintype.card (StEW pp k L mb) + nR
  omega

omit [DecidableEq Wch] in
theorem nIn_le (h : Fintype.card Wch ≤ nR) : nIn pp k L mb Wch ≤ nTB pp k L mb nR := by
  have := Fintype.card_subtype_le (fun w : StEW pp k L mb ⊕ Wch => frInR pp k L mb Wch w = false)
  rw [Fintype.card_sum] at this
  show Fintype.card {w // frInR pp k L mb Wch w = false} ≤ Fintype.card (StEW pp k L mb) + nR
  omega

omit [DecidableEq Wch] in
theorem wdOut_le (h : Fintype.card Wch ≤ nR) : wdOut pp k L mb Wch ≤ wOB pp k L mb nR := by
  have := Nat.clog_mono_right 2 (Nat.add_le_add_right (nOut_le pp k L mb h) 1)
  unfold wdOut wOB
  omega

omit [DecidableEq Wch] in
theorem wdIn_le (h : Fintype.card Wch ≤ nR) : wdIn pp k L mb Wch ≤ wIB pp k L mb nR := by
  have := Nat.clog_mono_right 2 (Nat.add_le_add_right (nIn_le pp k L mb h) 1)
  unfold wdIn wIB
  omega

variable (nR) in
/-- **The pool of a stage**, for a child with at most `nR` register wires. -/
noncomputable abbrev poolB : ℕ :=
  1 + (Fintype.card (DtA k mb) + (Fintype.card (NegA k L) + (Fintype.card (PCore pp) +
    (Fintype.card (PMixA pp mb pp.K₁) + (Fintype.card (PDecA pp) + (Fintype.card (BsA pp.K₁) +
      (ptCard (nTB pp k L mb nR) 0 (wOB pp k L mb nR) +
        ptCard (nTB pp k L mb nR) pp.K₁ (wIB pp k L mb nR))))))))

omit [DecidableEq Wch] in
theorem card_StPool_le (h : Fintype.card Wch ≤ nR) :
    Fintype.card (StPool pp k L mb Wch) ≤ poolB pp k L mb nR := by
  have e : Fintype.card (StPool pp k L mb Wch) = 1 + (Fintype.card (DtA k mb) +
      (Fintype.card (NegA k L) + (Fintype.card (PCore pp) + (Fintype.card (PMixA pp mb pp.K₁) +
        (Fintype.card (PDecA pp) + (Fintype.card (BsA pp.K₁) +
          (Fintype.card (PtA (nOut pp k L mb Wch) 0 (wdOut pp k L mb Wch)) +
            Fintype.card (PtA (nIn pp k L mb Wch) pp.K₁ (wdIn pp k L mb Wch))))))))) := by
    simp only [StPool, Fintype.card_sum, Fintype.card_unit]
  have h1 := (card_PtA_le (nOut pp k L mb Wch) 0 (wdOut pp k L mb Wch)).trans
    (ptCard_mono (nOut_le pp k L mb h) (wdOut_le pp k L mb h))
  have h2 := (card_PtA_le (nIn pp k L mb Wch) pp.K₁ (wdIn pp k L mb Wch)).trans
    (ptCard_mono (nIn_le pp k L mb h) (wdIn_le pp k L mb h))
  rw [e]
  unfold poolB
  omega

theorem wOB_mono {nR nR' : ℕ} (h : nR ≤ nR') : wOB pp k L mb nR ≤ wOB pp k L mb nR' := by
  have := Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.add_le_add_left h (cEW pp k L mb)) 1)
  unfold wOB nTB
  omega

theorem wIB_mono {nR nR' : ℕ} (h : nR ≤ nR') : wIB pp k L mb nR ≤ wIB pp k L mb nR' := by
  have := Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.add_le_add_left h (cEW pp k L mb)) 1)
  unfold wIB nTB
  omega

theorem poolB_mono {nR nR' : ℕ} (h : nR ≤ nR') : poolB pp k L mb nR ≤ poolB pp k L mb nR' := by
  have h1 : nTB pp k L mb nR ≤ nTB pp k L mb nR' := Nat.add_le_add_left h _
  have h3 := ptCard_mono (K := 0) h1 (wOB_mono pp k L mb h)
  have h4 := ptCard_mono (K := pp.K₁) h1 (wIB_mono pp k L mb h)
  unfold poolB
  omega

end Width

/-! ### The gates of a stage in terms of the child's register wires -/

section Gates

theorem stG_mono (pp : PPar) (k L mb Lw : ℕ) {nO wO nI wI nO' wO' nI' wI' : ℕ} (h1 : nO ≤ nO')
    (h2 : wO ≤ wO') (h3 : nI ≤ nI') (h4 : wI ≤ wI') :
    stG pp k L mb Lw nO wO nI wI ≤ stG pp k L mb Lw nO' wO' nI' wI' := by
  unfold stG portsB portB ptG
  gcongr

/-- **The gates of a stage, apart from the child's**, for a child with at most `nR` register
wires. -/
noncomputable abbrev stGB (pp : PPar) (k L mb Lw nR : ℕ) : ℕ :=
  stG pp k L mb Lw (nTB pp k L mb nR) (wOB pp k L mb nR) (nTB pp k L mb nR) (wIB pp k L mb nR)

theorem stGB_mono (pp : PPar) (k L mb Lw : ℕ) {nR nR' : ℕ} (h : nR ≤ nR') :
    stGB pp k L mb Lw nR ≤ stGB pp k L mb Lw nR' :=
  stG_mono pp k L mb Lw (Nat.add_le_add_left h _) (wOB_mono pp k L mb h) (Nat.add_le_add_left h _)
    (wIB_mono pp k L mb h)

variable (pp : PPar) (k L s mb : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] [Enum κ] [Nonempty κ]
  (Wch : Type*) [Fintype Wch] [DecidableEq Wch] (WP : Type*) [Fintype WP] [DecidableEq WP]
  {wd : ℝ → List OG} {Lw : ℕ} {T : Type*} {CW : Type*} [Fintype CW] [DecidableEq CW]
  {NCh : NumEnc CW Wch} {CWr : Type*} {idxEq : CW ≃ (κ ⊕ Fin L) × CWr}

omit [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW] in
theorem gates_stOps_le' (hL : ∀ β, (wd β).length ≤ Lw) {nR : ℕ} (hR : Fintype.card Wch ≤ nR)
    (tg : Fin 8 → T) (ci : ChildIdx NCh idxEq pp.K₁)
    (eCh : List (EOp T (pp.K₁ + pp.KW) (Wch ⊕ WP))) :
    EOps.gates (stOps pp k L s mb κ Wch WP wd tg ci eCh) ≤ stGB pp k L mb Lw nR +
      EOps.gates eCh := by
  have h := gates_stOps_le pp k L s mb κ Wch WP hL tg ci eCh
  have hm := stG_mono pp k L mb Lw (nOut_le pp k L mb hR) (wdOut_le pp k L mb hR)
    (nIn_le pp k L mb hR) (wdIn_le pp k L mb hR)
  unfold stGB
  omega

end Gates

end Elem

end LinearQuerySynthesis
