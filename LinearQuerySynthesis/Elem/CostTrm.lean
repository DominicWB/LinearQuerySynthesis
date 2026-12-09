/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.TrmAsm
import LinearQuerySynthesis.Elem.CostStg

/-!
# Gate counts: the terminal

For rotation words of length at most `Lw`:

* the shift `length_shC_le`, the controlled rotation of the labels `0, 1` (`length_ctC_le`), one
  Givens rotation `length_rotC_le` and their product `length_givC_le`;
* the attenuation rotation, the exchange and the port reflection (`length_attC_le`,
  `length_tswC_le`, `length_trC_le`), the preparation `gates_tPrepOps_le`;
* **`gates_trmOps_le`**: `q` rounds of amplification have at most `trmB pp d Lw q` gates.
-/

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-- The gates of the index shift. -/
abbrev shB (pp : PPar) : ℕ := 19 * (8 * shG pp + 5 * pp.K₁)

/-- The gates of the controlled rotation of the labels `0`, `1`. -/
abbrev ctB (pp : PPar) (Lw : ℕ) : ℕ := 2 * (19 * (4 * ctG pp + 1)) + (6 + (2 * Lw + 2))

/-- The gates of one Givens rotation. -/
abbrev rotB (pp : PPar) (Lw : ℕ) : ℕ := shB pp + ctB pp Lw + shB pp

/-- The gates of the unamplified terminal. -/
abbrev tUnB (pp : PPar) (d Lw : ℕ) : ℕ :=
  prepG pp Lw + mixB pp pp.K₁ 0 + ((d - 1) * rotB pp Lw + ((2 * Lw + 18) + bsB pp.K₁))

/-- **The gates of the terminal** with `q` rounds of amplification. -/
abbrev trmB (pp : PPar) (d Lw q : ℕ) : ℕ :=
  (2 * q + 1) * tUnB pp d Lw + 2 * q * portB (nWT pp) pp.K₁ (wdT pp)

section Trm

variable (pp : PPar) (PT : Type*) [Fintype PT] [DecidableEq PT] {wd : ℝ → List OG} {Lw : ℕ}

theorem length_shC_le (N c : ℕ) (pa : ShA pp ↪ PT) : (shC pp PT N c pa).length ≤ shB pp :=
  length_lowerPerm_le _ _ _ _ _ _ _ _ _ _ (by rw [letsSize_shProg]; unfold shG; exact le_rfl)
    (by rw [letsSize_shProg]; unfold shG; exact le_rfl)

theorem length_rotAct_le (hL : ∀ β, (wd β).length ≤ Lw) (θ : ℝ) (hK : 0 < pp.K₁)
    (pa : RtA pp ↪ PT) : (rotAct pp PT wd θ hK pa).length ≤ 6 + (2 * Lw + 2) := by
  unfold rotAct
  have h := length_ctwsC_le wd hL [(Sum.inr (pa (Sum.inl 0)), wLo pp PT hK, θ / 2)]
  simp only [List.length_append, length_onW, length_owAdj, List.length_singleton, one_mul] at h ⊢
  have hw : wWord.length = 3 := rfl
  rw [hw]
  omega

theorem length_ctC_le (hL : ∀ β, (wd β).length ≤ Lw) (θ : ℝ) (hK : 0 < pp.K₁)
    (pa : RtA pp ↪ PT) : (ctC pp PT wd θ hK pa).length ≤ ctB pp Lw := by
  have h1 := length_rotAct_le pp PT hL θ hK pa
  have h2 := length_wordActC_le' (wdC pp) (ctIn pp PT) (ctOut pp PT pa)
    (fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))) (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, ctG_pos pp⟩))))
    (portProg (nCt pp) 0 (Nat.clog 2 (nCt pp + 1)) 1) (fun _ => (nCt pp + 0 + 4, 0))
    (rotAct pp PT wd θ hK pa) (B := ctG pp) (by rw [letsSize_portProg]; unfold ctG; exact le_rfl)
  unfold ctC
  unfold ctB
  omega

variable {d L : ℕ}

theorem length_rotC_le (hL : ∀ β, (wd β).length ≤ Lw) (k : ℕ) (hK : 0 < pp.K₁)
    (pa₁ : ShA pp ↪ PT) (pa₂ : RtA pp ↪ PT) :
    (rotC pp PT d L wd k hK pa₁ pa₂).length ≤ rotB pp Lw := by
  unfold rotC
  simp only [List.length_append]
  have h1 := length_shC_le pp PT (d + L) k pa₁
  have h2 := length_ctC_le pp PT hL (givensAngle d k) hK pa₂
  have h3 := length_shC_le pp PT (d + L) (d + L - k) pa₁
  unfold rotB
  omega

theorem length_givC_le (hL : ∀ β, (wd β).length ≤ Lw) (hK : 0 < pp.K₁) (pa₁ : ShA pp ↪ PT)
    (pa₂ : RtA pp ↪ PT) : ∀ k, (givC pp PT d L wd hK pa₁ pa₂ k).length ≤ k * rotB pp Lw
  | 0 => by simp [givC]
  | k + 1 => by
    simp only [givC, List.length_append]
    have h1 := length_givC_le hL hK pa₁ pa₂ k
    have h2 := length_rotC_le pp PT (d := d) (L := L) hL k hK pa₁ pa₂
    rw [Nat.succ_mul]
    omega

theorem length_attC_le (hL : ∀ β, (wd β).length ≤ Lw) (a : ℝ) :
    (attC pp PT wd a).length ≤ 2 * Lw + 18 := by
  unfold attC
  simp only [List.length_append, length_onW, length_owAdj, length_twW]
  have hw : wWord.length = 3 := rfl
  have h := hL (Real.arccos a)
  rw [hw]
  omega

theorem length_tswC_le (pa : BsA pp.K₁ ↪ PT) : (tswC pp d PT pa).length ≤ bsB pp.K₁ := by
  unfold tswC
  exact length_binSwapC_le _ _ _ _ _

theorem length_trC_le (pa : PtA (nWT pp) pp.K₁ (wdT pp) ↪ PT) (neg : Bool) :
    (trC pp d PT pa neg).length ≤ portB (nWT pp) pp.K₁ (wdT pp) := by
  unfold trC
  exact length_portC_le _ _ _ _ _ _ _

end Trm

section Ops

variable (pp : PPar) (d L : ℕ) {wd : ℝ → List OG} {Lw : ℕ} (hK : 0 < pp.K₁)
  {T : Type*}

theorem gates_tPrepOps_le (hL : ∀ β, (wd β).length ≤ Lw) (t₁ t₂ : T) :
    EOps.gates (tPrepOps pp d wd t₁ t₂) ≤ prepG pp Lw + mixB pp pp.K₁ 0 := by
  unfold tPrepOps
  rw [EOps.gates_map]
  exact (gates_pOps_le pp _ hL _ _ t₁ t₂).trans (Nat.add_le_add_left (length_pMixC_le pp _ _ _ _ _) _)

theorem gates_tUnOps_le (hL : ∀ β, (wd β).length ≤ Lw) (t₁ t₂ : T) :
    EOps.gates (tUnOps pp d L wd hK t₁ t₂) ≤ tUnB pp d Lw := by
  unfold tUnOps
  simp only [EOps.gates_append, EOps.gates_ofCirc, ECirc.length_adj]
  have h1 := gates_tPrepOps_le pp d hL t₁ t₂
  have h2 := length_givC_le pp (TPool pp) (d := d) (L := L) hL hK tpSh tpRt (d - 1)
  have h3 := length_attC_le pp (TPool pp) hL (termAtt d)
  have h4 := length_tswC_le pp (TPool pp) (d := d) tpBs
  unfold tUnB
  omega

/-- **The gate count of the terminal.** -/
theorem gates_trmOps_le (hL : ∀ β, (wd β).length ≤ Lw) (t₁ t₂ : T) :
    ∀ q, EOps.gates (trmOps pp d L wd hK t₁ t₂ q) ≤ trmB pp d Lw q
  | 0 => by
    have := gates_tUnOps_le pp d L hK hL t₁ t₂
    simpa [trmOps, trmB] using this
  | q + 1 => by
    simp only [trmOps, EOps.gates_append, EOps.gates_ofCirc, EOps.gates_adj]
    have ih := gates_trmOps_le hL t₁ t₂ q
    have h1 := length_trC_le pp (TPool pp) (d := d) tpPt false
    have h2 := length_trC_le pp (TPool pp) (d := d) tpPt true
    have h3 := gates_tUnOps_le pp d L hK hL t₁ t₂
    unfold trmB at ih ⊢
    nlinarith

end Ops

end Elem

end LinearQuerySynthesis
