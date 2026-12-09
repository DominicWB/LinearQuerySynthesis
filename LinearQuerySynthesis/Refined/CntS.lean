/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.StgW5
import LinearQuerySynthesis.Elem.CostStg

/-!
# Gate counts of a stage of Appendix H.4 in elementary gates

* `length_pSubWC_le`, `length_crC_le`, `length_phC_le`, `length_nRιC_le`, `length_rυC_le`,
  `length_udC_le`; **`gates_pOpsW_le`**: a preparation with the words of the wire oracle uses at
  most `prepGW + |ex|` gates, `ex` its exchange.
* `length_g5X_le`, …, **`gates_stOpsX_le`**: a stage, apart from its child, uses at most `stGX`
  gates; `stGX` does not depend on the level. `qXC`, `length_c5X_le`, …,
  **`gates_stOpsXO_le`**: with the cores of its transforms (the reference prepared once), at most
  `stGOX` gates.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin

/-! ### The preparation -/

section Prep

variable {K₁ q Kh r β : ℕ} {WT : Type*} [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P]
  [DecidableEq P]

/-- The gates of the subtraction. -/
abbrev subBW (q : ℕ) : ℕ := 19 * (8 * sG q + 5 * (q + q))

theorem length_pSubWC_le (pa : PSubWA q ↪ P) :
    (pSubWC K₁ q Kh r β WT pa).length ≤ subBW q := by
  have h := LX.length_lowerLPerm_le (sWd q) q (sIn K₁ q Kh r β WT (P := P))
    ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩
    (fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))) (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, sG_pos q⟩)))) (subWProg q true) (subWProg q false)
    (subWO q) (subWO q) (sG_bound true) (sG_bound false)
  unfold pSubWC pSubWRC
  exact h.trans (le_of_eq (by ring))

/-- The gates of one coefficient round: `2666 r + 4396`. -/
abbrev rndB (r : ℕ) : ℕ := 2666 * r + 4396

/-- The gates of the flag rotation (selected coefficients). -/
abbrev crB (q r : ℕ) : ℕ := 2 * (19 * (4 * gCr q r + (2 * r + 4))) + rndB r

/-- The gates of the phase rotation. -/
abbrev phB (r : ℕ) : ℕ := 2 * (19 * (4 * gPh r + (2 * r + 4))) + rndB r

theorem length_crC_le (ga : GPA q r ↪ P) : (crC K₁ Kh β WT ga).length ≤ crB q r := by
  have hB : 2 + LX.lletsCost (crWd q r) (crProg q r) ≤ gCr q r := by
    have := lletsCost_crProg q r (crWd q r)
    unfold gCr
    omega
  have h1 := LX.length_lwordActC_le (crWd q r) (2 * q + 2 * r + 5) (n := 1)
    (crIn1 K₁ q Kh r β WT P) (poW K₁ Kh β WT ga)
    (padCr K₁ Kh β WT ga) (workCr K₁ Kh β WT ga) dfltW (crProg q r) (crO r)
    ((roundW (gcwA K₁ Kh β WT ga) PK.y).map (gψ (gwA K₁ Kh β WT ga)))
  have h2 := length_roundW_le (gcwA K₁ Kh β WT ga) PK.y
  rw [ECirc.length_map] at h1
  unfold PrepGW.crC crB rndB
  omega

theorem length_phC_le (ga : GPA q r ↪ P) : (phC K₁ Kh β WT ga).length ≤ phB r := by
  have hB : 2 + LX.lletsCost (r + 4) (phProg r) ≤ gPh r := by
    have := lletsCost_phProg r (r + 4)
    unfold gPh
    omega
  have h1 := LX.length_lwordActC_le (r + 4) (r + 2) (n := 2) (phIn K₁ q Kh r β WT P)
    (poW K₁ Kh β WT ga)
    (padPh K₁ Kh β WT ga) (workPh K₁ Kh β WT ga) dfltW (phProg r) (phO r)
    ((roundW (gcwA K₁ Kh β WT ga) PK.ph).map (gψ (gwA K₁ Kh β WT ga)))
  have h2 := length_roundW_le (gcwA K₁ Kh β WT ga) PK.ph
  rw [ECirc.length_map] at h1
  unfold PrepGW.phC phB rndB
  omega

/-- The gates of the two reflections of the interval unitary. -/
abbrev reflB (q r : ℕ) : ℕ :=
  (2 * (19 * (4 * gNι q r + 1)) + 4) + (2 * (19 * (4 * gNυ r + 1)) + 4)

theorem length_nRιC_le (ga : GPA q r ↪ P) (ra : RPA q r ↪ P) :
    (nRιC K₁ Kh β WT ga ra).length ≤ 2 * (19 * (4 * gNι q r + 1)) + 4 := by
  have h := LX.length_lwordPhaseC_le (q + (r + 2) + 1 + 2) (q + (r + 2) + 1) (n := 1)
    (rιIn1 K₁ Kh β WT ga) (fun p => poolW K₁ q Kh r β WT (ra (.inl (.inl p))))
    (fun g => poolW K₁ q Kh r β WT (ra (.inl (.inr g)))) (rTgt K₁ Kh β WT ra)
    (rTgt K₁ Kh β WT ra) (nzProg (q + (r + 2) + 1)) (1, 0)
  rw [lletsCost_nzProg] at h
  unfold nRιC gNι
  exact h

theorem length_rυC_le (ga : GPA q r ↪ P) (ra : RPA q r ↪ P) :
    (rυC K₁ Kh β WT ga ra).length ≤ 2 * (19 * (4 * gNυ r + 1)) + 4 := by
  have h := LX.length_lwordPhaseC_le ((r + 2) + 1 + 2) ((r + 2) + 1) (n := 1)
    (rυIn1 K₁ Kh β WT ga) (fun p => poolW K₁ q Kh r β WT (ra (.inr (.inl (.inl p)))))
    (fun g => poolW K₁ q Kh r β WT (ra (.inr (.inl (.inr g))))) (rTgt K₁ Kh β WT ra)
    (rTgt K₁ Kh β WT ra) (eqProg ((r + 2) + 1) (2 ^ (r + 2))) (1, 0)
  rw [lletsCost_eqProg] at h
  unfold rυC gNυ
  exact h

/-- The gates of the Hadamards on the low offset bits. -/
abbrev hhB (K₁ q Kh r β : ℕ) : ℕ :=
  8 * q + 19 * (8 * LHh.lXG (ppW K₁ q Kh r β) + 5 * ((Kh + q) * 1))

theorem length_hhC_le (xa : LHh.LXorA (ppW K₁ q Kh r β) ↪ P) :
    (hhC K₁ Kh β WT xa).length ≤ hhB K₁ q Kh r β := by
  unfold PrepGW.hhC
  rw [ECirc.length_map]
  exact LHh.length_lpHhC_le (ppW K₁ q Kh r β) WT xa

/-- The gates of the adjoint interval unitary. -/
abbrev udB (K₁ q Kh r β : ℕ) : ℕ := 6 + 3 * crB q r + 3 * hhB K₁ q Kh r β + reflB q r

theorem length_udC_le (ga : GPA q r ↪ P) (ra : RPA q r ↪ P) (xa : LHh.LXorA (ppW K₁ q Kh r β) ↪ P) :
    (udC K₁ Kh β WT ga ra xa).length ≤ udB K₁ q Kh r β := by
  have h1 := length_crC_le (K₁ := K₁) (Kh := Kh) (β := β) (WT := WT) ga
  have h2 := length_hhC_le (K₁ := K₁) (Kh := Kh) (β := β) (WT := WT) (r := r) xa
  have h3 := length_nRιC_le (K₁ := K₁) (Kh := Kh) (β := β) (WT := WT) ga ra
  have h4 := length_rυC_le (K₁ := K₁) (Kh := Kh) (β := β) (WT := WT) ga ra
  have h5 : (flipC K₁ Kh β WT P (q := q) (r := r)).length = 6 := by
    unfold PrepGW.flipC; rw [ECirc.length_map, length_xW]
  unfold udC
  simp only [List.length_append, ECirc.length_adj]
  unfold udB reflB
  omega

/-- **The gates of a preparation, apart from its exchange.** -/
abbrev prepGW (K₁ q Kh r β : ℕ) : ℕ := q + subBW q + udB K₁ q Kh r β + phB r

/-- **The gate count of a preparation with the words of the wire oracle.** -/
theorem gates_pOpsW_le (pa : PrepA K₁ q Kh r β ↪ P) {T : Type*}
    (ex : ECirc (PW WT (ppW K₁ q Kh r β) ⊕ P)) (t₁ t₂ : T) :
    EOps.gates (pOpsW K₁ Kh β WT pa ex t₁ t₂) ≤ prepGW K₁ q Kh r β + ex.length := by
  unfold pOpsW
  simp only [EOps.gates_append, EOps.gates_ofCirc, EOps.gates, ECirc.length_map]
  have h0 := length_onWs_map (pOffW WT (ppW K₁ q Kh r β) (P := P)) [OG.H]
  have h1 := length_pSubWC_le (K₁ := K₁) (Kh := Kh) (r := r) (β := β) (WT := WT) (paS pa)
  have h2 := length_udC_le (WT := WT) (paG pa) (paR pa) (paX pa)
  have h3 := length_phC_le (K₁ := K₁) (Kh := Kh) (β := β) (WT := WT) (paG pa)
  rw [ECirc.length_map] at h0
  simp only [List.length_singleton, mul_one] at h0
  unfold prepGW
  omega

end Prep

/-! ### A stage -/

section Stage

variable (K₁ q Kh r β L nR mb s : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] [Enum κ]
  (Wch : Type*) [Fintype Wch] [DecidableEq Wch] (WP : Type*) [Fintype WP] [DecidableEq WP]
  (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP) {T : Type*}

/-- The gates of a grid transform with its reference. -/
abbrev qXB (L nR r : ℕ) : ℕ :=
  2 * estar L * (2742 * r + 4587) + 675 * (estar L ^ 2 + 6 * nR * L) +
    618 * (estar L + 2 * nR * L)

/-- **The gates of the core of a grid transform**, on the shared reference: `O(nR L + e_*²)`. -/
abbrev qXC (L nR : ℕ) : ℕ := 675 * (estar L ^ 2 + 6 * nR * L) + 618 * (estar L + 2 * nR * L)

theorem length_g5X_le (hL : 1 ≤ L) (ab : Fin (estar L) → ℤ × ℤ) :
    (g5X K₁ q Kh r β L nR mb Wch WP ab).length ≤ qXB L nR r := by
  unfold g5X qftX
  rw [ECirc.length_map, ECirc.length_map]
  exact GridQ.length_refGridQft_le L nR r ab hL

theorem length_g2X_le (hL : 1 ≤ L) (ab : Fin (estar L) → ℤ × ℤ) :
    (g2X K₁ q Kh r β L nR mb Wch WP ab).length ≤ qXB L nR r := by
  unfold g2X qftAdjX
  rw [ECirc.length_map, ECirc.length_map, ECirc.length_adj]
  exact GridQ.length_refGridQft_le L nR r ab hL

theorem length_g6X_le (hL : 1 ≤ L) (ab : Fin (estar L) → ℤ × ℤ) :
    (g6X K₁ q Kh r β L nR mb Wch WP ab).length ≤ 2 * qXB L nR r := by
  unfold g6X qftAdjX
  rw [ECirc.length_map, List.length_append, ECirc.length_map, ECirc.length_adj]
  have := GridQ.length_refGridQft_le L nR r ab hL
  unfold qXB
  omega

theorem length_c5X_le (hL : 1 ≤ L) : (c5X K₁ q Kh r β L nR mb Wch WP).length ≤ qXC L nR := by
  unfold c5X
  rw [ECirc.length_map]
  exact length_qftCoreX_le _ hL

theorem length_c2X_le (hL : 1 ≤ L) : (c2X K₁ q Kh r β L nR mb Wch WP).length ≤ qXC L nR := by
  unfold c2X
  rw [ECirc.length_map, ECirc.length_adj]
  exact length_qftCoreX_le _ hL

theorem length_c6X_le (hL : 1 ≤ L) : (c6X K₁ q Kh r β L nR mb Wch WP).length ≤ 2 * qXC L nR := by
  unfold c6X
  rw [List.length_append]
  have := length_c2X_le K₁ q Kh r β L nR mb Wch WP hL
  omega

theorem length_g4X_le : (g4X K₁ q Kh r β L nR mb Wch WP ιS).length ≤ LX.ldtB (estar L) mb := by
  unfold g4X dtCX
  rw [ECirc.length_map]
  exact LX.length_lowerLPerm_le _ _ _ _ _ _ _ _ _ _ _ (LX.ldtG_bound _ _ _ _)
    (LX.ldtG_bound _ _ _ _)

/-- The gates of the port tests of one round of amplification. -/
noncomputable abbrev portsBX (K₁ q Kh r β L nR mb : ℕ) : ℕ :=
  LX.lportB (nOutX K₁ q Kh r β L nR mb) 0 +
    LX.lportB (nInX K₁ q Kh r β L nR mb) K₁

theorem length_rOutX_le :
    (rOutX K₁ q Kh r β L nR mb Wch WP ιS).length ≤
      LX.lportB (nOutX K₁ q Kh r β L nR mb) 0 := by
  unfold rOutX rOutCX
  rw [ECirc.length_map]
  exact LX.length_lportC_le _ _ _ _ _ _

theorem length_rInX_le :
    (rInX K₁ q Kh r β L nR mb s κ Wch WP ιS).length ≤
      LX.lportB (nInX K₁ q Kh r β L nR mb) K₁ := by
  unfold rInX rInCX
  rw [ECirc.length_map]
  exact LX.length_lportC_le _ _ _ _ _ _

theorem gates_colPX_le (t₁ t₂ : T) :
    EOps.gates (colPX K₁ q Kh r β L nR mb κ Wch WP ιS t₁ t₂) ≤
      prepGW K₁ q Kh r β + LX.lmixB (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1)) := by
  unfold colPX
  rw [EOps.gates_map]
  exact (gates_pOpsW_le _ _ t₁ t₂).trans
    (Nat.add_le_add_left (LX.length_lpMixC_le _ _ _ _ _ _ _) _)

theorem gates_rowOpsX_le (t₁ t₂ : T) :
    EOps.gates (rowOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS t₁ t₂) ≤
      prepGW K₁ q Kh r β + LX.ldecB (ppW K₁ q Kh r β) := by
  unfold rowOpsX
  rw [EOps.gates_map]
  exact (gates_pOpsW_le _ _ t₁ t₂).trans (Nat.add_le_add_left (LX.length_lpDecC_le _ _ _) _)

/-- The gates of the unamplified input encoder, for transforms of at most `qq` gates. -/
abbrev unInBq (K₁ q Kh r β L _nR mb qq : ℕ) : ℕ :=
  qq + (prepGW K₁ q Kh r β + LX.lmixB (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1))) +
    (qq + (prepGW K₁ q Kh r β + LX.ldecB (ppW K₁ q Kh r β) + (LX.ldtB (estar L) mb + qq)))

/-- The gates of the unamplified input encoder. -/
abbrev unInBX (K₁ q Kh r β L nR mb : ℕ) : ℕ := unInBq K₁ q Kh r β L nR mb (qXB L nR r)

theorem gates_unInOpsG_le {c₅ c₂ : ECirc (StWqX K₁ q Kh r β L nR mb Wch WP)} {qq : ℕ}
    (h5 : c₅.length ≤ qq) (h2 : c₂.length ≤ qq) (tc₁ tc₂ tr₁ tr₂ : T) :
    EOps.gates (unInOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS c₅ c₂ tc₁ tc₂ tr₁ tr₂) ≤
      unInBq K₁ q Kh r β L nR mb qq := by
  unfold unInOpsG
  simp only [EOps.gates_append, EOps.gates_ofCirc, EOps.gates_adj, EOps.gates_map]
  have h1 := gates_colPX_le K₁ q Kh r β L nR mb κ Wch WP ιS tc₁ tc₂
  have h3 := gates_rowOpsX_le K₁ q Kh r β L nR mb s κ Wch WP ιS tr₁ tr₂
  have h4 := length_g4X_le K₁ q Kh r β L nR mb Wch WP ιS
  unfold unInBq
  omega

theorem gates_unOutOpsG_le {c₅ c₂ c₆ : ECirc (StWqX K₁ q Kh r β L nR mb Wch WP)} {qq : ℕ}
    (h5 : c₅.length ≤ qq) (h2 : c₂.length ≤ qq) (h6 : c₆.length ≤ 2 * qq)
    (tc₁ tc₂ tr₁ tr₂ : T) :
    EOps.gates (unOutOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS c₅ c₂ c₆ tc₁ tc₂ tr₁ tr₂) ≤
      unInBq K₁ q Kh r β L nR mb qq + 2 * qq := by
  unfold unOutOpsG
  simp only [EOps.gates_append, EOps.gates_ofCirc, EOps.gates_adj, EOps.gates_map]
  have h1 := gates_colPX_le K₁ q Kh r β L nR mb κ Wch WP ιS tc₁ tc₂
  have h3 := gates_rowOpsX_le K₁ q Kh r β L nR mb s κ Wch WP ιS tr₁ tr₂
  have h4 := length_g4X_le K₁ q Kh r β L nR mb Wch WP ιS
  unfold unInBq
  omega

theorem gates_ampOpsX_le
    (u : List (EOp T (K₁ + CoefW.KW q Kh r β) (StWqX K₁ q Kh r β L nR mb Wch WP))) :
    EOps.gates (ampOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS u) ≤ 3 * EOps.gates u +
      portsBX K₁ q Kh r β L nR mb := by
  unfold ampOpsX
  simp only [EOps.gates_append, EOps.gates_ofCirc, EOps.gates_adj, EOps.gates_map]
  have h1 := length_rOutX_le K₁ q Kh r β L nR mb Wch WP ιS
  have h2 := length_rInX_le K₁ q Kh r β L nR mb s κ Wch WP ιS
  unfold portsBX
  omega

variable {CW : Type*} [Fintype CW] [DecidableEq CW] {Ech : Enc CW Wch} {CWr : Type*}
  {idxEq : CW ≃ (κ ⊕ Fin L) × CWr}

theorem length_swX_le (ci : ChildIdxE Ech idxEq K₁) :
    (swX K₁ q Kh r β L nR mb κ Wch WP ιS ci).length ≤ LX.lbsB K₁ := by
  unfold swX
  exact LX.length_lbinSwapC_le _ _ _ _ _

theorem gates_chOpsX_le (ci : ChildIdxE Ech idxEq K₁)
    (eCh : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))) :
    EOps.gates (chOpsX K₁ q Kh r β L nR mb κ Wch WP ιS ci eCh) ≤
      2 * LX.lbsB K₁ + EOps.gates eCh := by
  unfold chOpsX
  simp only [EOps.gates_append, EOps.gates_ofCirc, EOps.gates_map]
  have h := length_swX_le K₁ q Kh r β L nR mb κ Wch WP ιS ci
  omega

theorem gates_permOpsX_le {PS : Type*} [Fintype PS] [DecidableEq PS]
    (pa : LX.LPDecA (ppW K₁ q Kh r β) ↪ PS) (D : ℕ) (t₁ t₂ : T) :
    EOps.gates (permOpsX K₁ q Kh r β pa D t₁ t₂) ≤ LX.ldecB (ppW K₁ q Kh r β) := by
  unfold permOpsX
  simp only [EOps.gates_append, EOps.gates_ofCirc, EOps.gates, ECirc.length_map]
  have h := LX.length_lpDecC_le (ppW K₁ q Kh r β) D pa
  omega

theorem gates_permX_le (t₁ t₂ : T) :
    EOps.gates (permX K₁ q Kh r β L nR mb s κ Wch WP ιS t₁ t₂) ≤ LX.ldecB (ppW K₁ q Kh r β) := by
  unfold permX
  rw [EOps.gates_map]
  exact gates_permOpsX_le K₁ q Kh r β (pxDc ιS) _ t₁ t₂

/-- The gates of a stage, apart from its child's, for transforms of at most `qq` gates. -/
noncomputable abbrev stGq (K₁ q Kh r β L nR mb qq : ℕ) : ℕ :=
  3 * unInBq K₁ q Kh r β L nR mb qq + portsBX K₁ q Kh r β L nR mb + 2 * LX.lbsB K₁ +
    (3 * (unInBq K₁ q Kh r β L nR mb qq + 2 * qq) + portsBX K₁ q Kh r β L nR mb) +
    LX.ldecB (ppW K₁ q Kh r β)

/-- **The gates of a stage, apart from its child's.** -/
noncomputable abbrev stGX (K₁ q Kh r β L nR mb : ℕ) : ℕ := stGq K₁ q Kh r β L nR mb (qXB L nR r)

/-- **The gates of a stage with the cores of its transforms, apart from its child's**: the
reference is prepared once for all transforms. -/
noncomputable abbrev stGOX (K₁ q Kh r β L nR mb : ℕ) : ℕ := stGq K₁ q Kh r β L nR mb (qXC L nR)

theorem gates_stOpsG_le {c₅ c₂ c₆ : ECirc (StWqX K₁ q Kh r β L nR mb Wch WP)} {qq : ℕ}
    (h5 : c₅.length ≤ qq) (h2 : c₂.length ≤ qq) (h6 : c₆.length ≤ 2 * qq) (tg : Fin 8 → T)
    (ci : ChildIdxE Ech idxEq K₁)
    (eCh : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))) :
    EOps.gates (stOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS c₅ c₂ c₆ tg ci eCh) ≤
      stGq K₁ q Kh r β L nR mb qq + EOps.gates eCh := by
  unfold stOpsG
  simp only [EOps.gates_append, EOps.gates_adj, EOps.gates_map]
  have h1 := gates_ampOpsX_le K₁ q Kh r β L nR mb s κ Wch WP ιS
    (unInOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS c₅ c₂ (tg 0) (tg 1) (tg 2) (tg 3))
  have h2' := gates_unInOpsG_le K₁ q Kh r β L nR mb s κ Wch WP ιS h5 h2 (tg 0) (tg 1) (tg 2)
    (tg 3)
  have h3 := gates_chOpsX_le K₁ q Kh r β L nR mb κ Wch WP ιS ci eCh
  have h4 := gates_ampOpsX_le K₁ q Kh r β L nR mb s κ Wch WP ιS
    (unOutOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS c₅ c₂ c₆ (tg 4) (tg 5) (tg 2) (tg 3))
  have h5' := gates_unOutOpsG_le K₁ q Kh r β L nR mb s κ Wch WP ιS h5 h2 h6 (tg 4) (tg 5)
    (tg 2) (tg 3)
  have h6' := gates_permX_le K₁ q Kh r β L nR mb s κ Wch WP ιS (tg 6) (tg 7)
  unfold stGq
  nlinarith

/-- **The gate count of a stage in elementary gates**: at most `stGX` beyond the child's. -/
theorem gates_stOpsX_le (hL : 1 ≤ L) (ab : Fin (estar L) → ℤ × ℤ) (tg : Fin 8 → T)
    (ci : ChildIdxE Ech idxEq K₁)
    (eCh : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))) :
    EOps.gates (stOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS ab tg ci eCh) ≤
      stGX K₁ q Kh r β L nR mb + EOps.gates eCh :=
  gates_stOpsG_le K₁ q Kh r β L nR mb s κ Wch WP ιS (length_g5X_le K₁ q Kh r β L nR mb Wch WP hL ab)
    (length_g2X_le K₁ q Kh r β L nR mb Wch WP hL ab)
    (length_g6X_le K₁ q Kh r β L nR mb Wch WP hL ab) tg ci eCh

/-- **The gate count of a stage with the cores of its transforms**: at most `stGOX` beyond the
child's. -/
theorem gates_stOpsXO_le (hL : 1 ≤ L) (tg : Fin 8 → T) (ci : ChildIdxE Ech idxEq K₁)
    (eo : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))) :
    EOps.gates (stOpsXO K₁ q Kh r β L nR mb s κ Wch WP ιS tg ci eo) ≤
      stGOX K₁ q Kh r β L nR mb + EOps.gates eo :=
  gates_stOpsG_le K₁ q Kh r β L nR mb s κ Wch WP ιS (length_c5X_le K₁ q Kh r β L nR mb Wch WP hL)
    (length_c2X_le K₁ q Kh r β L nR mb Wch WP hL)
    (length_c6X_le K₁ q Kh r β L nR mb Wch WP hL) tg ci eo

end Stage

end RS

end Refined

end LinearQuerySynthesis
