/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.DecOutT

/-!
# Counted generation: the cost of the decoder and of the output block

* `DecT.decC`, `decC_val`, `decC_cost_le`: the counted decoder, `Prm.Dec`, at a cost of at most
  `decOps · cB Z`, `decOps = 924 (J + 1) + 132 J L + 3 J L A_w + 21 (J + 1) A_w`.
* `OutT.outC`, `outC_val`, `outC_cost_le`: the counted output block, `Prm.Out`, at a cost of at most
  `outOps · cB Z`, linear in the largest dimension `D` of the levels: `375 + 95 J + 10 J K₁ + 51 (J + K₁ + 5) D + 4 J²
  + 105 K₁ + 6 K₁²`.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp SelC FbC Prm

attribute [local irreducible] Exec.cN

namespace DecT

variable (n p : ℕ)

theorem decT_cdA : decT.cdA [] = (14, 2) := by decide

/-- The operations of the decoder. -/
def decOps : ℕ :=
  924 + J n * 924 + J n * L n p * 132 + J n * L n p * Aw n p * 3 + J n * Aw n p * 21 + Aw n p * 21

theorem decT_ob (W : ℕ) : decT.ob (env n p W) [] = decOps n p := by
  simp only [decT, decET, levET, dLT, SelT.divT, FPT.geZG, PE.ob, TE.ob, NE.ob, NE.vb, ZE.ob, en1,
    en14, decOps]
  ring

/-- **The counted decoder.** -/
def decC (W : ℕ) : Cnt (List WExp) := decT.evalC (env n p W) 0 []

theorem decC_val (W : ℕ) : (decC n p W).val = Dec n p W := by
  rw [decC, PE.evalC_val_zero, decT_eval]

/-- **The cost of the counted decoder**, when its parameters are at most `M` and `14 M² < 2^Z`. -/
theorem decC_cost_le (W : ℕ) {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB (env n p W) M) (hZ : 1 ≤ Z)
    (h : 14 * M ^ 2 < 2 ^ Z) : (decC n p W).cost ≤ decOps n p * cB Z := by
  have h1 := PE.cost_le_of_cdA (E := env n p W) (b := 0) decT hM hE (tabOK n p W) hZ
    (by positivity) (by rw [decT_cdA]; exact h)
  rwa [decT_ob] at h1

end DecT

namespace OutT

variable (n p : ℕ)

theorem outT_cdA : outT.cdA [] = (13, 2) := by decide

/-- The operations of the output block, the dimensions of the levels at most `D`. -/
def outOps (D : ℕ) : ℕ :=
  375 + J n * 95 + J n * K₁ n p * 10 + J n * D * 51 + J n ^ 2 * 4 + K₁ n p * 105 +
    K₁ n p * D * 51 + K₁ n p ^ 2 * 6 + D * 255

theorem outT_ob (W E1 oO : ℕ) (bpos : ℕ → ℕ) :
    outT.ob (env n p W E1 oO bpos) [] = outOps n p (lmax (tabs n p W E1 bpos 0)) := by
  simp only [outT, outET, wET, w6ET, w7ET, eqWT, dLT, dPT, FPT.geZG, PE.ob, TE.ob, NE.ob, NE.vb,
    ZE.ob, en1, en2, en6, outOps]
  show _ = _ + J n * (env n p W E1 oO bpos).tnB 0 * 51 + _ + _ + K₁ n p * (env n p W E1 oO bpos).tnB 0 * 51 +
    _ + (env n p W E1 oO bpos).tnB 0 * 255
  ring

theorem outOps_mono {D D' : ℕ} (h : D ≤ D') : outOps n p D ≤ outOps n p D' := by
  unfold outOps
  have h1 : J n * D * 51 ≤ J n * D' * 51 := by gcongr
  have h2 : K₁ n p * D * 51 ≤ K₁ n p * D' * 51 := by gcongr
  omega

/-- The largest dimension of the levels bounds the table of dimensions. -/
theorem lmax_dims_le (W E1 : ℕ) (bpos : ℕ → ℕ) {D : ℕ} (hD : ∀ c < J n, dimL n (c + 1) ≤ D) :
    lmax (tabs n p W E1 bpos 0) ≤ D :=
  lmax_le fun x hx => by
    simp only [tabs, List.mem_map, List.mem_range] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    exact hD c hc

/-- **The counted output block.** -/
def outC (W E1 oO : ℕ) (bpos : ℕ → ℕ) : Cnt (List WExp) := outT.evalC (env n p W E1 oO bpos) 0 []

theorem outC_val (W E1 oO : ℕ) (bpos : ℕ → ℕ) : (outC n p W E1 oO bpos).val = Out n p W E1 oO bpos := by
  rw [outC, PE.evalC_val_zero, outT_eval]

/-- **The cost of the counted output block**, when its parameters are at most `M`, `13 M² < 2^Z` and
the dimensions of the levels are at most `D`. -/
theorem outC_cost_le (W E1 oO : ℕ) (bpos : ℕ → ℕ) {M Z D : ℕ} (hM : 1 ≤ M)
    (hE : EnvB (env n p W E1 oO bpos) M) (hZ : 1 ≤ Z) (h : 13 * M ^ 2 < 2 ^ Z)
    (hD : ∀ c < J n, dimL n (c + 1) ≤ D) : (outC n p W E1 oO bpos).cost ≤ outOps n p D * cB Z := by
  have h1 := PE.cost_le_of_cdA (E := env n p W E1 oO bpos) (b := 0) outT hM hE
    (tabOK n p W E1 oO bpos) hZ (by positivity) (by rw [outT_cdA]; exact h)
  rw [outT_ob] at h1
  exact h1.trans (Nat.mul_le_mul_right _ (outOps_mono n p (lmax_dims_le n p W E1 bpos hD)))

end OutT

end Gen

end LinearQuerySynthesis
