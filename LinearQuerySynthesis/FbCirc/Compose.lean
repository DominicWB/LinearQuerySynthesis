/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Feedback

/-!
# Two consecutive row-selection stages compose (values)

The second selector of the program reads the child words `16·F̃_{r, k₂+a}`; they are its frame
inputs for the child `F̃ = childQ V (execPerm V) K P t z` viewed on `Fin k₂ ⊕ Fin s₂`.

* `par_valid`: the hypotheses of a stage for any word sizes meeting `Ranges` (as
  `stagePar_valid`), so both selectors can share one word width.
* `frameIn2`: the frame inputs of the second selector.
* **`two_stage_values`**: at a fixed point of the program whose input words hold the numerators
  of `V` (scale `2^{e_V}`) and a grid point `z`, under the hypotheses of `reduceStep_spec`
  (`V` within `e` of a unitary, `16e + 2^{-t} ≤ 1/16`, `d ≥ 256`, `s = ⌊d/128⌋`, the same for
  `k = k₂ + s₂`):
  1. the index words of the first selector list `execRows V`;
  2. the child words hold the numerators of `childQ V (execPerm V) K P t z` at scale `2^{b_S}`;
  3. the index words of the second selector list `execRows` of that child.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace FbC

open SLC SLC.WExp Exec SelC Matrix

/-- **The hypotheses of a stage hold for any word sizes meeting `Ranges`** (the proof of
`stagePar_valid`). -/
theorem par_valid {P : Par} (hr : P.Ranges) (hK : P.K = selDbl P.n) (hb : P.b = selBits P.n)
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {X : Matrix ρ (Fin P.s) QC} {rows : List ρ}
    (hX : ‖cm X‖ ≤ 1) (hs1 : 1 ≤ P.s) (h128 : 128 * P.s ≤ P.n) (hcard : Fintype.card ρ = P.n)
    (hrl : rows.length = P.n) (hnd : rows.Nodup) (hall : ∀ i, i ∈ rows) (hDX : 0 < P.DX) :
    P.Valid X rows := by
  obtain ⟨hg, hbg, hLg, -, -⟩ := Par.g_facts (P := P)
  obtain ⟨b1, b2, b3, b4, b5, c1, c2, c3, c4⟩ := Par.basic (P := P)
  have hE1 : 2 * (P.L * P.L) * 2 ^ P.b < 2 ^ P.E1 := by
    have h1 : 2 * (P.L * P.L) * 2 ^ P.b ≤ 2 * (P.g * P.g * P.g) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hLg hLg) hbg
      have e : 2 * (P.L * P.L) * 2 ^ P.b = 2 * (P.L * P.L * 2 ^ P.b) := by ring
      omega
    have h2 := Par.mono b3 c3
    have : 2 * (P.g * P.g * P.g) ≤ P.Mb := by unfold Par.Mb; omega
    exact lt_of_le_of_lt (h1.trans this) hr.hMb
  have hWt : 18 * P.s * (2 ^ P.K + 1) ^ 2 * (P.DX * P.DX) * 2 ^ P.b * 2 ^ P.b + 1 <
      2 ^ (P.W - 1) := by
    apply le_two_pow_W hr
    have h1 : (2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b * (P.DX * P.DX)) ≤ P.g := by
      unfold Par.g Par.G; omega
    have e : 18 * P.s * (2 ^ P.K + 1) ^ 2 * (P.DX * P.DX) * 2 ^ P.b * 2 ^ P.b =
        18 * (P.s * ((2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b * (P.DX * P.DX)))) := by ring
    have h2 : P.s * ((2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b * (P.DX * P.DX))) ≤
        (P.n + P.s + 1) ^ 2 * (P.g + 1) ^ 3 := Nat.mul_le_mul b2 (h1.trans c1)
    have h3 := Par.mono b3 c4
    rw [e]; unfold Par.Mb; omega
  have hWn : P.n < 2 ^ (P.W - 1) := by
    apply le_two_pow_W hr
    have := Par.mono b1 c4
    unfold Par.Mb; omega
  exact ⟨hX, hs1, h128, hcard, hrl, hnd, hall, hK, hb, hDX, hE1, hWt, hWn⟩

/-- The frame `(16/17) V'_{:,S}` of a matrix within `1/16` of a contraction is a contraction. -/
theorem execFrame_norm {k s : ℕ} (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hs1 : 1 ≤ s)
    (h128 : 128 * s ≤ k + s) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 16) : ‖cm (execFrame V')‖ ≤ 1 := by
  have hcard : Fintype.card (Fin k ⊕ Fin s) = k + s := by simp
  have hY : ‖U.submatrix id Sum.inr‖ ≤ 1 :=
    (norm_submatrix_le U Function.injective_id Sum.inr_injective).trans hU
  have hYe : ‖(cm V').submatrix id Sum.inr - U.submatrix id Sum.inr‖ ≤ e := by
    have : (cm V').submatrix id Sum.inr - U.submatrix id Sum.inr =
        (cm V' - U).submatrix id Sum.inr := by ext a b; simp
    rw [this]; exact (norm_submatrix_le _ Function.injective_id Sum.inr_injective).trans hUe
  have hs1' : 1 ≤ Fintype.card (Fin s) := by rw [Fintype.card_fin]; exact hs1
  have h128' : 128 * Fintype.card (Fin s) ≤ Fintype.card (Fin k ⊕ Fin s) := by
    rw [Fintype.card_fin, hcard]; exact h128
  obtain ⟨hframe, -, -⟩ := robust_selection hY hYe he1 hs1' h128'
  rw [cm_execFrame]; exact hframe

theorem allRows_length (k s : ℕ) : (allRows k s).length = k + s := by simp [allRows]

theorem selRows_eq_execRows {k s : ℕ} (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (dflt : Fin k ⊕ Fin s) :
    selRows (execFrame V') (allRows k s) dflt (k + s) s = execRows V' dflt := rfl

namespace FPar

variable (F : FPar) {G : ℕ → ℤ}

/-! ### The second selector -/

/-- The inputs of the second selector, seen from the stage. -/
def x2 (G : ℕ → ℤ) (u : ℕ) : ℤ := G (u + F.o2)

theorem stage2_fix (hf2 : IsFix F.S2 G F.o2) : F.P2.V (F.x2 G) = F.x2 G := by
  have h := hf2.right
  simp only [List.length_ofFn] at h
  have h' : IsFix (F.P2.prog.map (shift F.o2)) G (F.P2.nIn + F.o2) :=
    IsFix.congr_t h (Nat.add_comm _ _)
  exact F.P2.V_eq_of_fix (isFix_map_shift h')

theorem in2_val (hf2 : IsFix F.S2 G F.o2) {u : ℕ} (hu : u < F.P2.nIn) :
    F.x2 G u = 16 * G (F.fI (u / (2 * F.s2)) (F.k2 + u / 2 % F.s2) (u % 2)) := by
  have := (hf2.left (l₂ := F.P2.prog.map (shift F.o2))).ofFn ⟨u, hu⟩
  simp only [x2, Nat.add_comm u]
  rw [this]
  rfl

/-- The child words represent `C` at scale `2^{b_S}`. -/
def InC (G : ℕ → ℤ) (C : Matrix (Fin F.k) (Fin F.k) QC) : Prop :=
  ∀ i j : Fin F.k, ((G (F.fI i j 0) : ℤ) : ℚ) = (C i j).re * 2 ^ F.bS ∧
    ((G (F.fI i j 1) : ℤ) : ℚ) = (C i j).im * 2 ^ F.bS

/-- The child as a matrix on `Fin k₂ ⊕ Fin s₂` (as the next level of the evaluator sees it). -/
def view2 (C : Matrix (Fin F.k) (Fin F.k) QC) :
    Matrix (Fin F.k2 ⊕ Fin F.s2) (Fin F.k2 ⊕ Fin F.s2) QC :=
  C.submatrix finSumFinEquiv finSumFinEquiv

/-- **The frame inputs of the second selector**: `16·F̃_{r, k₂+a}`, the frame `(16/17) F̃_{:,S}`
of the child at denominator `17·2^{b_S}`. -/
theorem frameIn2 (hf2 : IsFix F.S2 G F.o2) {C : Matrix (Fin F.k) (Fin F.k) QC} (hC : F.InC G C)
    (dflt : Fin F.k2 ⊕ Fin F.s2) :
    F.P2.FrameIn (execFrame (F.view2 C)) (allRows F.k2 F.s2) dflt (F.x2 G) := by
  intro r hr a
  have hrk : r < F.k2 + F.s2 := hr
  have key : ∀ a : Fin F.s2, ∀ p < 2, F.x2 G (mI F.s2 r a p) =
      16 * G (F.fI r (F.k2 + a) p) := by
    intro a p hp
    have hu : mI F.s2 r a p < F.P2.nIn := by
      have := mI_lt (n := F.k) hr a.2 hp
      exact this
    rw [F.in2_val hf2 hu]
    obtain ⟨d1, d2, d3⟩ := dec_mI (s := F.s2) (a := r) (p := p) a.2 hp
    rw [d1, d2, d3]
  have hrow : (allRows F.k2 F.s2).getD r dflt = finSumFinEquiv.symm ⟨r, hrk⟩ :=
    allRows_getD dflt hrk
  have main : ∀ a₀ : Fin F.s2,
      ((F.x2 G (mI F.s2 r a₀ 0) : ℤ) : ℚ) =
        (execFrame (F.view2 C) (finSumFinEquiv.symm ⟨r, hrk⟩) a₀).re *
          ((17 * 2 ^ F.bS : ℕ) : ℚ) ∧
      ((F.x2 G (mI F.s2 r a₀ 1) : ℤ) : ℚ) =
        (execFrame (F.view2 C) (finSumFinEquiv.symm ⟨r, hrk⟩) a₀).im *
          ((17 * 2 ^ F.bS : ℕ) : ℚ) := by
    intro a₀
    have ha : (a₀ : ℕ) < F.s2 := a₀.2
    have hkd : F.k2 + (a₀ : ℕ) < F.k := by unfold k; omega
    obtain ⟨h0, h1⟩ := hC ⟨r, hrk⟩ ⟨F.k2 + a₀, hkd⟩
    have hv : F.view2 C (finSumFinEquiv.symm ⟨r, hrk⟩) (Sum.inr a₀) =
        C ⟨r, hrk⟩ ⟨F.k2 + a₀, hkd⟩ := by
      show C (finSumFinEquiv (finSumFinEquiv.symm (⟨r, hrk⟩ : Fin (F.k2 + F.s2))))
        (finSumFinEquiv (Sum.inr a₀ : Fin F.k2 ⊕ Fin F.s2)) = _
      rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
      rfl
    rw [key a₀ 0 (by norm_num), key a₀ 1 (by norm_num)]
    simp only [execFrame, QC.ofQ_mul]
    rw [hv]
    push_cast
    rw [h0, h1]
    constructor <;> ring
  have := main a
  rw [← hrow] at this
  exact this

/-! ### The two stages -/

/-- The index word of step `j` of the first selector. -/
def idx1 (G : ℕ → ℤ) (j : ℕ) : ℕ := (G (F.nIn0 + F.P1.idxI j)).toNat

/-- The index word of step `j` of the second selector. -/
def idx2 (G : ℕ → ℤ) (j : ℕ) : ℕ := (G (F.o2 + F.P2.idxI j)).toNat

theorem idx1_eq (hf : F.Fixes G) (j : ℕ) : F.idx1 G j = F.P1.pos (F.x1 G) j := by
  unfold idx1 Par.pos
  rw [F.stage1_fix hf]
  simp only [x1, Nat.add_comm]

theorem idx2_eq (hf2 : IsFix F.S2 G F.o2) (j : ℕ) : F.idx2 G j = F.P2.pos (F.x2 G) j := by
  unfold idx2 Par.pos
  rw [F.stage2_fix hf2]
  simp only [x2, Nat.add_comm]

/-- **Two consecutive row-selection stages compose, with the second stage reading the child
matrix produced by the first** (values of the program). At a fixed point of the program whose
input words hold the numerators of `V` (scale `2^{e_V}`) and a grid point `z`, under the
hypotheses of `reduceStep_spec` at both levels, with the evaluator's precision parameters and
word sizes meeting `Ranges` for both selectors:

1. the index words of the first selector list the evaluator's rows `execRows V`;
2. the child words hold the numerators of `childQ V (execPerm V) K P t z` at scale `2^{b_S}`;
3. the index words of the second selector list the evaluator's rows of that child. -/
theorem two_stage_values (hf : F.Fixes G) (hf2 : IsFix F.S2 G F.o2) {V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC}
    (hV : F.InV G V) (z : Grid (2 ^ F.K) F.L) (hz : F.InZ G z) (dflt : Fin F.k ⊕ Fin F.s)
    (dflt2 : Fin F.k2 ⊕ Fin F.s2) (hr1 : F.P1.Ranges) (hr2 : F.P2.Ranges)
    (hd : 256 ≤ F.k + F.s) (hs : F.s = (F.k + F.s) / 128)
    (hd2 : 256 ≤ F.k2 + F.s2) (hs2 : F.s2 = (F.k2 + F.s2) / 128)
    {U : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) ℂ}
    (hU : U ∈ unitaryGroup (Fin F.k ⊕ Fin F.s) ℂ) {e : ℝ} (hUe : ‖cm V - U‖ ≤ e) {t : ℕ}
    (he : 16 * e + (1 / 2 : ℝ) ^ t ≤ 1 / 16)
    (hbS : F.bS = stepBits F.k F.s t) (hbph : F.bph = phaseBits F.s F.K t)
    (hnI : F.nI = stepIters t) :
    (List.range F.s).map (fun j => (allRows F.k F.s).getD (F.idx1 G j) dflt) = execRows V dflt ∧
      F.InC G (childQ V (execPerm V dflt) F.K F.Pm t z).get ∧
      (List.range F.s2).map (fun j => (allRows F.k2 F.s2).getD (F.idx2 G j) dflt2) =
        execRows (F.view2 (childQ V (execPerm V dflt) F.K F.Pm t z).get) dflt2 := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans hUe
  have he1 : e ≤ 1 / 16 := by
    have : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
    linarith
  have hU1 : ‖U‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hU
  -- the first selector
  have hs1 : 1 ≤ F.s := by omega
  have h128 : 128 * F.s ≤ F.k + F.s := by omega
  have hv1 : F.P1.Valid (execFrame V) (allRows F.k F.s) :=
    par_valid hr1 rfl rfl (execFrame_norm V hs1 h128 hU1 hUe he1) hs1 h128 (by simp; rfl)
      (allRows_length _ _) nodup_allRows mem_allRows (by unfold P1; positivity)
  have hx1 := F.frameIn1 hf hV dflt
  have hWd : F.d < 2 ^ (F.W - 1) := hv1.hWn
  have hrows1 := Par.chosen_rows hv1 hx1
  -- the child
  have hC : F.InC G (childQ V (execPerm V dflt) F.K F.Pm t z).get :=
    fun i j => F.child_val hf hV dflt hv1 hWd z hz hbS hbph hnI i j
  -- the second selector: the child is within `16e + 2^{-t}` of a unitary
  obtain ⟨hD, hstep⟩ := reduceStep_spec V dflt hd hs hU hUe he1 F.K F.Pm t z
  set Ch := (childQ V (execPerm V dflt) F.K F.Pm t z).get with hCh
  set Uc := feedback (permMat (execPerm V dflt)⁻¹ * U) (gridPhase F.Pm z) with hUc
  have hUcU : Uc ∈ unitaryGroup (Fin F.k) ℂ :=
    feedback_mem_unitaryGroup (Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hU)
      (gridPhase_mem_unitaryGroup F.Pm z) hD (by norm_num)
  have hU2 : ‖Uc.submatrix (finSumFinEquiv : Fin F.k2 ⊕ Fin F.s2 ≃ Fin (F.k2 + F.s2))
      finSumFinEquiv‖ ≤ 1 :=
    (norm_submatrix_le _ finSumFinEquiv.injective finSumFinEquiv.injective).trans
      (norm_le_one_of_mem_unitaryGroup hUcU)
  have hUe2 : ‖cm (F.view2 Ch) - Uc.submatrix (finSumFinEquiv : Fin F.k2 ⊕ Fin F.s2 ≃ Fin (F.k2 + F.s2))
      finSumFinEquiv‖ ≤ 16 * e + (1 / 2) ^ t := by
    have : cm (F.view2 Ch) - Uc.submatrix (finSumFinEquiv : Fin F.k2 ⊕ Fin F.s2 ≃ Fin (F.k2 + F.s2))
        finSumFinEquiv = (cm Ch - Uc).submatrix finSumFinEquiv finSumFinEquiv := by
      ext a b; rfl
    rw [this]
    exact (norm_submatrix_le _ finSumFinEquiv.injective finSumFinEquiv.injective).trans hstep
  have hs21 : 1 ≤ F.s2 := by omega
  have h1282 : 128 * F.s2 ≤ F.k2 + F.s2 := by omega
  have hv2 : F.P2.Valid (execFrame (F.view2 Ch)) (allRows F.k2 F.s2) :=
    par_valid hr2 rfl rfl (execFrame_norm _ hs21 h1282 hU2 hUe2 he) hs21 h1282 (by simp; rfl)
      (allRows_length _ _) nodup_allRows mem_allRows (by unfold P2; positivity)
  have hx2 := F.frameIn2 hf2 hC dflt2
  have hrows2 := Par.chosen_rows hv2 hx2
  refine ⟨?_, hC, ?_⟩
  · have e1 : (fun j => (allRows F.k F.s).getD (F.idx1 G j) dflt) =
        fun j => (allRows F.k F.s).getD (F.P1.pos (F.x1 G) j) dflt := by
      funext j; rw [F.idx1_eq hf]
    rw [e1]
    exact hrows1
  · have e2 : (fun j => (allRows F.k2 F.s2).getD (F.idx2 G j) dflt2) =
        fun j => (allRows F.k2 F.s2).getD (F.P2.pos (F.x2 G) j) dflt2 := by
      funext j; rw [F.idx2_eq hf2]
    rw [e2]
    exact hrows2

end FPar

end FbC

end LinearQuerySynthesis
