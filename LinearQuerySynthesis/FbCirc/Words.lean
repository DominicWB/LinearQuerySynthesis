/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Mag

/-!
# The setting of two stages and the magnitudes of the words

`FPar.Setting`: a fixed point `G` of the program whose input words hold the numerators of `V` and
the grid point `z`, under the hypotheses of `reduceStep_spec` at both levels and the evaluator's
precision parameters. In this setting every word of the feedback blocks has an explicit bound:

| words | bound |
|---|---|
| `V`, the scanned `W` | `2^{e_V+1}` |
| masks `[dest_r = p]`, bits | `1` |
| destinations | `[0, d)` |
| grid coordinates, exponents | `[0, 2^K)` |
| the sums `s_j` | `(1 + L P) 2^K` |
| the value words of the powering | `2^{b_ph+1}` |
| the factors, the squares | `2^{b_ph+2}`, `2^{2b_ph+3}` |
| `X = D Z̃`, `B Z̃` | `2^{e_V+b_ph+3}` |
| the iterates `H_m` | `2^{b_S+3}` |
| the child | `2^{b_S+1}` |
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace FbC

open SLC SLC.WExp Exec SelC Matrix

theorem part_le_of_toC {x : QC} {c : ℚ} (h : ‖QC.toC x‖ ≤ c) (q : ℕ) : |part q x| ≤ c := by
  have h2 : |((part q x : ℚ) : ℝ)| ≤ ‖QC.toC x‖ := by
    unfold part; split_ifs
    · rw [← QC.toC_re]; exact Complex.abs_re_le_norm _
    · rw [← QC.toC_im]; exact Complex.abs_im_le_norm _
  have h3 : ((|part q x| : ℚ) : ℝ) ≤ ((c : ℚ) : ℝ) := by push_cast; exact h2.trans h
  exact_mod_cast h3

theorem part_entry_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n QC} {c : ℝ} {c' : ℚ} (h : ‖cm A‖ ≤ c) (hc : c ≤ (c' : ℝ)) (i : m) (j : n)
    (q : ℕ) : |part q (A i j)| ≤ c' :=
  part_le_of_toC (((norm_apply_le_norm (cm A) i j).trans h).trans hc) q

theorem natAbs_cmul {a0 a1 b0 b1 : ℤ} {A B : ℕ} (ha0 : a0.natAbs ≤ A) (ha1 : a1.natAbs ≤ A)
    (hb0 : b0.natAbs ≤ B) (hb1 : b1.natAbs ≤ B) (q : ℕ) :
    (if q = 0 then a0 * b0 - a1 * b1 else a0 * b1 + a1 * b0).natAbs ≤ 2 * (A * B) := by
  have m1 : (a0 * b0).natAbs ≤ A * B := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha0 hb0
  have m2 : (a1 * b1).natAbs ≤ A * B := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha1 hb1
  have m3 : (a0 * b1).natAbs ≤ A * B := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha0 hb1
  have m4 : (a1 * b0).natAbs ≤ A * B := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha1 hb0
  split_ifs
  · have := Int.natAbs_sub_le (a0 * b0) (a1 * b1); omega
  · have := Int.natAbs_add_le (a0 * b1) (a1 * b0); omega

namespace FPar

variable (F : FPar)

/-- **The setting of one transition**: a fixed point of the transition blocks whose input words
hold `V` and `z`, under the hypotheses of `reduceStep_spec` and the evaluator's precision. -/
structure TSetting (G : ℕ → ℤ) (V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC)
    (z : Grid (2 ^ F.K) F.L) (dflt : Fin F.k ⊕ Fin F.s)
    (U : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) ℂ) (e : ℝ) (t : ℕ) : Prop where
  hf : F.Fixes G
  hV : F.InV G V
  hz : F.InZ G z
  hr1 : F.P1.Ranges
  hd : 256 ≤ F.k + F.s
  hs : F.s = (F.k + F.s) / 128
  hU : U ∈ unitaryGroup (Fin F.k ⊕ Fin F.s) ℂ
  hUe : ‖cm V - U‖ ≤ e
  he : 16 * e + (1 / 2 : ℝ) ^ t ≤ 1 / 16
  hbS : F.bS = stepBits F.k F.s t
  hbph : F.bph = phaseBits F.s F.K t
  hnI : F.nI = stepIters t
  hPm : 0 < F.Pm
  hk : 0 < F.k

/-- **The setting of two stages**: a transition and the second selector. -/
structure Setting (G : ℕ → ℤ) (V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC)
    (z : Grid (2 ^ F.K) F.L) (dflt : Fin F.k ⊕ Fin F.s)
    (U : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) ℂ) (e : ℝ) (t : ℕ) : Prop
    extends TSetting F G V z dflt U e t where
  hf2 : IsFix F.S2 G F.o2
  hr2 : F.P2.Ranges
  hd2 : 256 ≤ F.k2 + F.s2
  hs2 : F.s2 = (F.k2 + F.s2) / 128

/-- The diagonal of the phase table. -/
def zd (z : Grid (2 ^ F.K) F.L) : Fin F.s → QC := fun j => (phaseQ (s := F.s) F.bph F.K F.Pm z).get j j

namespace TSetting

variable {F} {G : ℕ → ℤ} {V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC}
  {z : Grid (2 ^ F.K) F.L} {dflt : Fin F.k ⊕ Fin F.s}
  {U : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) ℂ} {e : ℝ} {t : ℕ}

theorem e0 (S : F.TSetting G V z dflt U e t) : 0 ≤ e := (norm_nonneg _).trans S.hUe

theorem e1 (S : F.TSetting G V z dflt U e t) : e ≤ 1 / 16 := by
  have : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
  linarith [S.he]

theorem s1 (S : F.TSetting G V z dflt U e t) : 1 ≤ F.s := by have := S.hd; have := S.hs; omega

theorem h128 (S : F.TSetting G V z dflt U e t) : 128 * F.s ≤ F.k + F.s := by have := S.hs; omega

theorem v1 (S : F.TSetting G V z dflt U e t) : F.P1.Valid (execFrame V) (allRows F.k F.s) :=
  par_valid S.hr1 rfl rfl (execFrame_norm V S.s1 S.h128 (norm_le_one_of_mem_unitaryGroup S.hU)
    S.hUe S.e1) S.s1 S.h128 (by simp; rfl) (allRows_length _ _) nodup_allRows mem_allRows
    (by unfold P1; positivity)

theorem x1in (S : F.TSetting G V z dflt U e t) :
    F.P1.FrameIn (execFrame V) (allRows F.k F.s) dflt (F.x1 G) :=
  F.frameIn1 S.hf S.hV dflt

theorem Wd (S : F.TSetting G V z dflt U e t) : F.d < 2 ^ (F.W - 1) := S.v1.hWn

theorem repW (S : F.TSetting G V z dflt U e t) : F.RepW G (permRowsQ (execPerm V dflt) V) :=
  F.scan_val S.hf S.hV dflt S.v1 S.Wd

theorem repZ (S : F.TSetting G V z dflt U e t) : F.RepZ G (F.zd z) :=
  fun j => F.phase_val S.hf z S.hz j.2

theorem inC (S : F.TSetting G V z dflt U e t) :
    F.InC G (childQ V (execPerm V dflt) F.K F.Pm t z).get :=
  fun i j => F.child_val S.hf S.hV dflt S.v1 S.Wd z S.hz S.hbS S.hbph S.hnI i j

/-! ### Norms -/

theorem normV (S : F.TSetting G V z dflt U e t) : ‖cm V‖ ≤ 17 / 16 := by
  have h1 := norm_sub_norm_le (cm V) U
  have h2 := norm_le_one_of_mem_unitaryGroup S.hU
  linarith [S.hUe, S.e1]

theorem normW (S : F.TSetting G V z dflt U e t) :
    ‖cm (permRowsQ (execPerm V dflt) V)‖ ≤ 17 / 16 := by
  have hWu : permMat (execPerm V dflt)⁻¹ * U ∈ unitaryGroup (Fin F.k ⊕ Fin F.s) ℂ :=
    Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) S.hU
  have hWe : ‖cm (permRowsQ (execPerm V dflt) V) - permMat (execPerm V dflt)⁻¹ * U‖ ≤ e := by
    rw [cm_permRowsQ, ← Matrix.mul_sub]
    exact norm_mul_le_of_norm_le_one
      (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup _)) S.hUe
  have := norm_sub_norm_le (cm (permRowsQ (execPerm V dflt) V)) (permMat (execPerm V dflt)⁻¹ * U)
  have := norm_le_one_of_mem_unitaryGroup hWu
  linarith [S.e1]

theorem blkC_le (S : F.TSetting G V z dflt U e t) :
    ‖blkC (cm (permRowsQ (execPerm V dflt) V))‖ ≤ 17 / 16 :=
  (norm_toBlocks₂₁_le _).trans S.normW

theorem blkD_le (S : F.TSetting G V z dflt U e t) :
    ‖blkD (cm (permRowsQ (execPerm V dflt) V))‖ ≤ 9 / 16 := by
  have hD := execPerm_spec V dflt S.hd S.hs (norm_le_one_of_mem_unitaryGroup S.hU) S.hUe S.e1
  have hWe : ‖cm (permRowsQ (execPerm V dflt) V) - permMat (execPerm V dflt)⁻¹ * U‖ ≤ e := by
    rw [cm_permRowsQ, ← Matrix.mul_sub]
    exact norm_mul_le_of_norm_le_one
      (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup _)) S.hUe
  have h1 : ‖blkD (cm (permRowsQ (execPerm V dflt) V)) - blkD (permMat (execPerm V dflt)⁻¹ * U)‖
      ≤ e := by
    have : blkD (cm (permRowsQ (execPerm V dflt) V)) - blkD (permMat (execPerm V dflt)⁻¹ * U) =
        (cm (permRowsQ (execPerm V dflt) V) - permMat (execPerm V dflt)⁻¹ * U).toBlocks₂₂ := by
      ext i j; rfl
    rw [this]; exact (norm_toBlocks₂₂_le _).trans hWe
  have := norm_sub_norm_le (blkD (cm (permRowsQ (execPerm V dflt) V)))
    (blkD (permMat (execPerm V dflt)⁻¹ * U))
  linarith [S.e1]

theorem bph9 (S : F.TSetting G V z dflt U e t) : 9 ≤ F.bph := by
  rw [S.hbph]; exact (step_params F.k F.s F.K t).1

theorem bphK (S : F.TSetting G V z dflt U e t) :
    (4 : ℝ) ^ F.K * (30 * (1 / 2) ^ F.bph) ≤ 1 / 8 := by
  rw [S.hbph]; exact (step_params F.k F.s F.K t).2.1

theorem phase_near (S : F.TSetting G V z dflt U e t) :
    ‖cm (phaseQ (s := F.s) F.bph F.K F.Pm z).get - gridPhase F.Pm z‖ ≤ 1 / 16 := by
  have h := phaseQ_err (s := F.s) S.bph9 S.bphK F.Pm z
  have h2 := (step_params F.k F.s F.K t).2.2.2
  rw [← S.hbph] at h2
  exact h.trans h2

theorem omega_le (S : F.TSetting G V z dflt U e t) :
    ((F.s : ℝ) + F.k) * (1 / 2) ^ F.bS ≤ 3 / 8 := by
  rw [S.hbS]
  unfold stepBits
  set c := Nat.clog 2 (F.k + F.s)
  have hd : ((F.k + F.s : ℕ) : ℝ) ≤ 2 ^ c := by exact_mod_cast Nat.le_pow_clog (by norm_num) _
  have h2 : (0 : ℝ) < 2 ^ c := by positivity
  have e : ((F.s : ℝ) + F.k) * (1 / 2) ^ (t + 5 + c) =
      ((F.k + F.s : ℕ) : ℝ) / 2 ^ c * ((1 / 2) ^ t * (1 / 32)) := by
    push_cast
    rw [pow_add, pow_add, one_div_pow (2 : ℝ) c]
    field_simp
    ring
  rw [e]
  have h3 : ((F.k + F.s : ℕ) : ℝ) / 2 ^ c ≤ 1 := by rw [div_le_one h2]; exact hd
  have h4 : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h5 : (0 : ℝ) ≤ ((F.k + F.s : ℕ) : ℝ) / 2 ^ c := by positivity
  have h6 : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
  calc ((F.k + F.s : ℕ) : ℝ) / 2 ^ c * ((1 / 2) ^ t * (1 / 32)) ≤ 1 * (1 * (1 / 32)) := by gcongr
    _ ≤ 3 / 8 := by norm_num

/-- The child is within `16e + 2^{-t}` of a unitary. -/
theorem child_near (S : F.TSetting G V z dflt U e t) :
    ∃ Uc ∈ unitaryGroup (Fin F.k) ℂ,
      ‖cm (childQ V (execPerm V dflt) F.K F.Pm t z).get - Uc‖ ≤ 16 * e + (1 / 2) ^ t := by
  obtain ⟨hD, hstep⟩ := reduceStep_spec V dflt S.hd S.hs S.hU S.hUe S.e1 F.K F.Pm t z
  exact ⟨_, feedback_mem_unitaryGroup (Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) S.hU)
    (gridPhase_mem_unitaryGroup F.Pm z) hD (by norm_num), hstep⟩

theorem normCh (S : F.TSetting G V z dflt U e t) :
    ‖cm (childQ V (execPerm V dflt) F.K F.Pm t z).get‖ ≤ 17 / 16 := by
  obtain ⟨Uc, hUc, h⟩ := S.child_near
  have h1 := norm_sub_norm_le (cm (childQ V (execPerm V dflt) F.K F.Pm t z).get) Uc
  have h2 := norm_le_one_of_mem_unitaryGroup hUc
  linarith [S.he]

/-! ### The words -/

theorem vI_bd (S : F.TSetting G V z dflt U e t) {i j q : ℕ} (hi : i < F.d) (hj : j < F.d)
    (hq : q < 2) : (G (F.vI i j q)).natAbs ≤ 2 ^ (F.eV + 1) := by
  obtain ⟨h0, h1⟩ := S.hV ⟨i, hi⟩ ⟨j, hj⟩
  have hb := fun q => part_entry_le (c' := 2) S.normV (by norm_num)
    (finSumFinEquiv.symm (⟨i, hi⟩ : Fin (F.k + F.s))) (finSumFinEquiv.symm (⟨j, hj⟩ : Fin (F.k + F.s))) q
  rcases two_cases hq with rfl | rfl
  · exact natAbs_le_pow h0 (hb 0)
  · exact natAbs_le_pow h1 (hb 1)

theorem wI_bd (S : F.TSetting G V z dflt U e t) {p c q : ℕ} (hp : p < F.d) (hc : c < F.d)
    (hq : q < 2) : (G (F.wI p c q)).natAbs ≤ 2 ^ (F.eV + 1) := by
  obtain ⟨h0, h1⟩ := S.repW ⟨p, hp⟩ ⟨c, hc⟩
  have hb := fun q => part_entry_le (c' := 2) S.normW (by norm_num)
    (finSumFinEquiv.symm (⟨p, hp⟩ : Fin (F.k + F.s))) (finSumFinEquiv.symm (⟨c, hc⟩ : Fin (F.k + F.s))) q
  rcases two_cases hq with rfl | rfl
  · exact natAbs_le_pow h0 (hb 0)
  · exact natAbs_le_pow h1 (hb 1)

theorem dest_bd (S : F.TSetting G V z dflt U e t) {r : ℕ} (hr : r < F.d) :
    0 ≤ G (F.dest r) ∧ G (F.dest r) < F.d := by
  have h := Par.dest_spec S.v1 S.x1in (r := r) hr
  rw [F.stage1_fix S.hf, ← F.dest_val] at h
  obtain ⟨h1, h2, -⟩ := h
  refine ⟨h1, ?_⟩
  have : ((G (F.dest r)).toNat : ℤ) < F.d := by exact_mod_cast h2
  rwa [Int.toNat_of_nonneg h1] at this

theorem eqI_bd (S : F.TSetting G V z dflt U e t) {r p : ℕ} (hr : r < F.d) (hp : p < F.d) :
    (G (F.eqI r p)).natAbs ≤ 1 := by
  obtain ⟨h1, h2⟩ := S.dest_bd hr
  have hW := S.Wd
  have hW' : (F.d : ℤ) < 2 ^ (F.W - 1) := by exact_mod_cast hW
  rw [F.eq_val S.hf hr hp ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  split_ifs <;> simp

theorem zI0_bd (S : F.TSetting G V z dflt U e t) : 0 ≤ G F.zI0 ∧ G F.zI0 < 2 ^ F.K := by
  rw [S.hz.1]
  have := ZMod.val_lt z.1
  exact ⟨by positivity, by exact_mod_cast this⟩

theorem zIl_bd (S : F.TSetting G V z dflt U e t) {l : ℕ} (hl : l < F.L) :
    0 ≤ G (F.zIl l) ∧ G (F.zIl l) < 2 ^ F.K := by
  have := S.hz.2 ⟨l, hl⟩
  simp only at this
  rw [this]
  have := ZMod.val_lt (z.2 ⟨l, hl⟩)
  exact ⟨by positivity, by exact_mod_cast this⟩

theorem sI_bd (S : F.TSetting G V z dflt U e t) {j : ℕ} (hj : j < F.s) :
    (G (F.sI j)).natAbs ≤ (1 + F.L * F.Pm) * 2 ^ F.K := by
  rw [F.phE_sum S.hf hj]
  obtain ⟨a0, a1⟩ := S.zI0_bd
  have hc : ∀ l, (F.coef j l : ℤ) < F.Pm := fun l => by
    have := Nat.mod_lt ((j + 1) ^ (l + 1)) S.hPm
    unfold coef; exact_mod_cast this
  have hterm : ∀ l ∈ Finset.range F.L, 0 ≤ (F.coef j l : ℤ) * G (F.zIl l) ∧
      (F.coef j l : ℤ) * G (F.zIl l) ≤ F.Pm * 2 ^ F.K := by
    intro l hl
    obtain ⟨b0, b1⟩ := S.zIl_bd (Finset.mem_range.1 hl)
    have hc0 : (0 : ℤ) ≤ F.coef j l := by positivity
    exact ⟨mul_nonneg hc0 b0, mul_le_mul (hc l).le b1.le b0 (by positivity)⟩
  have hs0 : 0 ≤ ∑ l ∈ Finset.range F.L, (F.coef j l : ℤ) * G (F.zIl l) :=
    Finset.sum_nonneg fun l hl => (hterm l hl).1
  have hs1 : ∑ l ∈ Finset.range F.L, (F.coef j l : ℤ) * G (F.zIl l) ≤ F.L * (F.Pm * 2 ^ F.K) := by
    calc ∑ l ∈ Finset.range F.L, (F.coef j l : ℤ) * G (F.zIl l)
        ≤ ∑ _l ∈ Finset.range F.L, (F.Pm * 2 ^ F.K : ℤ) := Finset.sum_le_sum fun l hl => (hterm l hl).2
      _ = F.L * (F.Pm * 2 ^ F.K) := by simp
  have : (G F.zI0 + ∑ l ∈ Finset.range F.L, (F.coef j l : ℤ) * G (F.zIl l)).natAbs =
      (G F.zI0 + ∑ l ∈ Finset.range F.L, (F.coef j l : ℤ) * G (F.zIl l)).toNat := by
    have h0 : 0 ≤ G F.zI0 + ∑ l ∈ Finset.range F.L, (F.coef j l : ℤ) * G (F.zIl l) := by linarith
    omega
  have h2 : G F.zI0 + ∑ l ∈ Finset.range F.L, (F.coef j l : ℤ) * G (F.zIl l) ≤
      ((1 + F.L * F.Pm) * 2 ^ F.K : ℕ) := by
    push_cast; nlinarith
  omega

theorem cI_bd (S : F.TSetting G V z dflt U e t) {j : ℕ} (hj : j < F.s) :
    0 ≤ G (F.cI j) ∧ G (F.cI j) < 2 ^ F.K := by
  rw [F.phE_exp S.hf hj]
  have h2 : (0 : ℤ) < 2 ^ F.K := by positivity
  exact ⟨Int.emod_nonneg _ h2.ne', Int.emod_lt_of_pos _ h2⟩

theorem cI_eq (S : F.TSetting G V z dflt U e t) {j : ℕ} (hj : j < F.s) :
    G (F.cI j) = ((G (F.cI j)).toNat : ℤ) := (Int.toNat_of_nonneg (S.cI_bd hj).1).symm

theorem bit_bd (S : F.TSetting G V z dflt U e t) {j i : ℕ} (hj : j < F.s) (hi : i < F.K) :
    (G (F.bitI j i)).natAbs ≤ 1 := by
  rw [F.bit_val S.hf hj hi (S.cI_eq hj)]
  have : (G (F.cI j)).toNat / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
  simp only [Int.natAbs_natCast]
  omega

theorem vp_bd (S : F.TSetting G V z dflt U e t) {j m q : ℕ} (hj : j < F.s) (hm : m ≤ F.K)
    (hq : q < 2) : (G (F.vpI j m q)).natAbs ≤ 2 ^ (F.bph + 1) := by
  set c := (G (F.cI j)).toNat with hcdef
  have hcK : c < 2 ^ F.K := by
    have h1 := (S.cI_bd hj).2
    have h0 := (S.cI_bd hj).1
    have e : ((c : ℕ) : ℤ) = G (F.cI j) := Int.toNat_of_nonneg h0
    have h3 : ((c : ℕ) : ℤ) < ((2 ^ F.K : ℕ) : ℤ) := by push_cast; rw [e]; exact h1
    exact_mod_cast h3
  obtain ⟨h0, h1⟩ := F.chain_val S.hf hj (S.cI_eq hj) m hm
  have hlt : c / 2 ^ (F.K - m) < 2 ^ m := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' hm]; exact hcK
  rw [← qpow_eq_top _ _ _ _ hlt] at h0 h1
  have hn := qpow_norm S.bph9 S.bphK (c := c / 2 ^ (F.K - m))
    (lt_of_le_of_lt (Nat.div_le_self _ _) hcK)
  have hb := fun q => part_le_of_toC (c := 2) (hn.trans (by norm_num)) q
  rcases two_cases hq with rfl | rfl
  · exact natAbs_le_pow h0 (hb 0)
  · exact natAbs_le_pow h1 (hb 1)

theorem wre_bd (S : F.TSetting G V z dflt U e t) : F.wre.natAbs ≤ 2 ^ (F.bph + 1) :=
  natAbs_le_pow F.wre_eq (part_le_of_toC (c := 2)
    ((rootQ_norm (by have := S.bph9; omega) F.K).trans (by norm_num)) 0)

theorem wim_bd (S : F.TSetting G V z dflt U e t) : F.wim.natAbs ≤ 2 ^ (F.bph + 1) :=
  natAbs_le_pow F.wim_eq (part_le_of_toC (c := 2)
    ((rootQ_norm (by have := S.bph9; omega) F.K).trans (by norm_num)) 1)

theorem st_bd (S : F.TSetting G V z dflt U e t) {j m : ℕ} (hj : j < F.s) (hm : m < F.K) :
    (G (F.stI j m 0)).natAbs ≤ 2 ^ (F.bph + 2) ∧ (G (F.stI j m 1)).natAbs ≤ 2 ^ (F.bph + 2) ∧
      (G (F.stI j m 2)).natAbs ≤ 2 ^ (2 * F.bph + 3) ∧
      (G (F.stI j m 3)).natAbs ≤ 2 ^ (2 * F.bph + 3) := by
  obtain ⟨e0, e1, e2, e3, -, -⟩ := F.phE_step S.hf hj hm
  have hb := S.bit_bd hj (i := F.K - 1 - m) (by omega)
  have hv0 := S.vp_bd hj (m := m) hm.le (q := 0) (by norm_num)
  have hv1 := S.vp_bd hj (m := m) hm.le (q := 1) (by norm_num)
  have hre := S.wre_bd
  have him := S.wim_bd
  have hone : F.one.natAbs = 2 ^ F.bph := by unfold one; rw [Int.natAbs_pow]; rfl
  have p1 : 2 ^ (F.bph + 1) = 2 * 2 ^ F.bph := by rw [pow_succ]; ring
  have p2 : 2 ^ (F.bph + 2) = 4 * 2 ^ F.bph := by rw [pow_add]; ring
  have p3 : 2 ^ (2 * F.bph + 3) = 8 * (2 ^ F.bph * 2 ^ F.bph) := by
    rw [show 2 * F.bph + 3 = F.bph + F.bph + 3 by ring, pow_add, pow_add]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0]
    have h1 := Int.natAbs_add_le F.one (G (F.bitI j (F.K - 1 - m)) * (F.wre - F.one))
    have h2 : (G (F.bitI j (F.K - 1 - m)) * (F.wre - F.one)).natAbs ≤ 1 * (2 ^ (F.bph + 1) + 2 ^ F.bph) := by
      rw [Int.natAbs_mul]
      refine Nat.mul_le_mul hb ?_
      have := Int.natAbs_sub_le F.wre F.one
      omega
    omega
  · rw [e1, Int.natAbs_mul]
    have := Nat.mul_le_mul hb him
    omega
  · rw [e2]
    have h1 := Int.natAbs_sub_le (G (F.vpI j m 0) * G (F.vpI j m 0)) (G (F.vpI j m 1) * G (F.vpI j m 1))
    rw [Int.natAbs_mul, Int.natAbs_mul] at h1
    have h2 := Nat.mul_le_mul hv0 hv0
    have h3 := Nat.mul_le_mul hv1 hv1
    rw [p1] at h2 h3
    rw [p3]
    nlinarith
  · rw [e3, Int.natAbs_mul, Int.natAbs_mul]
    have h2 := Nat.mul_le_mul hv0 hv1
    rw [p1] at h2
    rw [p3]
    have h22 : (2 : ℤ).natAbs = 2 := rfl
    rw [h22]
    nlinarith

theorem xI_bd (S : F.TSetting G V z dflt U e t) {i l q : ℕ} (hi : i < F.s) (hl : l < F.s)
    (hq : q < 2) : (G (F.xI i l q)).natAbs ≤ 2 ^ (F.eV + F.bph + 3) := by
  rw [F.x_at S.hf hi hl hq, xE, SelC.eval_cmulE]
  have hkd : ∀ a < F.s, F.k + a < F.d := fun a ha => by unfold d; omega
  have h := natAbs_cmul (S.wI_bd (hkd i hi) (hkd l hl) (q := 0) (by norm_num))
    (S.wI_bd (hkd i hi) (hkd l hl) (q := 1) (by norm_num))
    (S.vp_bd hl le_rfl (q := 0) (by norm_num)) (S.vp_bd hl le_rfl (q := 1) (by norm_num)) q
  refine h.trans (le_of_eq ?_)
  rw [show F.eV + F.bph + 3 = (F.eV + 1) + (F.bph + 1) + 1 by ring, pow_add _ _ 1, pow_add]
  ring

theorem bzI_bd (S : F.TSetting G V z dflt U e t) {i l q : ℕ} (hi : i < F.k) (hl : l < F.s)
    (hq : q < 2) : (G (F.bzI i l q)).natAbs ≤ 2 ^ (F.eV + F.bph + 3) := by
  rw [F.bz_at S.hf hi hl hq, bzE, SelC.eval_cmulE]
  have hid : i < F.d := by unfold d; omega
  have hld : F.k + l < F.d := by unfold d; omega
  have h := natAbs_cmul (S.wI_bd hid hld (q := 0) (by norm_num))
    (S.wI_bd hid hld (q := 1) (by norm_num))
    (S.vp_bd hl le_rfl (q := 0) (by norm_num)) (S.vp_bd hl le_rfl (q := 1) (by norm_num)) q
  refine h.trans (le_of_eq ?_)
  rw [show F.eV + F.bph + 3 = (F.eV + 1) + (F.bph + 1) + 1 by ring, pow_add _ _ 1, pow_add]
  ring

theorem hI_bd (S : F.TSetting G V z dflt U e t) {m i j q : ℕ} (hm : m ≤ F.nI) (hi : i < F.s)
    (hj : j < F.k) (hq : q < 2) : (G (F.hI m i j q)).natAbs ≤ 2 ^ (F.bS + 3) := by
  obtain ⟨h0, h1⟩ := F.h_val S.hf S.repW S.repZ m hm ⟨i, hi⟩ ⟨j, hj⟩
  have hZt : (phaseQ (s := F.s) F.bph F.K F.Pm z).get = diagonal (F.zd z) := F.phaseQ_get_diag z
  have hnear : ‖cm (diagonal (F.zd z)) - gridPhase F.Pm z‖ ≤ 1 / 16 := by
    rw [← hZt]; exact S.phase_near
  have hn := neuIter_norm (W := permRowsQ (execPerm V dflt) V) (Zt := diagonal (F.zd z))
    (norm_le_one_of_mem_unitaryGroup (gridPhase_mem_unitaryGroup F.Pm z)) S.blkC_le S.blkD_le
    hnear S.omega_le m
  have hb := fun q => part_entry_le (c' := 7) hn (by norm_num) (⟨i, hi⟩ : Fin F.s)
    (⟨j, hj⟩ : Fin F.k) q
  have h8 : (7 : ℚ) * 2 ^ F.bS ≤ ((2 ^ (F.bS + 3) : ℕ) : ℚ) := by
    push_cast; rw [pow_add]; have : (0 : ℚ) ≤ 2 ^ F.bS := by positivity
    linarith
  rcases two_cases hq with rfl | rfl
  · exact natAbs_le_of h0 (by positivity) (hb 0) h8
  · exact natAbs_le_of h1 (by positivity) (hb 1) h8

theorem fI_bd (S : F.TSetting G V z dflt U e t) {i j q : ℕ} (hi : i < F.k) (hj : j < F.k)
    (hq : q < 2) : (G (F.fI i j q)).natAbs ≤ 2 ^ (F.bS + 1) := by
  obtain ⟨h0, h1⟩ := S.inC ⟨i, hi⟩ ⟨j, hj⟩
  have hb := fun q => part_entry_le (c' := 2) S.normCh (by norm_num) (⟨i, hi⟩ : Fin F.k)
    (⟨j, hj⟩ : Fin F.k) q
  rcases two_cases hq with rfl | rfl
  · exact natAbs_le_pow h0 (hb 0)
  · exact natAbs_le_pow h1 (hb 1)

end TSetting

namespace Setting

variable {F} {G : ℕ → ℤ} {V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC}
  {z : Grid (2 ^ F.K) F.L} {dflt : Fin F.k ⊕ Fin F.s}
  {U : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) ℂ} {e : ℝ} {t : ℕ}

theorem s21 (S : F.Setting G V z dflt U e t) : 1 ≤ F.s2 := by have := S.hd2; have := S.hs2; omega

theorem h1282 (S : F.Setting G V z dflt U e t) : 128 * F.s2 ≤ F.k2 + F.s2 := by
  have := S.hs2; omega

theorem v2 (S : F.Setting G V z dflt U e t) :
    F.P2.Valid (execFrame (F.view2 (childQ V (execPerm V dflt) F.K F.Pm t z).get))
      (allRows F.k2 F.s2) := by
  obtain ⟨Uc, hUc, hstep⟩ := S.child_near
  have hU2 : ‖Uc.submatrix (finSumFinEquiv : Fin F.k2 ⊕ Fin F.s2 ≃ Fin (F.k2 + F.s2))
      finSumFinEquiv‖ ≤ 1 :=
    (norm_submatrix_le _ finSumFinEquiv.injective finSumFinEquiv.injective).trans
      (norm_le_one_of_mem_unitaryGroup hUc)
  have hUe2 : ‖cm (F.view2 (childQ V (execPerm V dflt) F.K F.Pm t z).get) -
      Uc.submatrix (finSumFinEquiv : Fin F.k2 ⊕ Fin F.s2 ≃ Fin (F.k2 + F.s2)) finSumFinEquiv‖ ≤
        16 * e + (1 / 2) ^ t := by
    have : cm (F.view2 (childQ V (execPerm V dflt) F.K F.Pm t z).get) -
        Uc.submatrix (finSumFinEquiv : Fin F.k2 ⊕ Fin F.s2 ≃ Fin (F.k2 + F.s2)) finSumFinEquiv =
        (cm (childQ V (execPerm V dflt) F.K F.Pm t z).get - Uc).submatrix finSumFinEquiv
          finSumFinEquiv := by
      ext a b; rfl
    rw [this]
    exact (norm_submatrix_le _ finSumFinEquiv.injective finSumFinEquiv.injective).trans hstep
  exact par_valid S.hr2 rfl rfl (execFrame_norm _ S.s21 S.h1282 hU2 hUe2 S.he) S.s21 S.h1282
    (by simp; rfl) (allRows_length _ _) nodup_allRows mem_allRows (by unfold P2; positivity)

theorem x2in (S : F.Setting G V z dflt U e t) (dflt2 : Fin F.k2 ⊕ Fin F.s2) :
    F.P2.FrameIn (execFrame (F.view2 (childQ V (execPerm V dflt) F.K F.Pm t z).get))
      (allRows F.k2 F.s2) dflt2 (F.x2 G) :=
  F.frameIn2 S.hf2 S.inC dflt2

end Setting


end FPar

end FbC

end LinearQuerySynthesis
