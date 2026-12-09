/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Phase

/-!
# The values of the program of two stages, III: the feedback update

From the scanned matrix `W = P_π⁻¹ V` (scale `2^{e_V}`) and the phases `ζ_j` (scale `2^{b_ph}`),
the blocks `Xb`, `BZb`, `Hb`, `Fb` compute

* `X = D Z̃` and `B Z̃` (scale `2^{e_V + b_ph}`, exact products),
* the iterates `H_0 = 0`, `H_{m+1} = rnd_{b_S}(C + X H_m)` (scale `2^{b_S}`), and
* the child `F̃ = rnd_{b_S}(A + (B Z̃) H_{n_I})` (scale `2^{b_S}`),

each rounding being one arithmetic shift of an exact numerator of scale `2^{e_V + b_ph + b_S}` by
`e_V + b_ph`: the floor of the evaluator's rounding (`rndQ`), at the same steps.

* **`child_val`**: with `b_S = stepBits k s t`, `b_ph = phaseBits s K t`, `n_I = stepIters t`, the
  child words hold the numerators of `Exec.childQ V (execPerm V dflt) K P t z` at scale `2^{b_S}`.
-/

open scoped Matrix

namespace LinearQuerySynthesis

namespace FbC

open SLC SLC.WExp Exec SelC Matrix
open SelC.Par (cmulE)

/-- Part `q` of a Gaussian rational: the real part for `q = 0`, the imaginary part otherwise. -/
def part (q : ℕ) (x : QC) : ℚ := if q = 0 then x.re else x.im

theorem part_zero (x : QC) : part 0 x = x.re := rfl

theorem part_one (x : QC) : part 1 x = x.im := rfl

theorem part_add (q : ℕ) (x y : QC) : part q (x + y) = part q x + part q y := by
  unfold part; split_ifs <;> rfl

theorem part_sum {ι : Type*} (q : ℕ) (t : Finset ι) (f : ι → QC) :
    part q (∑ i ∈ t, f i) = ∑ i ∈ t, part q (f i) := by
  unfold part; split_ifs
  · exact re_finsum t f
  · exact im_finsum t f

theorem part_rndC (q b : ℕ) (x : QC) : part q (rndC b x) = rndQ b (part q x) := by
  unfold part rndC; split_ifs <;> rfl

theorem two_cases {q : ℕ} (hq : q < 2) : q = 0 ∨ q = 1 := by omega

/-- **One complex product** of represented numbers. -/
theorem cmul_part {G : ℕ → ℤ} {q : ℕ} (hq : q < 2) {a0 a1 b0 b1 : ℕ} {P Q : QC} {Sa Sb : ℚ}
    (ha0 : ((G a0 : ℤ) : ℚ) = P.re * Sa) (ha1 : ((G a1 : ℤ) : ℚ) = P.im * Sa)
    (hb0 : ((G b0 : ℤ) : ℚ) = Q.re * Sb) (hb1 : ((G b1 : ℤ) : ℚ) = Q.im * Sb) :
    (((cmulE q (var a0) (var a1) (var b0) (var b1)).eval G : ℤ) : ℚ) = part q (P * Q) * (Sa * Sb) := by
  rw [SelC.eval_cmulE]
  rcases two_cases hq with rfl | rfl
  · rw [ite_eq_left (rfl : (0 : ℕ) = 0), part_zero, QC.mul_re]
    push_cast
    rw [ha0, ha1, hb0, hb1]
    ring
  · rw [ite_eq_right (one_ne_zero : (1 : ℕ) ≠ 0), part_one, QC.mul_im]
    push_cast
    rw [ha0, ha1, hb0, hb1]
    ring

theorem dec3 {a b q n : ℕ} (hb : b < n) (hq : q < 2) :
    (2 * (a * n + b) + q) / 2 / n = a ∧ (2 * (a * n + b) + q) / 2 % n = b ∧
      (2 * (a * n + b) + q) % 2 = q := by
  have hn : 0 < n := by omega
  have e0 : (2 * (a * n + b) + q) / 2 = a * n + b := by omega
  rw [e0]
  refine ⟨?_, ?_, by omega⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- The word of a block of entries `(a, b, q)` of an `m × n` complex matrix. -/
theorem blk3_at {G : ℕ → ℤ} {m n o : ℕ} {E : ℕ → ℕ → ℕ → WExp}
    (h : IsFix (List.ofFn fun u : Fin (2 * (m * n)) => E (u / 2 / n) (u / 2 % n) (u % 2)) G o)
    {a b q : ℕ} (ha : a < m) (hb : b < n) (hq : q < 2) :
    G (o + (2 * (a * n + b) + q)) = (E a b q).eval G := by
  have hu : 2 * (a * n + b) + q < 2 * (m * n) := by have := idx_lt ha hb; omega
  have := h.ofFn ⟨2 * (a * n + b) + q, hu⟩
  obtain ⟨d1, d2, d3⟩ := dec3 (a := a) hb hq
  simp only at this
  rw [d1, d2, d3] at this
  exact this

theorem fs_symm_castAdd {k s : ℕ} (a : Fin k) (h : (a : ℕ) < k + s) :
    finSumFinEquiv.symm (⟨a, h⟩ : Fin (k + s)) = Sum.inl a := by
  have : (⟨a, h⟩ : Fin (k + s)) = Fin.castAdd s a := rfl
  rw [this, finSumFinEquiv_symm_apply_castAdd]

namespace FPar

variable (F : FPar) {G : ℕ → ℤ}

/-! ### The words of the blocks -/

theorem x_at (hf : F.Fixes G) {i l q : ℕ} (hi : i < F.s) (hl : l < F.s) (hq : q < 2) :
    G (F.xI i l q) = (F.xE i l q).eval G := by
  have h := hf.xb
  unfold Xb at h
  exact blk3_at h hi hl hq

theorem bz_at (hf : F.Fixes G) {i l q : ℕ} (hi : i < F.k) (hl : l < F.s) (hq : q < 2) :
    G (F.bzI i l q) = (F.bzE i l q).eval G := by
  have h := hf.bzb
  unfold BZb at h
  have := blk3_at h hi hl hq
  rw [← this]
  rfl

theorem f_at (hf : F.Fixes G) {i j q : ℕ} (hi : i < F.k) (hj : j < F.k) (hq : q < 2) :
    G (F.fI i j q) = (F.fE i j q).eval G := by
  have h := hf.fb
  unfold Fb at h
  exact blk3_at h hi hj hq

theorem h_at (hf : F.Fixes G) {m i j q : ℕ} (hm : m ≤ F.nI) (hi : i < F.s) (hj : j < F.k)
    (hq : q < 2) :
    G (F.hI m i j q) = (F.hAt (m * F.hsz + (2 * (i * F.k + j) + q))).eval G := by
  have hr : 2 * (i * F.k + j) + q < F.hsz := by
    have := idx_lt hi hj; unfold hsz; omega
  have hu : m * F.hsz + (2 * (i * F.k + j) + q) < (F.nI + 1) * F.hsz := by
    have : (m + 1) * F.hsz ≤ (F.nI + 1) * F.hsz := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this; omega
  have h := hf.hb
  unfold Hb at h
  exact h.ofFn ⟨_, hu⟩

theorem h_zero (hf : F.Fixes G) {i j q : ℕ} (hi : i < F.s) (hj : j < F.k) (hq : q < 2) :
    G (F.hI 0 i j q) = 0 := by
  have hr : 2 * (i * F.k + j) + q < F.hsz := by
    have := idx_lt hi hj; unfold hsz; omega
  rw [F.h_at hf (Nat.zero_le _) hi hj hq, hAt, zero_mul, zero_add, ite_eq_left hr]
  rfl

theorem h_succ (hf : F.Fixes G) {m i j q : ℕ} (hm : m + 1 ≤ F.nI) (hi : i < F.s) (hj : j < F.k)
    (hq : q < 2) : G (F.hI (m + 1) i j q) = (F.hE m i j q).eval G := by
  have hr : 2 * (i * F.k + j) + q < F.hsz := by
    have := idx_lt hi hj; unfold hsz; omega
  have hpos : 0 < F.hsz := by omega
  rw [F.h_at hf hm hi hj hq, hAt, ite_eq_right (by rw [Nat.succ_mul]; omega)]
  have e1 : ((m + 1) * F.hsz + (2 * (i * F.k + j) + q)) / F.hsz - 1 = m := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr]; omega
  have e2 : ((m + 1) * F.hsz + (2 * (i * F.k + j) + q)) % F.hsz = 2 * (i * F.k + j) + q := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  obtain ⟨d1, d2, d3⟩ := dec3 (a := i) hj hq
  rw [e1, e2, d1, d2, d3]

/-! ### The values -/

/-- The phases on the diagonal, at scale `2^{b_ph}`. -/
def RepZ (G : ℕ → ℤ) (Zd : Fin F.s → QC) : Prop :=
  ∀ j : Fin F.s, ((G (F.zeI j 0) : ℤ) : ℚ) = (Zd j).re * 2 ^ F.bph ∧
    ((G (F.zeI j 1) : ℤ) : ℚ) = (Zd j).im * 2 ^ F.bph

variable {Wm : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC} {Zd : Fin F.s → QC}

theorem w_inr_inr (hW : F.RepW G Wm) (i l : Fin F.s) :
    ((G (F.wI (F.k + i) (F.k + l) 0) : ℤ) : ℚ) = (Wm (Sum.inr i) (Sum.inr l)).re * 2 ^ F.eV ∧
    ((G (F.wI (F.k + i) (F.k + l) 1) : ℤ) : ℚ) = (Wm (Sum.inr i) (Sum.inr l)).im * 2 ^ F.eV := by
  have hki : F.k + (i : ℕ) < F.k + F.s := by omega
  have hkl : F.k + (l : ℕ) < F.k + F.s := by omega
  have h := hW ⟨F.k + i, hki⟩ ⟨F.k + l, hkl⟩
  rw [fs_symm_natAdd i hki, fs_symm_natAdd l hkl] at h
  exact h

theorem w_inr_inl (hW : F.RepW G Wm) (i : Fin F.s) (j : Fin F.k) :
    ((G (F.wI (F.k + i) j 0) : ℤ) : ℚ) = (Wm (Sum.inr i) (Sum.inl j)).re * 2 ^ F.eV ∧
    ((G (F.wI (F.k + i) j 1) : ℤ) : ℚ) = (Wm (Sum.inr i) (Sum.inl j)).im * 2 ^ F.eV := by
  have hki : F.k + (i : ℕ) < F.k + F.s := by omega
  have hj : (j : ℕ) < F.k + F.s := by omega
  have h := hW ⟨F.k + i, hki⟩ ⟨j, hj⟩
  rw [fs_symm_natAdd i hki, fs_symm_castAdd j hj] at h
  exact h

theorem w_inl_inr (hW : F.RepW G Wm) (i : Fin F.k) (l : Fin F.s) :
    ((G (F.wI i (F.k + l) 0) : ℤ) : ℚ) = (Wm (Sum.inl i) (Sum.inr l)).re * 2 ^ F.eV ∧
    ((G (F.wI i (F.k + l) 1) : ℤ) : ℚ) = (Wm (Sum.inl i) (Sum.inr l)).im * 2 ^ F.eV := by
  have hi : (i : ℕ) < F.k + F.s := by omega
  have hkl : F.k + (l : ℕ) < F.k + F.s := by omega
  have h := hW ⟨i, hi⟩ ⟨F.k + l, hkl⟩
  rw [fs_symm_castAdd i hi, fs_symm_natAdd l hkl] at h
  exact h

theorem w_inl_inl (hW : F.RepW G Wm) (i j : Fin F.k) :
    ((G (F.wI i j 0) : ℤ) : ℚ) = (Wm (Sum.inl i) (Sum.inl j)).re * 2 ^ F.eV ∧
    ((G (F.wI i j 1) : ℤ) : ℚ) = (Wm (Sum.inl i) (Sum.inl j)).im * 2 ^ F.eV := by
  have hi : (i : ℕ) < F.k + F.s := by omega
  have hj : (j : ℕ) < F.k + F.s := by omega
  have h := hW ⟨i, hi⟩ ⟨j, hj⟩
  rw [fs_symm_castAdd i hi, fs_symm_castAdd j hj] at h
  exact h

theorem part_w {a b : ℕ} {x : QC} {q : ℕ} (hq : q < 2)
    (h : ((G (F.wI a b 0) : ℤ) : ℚ) = x.re * 2 ^ F.eV ∧ ((G (F.wI a b 1) : ℤ) : ℚ) = x.im * 2 ^ F.eV) :
    ((G (F.wI a b q) : ℤ) : ℚ) = part q x * 2 ^ F.eV := by
  rcases two_cases hq with rfl | rfl
  · exact h.1
  · exact h.2

/-- **`X = D Z̃`**: exact products, scale `2^{e_V + b_ph}`. -/
theorem x_val (hf : F.Fixes G) (hW : F.RepW G Wm) (hZ : F.RepZ G Zd) (i l : Fin F.s) {q : ℕ}
    (hq : q < 2) :
    ((G (F.xI i l q) : ℤ) : ℚ) =
      part q ((Wm.toBlocks₂₂ * diagonal Zd) i l) * (2 ^ F.eV * 2 ^ F.bph) := by
  obtain ⟨w0, w1⟩ := F.w_inr_inr hW i l
  obtain ⟨z0, z1⟩ := hZ l
  rw [F.x_at hf i.2 l.2 hq, Matrix.mul_diagonal]
  exact cmul_part hq w0 w1 z0 z1

/-- **`B Z̃`**: exact products, scale `2^{e_V + b_ph}`. -/
theorem bz_val (hf : F.Fixes G) (hW : F.RepW G Wm) (hZ : F.RepZ G Zd) (i : Fin F.k) (l : Fin F.s)
    {q : ℕ} (hq : q < 2) :
    ((G (F.bzI i l q) : ℤ) : ℚ) =
      part q ((Wm.toBlocks₁₂ * diagonal Zd) i l) * (2 ^ F.eV * 2 ^ F.bph) := by
  obtain ⟨w0, w1⟩ := F.w_inl_inr hW i l
  obtain ⟨z0, z1⟩ := hZ l
  rw [F.bz_at hf i.2 l.2 hq, Matrix.mul_diagonal]
  exact cmul_part hq w0 w1 z0 z1

/-- **One rounded update**: the shift by `e_V + b_ph` of `2^{b_ph + b_S} w + ∑_l a_l b_l`, with `w`
of scale `2^{e_V}`, `a_l` of scale `2^{e_V + b_ph}` and `b_l` of scale `2^{b_S}`, is the numerator
of the evaluator's rounding `rnd_{b_S}(c + ∑_l P_l Q_l)` at scale `2^{b_S}`. -/
theorem upd_eval {q : ℕ} (hq : q < 2) {w : ℕ} {a b : ℕ → ℕ → ℕ} {c : QC} {P Q : Fin F.s → QC}
    (hw : ((G w : ℤ) : ℚ) = part q c * 2 ^ F.eV)
    (ha : ∀ l : Fin F.s, ((G (a l 0) : ℤ) : ℚ) = (P l).re * (2 ^ F.eV * 2 ^ F.bph) ∧
      ((G (a l 1) : ℤ) : ℚ) = (P l).im * (2 ^ F.eV * 2 ^ F.bph))
    (hb : ∀ l : Fin F.s, ((G (b l 0) : ℤ) : ℚ) = (Q l).re * 2 ^ F.bS ∧
      ((G (b l 1) : ℤ) : ℚ) = (Q l).im * 2 ^ F.bS) :
    (((sar (add (mul (cst F.cScale) (var w))
      (sumE ((List.range F.s).map fun l =>
        cmulE q (var (a l 0)) (var (a l 1)) (var (b l 0)) (var (b l 1)))))
      (F.eV + F.bph)).eval G : ℤ) : ℚ) =
      part q (rndC F.bS (c + ∑ l, P l * Q l)) * 2 ^ F.bS := by
  have hm : (0 : ℕ) < 2 ^ (F.eV + F.bph) := by positivity
  have hcast : ((2 ^ (F.eV + F.bph) : ℕ) : ℤ) = 2 ^ (F.eV + F.bph) := by push_cast; rfl
  have hsum : ∀ l : Fin F.s,
      (((cmulE q (var (a l 0)) (var (a l 1)) (var (b l 0)) (var (b l 1))).eval G : ℤ) : ℚ) =
        part q (P l * Q l) * ((2 ^ F.eV * 2 ^ F.bph) * 2 ^ F.bS) := fun l =>
    cmul_part hq (ha l).1 (ha l).2 (hb l).1 (hb l).2
  rw [part_rndC]
  simp only [eval]
  rw [← hcast]
  refine SelC.div_rnd hm ?_
  rw [eval_sumE, List.map_map, SelC.listSum_range, Finset.sum_range]
  push_cast
  simp only [Function.comp_apply]
  rw [Finset.sum_congr rfl (fun l _ => hsum l), ← Finset.sum_mul, hw, part_add, part_sum, cScale]
  push_cast
  rw [pow_add, pow_add]
  ring

/-- **The iterates** `H_m` of the evaluator (`neuIter`), at scale `2^{b_S}`. -/
theorem h_val (hf : F.Fixes G) (hW : F.RepW G Wm) (hZ : F.RepZ G Zd) :
    ∀ m ≤ F.nI, ∀ (i : Fin F.s) (j : Fin F.k),
      ((G (F.hI m i j 0) : ℤ) : ℚ) = ((neuIter F.bS (QArr.ofMat Wm.toBlocks₂₁)
        (QArr.ofMat (Wm.toBlocks₂₂ * diagonal Zd)) m).get i j).re * 2 ^ F.bS ∧
      ((G (F.hI m i j 1) : ℤ) : ℚ) = ((neuIter F.bS (QArr.ofMat Wm.toBlocks₂₁)
        (QArr.ofMat (Wm.toBlocks₂₂ * diagonal Zd)) m).get i j).im * 2 ^ F.bS := by
  intro m hm
  induction m with
  | zero =>
    intro i j
    rw [F.h_zero hf i.2 j.2 (by norm_num : 0 < 2), F.h_zero hf i.2 j.2 (by norm_num : 1 < 2)]
    simp [neuIter]
  | succ m ih =>
    intro i j
    have ih' := ih (by omega)
    set H := (neuIter F.bS (QArr.ofMat Wm.toBlocks₂₁)
      (QArr.ofMat (Wm.toBlocks₂₂ * diagonal Zd)) m).get with hH
    have hstep : (neuIter F.bS (QArr.ofMat Wm.toBlocks₂₁)
        (QArr.ofMat (Wm.toBlocks₂₂ * diagonal Zd)) (m + 1)).get =
          rndM F.bS (Wm.toBlocks₂₁ + (Wm.toBlocks₂₂ * diagonal Zd) * H) := by
      simp only [neuIter, QArr.get_ofMat, H]
    rw [hstep]
    have key : ∀ q < 2, ((G (F.hI (m + 1) i j q) : ℤ) : ℚ) =
        part q (rndM F.bS (Wm.toBlocks₂₁ + (Wm.toBlocks₂₂ * diagonal Zd) * H) i j) * 2 ^ F.bS := by
      intro q hq
      rw [F.h_succ hf hm i.2 j.2 hq, hE]
      have hw := F.part_w hq (F.w_inr_inl hW i j)
      have := F.upd_eval (G := G) hq (w := F.wI (F.k + i) j q)
        (a := fun l q' => F.xI i l q') (b := fun l q' => F.hI m l j q')
        (c := Wm.toBlocks₂₁ i j) (P := fun l => (Wm.toBlocks₂₂ * diagonal Zd) i l)
        (Q := fun l => H l j) hw
        (fun l => ⟨F.x_val hf hW hZ i l (by norm_num), F.x_val hf hW hZ i l (by norm_num)⟩)
        (fun l => ih' l j)
      rw [this]
      rfl
    exact ⟨key 0 (by norm_num), key 1 (by norm_num)⟩

/-- **The child** `F̃ = rnd(A + (B Z̃) H_{n_I})`, at scale `2^{b_S}`. -/
theorem f_val (hf : F.Fixes G) (hW : F.RepW G Wm) (hZ : F.RepZ G Zd) (i j : Fin F.k) {q : ℕ}
    (hq : q < 2) :
    ((G (F.fI i j q) : ℤ) : ℚ) =
      part q (rndM F.bS (Wm.toBlocks₁₁ + (Wm.toBlocks₁₂ * diagonal Zd) *
        (neuIter F.bS (QArr.ofMat Wm.toBlocks₂₁)
          (QArr.ofMat (Wm.toBlocks₂₂ * diagonal Zd)) F.nI).get) i j) * 2 ^ F.bS := by
  rw [F.f_at hf i.2 j.2 hq, fE]
  have hw := F.part_w hq (F.w_inl_inl hW i j)
  have := F.upd_eval (G := G) hq (w := F.wI i j q)
    (a := fun l q' => F.bzI i l q') (b := fun l q' => F.hI F.nI l j q')
    (c := Wm.toBlocks₁₁ i j) (P := fun l => (Wm.toBlocks₁₂ * diagonal Zd) i l)
    (Q := fun l => (neuIter F.bS (QArr.ofMat Wm.toBlocks₂₁)
      (QArr.ofMat (Wm.toBlocks₂₂ * diagonal Zd)) F.nI).get l j) hw
    (fun l => ⟨F.bz_val hf hW hZ i l (by norm_num), F.bz_val hf hW hZ i l (by norm_num)⟩)
    (fun l => F.h_val hf hW hZ F.nI le_rfl l j)
  rw [this]
  rfl

/-! ### The child matrix -/

theorem phaseQ_get_diag (z : Grid (2 ^ F.K) F.L) :
    (phaseQ (s := F.s) F.bph F.K F.Pm z).get =
      diagonal fun j => (phaseQ (s := F.s) F.bph F.K F.Pm z).get j j := by
  funext a b
  by_cases h : a = b
  · subst h; rw [diagonal_apply_eq]
  · rw [diagonal_apply_ne _ h]
    simp only [phaseQ, QArr.get_ofMat]
    exact diagonal_apply_ne _ h

/-- **The feedback circuit computes the evaluator's child matrix**: with the precision parameters
of the evaluator (`b_S = stepBits k s t`, `b_ph = phaseBits s K t`, `n_I = stepIters t`), the child
words hold the numerators of `childQ V (execPerm V dflt) K P t z` at scale `2^{b_S}`, every
rounding the evaluator's. -/
theorem child_val (hf : F.Fixes G) {V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC}
    (hV : F.InV G V) (dflt : Fin F.k ⊕ Fin F.s) (hv : F.P1.Valid (execFrame V) (allRows F.k F.s))
    (hWd : F.d < 2 ^ (F.W - 1)) (z : Grid (2 ^ F.K) F.L) (hz : F.InZ G z) {t : ℕ}
    (hbS : F.bS = stepBits F.k F.s t) (hbph : F.bph = phaseBits F.s F.K t)
    (hnI : F.nI = stepIters t) (i j : Fin F.k) :
    ((G (F.fI i j 0) : ℤ) : ℚ) =
        ((childQ V (execPerm V dflt) F.K F.Pm t z).get i j).re * 2 ^ F.bS ∧
      ((G (F.fI i j 1) : ℤ) : ℚ) =
        ((childQ V (execPerm V dflt) F.K F.Pm t z).get i j).im * 2 ^ F.bS := by
  have hW := F.scan_val hf hV dflt hv hWd
  set Zd : Fin F.s → QC := fun j => (phaseQ (s := F.s) F.bph F.K F.Pm z).get j j with hZd
  have hZ : F.RepZ G Zd := fun j => F.phase_val hf z hz j.2
  have hZt := F.phaseQ_get_diag z
  have hC : (childQ V (execPerm V dflt) F.K F.Pm t z).get =
      rndM F.bS ((permRowsQ (execPerm V dflt) V).toBlocks₁₁ +
        ((permRowsQ (execPerm V dflt) V).toBlocks₁₂ * diagonal Zd) *
        (neuIter F.bS (QArr.ofMat (permRowsQ (execPerm V dflt) V).toBlocks₂₁)
          (QArr.ofMat ((permRowsQ (execPerm V dflt) V).toBlocks₂₂ * diagonal Zd)) F.nI).get) := by
    simp only [childQ, feedbackQ, sumView_sumArr, QArr.get_ofMat]
    rw [← hbS, ← hbph, ← hnI, hZt]
  rw [hC]
  exact ⟨F.f_val hf hW hZ i j (by norm_num), F.f_val hf hW hZ i j (by norm_num)⟩

end FPar

end FbC

end LinearQuerySynthesis
