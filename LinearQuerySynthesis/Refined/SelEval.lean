/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.SelPerm

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-!
# The selection circuit for the evaluator's supplied matrices

Lemma H.1 assumes that the last `s` columns of the supplied matrix are within
operator distance `1/16` of a rectangular contraction, with `s ≥ 1` and `64 s ≤ d`.
At the precisions `onePassSelBits` and `onePassMeshBits`, `copy_norm_cols`
shows that the selection copy is a contraction and `mesh_le` bounds the mesh.
The scan bounds and `offset_ok` justify the arithmetic on its stored inverse.

With entries at scale `2^e`, real and imaginary numerators of absolute value at
most `2^(e+1)`, and the stated circuit word width, `sel_perm_out_cols` recovers
all output words of `permRowsQ (onePassPerm V') V'`. Closeness of the whole
matrix to a square contraction gives the specialization `sel_perm_out`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace SelC

open SLC XC Exec Exec.OnePass Matrix

variable {k s : ℕ}

/-- **The selection copy at the bits of Lemma H.1 is a contraction, under the lemma's own
hypothesis** on the last `s` columns (`copy_norm` assumes closeness of the whole matrix). -/
theorem copy_norm_cols (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hs1 : 1 ≤ s)
    {Y : Matrix (Fin k ⊕ Fin s) (Fin s) ℂ} (hY : ‖Y‖ ≤ 1)
    {ε : ℝ} (hYe : ‖(cm V').submatrix id Sum.inr - Y‖ ≤ ε) (he1 : ε ≤ 1 / 16) :
    ‖cm (selCopy k s (onePassSelBits (k + s)) V')‖ ≤ 1 := by
  have hd0 : (0 : ℝ) < ((k + s : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + s by omega)
  set Y' := (cm V').submatrix id Sum.inr with hY'def
  set Y0 := cm (rndM (onePassSelBits (k + s)) (V'.submatrix id Sum.inr)) with hY0def
  have hY0 : ‖Y0 - Y'‖ ≤ 1 / 512 := by
    have h1 := rndM_err (onePassSelBits (k + s)) (V'.submatrix id Sum.inr)
    rw [cm_submatrix] at h1
    have hcard : (Fintype.card (Fin k ⊕ Fin s) : ℝ) + Fintype.card (Fin s) =
        ((k + s : ℕ) : ℝ) + s := by simp
    rw [hcard] at h1
    refine h1.trans ?_
    have hpow : ((k + s : ℕ) : ℝ) ≤ 2 ^ Nat.clog 2 (k + s) := by
      exact_mod_cast Nat.le_pow_clog one_lt_two (k + s)
    have hh : (1 / 2 : ℝ) ^ Nat.clog 2 (k + s) ≤ 1 / ((k + s : ℕ) : ℝ) := by
      rw [_root_.one_div_pow]; exact one_div_le_one_div_of_le hd0 hpow
    have hh0 : (0 : ℝ) ≤ (1 / 2) ^ Nat.clog 2 (k + s) := by positivity
    have hsd : (s : ℝ) ≤ ((k + s : ℕ) : ℝ) := by exact_mod_cast (show s ≤ k + s by omega)
    have h2 : (((k + s : ℕ) : ℝ) + s) * (1 / 2) ^ Nat.clog 2 (k + s) ≤
        (2 * ((k + s : ℕ) : ℝ)) * (1 / ((k + s : ℕ) : ℝ)) :=
      mul_le_mul (by linarith) hh hh0 (by positivity)
    have h3 : (2 * ((k + s : ℕ) : ℝ)) * (1 / ((k + s : ℕ) : ℝ)) = 2 := by field_simp
    have e1 : (((k + s : ℕ) : ℝ) + s) * (1 / 2) ^ onePassSelBits (k + s) =
        ((((k + s : ℕ) : ℝ) + s) * (1 / 2) ^ Nat.clog 2 (k + s)) * (1 / 1024) := by
      rw [onePassSelBits, pow_add]; ring
    rw [e1]
    linarith
  have hXc : cm (selCopy k s (onePassSelBits (k + s)) V') = ((7 / 8 : ℚ) : ℂ) • Y0 := by
    rw [selCopy, cm_smul_QC, QC.toC_ofQ]
  have hY0n : ‖Y0‖ ≤ 1 + 1 / 16 + 1 / 512 := by
    have e : Y0 = Y + (Y' - Y) + (Y0 - Y') := by abel
    rw [e]
    calc ‖Y + (Y' - Y) + (Y0 - Y')‖ ≤ ‖Y‖ + ‖Y' - Y‖ + ‖Y0 - Y'‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 1 + 1 / 16 + 1 / 512 := by linarith
  rw [hXc, norm_smul, norm_ratC]
  have : |((7 / 8 : ℚ) : ℝ)| = 7 / 8 := by norm_num
  rw [this]
  nlinarith [norm_nonneg Y0]

/-- The selection copy at the bits of Lemma H.1 is a contraction. -/
theorem copy_norm (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hs1 : 1 ≤ s)
    {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {ε : ℝ} (hUe : ‖cm V' - U‖ ≤ ε) (he1 : ε ≤ 1 / 16) :
    ‖cm (selCopy k s (onePassSelBits (k + s)) V')‖ ≤ 1 := by
  apply copy_norm_cols V' hs1 ((norm_submatrix_le U Function.injective_id Sum.inr_injective).trans hU) _ he1
  have h : (cm V').submatrix id Sum.inr - U.submatrix id Sum.inr = (cm V' - U).submatrix id Sum.inr := rfl
  rw [h]
  exact (norm_submatrix_le _ Function.injective_id Sum.inr_injective).trans hUe

/-- The mesh of Lemma H.1 is fine enough: `8 d s 2^{-b} ≤ 1/2048`. -/
theorem mesh_le (hs1 : 1 ≤ s) :
    8 * ((k + s : ℕ) : ℝ) * s * (1 / 2 : ℝ) ^ onePassMeshBits (k + s) s ≤ 1 / 2048 := by
  have hd0 : (0 : ℝ) < ((k + s : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + s by omega)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  set b := onePassMeshBits (k + s) s with hbdef
  have hpowb : ((2 ^ 14 * (k + s) * s : ℕ) : ℝ) ≤ 2 ^ b := by
    exact_mod_cast Nat.le_pow_clog one_lt_two _
  have hpos : (0 : ℝ) < ((2 ^ 14 * (k + s) * s : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 ^ 14 * (k + s) * s by positivity)
  have hhb : (1 / 2 : ℝ) ^ b ≤ 1 / ((2 ^ 14 * (k + s) * s : ℕ) : ℝ) := by
    rw [_root_.one_div_pow]; exact one_div_le_one_div_of_le hpos hpowb
  have hc : (0 : ℝ) ≤ 8 * ((k + s : ℕ) : ℝ) * s := by positivity
  calc 8 * ((k + s : ℕ) : ℝ) * s * (1 / 2 : ℝ) ^ b ≤
        8 * ((k + s : ℕ) : ℝ) * s * (1 / ((2 ^ 14 * (k + s) * s : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hhb hc
    _ = 1 / 2048 := by
        have hne : ((k + s : ℕ) : ℝ) ≠ 0 := hd0.ne'
        have hsne : (s : ℝ) ≠ 0 := hs0.ne'
        push_cast at hne ⊢
        field_simp
        ring

/-! ### The size hypotheses at the bits of Lemma H.1 -/

/-- The scanned prefix of `u ≤ d` rows. -/
theorem prefix_facts (u : ℕ) (hu : u ≤ k + s) :
    ((allRows k s).take u).Nodup ∧ ((allRows k s).take u).length = u := by
  refine ⟨nodup_allRows.sublist (List.take_sublist _ _), ?_⟩
  rw [List.length_take, allRows_length]; omega

/-- **The size hypotheses from a contraction bound on the selection copy and a bound on the input
numerators** (`selBounds` derives both from closeness of the whole matrix to a contraction). -/
theorem selBounds_of_copy (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) {e : ℕ}
    (hden : ∀ x y, DenC (2 ^ e) (V' x y)) (hs1 : 1 ≤ s)
    (hX : ‖cm (selCopy k s (onePassSelBits (k + s)) V')‖ ≤ 1)
    (hin : ∀ x y, x < k + s → y < k + s →
      |StageC.vrOf e V' x y| ≤ 2 ^ (e + 1) ∧ |StageC.viOf e V' x y| ≤ 2 ^ (e + 1)) :
    SelBounds k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) V'
      (StageC.vrOf e V') (StageC.viOf e V') := by
  set bs := onePassSelBits (k + s)
  set b := onePassMeshBits (k + s) s
  have hV := StageC.vnum_of_den hden
  have hmesh := mesh_le (k := k) hs1
  refine ⟨?_, ?_, ?_⟩
  · exact hin
  · -- the stored inverse along the scan
    intro u hu a j ha hj
    obtain ⟨hnd, hlen⟩ := prefix_facts (k := k) (s := s) u hu
    obtain ⟨m, n, hmn, hm, hn⟩ := opScan_words hX hmesh hnd (by rw [hlen]; exact hu)
      ⟨a, ha⟩ ⟨j, hj⟩
    have hRm : RrT k s bs b V' u a j = m := by
      rw [RrT, dite_eq_left (show a < s ∧ j < s from ⟨ha, hj⟩), stAt]
      rw [hmn]; exact StageC.numQ_div b m
    have hRn : RiT k s bs b V' u a j = n := by
      rw [RiT, dite_eq_left (show a < s ∧ j < s from ⟨ha, hj⟩), stAt]
      rw [hmn]; exact StageC.numQ_div b n
    rw [hlen] at hm hn
    have hb : (256 : ℝ) * ((u : ℝ) + s) * 2 ^ b ≤ 2 ^ (b + 9) * ((k : ℝ) + s) := by
      have hu' : (u : ℝ) ≤ (k : ℝ) + s := by exact_mod_cast hu
      have : (0 : ℝ) < 2 ^ b := by positivity
      rw [pow_add]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [hRm, hRn, Rb]
    constructor
    · have : |(m : ℝ)| ≤ 2 ^ (b + 9) * ((k : ℝ) + s) := hm.trans hb
      exact_mod_cast this
    · have : |(n : ℝ)| ≤ 2 ^ (b + 9) * ((k : ℝ) + s) := hn.trans hb
      exact_mod_cast this
  · -- the denominators
    intro u hu
    obtain ⟨hnd, hlen⟩ := prefix_facts (k := k) (s := s) u hu.le
    have hI := opInv_scan hX hmesh ((allRows k s).take u) hnd (by rw [hlen]; exact hu.le)
    have hR := rnum_stAt (k := k) (s := s) (bs := bs) (b := b) (V' := V') u
    have hY := ynum_row (bs := bs) hV hu
    have hL := opL_eq hR hY
    have hpd : (cm (stAt k s bs b V' u).R).PosDef := hI.pd
    have hL0 : (0 : ℝ) ≤ ((opL (stAt k s bs b V' u).R
        (qrow (selCopy k s bs V') (ChildC.toIx u hu)) : ℚ) : ℝ) := by
      rw [cm_opL]; exact quadL_nonneg hpd _
    have hQ0 : (0 : ℝ) ≤ ((opQ (stAt k s bs b V' u).R
        (qrow (selCopy k s bs V') (ChildC.toIx u hu)) : ℚ) : ℝ) := by
      rw [cm_opQ]; exact quadQ_nonneg hpd.isHermitian _
    have hE : (0 : ℚ) < 2 ^ (b + 2 * (bs + 3)) := by positivity
    set lq := lN s (RrT k s bs b V' u) (RiT k s bs b V' u) (YrT k e bs (StageC.vrOf e V') u)
      (YiT k e bs (StageC.viOf e V') u) with hlq
    have hl0 : (0 : ℚ) ≤ lq := by
      have h1 : (0 : ℚ) ≤ opL (stAt k s bs b V' u).R (qrow (selCopy k s bs V') (ChildC.toIx u hu)) := by
        exact_mod_cast hL0
      rw [hL] at h1
      have := mul_nonneg h1 hE.le
      rwa [div_mul_cancel₀ _ hE.ne'] at this
    unfold dU dN
    rw [← hlq]
    by_cases hacc : accT k s e bs b V' (StageC.vrOf e V') (StageC.viOf e V') u = 1
    · rw [hacc]
      -- accepted: `w ≤ 1/2`, so `l ≤ 1/2`
      have hw : opW (stAt k s bs b V' u).R (qrow (selCopy k s bs V') (ChildC.toIx u hu)) ≤ 1 / 2 := by
        rw [opW_le_iff hR hY]
        unfold accT at hacc
        split_ifs at hacc with h
        · exact h
        · norm_num at hacc
      have hl : (lq : ℚ) ≤ 2 ^ (b + 2 * (bs + 3)) / 2 := by
        have h1 : opL (stAt k s bs b V' u).R (qrow (selCopy k s bs V') (ChildC.toIx u hu)) ≤ 1 / 2 := by
          rw [opW] at hw
          have : (0 : ℚ) ≤ opQ (stAt k s bs b V' u).R (qrow (selCopy k s bs V') (ChildC.toIx u hu)) := by
            exact_mod_cast hQ0
          linarith
        rw [hL, div_le_iff₀ hE] at h1
        linarith
      have : (8 : ℚ) * 2 ^ (b + 2 * (bs + 3)) ≤ 16 * 2 ^ (b + 2 * (bs + 3)) + (1 - 16 * 1) * lq := by
        linarith
      exact_mod_cast this
    · have h0 : accT k s e bs b V' (StageC.vrOf e V') (StageC.viOf e V') u = 0 := by
        have := accT_01 (k := k) (s := s) (e := e) (bs := bs) (b := b) (V' := V')
          (vr := StageC.vrOf e V') (vi := StageC.viOf e V') u
        omega
      rw [h0]
      have : (8 : ℚ) * 2 ^ (b + 2 * (bs + 3)) ≤ 16 * 2 ^ (b + 2 * (bs + 3)) + (1 - 16 * 0) * lq := by
        linarith
      exact_mod_cast this

/-- **The size hypotheses hold** for the supplied matrix of a stage at the bits of Lemma H.1. -/
theorem selBounds (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) {e : ℕ}
    (hden : ∀ x y, DenC (2 ^ e) (V' x y)) (hs1 : 1 ≤ s)
    {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {ε : ℝ} (hUe : ‖cm V' - U‖ ≤ ε) (he1 : ε ≤ 1 / 16) :
    SelBounds k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) V'
      (StageC.vrOf e V') (StageC.viOf e V') := by
  apply selBounds_of_copy V' hden hs1 (copy_norm V' hs1 hU hUe he1)
  have hV := StageC.vnum_of_den hden
  have hVn : ‖cm V'‖ ≤ 17 / 16 := by
    have := norm_sub_norm_le (cm V') U; linarith
  intro x y hx hy
  have hz := hV (ChildC.toIx x hx) (ChildC.toIx y hy)
  rw [ChildC.ix_toIx, ChildC.ix_toIx] at hz
  have hn := (norm_apply_le_norm (cm V') (ChildC.toIx x hx) (ChildC.toIx y hy)).trans hVn
  exact ⟨ChildC.num_abs_le (Or.inl (by rw [hz])) hn, ChildC.num_abs_le (Or.inr (by rw [hz])) hn⟩

/-- The offset of the floor quotients at the bits of Lemma H.1. -/
def selB (k s : ℕ) : ℕ := 2 ^ (onePassMeshBits (k + s) s + 24) * (k + s + 1) ^ 4

/-- **The offset keeps the divided numbers nonnegative.** -/
theorem offset_ok (bs b : ℕ) :
    15 * Pb k s bs b ≤ ((2 ^ (b + 24) * (k + s + 1) ^ 4 : ℕ) : ℤ) * (8 * 2 ^ (b + 2 * (bs + 3))) := by
  unfold Pb Vb Rb Yb
  push_cast
  have h1 : (2 : ℤ) ^ (b + 9) = 512 * 2 ^ b := by ring
  have h2 : (2 : ℤ) ^ (bs + 4) = 16 * 2 ^ bs := by ring
  have h3 : (2 : ℤ) ^ (b + 24) = 2 ^ 24 * 2 ^ b := by ring
  have h4 : (2 : ℤ) ^ (b + 2 * (bs + 3)) = 64 * 2 ^ b * (2 ^ bs) ^ 2 := by ring
  rw [h1, h2, h3, h4]
  set X : ℤ := 2 ^ b with hXdef
  set Y : ℤ := 2 ^ bs with hYdef
  set d : ℤ := (k : ℤ) + s with hd
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hs : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  have hk : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hsd : (s : ℤ) ≤ d + 1 := by rw [hd]; linarith
  have hdd : d ≤ d + 1 := by linarith
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have key : (30 : ℤ) * 2 ^ 28 * ((s : ℤ) ^ 2 * d ^ 2) ≤ 2 ^ 33 * (d + 1) ^ 4 := by
    have e1 : (s : ℤ) ^ 2 ≤ (d + 1) ^ 2 := by nlinarith
    have e2 : d ^ 2 ≤ (d + 1) ^ 2 := by nlinarith
    have e3 : (s : ℤ) ^ 2 * d ^ 2 ≤ (d + 1) ^ 2 * (d + 1) ^ 2 :=
      mul_le_mul e1 e2 (by positivity) (by positivity)
    nlinarith
  have hZ : 0 ≤ X ^ 2 * Y ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_right key hZ
  calc 15 * (↑s * (512 * X * d * (16 * Y) + 512 * X * d * (16 * Y)) *
        (↑s * (512 * X * d * (16 * Y) + 512 * X * d * (16 * Y))) +
        ↑s * (512 * X * d * (16 * Y) + 512 * X * d * (16 * Y)) *
        (↑s * (512 * X * d * (16 * Y) + 512 * X * d * (16 * Y))))
      = (30 : ℤ) * 2 ^ 28 * ((s : ℤ) ^ 2 * d ^ 2) * (X ^ 2 * Y ^ 2) := by ring
    _ ≤ 2 ^ 33 * (d + 1) ^ 4 * (X ^ 2 * Y ^ 2) := this
    _ = 2 ^ 24 * X * (d + 1) ^ 4 * (8 * (64 * X * Y ^ 2)) := by ring

theorem selRowsI_eq (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) :
    selRowsI k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) V' = onePassRows V' := by
  rw [selRowsI, stAt, show (allRows k s).take (k + s) = allRows k s from
    List.take_of_length_le (by rw [allRows_length]), onePassRows]
  rfl

theorem vrOf_perm {e : ℕ} (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (π : Equiv.Perm (Fin k ⊕ Fin s)) {p y : ℕ} (hp : p < k + s) (hy : y < k + s) :
    StageC.vrOf e V' (ChildC.ix (π (ChildC.toIx p hp))) y =
        StageC.vrOf e (permRowsQ π V') p y ∧
      StageC.viOf e V' (ChildC.ix (π (ChildC.toIx p hp))) y =
        StageC.viOf e (permRowsQ π V') p y := by
  have hx : ChildC.ix (π (ChildC.toIx p hp)) < k + s := StageC.ix_lt _
  unfold StageC.vrOf StageC.viOf
  rw [dite_eq_left (show _ ∧ _ from ⟨hx, hy⟩), dite_eq_left (show _ ∧ _ from ⟨hp, hy⟩),
    dite_eq_left (show _ ∧ _ from ⟨hx, hy⟩), dite_eq_left (show _ ∧ _ from ⟨hp, hy⟩)]
  simp [StageC.toIx_ix, permRowsQ]

/-- The full permutation circuit copies every supplied numerator when its input words fit and the selected columns satisfy Lemma H.1. -/
theorem sel_perm_out_cols (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) {e W : ℕ}
    (hden : ∀ x y, DenC (2 ^ e) (V' x y)) (hs1 : 1 ≤ s) (h64 : 64 * s ≤ k + s)
    {Y : Matrix (Fin k ⊕ Fin s) (Fin s) ℂ} (hY : ‖Y‖ ≤ 1)
    {ε : ℝ} (near : ‖(cm V').submatrix id Sum.inr - Y‖ ≤ ε) (small : ε ≤ 1 / 16)
    (hin : ∀ x y, x < k+s → y < k+s →
      |StageC.vrOf e V' x y| ≤ 2^(e+1) ∧ |StageC.viOf e V' x y| ≤ 2^(e+1))
    (hWM : Tb k s (Mv k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (selB k s)) <
      2 ^ (W - 1)) :
    WF (StageC.nW k s * W)
        (selCirc k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) W (selB k s)) ∧
      (selCirc k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) W (selB k s)).length ≤
        2 + 32 * W ^ 2 * xletsSize
          (selProg k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) W (selB k s)) ∧
      ∀ p y, p < k + s → y < k + s →
        Holds (run (inBits W (StageC.nW k s) (selIn k s (StageC.vrOf e V') (StageC.viOf e V')))
            (StageC.nW k s * W)
            (selCirc k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) W (selB k s)))
          (selOut k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) W (selB k s)
            (outRI k s p y)) W (StageC.vrOf e (permRowsQ (onePassPerm V') V') p y) ∧
        Holds (run (inBits W (StageC.nW k s) (selIn k s (StageC.vrOf e V') (StageC.viOf e V')))
            (StageC.nW k s * W)
            (selCirc k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) W (selB k s)))
          (selOut k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) W (selB k s)
            (outII k s p y)) W (StageC.viOf e (permRowsQ (onePassPerm V') V') p y) := by
  have hV := StageC.vnum_of_den hden
  obtain ⟨hInd, hlen, -⟩ := onePassRows_spec_cols V' hs1 h64 hY near small
  rw [← selRowsI_eq] at hInd hlen
  obtain ⟨c1, c2, c3⟩ := sel_circuit (W := W) (B := selB k s) hV
    (selBounds_of_copy V' hden hs1 (copy_norm_cols V' hs1 hY near small) hin) (offset_ok _ _) hWM
  refine ⟨c1, c2, fun p y hp hy => ?_⟩
  obtain ⟨d1, d2⟩ := c3 p y hp hy
  have hix := ix_perm (e := e) (vr := StageC.vrOf e V') (vi := StageC.viOf e V') hV hInd hp
  rw [selRowsI_eq] at hix
  have hπ : permOfList (onePassRows V') = onePassPerm V' := rfl
  rw [hπ] at hix
  obtain ⟨g1, g2⟩ := vrOf_perm (e := e) V' (onePassPerm V') hp hy
  rw [perm_sum hV hInd hlen hp, ← hix, g1] at d1
  rw [perm_sum hV hInd hlen hp, ← hix, g2] at d2
  exact ⟨d1, d2⟩

/-- **The Boolean circuit of the one-pass selection and the row permutation of a stage.** For a
supplied matrix `V'` with entries at scale `2^e`, under the hypotheses of Lemma H.1 (`s ≥ 1`,
`64 s ≤ d`, a contraction `U` with `‖V' - U‖ ≤ ε ≤ 1/16`) and a word length with
`(2d + 6) Mv² < 2^{W-1}`, the circuit at the bits of Lemma H.1 is well formed and on the numerators
of `V'` its output words hold the numerators of `permRowsQ (onePassPerm V') V'`, the rows of `V'` in
the order of the evaluator's one-pass permutation. -/
theorem sel_perm_out (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) {e W : ℕ}
    (hden : ∀ x y, DenC (2 ^ e) (V' x y)) (hs1 : 1 ≤ s) (h64 : 64 * s ≤ k + s)
    {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {ε : ℝ} (hUe : ‖cm V' - U‖ ≤ ε) (he1 : ε ≤ 1 / 16)
    (hWM : Tb k s (Mv k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (selB k s)) <
      2 ^ (W - 1)) :
    WF (StageC.nW k s * W)
        (selCirc k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) W (selB k s)) ∧
      (selCirc k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) W (selB k s)).length ≤
        2 + 32 * W ^ 2 * xletsSize
          (selProg k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) W (selB k s)) ∧
      ∀ p y, p < k + s → y < k + s →
        Holds (run (inBits W (StageC.nW k s) (selIn k s (StageC.vrOf e V') (StageC.viOf e V')))
            (StageC.nW k s * W)
            (selCirc k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) W (selB k s)))
          (selOut k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) W (selB k s)
            (outRI k s p y)) W (StageC.vrOf e (permRowsQ (onePassPerm V') V') p y) ∧
        Holds (run (inBits W (StageC.nW k s) (selIn k s (StageC.vrOf e V') (StageC.viOf e V')))
            (StageC.nW k s * W)
            (selCirc k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) W (selB k s)))
          (selOut k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) W (selB k s)
            (outII k s p y)) W (StageC.viOf e (permRowsQ (onePassPerm V') V') p y) := by
  have hsel := selBounds V' hden hs1 hU hUe he1
  refine sel_perm_out_cols V' hden hs1 h64 ((norm_submatrix_le U Function.injective_id Sum.inr_injective).trans hU)
    ?_ he1 hsel.hin hWM
  have h : (cm V').submatrix id Sum.inr - U.submatrix id Sum.inr = (cm V' - U).submatrix id Sum.inr := rfl
  rw [h]
  exact (norm_submatrix_le _ Function.injective_id Sum.inr_injective).trans hUe

/-- **The values of the output block are the numerators of the permuted matrix.** -/
theorem outV_perm (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) {e : ℕ}
    (hden : ∀ x y, DenC (2 ^ e) (V' x y)) (hs1 : 1 ≤ s) (h64 : 64 * s ≤ k + s)
    {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {ε : ℝ} (hUe : ‖cm V' - U‖ ≤ ε) (he1 : ε ≤ 1 / 16) {p y : ℕ} (hp : p < k + s)
    (hy : y < k + s) :
    outV k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) V' (StageC.vrOf e V')
        (StageC.viOf e V') (p * (k + s) + y) = StageC.vrOf e (permRowsQ (onePassPerm V') V') p y ∧
      outV k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) V' (StageC.vrOf e V')
        (StageC.viOf e V') ((k + s) * (k + s) + (p * (k + s) + y)) =
        StageC.viOf e (permRowsQ (onePassPerm V') V') p y := by
  have hV := StageC.vnum_of_den hden
  obtain ⟨hInd, hlen, -⟩ := onePassRows_spec V' hs1 h64 hU hUe he1
  rw [← selRowsI_eq] at hInd hlen
  have hix := ix_perm (e := e) (vr := StageC.vrOf e V') (vi := StageC.viOf e V') hV hInd hp
  rw [selRowsI_eq] at hix
  have hπ : permOfList (onePassRows V') = onePassPerm V' := rfl
  rw [hπ] at hix
  obtain ⟨g1, g2⟩ := vrOf_perm (e := e) V' (onePassPerm V') hp hy
  have h1 := CholC.lt_block hp hy
  constructor
  · rw [outV, ite_eq_left h1, (CholC.div_mod_block hy).1, (CholC.div_mod_block hy).2,
      perm_sum hV hInd hlen hp, ← hix, g1]
  · rw [outV, ite_eq_right (by omega), Nat.add_sub_cancel_left, (CholC.div_mod_block hy).1,
      (CholC.div_mod_block hy).2, perm_sum hV hInd hlen hp, ← hix, g2]

end SelC

end Refined

end LinearQuerySynthesis
