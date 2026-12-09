/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.ColBridge

/-!
# The size and the ranges of the column-word block

* `letsSize_Col`: the block has size at most
  `n_pre (4s + 3D + 30) + 2 (angle block) + 20 + 2 (gate block) + 2 (7 (K₁ + K₂ + K_h + b_F) + 7)`.
* `pathRow_part_le`: the computed path rows have parts at most `2`.
* `CIn2.CRg.pre_allIn`: under the evaluator's analytic bounds (`CRg`), every word of the block before the
  angle blocks is in range (with record words bounded by `2^V` via `rec1_bd`, `rec2_bd`).
* **`CIn2.CRg.Col_allIn`**: every word of the column block is in range for `20 V < W - 1`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace ColS

open Exec Matrix FbC

variable {k s L : ℕ}

/-- **The computed path rows have parts at most `2`.** -/
theorem pathRow_part_le {Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    (hD : ‖blkD (cm Vq)‖ ≤ 9 / 16) {K : ℕ} (P : ℕ)
    (z : Grid (2 ^ K) L) {bZ : ℕ} {εZ : ℝ}
    (hZt : ‖cm (phaseQ (s := s) bZ K P z).get - gridPhase P z‖ ≤ εZ) (hεZ : εZ ≤ 1 / 2) (bR : ℕ)
    (hb : ((L : ℝ) + 1) ^ 2 * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR) ≤ 1 / 64) (i : Fin s)
    {h : ℕ} (hh : h < L) (j : Fin s) (q : ℕ) :
    |part q ((pathRow bR (phaseQ (s := s) bZ K P z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)) i h).get 0 j)| ≤ 2 := by
  have hεZ0 : 0 ≤ εZ := (norm_nonneg _).trans hZt
  have hZ1 : ‖gridPhase (M := 2 ^ K) (L := L) (s := s) P z‖ ≤ 1 :=
    norm_le_one_of_mem_unitaryGroup (gridPhase_mem_unitaryGroup P z)
  have hX : cm (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)).get =
      blkD (cm Vq) * cm (phaseQ (s := s) bZ K P z).get := by
    rw [QArr.get_ofMat, cm_mul]; rfl
  have herr := pathRow_err hD hZ1 hZt hεZ hX bR i h
  have hDZ : ‖blkD (cm Vq) * gridPhase P z‖ ≤ 1 :=
    (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg (blkD (cm Vq)), norm_nonneg (gridPhase (M := 2 ^ K) (L := L) (s := s) P z)])
  have hR : ‖(gridPhase P z * (blkD (cm Vq) * gridPhase P z) ^ h).submatrix
      (fun _ : Fin 1 => i) id‖ ≤ 1 :=
    (norm_submatrix_le _ (row_inj i) Function.injective_id).trans
      (norm_mul_le_of_norm_le_one hZ1 (norm_pow_le_one hDZ h))
  have hrho : ((h : ℝ) + 1) * (εZ + (1 + s) * (1 / 2 : ℝ) ^ bR) ≤ 1 / 64 := by
    have h1 : (h : ℝ) + 1 ≤ ((L : ℝ) + 1) ^ 2 := by
      have : (h : ℝ) + 1 ≤ L := by exact_mod_cast hh
      nlinarith
    have h2 : (1 + (s : ℝ)) * (1 / 2 : ℝ) ^ bR ≤ (1 + s + k) * (1 / 2 : ℝ) ^ bR := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ bR := by positivity
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have : 0 ≤ εZ + (1 + s) * (1 / 2 : ℝ) ^ bR := by positivity
    calc ((h : ℝ) + 1) * (εZ + (1 + s) * (1 / 2 : ℝ) ^ bR)
        ≤ ((L : ℝ) + 1) ^ 2 * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR) := by
          apply mul_le_mul h1 (by linarith) this (by positivity)
      _ ≤ 1 / 64 := hb
  have hg : ‖cm (pathRow bR (phaseQ (s := s) bZ K P z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)) i h).get‖ ≤ 2 := by
    have := norm_sub_norm_le (cm (pathRow bR (phaseQ (s := s) bZ K P z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)) i h).get)
      ((gridPhase P z * (blkD (cm Vq) * gridPhase P z) ^ h).submatrix (fun _ : Fin 1 => i) id)
    linarith
  exact part_entry_le hg (by norm_num) 0 j q

end ColS

namespace ClC

namespace CPar

open SLC SLC.WExp Exec FbC Matrix ColS
open SelC.Par (cmulE)

variable (C : CPar)

/-! ### Sizes -/

theorem size_aE (pq pρ pκ o u : ℕ) : (C.aE pq pρ pκ o u).size ≤ 12 := by
  match u with
  | 0 => simp [aE, size]
  | 1 => simp [aE, size]
  | 2 => simp [aE, size]
  | 3 => simp [aE, size]
  | 4 => simp [aE, size, geZ]
  | 5 => simp [aE, size, geZ]
  | 6 => simp [aE, size, geZ]
  | 7 => simp [aE, size]
  | 8 => simp [aE, size]
  | 9 => simp [aE, size, geZ]
  | c + 10 => simp [aE, size, Prm.eqW, geZ]

theorem size_cmulE (q a b c d : ℕ) : (cmulE q (var a) (var b) (var c) (var d)).size ≤ 3 := by
  unfold cmulE; split_ifs <;> simp [size]

theorem size_mixE (o q : ℕ) (a b : ℕ) : (mixE o q (var a) (var b)).size ≤ 6 := by
  unfold mixE; split_ifs <;> simp [size]

theorem size_zE (pB o v : ℕ) : (C.zE pB o v).size ≤ 8 := by
  unfold zE zStep; split_ifs <;> simp [size]

theorem size_uE (o v : ℕ) : (C.uE o v).size ≤ 4 * C.s + 2 := by
  unfold uE
  split_ifs
  · simp [size]
  · have := FqC.size_sumE_range (n := C.s) (c := 3)
      (f := fun l => cmulE (v % 2) (var (C.uP o (v / 2 / C.s - 1) l 0))
        (var (C.uP o (v / 2 / C.s - 1) l 1)) (var (C.xP o l (v / 2 % C.s) 0))
        (var (C.xP o l (v / 2 % C.s) 1))) (fun i _ => size_cmulE _ _ _ _ _)
    simp only [size]; omega

theorem size_gE (o v : ℕ) : (C.gE o v).size ≤ 4 * C.s + 2 := by
  unfold gE
  have := FqC.size_sumE_range (n := C.s) (c := 3)
    (f := fun l => cmulE (v % 2) (var (C.uP o (v / 2 / C.k) l 0)) (var (C.uP o (v / 2 / C.k) l 1))
      (var (C.csP o l (v / 2 % C.k) 0)) (var (C.csP o l (v / 2 % C.k) 1)))
    (fun i _ => size_cmulE _ _ _ _ _)
  simp only [size]; omega

theorem size_mE (o x : ℕ) : (C.mE o x).size ≤ 8 := by
  unfold mE; split_ifs <;> simp [size]

theorem size_eE (o x : ℕ) : (C.eE o x).size ≤ 14 := by
  unfold eE; split_ifs <;> simp [size, geZ]

theorem size_e2E (o x : ℕ) : (C.e2E o x).size ≤ 14 := by
  unfold e2E; split_ifs <;> simp [size, geZ, Prm.eqW]

theorem LkD : C.L * C.k ≤ C.D := by simp only [CPar.D]; nlinarith

theorem size_wS (pe : ℕ → ℕ) (o b j : ℕ) : (C.wS pe o b j).size ≤ 3 * C.D + 10 := by
  have hLk := C.LkD
  unfold wS
  split_ifs
  · have := FqC.size_sumE_range (n := C.D + 1) (c := 1)
      (f := fun x => mul (var (pe x)) (var (C.fP o x))) (fun i _ => by simp [size])
    omega
  · have := FqC.size_sumE_range (n := C.D + 1) (c := 2)
      (f := fun x => mul (var (pe x)) (C.fR o x)) (fun i _ => by
        unfold fR; split_ifs <;> simp [size])
    omega
  · simp [size]
  · have := FqC.size_sumE_range (n := C.L * C.k) (c := 1)
      (f := fun μ => mul (var (pe (C.k + μ))) (var (C.gP o (μ / C.k) (μ % C.k) 0)))
      (fun i _ => by simp [size])
    omega
  · have := FqC.size_sumE_range (n := C.L * C.k) (c := 1)
      (f := fun μ => mul (var (pe (C.k + μ))) (var (C.gP o (μ / C.k) (μ % C.k) 1)))
      (fun i _ => by simp [size])
    simp only [size]; omega
  · have := FqC.size_sumE_range (n := C.L * C.k) (c := 0)
      (f := fun μ => var (pe (C.k + μ))) (fun i _ => by simp [size])
    simp only [size]; omega

theorem size_sE (o j : ℕ) : (C.sE o j).size ≤ 3 * C.D + 10 := by
  unfold sE
  split_ifs
  · have := FqC.size_sumE_range (n := C.D + 1) (c := 2)
      (f := fun x => mul (var (C.eP o x)) (cst (C.codeN x : ℤ))) (fun i _ => by simp [size])
    omega
  · exact C.size_wS _ _ _ _
  · exact C.size_wS _ _ _ _

theorem size_preE (pq pρ pκ pW pB o u : ℕ) :
    (C.preE pq pρ pκ pW pB o u).size ≤ 4 * C.s + 3 * C.D + 30 := by
  unfold preE
  have h1 := C.size_aE pq pρ pκ o u
  have h2 : (C.dsE pW o (u - C.oDs)).size ≤ 6 := by unfold dsE; exact size_mixE _ _ _ _
  have h3 : (C.csE pW o (u - C.oCs)).size ≤ 6 := by unfold csE; exact size_mixE _ _ _ _
  have h4 := C.size_zE pB o (u - C.oZ)
  have h5 : (C.xE o (u - C.oX)).size ≤ 3 := by unfold xE; exact size_cmulE _ _ _ _ _
  have h6 := C.size_uE o (u - C.oU)
  have h7 := C.size_gE o (u - C.oG)
  have h8 := C.size_mE o (u - C.oM)
  have h9 : (C.pE o (u - C.oP)).size ≤ 2 := by unfold pE; split_ifs <;> simp [size]
  have h10 : (C.fE o (u - C.oF)).size ≤ 2 := by unfold fE shE; split_ifs <;> simp [size]
  have h11 := C.size_eE o (u - C.oE)
  have h12 := C.size_e2E o (u - C.oE2)
  have h13 := C.size_sE o (u - C.oS)
  by_cases c1 : u < C.nA
  · rw [ite_eq_left c1]; omega
  rw [ite_eq_right c1]
  by_cases c2 : u < C.oCs
  · rw [ite_eq_left c2]; omega
  rw [ite_eq_right c2]
  by_cases c3 : u < C.oZ
  · rw [ite_eq_left c3]; omega
  rw [ite_eq_right c3]
  by_cases c4 : u < C.oX
  · rw [ite_eq_left c4]; omega
  rw [ite_eq_right c4]
  by_cases c5 : u < C.oU
  · rw [ite_eq_left c5]; omega
  rw [ite_eq_right c5]
  by_cases c6 : u < C.oG
  · rw [ite_eq_left c6]; omega
  rw [ite_eq_right c6]
  by_cases c7 : u < C.oM
  · rw [ite_eq_left c7]; omega
  rw [ite_eq_right c7]
  by_cases c8 : u < C.oP
  · rw [ite_eq_left c8]; omega
  rw [ite_eq_right c8]
  by_cases c9 : u < C.oF
  · rw [ite_eq_left c9]; omega
  rw [ite_eq_right c9]
  by_cases c10 : u < C.oE
  · rw [ite_eq_left c10]; omega
  rw [ite_eq_right c10]
  by_cases c11 : u < C.oE2
  · rw [ite_eq_left c11]; omega
  rw [ite_eq_right c11]
  by_cases c12 : u < C.oS
  · rw [ite_eq_left c12]; omega
  rw [ite_eq_right c12]; omega

theorem size_rE (o u : ℕ) : (C.rE o u).size ≤ 10 := by
  unfold rE recE; split_ifs <;> simp [size]

theorem size_tE (o u : ℕ) : (C.tE o u).size ≤ 7 * (C.K₁ + C.K₂ + C.Kh + C.bF) + 7 := by
  have b1 := TmC.TPar.size_bitDot (C.sP o 0) 0 C.K₁
  have b2 := TmC.TPar.size_bitDot (C.oR o) C.K₁ C.K₂
  have b2' := TmC.TPar.size_bitDot (C.oR o + 1) C.K₁ C.K₂
  have b3 := TmC.TPar.size_bitDot (GtC.pH C.qQ (C.oG1 o)) (C.K₁ + C.K₂) C.Kh
  have b3' := TmC.TPar.size_bitDot (GtC.pH C.qQ (C.oG2 o)) (C.K₁ + C.K₂) C.Kh
  have b4 := TmC.TPar.size_bitDot (GtC.pR C.qQ C.bF (C.oG1 o)) (C.K₁ + C.K₂ + C.Kh) C.bF
  have b4' := TmC.TPar.size_bitDot (GtC.pR C.qQ C.bF (C.oG2 o)) (C.K₁ + C.K₂ + C.Kh) C.bF
  unfold tE; split_ifs <;> simp only [size] <;> omega

/-- **The size of the column-word block.** -/
theorem letsSize_Col (pq pρ pκ pW pB o : ℕ) :
    letsSize (C.Col pq pρ pκ pW pB o) ≤ C.nPre * (4 * C.s + 3 * C.D + 30) +
      2 * ((3 * C.bB + 8) * (3 * C.bB + 20)) + 2 * 10 +
      2 * ((C.qQ + 7) * (3 * C.qQ + 7) + 15 * (C.qQ + 2 * C.bF + 12) +
        (3 * C.bF + 8) * (3 * C.bF + 20) + 2) + 2 * (7 * (C.K₁ + C.K₂ + C.Kh + C.bF) + 7) := by
  unfold Col
  rw [letsSize_append, letsSize_append, letsSize_append, letsSize_append, letsSize_append,
    letsSize_append]
  have h1 := letsSize_ofFn_le (f := fun u : Fin C.nPre => C.preE pq pρ pκ pW pB o u)
    fun u => C.size_preE pq pρ pκ pW pB o u
  have h2 := AngC.letsSize_Ang C.W C.prec C.bB (C.sP o 4) (C.sP o 5) (C.oA1 o)
  have h3 := AngC.letsSize_Ang C.W C.prec C.bB (C.sP o 10) (C.sP o 11) (C.oA2 o)
  have h4 := letsSize_ofFn_le (f := fun u : Fin 2 => C.rE o u) fun u => C.size_rE o u
  have h5 := GtC.letsSize_Gate C.W C.qQ C.bF (C.sP o 3) (C.oG1 o)
  have h6 := GtC.letsSize_Gate C.W C.qQ C.bF (C.sP o 9) (C.oG2 o)
  have h7 := letsSize_ofFn_le (f := fun u : Fin 2 => C.tE o u) fun u => C.size_tE o u
  omega

/-! ### The words are small -/

namespace CIn2

variable {C} {pq pρ pκ pW pB o : ℕ} {G : ℕ → ℤ} {qr ρ κ A : ℕ}
  {Wm : Matrix (Fin C.k ⊕ Fin C.s) (Fin C.k ⊕ Fin C.s) QC} {cz : ℕ → ℕ} {P : ℕ}
  {z : Grid (2 ^ C.K) C.L} {x : (Fin C.k ⊕ Fin C.s) ⊕ Fin C.L}

/-- **The analytic and size conditions of the ranges** of the block, with word exponent `V`
and phase error `ε_Z`. -/
structure CRg (S : C.CIn2 pq pρ pκ pW pB o G qr ρ κ A) (T : S.toCIn.Spec Wm cz P z x)
    (V : ℕ) (εZ : ℝ) : Prop where
  hWn : ‖cm Wm‖ ≤ 17 / 16
  hVn : ‖cm (C.Vsel κ Wm)‖ ≤ 17 / 16
  hD : ‖blkD (cm (C.Vsel κ Wm))‖ ≤ 9 / 16
  hZt : ‖cm (phaseQ (s := C.s) C.bZ C.K P z).get - gridPhase P z‖ ≤ εZ
  hεZ : εZ ≤ 1 / 2
  hb : ((C.L : ℝ) + 1) ^ 2 * (εZ + (1 + C.s + C.k) * (1 / 2 : ℝ) ^ C.bR) ≤ 1 / 64
  hbZ9 : 9 ≤ C.bZ
  hbZK : (4 : ℝ) ^ C.K * (30 * (1 / 2) ^ C.bZ) ≤ 1 / 8
  hVA : A + 1 ≤ V
  hVe : C.eV + C.bZ + 3 ≤ V
  hVz : 2 * C.bZ + 3 ≤ V
  hVp : C.D * ((C.L + 1) * 2 ^ (2 * C.bR + 3)) ≤ 2 ^ V
  hVs : C.eSc + C.qQ + C.K₂ + C.bB + C.bF ≤ V
  hrec : (C.Q + 1) * (C.Q + 1) * 2 ^ C.bB ≤ 2 ^ C.K₂
  hmask : ∀ m < C.K₁ + C.K₂ + C.Kh + C.bF, (G m).natAbs ≤ 1
  hK : C.K₁ + C.K₂ + C.Kh + C.bF ≤ 2 ^ V
  hW : V * 20 < C.W - 1
  hWa : 2 * (C.bR + 1) + (C.prec + 3) * (C.bB + 1) + 8 < C.W - 1

theorem zo {y : ℤ} {N : ℕ} (h : y = 0 ∨ y = 1) : y.natAbs ≤ 2 ^ N := by
  rcases h with rfl | rfl <;> simp [Nat.one_le_two_pow]

theorem ite01 {p : Prop} [Decidable p] : (if p then (1 : ℤ) else 0) = 0 ∨
    (if p then (1 : ℤ) else 0) = 1 := by
  split_ifs <;> simp

theorem nat_le {y N : ℕ} (h : y ≤ N) : ((y : ℤ)).natAbs ≤ N := by
  rw [Int.natAbs_natCast]; exact h

namespace CRg

variable {S : C.CIn2 pq pρ pκ pW pB o G qr ρ κ A} {T : S.toCIn.Spec Wm cz P z x} {V : ℕ}
  {εZ : ℝ} (R : S.CRg T V εZ)
include R

/-- The register fields and the indicators. -/
theorem a_bd {u : ℕ} (hu : u < C.nA) : (G (o + u)).natAbs ≤ 2 ^ A := by
  have hq := S.toCIn.hqA
  match u, hu with
  | 0, _ =>
    rw [Nat.add_zero, S.toCIn.a0_val]; exact nat_le ((Nat.div_le_self _ _).trans hq.le)
  | 1, _ =>
    rw [S.toCIn.sc_val]; exact nat_le (((Nat.mod_le _ _).trans (Nat.div_le_self _ _)).trans hq.le)
  | 2, _ => rw [S.toCIn.t_val]; exact nat_le (S.toCIn.tN_lt.le.trans S.toCIn.QA)
  | 3, _ => rw [S.toCIn.N_val]; exact nat_le S.toCIn.NN_le
  | 4, _ => rw [S.toCIn.kept_val]; exact zo ite01
  | 5, _ => rw [S.toCIn.mid_val]; exact zo ite01
  | 6, _ => rw [S.toCIn.sel_val]; exact zo ite01
  | 7, _ => rw [S.toCIn.Nh_val]; exact nat_le ((Nat.div_le_self _ _).trans S.toCIn.NN_le)
  | 8, _ =>
    rw [S.toCIn.Np_val]
    exact nat_le ((Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))).trans Nat.one_le_two_pow)
  | 9, _ => rw [S.toCIn.ok2_val]; exact zo ite01
  | c + 10, hc =>
    rw [show o + (c + 10) = o + (10 + c) by ring, S.toCIn.eq_val (by simp only [CPar.nA] at hc; omega)]
    exact zo ite01

/-- The entries of the selected matrix. -/
theorem vsel_part (a b : Fin C.k ⊕ Fin C.s) (q : ℕ) :
    |part q (C.Vsel κ Wm a b)| ≤ 2 :=
  part_entry_le (c' := 2) R.hVn (by norm_num) a b q

theorem ds_bd {v : ℕ} (hv : v < 2 * (C.s * C.s)) :
    (G (o + C.oDs + v)).natAbs ≤ 2 ^ (C.eV + 1) := by
  have hs : 0 < C.s := by
    rcases Nat.eq_zero_or_pos C.s with h | h
    · rw [h] at hv; omega
    · exact h
  obtain ⟨a1, a2, a3⟩ := dec2 hv hs
  have e1 := Nat.div_add_mod v 2
  have e2 := Nat.div_add_mod' (v / 2) C.s
  have hp : o + C.oDs + v = C.dsP o (v / 2 / C.s) (v / 2 % C.s) (v % 2) := by
    simp only [CPar.dsP]; omega
  rw [hp]
  exact natAbs_le_pow (S.toCIn.ds_val T.hW ⟨v / 2 / C.s, a1⟩ ⟨v / 2 % C.s, a2⟩ a3)
    (R.vsel_part _ _ _)

theorem cs_bd {v : ℕ} (hv : v < 2 * (C.s * C.k)) :
    (G (o + C.oCs + v)).natAbs ≤ 2 ^ (C.eV + 1) := by
  have hk := S.hk
  obtain ⟨a1, a2, a3⟩ := dec2 hv hk
  have e1 := Nat.div_add_mod v 2
  have e2 := Nat.div_add_mod' (v / 2) C.k
  have hp : o + C.oCs + v = C.csP o (v / 2 / C.k) (v / 2 % C.k) (v % 2) := by
    simp only [CPar.csP]; omega
  rw [hp]
  exact natAbs_le_pow (S.toCIn.cs_val T.hW ⟨v / 2 / C.k, a1⟩ ⟨v / 2 % C.k, a2⟩ a3)
    (R.vsel_part _ _ _)

theorem bit_bd {j i : ℕ} (hj : j < C.s) (hi : i < C.K) : (G (C.bP pB j i)).natAbs ≤ 1 := by
  rw [T.hB j hj i hi, Int.natAbs_natCast]
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))

theorem vZ_bd {j m q : ℕ} (hj : j < C.s) (hm : m ≤ C.K) (hq : q < 2) :
    (G (C.vZ o j m q)).natAbs ≤ 2 ^ (C.bZ + 1) := by
  obtain ⟨h0, h1⟩ := S.toCIn.z_chain T.hB hj m hm
  have hcK := T.hcz j hj
  have hlt : cz j / 2 ^ (C.K - m) < 2 ^ m := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' hm]; exact hcK
  rw [← qpow_eq_top _ _ _ _ hlt] at h0 h1
  have hn := qpow_norm R.hbZ9 R.hbZK (c := cz j / 2 ^ (C.K - m))
    (lt_of_le_of_lt (Nat.div_le_self _ _) hcK)
  have hb := fun q => part_le_of_toC (c := 2) (hn.trans (by norm_num)) q
  rcases two_cases hq with rfl | rfl
  · exact natAbs_le_pow h0 (hb 0)
  · exact natAbs_le_pow h1 (hb 1)

theorem wre_bd : C.wre.natAbs ≤ 2 ^ (C.bZ + 1) :=
  natAbs_le_pow C.wre_eq (part_le_of_toC (c := 2)
    ((rootQ_norm (by have := R.hbZ9; omega) C.K).trans (by norm_num)) 0)

theorem wim_bd : C.wim.natAbs ≤ 2 ^ (C.bZ + 1) :=
  natAbs_le_pow C.wim_eq (part_le_of_toC (c := 2)
    ((rootQ_norm (by have := R.hbZ9; omega) C.K).trans (by norm_num)) 1)

omit R in
theorem one_bd : C.one.natAbs = 2 ^ C.bZ := by unfold CPar.one; rw [Int.natAbs_pow]; rfl

/-- The phase blocks. -/
theorem z_bd {v : ℕ} (hv : v < C.s * C.nZ) :
    (G (o + C.oZ + v)).natAbs ≤ 2 ^ (2 * C.bZ + 3) := by
  have hnZ : C.nZ = 6 * C.K + 2 := rfl
  have hn0 : 0 < C.nZ := by omega
  have hj : v / C.nZ < C.s := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv)
  have hw : v % C.nZ < C.nZ := Nat.mod_lt _ hn0
  have ev := Nat.div_add_mod' v C.nZ
  have p1 : 2 ^ (C.bZ + 1) ≤ 2 ^ (2 * C.bZ + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p0 : 2 ^ C.bZ ≤ 2 ^ (C.bZ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p2 : 2 ^ (C.bZ + 2) ≤ 2 ^ (2 * C.bZ + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  by_cases w0 : v % C.nZ = 0
  · have hp : o + C.oZ + v = C.vZ o (v / C.nZ) 0 0 := by simp only [CPar.vZ, CPar.zbP]; omega
    rw [hp, (S.toCIn.z_one hj).1, CRg.one_bd]; omega
  by_cases w1 : v % C.nZ = 1
  · have hp : o + C.oZ + v = C.vZ o (v / C.nZ) 0 1 := by simp only [CPar.vZ, CPar.zbP]; omega
    rw [hp, (S.toCIn.z_one hj).2]; simp
  obtain ⟨m, f, hmK, hf6, hw2⟩ : ∃ m f, m < C.K ∧ f < 6 ∧ v % C.nZ = 2 + 6 * m + f :=
    ⟨(v % C.nZ - 2) / 6, (v % C.nZ - 2) % 6, by omega, Nat.mod_lt _ (by norm_num), by omega⟩
  have hp : o + C.oZ + v = C.sZ o (v / C.nZ) m f := by simp only [CPar.sZ, CPar.zbP]; omega
  rw [hp]
  obtain ⟨e0, e1, e2, e3, -, -⟩ := S.toCIn.z_step hj hmK
  have hb1 : (G (C.bP pB (v / C.nZ) (C.K - 1 - m))).natAbs ≤ 1 := R.bit_bd hj (by omega)
  have hv0 := R.vZ_bd hj (m := m) hmK.le (q := 0) (by norm_num)
  have hv1 := R.vZ_bd hj (m := m) hmK.le (q := 1) (by norm_num)
  have hre := R.wre_bd
  have him := R.wim_bd
  have hone : C.one.natAbs = 2 ^ C.bZ := CRg.one_bd
  have q1 : 2 ^ (C.bZ + 1) = 2 * 2 ^ C.bZ := by rw [pow_succ]; ring
  have q2 : 2 ^ (C.bZ + 2) = 4 * 2 ^ C.bZ := by rw [pow_add]; ring
  have q3 : 2 ^ (2 * C.bZ + 3) = 8 * (2 ^ C.bZ * 2 ^ C.bZ) := by
    rw [show 2 * C.bZ + 3 = C.bZ + C.bZ + 3 by ring, pow_add, pow_add]; ring
  rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rw [e0]
    have h1 := Int.natAbs_add_le C.one (G (C.bP pB (v / C.nZ) (C.K - 1 - m)) * (C.wre - C.one))
    have h2 : (G (C.bP pB (v / C.nZ) (C.K - 1 - m)) * (C.wre - C.one)).natAbs ≤
        1 * (2 ^ (C.bZ + 1) + 2 ^ C.bZ) := by
      rw [Int.natAbs_mul]
      refine Nat.mul_le_mul hb1 ?_
      have := Int.natAbs_sub_le C.wre C.one
      omega
    omega
  · rw [e1, Int.natAbs_mul]
    have := Nat.mul_le_mul hb1 him
    omega
  · rw [e2]
    have h1 := Int.natAbs_sub_le (G (C.vZ o (v / C.nZ) m 0) * G (C.vZ o (v / C.nZ) m 0))
      (G (C.vZ o (v / C.nZ) m 1) * G (C.vZ o (v / C.nZ) m 1))
    rw [Int.natAbs_mul, Int.natAbs_mul] at h1
    have h2 := Nat.mul_le_mul hv0 hv0
    have h3 := Nat.mul_le_mul hv1 hv1
    rw [q1] at h2 h3
    rw [q3]
    nlinarith
  · rw [e3, Int.natAbs_mul, Int.natAbs_mul]
    have h2 := Nat.mul_le_mul hv0 hv1
    rw [q1] at h2
    rw [q3]
    have h22 : (2 : ℤ).natAbs = 2 := rfl
    rw [h22]
    nlinarith
  · rw [show C.sZ o (v / C.nZ) m 4 = C.vZ o (v / C.nZ) (m + 1) 0 by
      simp only [CPar.sZ, CPar.vZ]; omega]
    exact (R.vZ_bd hj (by omega) (by norm_num)).trans p1
  · rw [show C.sZ o (v / C.nZ) m 5 = C.vZ o (v / C.nZ) (m + 1) 1 by
      simp only [CPar.sZ, CPar.vZ]; omega]
    exact (R.vZ_bd hj (by omega) (by norm_num)).trans p1

theorem x_bd {v : ℕ} (hv : v < 2 * (C.s * C.s)) :
    (G (o + C.oX + v)).natAbs ≤ 2 ^ (C.eV + C.bZ + 3) := by
  have hs : 0 < C.s := by
    rcases Nat.eq_zero_or_pos C.s with h | h
    · rw [h] at hv; omega
    · exact h
  obtain ⟨a1, a2, a3⟩ := dec2 hv hs
  rw [S.toCIn.atX hv, CPar.xE, SelC.eval_cmulE]
  have e1 := Nat.div_add_mod v 2
  have hd : ∀ q < 2, (G (C.dsP o (v / 2 / C.s) (v / 2 % C.s) q)).natAbs ≤ 2 ^ (C.eV + 1) := by
    intro q hq
    have := R.ds_bd (v := 2 * ((v / 2 / C.s) * C.s + v / 2 % C.s) + q) (by
      have := idx_lt a1 a2; omega)
    simpa only [CPar.dsP] using this
  have h := natAbs_cmul (hd 0 (by norm_num)) (hd 1 (by norm_num))
    (R.vZ_bd a2 le_rfl (q := 0) (by norm_num)) (R.vZ_bd a2 le_rfl (q := 1) (by norm_num)) (v % 2)
  refine h.trans (le_of_eq ?_)
  rw [show C.eV + C.bZ + 3 = (C.eV + 1) + (C.bZ + 1) + 1 by ring, pow_add _ _ 1, pow_add]
  ring

theorem u_bd {h j q : ℕ} (hh : h < C.L) (hj : j < C.s) (hq : q < 2) :
    (G (C.uP o h j q)).natAbs ≤ 2 ^ (C.bZ + 1) := by
  have hρ := T.hρx
  have hbR := T.hbR
  rcases x with (b | i) | l
  · have hρb : ρ = b := hρ
    have hb := b.2
    rw [S.toCIn.u_zero (by omega) h hh j hj q hq]; simp
  · have hρi : ρ = C.k + i := hρ
    have h0 := S.toCIn.u_val T.hW T.hB T.hcz T.hbR T.hZ
      (Xq := QArr.ofMat ((C.Vsel κ Wm).toBlocks₂₂ * (phaseQ (s := C.s) C.bZ C.K P z).get))
      (by rw [QArr.get_ofMat, T.hZ]) i hρi h hh ⟨j, hj⟩ q hq
    have hp := pathRow_part_le R.hD P z R.hZt R.hεZ C.bR R.hb i hh ⟨j, hj⟩ q
    exact (natAbs_le_pow h0 hp).trans (Nat.pow_le_pow_right (by norm_num) (by
      unfold scU; split_ifs <;> omega))
  · have hρl : ρ = C.k + C.s + l := hρ
    rw [S.toCIn.u_zero (by simp only [CPar.d]; omega) h hh j hj q hq]; simp

theorem MN_le {y : ℕ} (hy : y < C.D) :
    C.MN ρ S.gW y ≤ (((C.L + 1) * 2 ^ (2 * C.bR + 3) : ℕ) : ℤ) := by
  have hk := S.hk
  unfold MN
  split_ifs with h1 h2 h3
  · push_cast
    have : (2 : ℤ) ^ (2 * C.bR) ≤ 2 ^ (2 * C.bR + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (0 : ℤ) ≤ 2 ^ (2 * C.bR + 3) := by positivity
    nlinarith
  · positivity
  · have hD : C.D = C.k + C.L * C.k := by simp only [CPar.D]; ring
    have hyk : y - C.k < C.k * C.L := by rw [Nat.mul_comm]; omega
    have hh : (y - C.k) / C.k < C.L := Nat.div_lt_of_lt_mul hyk
    have ha : (y - C.k) % C.k < C.k := Nat.mod_lt _ hk
    have g0 := S.hgb _ hh _ ha 0 (by norm_num)
    have g1 := S.hgb _ hh _ ha 1 (by norm_num)
    have b0 : |S.gW ((y - C.k) / C.k) ((y - C.k) % C.k) 0| ≤ 2 ^ (C.bR + 1) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast g0
    have b1 : |S.gW ((y - C.k) / C.k) ((y - C.k) % C.k) 1| ≤ 2 ^ (C.bR + 1) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast g1
    have s0 : S.gW ((y - C.k) / C.k) ((y - C.k) % C.k) 0 * S.gW ((y - C.k) / C.k) ((y - C.k) % C.k) 0
        ≤ 2 ^ (C.bR + 1) * 2 ^ (C.bR + 1) := by
      rw [← abs_mul_self]; rw [abs_mul]; exact mul_le_mul b0 b0 (abs_nonneg _) (by positivity)
    have s1 : S.gW ((y - C.k) / C.k) ((y - C.k) % C.k) 1 * S.gW ((y - C.k) / C.k) ((y - C.k) % C.k) 1
        ≤ 2 ^ (C.bR + 1) * 2 ^ (C.bR + 1) := by
      rw [← abs_mul_self]; rw [abs_mul]; exact mul_le_mul b1 b1 (abs_nonneg _) (by positivity)
    have hm : (((y - C.k) / C.k + 1 : ℕ) : ℤ) ≤ ((C.L + 1 : ℕ) : ℤ) := by exact_mod_cast (by omega)
    have e : (((C.L + 1) * 2 ^ (2 * C.bR + 3) : ℕ) : ℤ) =
        ((C.L + 1 : ℕ) : ℤ) * (2 ^ (C.bR + 1) * 2 ^ (C.bR + 1) + 2 ^ (C.bR + 1) * 2 ^ (C.bR + 1)) := by
      push_cast; ring
    rw [e]
    exact mul_le_mul hm (add_le_add s0 s1)
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by positivity)
  · positivity

theorem m_bd {y : ℕ} (hy : y < C.D) : (G (C.mP o y)).natAbs ≤ (C.L + 1) * 2 ^ (2 * C.bR + 3) := by
  rw [S.m_val hy]
  have h0 := MN_nonneg (C := C) ρ S.gW y
  have h1 := R.MN_le hy
  omega

theorem p_bd {x' : ℕ} (hx : x' ≤ C.D) :
    (G (C.pP o x')).natAbs ≤ C.D * ((C.L + 1) * 2 ^ (2 * C.bR + 3)) := by
  rw [S.p_val x' hx]
  have h0 := PN_nonneg (C := C) ρ S.gW x'
  have h1 : C.PN ρ S.gW x' ≤ ((x' * ((C.L + 1) * 2 ^ (2 * C.bR + 3)) : ℕ) : ℤ) := by
    unfold PN
    calc ∑ y ∈ Finset.range x', C.MN ρ S.gW y
        ≤ ∑ _y ∈ Finset.range x', (((C.L + 1) * 2 ^ (2 * C.bR + 3) : ℕ) : ℤ) :=
          Finset.sum_le_sum fun y hy => R.MN_le (by have := Finset.mem_range.1 hy; omega)
      _ = _ := by simp
  have h2 : x' * ((C.L + 1) * 2 ^ (2 * C.bR + 3)) ≤ C.D * ((C.L + 1) * 2 ^ (2 * C.bR + 3)) :=
    Nat.mul_le_mul_right _ hx
  omega

theorem f_bd {x' : ℕ} (hx : x' ≤ C.D) : (G (C.fP o x')).natAbs ≤ C.Q := by
  rw [S.f_val hx, Int.natAbs_natCast]; exact S.FN_le hx

theorem s_bd {j : ℕ} (hj : j < 13) : (G (C.sP o j)).natAbs ≤ 2 ^ A + 2 ^ (C.bR + 1) := by
  have hQ := S.toCIn.QA
  have hDA := S.toCIn.DA
  have hD1 : 1 ≤ C.D := by
    have := S.hk
    simp only [CPar.D]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hc : ∀ x, C.codeN x ≤ 2 * C.D := fun x => by unfold CPar.codeN; split_ifs <;> omega
  have hF : ∀ {y : ℕ}, y ≤ C.Q → ((y : ℤ)).natAbs ≤ 2 ^ A + 2 ^ (C.bR + 1) := fun h => by
    rw [Int.natAbs_natCast]; exact (h.trans hQ).trans (Nat.le_add_right _ _)
  have hk1 := k1N_le (C := C) ρ S.gW (C.tN qr)
  have hk2 := x2N_le (C := C) qr
  have hg : ∀ x' q, q < 2 → (C.gx S.gW x' q).natAbs ≤ 2 ^ A + 2 ^ (C.bR + 1) := fun x' q hq =>
    (S.gx_bd x' hq).trans (Nat.le_add_left _ _)
  have hfl : ∀ x', ((C.flN ρ x' : ℕ) : ℤ).natAbs ≤ 2 ^ A + 2 ^ (C.bR + 1) := fun x' => by
    rw [Int.natAbs_natCast]
    exact (show C.flN ρ x' ≤ 1 by unfold flN; split_ifs <;> omega).trans
      (Nat.one_le_two_pow.trans (Nat.le_add_right _ _))
  match j, hj with
  | 0, _ =>
    rw [S.code1_val, Int.natAbs_natCast]
    exact ((hc S.k1).trans hDA).trans (Nat.le_add_right _ _)
  | 1, _ => rw [S.left1_val]; exact hF (S.FN_le hk1)
  | 2, _ => rw [S.right1_val]; exact hF (FRN_le S.hS)
  | 3, _ => rw [S.len1_val]; exact hF ((Nat.sub_le _ _).trans (FRN_le S.hS))
  | 4, _ => rw [S.X1_val]; exact hg _ 0 (by norm_num)
  | 5, _ => rw [S.Y1_val, Int.natAbs_neg]; exact hg _ 1 (by norm_num)
  | 6, _ => rw [S.fl1_val]; exact hfl _
  | 7, _ => rw [S.left2_val]; exact hF (S.FN_le hk2)
  | 8, _ => rw [S.right2_val]; exact hF (FRN_le S.hS)
  | 9, _ => rw [S.len2_val]; exact hF ((Nat.sub_le _ _).trans (FRN_le S.hS))
  | 10, _ => rw [S.X2_val]; exact hg _ 0 (by norm_num)
  | 11, _ => rw [S.Y2_val, Int.natAbs_neg]; exact hg _ 1 (by norm_num)
  | 12, _ => rw [S.fl2_val]; exact hfl _

/-- **Every word of the block before the angle blocks is at most `2^V`.** -/
theorem pre_bd {u : ℕ} (hu : u < C.nPre) : (G (o + u)).natAbs ≤ 2 ^ V := by
  have pw : ∀ {a b : ℕ}, a ≤ b → 2 ^ a ≤ 2 ^ b := fun h => Nat.pow_le_pow_right (by norm_num) h
  have hA : 2 ^ A ≤ 2 ^ V := pw (by have := R.hVA; omega)
  have hQ := S.toCIn.QA
  have hk := S.hk
  have hbR := T.hbR
  have hD1 : 1 ≤ C.D := by
    simp only [CPar.D]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have pe1 : 2 ^ (C.eV + 1) ≤ 2 ^ V := pw (by have := R.hVe; omega)
  have pz : 2 ^ (2 * C.bZ + 3) ≤ 2 ^ V := pw R.hVz
  have px : 2 ^ (C.eV + C.bZ + 3) ≤ 2 ^ V := pw R.hVe
  have pu : 2 ^ (C.bZ + 1) ≤ 2 ^ V := pw (by have := R.hVz; omega)
  have pg : 2 ^ (C.bR + 1) ≤ 2 ^ V := pw (by have := R.hVz; omega)
  have pm : (C.L + 1) * 2 ^ (2 * C.bR + 3) ≤ 2 ^ V :=
    le_trans (Nat.le_mul_of_pos_left _ hD1) R.hVp
  have pp := R.hVp
  have ps : 2 ^ A + 2 ^ (C.bR + 1) ≤ 2 ^ V := by
    have h1 : 2 ^ A ≤ 2 ^ (V - 1) := pw (by have := R.hVA; omega)
    have h2 : 2 ^ (C.bR + 1) ≤ 2 ^ (V - 1) := pw (by have := R.hVz; omega)
    have h3 : 2 ^ V = 2 ^ (V - 1) + 2 ^ (V - 1) := by
      rw [← two_mul, ← pow_succ']; congr 1; have := R.hVz; omega
    omega
  by_cases c1 : u < C.nA
  · exact (R.a_bd c1).trans hA
  by_cases c2 : u < C.oCs
  · have := R.ds_bd (v := u - C.oDs) (by comega)
    rw [show o + C.oDs + (u - C.oDs) = o + u by comega] at this
    exact this.trans pe1
  by_cases c3 : u < C.oZ
  · have := R.cs_bd (v := u - C.oCs) (by comega)
    rw [show o + C.oCs + (u - C.oCs) = o + u by comega] at this
    exact this.trans pe1
  by_cases c4 : u < C.oX
  · have := R.z_bd (v := u - C.oZ) (by comega)
    rw [show o + C.oZ + (u - C.oZ) = o + u by comega] at this
    exact this.trans pz
  by_cases c5 : u < C.oU
  · have := R.x_bd (v := u - C.oX) (by comega)
    rw [show o + C.oX + (u - C.oX) = o + u by comega] at this
    exact this.trans px
  by_cases c6 : u < C.oG
  · have hv : u - C.oU < 2 * (C.L * C.s) := by comega
    have hs : 0 < C.s := by
      rcases Nat.eq_zero_or_pos C.s with h | h
      · rw [h] at hv; omega
      · exact h
    obtain ⟨a1, a2, a3⟩ := dec2 hv hs
    have e1 := Nat.div_add_mod (u - C.oU) 2
    have e2 := Nat.div_add_mod' ((u - C.oU) / 2) C.s
    have hp : o + u = C.uP o ((u - C.oU) / 2 / C.s) ((u - C.oU) / 2 % C.s) ((u - C.oU) % 2) := by
      simp only [CPar.uP]; comega
    rw [hp]
    exact (R.u_bd a1 a2 a3).trans pu
  by_cases c7 : u < C.oM
  · have hv : u - C.oG < 2 * (C.L * C.k) := by comega
    obtain ⟨a1, a2, a3⟩ := dec2 hv hk
    have e1 := Nat.div_add_mod (u - C.oG) 2
    have e2 := Nat.div_add_mod' ((u - C.oG) / 2) C.k
    have hp : o + u = C.gP o ((u - C.oG) / 2 / C.k) ((u - C.oG) / 2 % C.k) ((u - C.oG) % 2) := by
      simp only [CPar.gP]; comega
    rw [hp]
    exact (S.hgb _ a1 _ a2 _ a3).trans pg
  by_cases c8 : u < C.oP
  · rw [show o + u = C.mP o (u - C.oM) by comega]
    exact (R.m_bd (by comega)).trans pm
  by_cases c9 : u < C.oF
  · rw [show o + u = C.pP o (u - C.oP) by comega]
    exact (R.p_bd (by comega)).trans pp
  by_cases c10 : u < C.oE
  · rw [show o + u = C.fP o (u - C.oF) by comega]
    exact (R.f_bd (by comega)).trans (hQ.trans hA)
  by_cases c11 : u < C.oE2
  · rw [show o + u = C.eP o (u - C.oE) by comega, S.e_val (by comega)]
    exact zo ite01
  by_cases c12 : u < C.oS
  · rw [show o + u = C.e2P o (u - C.oE2) by comega, S.e2_val (by comega)]
    exact zo ite01
  rw [show o + u = C.sP o (u - C.oS) by comega]
  exact (R.s_bd (by comega)).trans ps

/-! ### The range condition -/

theorem V1 : 1 ≤ V := by have := R.hVz; omega

theorem pwV {N : ℕ} (h : N ≤ V) : 2 ^ N ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) h

theorem cb {v : ℕ} (h1 : o ≤ v) (h2 : v < o + C.nPre) :
    (var v).CBd (fun u => (G u).natAbs) V := by
  have := R.pre_bd (u := v - o) (by omega)
  rw [show o + (v - o) = v by omega] at this
  exact this

omit R in
theorem cv {v N : ℕ} (h : (G v).natAbs ≤ N) (hN : N ≤ 2 ^ V) :
    (var v).CBd (fun u => (G u).natAbs) V := h.trans hN

omit R in
theorem cn {c N : ℕ} (h : c ≤ N) (hN : N ≤ 2 ^ V) :
    (cst (c : ℤ)).CBd (fun u => (G u).natAbs) V := by
  show ((c : ℤ)).natAbs ≤ _; rw [Int.natAbs_natCast]; exact h.trans hN

omit R in
theorem c0 : (cst (0 : ℤ)).CBd (fun u => (G u).natAbs) V := by
  show ((0 : ℤ)).natAbs ≤ _; simp

theorem c1 : (cst (1 : ℤ)).CBd (fun u => (G u).natAbs) V := by
  show ((1 : ℤ)).natAbs ≤ _; simp [Nat.one_le_two_pow]

theorem crude {e : WExp} (hc : e.CBd (fun v => (G v).natAbs) V) (hs : e.size ≤ 18) :
    e.AllIn C.W G :=
  allIn_crude R.V1 hc (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) R.hW)

theorem pw2 {c : ℕ} (hc : c ≤ 18) : 2 ^ (V * c) < 2 ^ (C.W - 1) :=
  Nat.pow_lt_pow_right (by norm_num) (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) R.hW)

/-- The static check of a sum of at most `2^V` small terms. -/
theorem sumMO {l : List WExp} {c : ℕ} (hc : c ≤ 15) (hb : ∀ e ∈ l, e.CBd (fun v => (G v).natAbs) V)
    (hs : ∀ e ∈ l, e.size ≤ c) (hl : l.length ≤ 2 ^ V) :
    MO (fun v => (G v).natAbs) C.W (sumE l) (2 ^ (V * (c + 2))) := by
  have hW1 : V * (c + 1) < C.W - 1 := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) R.hW
  have e : 2 ^ (V * (c + 2)) = 2 ^ V * 2 ^ (V * (c + 1)) := by rw [← pow_add]; ring_nf
  have hle : l.length * 2 ^ (V * (c + 1)) ≤ 2 ^ (V * (c + 2)) := by
    rw [e]; exact Nat.mul_le_mul_right _ hl
  exact (FqC.MO_sumE R.V1 hb hs hW1 (lt_of_le_of_lt hle (R.pw2 (by omega)))).mono hle

/-- The inputs. -/
theorem in_q : (G pq).natAbs ≤ 2 ^ V := by
  rw [S.toCIn.hq, Int.natAbs_natCast]
  exact S.toCIn.hqA.le.trans (R.pwV (by have := R.hVA; omega))

theorem in_ρ : (G pρ).natAbs ≤ 2 ^ V := by
  rw [S.toCIn.hρ, Int.natAbs_natCast]
  exact S.toCIn.hρA.le.trans (R.pwV (by have := R.hVA; omega))

theorem in_κ : (G pκ).natAbs ≤ 2 ^ V := by
  rw [S.toCIn.hκ, Int.natAbs_natCast]
  exact S.toCIn.hκA.le.trans (R.pwV (by have := R.hVA; omega))

theorem in_w {p c q : ℕ} (hp : p < C.d) (hc : c < C.d) (hq : q < 2) :
    (G (C.wP pW p c q)).natAbs ≤ 2 ^ V := by
  have h := T.hW ⟨p, hp⟩ ⟨c, hc⟩ q hq
  exact (natAbs_le_pow h (part_entry_le (c' := 2) R.hWn (by norm_num) _ _ q)).trans
    (R.pwV (by have := R.hVe; omega))

theorem in_b {j i : ℕ} (hj : j < C.s) (hi : i < C.K) : (G (C.bP pB j i)).natAbs ≤ 2 ^ V :=
  (R.bit_bd hj hi).trans Nat.one_le_two_pow

theorem bA : 2 ^ A ≤ 2 ^ V := R.pwV (by have := R.hVA; omega)

/-- Constants of the register fields. -/
theorem cA {c : ℕ} (h : c ≤ 2 ^ A) : (cst (c : ℤ)).CBd (fun u => (G u).natAbs) V :=
  cn h R.bA

theorem cAs {c : ℕ} (h1 : 1 ≤ c) (h : c ≤ 2 ^ A) :
    (cst ((c : ℤ) - 1)).CBd (fun u => (G u).natAbs) V := by
  show ((c : ℤ) - 1).natAbs ≤ _
  have : ((c : ℤ) - 1) = ((c - 1 : ℕ) : ℤ) := by omega
  rw [this, Int.natAbs_natCast]; exact (show c - 1 ≤ 2 ^ A by omega).trans R.bA

/-! #### The words before the angle blocks, group by group -/

theorem facts : 0 < C.k ∧ C.d ≤ 2 ^ A ∧ C.k ≤ 2 ^ A ∧ 2 * C.D + C.d + C.Q + 4 ≤ 2 ^ A ∧
    1 ≤ C.D ∧ C.s ≤ 2 ^ V ∧ C.D + 1 ≤ 2 ^ V ∧ C.L * C.k ≤ 2 ^ V := by
  have hk := S.hk
  have hdA := S.toCIn.dA
  have hDA := S.toCIn.hDA
  have hLk := C.LkD
  have hA := R.bA
  have hD1 : 1 ≤ C.D := by
    simp only [CPar.D]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨hk, hdA, S.toCIn.kA, hDA, hD1, ?_, ?_, ?_⟩
  · have : C.s ≤ C.d := by simp only [CPar.d]; omega
    omega
  · omega
  · omega

theorem aE_allIn {u : ℕ} (hu : u < C.nA) : (C.aE pq pρ pκ o u).AllIn C.W G := by
  obtain ⟨hk, hdA, hkA, hDA, hD1, -, -, -⟩ := R.facts
  have hVs := R.hVs
  have blk : ∀ {v : ℕ}, o ≤ v → v < o + C.nPre → (var v).CBd (fun u => (G u).natAbs) V :=
    fun h1 h2 => R.cb h1 h2
  refine R.crude ?_ ((C.size_aE pq pρ pκ o u).trans (by norm_num))
  match u, hu with
  | 0, _ => exact cv R.in_q le_rfl
  | 1, _ =>
    exact ⟨blk (by omega) (by comega), cn le_rfl (R.pwV (by omega)), blk (by omega) (by comega)⟩
  | 2, _ =>
    exact ⟨blk (by omega) (by comega), cn le_rfl (R.pwV (by omega)), blk (by omega) (by comega)⟩
  | 3, _ => exact blk (by omega) (by comega)
  | 4, _ => exact CBd_geZ ⟨R.cAs hk hkA, cv R.in_ρ le_rfl⟩
  | 5, _ =>
    exact ⟨CBd_geZ ⟨cv R.in_ρ le_rfl, R.cA hkA⟩,
      CBd_geZ ⟨R.cAs (by simp only [CPar.d]; omega) hdA, cv R.in_ρ le_rfl⟩⟩
  | 6, _ => exact CBd_geZ ⟨R.cA (show 3 ≤ 2 ^ A by omega), cv R.in_κ le_rfl⟩
  | 7, _ => exact blk (by omega) (by comega)
  | 8, _ => exact ⟨blk (by omega) (by comega), R.cA (show 2 ≤ 2 ^ A by omega),
      blk (by omega) (by comega)⟩
  | 9, _ =>
    have e : (2 * (C.D : ℤ) - 1) = ((2 * C.D - 1 : ℕ) : ℤ) := by omega
    refine ⟨CBd_geZ ⟨?_, blk (by omega) (by comega)⟩, R.c1, blk (by omega) (by comega)⟩
    rw [e]; exact R.cA (by omega)
  | c + 10, hc =>
    have hcd : c < C.d := by simp only [CPar.nA] at hc; omega
    exact ⟨CBd_geZ ⟨cv R.in_ρ le_rfl, R.cA (by omega)⟩, CBd_geZ ⟨R.cA (by omega), cv R.in_ρ le_rfl⟩⟩

theorem dsE_allIn {v : ℕ} (hv : v < 2 * (C.s * C.s)) : (C.dsE pW o v).AllIn C.W G := by
  have hs : 0 < C.s := by
    rcases Nat.eq_zero_or_pos C.s with h | h
    · rw [h] at hv; omega
    · exact h
  obtain ⟨a1, a2, a3⟩ := dec2 hv hs
  have blk : ∀ {v : ℕ}, o ≤ v → v < o + C.nPre → (var v).CBd (fun u => (G u).natAbs) V :=
    fun h1 h2 => R.cb h1 h2
  refine R.crude ?_ (by unfold dsE; exact (size_mixE _ _ _ _).trans (by norm_num))
  have w1 := R.in_w (p := C.k + v / 2 / C.s) (c := C.k + v / 2 % C.s) (q := v % 2)
    (by simp only [CPar.d]; omega) (by simp only [CPar.d]; omega) a3
  have w2 := R.in_w (p := C.k + v / 2 % C.s) (c := C.k + v / 2 / C.s) (q := v % 2)
    (by simp only [CPar.d]; omega) (by simp only [CPar.d]; omega) a3
  unfold dsE mixE
  split_ifs
  · exact ⟨⟨blk (by omega) (by comega), cv w1 le_rfl⟩, ⟨⟨R.c1, blk (by omega) (by comega)⟩, cv w2 le_rfl⟩⟩
  · exact ⟨⟨blk (by omega) (by comega), cv w1 le_rfl⟩, ⟨⟨R.c1, blk (by omega) (by comega)⟩, cv w2 le_rfl⟩⟩

theorem csE_allIn {v : ℕ} (hv : v < 2 * (C.s * C.k)) : (C.csE pW o v).AllIn C.W G := by
  have hk := S.hk
  obtain ⟨a1, a2, a3⟩ := dec2 hv hk
  have blk : ∀ {v : ℕ}, o ≤ v → v < o + C.nPre → (var v).CBd (fun u => (G u).natAbs) V :=
    fun h1 h2 => R.cb h1 h2
  refine R.crude ?_ (by unfold csE; exact (size_mixE _ _ _ _).trans (by norm_num))
  have w1 := R.in_w (p := C.k + v / 2 / C.k) (c := v / 2 % C.k) (q := v % 2)
    (by simp only [CPar.d]; omega) (by simp only [CPar.d]; omega) a3
  have w2 := R.in_w (p := v / 2 % C.k) (c := C.k + v / 2 / C.k) (q := v % 2)
    (by simp only [CPar.d]; omega) (by simp only [CPar.d]; omega) a3
  unfold csE mixE
  split_ifs
  · exact ⟨⟨blk (by omega) (by comega), cv w1 le_rfl⟩, ⟨⟨R.c1, blk (by omega) (by comega)⟩, cv w2 le_rfl⟩⟩
  · exact ⟨⟨blk (by omega) (by comega), cv w1 le_rfl⟩, ⟨⟨R.c1, blk (by omega) (by comega)⟩, cv w2 le_rfl⟩⟩

theorem zE_allIn {v : ℕ} (hv : v < C.s * C.nZ) : (C.zE pB o v).AllIn C.W G := by
  refine R.crude ?_ ((C.size_zE pB o v).trans (by norm_num))
  have hnZ : C.nZ = 6 * C.K + 2 := rfl
  have hn0 : 0 < C.nZ := by omega
  have hj : v / C.nZ < C.s := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv)
  have ev := Nat.div_add_mod' v C.nZ
  have hw := Nat.mod_lt v hn0
  have hjn : v / C.nZ * C.nZ + C.nZ ≤ C.s * C.nZ := by
    have := Nat.mul_le_mul_right C.nZ (show v / C.nZ + 1 ≤ C.s by omega)
    rw [Nat.succ_mul] at this; exact this
  have zb : ∀ {w : ℕ}, w < C.nZ →
      (var (C.zbP o (v / C.nZ) + w)).CBd (fun u => (G u).natAbs) V := fun hw' =>
    R.cb (by simp only [CPar.zbP]; omega) (by simp only [CPar.zbP]; comega)
  have hone : C.one.natAbs ≤ 2 ^ V := by
    rw [CRg.one_bd]; exact R.pwV (by have := R.hVz; omega)
  have hwo : (C.wre - C.one).natAbs ≤ 2 ^ V := by
    have h1 := Int.natAbs_sub_le C.wre C.one
    have h2 := R.wre_bd
    have h3 : C.one.natAbs = 2 ^ C.bZ := CRg.one_bd
    have h4 : 2 ^ (C.bZ + 2) ≤ 2 ^ V := R.pwV (by have := R.hVz; omega)
    have h5 : 2 ^ (C.bZ + 2) = 4 * 2 ^ C.bZ := by rw [pow_add]; ring
    have h6 : 2 ^ (C.bZ + 1) = 2 * 2 ^ C.bZ := by rw [pow_succ]; ring
    omega
  have hwi : C.wim.natAbs ≤ 2 ^ V := R.wim_bd.trans (R.pwV (by have := R.hVz; omega))
  have h2 : (cst (2 : ℤ)).CBd (fun u => (G u).natAbs) V := by
    show 2 ≤ 2 ^ V
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ V := R.pwV R.V1
  unfold zE zStep
  split_ifs with z0 z1 f0 f1 f2 f3 f4
  · exact hone
  · exact c0
  · exact ⟨hone, cv (R.in_b hj (by omega)) le_rfl, hwo⟩
  · exact ⟨cv (R.in_b hj (by omega)) le_rfl, hwi⟩
  · exact ⟨⟨zb (by omega), zb (by omega)⟩, ⟨zb (by omega), zb (by omega)⟩⟩
  · exact ⟨h2, ⟨zb (by omega), zb (by omega)⟩⟩
  · exact ⟨⟨zb (by omega), zb (by omega)⟩, ⟨zb (by omega), zb (by omega)⟩⟩
  · exact ⟨⟨zb (by omega), zb (by omega)⟩, ⟨zb (by omega), zb (by omega)⟩⟩

theorem cmul_CBd {q a0 a1 b0 b1 : ℕ} (h0 : (var a0).CBd (fun u => (G u).natAbs) V)
    (h1 : (var a1).CBd (fun u => (G u).natAbs) V) (h2 : (var b0).CBd (fun u => (G u).natAbs) V)
    (h3 : (var b1).CBd (fun u => (G u).natAbs) V) :
    (cmulE q (var a0) (var a1) (var b0) (var b1)).CBd (fun u => (G u).natAbs) V := by
  unfold cmulE; split_ifs
  · exact ⟨⟨h0, h2⟩, ⟨h1, h3⟩⟩
  · exact ⟨⟨h0, h3⟩, ⟨h1, h2⟩⟩

theorem xE_allIn {v : ℕ} (hv : v < 2 * (C.s * C.s)) : (C.xE o v).AllIn C.W G := by
  have hs : 0 < C.s := by
    rcases Nat.eq_zero_or_pos C.s with h | h
    · rw [h] at hv; omega
    · exact h
  obtain ⟨a1, a2, a3⟩ := dec2 hv hs
  have hnZ : C.nZ = 6 * C.K + 2 := rfl
  have hil := idx_lt a1 a2
  have hjn : v / 2 % C.s * C.nZ + C.nZ ≤ C.s * C.nZ := by
    have := Nat.mul_le_mul_right C.nZ (show v / 2 % C.s + 1 ≤ C.s by omega)
    rw [Nat.succ_mul] at this; exact this
  refine R.crude ?_ (by unfold xE; exact (size_cmulE _ _ _ _ _).trans (by norm_num))
  exact R.cmul_CBd (R.cb (by comega) (by comega)) (R.cb (by comega) (by comega))
    (R.cb (by comega) (by comega)) (R.cb (by comega) (by comega))

theorem uE_allIn {v : ℕ} (hv : v < 2 * (C.L * C.s)) : (C.uE o v).AllIn C.W G := by
  have hs : 0 < C.s := by
    rcases Nat.eq_zero_or_pos C.s with h | h
    · rw [h] at hv; omega
    · exact h
  obtain ⟨-, -, -, -, -, hsV, -, -⟩ := R.facts
  obtain ⟨a1, a2, a3⟩ := dec2 hv hs
  have hnZ : C.nZ = 6 * C.K + 2 := rfl
  have hjn : v / 2 % C.s * C.nZ + C.nZ ≤ C.s * C.nZ := by
    have := Nat.mul_le_mul_right C.nZ (show v / 2 % C.s + 1 ≤ C.s by omega)
    rw [Nat.succ_mul] at this; exact this
  unfold uE
  split_ifs with h0
  · exact R.crude ⟨R.cb (by comega) (by comega), R.cb (by comega) (by comega)⟩ (by simp [size])
  · refine allIn_of_MO (MO.sar' (R.sumMO (c := 3) (by norm_num) ?_ ?_ (by simpa using hsV)) _)
    · intro e he
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
      have hl' := List.mem_range.1 hl
      have hh : v / 2 / C.s - 1 < C.L := lt_of_le_of_lt (Nat.sub_le _ _) a1
      have i1 := idx_lt hh hl'
      have i2 := idx_lt hl' a2
      exact R.cmul_CBd (R.cb (by comega) (by comega)) (R.cb (by comega) (by comega))
        (R.cb (by comega) (by comega)) (R.cb (by comega) (by comega))
    · intro e he
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 he
      exact size_cmulE _ _ _ _ _

theorem gE_allIn {v : ℕ} (hv : v < 2 * (C.L * C.k)) : (C.gE o v).AllIn C.W G := by
  have hk := S.hk
  obtain ⟨-, -, -, -, -, hsV, -, -⟩ := R.facts
  obtain ⟨a1, a2, a3⟩ := dec2 hv hk
  unfold gE
  refine allIn_of_MO (MO.sar' (R.sumMO (c := 3) (by norm_num) ?_ ?_ (by simpa using hsV)) _)
  · intro e he
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
    have hl' := List.mem_range.1 hl
    have i1 := idx_lt a1 hl'
    have i2 := idx_lt hl' a2
    exact R.cmul_CBd (R.cb (by comega) (by comega)) (R.cb (by comega) (by comega))
      (R.cb (by comega) (by comega)) (R.cb (by comega) (by comega))
  · intro e he
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 he
    exact size_cmulE _ _ _ _ _

theorem mE_allIn {y : ℕ} (hy : y < C.D) : (C.mE o y).AllIn C.W G := by
  obtain ⟨hk, -, -, hDA, -, -, hD1V, -⟩ := R.facts
  refine R.crude ?_ ((C.size_mE o y).trans (by norm_num))
  unfold mE
  split_ifs with h1
  · exact ⟨R.cb (by comega) (by comega),
      cn le_rfl (R.pwV (by have := R.hVz; have := T.hbR; omega))⟩
  · have hD : C.D = C.k + C.L * C.k := by simp only [CPar.D]; ring
    have hyk : y - C.k < C.k * C.L := by rw [Nat.mul_comm]; omega
    have hh : (y - C.k) / C.k < C.L := Nat.div_lt_of_lt_mul hyk
    have ha : (y - C.k) % C.k < C.k := Nat.mod_lt _ hk
    have i1 := idx_lt hh ha
    have hL : C.L + 1 ≤ 2 ^ V := by
      have : C.L + 1 ≤ C.D := by simp only [CPar.D]; nlinarith
      omega
    exact ⟨R.cb (by comega) (by comega), cn (show (y - C.k) / C.k + 1 ≤ C.L + 1 by omega) hL,
      ⟨R.cb (by comega) (by comega), R.cb (by comega) (by comega)⟩,
      ⟨R.cb (by comega) (by comega), R.cb (by comega) (by comega)⟩⟩

theorem pE_allIn {y : ℕ} (hy : y < C.D + 1) : (C.pE o y).AllIn C.W G := by
  unfold pE
  split_ifs with h1
  · exact R.crude c0 (by simp [size])
  · exact R.crude ⟨R.cb (by comega) (by comega), R.cb (by comega) (by comega)⟩ (by simp [size])

theorem fE_allIn {y : ℕ} (hy : y < C.D + 1) : (C.fE o y).AllIn C.W G := by
  have hVs := R.hVs
  unfold fE shE
  split_ifs with h1
  · exact R.crude ⟨R.cb (by comega) (by comega), cn (Nat.pow_le_pow_right (by norm_num)
      (show C.qQ - C.eM ≤ C.qQ by omega)) (R.pwV (by omega))⟩ (by simp [size])
  · exact R.crude (R.cb (by comega) (by comega)) (by simp [size])

theorem eE_allIn {y : ℕ} (hy : y < C.D + 1) : (C.eE o y).AllIn C.W G := by
  refine R.crude ?_ ((C.size_eE o y).trans (by norm_num))
  unfold eE
  split_ifs with h1
  · exact ⟨CBd_geZ ⟨R.cb (by comega) (by comega), R.cb (by comega) (by comega)⟩,
      CBd_geZ ⟨⟨R.cb (by comega) (by comega), R.c1⟩, R.cb (by comega) (by comega)⟩⟩
  · exact CBd_geZ ⟨R.cb (by comega) (by comega), R.cb (by comega) (by comega)⟩

theorem e2E_allIn {y : ℕ} (hy : y < C.D + 1) : (C.e2E o y).AllIn C.W G := by
  obtain ⟨-, -, -, hDA, -, -, -, -⟩ := R.facts
  refine R.crude ?_ ((C.size_e2E o y).trans (by norm_num))
  unfold e2E
  split_ifs with h1
  · exact ⟨R.cb (by comega) (by comega), CBd_geZ ⟨R.cb (by comega) (by comega), R.cA (by omega)⟩,
      CBd_geZ ⟨R.cA (by omega), R.cb (by comega) (by comega)⟩⟩
  · exact ⟨R.c1, R.cb (by comega) (by comega)⟩

/-- The selected records of a word with indicators `pe`. -/
theorem wS_allIn {pe : ℕ → ℕ} (hpe : ∀ y ≤ C.D, o ≤ pe y ∧ pe y < o + C.nPre) {b j : ℕ}
    (hb : b + 1 < 13) (hj : j < 6) : (C.wS pe o b j).AllIn C.W G := by
  have _ := hj  -- not needed by this proof; kept in the statement
  obtain ⟨hk, -, -, hDA, -, -, hD1V, hLkV⟩ := R.facts
  have hLk := C.LkD
  have hD : C.D = C.k + C.L * C.k := by simp only [CPar.D]; ring
  unfold wS
  split_ifs with j0 j1 j2 j3 j4
  · refine allIn_of_MO (R.sumMO (c := 1) (by norm_num) ?_ ?_ (by simpa using hD1V))
    · intro e he
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
      have hy' := List.mem_range.1 hy
      exact ⟨R.cb (hpe y (by omega)).1 (hpe y (by omega)).2, R.cb (by comega) (by comega)⟩
    · intro e he
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 he
      simp [size]
  · refine allIn_of_MO (R.sumMO (c := 2) (by norm_num) ?_ ?_ (by simpa using hD1V))
    · intro e he
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
      have hy' := List.mem_range.1 hy
      refine ⟨R.cb (hpe y (by omega)).1 (hpe y (by omega)).2, ?_⟩
      unfold fR
      split_ifs with h
      · exact R.cb (by comega) (by comega)
      · exact cn le_rfl ((show C.Q ≤ 2 ^ A by omega).trans R.bA)
    · intro e he
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 he
      unfold fR; split_ifs <;> simp [size]
  · exact R.crude ⟨R.cb (by comega) (by comega), R.cb (by comega) (by comega)⟩ (by simp [size])
  · refine allIn_of_MO (R.sumMO (c := 1) (by norm_num) ?_ ?_ (by simpa using hLkV))
    · intro e he
      obtain ⟨μ, hμ, rfl⟩ := List.mem_map.1 he
      have hμ' := List.mem_range.1 hμ
      have hh : μ / C.k < C.L := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hμ')
      have i1 := idx_lt hh (Nat.mod_lt μ hk)
      exact ⟨R.cb (hpe _ (by omega)).1 (hpe _ (by omega)).2, R.cb (by comega) (by comega)⟩
    · intro e he
      obtain ⟨μ, -, rfl⟩ := List.mem_map.1 he
      simp [size]
  · have hm := R.sumMO (c := 1) (l := (List.range (C.L * C.k)).map fun μ =>
      mul (var (pe (C.k + μ))) (var (C.gP o (μ / C.k) (μ % C.k) 1))) (by norm_num) (fun e he => by
        obtain ⟨μ, hμ, rfl⟩ := List.mem_map.1 he
        have hμ' := List.mem_range.1 hμ
        have hh : μ / C.k < C.L := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hμ')
        have i1 := idx_lt hh (Nat.mod_lt μ hk)
        exact ⟨R.cb (hpe _ (by omega)).1 (hpe _ (by omega)).2, R.cb (by comega) (by comega)⟩)
      (fun e he => by obtain ⟨μ, -, rfl⟩ := List.mem_map.1 he; simp [size])
      (by simpa using hLkV)
    exact allIn_of_MO (MO.sub' (MO.cst' (by simp) (Nat.two_pow_pos _)) hm
      (by have := R.pw2 (c := 1 + 2) (by norm_num); omega))
  · have hm := R.sumMO (c := 0) (l := (List.range (C.L * C.k)).map fun μ => var (pe (C.k + μ)))
      (by norm_num) (fun e he => by
        obtain ⟨μ, hμ, rfl⟩ := List.mem_map.1 he
        have hμ' := List.mem_range.1 hμ
        exact R.cb (hpe _ (by omega)).1 (hpe _ (by omega)).2)
      (fun e he => by obtain ⟨μ, -, rfl⟩ := List.mem_map.1 he; simp [size])
      (by simpa using hLkV)
    have hv : MO (fun u => (G u).natAbs) C.W (var (o + 5)) (2 ^ V) :=
      MO.var' (R.pre_bd (u := 5) (by comega)) (R.pw2 (c := 1) (by norm_num) |>.trans_eq' (by ring))
    refine allIn_of_MO (MO.mul' hv hm ?_)
    rw [← pow_add]
    exact R.pw2 (c := 3) (by norm_num) |>.trans_eq' (by ring_nf)

/-- The selections are in range. -/
theorem sE_allIn {j : ℕ} (hj : j < 13) : (C.sE o j).AllIn C.W G := by
  obtain ⟨hk, -, -, hDA, hD1, -, hD1V, -⟩ := R.facts
  unfold sE
  split_ifs with j0 j1
  · refine allIn_of_MO (R.sumMO (c := 2) (by norm_num) ?_ ?_ (by simpa using hD1V))
    · intro e he
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
      have hy' := List.mem_range.1 hy
      have hc : C.codeN y ≤ 2 * C.D := by unfold CPar.codeN; split_ifs <;> omega
      exact ⟨R.cb (by comega) (by comega), R.cA (by omega)⟩
    · intro e he
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 he
      simp [size]
  · exact R.wS_allIn (fun y hy => ⟨by comega, by comega⟩) (by norm_num) (by omega)
  · exact R.wS_allIn (fun y hy => ⟨by comega, by comega⟩) (by norm_num) (by omega)

/-- **The words before the angle blocks are in range.** -/
theorem pre_allIn {u : ℕ} (hu : u < C.nPre) : (C.preE pq pρ pκ pW pB o u).AllIn C.W G := by
  unfold preE
  by_cases c1 : u < C.nA
  · rw [ite_eq_left c1]; exact R.aE_allIn c1
  rw [ite_eq_right c1]
  by_cases c2 : u < C.oCs
  · rw [ite_eq_left c2]; exact R.dsE_allIn (by comega)
  rw [ite_eq_right c2]
  by_cases c3 : u < C.oZ
  · rw [ite_eq_left c3]; exact R.csE_allIn (by comega)
  rw [ite_eq_right c3]
  by_cases c4 : u < C.oX
  · rw [ite_eq_left c4]; exact R.zE_allIn (by comega)
  rw [ite_eq_right c4]
  by_cases c5 : u < C.oU
  · rw [ite_eq_left c5]; exact R.xE_allIn (by comega)
  rw [ite_eq_right c5]
  by_cases c6 : u < C.oG
  · rw [ite_eq_left c6]; exact R.uE_allIn (by comega)
  rw [ite_eq_right c6]
  by_cases c7 : u < C.oM
  · rw [ite_eq_left c7]; exact R.gE_allIn (by comega)
  rw [ite_eq_right c7]
  by_cases c8 : u < C.oP
  · rw [ite_eq_left c8]; exact R.mE_allIn (by comega)
  rw [ite_eq_right c8]
  by_cases c9 : u < C.oF
  · rw [ite_eq_left c9]; exact R.pE_allIn (by comega)
  rw [ite_eq_right c9]
  by_cases c10 : u < C.oE
  · rw [ite_eq_left c10]; exact R.fE_allIn (by comega)
  rw [ite_eq_right c10]
  by_cases c11 : u < C.oE2
  · rw [ite_eq_left c11]; exact R.eE_allIn (by comega)
  rw [ite_eq_right c11]
  by_cases c12 : u < C.oS
  · rw [ite_eq_left c12]; exact R.e2E_allIn (by comega)
  rw [ite_eq_right c12]
  exact R.sE_allIn (by comega)

/-! #### The record words, the parities and the whole block -/

theorem rec1_bd : (G (C.oR o)).natAbs ≤ 2 ^ V := by
  have h := S.rec1_val
  have hrec := R.hrec
  have hph : S.ph1 < 2 ^ C.bB := by
    show C.flN ρ S.k1 * angleIdx C.prec C.bB _ < _
    have h1 : C.flN ρ S.k1 ≤ 1 := by unfold flN; split_ifs <;> omega
    have h2 : angleIdx C.prec C.bB (zOfB C.bR G (C.sP o 4) (C.sP o 5)) < 2 ^ C.bB := by
      unfold angleIdx; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    nlinarith
  have hl : C.FN ρ S.gW S.k1 ≤ C.Q := S.FN_le (k1N_le (C := C) ρ S.gW (C.tN qr))
  have hd : C.FRN ρ S.gW S.k1 - C.FN ρ S.gW S.k1 ≤ C.Q := (Nat.sub_le _ _).trans (FRN_le S.hS)
  rw [h, Int.natAbs_natCast]
  unfold TermS.recIdx
  have h6 : C.FRN ρ S.gW S.k1 - C.FN ρ S.gW S.k1 + (C.Q + 1) * C.FN ρ S.gW S.k1 + 1 ≤
      (C.Q + 1) * (C.Q + 1) := by nlinarith
  have h7 := Nat.mul_le_mul_left (2 ^ C.bB) h6
  have h3 : 2 ^ C.K₂ ≤ 2 ^ V := R.pwV (by have := R.hVs; omega)
  have h8 : 2 ^ C.bB * (C.FRN ρ S.gW S.k1 - C.FN ρ S.gW S.k1 + (C.Q + 1) * C.FN ρ S.gW S.k1 + 1) =
      2 ^ C.bB * (C.FRN ρ S.gW S.k1 - C.FN ρ S.gW S.k1 + (C.Q + 1) * C.FN ρ S.gW S.k1) +
        2 ^ C.bB := by ring
  have h9 : 2 ^ C.bB * ((C.Q + 1) * (C.Q + 1)) = (C.Q + 1) * (C.Q + 1) * 2 ^ C.bB := by ring
  omega

theorem rec2_bd : (G (C.oR o + 1)).natAbs ≤ 2 ^ V := by
  have h := S.rec2_val
  have hrec := R.hrec
  have hph : S.ph2 < 2 ^ C.bB := by
    show C.flN ρ S.k2 * angleIdx C.prec C.bB _ < _
    have h1 : C.flN ρ S.k2 ≤ 1 := by unfold flN; split_ifs <;> omega
    have h2 : angleIdx C.prec C.bB (zOfB C.bR G (C.sP o 10) (C.sP o 11)) < 2 ^ C.bB := by
      unfold angleIdx; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    nlinarith
  have hl : C.FN ρ S.gW S.k2 ≤ C.Q := S.FN_le (x2N_le (C := C) qr)
  have hd : C.FRN ρ S.gW S.k2 - C.FN ρ S.gW S.k2 ≤ C.Q := (Nat.sub_le _ _).trans (FRN_le S.hS)
  rw [h, Int.natAbs_natCast]
  unfold TermS.recIdx
  have h6 : C.FRN ρ S.gW S.k2 - C.FN ρ S.gW S.k2 + (C.Q + 1) * C.FN ρ S.gW S.k2 + 1 ≤
      (C.Q + 1) * (C.Q + 1) := by nlinarith
  have h7 := Nat.mul_le_mul_left (2 ^ C.bB) h6
  have h3 : 2 ^ C.K₂ ≤ 2 ^ V := R.pwV (by have := R.hVs; omega)
  have h8 : 2 ^ C.bB * (C.FRN ρ S.gW S.k2 - C.FN ρ S.gW S.k2 + (C.Q + 1) * C.FN ρ S.gW S.k2 + 1) =
      2 ^ C.bB * (C.FRN ρ S.gW S.k2 - C.FN ρ S.gW S.k2 + (C.Q + 1) * C.FN ρ S.gW S.k2) +
        2 ^ C.bB := by ring
  have h9 : 2 ^ C.bB * ((C.Q + 1) * (C.Q + 1)) = (C.Q + 1) * (C.Q + 1) * 2 ^ C.bB := by ring
  omega

theorem rE_allIn {u : ℕ} (hu : u < 2) : (C.rE o u).AllIn C.W G := by
  have _ := hu  -- not needed by this proof; kept in the statement
  obtain ⟨-, -, -, hDA, -, -, -, -⟩ := R.facts
  have hVs := R.hVs
  have hB : (cst ((2 ^ C.bB : ℕ) : ℤ)).CBd (fun u => (G u).natAbs) V :=
    cn le_rfl (R.pwV (by omega))
  have hQ1 : (cst ((C.Q + 1 : ℕ) : ℤ)).CBd (fun u => (G u).natAbs) V := R.cA (by omega)
  have hi1 : (G (C.pIdx (C.oA1 o))).natAbs ≤ 2 ^ V := by
    rw [show C.pIdx (C.oA1 o) = C.oA1 o + 7 + 3 * AngC.nS C.bB from rfl, S.angIn1.idx,
      Int.natAbs_natCast]
    exact (Nat.mod_lt _ (Nat.two_pow_pos _)).le.trans (R.pwV (by omega))
  have hi2 : (G (C.pIdx (C.oA2 o))).natAbs ≤ 2 ^ V := by
    rw [show C.pIdx (C.oA2 o) = C.oA2 o + 7 + 3 * AngC.nS C.bB from rfl, S.angIn2.idx,
      Int.natAbs_natCast]
    exact (Nat.mod_lt _ (Nat.two_pow_pos _)).le.trans (R.pwV (by omega))
  refine R.crude ?_ ((C.size_rE o u).trans (by norm_num))
  unfold rE recE
  split_ifs with h0
  · exact ⟨⟨R.cb (by comega) (by comega), cv hi1 le_rfl⟩, hB, R.cb (by comega) (by comega), hQ1,
      R.cb (by comega) (by comega)⟩
  · exact ⟨⟨R.cb (by comega) (by comega), cv hi2 le_rfl⟩, hB, R.cb (by comega) (by comega), hQ1,
      R.cb (by comega) (by comega)⟩

omit R in
/-- The static bound of a masked bit sum. -/
theorem bitDot_MO' {W pv p K Vb : ℕ} (hV : 1 ≤ Vb) (hv : (G pv).natAbs ≤ 2 ^ Vb)
    (hm : ∀ m < K, (G (p + m)).natAbs ≤ 2 ^ Vb) (hW1 : Vb * 7 < W - 1)
    (hW2 : K * 2 ^ (Vb * 7) < 2 ^ (W - 1)) :
    MO (fun v => (G v).natAbs) W (TmC.TPar.bitDot pv p K) (K * 2 ^ (Vb * 7)) := by
  have h2 : (2 : ℤ).natAbs ≤ 2 ^ Vb := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hV
    simpa using this
  have := FqC.MO_sumE (B := fun v => (G v).natAbs) (W := W) (c := 6) (V := Vb)
    (l := (List.range K).map fun m => mul (TmC.TPar.bitE pv m) (var (p + m))) hV
    (fun e he => by
      obtain ⟨m, hm', rfl⟩ := List.mem_map.1 he
      have := List.mem_range.1 hm'
      exact (⟨⟨hv, h2, hv⟩, hm m this⟩ :
        (mul (TmC.TPar.bitE pv m) (var (p + m))).CBd (fun v => (G v).natAbs) Vb))
    (fun e he => by
      obtain ⟨m, _, rfl⟩ := List.mem_map.1 he
      show (mul (TmC.TPar.bitE pv m) (var (p + m))).size ≤ 6
      simp [TmC.TPar.bitE, WExp.size])
    (by simpa using hW1) (by simpa using hW2)
  simpa [TmC.TPar.bitDot] using this

/-- The static bound of the parity words. -/
theorem tE_MO {u : ℕ} (hu : u < 2) :
    MO (fun v => (G v).natAbs) C.W (C.tE o u) (2 ^ (V * 8)) := by
  have _ := hu  -- not needed by this proof; kept in the statement
  have hV := R.V1
  have hVs := R.hVs
  have hK := R.hK
  have hW1 : V * 7 < C.W - 1 := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) R.hW
  have hlt : ∀ y : ℕ, y ≤ (C.K₁ + C.K₂ + C.Kh + C.bF) * 2 ^ (V * 7) → y < 2 ^ (C.W - 1) := by
    intro y hy
    refine lt_of_le_of_lt hy (lt_of_le_of_lt ?_ (R.pw2 (c := 8) (by norm_num)))
    calc (C.K₁ + C.K₂ + C.Kh + C.bF) * 2 ^ (V * 7) ≤ 2 ^ V * 2 ^ (V * 7) :=
          Nat.mul_le_mul_right _ hK
      _ = 2 ^ (V * 8) := by rw [← pow_add]; ring_nf
  have hK8 : (C.K₁ + C.K₂ + C.Kh + C.bF) * 2 ^ (V * 7) ≤ 2 ^ (V * 8) := by
    calc (C.K₁ + C.K₂ + C.Kh + C.bF) * 2 ^ (V * 7) ≤ 2 ^ V * 2 ^ (V * 7) :=
          Nat.mul_le_mul_right _ hK
      _ = 2 ^ (V * 8) := by rw [← pow_add]; ring_nf
  have hmk : ∀ p K, p + K ≤ C.K₁ + C.K₂ + C.Kh + C.bF → ∀ m < K, (G (p + m)).natAbs ≤ 2 ^ V :=
    fun p K h m hm => (R.hmask (p + m) (by omega)).trans Nat.one_le_two_pow
  have bm : ∀ {pv p K : ℕ}, (G pv).natAbs ≤ 2 ^ V → p + K ≤ C.K₁ + C.K₂ + C.Kh + C.bF →
      MO (fun v => (G v).natAbs) C.W (TmC.TPar.bitDot pv p K) (K * 2 ^ (V * 7)) :=
    fun hv hp => bitDot_MO' hV hv (hmk _ _ hp) hW1 (hlt _ (Nat.mul_le_mul_right _ (by omega)))
  have hq : C.qQ ≤ 2 ^ V := (Nat.lt_two_pow_self (n := C.qQ)).le.trans (R.pwV (by omega))
  have hbt : 2 ^ C.bF ≤ 2 ^ V := R.pwV (by omega)
  have hh1 : (G (GtC.pH C.qQ (C.oG1 o))).natAbs ≤ 2 ^ V := by
    rw [S.gIn1.h_val, Int.natAbs_natCast]; exact S.gIn1.flagH_le'.trans hq
  have hh2 : (G (GtC.pH C.qQ (C.oG2 o))).natAbs ≤ 2 ^ V := by
    rw [S.gIn2.h_val, Int.natAbs_natCast]; exact S.gIn2.flagH_le'.trans hq
  have hf1 : (G (GtC.pR C.qQ C.bF (C.oG1 o))).natAbs ≤ 2 ^ V := by
    rw [S.gIn1.fr_val, Int.natAbs_natCast]; exact (flagRes_lt _ _).le.trans hbt
  have hf2 : (G (GtC.pR C.qQ C.bF (C.oG2 o))).natAbs ≤ 2 ^ V := by
    rw [S.gIn2.fr_val, Int.natAbs_natCast]; exact (flagRes_lt _ _).le.trans hbt
  have hs0 : (G (C.sP o 0)).natAbs ≤ 2 ^ V := by
    have := R.pre_bd (u := C.oS + 0) (by comega)
    rwa [← Nat.add_assoc] at this
  unfold tE
  split_ifs with h0
  · have m1 := bm (pv := C.sP o 0) (p := 0) (K := C.K₁) hs0 (by omega)
    have m2 := bm (pv := C.oR o) (p := C.K₁) (K := C.K₂) R.rec1_bd (by omega)
    have m3 := bm (pv := GtC.pH C.qQ (C.oG1 o)) (p := C.K₁ + C.K₂) (K := C.Kh) hh1 (by omega)
    have m4 := bm (pv := GtC.pR C.qQ C.bF (C.oG1 o)) (p := C.K₁ + C.K₂ + C.Kh) (K := C.bF) hf1
      (by omega)
    refine (MO.add' (MO.add' (MO.add' m1 m2 (hlt _ (by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)))) m3
      (hlt _ (by rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)))) m4
      (hlt _ (by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]))).mono ?_
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact hK8
  · have m2 := bm (pv := C.oR o + 1) (p := C.K₁) (K := C.K₂) R.rec2_bd (by omega)
    have m3 := bm (pv := GtC.pH C.qQ (C.oG2 o)) (p := C.K₁ + C.K₂) (K := C.Kh) hh2 (by omega)
    have m4 := bm (pv := GtC.pR C.qQ C.bF (C.oG2 o)) (p := C.K₁ + C.K₂ + C.Kh) (K := C.bF) hf2
      (by omega)
    refine (MO.add' (MO.add' m2 m3 (hlt _ (by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)))) m4
      (hlt _ (by rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)))).mono ?_
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) hK8

theorem tE_allIn {u : ℕ} (hu : u < 2) : (C.tE o u).AllIn C.W G := allIn_of_MO (R.tE_MO hu)

/-- **The parity words** are at most `2^{8V}` in absolute value. -/
theorem tE_bd {u : ℕ} (hu : u < 2) : (G (C.oT o + u)).natAbs ≤ 2 ^ (V * 8) := by
  have h : G (C.oT o + u) = (C.tE o u).eval G := S.fixT.ofFn ⟨u, hu⟩
  have hm := (R.tE_MO hu).2
  have ha := abs_eval_le' (B := fun v => (G v).natAbs) (v := G)
    (fun w => by rw [Int.abs_eq_natAbs]) (C.tE o u)
  rw [← h, Int.abs_eq_natAbs] at ha
  have : (G (C.oT o + u)).natAbs ≤ (C.tE o u).mag (fun v => (G v).natAbs) := by exact_mod_cast ha
  omega

/-- **Every word of the column-word block is in range.** -/
theorem Col_allIn : ∀ ex ∈ C.Col pq pρ pκ pW pB o, ex.AllIn C.W G := by
  intro ex he
  simp only [CPar.Col, List.mem_append] at he
  rcases he with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h1
    exact R.pre_allIn u.2
  · exact AngC.AIn.allIn C.W C.prec C.bB S.angIn1 R.hWa ex h2
  · exact AngC.AIn.allIn C.W C.prec C.bB S.angIn2 R.hWa ex h3
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h4
    exact R.rE_allIn u.2
  · exact S.gIn1.allIn ex h5
  · exact S.gIn2.allIn ex h6
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h7
    exact R.tE_allIn u.2

end CRg

end CIn2

end CPar

end ClC

end LinearQuerySynthesis
