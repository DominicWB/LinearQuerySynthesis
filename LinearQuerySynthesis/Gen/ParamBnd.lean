/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.EnvBnd
import LinearQuerySynthesis.Gen.LenBound

/-!
# Counted generation: the bounds of the parameters for `n` qubits and precision `p`

With `T = Tb n p`, `L = T⁵` and `Λ = 2^L`, every parameter of every block of the oracle program is at most
`Λ^200 = 2^{200 T⁵}` (**`bnds`**, the hypothesis `AsmT.Bnds` of the cost lemmas), when the entries of the supplied
matrix have numerators at most `Λ`.

* the word sizes, bit counts and exponents are at most `T⁵` (`wJ4 ≤ 141 T⁴`, the rest `O(T³)`);
* the dimensions are at most `N = 2^n ≤ Λ`, the counts of the decoder at most `2^{A_w}`;
* the positions are at most the output position plus `O(N³ T)` (`outPos4_le`), so at most `Λ`.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC SelC Prm

namespace AsmT

section Atoms

variable (n p : ℕ)

theorem sched_le (d : ℕ) : scheduleNext d ≤ d := by unfold scheduleNext; split_ifs <;> omega

theorem iter_sched_le : ∀ (t d : ℕ), scheduleNext^[t] d ≤ d
  | 0, _ => le_rfl
  | t + 1, d => by
    rw [Function.iterate_succ_apply']
    exact le_trans (sched_le _) (iter_sched_le t d)

/-- Every number of retained rows is at most `N`. -/
theorem s_le_top (i : ℕ) : s n i ≤ 2 ^ n :=
  le_trans (Nat.div_le_self _ _) (iter_sched_le _ _)

theorem tLev_le' {i : ℕ} (hi : i ≤ J n) : tLev n p i ≤ 6 * Tb n p := by
  obtain ⟨-, hJ, -, -, -, hD, -⟩ := Tb_facts n p
  unfold tLev; omega

/-- The words of the block of transition `i ≤ J` (crude, without `i < J`): at most `14392 N³ T`. -/
theorem o2_le' (W E1 : ℕ) {i : ℕ} (hi : i ≤ J n) : (trF n p W E1 i).o2 ≤ 14392 * ((2 ^ n) ^ 3 * Tb n p) := by
  obtain ⟨hn, hJ, hL, hKM, -, -, -, -, hT2⟩ := Tb_facts n p
  set N := 2 ^ (n + 1) with hNd
  set T := Tb n p with hTd
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hT : 1 ≤ T := by omega
  have hN2 : N = 2 * 2 ^ n := by rw [hNd, pow_succ]; ring
  set F := trF n p W E1 i with hF
  have hk0 : dimL n i ≤ 2 ^ n := dimL_le_top n hi
  have hs0 : s n (i + 1) ≤ 2 ^ n := s_le_top n (i + 1)
  have hk : F.k2 ≤ N := by show dimL n i ≤ N; omega
  have hs : F.s ≤ N := by show s n (i + 1) ≤ N; omega
  have hd : F.d ≤ N := by show dimL n i + 0 + s n (i + 1) ≤ N; omega
  have hL' : F.L ≤ T := by show L n p ≤ T; omega
  have hnI : F.nI ≤ 14 * T := by
    show 2 * (tLev n p i + 4) ≤ 14 * T
    have := tLev_le' n p hi; omega
  have hnIn : F.P1.nIn ≤ 2 * N ^ 2 := by
    show 2 * (F.d * F.s) ≤ 2 * N ^ 2
    calc 2 * (F.d * F.s) ≤ 2 * (N * N) := by gcongr
      _ = 2 * N ^ 2 := by ring
  have htot : F.P1.total ≤ 1728 * (N ^ 3 * T) := by
    have h := F.P1.total_le
    have hK : F.P1.K + 1 ≤ 2 * T := by
      show selDbl F.d + 1 ≤ 2 * T
      have h1 := Exec.selDbl_le F.d
      have h2 : Nat.clog 2 F.d ≤ n + 1 := Nat.clog_le_of_le_pow hd
      have := n20 n p
      omega
    have hns : F.P1.n + F.P1.s + 1 ≤ 3 * N := by show F.d + F.s + 1 ≤ 3 * N; omega
    calc F.P1.total ≤ 32 * ((F.P1.K + 1) * (F.P1.n + F.P1.s + 1) ^ 3) := h
      _ ≤ 32 * ((2 * T) * (3 * N) ^ 3) := by gcongr
      _ = 1728 * (N ^ 3 * T) := by ring
  have h := o2F_le F hN hT hk rfl hs hnI hKM hL' hnIn htot
  calc F.o2 ≤ 1799 * (N ^ 3 * T) := h
    _ = 14392 * ((2 ^ n) ^ 3 * T) := by rw [hN2]; ring

/-- A polynomial `c N^a T^b`, `a, b ≤ 4`, `c ≤ 2^20`, is at most `Λ = 2^{T⁵}`. -/
theorem poly_le_Λ {c a b : ℕ} (hc : c ≤ 2 ^ 20) (ha : a ≤ 4) (hb : b ≤ 4) :
    c * ((2 ^ n) ^ a * Tb n p ^ b) ≤ 2 ^ (Tb n p ^ 5) := by
  obtain ⟨hn, -, -, -, -, -, -, -, hT2⟩ := Tb_facts n p
  set T := Tb n p with hTd
  have h1 : (2 ^ n) ^ a ≤ 2 ^ (4 * T) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h2 : T ^ b ≤ 2 ^ (4 * T) := le_trans (Nat.pow_le_pow_right (by omega) hb) (pow_le_two_pow T 4)
  have h4 : 9 ≤ T ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hT2 4)
  have h3 : 20 + 4 * T + 4 * T ≤ T ^ 5 := by
    calc 20 + 4 * T + 4 * T ≤ 9 * T := by omega
      _ ≤ T ^ 4 * T := Nat.mul_le_mul_right _ h4
      _ = T ^ 5 := by ring
  calc c * ((2 ^ n) ^ a * T ^ b) ≤ 2 ^ 20 * (2 ^ (4 * T) * 2 ^ (4 * T)) := by gcongr
    _ = 2 ^ (20 + 4 * T + 4 * T) := by rw [← pow_add, ← pow_add, Nat.add_assoc]
    _ ≤ 2 ^ (T ^ 5) := Nat.pow_le_pow_right (by norm_num) h3

end Atoms

/-! ### Positions -/

section Pos

variable (n p : ℕ) (W E1 : ℕ)

theorem outPos4_exp : outPos4 n p W E1 = widthX n p + nDec n p + bLen n p W E1 (J n) + nOut n p +
    (tP n p W).nTerm + 1 + oLv n p (J n) + 1 + oCl n p (J n) := by
  show widthX n p + (nDec n p + bLen n p W E1 (J n) + nOut n p) + (tP n p W).nTerm + 1 + oLv n p (J n) + 1 +
    oCl n p (J n) = _
  omega

theorem dL_le {c k : ℕ} (hc : c < J n) (hk : k < LW n p) : dL n p c k ≤ outPos4 n p W E1 := by
  rw [outPos4_exp]
  show widthX n p + 7 + (c * LW n p + k) ≤ widthX n p + (7 + J n * LW n p) + _ + _ + _ + 1 + _ + 1 + _
  have := Nat.mul_le_mul_right (LW n p) (show c + 1 ≤ J n by omega)
  rw [Nat.succ_mul] at this
  omega

theorem dec_le {k : ℕ} (hk : k ≤ 7) : widthX n p + k ≤ outPos4 n p W E1 := by
  rw [outPos4_exp]; show _ ≤ widthX n p + (7 + J n * LW n p) + _ + _ + _ + 1 + _ + 1 + _; omega

theorem oOf_le : oOf n p W E1 + nOut n p ≤ oT2 n p W E1 := by
  show widthX n p + nDec n p + bLen n p W E1 (J n) + nOut n p ≤ widthX n p + (nDec n p + bLen n p W E1 (J n) + nOut n p)
  omega

theorem oT2_le : oT2 n p W E1 + (tP n p W).nTerm ≤ outPos4 n p W E1 := by
  rw [outPos4_exp]; show widthX n p + (nDec n p + bLen n p W E1 (J n) + nOut n p) + _ ≤ _; omega

theorem outPos2_le : outPos2 n p W E1 + 1 ≤ outPos4 n p W E1 := by
  rw [outPos4_exp]; show widthX n p + (nDec n p + bLen n p W E1 (J n) + nOut n p) + _ + 1 ≤ _; omega

theorem outPos3_le : outPos3 n p W E1 + 1 ≤ outPos4 n p W E1 := by
  rw [outPos4_exp]
  show widthX n p + (nDec n p + bLen n p W E1 (J n) + nOut n p) + (tP n p W).nTerm + 1 + oLv n p (J n) + 1 ≤ _
  omega

theorem lv_le {i : ℕ} (hi : i < J n) : oR3 n p W E1 + oLv n p i + nLv n p i ≤ outPos3 n p W E1 := by
  have := oLv_mono n p (show i + 1 ≤ J n by omega)
  simp only [oLv] at this
  show _ ≤ oR3 n p W E1 + oLv n p (J n)
  omega

theorem cl_le {c : ℕ} (hc : c < J n) : oR4 n p W E1 + oCl n p c + nCB n p c ≤ outPos4 n p W E1 := by
  have := oCl_mono n p (show c + 1 ≤ J n by omega)
  simp only [oCl] at this
  show _ ≤ oR4 n p W E1 + oCl n p (J n)
  omega

theorem bpos_le {i : ℕ} (hi : i < J n) : bposF n p W E1 i + (trF n p W E1 i).o2 ≤ oOf n p W E1 := by
  have := (bAt_bounds n p W E1 (J n) (bStart n p) i hi).2
  exact this

theorem bpos_le' (i : ℕ) : bposF n p W E1 i ≤ oOf n p W E1 := by
  rcases Nat.lt_or_ge i (J n) with hi | hi
  · have := bpos_le n p W E1 hi; omega
  · -- beyond the last block the position is the start
    have key : ∀ (c b : ℕ), c ≤ i → bAt n p W E1 c b i ≤ b + bLen n p W E1 c := by
      intro c
      induction c with
      | zero => intro b _; simp [bAt]
      | succ c ih =>
        intro b hc
        rw [bAt_ne n p W E1 c b (by omega)]
        have := ih (b + (trF n p W E1 c).o2) (by omega)
        simp only [bLen, Finset.sum_range_succ] at this ⊢
        omega
    exact key (J n) (bStart n p) hi

/-- The first position of the level block of transition `i` and its offsets. -/
theorem qP_oFin (W i : ℕ) : (qP n p W i).oFin + s n (i + 1) + 1 = (qP n p 0 i).nQ := rfl

theorem rP_oP (W i o : ℕ) : (rP n p W i).oP o + 2 = o + (rP n p 0 i).nRow := by
  show o + (rP n p W i).nPre + GtC.nG (qQ n p) (bF n p) + GtC.nG (qQ n p) (bF n p) + 2 =
    o + ((rP n p 0 i).nPre + 2 * GtC.nG (qQ n p) (bF n p) + 2)
  have : (rP n p W i).nPre = (rP n p 0 i).nPre := rfl
  omega

theorem cP_oT (W c o : ℕ) : (cP n p W c).oT o + 2 = o + (cP n p 0 c).nCol := by
  show o + (cP n p W c).nPre + 2 * AngC.nA (bB n p) + 2 + GtC.nG (qQ n p) (bF n p) + GtC.nG (qQ n p) (bF n p) + 2 =
    o + ((cP n p 0 c).nPre + 2 * AngC.nA (bB n p) + 2 + 2 * GtC.nG (qQ n p) (bF n p) + 2)
  have : (cP n p W c).nPre = (cP n p 0 c).nPre := rfl
  omega

theorem tP_oT (W o : ℕ) : (tP n p W).oT o + 3 = o + (tP n p W).nTerm := by
  show o + (tP n p W).nPre + 2 * AngC.nA (bB n p) + 2 + 2 * GtC.nG (qQ n p) (bF n p) + 3 =
    o + ((tP n p W).nPre + 2 * AngC.nA (bB n p) + 2 + 2 * GtC.nG (qQ n p) (bF n p) + 3)
  omega

theorem fpar_oM (F : FPar) : F.oM + F.d * F.d ≤ F.o2 := by
  simp only [FPar.o2, FPar.oF, FPar.oH, FPar.oN, FPar.oP]
  omega

theorem fpar_oP (F : FPar) : F.oP ≤ F.o2 := by
  simp only [FPar.o2, FPar.oF, FPar.oH, FPar.oN]
  omega

theorem fpar_oF (F : FPar) : F.oF ≤ F.o2 := by
  simp only [FPar.o2]
  omega

end Pos

/-! ### The supplied matrix -/

section Top

variable (n p : ℕ)

/-- The numerators of the supplied matrix bound the array `topV`. -/
theorem topV_le (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) {X : ℕ}
    (hB : ∀ i j, (Uin i j).re.natAbs ≤ X ∧ (Uin i j).im.natAbs ≤ X) (u : ℕ) : (topV n p Uin u).natAbs ≤ X := by
  unfold topV
  split_ifs with h
  · have hE : (2 : ℚ) ^ inExp n p ≠ 0 := by positivity
    simp only [toTopQ, Matrix.submatrix_apply, inQC, DyC.toQC, numQ]
    rcases Nat.mod_two_eq_zero_or_one u with hq | hq
    · simp only [hq, FbC.part, ite_true, div_mul_cancel₀ _ hE, Int.floor_intCast]
      exact (hB _ _).1
    · simp only [hq, FbC.part, one_ne_zero, ite_false, div_mul_cancel₀ _ hE, Int.floor_intCast]
      exact (hB _ _).2
  · simp

/-- The numerators of an input close to a unitary are at most `2^{E+1}`. -/
theorem Uin_le (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤ (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (i j : Fin (2 ^ n)) :
    (Uin i j).re.natAbs ≤ 2 ^ (inExp n p + 1) ∧ (Uin i j).im.natAbs ≤ 2 ^ (inExp n p + 1) := by
  have hUij : ‖(U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤ 1 := entry_norm_bound_of_unitary U.2 i j
  have h1 : ‖(Uin i j).toC‖ ≤ 2 := by
    have h2 : (1 / 2 : ℝ) ^ (800 * (n + p + 1)) ≤ 1 :=
      pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    calc ‖(Uin i j).toC‖ ≤ ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ +
          ‖(U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + 1 := add_le_add ((hU i j).trans h2) hUij
      _ = 2 := by norm_num
  have hE : (0 : ℝ) < 2 ^ inExp n p := by positivity
  have key : ∀ z : ℤ, |(z : ℝ) / 2 ^ inExp n p| ≤ 2 → z.natAbs ≤ 2 ^ (inExp n p + 1) := by
    intro z hz
    rw [abs_div, abs_of_pos hE, div_le_iff₀ hE] at hz
    have : ((z.natAbs : ℕ) : ℝ) ≤ ((2 ^ (inExp n p + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; rw [pow_succ]; linarith
    exact_mod_cast this
  refine ⟨key _ ?_, key _ ?_⟩
  · rw [← DyC.toC_re]; exact (Complex.abs_re_le_norm _).trans h1
  · rw [← DyC.toC_im]; exact (Complex.abs_im_le_norm _).trans h1

end Top

/-! ### The decoder and the output block -/

section DecOut

variable (n p : ℕ)

set_option maxHeartbeats 4000000 in
theorem decEnvB (W : ℕ) {Λ ℓ K : ℕ} (hΛ : Λ = 2 ^ ℓ) (hΛ2 : 2 ≤ Λ) (hL : 2000 ≤ ℓ) (hn : n ≤ ℓ)
    (hX : widthX n p ≤ ℓ) (hAw : Aw n p ≤ ℓ) (hK1 : K₁ n p ≤ ℓ) (hK2 : K₂ n p ≤ ℓ) (hKh : Kh n p ≤ ℓ)
    (hbF : bF n p ≤ ℓ) (hJ : J n ≤ ℓ) (hcRT : cRTop n p ≤ 2 ^ Aw n p) (hLL : L n p ≤ ℓ) (hKM : KM n p ≤ ℓ)
    (hKL : KM n p * (L n p + 1) ≤ ℓ) (hW : W ≤ ℓ) (hK : 200 ≤ K) : EnvB (DecT.env n p W) (Λ ^ K) := by
  refine ⟨⟨fun i => getD_le_of ?_ i, fun t i => ?_⟩, fun _ => by simp [DecT.env], fun _ i => ?_⟩
  · simp only [DecT.prms, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    repeat' refine And.intro ?_ ?_
    all_goals lbK
  · rw [DecT.tn_eq]
    refine getD_le_of (fun x hx => ?_) i
    rcases t with _ | _ | _ | _ | t <;> simp only [DecT.tabs, List.mem_map, List.mem_range] at hx
    · obtain ⟨c, -, rfl⟩ := hx; exact le_trans (mg_le _ _) (by lbK)
    · obtain ⟨c, hc, rfl⟩ := hx
      have := cE_le_Aw n p hc
      lbK
    · obtain ⟨c, -, rfl⟩ := hx; exact le_trans (mg_le _ _) (by lbK)
    · obtain ⟨c, -, rfl⟩ := hx; exact le_trans (mg_le _ _) (by lbK)
    · simp at hx
  · rw [DecT.tz_eq]
    exact getDZ_le (powL_natAbs (m := Aw n p) (by lbK)) i

set_option maxHeartbeats 4000000 in
theorem outEnvB (W E1 oO : ℕ) (bpos : ℕ → ℕ) {Λ ℓ K : ℕ} (hΛ : Λ = 2 ^ ℓ) (hΛ2 : 2 ≤ Λ) (hL : 2000 ≤ ℓ)
    (hX : widthX n p ≤ ℓ) (hK1 : K₁ n p ≤ ℓ) (hoO : oO ≤ Λ) (hW : W ≤ ℓ) (hLL : L n p ≤ ℓ)
    (hJn : J n ≤ ℓ) (hd : ∀ c ≤ J n, dimL n c ≤ Λ) (hs : ∀ c, s n c ≤ Λ) (hb : ∀ c < J n, bpos c ≤ Λ)
    (hsd : ∀ c < J n, selDbl (trF n p W E1 c).d ≤ ℓ) (hK : 200 ≤ K) :
    EnvB (OutT.env n p W E1 oO bpos) (Λ ^ K) := by
  refine ⟨⟨fun i => getD_le_of ?_ i, fun t i => ?_⟩, fun _ => by simp [OutT.env], fun _ _ => by simp [OutT.env]⟩
  · simp only [OutT.prms, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    repeat' refine And.intro ?_ ?_
    all_goals lbK
  · rw [OutT.tn_eq]
    refine getD_le_of (fun x hx => ?_) i
    rcases t with _ | _ | _ | _ | t <;> simp only [OutT.tabs, List.mem_map, List.mem_range] at hx
    · obtain ⟨c, hc, rfl⟩ := hx; exact lbK_le hΛ2 (by omega) (hd _ (by omega))
    · obtain ⟨c, hc, rfl⟩ := hx
      have h1 := hd c hc.le
      have h2 := hs (c + 1)
      have h3 : (trF n p W E1 c).k2 ≤ Λ := h1
      have h4 : (trF n p W E1 c).s ≤ Λ := h2
      have h5 : (trF n p W E1 c).s2 ≤ Λ := Nat.zero_le _
      have h6 : (trF n p W E1 c).L ≤ ℓ := hLL
      lbK
    · obtain ⟨c, hc, rfl⟩ := hx
      have h1 := hd c hc.le
      have h2 := hs (c + 1)
      have h3 : (trF n p W E1 c).k2 ≤ Λ := h1
      have h4 : (trF n p W E1 c).s ≤ Λ := h2
      have h5 : (trF n p W E1 c).s2 ≤ Λ := Nat.zero_le _
      have h7 := hsd c hc
      lbK
    · obtain ⟨c, hc, rfl⟩ := hx; exact lbK_le hΛ2 (by omega) (hb c hc)
    · simp at hx

end DecOut

/-! ### The bounds of the parameters -/

section Main

variable (n p : ℕ)

set_option maxHeartbeats 16000000 in
/-- **Every parameter of the oracle program is at most `Λ^200`**, `Λ = 2^{T⁵}`, `T = Tb n p`, when the numerators of
the supplied matrix are at most `Λ`: the hypothesis `Bnds` of the cost lemmas of the counted generator. -/
theorem bnds (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (htop : ∀ u, (topV n p Uin u).natAbs ≤ 2 ^ (Tb n p ^ 5)) :
    Bnds n p (wJ4 n p) (eJ4 n p) Uin ((2 ^ (Tb n p ^ 5)) ^ 200) (2 ^ n) := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Tb n p ^ 5 := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 2 ^ ℓ := ⟨_, rfl⟩
  have hΛ' : 2 ^ (Tb n p ^ 5) = Λ := by rw [hΛ, hℓ]
  rw [hΛ'] at htop ⊢
  obtain ⟨hn1, hJ1, hL1, hKM, hK1, hDτ, hPs, hE, hT2⟩ := Tb_facts n p
  obtain ⟨-, -, hD, hlam, -, -, hK2, -, -, hpr, hbB, hbZ, hbR, -, -, -⟩ := params_le n p
  obtain ⟨hd0, hqQ, hbF, hKh⟩ := term_params n p
  obtain ⟨haQ, hcP, haR, -⟩ := row_params n p
  have h20 := n20 n p
  have hWT := wJ4_le n p
  have hXT := widthX_le n p
  have hAwT : Aw n p ≤ Tb n p ^ 3 := le_trans (by
    show addrW (J n) (2 ^ n) (cRTop n p) ≤ width n p; unfold width; omega) (width_le n p)
  set W := wJ4 n p with hWd
  set E1 := eJ4 n p with hE1d
  set T := Tb n p with hTd
  -- the scales
  have hT4 : 2000 * T ^ 4 ≤ ℓ := by rw [hℓ, pow_succ]; rw [mul_comm]; exact Nat.mul_le_mul_left _ hT2
  have hT1 : T ≤ T ^ 4 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hT2' : T ^ 2 ≤ T ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hT3' : T ^ 3 ≤ T ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hTℓ : ∀ x, x ≤ 1000 * T ^ 4 → x ≤ ℓ := fun x hx => by omega
  have hL : 2000 ≤ ℓ := hTℓ _ (by omega)
  have hΛℓ : ℓ < Λ := by rw [hΛ]; exact Nat.lt_two_pow_self
  have hΛ2 : 2 ≤ Λ := by omega
  have hpw : ∀ e ≤ ℓ, 2 ^ e ≤ Λ := fun e he => by rw [hΛ]; exact Nat.pow_le_pow_right (by norm_num) he
  have hℓΛ : ∀ x ≤ ℓ, x ≤ Λ := fun x hx => by omega
  have hK : (1 : ℕ) ≤ 200 := by norm_num
  -- the atoms
  have hWℓ : W ≤ ℓ := hTℓ _ (by omega)
  have hE1ℓ : E1 ≤ ℓ := by have : W = 5 * E1 + 4 := rfl; omega
  have hnℓ : n ≤ ℓ := hTℓ _ (by omega)
  have hLℓ : L n p ≤ ℓ := hTℓ _ (by omega)
  have hKMℓ : KM n p ≤ ℓ := hTℓ _ (by omega)
  have hJℓ : J n ≤ ℓ := hTℓ _ (by omega)
  have hK1ℓ : K₁ n p ≤ ℓ := hTℓ _ (by omega)
  have hK2ℓ : K₂ n p ≤ ℓ := hTℓ _ (by omega)
  have hqℓ : qQ n p ≤ ℓ := hTℓ _ (by omega)
  have hKhℓ : Kh n p ≤ ℓ := hTℓ _ (by omega)
  have hbFℓ : bF n p ≤ ℓ := hTℓ _ (by omega)
  have haQℓ : aQ n p ≤ ℓ := hTℓ _ (by omega)
  have hcPℓ : Nat.clog 2 (P n p) ≤ ℓ := hTℓ _ (by omega)
  have htRℓ : tR n p ≤ ℓ := hTℓ _ (by show 2 * aR n p + 2 ≤ _; omega)
  have hAwℓ : Aw n p ≤ ℓ := hTℓ _ (by omega)
  have hXℓ : widthX n p ≤ ℓ := hTℓ _ (by omega)
  have hbZℓ : bZ n p ≤ ℓ := hTℓ _ (by omega)
  have hbRℓ : bR n p ≤ ℓ := hTℓ _ (by omega)
  have hbBℓ : bB n p ≤ ℓ := hTℓ _ (by omega)
  have hprℓ : prec n p ≤ ℓ := hTℓ _ (by omega)
  have hbZ7 : 7 ≤ bZ n p := by unfold bZ; omega
  have hpr7 : 7 ≤ prec n p := by unfold prec; omega
  have heScℓ : eScr n p ≤ ℓ := hTℓ _ (by show 2 * K₁ n p + K₂ n p + qQ n p ≤ _; omega)
  have hKLℓ : KM n p * (L n p + 1) ≤ ℓ := by
    have : KM n p * (L n p + 1) ≤ T * T := Nat.mul_le_mul hKM (by omega)
    exact hTℓ _ (by nlinarith)
  have heLev : ∀ i ≤ J n, eLev n p i ≤ ℓ := fun i hi => hTℓ _ (by have := eLev_le n p hi; omega)
  -- the values
  have hNΛ : (2 ^ n) ≤ Λ := hpw _ hnℓ
  have hdim : ∀ c ≤ J n, dimL n c ≤ Λ := fun c hc => le_trans (dimL_le_top n hc) hNΛ
  have hsΛ : ∀ c, s n c ≤ Λ := fun c => le_trans (s_le_top n c) hNΛ
  have hPΛ : P n p ≤ Λ := le_trans (Nat.lt_size_self _).le (hpw _ (hTℓ _ (by omega)))
  have hP0 : 0 < P n p := by have := two_le_P n p; omega
  have hBΛ : B n p ≤ Λ := hpw _ (hTℓ _ (by omega))
  have hAwΛ : 2 ^ Aw n p ≤ Λ := hpw _ hAwℓ
  have hcRT : cRTop n p ≤ 2 ^ Aw n p := cRTop_le_Aw n p
  have hlow : ∀ i < J n, cWB n p ≤ Λ ∧ cWc n p ≤ Λ ∧ cMA n p i ≤ Λ := by
    intro i hi
    obtain ⟨-, -, -, h1, h2, h3⟩ := low_facts n p i
    have h4 := cE_le_Aw n p hi
    exact ⟨by omega, by omega, by omega⟩
  have hcR0 : cR n p 0 ≤ Λ := le_trans (cR_le_Aw n p (Nat.zero_le _)) hAwΛ
  have hcTW : Enum.card (TW (dimL n 0) (K₁ n p) (K₂ n p) (Q n p)) ≤ Λ := le_trans (cTW_le n p) hcR0
  have hsel : ∀ i < J n, selDbl (trF n p W E1 i).d ≤ ℓ ∧ selBits (trF n p W E1 i).d ≤ ℓ := by
    intro i hi
    have h1 := Exec.selDbl_le (trF n p W E1 i).d
    have h2 : Nat.clog 2 (trF n p W E1 i).d ≤ n := clog_dim n (i := i + 1) (by omega)
    refine ⟨hTℓ _ (by omega), hTℓ _ ?_⟩
    show 3 * selDbl _ + 6 * Nat.clog 2 _ + 6 ≤ _
    omega
  -- the positions
  have hpos : ∀ x, x ≤ outPos4 n p W E1 + 14392 * ((2 ^ n) ^ 3 * T) + 2 → x ≤ Λ := by
    intro x hx
    have h1 : outPos4 n p W E1 ≤ 4459 * ((2 ^ n) ^ 3 * T ^ 3) := outPos4_le n p W E1
    have h2 : (2 ^ n) ^ 3 * T ≤ (2 ^ n) ^ 3 * T ^ 3 := Nat.mul_le_mul_left _ (by nlinarith)
    have h3 : 1 ≤ (2 ^ n) ^ 3 * T ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h4 : 18853 * ((2 ^ n) ^ 3 * T ^ 3) ≤ Λ := by
      have := poly_le_Λ n p (c := 18853) (a := 3) (b := 3) (by norm_num) (by norm_num) (by norm_num)
      rw [hΛ'] at this; exact this
    omega
  have hP4 : ∀ x, x ≤ outPos4 n p W E1 → x ≤ Λ := fun x hx => hpos x (by omega)
  have hoO : oOf n p W E1 ≤ Λ := hP4 _ (by
    have := oOf_le n p W E1; have := oT2_le n p W E1; omega)
  have hdec : ∀ k ≤ 7, widthX n p + k ≤ Λ := fun k hk => hP4 _ (dec_le n p W E1 hk)
  have hdL : ∀ c < J n, ∀ k < LW n p, dL n p c k ≤ Λ := fun c hc k hk => hP4 _ (dL_le n p W E1 hc hk)
  have hLW : ∀ k ≤ 6, k < LW n p := fun k hk => by show k < L n p + 7; omega
  have hbpos : ∀ c < J n, bposF n p W E1 c ≤ Λ := fun c hc => by
    have := bpos_le n p W E1 hc; omega
  have hΛK : ∀ x ≤ Λ, x ≤ Λ ^ 200 := fun x hx => lbK_le hΛ2 hK hx
  refine
    { dec := decEnvB n p W hΛ hΛ2 hL hnℓ hXℓ hAwℓ hK1ℓ hK2ℓ hKhℓ hbFℓ hJℓ hcRT hLℓ hKMℓ hKLℓ hWℓ (by norm_num)
      wid := hΛK _ (hdec 7 le_rfl)
      lw := hΛK _ (hℓΛ _ (hTℓ _ (by show L n p + 7 ≤ _; omega)))
      top := fun u => hΛK _ (htop u)
      jm := hΛK _ (hℓΛ _ hJℓ)
      fpar := fun i hi => ?_
      pos := fun i hi => ?_
      out := outEnvB n p W E1 (oOf n p W E1) (bposF n p W E1) hΛ hΛ2 hL hXℓ hK1ℓ hoO hWℓ hLℓ hJℓ hdim hsΛ hbpos
        (fun c hc => (hsel c hc).1) (by norm_num)
      dim := fun c hc => dimL_le_top n (by omega)
      term := ?_
      fin2 := ?_
      fq := fun i hi => ?_
      row := fun i hi => ?_
      sel := fun i hi => ?_
      fin3 := ?_
      col := fun c hc => ?_
      selc := fun c hc => ?_
      fin4 := ?_ }
  · -- a transition
    have ht := tLev_le n p hi
    have hc1 : Nat.clog 2 (dimL n i + s n (i + 1)) ≤ n := clog_dim n (i := i + 1) (by omega)
    have hc2 : Nat.clog 2 (s n (i + 1)) ≤ n := Nat.clog_le_of_le_pow (s_le_top n _)
    exact fptBounded (trF n p W E1 i) hΛ hΛ2 hL (hdim i hi.le) (Nat.zero_le _) (hsΛ _) (heLev _ (by omega))
      (hTℓ _ (by show tLev n p i + 5 + Nat.clog 2 (dimL n i + s n (i + 1)) ≤ _; omega))
      (hTℓ _ (by show tLev n p i + 2 * KM n p + 11 + Nat.clog 2 (s n (i + 1)) ≤ _; omega))
      (by show 7 ≤ tLev n p i + 2 * KM n p + 11 + Nat.clog 2 (s n (i + 1)); omega)
      (hTℓ _ (by show 2 * (tLev n p i + 4) ≤ _; omega)) hKMℓ hLℓ hPΛ hP0 hWℓ hE1ℓ (hsel i hi).1 (hsel i hi).2
      (by norm_num)
  · -- the positions of the transition blocks
    have h1 := bpos_le n p W E1 hi
    have h2 : (trF n p W E1 i).nIn0 ≤ 4 * ((2 ^ n) ^ 2 * T) := by
      show 2 * ((trF n p W E1 i).d * (trF n p W E1 i).d) + 1 + L n p ≤ 4 * ((2 ^ n) ^ 2 * T)
      have hd : (trF n p W E1 i).d ≤ (2 ^ n) := dimL_le_top n (c := i + 1) (by omega)
      have a1 : (trF n p W E1 i).d * (trF n p W E1 i).d ≤ (2 ^ n) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hd hd
      have a2 : (2 ^ n) ^ 2 ≤ (2 ^ n) ^ 2 * T := Nat.le_mul_of_pos_right _ (by omega)
      have a3 : T ≤ (2 ^ n) ^ 2 * T := Nat.le_mul_of_pos_left _ (by positivity)
      have a4 : 1 ≤ (2 ^ n) ^ 2 * T := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    have h3 : (2 ^ n) ^ 2 * T ≤ (2 ^ n) ^ 3 * T := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (by norm_num))
    have h4 := oOf_le n p W E1
    have h5 := oT2_le n p W E1
    exact hΛK _ (hpos _ (by show bposF n p W E1 i + _ + _ ≤ _; omega))
  · -- the terminal block
    have hmb : bposF n p W E1 0 + (trF n p W E1 0).oF ≤ Λ := by
      have h1 := bpos_le' n p W E1 0
      have h2 := fpar_oF (trF n p W E1 0)
      have h3 : (trF n p W E1 0).o2 ≤ 14392 * ((2 ^ n) ^ 3 * T) := o2_le' n p W E1 (i := 0) (Nat.zero_le _)
      have h4 := oOf_le n p W E1
      have h5 := oT2_le n p W E1
      exact hpos _ (by omega)
    have hdd : 2 * (dimL n 0 * dimL n 0) ≤ Λ := hℓΛ _ (hTℓ _ (by nlinarith))
    have hoT2 : oT2 n p W E1 ≤ Λ := hP4 _ (by have := oT2_le n p W E1; omega)
    exact termEnvB (tP n p W) (dR n p) (dT1 n p) (dT2 n p) (oT2 n p W E1) (J n) _ _ (topV n p Uin) hΛ hΛ2 hL
      hWℓ hAwℓ (hdim 0 (Nat.zero_le _)) hcR0 hcTW (hTℓ _ (by show 2 * K₁ n p + K₂ n p + qQ n p ≤ _; omega)) hqℓ
      (hTℓ _ (by show qQ n p + K₂ n p + K₁ n p ≤ _; omega)) (heLev 0 (Nat.zero_le _)) hprℓ hpr7 hbBℓ hK1ℓ hK2ℓ
      hKhℓ hbFℓ (hdec 6 (by norm_num)) (hdec 3 (by norm_num)) (hdec 4 (by norm_num)) hoT2 (hℓΛ _ hJℓ) hdd hmb htop
      (by norm_num)
  · -- the final word of `oprog2`
    refine wEnvB (fun x hx => ?_) (fun x hx => by simp at hx)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    have h1 := oOf_le n p W E1
    have h2 := oT2_le n p W E1
    have h3 := tP_oT n p W (oT2 n p W E1)
    rcases hx with rfl | rfl | rfl
    · have h1' : oOf n p W E1 + (5 + J n + K₁ n p) ≤ oT2 n p W E1 := h1
      exact hΛK _ (hP4 _ (by show oOf n p W E1 + 4 + J n + K₁ n p ≤ _; omega))
    · exact hΛK _ (hdec 2 (by norm_num))
    · exact hΛK _ (hP4 _ (by show (tP n p W).oT (oT2 n p W E1) + 2 ≤ _; omega))
  · -- a frequency decoder
    have h1 := lv_le n p W E1 hi
    have h2 := outPos3_le n p W E1
    exact fqEnvB (qP n p W i) _ _ hΛ hΛ2 hL hWℓ (hsΛ _) hLℓ hPΛ hP0 hKMℓ haQℓ hcPℓ (hdL i hi 6 (hLW 6 (by norm_num)))
      (hP4 _ (by omega)) (by norm_num)
  · -- a row-word block
    have h1 := lv_le n p W E1 hi
    have h2 := outPos3_le n p W E1
    have h3 := qP_oFin n p W i
    have h4 : nLv n p i = (qP n p 0 i).nQ + (rP n p 0 i).nRow + 1 := rfl
    obtain ⟨hc1, hc2, hc3⟩ := hlow i hi
    exact rowEnvB (rP n p W i) _ _ _ _ _ hΛ hΛ2 hL hWℓ (hdim i hi.le) (hsΛ _) hLℓ hqℓ hBΛ hK1ℓ hK2ℓ hKhℓ hbFℓ
      hc1 hc2 hc3 htRℓ (hdL i hi 2 (hLW 2 (by norm_num))) (hP4 _ (by omega)) (hP4 _ (by omega)) (hP4 _ (by omega))
      (hP4 _ (by show _ + (qP n p 0 i).nQ ≤ _; omega)) (by norm_num)
  · -- the selection word of a level
    refine wEnvB (fun x hx => ?_) (fun x hx => by simp at hx)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    have h1 := lv_le n p W E1 hi
    have h2 := outPos3_le n p W E1
    have h3 := rP_oP n p W i (oR3 n p W E1 + oLv n p i + oRw n p i)
    have h4 : nLv n p i = (qP n p 0 i).nQ + (rP n p 0 i).nRow + 1 := rfl
    have h5 := outPos2_le n p W E1
    have h6 : oRw n p i = (qP n p 0 i).nQ := rfl
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hΛK _ (hℓΛ _ hWℓ)
    · exact hΛK _ (hdec 3 (by norm_num))
    · exact hΛK _ (hℓΛ _ (by omega))
    · exact hΛK _ (hdec 4 (by norm_num))
    · exact hΛK _ (hP4 _ (by omega))
    · exact hΛK _ (hP4 _ (by omega))
  · -- the final word of `oprog3`
    refine wEnvB (fun x hx => ?_) (fun x hx => ?_)
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact hΛK _ (hP4 _ (by have := outPos2_le n p W E1; omega))
      · exact hΛK _ (hℓΛ _ hJℓ)
    · simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      have h1 := lv_le n p W E1 hi
      have h2 := outPos3_le n p W E1
      have h3 := nLv_pos n p i
      exact hΛK _ (hP4 _ (by show oR3 n p W E1 + oLv n p i + (nLv n p i - 1) ≤ _; omega))
  · -- a column-word block
    have h1 := cl_le n p W E1 hc
    have h2 := bpos_le n p W E1 hc
    have h3 := fpar_oM (trF n p W E1 c)
    have h4 := fpar_oP (trF n p W E1 c)
    have h5 := oOf_le n p W E1
    have h6 := oT2_le n p W E1
    obtain ⟨-, hKMℓ', -⟩ : True ∧ 7 * KM n p + 4 ≤ ℓ ∧ True := ⟨trivial, hTℓ _ (by omega), trivial⟩
    exact colEnvB (cP n p W c) _ _ _ _ _ _ hΛ hΛ2 hL hWℓ (hdim c hc.le) (hsΛ _) hLℓ hKMℓ (heLev _ (by omega)) hbZℓ hbZ7
      hbRℓ hqℓ hbBℓ hprℓ hpr7 hK1ℓ hK2ℓ hKhℓ hbFℓ heScℓ (hℓΛ _ hKMℓ') (hdL c hc 2 (hLW 2 (by norm_num)))
      (hdL c hc 4 (hLW 4 (by norm_num))) (hdec 4 (by norm_num))
      (hpos _ (by show bposF n p W E1 c + (trF n p W E1 c).oM + _ ≤ _; omega))
      (hpos _ (by show bposF n p W E1 c + (trF n p W E1 c).oP + 2 ≤ _; omega)) (hP4 _ (by omega)) (by norm_num)
  · -- the selection word of a column block
    refine wEnvB (fun x hx => ?_) (fun x hx => by simp at hx)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    have h1 := cl_le n p W E1 hc
    have h3 := cP_oT n p W c (oR4 n p W E1 + oCl n p c)
    have h4 : nCB n p c = (cP n p 0 c).nCol + 1 := rfl
    have h5 := outPos3_le n p W E1
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hΛK _ (hℓΛ _ hWℓ)
    · exact hΛK _ (hdec 3 (by norm_num))
    · exact hΛK _ (hℓΛ _ (by omega))
    · exact hΛK _ (hdec 4 (by norm_num))
    · exact hΛK _ (hP4 _ (by omega))
    · exact hΛK _ (hP4 _ (by omega))
  · -- the final word of `oprog4`
    refine wEnvB (fun x hx => ?_) (fun x hx => ?_)
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact hΛK _ (hP4 _ (by have := outPos3_le n p W E1; omega))
      · exact hΛK _ (hℓΛ _ hJℓ)
    · simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      have h1 := cl_le n p W E1 hc
      have h3 : 1 ≤ nCB n p c := by show 1 ≤ _ + 1; omega
      exact hΛK _ (hP4 _ (by show oR4 n p W E1 + oCl n p c + (nCB n p c - 1) ≤ _; omega))

end Main

end AsmT

end Gen

end LinearQuerySynthesis
