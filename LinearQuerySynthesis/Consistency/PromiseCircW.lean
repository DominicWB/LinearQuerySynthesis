import LinearQuerySynthesis.Consistency.PromiseQTreeW
import LinearQuerySynthesis.Consistency.PromiseChainW
import LinearQuerySynthesis.Consistency.InputPromise

/-! # Theorem A.1 under the manuscript's input promise (`oracle_synthesis_circuit_coord_tau`) -/


open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

open Matrix Exec

/-! ## The generated Boolean circuit at the operator-norm promise `tolW`

The statements of `FbCirc/` and `CircuitSynthesis.lean` that carry the entrywise hypothesis, with
the hypothesis `‖U_in - U‖ ≤ Prm.tolW n p`. The entrywise hypothesis is consumed at two places
only (`Prm.oprog_setup`, `Prm.top_norm`), through `entry_tol` and `Prm.OK.htol17`; there the
operator bound is now the hypothesis itself. All other proofs are those of the package with the
re-threaded statements in place of the originals. -/

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

/-- `Prm.oprog_setup` (FbCirc/OracleVal.lean) at the operator-norm promise `tolW`. -/
theorem oprog_setup_w {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (a : Fin (widthX n p) → ZMod 2) :
    let G := letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p)
    (∀ u < widthX n p, G u = inOf n p a u) ∧
      vN n p (bitsOf n p a) = (bitsNat fun i : Fin (Aw n p) => a (Fin.natAdd (Km n p) i)) ∧
      DecIn n p W G (bitsOf n p a) ∧
      ChainOK n p W E1 (gridOf n p (bitsOf n p a)) G (J n) (bStart n p) (toTopQ n (inQC n p Uin)) ∧
      IsFix (blocks n p W E1 (zsrcD n p) (J n) (bStart n p) (vtop n p Uin)) G (bStart n p) ∧
      OutIn n p W E1 (oOf n p W E1) (bposF n p W E1) G (bitsOf n p a) := by
  intro G
  have hfix : IsFix (oprog n p W E1 Uin) G (widthX n p) := isFix_letsEval (oprog_ok n p W E1 Uin) _
  unfold oprog at hfix
  have hfDB := hfix.left
  have hfO := hfix.right
  have hfD := hfDB.left
  have hfB := hfDB.right
  rw [Dec_length] at hfB
  rw [List.length_append, Dec_length, blocks_length] at hfO
  have hfO' : IsFix (Out n p W E1 (oOf n p W E1) (bposF n p W E1)) G (oOf n p W E1) :=
    FbC.IsFix.congr_t hfO (by unfold oOf bStart; omega)
  have hin : ∀ u < widthX n p, G u = inOf n p a u := fun u hu => letsEval_lt _ _ _ hu
  have hwX : widthX n p = Km n p + Aw n p := rfl
  -- the bits of the address number
  set b : ℕ → ℕ := bitsOf n p a with hb
  have D : DecIn n p W G b := by
    refine ⟨hfD, fun l hl => ?_, fun l hl => ?_, hW⟩
    · rw [hin _ (by omega), hb]
      simp only [inOf, bitsOf, dite_eq_left (show Km n p + l < widthX n p by omega), dite_eq_left hl]
      rfl
    · rw [hb]; simp only [bitsOf, dite_eq_left hl]
      have := ZMod.val_lt (a (Fin.natAdd (Km n p) ⟨l, hl⟩)); omega
  have hvN : vN n p b = bitsNat fun i : Fin (Aw n p) => a (Fin.natAdd (Km n p) i) := by
    rw [bitsNat_eq_sum, vN, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb]; simp only [bitsOf, dite_eq_left i.2, Fin.eta]; ring
  -- the supplied matrix at the top level
  have htop : cm (toTopQ n (inQC n p Uin)) - toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      (cm (inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix (topEquiv n)
        (topEquiv n) := by
    ext i j; rfl
  have hnorm' : ‖cm (toTopQ n (inQC n p Uin)) -
      toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ sT (aW n p) (τ₀ n p) (J n) := by
    rw [htop]
    exact ((norm_submatrix_le _ (topEquiv n).injective (topEquiv n).injective).trans
      hU)
  have hUt : toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈ unitaryGroup _ ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 _
  have hRepV : RepV G (vtop n p Uin) (dimL n (J n)) (toTopQ n (inQC n p Uin)) (eLev n p (J n)) := by
    have hE : eLev n p (J n) = inExp n p := by unfold eLev; rw [ite_eq_left rfl]
    rw [hE]
    intro i j
    have hi : (i : ℕ) < dimL n (J n) := i.2
    have hj : (j : ℕ) < dimL n (J n) := j.2
    have hd := dimJ_pos n
    have key : ∀ q < 2, (((vtop n p Uin (2 * (i * dimL n (J n) + j) + q)).eval G : ℤ) : ℚ) =
        part q (toTopQ n (inQC n p Uin) i j) * 2 ^ inExp n p := by
      intro q hq
      have hlt : 2 * (i * dimL n (J n) + j) + q < 2 * (dimL n (J n) * dimL n (J n)) := by
        have := idx_lt hi hj; omega
      have e0 : (2 * (i * dimL n (J n) + j) + q) / 2 / dimL n (J n) = i := by
        rw [show (2 * (↑i * dimL n (J n) + ↑j) + q) / 2 = ↑i * dimL n (J n) + ↑j by omega,
          Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hj, zero_add]
      have e1 : (2 * (i * dimL n (J n) + j) + q) / 2 % dimL n (J n) = j := by
        rw [show (2 * (↑i * dimL n (J n) + ↑j) + q) / 2 = ↑i * dimL n (J n) + ↑j by omega,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      have e2 : (2 * (i * dimL n (J n) + j) + q) % 2 = q := by omega
      simp only [vtop, eval]
      unfold topV
      rw [dite_eq_left hlt]
      have hi' : (⟨(2 * (i * dimL n (J n) + j) + q) / 2 / dimL n (J n),
          (dec2 hlt (dimJ_pos n)).1⟩ : Fin (dimL n (J n))) = i := Fin.ext e0
      have hj' : (⟨(2 * (i * dimL n (J n) + j) + q) / 2 % dimL n (J n),
          (dec2 hlt (dimJ_pos n)).2.1⟩ : Fin (dimL n (J n))) = j := Fin.ext e1
      rw [hi', hj', e2]
      have hden := DyC.denC_toQC (Uin (topEquiv n i) (topEquiv n j))
      have hp : (part q (toTopQ n (inQC n p Uin) i j)).den ∣ 2 ^ inExp n p := by
        unfold part; split_ifs
        · exact hden.1
        · exact hden.2
      exact numQ_eq hp
    exact ⟨key 0 (by norm_num), key 1 (by norm_num)⟩
  have hRepG : ∀ i < J n, RepG n p G (zsrcD n p) i (gridOf n p b i) := by
    intro i hi
    obtain ⟨-, h1, h2⟩ := dec_reg n p (q := qOf n p b i) (Nat.mod_lt _ (cE_pos n p i))
    refine ⟨?_, fun l => ?_⟩
    · show G (dL n p i 6) = _
      rw [D.L6 hi]
      unfold gridOf
      rw [h1]
    · show G (dL n p i (6 + (1 + (l : ℕ)))) = _
      rw [show 6 + (1 + (l : ℕ)) = 7 + l by omega, D.L7 hi l.2]
      unfold gridOf
      rw [h2 l]
  have hch := chain_ok_w n p W E1 (zsrcD n p) (gridOf n p b) G hR (J n) le_rfl (bStart n p)
    (vtop n p Uin) (toTopQ n (inQC n p Uin)) (toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    hUt hnorm' hfB hRepV hRepG
  -- the output block
  have O : OutIn n p W E1 (oOf n p W E1) (bposF n p W E1) G b := by
    refine ⟨D, hfO', by unfold oOf bStart; omega, fun c hc r hr => ?_, fun m hm => ?_⟩
    · exact chain_dst n p (J n) (bStart n p) _ hch c hc r hr
    · have hm' : m < widthX n p := lt_of_lt_of_le hm (K1_le_widthX n p)
      rw [hin m hm']
      simp only [inOf, dite_eq_left hm']
      have := ZMod.val_lt (a ⟨m, hm'⟩)
      omega
  exact ⟨hin, hvN, D, hch, hfB, O⟩

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

/-- `Prm.oprog_val` (FbCirc/OracleVal.lean) at the operator-norm promise `tolW`. -/
theorem oprog_val_w {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (a : Fin (widthX n p) → ZMod 2)
    (ha : (J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7) :
    letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) (outPos n p W E1) =
      ((oracleBitX n p Uin a).val : ℤ) := by
  obtain ⟨hin, hvN, D, hch, -, O⟩ := oprog_setup_w n p hR hW Uin U hU a
  set G := letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set b := bitsOf n p a with hb
  -- the computation
  show G (oOf n p W E1 + 4 + J n + K₁ n p) = _
  rw [O.out, D.vld]
  unfold oracleBitX oracleOutX oracleN
  dsimp only
  rw [← hvN]
  by_cases hτ' : vN n p b / (2 ^ n * cRTop n p) < (J n + 1) * 8
  · -- a tag of range
    rw [dite_eq_left hτ', ite_eq_left (by omega), one_mul]
    have hτ8 : (vN n p b / (2 ^ n * cRTop n p)) % 8 = 6 ∨
        (vN n p b / (2 ^ n * cRTop n p)) % 8 = 7 := by
      unfold tauA at ha; rw [← hvN] at ha; omega
    set t : Fin (J n + 1) × Fin 8 := Enum.equiv.symm ⟨vN n p b / (2 ^ n * cRTop n p), hτ'⟩ with ht
    obtain ⟨ht1, ht2⟩ := Enum.equiv_symm_prod (α := Fin (J n + 1)) (β := Fin 8) hτ'
    have ht1' : (t.1 : ℕ) = tauOf n p b / 8 := ht1
    have ht2' : (t.2 : ℕ) = tauOf n p b % 8 := ht2
    have h67 : t.2 = 6 ∨ t.2 = 7 := by
      rcases hτ8 with h | h
      · left; exact Fin.ext (by rw [ht2']; exact h)
      · right; exact Fin.ext (by rw [ht2']; exact h)
    -- the index along the path
    set Ω := pIdx n p (J n) (toTopQ n (inQC n p Uin)) t (vN n p b % cRTop n p) with hΩ
    have hsum := pIdx_sum O h67 ht1' ht2' (J n) le_rfl (bStart n p) _ hch (fun i _ => rfl)
    rw [show cR n p (J n) = cRTop n p from rfl, Nat.mod_mod] at hsum
    have hω : G (oOf n p W E1 + 2 + J n) = (Ω : ℤ) := by rw [O.om, ← hsum]
    -- the word of the path
    have hW : WTopX n p (qEval n p (inQC n p Uin)) t (vN n p b % cRTop n p) =
        Fin.append (natBits (K₁ n p) Ω) 0 := by
      unfold WTopX WTop qEval
      rw [← pathC_val, pathC_perm n p h67, gWord_append, gRec_zero]
    rw [hW, O.ps]
    unfold dot
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero]
    rw [val_sum_mul_zmod2]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [O.bit hω m.2, natBits_apply, bits_mod _ _ _ m.2, hin m (lt_of_lt_of_le m.2
      (K1_le_widthX n p))]
    simp only [inOf, dite_eq_left (lt_of_lt_of_le m.2 (K1_le_widthX n p))]
    push_cast
    rfl
  · rw [dite_eq_right hτ', ite_eq_right (by omega), zero_mul]; simp

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

/-- `Prm.top_norm` (FbCirc/TermOracle.lean) at the operator-norm promise `tolW`. -/
theorem top_norm_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p) :
    ‖cm (toTopQ n (inQC n p Uin)) - toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      sT (aW n p) (τ₀ n p) (J n) := by
  have htop : cm (toTopQ n (inQC n p Uin)) - toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      (cm (inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix (topEquiv n)
        (topEquiv n) := by
    ext i j; rfl
  rw [htop]
  exact ((norm_submatrix_le _ (topEquiv n).injective (topEquiv n).injective).trans
    hU)

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

/-- `Prm.top_norm'` (FbCirc/TermOracle.lean) at the operator-norm promise `tolW`. -/
theorem top_norm'_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p) :
    ‖cm (toTopQ n (inQC n p Uin))‖ ≤ 17 / 16 := by
  have h1 := top_norm_w n p Uin U hU
  have hUt : toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈ unitaryGroup _ ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 _
  have h2 := norm_le_one_of_mem_unitaryGroup hUt
  have h3 : sT (aW n p) (τ₀ n p) (J n) ≤ 1 / 16 := sT_le_sixteenth n p (J n)
  have := norm_sub_norm_le (cm (toTopQ n (inQC n p Uin)))
    (toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
  linarith

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

/-- `Prm.mat0_facts` (FbCirc/TermOracle.lean) at the operator-norm promise `tolW`. -/
theorem mat0_facts_w {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (a : Fin (widthX n p) → ZMod 2) :
    RepV (letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p)) (msrc0 n p W E1 Uin) (dimL n 0)
        (mat0 n p (bitsOf n p a) Uin) (eLev n p 0) ∧ ‖cm (mat0 n p (bitsOf n p a) Uin)‖ ≤ 17 / 16 := by
  obtain ⟨-, -, -, hch, -, -⟩ := oprog_setup_w n p hR hW Uin U hU a
  by_cases hJ : J n = 0
  · have hm : msrc0 n p W E1 Uin = vtop n p Uin := funext fun u => by simp [msrc0, hJ]
    rw [hm]
    exact bot_zero (J n) hJ _ (top_rep n p Uin _) (top_norm'_w n p Uin U hU)
  · obtain ⟨h1, h2⟩ := chain_bot (J n) le_rfl (by omega) (bStart n p) _ hch
    refine ⟨fun i c => ?_, h2⟩
    obtain ⟨e0, e1⟩ := h1 i c
    have hi : (i : ℕ) < dimL n 0 := i.2
    have hc : (c : ℕ) < dimL n 0 := c.2
    have hlt := idx_lt hi hc
    constructor
    · rw [show msrc0 n p W E1 Uin (2 * (i * dimL n 0 + c)) =
          var (bposF n p W E1 0 + (trF n p W E1 0).oF + 2 * (i * dimL n 0 + c)) by
        unfold msrc0; rw [ite_eq_right hJ, ite_eq_left (by omega)]]
      exact e0
    · rw [show msrc0 n p W E1 Uin (2 * (i * dimL n 0 + c) + 1) =
          var (bposF n p W E1 0 + (trF n p W E1 0).oF + (2 * (i * dimL n 0 + c) + 1)) by
        unfold msrc0; rw [ite_eq_right hJ, ite_eq_left (by omega)]]
      exact e1

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

/-- `Prm.tIn` (FbCirc/TermOracle.lean) at the operator-norm promise `tolW`. -/
theorem tIn_w {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hWT : TermW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (a : Fin (widthX n p) → ZMod 2) :
    let G := letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p)
    (tP n p W).TIn (dR n p) (dT1 n p) (dT2 n p) (msrc0 n p W E1 Uin) (oT2 n p W E1) G
      (vN n p (bitsOf n p a) % cRTop n p) (Xn0 n p W E1 Uin G 0) (Xn0 n p W E1 Uin G 1) := by
  intro G
  have hag : ∀ u < oT2 n p W E1, G u = letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) u :=
    fun u hu => G2_eq n p W E1 Uin a hu
  obtain ⟨hin, hvN, D, -, -, -⟩ := oprog_setup_w n p hR hW Uin U hU a
  obtain ⟨hrep, hnorm⟩ := mat0_facts_w n p hR hW Uin U hU a
  have hfix : IsFix (oprog2 n p W E1 Uin) G (widthX n p) := isFix_letsEval (oprog2_ok n p W E1 Uin) _
  have hdec : ∀ k, k < nDec n p → widthX n p + k < oT2 n p W E1 := fun k hk => by unfold oT2; omega
  have hmeq : ∀ u, (msrc0 n p W E1 Uin u).eval G =
      (msrc0 n p W E1 Uin u).eval (letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p)) := fun u =>
    eval_congr (msrc0_vars n p W E1 Uin u) hag
  have hrep' : ∀ i c : Fin (dimL n 0), ((Xn0 n p W E1 Uin G 0 i c : ℤ) : ℚ) =
      (mat0 n p (bitsOf n p a) Uin i c).re * 2 ^ eLev n p 0 ∧
      ((Xn0 n p W E1 Uin G 1 i c : ℤ) : ℚ) = (mat0 n p (bitsOf n p a) Uin i c).im * 2 ^ eLev n p 0 :=
    fun i c => by
      unfold Xn0
      rw [hmeq, hmeq, Nat.add_zero]
      exact hrep i c
  have hd0 := dimR_pos (s n) (ok n p).hd0 0
  have hb : ∀ q < 2, ∀ i c, i < dimL n 0 → c < dimL n 0 →
      (Xn0 n p W E1 Uin G q i c).natAbs ≤ 2 ^ (eLev n p 0 + 1) := fun q hq i c hi hc => by
    rcases (show q = 0 ∨ q = 1 by omega) with h | h
    · subst h
      exact num_bd hnorm ⟨i, hi⟩ ⟨c, hc⟩ (q := 0) (by norm_num) (hrep' ⟨i, hi⟩ ⟨c, hc⟩).1
    · subst h
      exact num_bd hnorm ⟨i, hi⟩ ⟨c, hc⟩ (q := 1) (by norm_num) (hrep' ⟨i, hi⟩ ⟨c, hc⟩).2
  obtain ⟨hW1, hW2, hW3, hW4⟩ := hWT
  have hτ := vN_lt n p D.bit
  refine ⟨?_, ?_, D.rlt, cR_pos n p 0, cR_le_Aw n p (Nat.zero_le _), cTW_pos n p,
    (cTW_le n p).trans (cR_le_Aw n p (Nat.zero_le _)),
    (d_le_cTW n p).trans ((cTW_le n p).trans (cR_le_Aw n p (Nat.zero_le _))), hd0,
    fun i c hi hc => rfl, fun i c hi hc => rfl, hb 0 (by norm_num), hb 1 (by norm_num),
    FF_le n p W (msG_sum_le n p W hnorm hrep'), hW1, by show 7 ≤ prec n p; unfold prec; omega,
    by show 1 ≤ bB n p; unfold bB; omega, hW2, by show 1 ≤ bF n p; unfold bF; omega, hW3, ?_, ?_,
    ?_, ?_, msrc0_size n p W E1 Uin, hW4⟩
  · have := hfix.left.right
    rw [oprog_length] at this
    exact IsFix.congr_t this (by unfold oT2; omega)
  · rw [hag _ (by have := hdec 6 (by unfold nDec; omega); unfold dR; omega)]
    exact D.reg
  · rw [hag _ (by have := hdec 3 (by unfold nDec; omega); unfold dT1; omega), D.tag1]
    have : vN n p (bitsOf n p a) / (2 ^ n * cRTop n p) / 8 ≤ 2 ^ Aw n p :=
      (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hτ.le)
    exact ⟨by positivity, by exact_mod_cast this⟩
  · rw [hag _ (by have := hdec 4 (by unfold nDec; omega); unfold dT2; omega), D.tag2]
    have : vN n p (bitsOf n p a) / (2 ^ n * cRTop n p) % 8 ≤ 2 ^ Aw n p :=
      (Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans hτ.le)
    exact ⟨by positivity, by exact_mod_cast this⟩
  · intro m hm
    have hm' : m < widthX n p := by
      have : m < K₁ n p + (K₂ n p + Kx n p) := by
        show m < K₁ n p + (K₂ n p + (Kh n p + bF n p)); simp only [tP] at hm; omega
      unfold widthX; omega
    rw [hag _ (by unfold oT2; omega), hin m hm']
    simp only [inOf, dite_eq_left hm']
    have := ZMod.val_lt (a ⟨m, hm'⟩)
    omega
  · intro j hj
    have hd : 0 < dimL n 0 := hd0
    set i := j / 2 / dimL n 0
    set c := j / 2 % dimL n 0
    have hi : i < dimL n 0 := by
      show j / 2 / dimL n 0 < dimL n 0
      rw [Nat.div_lt_iff_lt_mul hd]; simp only [tP] at hj; omega
    have hc : c < dimL n 0 := Nat.mod_lt _ hd
    have hj' : j = 2 * (i * dimL n 0 + c) + j % 2 := by
      have := Nat.div_add_mod (j / 2) (dimL n 0)
      have := Nat.div_add_mod j 2
      show j = 2 * (j / 2 / dimL n 0 * dimL n 0 + j / 2 % dimL n 0) + j % 2
      rw [Nat.mul_comm (j / 2 / dimL n 0)]; omega
    have hval : ((msrc0 n p W E1 Uin j).eval G).natAbs ≤ 2 ^ (eLev n p 0 + 1) := by
      have := hb (j % 2) (Nat.mod_lt _ (by norm_num)) i c hi hc
      unfold Xn0 at this
      rwa [← hj'] at this
    unfold msrc0 at hval ⊢
    split_ifs at hval ⊢ with h0 h1
    · unfold vtop at hval ⊢; exact hval
    · exact hval
    · exact hval

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable {n p : ℕ}

/-- `Prm.rep0` (FbCirc/TermOracle.lean) at the operator-norm promise `tolW`. -/
theorem rep0_w {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (a : Fin (widthX n p) → ZMod 2) :
    ∀ i c : Fin (dimL n 0),
      ((Xn0 n p W E1 Uin (letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p)) 0 i c : ℤ) : ℚ) =
        (mat0 n p (bitsOf n p a) Uin i c).re * 2 ^ eLev n p 0 ∧
      ((Xn0 n p W E1 Uin (letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p)) 1 i c : ℤ) : ℚ) =
        (mat0 n p (bitsOf n p a) Uin i c).im * 2 ^ eLev n p 0 := by
  have hag : ∀ u < oT2 n p W E1, letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p) u =
      letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) u := fun u hu => G2_eq n p W E1 Uin a hu
  have hmeq : ∀ u, (msrc0 n p W E1 Uin u).eval
      (letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p)) =
      (msrc0 n p W E1 Uin u).eval (letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p)) :=
    fun u => eval_congr (msrc0_vars n p W E1 Uin u) hag
  obtain ⟨hrep, -⟩ := mat0_facts_w n p hR hW Uin U hU a
  intro i c
  unfold Xn0
  rw [hmeq, hmeq, Nat.add_zero]
  exact hrep i c

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable {n p : ℕ}

/-- `Prm.oprog2_val` (FbCirc/TermOracle.lean) at the operator-norm promise `tolW`. -/
theorem oprog2_val_w {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hWT : TermW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (a : Fin (widthX n p) → ZMod 2)
    (ha : (J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
      tauA n p a < 8) :
    letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p) (outPos2 n p W E1) =
      ((oracleBitX n p Uin a).val : ℤ) := by
  have S := tIn_w n p hR hW hWT Uin U hU a
  dsimp only at S
  have hrep := rep0_w hR hW Uin U hU a
  obtain ⟨hin, hvN, D, -, -, O⟩ := oprog_setup_w n p hR hW Uin U hU a
  set G := letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set G1 := letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) with hG1
  set b := bitsOf n p a with hb
  have hag : ∀ u < oT2 n p W E1, G u = G1 u := fun u hu => G2_eq n p W E1 Uin a hu
  have hdec : ∀ k, k < nDec n p → widthX n p + k < oT2 n p W E1 := fun k hk => by
    unfold oT2; omega
  -- the final word
  have hfin : G (outPos2 n p W E1) =
      (G1 (outPos n p W E1) + G1 (dV n p) * G (tPos n p W E1)) % 2 := by
    have hfix : IsFix ((oprog n p W E1 Uin ++ (tP n p W).Term (dR n p) (dT1 n p) (dT2 n p)
        (msrc0 n p W E1 Uin) (oT2 n p W E1)) ++ [finE n p W E1]) G (widthX n p) :=
      isFix_letsEval (oprog2_ok n p W E1 Uin) _
    have h := hfix.right 0 (by simp)
    rw [List.length_append, oprog_length, TmC.TPar.Term_length, Nat.add_zero] at h
    have e : outPos2 n p W E1 = widthX n p +
        (nDec n p + bLen n p W E1 (J n) + nOut n p + (tP n p W).nTerm) := by
      unfold outPos2 oT2; omega
    rw [e, h]
    simp only [List.getElem_cons_zero, finE, eval]
    rw [hag (outPos n p W E1) (by unfold outPos oOf bStart oT2 nOut; omega),
      hag (dV n p) (by have := hdec 2 (by unfold nDec; omega); unfold dV; omega), Int.emod_def]
    norm_num
  have hτA : tauA n p a = vN n p b / (2 ^ n * cRTop n p) := by unfold tauA; rw [← hvN]
  have htw := S.tw_val
  have hp1 : G (dT1 n p) = ((vN n p b / (2 ^ n * cRTop n p) / 8 : ℕ) : ℤ) := by
    rw [hag _ (by have := hdec 3 (by unfold nDec; omega); unfold dT1; omega)]; exact D.tag1
  have hp2 : G (dT2 n p) = ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) := by
    rw [hag _ (by have := hdec 4 (by unfold nDec; omega); unfold dT2; omega)]; exact D.tag2
  rw [hfin]
  by_cases hP : (J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7
  · -- padding and the permutation tags: the output of `oprog`
    have hO := oprog_val_w n p hR hW Uin U hU a hP
    rw [← hG1] at hO
    rw [hO]
    have hz : G1 (dV n p) * G (tPos n p W E1) = 0 := by
      rw [D.vld]
      by_cases hl : vN n p b / (2 ^ n * cRTop n p) < 8 * (J n + 1)
      · rw [ite_eq_left hl, one_mul, htw, hp2]
        have h67 : vN n p b / (2 ^ n * cRTop n p) % 8 = 6 ∨
            vN n p b / (2 ^ n * cRTop n p) % 8 = 7 := by
          rw [hτA] at hP; omega
        have hq0 : ¬ ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) = 0 := by omega
        have hq1 : ¬ ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) = 1 := by omega
        rw [ite_eq_right hq0, ite_eq_right hq1]; ring
      · rw [ite_eq_right hl, zero_mul]
    rw [hz, add_zero]
    have := ZMod.val_lt (oracleBitX n p Uin a)
    exact Int.emod_eq_of_lt (by positivity) (by omega)
  · -- the tags of level `0`
    have hτ8 : vN n p b / (2 ^ n * cRTop n p) < 8 := by rw [← hτA]; omega
    have hτ67 : vN n p b / (2 ^ n * cRTop n p) % 8 ≠ 6 ∧
        vN n p b / (2 ^ n * cRTop n p) % 8 ≠ 7 := by
      rw [← hτA]; omega
    -- the output of `oprog` is `0`
    have hω : G1 (oOf n p W E1 + 2 + J n) = ((0 : ℕ) : ℤ) := by
      rw [O.om]
      push_cast
      refine Finset.sum_eq_zero fun c hc => ?_
      rw [O.wd (Finset.mem_range.1 hc), ite_eq_right (by unfold tauOf; omega), zero_mul]
    have hout : G1 (outPos n p W E1) = 0 := by
      show G1 (oOf n p W E1 + 4 + J n + K₁ n p) = 0
      rw [O.out, O.ps, Finset.sum_eq_zero fun m hm => by
        rw [O.bit hω (Finset.mem_range.1 hm)]; simp]
      simp
    have hvld : G1 (dV n p) = 1 := by rw [D.vld, ite_eq_left (by omega)]
    rw [hout, hvld, zero_add, one_mul, htw, hp1, hp2, Nat.div_eq_of_lt hτ8, Nat.mod_eq_of_lt hτ8]
    -- the oracle bit
    have hτ' : vN n p b / (2 ^ n * cRTop n p) < (J n + 1) * 8 := by omega
    unfold oracleBitX oracleOutX oracleN
    dsimp only
    rw [← hvN, dite_eq_left hτ']
    set t : Fin (J n + 1) × Fin 8 := Enum.equiv.symm ⟨vN n p b / (2 ^ n * cRTop n p), hτ'⟩ with ht
    obtain ⟨ht1, ht2⟩ := Enum.equiv_symm_prod (α := Fin (J n + 1)) (β := Fin 8) hτ'
    have ht1' : (t.1 : ℕ) = vN n p b / (2 ^ n * cRTop n p) / 8 := ht1
    have ht2' : (t.2 : ℕ) = vN n p b / (2 ^ n * cRTop n p) % 8 := ht2
    have ht0 : (t.1 : ℕ) = 0 := by rw [ht1']; omega
    rw [wordX_term Uin b ht0]
    have hmask : ∀ (m : ℕ) (hm : m < K₁ n p + (K₂ n p + (Kh n p + bF n p))),
        G m = (((fun i : Fin (K₁ n p + (K₂ n p + (Kh n p + bF n p))) =>
          a (Fin.castAdd (addrW (J n) (2 ^ n) (cRTop n p)) i)) ⟨m, hm⟩).val : ℤ) := by
      intro m hm
      have hm' : m < widthX n p := by unfold widthX Kx; omega
      rw [hag _ (by unfold oT2 widthX Kx; omega), hin m hm']
      simp only [inOf, dite_eq_left hm']
      rfl
    have e0 : ((0 : Fin 8) : ℕ) = 0 := rfl
    have e1 : ((1 : Fin 8) : ℕ) = 1 := rfl
    have ef : ((0 : Fin (J n + 1)) : ℕ) = 0 := Fin.val_zero _
    rcases (show vN n p b / (2 ^ n * cRTop n p) = 0 ∨ vN n p b / (2 ^ n * cRTop n p) = 1 ∨
        (2 ≤ vN n p b / (2 ^ n * cRTop n p) ∧ vN n p b / (2 ^ n * cRTop n p) ≤ 5) by omega)
      with h0 | h1 | h25
    · -- the first terminal word
      have htt : t = ((0 : Fin (J n + 1)), (0 : Fin 8)) :=
        Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))
      refine Eq.trans (b := G ((tP n p W).oT (oT2 n p W E1)) % 2) ?_ ?_
      · rw [h0]; norm_num
      · rw [htt, word00 W b _ hrep S.hS rfl rfl rfl,
          dot_four _ _ _ _ (fun i : Fin (K₁ n p + (K₂ n p + (Kh n p + bF n p))) =>
            a (Fin.castAdd (addrW (J n) (2 ^ n) (cRTop n p)) i)) G hmask, S.P1_val]
        rfl
    · -- the second terminal word
      have htt : t = ((0 : Fin (J n + 1)), (1 : Fin 8)) :=
        Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))
      refine Eq.trans (b := G ((tP n p W).oT (oT2 n p W E1) + 1) % 2) ?_ ?_
      · rw [h1]; norm_num
      · rw [htt, word01 W b _ hrep S.hS rfl rfl rfl,
          dot_four _ _ _ _ (fun i : Fin (K₁ n p + (K₂ n p + (Kh n p + bF n p))) =>
            a (Fin.castAdd (addrW (J n) (2 ^ n) (cRTop n p)) i)) G hmask, S.P2_val, bsum_zero,
          zero_add]
        rfl
    · -- the other tags of level `0`
      have hne0 : t ≠ ((0 : Fin (J n + 1)), (0 : Fin 8)) := fun h => by
        have := congrArg (fun z : Fin (J n + 1) × Fin 8 => (z.2 : ℕ)) h
        simp only at this
        omega
      have hne1 : t ≠ ((0 : Fin (J n + 1)), (1 : Fin 8)) := fun h => by
        have := congrArg (fun z : Fin (J n + 1) × Fin 8 => (z.2 : ℕ)) h
        simp only at this
        omega
      rw [word0_other b _ hne0 hne1, dot_zero_left]
      have h0' : ((vN n p b / (2 ^ n * cRTop n p) : ℕ) : ℤ) ≠ 0 := by omega
      have h1' : ((vN n p b / (2 ^ n * cRTop n p) : ℕ) : ℤ) ≠ 1 := by omega
      rw [ite_eq_right h0', ite_eq_right h1']
      simp

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

/-- `Prm.oprog_allIn` (FbCirc/TermBit.lean) at the operator-norm promise `tolW`. -/
theorem oprog_allIn_w {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hQB : ∀ i < J n, (trF n p W E1 i).QB < 2 ^ (W - 1))
    (hbig : 6 * Aw n p + K₁ n p + 9 < W - 1)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (a : Fin (widthX n p) → ZMod 2) :
    ∀ ex ∈ oprog n p W E1 Uin,
      ex.AllIn W (letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p)) := by
  obtain ⟨-, -, D, hch, hfB, O⟩ := oprog_setup_w n p hR hW Uin U hU a
  intro ex hmem
  simp only [oprog, List.mem_append] at hmem
  rcases hmem with (h | h) | h
  · exact Dec_allIn n p D _ h
  · exact blocks_allIn (zsrcD n p) hQB (fun i u => ⟨_, rfl⟩) (J n) le_rfl _ _ _ hch hfB
      (fun u => Or.inr ⟨_, rfl⟩) _ h
  · exact O.out_allIn hbig _ h

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

/-- `Prm.oprog2_lets` (FbCirc/TermBit.lean) at the operator-norm promise `tolW`. -/
theorem oprog2_lets_w {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hQB : ∀ i < J n, (trF n p W E1 i).QB < 2 ^ (W - 1))
    (hbig : 6 * Aw n p + K₁ n p + 9 < W - 1) (hWT : TermW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (a : Fin (widthX n p) → ZMod 2) :
    LetsIn W (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p) := by
  have S := tIn_w n p hR hW hWT Uin U hU a
  dsimp only at S
  have hA := oprog_allIn_w n p hR hW hQB hbig Uin U hU a
  obtain ⟨-, -, D, -, -, O⟩ := oprog_setup_w n p hR hW Uin U hU a
  set G := letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set G1 := letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) with hG1
  have hag : ∀ u < oT2 n p W E1, G u = G1 u := fun u hu => G2_eq n p W E1 Uin a hu
  apply LetsIn_of_fix _ _ _ _ (oprog2_ok n p W E1 Uin)
  intro j hj
  generalize hex : (oprog2 n p W E1 Uin)[j] = ex
  have hmem : ex ∈ oprog2 n p W E1 Uin := hex ▸ List.getElem_mem hj
  simp only [oprog2, List.mem_append, List.mem_singleton] at hmem
  rcases hmem with (h | h) | h
  · -- the words of `oprog`
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 h
    have hv := oprog_ok n p W E1 Uin k hk
    have hk' : k < nDec n p + bLen n p W E1 (J n) + nOut n p := by rwa [oprog_length] at hk
    exact allIn_congr hv (fun u hu => (hag u (by unfold oT2; omega)).symm)
      (hA _ (List.getElem_mem hk))
  · -- the terminal block
    exact S.allIn _ h
  · -- the final word
    subst h
    have hV : 1 ≤ (tP n p W).V0 := by simp only [TmC.TPar.V0]; omega
    have hv01 : G1 (dV n p) = 0 ∨ G1 (dV n p) = 1 := by rw [D.vld]; split_ifs <;> simp
    have hp1 : 1 ≤ 2 ^ (tP n p W).V0 := Nat.one_le_two_pow
    have h1 : (G (outPos n p W E1)).natAbs ≤ 2 ^ (tP n p W).V0 := by
      rw [hag _ (by unfold outPos oOf bStart oT2 nOut; omega)]
      show (G1 (oOf n p W E1 + 4 + J n + K₁ n p)).natAbs ≤ _
      rw [O.out]
      have := Int.emod_nonneg (G1 (oOf n p W E1 + 3 + J n + K₁ n p)) (by norm_num : (2 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (G1 (oOf n p W E1 + 3 + J n + K₁ n p)) (by norm_num : (0 : ℤ) < 2)
      rcases hv01 with h | h <;> rw [h] <;> omega
    have h2 : (G (dV n p)).natAbs ≤ 2 ^ (tP n p W).V0 := by
      rw [hag _ (by unfold oT2 dV nDec; omega)]
      rcases hv01 with h | h <;> rw [h] <;> simp
      omega
    have h3 : (G (tPos n p W E1)).natAbs ≤ 2 ^ (tP n p W).V0 := by
      have hb := S.tw_bd
      have hm := Nat.lt_two_pow_self
        (n := (tP n p W).K₁ + (tP n p W).K₂ + (tP n p W).Kh + (tP n p W).bF)
      have hle : 2 ^ ((tP n p W).K₁ + (tP n p W).K₂ + (tP n p W).Kh + (tP n p W).bF + 1) ≤
          2 ^ (tP n p W).V0 := Nat.pow_le_pow_right (by norm_num) (by simp only [TmC.TPar.V0]; omega)
      have e : 2 ^ ((tP n p W).K₁ + (tP n p W).K₂ + (tP n p W).Kh + (tP n p W).bF + 1) =
          2 * 2 ^ ((tP n p W).K₁ + (tP n p W).K₂ + (tP n p W).Kh + (tP n p W).bF) := by
        rw [pow_succ]; ring
      show (G ((tP n p W).oT (oT2 n p W E1) + 2)).natAbs ≤ _
      omega
    have h4 : (2 : ℤ).natAbs ≤ 2 ^ (tP n p W).V0 := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hV
      simpa using this
    have hs : (finE n p W E1).size = 8 := by simp [finE, size]
    refine allIn_crude hV ?_ ?_
    · simp only [finE, CBd]
      exact ⟨⟨h1, h2, h3⟩, h4, h1, h2, h3⟩
    · rw [hs]
      have := hWT.2.2.2
      have e : (tP n p W).V0 = (tP n p 0).V0 := rfl
      omega

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable {n p : ℕ}

variable (n p) in
/-- `Prm.lvIn3` (FbCirc/RowOracle.lean) at the operator-norm promise `tolW`. -/
theorem lvIn3_w {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hWR : RowW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (a : Fin (widthX n p) → ZMod 2) {i : ℕ} (hi : i < J n) :
    LvIn n p W E1 i (oR3 n p W E1 + oLv n p i)
      (letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p)) (bitsOf n p a)
      (fun m : Fin (K₁ n p + (K₂ n p + (Kh n p + bF n p))) =>
        a (Fin.castAdd (addrW (J n) (2 ^ n) (cRTop n p)) m)) := by
  obtain ⟨hin, -, D, -, -, -⟩ := oprog_setup_w n p hR hW Uin U hU a
  set G := letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set b := bitsOf n p a with hb
  have hag : ∀ u < oT2 n p W E1, G u = letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) u :=
    fun u hu => by
      rw [hG, G3_eq n p W E1 Uin a (by unfold oR3 outPos2; omega), G2_eq n p W E1 Uin a hu]
  have hfix : IsFix (oprog3 n p W E1 Uin) G (widthX n p) :=
    isFix_letsEval (oprog3_ok n p W E1 Uin) _
  unfold oprog3 at hfix
  have hfR := hfix.left.right
  rw [← oR3_eq n p W E1 Uin] at hfR
  have hτ := vN_lt n p D.bit
  obtain ⟨-, h1, h2⟩ := dec_reg n p (q := qOf n p b i) (Nat.mod_lt _ (cE_pos n p i))
  refine ⟨hi, rowsP_fix n p (J n) hfR i hi, ?_, D.qOf_lt i, ?_, fun l hl => ?_, ?_, ?_,
    fun m hm => ?_, ?_, hWR⟩
  · rw [hag _ (dL_lt n p W E1 hi (by unfold LW; omega))]; exact D.L2 hi
  · rw [hag _ (dL_lt n p W E1 hi (by unfold LW; omega)), D.L6 hi]
    have e : (((yOf n p b i).2.1.1.1).1.val : ℕ) =
        qOf n p b i / cLow n p i % cGrid n p / M n p ^ L n p := h1
    rw [e]
  · rw [hag _ (dL_lt n p W E1 hi (by unfold LW; omega)), D.L7 hi hl]
    have e : ((((yOf n p b i).2.1.1.1).2 ⟨l, hl⟩).val : ℕ) =
        qOf n p b i / cLow n p i % cGrid n p / M n p ^ l % M n p := h2 ⟨l, hl⟩
    rw [e]
  · rw [hag _ (dT_lt n p W E1).1, D.tag1]
    have : vN n p b / (2 ^ n * cRTop n p) / 8 ≤ 2 ^ Aw n p :=
      (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hτ.le)
    exact ⟨by positivity, by exact_mod_cast this⟩
  · rw [hag _ (dT_lt n p W E1).2, D.tag2]
    have : vN n p b / (2 ^ n * cRTop n p) % 8 ≤ 2 ^ Aw n p :=
      (Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans hτ.le)
    exact ⟨by positivity, by exact_mod_cast this⟩
  · have hm' : m < widthX n p := by unfold widthX Kx; omega
    rw [hag _ (by unfold oT2 widthX Kx; omega), hin m hm']
    simp only [inOf, dite_eq_left hm']
    rfl
  · rw [hG, G3_eq n p W E1 Uin a (by unfold oR3; omega)]
    exact out2_01 n p W E1 Uin a

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable {n p : ℕ}

variable (n p) in
/-- `Prm.oprog3_val` (FbCirc/RowOracle.lean) at the operator-norm promise `tolW`. -/
theorem oprog3_val_w {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hWT : TermW n p W) (hWR : RowW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (a : Fin (widthX n p) → ZMod 2)
    (ha : (J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
      tauA n p a < 8 ∨ tauA n p a % 8 = 2 ∨ tauA n p a % 8 = 3) :
    letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) (outPos3 n p W E1) =
      ((oracleBitX n p Uin a).val : ℤ) := by
  obtain ⟨hin, hvN, D, -, -, -⟩ := oprog_setup_w n p hR hW Uin U hU a
  set G := letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set b := bitsOf n p a with hb
  have hag : ∀ u < oT2 n p W E1, G u = letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) u :=
    fun u hu => by
      rw [hG, G3_eq n p W E1 Uin a (by unfold oR3 outPos2; omega), G2_eq n p W E1 Uin a hu]
  have hτA : tauA n p a = vN n p b / (2 ^ n * cRTop n p) := by unfold tauA; rw [← hvN]
  have hp1 : G (dT1 n p) = ((vN n p b / (2 ^ n * cRTop n p) / 8 : ℕ) : ℤ) := by
    rw [hag _ (dT_lt n p W E1).1]; exact D.tag1
  have hp2 : G (dT2 n p) = ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) := by
    rw [hag _ (dT_lt n p W E1).2]; exact D.tag2
  have hS : ∀ i < J n, G (selP n p W E1 i) =
      (if G (dT1 n p) = ((i + 1 : ℕ) : ℤ) then 1 else 0) *
        ((if G (dT2 n p) = 2 then 1 else 0) *
            (G ((rP n p W i).oP (oR3 n p W E1 + oLv n p i + oRw n p i)) - G (outPos2 n p W E1)) +
          (if G (dT2 n p) = 3 then 1 else 0) *
            (G ((rP n p W i).oP (oR3 n p W E1 + oLv n p i + oRw n p i) + 1) -
              G (outPos2 n p W E1))) :=
    fun i hi => (lvIn3_w n p hR hW hWR Uin U hU a hi).sel_val
  rw [hG, fin3_val n p W E1 Uin a, ← hG]
  by_cases hA : (J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
      tauA n p a < 8
  · -- the tags of `oprog2`: the selection words vanish
    have h2 := oprog2_val_w hR hW hWT Uin U hU a hA
    have e : G (outPos2 n p W E1) =
        letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p) (outPos2 n p W E1) :=
      G3_eq n p W E1 Uin a (by unfold oR3; omega)
    rw [e, h2]
    have hz : ∀ i ∈ Finset.range (J n), G (selP n p W E1 i) = 0 := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [hS i hi', hp1, hp2]
      rw [hτA] at hA
      rcases hA with h | h | h | h
      · rw [ite_eq_right (by
          have : (J n + 1) * 8 / 8 ≤ vN n p b / (2 ^ n * cRTop n p) / 8 := Nat.div_le_div_right h
          rw [Nat.mul_div_cancel _ (by norm_num)] at this
          omega), zero_mul]
      · rw [ite_eq_right (by omega : ¬ ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) = 2),
          ite_eq_right (by omega : ¬ ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) = 3)]; ring
      · rw [ite_eq_right (by omega : ¬ ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) = 2),
          ite_eq_right (by omega : ¬ ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) = 3)]; ring
      · rw [ite_eq_right (by omega), zero_mul]
    rw [Finset.sum_eq_zero hz, add_zero]
    have := ZMod.val_lt (oracleBitX n p Uin a)
    exact Int.emod_eq_of_lt (by positivity) (by omega)
  · -- the row tags
    have hf : tauA n p a % 8 = 2 ∨ tauA n p a % 8 = 3 := by
      rcases ha with h | h | h | h | h | h
      · exact absurd (Or.inl h) hA
      · exact absurd (Or.inr (Or.inl h)) hA
      · exact absurd (Or.inr (Or.inr (Or.inl h))) hA
      · exact absurd (Or.inr (Or.inr (Or.inr h))) hA
      · exact Or.inl h
      · exact Or.inr h
    have hA1 : tauA n p a < (J n + 1) * 8 := by
      by_contra h; exact hA (Or.inl (by omega))
    have hA4 : 8 ≤ tauA n p a := by
      by_contra h; exact hA (Or.inr (Or.inr (Or.inr (by omega))))
    rw [hτA] at hA1 hA4 hf
    set τ := vN n p b / (2 ^ n * cRTop n p) with hτdef
    have hl1 : 1 ≤ τ / 8 := by omega
    have hlJ : τ / 8 ≤ J n := by
      have : τ / 8 < J n + 1 := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
      omega
    set i₀ := τ / 8 - 1 with hi₀
    have hi₀J : i₀ < J n := by omega
    -- the other selection words vanish
    have hz : ∀ i ∈ Finset.range (J n), i ≠ i₀ → G (selP n p W E1 i) = 0 := by
      intro i _ hne
      rw [hS i (by simpa using ‹i ∈ Finset.range (J n)›), hp1, ite_eq_right (by omega), zero_mul]
    rw [Finset.sum_eq_single i₀ hz (fun h => absurd (Finset.mem_range.2 hi₀J) h)]
    rw [hS i₀ hi₀J, hp1, ite_eq_left (by push_cast; omega), one_mul]
    have L := lvIn3_w n p hR hW hWR Uin U hU a hi₀J
    -- the oracle bit
    have hτ' : τ < (J n + 1) * 8 := by omega
    unfold oracleBitX oracleOutX oracleN
    dsimp only
    rw [← hvN, dite_eq_left hτ']
    set t : Fin (J n + 1) × Fin 8 := Enum.equiv.symm ⟨τ, hτ'⟩ with ht
    obtain ⟨ht1, ht2⟩ := Enum.equiv_symm_prod (α := Fin (J n + 1)) (β := Fin 8) hτ'
    have ht1' : (t.1 : ℕ) = τ / 8 := ht1
    have ht2' : (t.2 : ℕ) = τ % 8 := ht2
    have hti : t.1 = Fin.ofNat (J n + 1) (i₀ + 1) := by
      apply Fin.ext
      rw [ht1', Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have ht23 : t.2 = 2 ∨ t.2 = 3 := by
      rcases hf with h | h
      · left; apply Fin.ext; rw [ht2', h]; rfl
      · right; apply Fin.ext; rw [ht2', h]; rfl
    rw [wordX_row n p Uin b hti hi₀J ht23, hp2]
    rcases hf with h | h
    · have e2 : t.2 = 2 := by apply Fin.ext; rw [ht2', h]; rfl
      rw [e2, ← L.par1, h, ite_eq_left (by norm_num), ite_eq_right (by norm_num)]
      exact cancel1 _ _ _
    · have e3 : t.2 = 3 := by apply Fin.ext; rw [ht2', h]; rfl
      rw [e3, ← L.par2, h, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
      exact cancel2 _ _ _

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

/-- `Prm.oprog3_lets` (FbCirc/RowBit.lean) at the operator-norm promise `tolW`. -/
theorem oprog3_lets_w {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hQB : ∀ i < J n, (trF n p W E1 i).QB < 2 ^ (W - 1))
    (hbig : 6 * Aw n p + K₁ n p + 9 < W - 1) (hWT : TermW n p W) (hWR : RowW n p W)
    (hJA : (aR n p + 1) * (2 * J n + 10) < W - 1)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (a : Fin (widthX n p) → ZMod 2) :
    LetsIn W (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) := by
  have h2 := oprog2_lets_w n p hR hW hQB hbig hWT Uin U hU a
  set G := letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set G23 := letsEval (oprog2 n p W E1 Uin ++ rowsP n p W E1 (oR3 n p W E1) (J n)) (inOf n p a)
    (widthX n p) with hG23
  have hlen : widthX n p + (oprog2 n p W E1 Uin ++ rowsP n p W E1 (oR3 n p W E1) (J n)).length =
      oR3 n p W E1 + oLv n p (J n) := by
    rw [List.length_append, rowsP_length, oR3_eq n p W E1 Uin]; omega
  have hagR : ∀ u < oR3 n p W E1 + oLv n p (J n), G u = G23 u := fun u hu => by
    rw [hG, hG23]
    unfold oprog3
    rw [letsEval_append, letsEval_lt _ _ _ (by omega)]
  -- the level blocks
  have hRows : ∀ j ≤ J n, ∀ ex ∈ rowsP n p W E1 (oR3 n p W E1) j, ex.AllIn W G := by
    intro j
    induction j with
    | zero => intro _ ex h; simp [rowsP] at h
    | succ j ih =>
      intro hj ex h
      simp only [rowsP, List.mem_append] at h
      rcases h with h | h
      · exact ih (by omega) ex h
      · exact (lvIn3_w n p hR hW hWR Uin U hU a (i := j) (by omega)).allIn ex h
  -- the final word
  have hfin : (fin3E n p W E1).AllIn W G := by
    have hA := aR_ge n p
    have hKa : K₁ n p + K₂ n p + Kh n p + bF n p + 1 ≤ 2 ^ aR n p :=
      lt_of_le_of_lt hA.2.2 Nat.lt_two_pow_self
    have e2 : 2 ^ (aR n p + 1) = 2 * 2 ^ aR n p := by rw [pow_succ]; ring
    have hsel : ∀ i < J n, (G (selP n p W E1 i)).natAbs ≤ 2 ^ (aR n p + 1) := fun i hi => by
      have := (lvIn3_w n p hR hW hWR Uin U hU a hi).sel_bd
      rw [← hG] at this
      show (G (oR3 n p W E1 + oLv n p i + (nLv n p i - 1))).natAbs ≤ _
      omega
    have ho : (G (outPos2 n p W E1)).natAbs ≤ 2 ^ (aR n p + 1) := by
      have h01 := out2_01 n p W E1 Uin a
      rw [hG, G3_eq n p W E1 Uin a (by unfold oR3; omega)]
      have : 1 ≤ 2 ^ (aR n p + 1) := Nat.one_le_two_pow
      rcases h01 with h | h <;> rw [h] <;> simp
      omega
    have h2c : ((2 : ℤ)).natAbs ≤ 2 ^ (aR n p + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (aR n p + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have hx : (xE n p W E1).CBd (fun u => (G u).natAbs) (aR n p + 1) := by
      refine ⟨ho, CBd_sumE fun e he => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
      exact hsel i (List.mem_range.1 hi)
    refine allIn_crude (by omega) ⟨hx, h2c, hx⟩ ?_
    have := size_fin3E n p W E1
    have : (aR n p + 1) * ((fin3E n p W E1).size + 1) ≤ (aR n p + 1) * (2 * J n + 10) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  unfold oprog3
  rw [LetsIn_append, LetsIn_append]
  refine ⟨⟨h2, ?_⟩, ?_⟩
  · rw [← oR3_eq n p W E1 Uin]
    apply LetsIn_of_fix _ _ _ _ (rowsP_ok n p W E1 le_rfl (J n) le_rfl)
    intro j hj
    have hv := rowsP_ok n p W E1 le_rfl (J n) le_rfl j hj
    have hjl : j < oLv n p (J n) := by rwa [rowsP_length] at hj
    refine allIn_congr hv (fun u hu => ?_) (hRows _ le_rfl _ (List.getElem_mem hj))
    rw [hagR u (by omega), hG23, letsEval_append, ← oR3_eq n p W E1 Uin]
  · rw [List.length_append, rowsP_length, ← Nat.add_assoc, ← oR3_eq n p W E1 Uin]
    refine ⟨?_, trivial⟩
    have hok := oprog3_ok n p W E1 Uin
    have hl := oprog3_length n p W E1 Uin
    have hv := hok ((oprog2 n p W E1 Uin).length + oLv n p (J n)) (by omega)
    have e : (oprog3 n p W E1 Uin)[(oprog2 n p W E1 Uin).length + oLv n p (J n)]'(by omega) =
        fin3E n p W E1 := by
      unfold oprog3
      rw [List.getElem_append_right (by rw [List.length_append, rowsP_length])]
      simp [rowsP_length]
    rw [e, ← Nat.add_assoc, ← oR3_eq n p W E1 Uin] at hv
    exact allIn_congr hv (fun u hu => hagR u hu) hfin

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

set_option maxHeartbeats 1000000 in
/-- `Prm.col_setup` (FbCirc/ColOracle.lean) at the operator-norm promise `tolW`. -/
theorem col_setup_w {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hWT : TermW n p W) (hWC : ColW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (a : Fin (widthX n p) → ZMod 2) {c : ℕ} (hc : c < J n)
    {Uq' : Matrix (Fin (dimL n (c + 1))) (Fin (dimL n (c + 1))) QC}
    (hch : ChainOK n p W E1 (gridOf n p (bitsOf n p a))
      (letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p)) (c + 1) (bposF n p W E1 c) Uq') :
    ∃ (cz : ℕ → ℕ) (S2 : (cP n p W c).CIn2 (dL n p c 2) (dL n p c 4) (dT2 n p) (pWc n p W E1 c)
        (pBc n p W E1 c) (oR4 n p W E1 + oCl n p c)
        (letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p))
        (qOf n p (bitsOf n p a) c) (qOf n p (bitsOf n p a) c / cLow n p c / cGrid n p)
        (vN n p (bitsOf n p a) / (2 ^ n * cRTop n p) % 8) (aC n p))
      (T : S2.toCIn.Spec (scW n p Uq') cz (P n p) (gridOf n p (bitsOf n p a) c)
        (yOf n p (bitsOf n p a) c).1),
      (∑ y, T.ms y ≤ 1) ∧ S2.CRg T (vC n p) (εC n p c) := by
  set G := letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set G0 := letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) with hG0
  set b := bitsOf n p a with hb
  set o := oR4 n p W E1 + oCl n p c with ho
  have hag : ∀ u < oT2 n p W E1, G u = G0 u := fun u hu => by
    rw [hG, G4_eq n p W E1 Uin a (by have := oT2_le_oR4 n p W E1; omega),
      G3_eq n p W E1 Uin a (by unfold oR3 outPos2; omega), G2_eq n p W E1 Uin a hu]
  obtain ⟨hin, hvN, D, -, -, -⟩ := oprog_setup_w n p hR hW Uin U hU a
  obtain ⟨⟨U', e', S⟩, -⟩ := hch
  -- the fixed point of the block
  have hfix : IsFix (oprog4 n p W E1 Uin) G (widthX n p) :=
    isFix_letsEval (oprog4_ok n p W E1 Uin) _
  unfold oprog4 at hfix
  have hfC := hfix.left.right
  rw [← oR4_eq n p W E1 Uin] at hfC
  have hfB := (colsP_fix n p (J n) hfC c hc).left
  -- the register fields
  have hlt : qOf n p b c < cE n p c := Nat.mod_lt _ (cE_pos n p c)
  obtain ⟨hρ, -, -⟩ := dec_reg n p hlt
  have hqv : G (dL n p c 2) = ((qOf n p b c : ℕ) : ℤ) := by
    rw [hag _ (dL_lt n p W E1 hc (by unfold LW; omega))]; exact D.L2 hc
  have hρv : G (dL n p c 4) = ((qOf n p b c / cLow n p c / cGrid n p : ℕ) : ℤ) := by
    rw [hag _ (dL_lt n p W E1 hc (by unfold LW; omega))]; exact D.L4 hc
  have hκv : G (dT2 n p) = ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) := by
    rw [hag _ (dT_lt n p W E1).2]; exact D.tag2
  have hA1 : 2 ^ Aw n p ≤ 2 ^ aC n p := Nat.pow_le_pow_right (by norm_num) (by unfold aC; omega)
  have hqA : qOf n p b c < 2 ^ aC n p := (D.qOf_lt c).trans_le hA1
  have hρA : qOf n p b c / cLow n p c / cGrid n p < 2 ^ aC n p :=
    lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)) hqA
  have h16 : 16 ≤ 2 ^ aC n p := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ aC n p := Nat.pow_le_pow_right (by norm_num) (by unfold aC; omega)
  have hκA : vN n p b / (2 ^ n * cRTop n p) % 8 < 2 ^ aC n p :=
    lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by omega)
  have hDA : 2 * (cP n p W c).D + (cP n p W c).d + (cP n p W c).Q + 4 ≤ 2 ^ aC n p := by
    have h1 := (ok n p).hK
    have h2 := (ok n p).hDmax c (by omega)
    have h3 := (ok n p).hDmax (c + 1) (by omega)
    have hD2 : 2 * ((L n p + 1) * dimL n c) ≤ 2 ^ K₁ n p := by
      calc 2 * ((L n p + 1) * dimL n c) ≤ 2 * ((L n p + 1) * 2 ^ n) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
        _ = 2 * (L n p + 1) * 2 ^ n := by ring
        _ ≤ _ := h1
    have hd : dimL n c + s n (c + 1) ≤ 2 ^ K₁ n p := by
      have e : dimL n c + s n (c + 1) = dimL n (c + 1) := rfl
      have := (ok n p).hK'
      simp only [dimL] at e h3 ⊢; omega
    have e : 2 ^ aC n p = 2 ^ Aw n p * 2 ^ K₁ n p * 2 ^ qQ n p * 16 := by
      unfold aC; rw [pow_add, pow_add, pow_add]; norm_num
    have hXY : 1 ≤ 2 ^ K₁ n p * 2 ^ qQ n p := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h1' : 2 ^ K₁ n p ≤ 2 ^ K₁ n p * 2 ^ qQ n p := Nat.le_mul_of_pos_right _ (by positivity)
    have h2' : 2 ^ qQ n p ≤ 2 ^ K₁ n p * 2 ^ qQ n p := Nat.le_mul_of_pos_left _ (by positivity)
    have h3' : 2 ^ K₁ n p * 2 ^ qQ n p ≤ 2 ^ Aw n p * 2 ^ K₁ n p * 2 ^ qQ n p := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by positivity)
    show 2 * ((L n p + 1) * dimL n c) + (dimL n c + s n (c + 1)) + 2 ^ qQ n p + 4 ≤ _
    rw [e]
    generalize 2 ^ K₁ n p * 2 ^ qQ n p = XY at *
    generalize 2 ^ Aw n p * 2 ^ K₁ n p * 2 ^ qQ n p = ZXY at *
    omega
  have : NeZero (cP n p W c).k := neZero_dimL n c
  have SC : (cP n p W c).CIn (dL n p c 2) (dL n p c 4) (dT2 n p) (pWc n p W E1 c) (pBc n p W E1 c) o G
      (qOf n p b c) (qOf n p b c / cLow n p c / cGrid n p) (vN n p b / (2 ^ n * cRTop n p) % 8)
      (aC n p) :=
    ⟨hfB, hqv, hρv, hκv, hqA, hρA, hκA, dimR_pos (s n) (ok n p).hd0 c, hDA, hWC.2.1⟩
  -- the data of the records
  set z := gridOf n p b c with hz
  set cz : ℕ → ℕ := fun j => if h : j < s n (c + 1) then
    (pairing (freqVec (M := 2 ^ KM n p) (L := L n p) (P n p) (⟨j, h⟩ : Fin (s n (c + 1)))) z).val
    else 0 with hczd
  have T : SC.Spec (scW n p Uq') cz (P n p) z (yOf n p b c).1 := by
    refine ⟨fun p' c' q hq => ?_, fun j hj i hi => ?_, fun j hj => ?_, ?_, ?_, ?_⟩
    · have hpos : (cP n p W c).wP (pWc n p W E1 c) p' c' q =
          (trF n p W E1 c).wI p' c' q + bposF n p W E1 c := by
        show bposF n p W E1 c + (trF n p W E1 c).oM + (trF n p W E1 c).d * (trF n p W E1 c).d +
            (2 * (p' * (cP n p W c).d + c') + q) =
          (trF n p W E1 c).oM + (trF n p W E1 c).d * (trF n p W E1 c).d +
            (2 * (p' * (trF n p W E1 c).d + c') + q) + bposF n p W E1 c
        have : (cP n p W c).d = (trF n p W E1 c).d := rfl
        rw [this]; ring
      have hlt' := pW_lt n p W E1 hc p'.2 c'.2 hq
      rw [hpos] at hlt' ⊢
      rw [hag _ hlt']
      obtain ⟨h0, h1⟩ := S.repW p' c'
      rcases two_cases hq with rfl | rfl
      · exact h0
      · exact h1
    · have hpos : (cP n p W c).bP (pBc n p W E1 c) j i =
          (trF n p W E1 c).bitI j i + bposF n p W E1 c := by
        show bposF n p W E1 c + (trF n p W E1 c).oP + 2 + (j * (cP n p W c).Ps + i) =
          (trF n p W E1 c).oP + j * (trF n p W E1 c).Phs + 2 + i + bposF n p W E1 c
        have : (cP n p W c).Ps = (trF n p W E1 c).Phs := rfl
        rw [this]; ring
      have hlt' := pB_lt n p W E1 hc hj hi
      rw [hpos] at hlt' ⊢
      rw [hag _ hlt']
      have hj' : j < s n (c + 1) := hj
      have hcz : FPar.loc G0 (bposF n p W E1 c) ((trF n p W E1 c).cI j) = ((cz j : ℕ) : ℤ) := by
        rw [(trF n p W E1 c).exp_val S.hf z S.hz hj, hczd]
        dsimp only
        rw [dite_eq_left hj']
        rfl
      exact (trF n p W E1 c).bit_val S.hf hj hi hcz
    · have hj' : j < s n (c + 1) := hj
      rw [hczd]; dsimp only; rw [dite_eq_left hj']; exact ZMod.val_lt _
    · show bR n p ≤ bZ n p; unfold bR bZ; omega
    · unfold phaseQ
      rw [QArr.get_ofMat]
      congr 1
      funext j
      have hj : (j : ℕ) < s n (c + 1) := j.2
      show _ = qpow (bZ n p) (rootQ (bZ n p) (KM n p)) (cz j)
      rw [hczd]
      dsimp only
      rw [dite_eq_left hj]
      rfl
    · exact hρ.symm
  -- the analytic facts
  obtain ⟨hVn, hDs, hCs⟩ := sel_norms S.normW S.blkD_le (vN n p b / (2 ^ n * cRTop n p) % 8)
  have hDs' : ‖blkD (cm ((cP n p W c).Vsel (vN n p b / (2 ^ n * cRTop n p) % 8) (scW n p Uq')))‖
      ≤ 9 / 16 := hDs
  have hCs' : ‖blkC (cm ((cP n p W c).Vsel (vN n p b / (2 ^ n * cRTop n p) % 8) (scW n p Uq')))‖
      ≤ 17 / 16 := hCs
  obtain ⟨hbZ9, hbZK⟩ := phase_bits (a := lam n p) (n := n) (K := KM n p) (D := Prm.D n p)
  have hZt : ‖cm (phaseQ (s := s n (c + 1)) (bZ n p) (KM n p) (P n p) z).get - gridPhase (P n p) z‖
      ≤ εC n p c := phaseQ_err hbZ9 hbZK (P n p) z
  obtain ⟨hεZ, hbud⟩ := εC_facts n p hc
  have hsum : ∑ y, T.ms y ≤ 1 := by
    show ∑ y, ColS.cMass (bR n p) (bZ n p) (KM n p) (P n p)
      ((cP n p W c).Vsel (vN n p b / (2 ^ n * cRTop n p) % 8) (scW n p Uq')) (yOf n p b c).1 z y ≤ 1
    rcases (yOf n p b c).1 with (b' | i) | l
    · exact keptMass_sum b'
    · exact ColS.colMassQ_sum_le hDs' hCs' (P n p) z hZt hεZ (bR n p) hbud i
    · simp [ColS.cMass]
  have S2 : (cP n p W c).CIn2 (dL n p c 2) (dL n p c 4) (dT2 n p) (pWc n p W E1 c)
      (pBc n p W E1 c) o G (qOf n p b c) (qOf n p b c / cLow n p c / cGrid n p)
      (vN n p b / (2 ^ n * cRTop n p) % 8) (aC n p) :=
    { toCIn := SC
      hS := T.FN_D_le hsum
      hgb := T.gv_bd hDs' hCs' hZt hεZ hbud
      hprec := by show 7 ≤ prec n p; unfold prec; omega
      hbB := by show 1 ≤ bB n p; unfold bB; omega
      hbF := by show 1 ≤ bF n p; unfold bF; omega
      hWang := by show bR n p + 1 + (prec n p + 3) * (bB n p + 1) + 4 < W - 1; have := hWC.2.2.1; omega
      hWgate := hWT.2.2.1 }
  -- the ranges
  have hmask1 : ∀ m < K₁ n p + K₂ n p + Kh n p + bF n p, (G m).natAbs ≤ 1 := by
    intro m hm
    have hm' : m < widthX n p := by unfold widthX Kx; omega
    rw [hag _ (by unfold oT2 widthX Kx; omega), hG0, hin m hm']
    simp only [inOf, dite_eq_left hm']
    have := ZMod.val_lt (a ⟨m, hm'⟩)
    rw [Int.natAbs_natCast]
    omega
  have hrec : ((cP n p W c).Q + 1) * ((cP n p W c).Q + 1) * 2 ^ (cP n p W c).bB ≤
      2 ^ (cP n p W c).K₂ := (ok n p).hrec
  have hVp : (cP n p W c).D * (((cP n p W c).L + 1) * 2 ^ (2 * (cP n p W c).bR + 3)) ≤
      2 ^ vC n p := by
    show (L n p + 1) * dimL n c * ((L n p + 1) * 2 ^ (2 * bR n p + 3)) ≤ 2 ^ vC n p
    exact (vp_aux ((ok n p).hDmax c (by omega)) Nat.one_le_two_pow (ok n p).hK).trans
      (Nat.pow_le_pow_right (by norm_num) (by unfold vC; omega))
  have hE := eLev_le n p (i := c + 1) (by omega)
  refine ⟨cz, S2, T, hsum, ?_⟩
  exact
    { hWn := S.normW
      hVn := hVn
      hD := hDs'
      hZt := hZt
      hεZ := hεZ
      hb := hbud
      hbZ9 := hbZ9
      hbZK := hbZK
      hVA := by unfold vC; omega
      hVe := by show eLev n p (c + 1) + bZ n p + 3 ≤ vC n p; unfold vC; omega
      hVz := by show 2 * bZ n p + 3 ≤ vC n p; unfold vC; omega
      hVp := hVp
      hVs := by show eScr n p + qQ n p + K₂ n p + bB n p + bF n p ≤ vC n p; unfold vC; omega
      hrec := hrec
      hmask := hmask1
      hK := by
        show K₁ n p + K₂ n p + Kh n p + bF n p ≤ 2 ^ vC n p
        exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by unfold vC; omega))
      hW := hWC.1
      hWa := hWC.2.2.1 }

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

set_option maxHeartbeats 1000000 in
/-- `Prm.col_block` (FbCirc/ColOracle.lean) at the operator-norm promise `tolW`. -/
theorem col_block_w {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hWT : TermW n p W) (hWC : ColW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (a : Fin (widthX n p) → ZMod 2) {c : ℕ} (hc : c < J n)
    {Uq' : Matrix (Fin (dimL n (c + 1))) (Fin (dimL n (c + 1))) QC}
    (hch : ChainOK n p W E1 (gridOf n p (bitsOf n p a))
      (letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p)) (c + 1) (bposF n p W E1 c) Uq') :
    letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p)
        ((cP n p W c).oT (oR4 n p W E1 + oCl n p c)) % 2 =
      ((dot (gWord (K₁ n p) (K₂ n p) (Q n p) (B n p) (Kh n p) (bF n p)
        (wordR₁ (K₁ n p) (K₂ n p) (Q n p) (B n p) (codeCol (L := L n p) (0 : Fin (dimL n c)))
          (colRecsQ (Q n p) (prec n p) (bB n p) (bR n p) (bZ n p) (KM n p) (P n p)
            (colV n p (vN n p (bitsOf n p a) / (2 ^ n * cRTop n p) % 8) Uq')
            (yOf n p (bitsOf n p a) c).1 (yOf n p (bitsOf n p a) c).2.1.1.1)
          (lgC 0) (yOf n p (bitsOf n p a) c).2.1.2.2.2))
        (fun m : Fin (K₁ n p + (K₂ n p + (Kh n p + bF n p))) =>
          a (Fin.castAdd (addrW (J n) (2 ^ n) (cRTop n p)) m))).val : ℤ) ∧
    letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p)
        ((cP n p W c).oT (oR4 n p W E1 + oCl n p c) + 1) % 2 =
      ((dot (gWord (K₁ n p) (K₂ n p) (Q n p) (B n p) (Kh n p) (bF n p)
        (wordR₂ (K₁ n p) (K₂ n p) (Q n p) (B n p)
          (decCol (L := L n p) (K₁ := K₁ n p) (0 : Fin (dimL n c)))
          (colRecsQ (Q n p) (prec n p) (bB n p) (bR n p) (bZ n p) (KM n p) (P n p)
            (colV n p (vN n p (bitsOf n p a) / (2 ^ n * cRTop n p) % 8) Uq')
            (yOf n p (bitsOf n p a) c).1 (yOf n p (bitsOf n p a) c).2.1.1.1)
          (yOf n p (bitsOf n p a) c).2.1.2.2.1.1))
        (fun m : Fin (K₁ n p + (K₂ n p + (Kh n p + bF n p))) =>
          a (Fin.castAdd (addrW (J n) (2 ^ n) (cRTop n p)) m))).val : ℤ) := by
  obtain ⟨cz, S2, T, hsum, -⟩ := col_setup_w n p hR hW hWT hWC Uin U hU a hc hch
  have : NeZero (cP n p W c).k := neZero_dimL n c
  set G := letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set G0 := letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) with hG0
  set b := bitsOf n p a with hb
  have hag : ∀ u < oT2 n p W E1, G u = G0 u := fun u hu => by
    rw [hG, G4_eq n p W E1 Uin a (by have := oT2_le_oR4 n p W E1; omega),
      G3_eq n p W E1 Uin a (by unfold oR3 outPos2; omega), G2_eq n p W E1 Uin a hu]
  obtain ⟨hin, -, -, -, -, -⟩ := oprog_setup_w n p hR hW Uin U hU a
  have hlt : qOf n p b c < cE n p c := Nat.mod_lt _ (cE_pos n p c)
  -- the mask
  have hmask : ∀ (m : ℕ) (hm : m < K₁ n p + (K₂ n p + (Kh n p + bF n p))),
      G m = (((fun m : Fin (K₁ n p + (K₂ n p + (Kh n p + bF n p))) =>
        a (Fin.castAdd (addrW (J n) (2 ^ n) (cRTop n p)) m)) ⟨m, hm⟩).val : ℤ) := by
    intro m hm
    have hm' : m < widthX n p := by unfold widthX Kx; omega
    rw [hag _ (by unfold oT2 widthX Kx; omega), hG0, hin m hm']
    simp only [inOf, dite_eq_left hm']
    rfl
  -- the register fields of the words
  obtain ⟨ht, hlb⟩ := col_reg n p (c := c) (q := qOf n p b c) hlt
  have hrec : ((cP n p W c).Q + 1) * ((cP n p W c).Q + 1) * 2 ^ (cP n p W c).bB ≤
      2 ^ (cP n p W c).K₂ := (ok n p).hrec
  have r1 := ClC.CPar.CIn2.col_par1 S2 T hsum hrec
    (mk := fun m => a (Fin.castAdd (addrW (J n) (2 ^ n) (cRTop n p)) m)) hmask
    (yOf n p b c).2.1.2.2.2 ht
  have r2 := ClC.CPar.CIn2.col_par2 S2 T hsum hrec
    (mk := fun m => a (Fin.castAdd (addrW (J n) (2 ^ n) (cRTop n p)) m)) hmask
    (yOf n p b c).2.1.2.2.1.1 hlb
  exact ⟨r1, r2⟩

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

/-- `Prm.oprog4_val` (FbCirc/ColOracle.lean) at the operator-norm promise `tolW`. -/
theorem oprog4_val_w {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hWT : TermW n p W) (hWR : RowW n p W) (hWC : ColW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (a : Fin (widthX n p) → ZMod 2) :
    letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p) (outPos4 n p W E1) =
      ((oracleBitX n p Uin a).val : ℤ) := by
  obtain ⟨hin, hvN, D, hch, -, -⟩ := oprog_setup_w n p hR hW Uin U hU a
  set G := letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set b := bitsOf n p a with hb
  have hag : ∀ u < oT2 n p W E1, G u = letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) u :=
    fun u hu => by
      rw [hG, G4_eq n p W E1 Uin a (by have := oT2_le_oR4 n p W E1; omega),
        G3_eq n p W E1 Uin a (by unfold oR3 outPos2; omega), G2_eq n p W E1 Uin a hu]
  have h3 : G (outPos3 n p W E1) =
      letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) (outPos3 n p W E1) :=
    G4_eq n p W E1 Uin a (by unfold oR4; omega)
  have hτA : tauA n p a = vN n p b / (2 ^ n * cRTop n p) := by unfold tauA; rw [← hvN]
  have hτ := vN_lt n p D.bit
  have hp1 : G (dT1 n p) = ((vN n p b / (2 ^ n * cRTop n p) / 8 : ℕ) : ℤ) := by
    rw [hag _ (dT_lt n p W E1).1]; exact D.tag1
  have hp2 : G (dT2 n p) = ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) := by
    rw [hag _ (dT_lt n p W E1).2]; exact D.tag2
  have hb1 : 0 ≤ G (dT1 n p) ∧ G (dT1 n p) ≤ 2 ^ Aw n p := by
    rw [hp1]
    have : vN n p b / (2 ^ n * cRTop n p) / 8 ≤ 2 ^ Aw n p :=
      (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hτ.le)
    exact ⟨by positivity, by exact_mod_cast this⟩
  have hb2 : 0 ≤ G (dT2 n p) ∧ G (dT2 n p) ≤ 2 ^ Aw n p := by
    rw [hp2]
    have : vN n p b / (2 ^ n * cRTop n p) % 8 ≤ 2 ^ Aw n p :=
      (Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans hτ.le)
    exact ⟨by positivity, by exact_mod_cast this⟩
  have hfix : IsFix (oprog4 n p W E1 Uin) G (widthX n p) :=
    isFix_letsEval (oprog4_ok n p W E1 Uin) _
  unfold oprog4 at hfix
  have hfC := hfix.left.right
  rw [← oR4_eq n p W E1 Uin] at hfC
  have hS : ∀ c < J n, G (selP4 n p W E1 c) =
      (if G (dT1 n p) = ((c + 1 : ℕ) : ℤ) then 1 else 0) *
        (((if G (dT2 n p) = 0 then 1 else 0) + (if G (dT2 n p) = 4 then 1 else 0)) *
            (G ((cP n p W c).oT (oR4 n p W E1 + oCl n p c)) - G (outPos3 n p W E1)) +
          ((if G (dT2 n p) = 1 then 1 else 0) + (if G (dT2 n p) = 5 then 1 else 0)) *
            (G ((cP n p W c).oT (oR4 n p W E1 + oCl n p c) + 1) - G (outPos3 n p W E1))) :=
    fun c hc => sel4_val n p hW Uin (colsP_fix n p (J n) hfC c hc) hb1 hb2 hc
  rw [hG, fin4_val n p W E1 Uin a, ← hG]
  by_cases hA : (J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
      tauA n p a < 8 ∨ tauA n p a % 8 = 2 ∨ tauA n p a % 8 = 3
  · -- the tags of `oprog3`: the column selection words vanish
    rw [h3, oprog3_val_w n p hR hW hWT hWR Uin U hU a hA]
    have hz : ∀ c ∈ Finset.range (J n), G (selP4 n p W E1 c) = 0 := by
      intro c hc
      have hc' := Finset.mem_range.1 hc
      rw [hS c hc', hp1, hp2]
      rw [hτA] at hA
      rcases hA with h | h | h | h | h | h
      · rw [ite_eq_right (by
          have : (J n + 1) * 8 / 8 ≤ vN n p b / (2 ^ n * cRTop n p) / 8 := Nat.div_le_div_right h
          rw [Nat.mul_div_cancel _ (by norm_num)] at this
          omega), zero_mul]
      · rw [sel_zero _ _ _ _ (by omega) (by omega) (by omega) (by omega), mul_zero]
      · rw [sel_zero _ _ _ _ (by omega) (by omega) (by omega) (by omega), mul_zero]
      · rw [ite_eq_right (by omega), zero_mul]
      · rw [sel_zero _ _ _ _ (by omega) (by omega) (by omega) (by omega), mul_zero]
      · rw [sel_zero _ _ _ _ (by omega) (by omega) (by omega) (by omega), mul_zero]
    rw [Finset.sum_eq_zero hz, add_zero]
    have := ZMod.val_lt (oracleBitX n p Uin a)
    exact Int.emod_eq_of_lt (by positivity) (by omega)
  · -- the column tags
    push Not at hA
    obtain ⟨hA1, h6, h7, hA4, h2', h3'⟩ := hA
    have hf : tauA n p a % 8 = 0 ∨ tauA n p a % 8 = 1 ∨ tauA n p a % 8 = 4 ∨
        tauA n p a % 8 = 5 := by omega
    rw [hτA] at hA1 hA4 hf
    set τ := vN n p b / (2 ^ n * cRTop n p) with hτdef
    have hlJ : τ / 8 ≤ J n := by
      have : τ / 8 < J n + 1 := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
      omega
    set c₀ := τ / 8 - 1 with hc₀
    have hc₀J : c₀ < J n := by omega
    -- the other selection words vanish
    have hz : ∀ c ∈ Finset.range (J n), c ≠ c₀ → G (selP4 n p W E1 c) = 0 := by
      intro c hc hne
      rw [hS c (Finset.mem_range.1 hc), hp1, ite_eq_right (by omega), zero_mul]
    rw [Finset.sum_eq_single c₀ hz (fun h => absurd (Finset.mem_range.2 hc₀J) h)]
    rw [hS c₀ hc₀J, hp1, ite_eq_left (by push_cast; omega), one_mul, hp2]
    -- the oracle bit
    have hτ' : τ < (J n + 1) * 8 := by omega
    unfold oracleBitX oracleOutX oracleN
    dsimp only
    rw [← hvN, dite_eq_left hτ']
    set t : Fin (J n + 1) × Fin 8 := Enum.equiv.symm ⟨τ, hτ'⟩ with ht
    obtain ⟨ht1, ht2⟩ := Enum.equiv_symm_prod (α := Fin (J n + 1)) (β := Fin 8) hτ'
    have ht1' : (t.1 : ℕ) = τ / 8 := ht1
    have ht2' : (t.2 : ℕ) = τ % 8 := ht2
    have hti : t.1 = Fin.ofNat (J n + 1) (c₀ + 1) := by
      apply Fin.ext
      rw [ht1', Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hk : ∀ (k : ℕ) (hk : k < 8), τ % 8 = k → t.2 = ⟨k, hk⟩ := fun k hk h => by
      apply Fin.ext; rw [ht2', h]
    have ht0145 : t.2 = 0 ∨ t.2 = 1 ∨ t.2 = 4 ∨ t.2 = 5 := by
      rcases hf with h | h | h | h
      · exact Or.inl (hk 0 (by norm_num) h)
      · exact Or.inr (Or.inl (hk 1 (by norm_num) h))
      · exact Or.inr (Or.inr (Or.inl (hk 4 (by norm_num) h)))
      · exact Or.inr (Or.inr (Or.inr (hk 5 (by norm_num) h)))
    obtain ⟨Uq', hch', hpath⟩ := desc b hti (J n) (by omega) le_rfl (bStart n p) _ hch
    have CB := col_block_w n p hR hW hWT hWC Uin U hU a hc₀J hch'
    rw [wordX_col Uin b hti ht0145 hpath]
    rcases hf with h | h | h | h
    · rw [colW_1 n p c₀ t.2 _ Uq' (Or.inl (hk 0 (by norm_num) h)), ht2', ← CB.1]
      exact sel_cancel1 _ _ _ _ (Or.inl h)
    · have hne : ¬ (t.2 = 0 ∨ t.2 = 4) := by
        rw [hk 1 (by norm_num) h]; decide
      rw [colW_2 n p c₀ t.2 _ Uq' hne, ht2', ← CB.2]
      exact sel_cancel2 _ _ _ _ (Or.inl h)
    · rw [colW_1 n p c₀ t.2 _ Uq' (Or.inr (hk 4 (by norm_num) h)), ht2', ← CB.1]
      exact sel_cancel1 _ _ _ _ (Or.inr h)
    · have hne : ¬ (t.2 = 0 ∨ t.2 = 4) := by
        rw [hk 5 (by norm_num) h]; decide
      rw [colW_2 n p c₀ t.2 _ Uq' hne, ht2', ← CB.2]
      exact sel_cancel2 _ _ _ _ (Or.inr h)

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

set_option maxHeartbeats 1000000 in
/-- `Prm.colB_in` (FbCirc/ColBit.lean) at the operator-norm promise `tolW`. -/
theorem colB_in_w {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hWT : TermW n p W) (hWC : ColW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (a : Fin (widthX n p) → ZMod 2) {c : ℕ} (hc : c < J n) :
    (∀ ex ∈ colB n p W E1 c (oR4 n p W E1 + oCl n p c),
      ex.AllIn W (letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p))) ∧
    (letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p) (selP4 n p W E1 c)).natAbs ≤
      2 ^ (8 * vC n p + 3) := by
  obtain ⟨hin, hvN, D, hch, -, -⟩ := oprog_setup_w n p hR hW Uin U hU a
  obtain ⟨Uq', hch', -⟩ := desc (t := ((Fin.ofNat (J n + 1) (c + 1)), (0 : Fin 8)))
    (bitsOf n p a) rfl (J n) (by omega) le_rfl (bStart n p) _ hch
  obtain ⟨cz, S2, T, -, R⟩ := col_setup_w n p hR hW hWT hWC Uin U hU a hc hch'
  set G := letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set b := bitsOf n p a with hb
  clear_value G b
  have hag : ∀ u < oT2 n p W E1, G u = letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) u :=
    fun u hu => by
      rw [hG, G4_eq n p W E1 Uin a (by have := oT2_le_oR4 n p W E1; omega),
        G3_eq n p W E1 Uin a (by unfold oR3 outPos2; omega), G2_eq n p W E1 Uin a hu]
  have hτ := vN_lt n p D.bit
  have hp1 : G (dT1 n p) = ((vN n p b / (2 ^ n * cRTop n p) / 8 : ℕ) : ℤ) := by
    rw [hag _ (dT_lt n p W E1).1]; exact D.tag1
  have hp2 : G (dT2 n p) = ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) := by
    rw [hag _ (dT_lt n p W E1).2]; exact D.tag2
  have hb1 : 0 ≤ G (dT1 n p) ∧ G (dT1 n p) ≤ 2 ^ Aw n p := by
    rw [hp1]
    have : vN n p b / (2 ^ n * cRTop n p) / 8 ≤ 2 ^ Aw n p :=
      (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hτ.le)
    exact ⟨by positivity, by exact_mod_cast this⟩
  have hb2 : 0 ≤ G (dT2 n p) ∧ G (dT2 n p) ≤ 2 ^ Aw n p := by
    rw [hp2]
    have : vN n p b / (2 ^ n * cRTop n p) % 8 ≤ 2 ^ Aw n p :=
      (Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans hτ.le)
    exact ⟨by positivity, by exact_mod_cast this⟩
  have hfix : IsFix (oprog4 n p W E1 Uin) G (widthX n p) := by
    rw [hG]; exact isFix_letsEval (oprog4_ok n p W E1 Uin) _
  unfold oprog4 at hfix
  have hfC := hfix.left.right
  rw [← oR4_eq n p W E1 Uin] at hfC
  have hfB := colsP_fix n p (J n) hfC c hc
  -- the bounds of the leaves
  have hAV : 2 ^ Aw n p ≤ 2 ^ (8 * vC n p + 3) := Nat.pow_le_pow_right (by norm_num) (Aw_le_vC n p)
  have h16 := sixteen_le_V n p
  have t1 : (G (dT1 n p)).natAbs ≤ 2 ^ (8 * vC n p + 3) := by
    rw [hp1, Int.natAbs_natCast]
    exact ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hτ.le)).trans hAV
  have t2 : (G (dT2 n p)).natAbs ≤ 2 ^ (8 * vC n p + 3) := by
    rw [hp2, Int.natAbs_natCast]
    exact ((Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans hτ.le)).trans hAV
  have c0 : ((0 : ℤ)).natAbs ≤ 2 ^ (8 * vC n p + 3) := Nat.zero_le _
  have c1 : ((1 : ℤ)).natAbs ≤ 2 ^ (8 * vC n p + 3) := Nat.one_le_two_pow
  have c4 : ((4 : ℤ)).natAbs ≤ 2 ^ (8 * vC n p + 3) := (by norm_num : 4 ≤ 16).trans h16
  have c5 : ((5 : ℤ)).natAbs ≤ 2 ^ (8 * vC n p + 3) := (by norm_num : 5 ≤ 16).trans h16
  have hci : (((c + 1 : ℕ) : ℤ)).natAbs ≤ 2 ^ (8 * vC n p + 3) := by
    rw [Int.natAbs_natCast]; exact (Nat.le_succ_of_le hc).trans (J_le_V n p)
  have hP1 : (G ((cP n p W c).oT (oR4 n p W E1 + oCl n p c))).natAbs ≤ 2 ^ (vC n p * 8) := by
    have := R.tE_bd (u := 0) (by norm_num); rwa [← hG, Nat.add_zero] at this
  have hP2 : (G ((cP n p W c).oT (oR4 n p W E1 + oCl n p c) + 1)).natAbs ≤ 2 ^ (vC n p * 8) := by
    have := R.tE_bd (u := 1) (by norm_num); rwa [← hG] at this
  have hP1' := hP1.trans (V8_le n p)
  have hP2' := hP2.trans (V8_le n p)
  have hO : G (outPos3 n p W E1) = 0 ∨ G (outPos3 n p W E1) = 1 := by
    rw [hG, G4_eq n p W E1 Uin a (by unfold oR4; omega)]
    exact out3_01 n p W E1 Uin a
  have ho : (G (outPos3 n p W E1)).natAbs ≤ 2 ^ (8 * vC n p + 3) := by
    rcases hO with h | h <;> rw [h]
    · exact c0
    · exact c1
  refine ⟨fun ex he => ?_, ?_⟩
  · simp only [colB, List.mem_append, List.mem_singleton] at he
    rcases he with h | h
    · have := R.Col_allIn ex h
      rwa [← hG] at this
    · subst h
      refine allIn_crude (V := 8 * vC n p + 3) (le_trans (by norm_num) (Nat.le_add_left 3 _)) ?_ ?_
      · exact ⟨⟨⟨c1, t1, hci⟩, c1, hci, t1⟩,
          ⟨⟨⟨⟨c1, t2, c0⟩, c1, c0, t2⟩, ⟨c1, t2, c4⟩, c1, c4, t2⟩, hP1', ho⟩,
          ⟨⟨⟨c1, t2, c1⟩, c1, c1, t2⟩, ⟨c1, t2, c5⟩, c1, c5, t2⟩, hP2', ho⟩
      · rw [size_selC]; exact selC_crude n p hWC
  · have hS := sel4_val n p hW Uin hfB hb1 hb2 hc
    show (G (oR4 n p W E1 + oCl n p c + (nCB n p c - 1))).natAbs ≤ _
    rw [hS, V8_eq n p]
    exact (sel_bd_aux hP1 hP2 hO (G (dT1 n p) = ((c + 1 : ℕ) : ℤ)) (G (dT2 n p) = 0)
      (G (dT2 n p) = 4) (G (dT2 n p) = 1) (G (dT2 n p) = 5)).trans (four_le Nat.one_le_two_pow)

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

/-- `Prm.oprog4_lets` (FbCirc/ColBit.lean) at the operator-norm promise `tolW`. -/
theorem oprog4_lets_w {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hQB : ∀ i < J n, (trF n p W E1 i).QB < 2 ^ (W - 1))
    (hbig : 6 * Aw n p + K₁ n p + 9 < W - 1) (hWT : TermW n p W) (hWR : RowW n p W)
    (hJA : (aR n p + 1) * (2 * J n + 10) < W - 1) (hWC : ColW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (a : Fin (widthX n p) → ZMod 2) :
    LetsIn W (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p) := by
  have h3 := oprog3_lets_w n p hR hW hQB hbig hWT hWR hJA Uin U hU a
  set G := letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set G34 := letsEval (oprog3 n p W E1 Uin ++ colsP n p W E1 (oR4 n p W E1) (J n)) (inOf n p a)
    (widthX n p) with hG34
  clear_value G G34
  have hlen : widthX n p + (oprog3 n p W E1 Uin ++ colsP n p W E1 (oR4 n p W E1) (J n)).length =
      oR4 n p W E1 + oCl n p (J n) := by
    rw [List.length_append, colsP_length, oR4_eq n p W E1 Uin]; omega
  have hagC : ∀ u < oR4 n p W E1 + oCl n p (J n), G u = G34 u := fun u hu => by
    rw [hG, hG34]
    unfold oprog4
    rw [letsEval_append, letsEval_lt _ _ _ (by omega)]
  -- the column blocks
  have hCols : ∀ j ≤ J n, ∀ ex ∈ colsP n p W E1 (oR4 n p W E1) j, ex.AllIn W G := by
    intro j
    induction j with
    | zero => intro _ ex h; simp [colsP] at h
    | succ j ih =>
      intro hj ex h
      simp only [colsP, List.mem_append] at h
      rcases h with h | h
      · exact ih (by omega) ex h
      · have := (colB_in_w n p hR hW hWT hWC Uin U hU a (c := j) (by omega)).1 ex h
        rwa [← hG] at this
  -- the final word
  have hfin : (fin4E n p W E1).AllIn W G := by
    have hsel : ∀ c < J n, (G (selP4 n p W E1 c)).natAbs ≤ 2 ^ (8 * vC n p + 3) := fun c hc => by
      have := (colB_in_w n p hR hW hWT hWC Uin U hU a hc).2
      rwa [← hG] at this
    have ho : (G (outPos3 n p W E1)).natAbs ≤ 2 ^ (8 * vC n p + 3) := by
      have h01 := out3_01 n p W E1 Uin a
      rw [hG, G4_eq n p W E1 Uin a (by unfold oR4; omega)]
      rcases h01 with h | h <;> rw [h]
      · exact Nat.zero_le _
      · exact Nat.one_le_two_pow
    have h2c : ((2 : ℤ)).natAbs ≤ 2 ^ (8 * vC n p + 3) := by
      have : 2 ^ 1 ≤ 2 ^ (8 * vC n p + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have hx : (xE4 n p W E1).CBd (fun u => (G u).natAbs) (8 * vC n p + 3) := by
      refine ⟨ho, CBd_sumE fun e he => ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
      exact hsel c (List.mem_range.1 hc)
    exact allIn_crude (le_trans (by norm_num) (Nat.le_add_left 3 _)) ⟨hx, h2c, hx⟩
      (fin4_crude n p hWC)
  unfold oprog4
  rw [LetsIn_append, LetsIn_append]
  refine ⟨⟨h3, ?_⟩, ?_⟩
  · rw [← oR4_eq n p W E1 Uin]
    apply LetsIn_of_fix _ _ _ _ (colsP_ok n p W E1 le_rfl (J n) le_rfl)
    intro j hj
    have hv := colsP_ok n p W E1 le_rfl (J n) le_rfl j hj
    have hjl : j < oCl n p (J n) := by rwa [colsP_length] at hj
    refine allIn_congr hv (fun u hu => ?_) (hCols _ le_rfl _ (List.getElem_mem hj))
    rw [hagC u (by omega), hG34, letsEval_append, ← oR4_eq n p W E1 Uin]
  · rw [List.length_append, colsP_length, ← Nat.add_assoc, ← oR4_eq n p W E1 Uin]
    refine ⟨?_, trivial⟩
    have hok := oprog4_ok n p W E1 Uin
    have hl := oprog4_length n p W E1 Uin
    have hv := hok ((oprog3 n p W E1 Uin).length + oCl n p (J n)) (by omega)
    have e : (oprog4 n p W E1 Uin)[(oprog3 n p W E1 Uin).length + oCl n p (J n)]'(by omega) =
        fin4E n p W E1 := by
      unfold oprog4
      rw [List.getElem_append_right (by rw [List.length_append, colsP_length])]
      simp [colsP_length]
    rw [e, ← Nat.add_assoc, ← oR4_eq n p W E1 Uin] at hv
    exact allIn_congr hv (fun u hu => by rw [hagC u hu, hG34]) hfin

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

/-- `Prm.oracle_bit_circuit4` (FbCirc/ColBit.lean) at the operator-norm promise `tolW`. -/
theorem oracle_bit_circuit4_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p) :
    let P := oprog4 n p (wJ4 n p) (eJ4 n p) Uin
    let C := wcirc (wJ4 n p) (widthX n p) (letsProg (widthX n p) P)
    WF (widthX n p * wJ4 n p) C ∧
      (∀ a : Fin (widthX n p) → ZMod 2,
        (∀ u < widthX n p + P.length,
          Holds (run (inBits (wJ4 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ4 n p) C)
            (wout (wJ4 n p) (widthX n p) (letsProg (widthX n p) P) (letsReg (widthX n p) P u))
            (wJ4 n p) (letsEval P (inOf n p a) (widthX n p) u)) ∧
        Holds (run (inBits (wJ4 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ4 n p) C)
          (wout (wJ4 n p) (widthX n p) (letsProg (widthX n p) P)
            (letsReg (widthX n p) P (outPos4 n p (wJ4 n p) (eJ4 n p))))
          (wJ4 n p) ((oracleBitX n p Uin a).val : ℤ)) ∧
      C.length ≤ 2 + 6 * wJ4 n p ^ 2 * letsSize P := by
  intro P C
  have hok := oprog4_ok n p (wJ4 n p) (eJ4 n p) Uin
  have hW1 : 1 ≤ wJ4 n p := by unfold wJ4; omega
  have hlets : ∀ a : Fin (widthX n p) → ZMod 2, LetsIn (wJ4 n p) P (inOf n p a) (widthX n p) :=
    fun a => oprog4_lets_w n p (wJ4_ranges n p) (wJ4_dec n p) (fun i hi => wJ4_QB n p hi)
      (wJ4_big n p) (wJ4_term n p) (wJ4_row n p).1 (wJ4_row n p).2 (wJ4_col n p) Uin U hU a
  have hspec := fun a => letCirc_spec hW1 hok (inOf n p a) (fun i hi => inOf_range4 n p a hi)
    (hlets a)
  obtain ⟨hwf, -, hlen⟩ := hspec fun _ => 0
  refine ⟨hwf, fun a => ⟨(hspec a).2.1, ?_⟩, hlen⟩
  have hlt : outPos4 n p (wJ4 n p) (eJ4 n p) <
      widthX n p + (oprog4 n p (wJ4 n p) (eJ4 n p) Uin).length := by
    rw [outPos4_eq n p (wJ4 n p) (eJ4 n p) Uin]
    have : 0 < (oprog4 n p (wJ4 n p) (eJ4 n p) Uin).length := by rw [oprog4_length]; omega
    omega
  have h := (hspec a).2.1 _ hlt
  rwa [oprog4_val_w n p (wJ4_ranges n p) (wJ4_dec n p) (wJ4_term n p) (wJ4_row n p).1
    (wJ4_col n p) Uin U hU a] at h

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

/-- `Prm.oracle_bit_circuit_all` (FbCirc/ColBit.lean) at the operator-norm promise `tolW`. -/
theorem oracle_bit_circuit_all_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p) :
    let P := oprog4 n p (wJ4 n p) (eJ4 n p) Uin
    let C := wcirc (wJ4 n p) (widthX n p) (letsProg (widthX n p) P)
    WF (widthX n p * wJ4 n p) C ∧
      (∀ a : Fin (widthX n p) → ZMod 2,
        (∀ u < widthX n p + P.length,
          Holds (run (inBits (wJ4 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ4 n p) C)
            (wout (wJ4 n p) (widthX n p) (letsProg (widthX n p) P) (letsReg (widthX n p) P u))
            (wJ4 n p) (letsEval P (inOf n p a) (widthX n p) u)) ∧
        Holds (run (inBits (wJ4 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ4 n p) C)
          (wout (wJ4 n p) (widthX n p) (letsProg (widthX n p) P)
            (letsReg (widthX n p) P (outPos4 n p (wJ4 n p) (eJ4 n p))))
          (wJ4 n p) ((oracleBitX n p Uin a).val : ℤ)) ∧
      C.length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Tb n p ^ 13 := by
  intro P C
  obtain ⟨h1, h2, h3⟩ := oracle_bit_circuit4_w n p Uin U hU
  exact ⟨h1, h2, h3.trans (oracle_bit_gates4 n p Uin)⟩

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

/-- `Prm.oracle_bit_write` (FbCirc/ColBit.lean) at the operator-norm promise `tolW`. -/
theorem oracle_bit_write_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p) :
    SelC.writeCost (wcirc (wJ4 n p) (widthX n p)
        (letsProg (widthX n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin))) ≤
      2 ^ 41 * (2 ^ n) ^ 4 * Tb n p ^ 14 := by
  obtain ⟨hwf, -, hlen⟩ := oracle_bit_circuit_all_w n p Uin U hU
  have hw := SelC.writeCost_le hwf
  set C := wcirc (wJ4 n p) (widthX n p)
    (letsProg (widthX n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin))
  have hX := widthX_le n p
  have hW4 := wJ4_le n p
  have hn := (Tb_facts n p).1
  have hT := Tb_ge n p
  generalize Tb n p = T at hlen hX hW4 hn hT ⊢
  have hN : (2 ^ n) ^ 4 ≤ 2 ^ (4 * T) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL : C.length ≤ 2 ^ (35 + 17 * T) := by
    refine hlen.trans ?_
    calc 2 ^ 35 * (2 ^ n) ^ 4 * T ^ 13 ≤ 2 ^ 35 * 2 ^ (4 * T) * 2 ^ (13 * T) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hN) (pow_le_two_pow T 13)
      _ = 2 ^ (35 + 17 * T) := by rw [← pow_add, ← pow_add]; ring_nf
  have hk : widthX n p * wJ4 n p ≤ 2 ^ (35 + 17 * T) := by
    calc widthX n p * wJ4 n p ≤ (2 * T ^ 3) * (141 * T ^ 4) := Nat.mul_le_mul hX hW4
      _ = 282 * T ^ 7 := by ring
      _ ≤ 2 ^ 9 * 2 ^ (7 * T) := Nat.mul_le_mul (by norm_num) (pow_le_two_pow T 7)
      _ = 2 ^ (9 + 7 * T) := by rw [← pow_add]
      _ ≤ 2 ^ (35 + 17 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (35 + 17 * T) * 2 < 2 ^ (18 * T) := by
    rw [← pow_succ]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hsz : (widthX n p * wJ4 n p + C.length).size ≤ 18 * T := Nat.size_le.2 (by omega)
  calc SelC.writeCost C ≤ C.length * (2 * (widthX n p * wJ4 n p + C.length).size + 2) := hw
    _ ≤ (2 ^ 35 * (2 ^ n) ^ 4 * T ^ 13) * (64 * T) := Nat.mul_le_mul hlen (by omega)
    _ = 2 ^ 41 * (2 ^ n) ^ 4 * T ^ 14 := by ring

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

/-- `Prm.bitCirc_spec` (CircuitSynthesis.lean) at the operator-norm promise `tolW`. -/
theorem bitCirc_spec_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p) :
    WF (widthX n p * wJ4 n p) (bitCirc n p Uin) ∧
      (bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Tb n p ^ 13 ∧
      SelC.writeCost (bitCirc n p Uin) ≤ 2 ^ 41 * (2 ^ n) ^ 4 * Tb n p ^ 14 ∧
      ∀ a : Fin (widthX n p) → ZMod 2,
        run (bitIn n p a) (widthX n p * wJ4 n p) (bitCirc n p Uin) (bitOut n p Uin) =
          oracleBitX n p Uin a := by
  obtain ⟨h1, h2, h3⟩ := oracle_bit_circuit_all_w n p Uin U hU
  refine ⟨h1, h3, oracle_bit_write_w n p Uin U hU, fun a => ?_⟩
  exact holds_low (h2 a).2 (by unfold wJ4; omega)

end Prm

namespace Prm

open SLC SLC.WExp SelC FbC

variable (n p : ℕ)

/-- `Prm.oracleBitX_eq_run` (CircuitSynthesis.lean) at the operator-norm promise `tolW`. -/
theorem oracleBitX_eq_run_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p) :
    (fun a => run (bitIn n p a) (widthX n p * wJ4 n p) (bitCirc n p Uin) (bitOut n p Uin)) =
      oracleBitX n p Uin :=
  funext (bitCirc_spec_w n p Uin U hU).2.2.2

end Prm

section

open SLC

/-- `oracle_synthesis_circuit` (CircuitSynthesis.lean) at the operator-norm promise `tolW`. -/
theorem oracle_synthesis_circuit_w_exact_queries (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries = 3 * (26 * Prm.J n + 106) ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          SelC.writeCost (Prm.bitCirc n p Uin) ≤ 2 ^ 41 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 14 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        ‖(C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval fun a => run (Prm.bitIn n p a)
                (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
                (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, heq, hCq, hW, hC⟩ := oracle_synthesis_bit_cleanX_w_exact_queries n p
  refine ⟨w₀, eR, C, hCU, heq, hCq, hW, fun U Uin hU => ?_⟩
  rw [Prm.oracleBitX_eq_run_w n p Uin U hU]
  exact ⟨Prm.bitCirc_spec_w n p Uin U hU, hC U Uin hU⟩

/-- Specialization retaining the public query upper bound. -/
theorem oracle_synthesis_circuit_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          SelC.writeCost (Prm.bitCirc n p Uin) ≤ 2 ^ 41 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 14 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        ‖(C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval fun a => run (Prm.bitIn n p a)
                (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
                (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hu, _, h⟩ := oracle_synthesis_circuit_w_exact_queries n p
  exact ⟨w₀, eR, C, hu, h⟩

end

section

open SLC

/-- `oracle_synthesis_circuit_disc` (CircuitSynthesis.lean) at the operator-norm promise `tolW`. -/
theorem oracle_synthesis_circuit_disc_w_exact_queries (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries = 26 * Prm.J n + 106 ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, heq, hCq, hW, hC⟩ := oracle_synthesis_bitX_w_exact_queries n p
  refine ⟨w₀, eR, C, hCU, heq, hCq, hW, fun U Uin hU => ?_⟩
  rw [Prm.oracleBitX_eq_run_w n p Uin U hU]
  obtain ⟨h1, h2, -, h4⟩ := Prm.bitCirc_spec_w n p Uin U hU
  exact ⟨⟨h1, h2, h4⟩, hC U Uin hU⟩

/-- Specialization retaining the public query upper bound. -/
theorem oracle_synthesis_circuit_disc_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hu, _, h⟩ := oracle_synthesis_circuit_disc_w_exact_queries n p
  exact ⟨w₀, eR, C, hu, h⟩

end


section

open SLC

/-- `oracle_synthesis_circuit` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `oracle_synthesis_circuit_w`. -/
theorem oracle_synthesis_circuit_tau (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tauMs n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          SelC.writeCost (Prm.bitCirc n p Uin) ≤ 2 ^ 41 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 14 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        ‖(C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval fun a => run (Prm.bitIn n p a)
                (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
                (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_circuit_w n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin (Prm.tolW_of_tauMs n p hU)⟩

/-- `oracle_synthesis_circuit` with the manuscript's promise: errors at most `τ/(2N)` in each real and imaginary coordinate: from `oracle_synthesis_circuit_w`. -/
theorem oracle_synthesis_circuit_coord_tau (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        ((∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          SelC.writeCost (Prm.bitCirc n p Uin) ≤ 2 ^ 41 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 14 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        ‖(C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval fun a => run (Prm.bitIn n p a)
                (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
                (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_circuit_w n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin (Prm.tolW_of_coord n p _ Uin hU)⟩

/-- `oracle_synthesis_circuit` (promise `tolIn`), as a corollary: from `oracle_synthesis_circuit_w`. -/
theorem oracle_synthesis_circuit_op_of_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolIn n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          SelC.writeCost (Prm.bitCirc n p Uin) ≤ 2 ^ 41 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 14 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        ‖(C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval fun a => run (Prm.bitIn n p a)
                (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
                (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_circuit_w n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin ((hU.trans (Prm.tolIn_le_tolW n p)))⟩

/-- `oracle_synthesis_circuit` (the package's promise `2^{-800(n+p+1)}` entrywise), as a corollary: from `oracle_synthesis_circuit_w`. -/
theorem oracle_synthesis_circuit_of_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        ((∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1)))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          SelC.writeCost (Prm.bitCirc n p Uin) ≤ 2 ^ 41 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 14 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        ‖(C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval fun a => run (Prm.bitIn n p a)
                (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
                (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_circuit_w n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin (Prm.tolW_of_entry n p _ Uin hU)⟩

/-- `oracle_synthesis_circuit_disc` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `oracle_synthesis_circuit_disc_w`. -/
theorem oracle_synthesis_circuit_disc_tau (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tauMs n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_circuit_disc_w n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin (Prm.tolW_of_tauMs n p hU)⟩

/-- `oracle_synthesis_circuit_disc` with the manuscript's promise: errors at most `τ/(2N)` in each real and imaginary coordinate: from `oracle_synthesis_circuit_disc_w`. -/
theorem oracle_synthesis_circuit_disc_coord_tau (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        ((∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_circuit_disc_w n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin (Prm.tolW_of_coord n p _ Uin hU)⟩

/-- `oracle_synthesis_circuit_disc` (promise `tolIn`), as a corollary: from `oracle_synthesis_circuit_disc_w`. -/
theorem oracle_synthesis_circuit_disc_op_of_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolIn n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_circuit_disc_w n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin ((hU.trans (Prm.tolIn_le_tolW n p)))⟩

/-- `oracle_synthesis_circuit_disc` (the package's promise `2^{-800(n+p+1)}` entrywise), as a corollary: from `oracle_synthesis_circuit_disc_w`. -/
theorem oracle_synthesis_circuit_disc_of_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        ((∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1)))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_circuit_disc_w n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin (Prm.tolW_of_entry n p _ Uin hU)⟩

end

section
open SLC

/-- A single pair of deterministic logical circuits for the one-pass and clean/joint
guarantees, with their actual query ratio on the same serialized Boolean oracle. -/
theorem oracle_synthesis_circuit_paired (n p : ℕ) :
    ∃ (w₀₁ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR₁ : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C₁ : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit)
      (w₀₃ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR₃ : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C₃ : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C₃.queries = 3 * C₁.queries ∧
      (C₁.IsUnitary ∧ C₁.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((C₁.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR₁.symm eR₁.symm *
            basisEmb fun u => (u, w₀₁))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p)) ∧
      (C₃.IsUnitary ∧ C₃.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          SelC.writeCost (Prm.bitCirc n p Uin) ≤ 2 ^ 41 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 14 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        ‖(C₃.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR₃.symm eR₃.symm *
              basisEmb (fun u => (u, w₀₃)) -
            basisEmb (fun u => (u, w₀₃)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C₃.eval fun a => run (Prm.bitIn n p a)
                (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
                (Prm.bitOut n p Uin)).submatrix eR₃.symm eR₃.symm *
              basisEmb fun u => (u, w₀₃)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀₃)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p)) := by
  obtain ⟨w₁, e₁, c₁, hu₁, hq₁, h₁⟩ := oracle_synthesis_circuit_disc_w_exact_queries n p
  obtain ⟨w₃, e₃, c₃, hu₃, hq₃, h₃⟩ := oracle_synthesis_circuit_w_exact_queries n p
  exact ⟨w₁, e₁, c₁, w₃, e₃, c₃, by rw [hq₃, hq₁], ⟨hu₁, h₁⟩, hu₃, h₃⟩

end

end LinearQuerySynthesis
