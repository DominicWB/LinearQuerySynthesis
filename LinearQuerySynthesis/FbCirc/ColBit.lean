/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.ColOracle
import LinearQuerySynthesis.FbCirc.RowBit

/-!
# One oracle bit with all the records as one Boolean circuit, at every address

The word sizes `E₄ = size(E₃-sum + 2^{e_C})` (`Prm.eJ4`, with `e_C` the sum of the word-size
conditions of the column blocks, `Prm.eCl`) and `W₄ = 5E₄ + 4` (`Prm.wJ4`) depend on `n` and `p`
only.

* `colB_in`: the words of the column block of every transition are in range, and its selection word
  is at most `2^{8 v_C + 3}`;
* `oprog4_lets`: on **every** address all words of `Prm.oprog4` are in range;
* **`oracle_bit_circuit4`**: for every supplied matrix within `2^{-800(n+p+1)}` of a unitary
  (entrywise), the straight-line Boolean circuit generated from `Prm.oprog4` is well formed, holds
  every program word on every address, and outputs the oracle bit `oracleBitX U_in a` on **every**
  address;
* the number of gates: `eCl_le` (`33 T⁴`), `wJ4_le` (`166 T⁴`), `letsSize_colB_le`
  (`201 N³ T²`), `letsSize_oprog4_le` (`211158 N⁴ T⁵`), `oracle_bit_gates4` (`2^{36} N⁴ T^{13}`), and
  **`oracle_bit_circuit_all`**, the acceptance statement;
* **`oracle_bit_write`**: writing the generated circuit (the binary digits of the wire numbers of
  every gate) costs at most `2^{36} N⁴ T^{13} · (2 size(widthX · W₄ + 2^{36} N⁴ T^{13}) + 2)` bit
  operations.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

/-! ### The range condition -/

theorem size_selC (W E1 c o : ℕ) : (selC n p W E1 c o).size = 63 := by
  simp [selC, kd1, kd2, eqW, geZ, size]

/-- The size of the final word. -/
theorem size_fin4E (W E1 : ℕ) : (fin4E n p W E1).size ≤ 2 * J n + 8 := by
  have hs := FqC.size_sumE_range (n := J n) (c := 0) (f := fun c => var (selP4 n p W E1 c))
    (fun i _ => by simp [size])
  simp only [fin4E, xE4, size]
  omega

omit n p in
theorem sel_bd_aux {P1 P2 O : ℤ} {Y : ℕ} (hP1 : P1.natAbs ≤ Y) (hP2 : P2.natAbs ≤ Y)
    (hO : O = 0 ∨ O = 1) (i0 i1 i2 i3 i4 : Prop) [Decidable i0] [Decidable i1] [Decidable i2]
    [Decidable i3] [Decidable i4] :
    ((if i0 then (1 : ℤ) else 0) * (((if i1 then (1 : ℤ) else 0) + (if i2 then (1 : ℤ) else 0)) *
      (P1 - O) + ((if i3 then (1 : ℤ) else 0) + (if i4 then (1 : ℤ) else 0)) * (P2 - O))).natAbs ≤
      4 * Y + 4 := by
  rcases hO with rfl | rfl <;> split_ifs <;>
    simp only [one_mul, zero_mul, add_zero, zero_add, Int.natAbs_zero, sub_zero] <;> omega

theorem Aw_le_vC : Aw n p ≤ 8 * vC n p + 3 := by unfold vC aC; omega

theorem J_le_V : J n + 1 ≤ 2 ^ (8 * vC n p + 3) := by
  have h1 := J8_lt n p
  have h2 : 2 ^ Aw n p ≤ 2 ^ (8 * vC n p + 3) := Nat.pow_le_pow_right (by norm_num) (Aw_le_vC n p)
  omega

theorem sixteen_le_V : 16 ≤ 2 ^ (8 * vC n p + 3) := by
  have : 2 ^ 4 ≤ 2 ^ (8 * vC n p + 3) := Nat.pow_le_pow_right (by norm_num) (by unfold vC; omega)
  simpa using this

theorem V8_eq : 2 ^ (8 * vC n p + 3) = 8 * 2 ^ (vC n p * 8) := by
  rw [pow_add, Nat.mul_comm 8 (vC n p)]; ring

theorem V8_le : 2 ^ (vC n p * 8) ≤ 2 ^ (8 * vC n p + 3) :=
  Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_comm]; exact Nat.le_add_right _ _)

omit n p in
theorem four_le {Y : ℕ} (h : 1 ≤ Y) : 4 * Y + 4 ≤ 8 * Y := by omega

theorem selC_crude {W : ℕ} (hWC : ColW n p W) : (8 * vC n p + 3) * (63 + 1) < W - 1 := by
  have h := hWC.2.2.2
  have : (8 * vC n p + 3) * (63 + 1) ≤ (8 * vC n p + 3) * (2 * J n + 74) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem fin4_crude {W E1 : ℕ} (hWC : ColW n p W) :
    (8 * vC n p + 3) * ((fin4E n p W E1).size + 1) < W - 1 := by
  have h := hWC.2.2.2
  have := size_fin4E n p W E1
  have : (8 * vC n p + 3) * ((fin4E n p W E1).size + 1) ≤ (8 * vC n p + 3) * (2 * J n + 74) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

set_option maxHeartbeats 1000000 in
/-- **The words of the column block of transition `c` are in range**, and its selection word is
at most `2^{8 v_C + 3}`. -/
theorem colB_in {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hWT : TermW n p W) (hWC : ColW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2) {c : ℕ} (hc : c < J n) :
    (∀ ex ∈ colB n p W E1 c (oR4 n p W E1 + oCl n p c),
      ex.AllIn W (letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p))) ∧
    (letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p) (selP4 n p W E1 c)).natAbs ≤
      2 ^ (8 * vC n p + 3) := by
  obtain ⟨hin, hvN, D, hch, -, -⟩ := oprog_setup n p hR hW Uin U hU a
  obtain ⟨Uq', hch', -⟩ := desc (t := ((Fin.ofNat (J n + 1) (c + 1)), (0 : Fin 8)))
    (bitsOf n p a) rfl (J n) (by omega) le_rfl (bStart n p) _ hch
  obtain ⟨cz, S2, T, -, R⟩ := col_setup n p hR hW hWT hWC Uin U hU a hc hch'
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

/-- **All words of `oprog4` are in range, on every address.** -/
theorem oprog4_lets {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hQB : ∀ i < J n, (trF n p W E1 i).QB < 2 ^ (W - 1))
    (hbig : 6 * Aw n p + K₁ n p + 9 < W - 1) (hWT : TermW n p W) (hWR : RowW n p W)
    (hJA : (aR n p + 1) * (2 * J n + 10) < W - 1) (hWC : ColW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2) :
    LetsIn W (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p) := by
  have h3 := oprog3_lets n p hR hW hQB hbig hWT hWR hJA Uin U hU a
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
      · have := (colB_in n p hR hW hWT hWC Uin U hU a (c := j) (by omega)).1 ex h
        rwa [← hG] at this
  -- the final word
  have hfin : (fin4E n p W E1).AllIn W G := by
    have hsel : ∀ c < J n, (G (selP4 n p W E1 c)).natAbs ≤ 2 ^ (8 * vC n p + 3) := fun c hc => by
      have := (colB_in n p hR hW hWT hWC Uin U hU a hc).2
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

/-! ### The word sizes -/

/-- The sum of the word-size conditions of the column blocks. -/
def eCl : ℕ :=
  vC n p * 20 + (2 * (bR n p + 1) + (prec n p + 3) * (bB n p + 1) + 8) +
    (8 * vC n p + 3) * (2 * J n + 74)

/-- The sum of the static bounds, with all the records. -/
def eSum4 : ℕ := eSum3 n p + 2 ^ eCl n p

/-- The word-size parameter of the oracle bit with all the records. -/
@[irreducible] def eJ4 : ℕ := (eSum4 n p).size

/-- The word size of the oracle bit with all the records. -/
def wJ4 : ℕ := 5 * eJ4 n p + 4

theorem eJ4_eq : eJ4 n p = (eSum4 n p).size := by unfold eJ4; rfl

theorem eSum4_lt : eSum4 n p < 2 ^ eJ4 n p := by rw [eJ4_eq]; exact Nat.lt_size_self _

theorem eSum3_le4 : eSum3 n p ≤ eSum4 n p := by unfold eSum4; exact Nat.le_add_right _ _

theorem eSum_le4 : eSum n p ≤ eSum4 n p := (eSum_le3 n p).trans (eSum3_le4 n p)

theorem wJ4_ranges : ∀ i < J n, (trF n p (wJ4 n p) (eJ4 n p) i).P1.Ranges := fun _ hi =>
  ⟨lt_of_le_of_lt ((Nat.le_add_right _ _).trans ((MbQB_le n p hi _ _).trans (eSum_le4 n p)))
    (eSum4_lt n p), rfl⟩

theorem wJ4_QB {i : ℕ} (hi : i < J n) :
    (trF n p (wJ4 n p) (eJ4 n p) i).QB < 2 ^ (wJ4 n p - 1) := by
  have h1 := lt_of_le_of_lt ((Nat.le_add_left _ _).trans ((MbQB_le n p hi (wJ4 n p) (eJ4 n p)).trans
    (eSum_le4 n p))) (eSum4_lt n p)
  have h2 : 2 ^ eJ4 n p ≤ 2 ^ (wJ4 n p - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by unfold wJ4; omega)
  exact lt_of_lt_of_le h1 h2

theorem lt_eJ4 {x : ℕ} (h : 2 ^ x ≤ eSum4 n p) : x < eJ4 n p :=
  (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (lt_of_le_of_lt h (eSum4_lt n p))

theorem eTm_lt4 : eTm n p < eJ4 n p :=
  lt_eJ4 n p (by
    unfold eSum4 eSum3 eSum2
    exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))

theorem eRw_lt4 : eRw n p < eJ4 n p :=
  lt_eJ4 n p (by unfold eSum4 eSum3; exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

theorem eCl_lt : eCl n p < eJ4 n p := lt_eJ4 n p (by unfold eSum4; exact Nat.le_add_left _ _)

theorem wJ4_big : 6 * Aw n p + K₁ n p + 9 < wJ4 n p - 1 := by
  have h := lt_eJ4 n p (x := 6 * Aw n p + K₁ n p + 10)
    (by have := eSum_le4 n p; unfold eSum at this; omega)
  unfold wJ4; omega

theorem wJ4_dec : 3 * Aw n p + 2 < wJ4 n p - 1 := by have := wJ4_big n p; omega

/-- **The word size meets the conditions of the terminal block.** -/
theorem wJ4_term : TermW n p (wJ4 n p) := by
  have h := eTm_lt4 n p
  have hw : eTm n p < wJ4 n p - 1 := by unfold wJ4; omega
  unfold eTm at hw
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **The word size meets the conditions of the level blocks.** -/
theorem wJ4_row : RowW n p (wJ4 n p) ∧ (aR n p + 1) * (2 * J n + 10) < wJ4 n p - 1 := by
  have h := eRw_lt4 n p
  have hw : eRw n p < wJ4 n p - 1 := by unfold wJ4; omega
  unfold eRw at hw
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩

/-- **The word size meets the conditions of the column blocks.** -/
theorem wJ4_col : ColW n p (wJ4 n p) := by
  have h := eCl_lt n p
  have hw : eCl n p < wJ4 n p - 1 := by unfold wJ4; omega
  unfold eCl at hw
  have hA : aC n p + 4 ≤ vC n p * 20 := by unfold vC; omega
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem inOf_range4 (a : Fin (widthX n p) → ZMod 2) {i : ℕ} (hi : i < widthX n p) :
    InRange (wJ4 n p) (inOf n p a i) := by
  have h2 : (2 : ℤ) ≤ 2 ^ (wJ4 n p - 1) := by
    have : (2 : ℤ) ^ 1 ≤ 2 ^ (wJ4 n p - 1) := pow_le_pow_right₀ (by norm_num) (by unfold wJ4; omega)
    simpa using this
  rw [inOf, dite_eq_left hi]
  have := ZMod.val_lt (a ⟨i, hi⟩)
  have h0 : (0 : ℤ) ≤ ((a ⟨i, hi⟩).val : ℤ) := by positivity
  have h1 : ((a ⟨i, hi⟩).val : ℤ) ≤ 1 := by exact_mod_cast (by omega : (a ⟨i, hi⟩).val ≤ 1)
  constructor <;> linarith

/-! ### The circuit -/

/-- **One oracle bit with all the records as one Boolean circuit, at every address.** For every
supplied matrix within `2^{-800(n+p+1)}` of a unitary entrywise, the circuit generated from
`oprog4` is well formed, holds every word on every address, outputs the oracle bit on **every**
address, and has at most `2 + 6 W² size(program)` gates. -/
theorem oracle_bit_circuit4 (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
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
    fun a => oprog4_lets n p (wJ4_ranges n p) (wJ4_dec n p) (fun i hi => wJ4_QB n p hi)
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
  rwa [oprog4_val n p (wJ4_ranges n p) (wJ4_dec n p) (wJ4_term n p) (wJ4_row n p).1
    (wJ4_col n p) Uin U hU a] at h

/-! ### The number of gates -/

/-- The word exponent of the column blocks is at most `T³ + 32T + 32`. -/
theorem vC_le : vC n p ≤ Tb n p ^ 3 + 32 * Tb n p + 32 := by
  obtain ⟨-, -, -, -, hKM, hK1, hK2, -, -, hprec, hbB, hbZ, hbR, -, -, -⟩ := params_le n p
  obtain ⟨-, hqQ, hbF, hKh⟩ := term_params n p
  have hAw : Aw n p ≤ Tb n p ^ 3 := le_trans (by
    show addrW (J n) (2 ^ n) (cRTop n p) ≤ width n p; unfold width; omega) (width_le n p)
  unfold vC aC eScr
  omega

omit n p in
theorem poly_eCl {T V J pr bB bR : ℕ} (hT : 2000 ≤ T) (hV : V ≤ T ^ 3 + 32 * T + 32) (hJ : J ≤ T)
    (hpr : pr ≤ T) (hbB : bB ≤ T) (hbR : bR ≤ T) :
    V * 20 + (2 * (bR + 1) + (pr + 3) * (bB + 1) + 8) + (8 * V + 3) * (2 * J + 74) ≤
      17 * T ^ 4 := by
  have a1 : (pr + 3) * (bB + 1) ≤ (T + 3) * (T + 1) := Nat.mul_le_mul (by omega) (by omega)
  have a2 : (8 * V + 3) * (2 * J + 74) ≤ (8 * (T ^ 3 + 32 * T + 32) + 3) * (2 * T + 74) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hT2 : 2000 * T ≤ T ^ 2 := by nlinarith
  have hT3 : 2000 * T ^ 2 ≤ T ^ 3 := by
    have : T ^ 3 = T ^ 2 * T := by ring
    rw [this]; nlinarith
  have hT4 : 2000 * T ^ 3 ≤ T ^ 4 := by
    have : T ^ 4 = T ^ 3 * T := by ring
    rw [this]; nlinarith
  have e : (8 * (T ^ 3 + 32 * T + 32) + 3) * (2 * T + 74) =
      16 * T ^ 4 + 592 * T ^ 3 + 512 * T ^ 2 + 19462 * T + 19166 := by ring
  have e2 : (T + 3) * (T + 1) = T ^ 2 + 4 * T + 3 := by ring
  rw [e] at a2
  rw [e2] at a1
  omega

/-- The sum of the word-size conditions of the column blocks is at most `17 T⁴`. -/
theorem eCl_le : eCl n p ≤ 17 * Tb n p ^ 4 := by
  obtain ⟨hJ, -, -, -, -, -, -, -, -, hprec, hbB, -, hbR, -, -, -⟩ := params_le n p
  exact poly_eCl (Tb_ge n p) (vC_le n p) hJ hprec hbB hbR

/-- **The word size with all the records is at most `141 T⁴`.** -/
theorem wJ4_le : wJ4 n p ≤ 141 * Tb n p ^ 4 := by
  have h1 := eCl_le n p
  have hw := wJ3_le n p
  have hT := Tb_ge n p
  set T := Tb n p
  have heJ : eJ3 n p ≤ 28 * T ^ 4 := by unfold wJ3 at hw; omega
  have he : eSum3 n p < 2 ^ (28 * T ^ 4) :=
    lt_of_lt_of_le (eSum3_lt n p) (Nat.pow_le_pow_right (by norm_num) heJ)
  have h2 : 2 ^ eCl n p ≤ 2 ^ (28 * T ^ 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : eSum4 n p < 2 ^ (28 * T ^ 4 + 1) := by
    unfold eSum4; rw [pow_succ]; omega
  have hsz : eJ4 n p ≤ 28 * T ^ 4 + 1 := by rw [eJ4_eq]; exact Nat.size_le.2 h3
  have h9 : 9 ≤ T ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) T)
  unfold wJ4; omega

omit n p in
/-- The number of prefix words of a column-word block. -/
theorem poly_nPre (C : ClC.CPar) {N T : ℕ} (hks : C.k + C.s ≤ N) (hK : C.K ≤ T)
    (hL : C.L + 1 ≤ T) (hN : 1 ≤ N) (hT : 2000 ≤ T) : C.nPre ≤ 18 * (N ^ 2 * T) := by
  simp only [ClC.CPar.nPre, ClC.CPar.oS, ClC.CPar.oE2, ClC.CPar.oE, ClC.CPar.oF, ClC.CPar.oP,
    ClC.CPar.oM, ClC.CPar.oG, ClC.CPar.oU, ClC.CPar.oX, ClC.CPar.oZ, ClC.CPar.oCs, ClC.CPar.oDs,
    ClC.CPar.nA, ClC.CPar.d, ClC.CPar.D, ClC.CPar.nZ]
  have a1 : C.s * (C.s + C.k) ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
  have a2 : C.s * C.K ≤ N * T := Nat.mul_le_mul (by omega) hK
  have a3 : C.L * (C.s + C.k) ≤ T * N := Nat.mul_le_mul (by omega) (by omega)
  have a4 : (C.L + 1) * C.k ≤ T * N := Nat.mul_le_mul hL (by omega)
  have a5 : N * N ≤ N ^ 2 * T := by nlinarith
  have a6 : T * N ≤ N ^ 2 * T := by nlinarith
  have a7 : 6 * N + 27 ≤ T * N := by nlinarith
  have b0 : 0 ≤ C.s * C.k := Nat.zero_le _
  have b1 : 0 ≤ C.L * C.s := Nat.zero_le _
  nlinarith

omit n p in
theorem poly_X (C : ClC.CPar) {N T : ℕ} (hks : C.k + C.s ≤ N) (hL : C.L + 1 ≤ T) (hN : 1 ≤ N)
    (hT : 2000 ≤ T) : 4 * C.s + 3 * C.D + 30 ≤ 4 * (N * T) := by
  have a4 : (C.L + 1) * C.k ≤ T * N := Nat.mul_le_mul hL (by omega)
  have a7 : 4 * N + 30 ≤ T * N := by nlinarith
  simp only [ClC.CPar.D]
  nlinarith

omit n p in
theorem poly_col_rest {T qQ bB bF K : ℕ} (hT : 2000 ≤ T) (hq : qQ ≤ 3 * T + 3) (hb : bB ≤ T)
    (hf : bF ≤ T + 5) (hK : K ≤ 6 * T + 9) :
    2 * ((3 * bB + 8) * (3 * bB + 20)) + 2 * 10 +
      2 * ((qQ + 7) * (3 * qQ + 7) + 15 * (qQ + 2 * bF + 12) + (3 * bF + 8) * (3 * bF + 20) + 2) +
      2 * (7 * K + 7) ≤ 99 * T ^ 2 := by
  obtain ⟨-, b2, b3, b4, b5, -, -, hT2, -⟩ := poly_T hT
  have d1 : (3 * bB + 8) * (3 * bB + 20) ≤ (3 * T + 8) * (3 * T + 20) :=
    Nat.mul_le_mul (by omega) (by omega)
  have d2 : (qQ + 7) * (3 * qQ + 7) ≤ (3 * T + 10) * (9 * T + 16) :=
    Nat.mul_le_mul (by omega) (by omega)
  have d3 : (3 * bF + 8) * (3 * bF + 20) ≤ (3 * T + 23) * (3 * T + 35) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

omit n p in
/-- **The size of a column-word block**: at most `172 N³ T²`. -/
theorem letsSize_Col_poly (C : ClC.CPar) (pq pρ pκ pW pB o : ℕ) {N T : ℕ} (hks : C.k + C.s ≤ N)
    (hK : C.K ≤ T) (hL : C.L + 1 ≤ T) (hN : 1 ≤ N) (hT : 2000 ≤ T) (hq : C.qQ ≤ 3 * T + 3)
    (hb : C.bB ≤ T) (hf : C.bF ≤ T + 5) (hKs : C.K₁ + C.K₂ + C.Kh + C.bF ≤ 6 * T + 9) :
    letsSize (C.Col pq pρ pκ pW pB o) ≤ 172 * (N ^ 3 * T ^ 2) := by
  have h1 := C.letsSize_Col pq pρ pκ pW pB o
  have hR := poly_col_rest hT hq hb hf hKs
  have hprod : C.nPre * (4 * C.s + 3 * C.D + 30) ≤ 72 * (N ^ 3 * T ^ 2) := by
    calc C.nPre * (4 * C.s + 3 * C.D + 30) ≤ 18 * (N ^ 2 * T) * (4 * (N * T)) :=
          Nat.mul_le_mul (poly_nPre C hks hK hL hN hT) (poly_X C hks hL hN hT)
      _ = 72 * (N ^ 3 * T ^ 2) := by ring
  have hT2 : T ^ 2 ≤ N ^ 3 * T ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  omega

/-- **The size of a column block**: at most `173 N³ T²`. -/
theorem letsSize_colB_le (W E1 : ℕ) {c : ℕ} (hc : c < J n) (o : ℕ) :
    letsSize (colB n p W E1 c o) ≤ 173 * ((2 ^ n) ^ 3 * Tb n p ^ 2) := by
  obtain ⟨-, -, -, hKs⟩ := row_params n p
  obtain ⟨-, -, hL, hKM, -, -, -, -, hT⟩ := Tb_facts n p
  obtain ⟨-, hqQ, hbF, -⟩ := term_params n p
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbB, -, -, -, -, -⟩ := params_le n p
  have hk := dimL_le_top n (c := c + 1) (by omega)
  have hks : (cP n p W c).k + (cP n p W c).s ≤ 2 ^ n := hk
  have h := letsSize_Col_poly (cP n p W c) (dL n p c 2) (dL n p c 4) (dT2 n p) (pWc n p W E1 c)
    (pBc n p W E1 c) o hks hKM hL Nat.one_le_two_pow hT hqQ hbB hbF hKs
  unfold colB
  rw [letsSize_append]
  have h2 : letsSize [selC n p W E1 c o] = 63 := by
    simp only [letsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact size_selC n p W E1 c o
  have h1 : 63 ≤ (2 ^ n) ^ 3 * Tb n p ^ 2 := by
    have a : 2000 ≤ Tb n p ^ 2 := le_trans hT (Nat.le_self_pow (by norm_num) _)
    have b : Tb n p ^ 2 ≤ (2 ^ n) ^ 3 * Tb n p ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  omega

/-- The size of the column blocks below `j ≤ J`: at most `j · 173 N³ T²`. -/
theorem letsSize_colsP_le (W E1 o : ℕ) :
    ∀ j ≤ J n, letsSize (colsP n p W E1 o j) ≤ j * (173 * ((2 ^ n) ^ 3 * Tb n p ^ 2))
  | 0, _ => by simp [colsP, letsSize]
  | j + 1, hj => by
    simp only [colsP]
    rw [letsSize_append]
    have h1 := letsSize_colsP_le W E1 o j (by omega)
    have h2 := letsSize_colB_le n p W E1 (c := j) (by omega) (o + oCl n p j)
    rw [Nat.add_mul, one_mul]
    omega

omit n p in
theorem poly_oprog4 {N T J : ℕ} (hN : 1 ≤ N) (hT : 2000 ≤ T) (hJ : J ≤ T) :
    J * (173 * (N ^ 3 * T ^ 2)) + (2 * J + 8) ≤ N ^ 4 * T ^ 5 := by
  have hN4 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN (by norm_num)
  have a1 : J * (173 * (N ^ 3 * T ^ 2)) ≤ 173 * (N ^ 4 * T ^ 3) := by
    calc J * (173 * (N ^ 3 * T ^ 2)) ≤ T * (173 * (N ^ 4 * T ^ 2)) :=
          Nat.mul_le_mul hJ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hN4))
      _ = 173 * (N ^ 4 * T ^ 3) := by ring
  have hT2 : 2000 ≤ T ^ 2 := le_trans hT (Nat.le_self_pow (by norm_num) T)
  have a4 : 200 * (N ^ 4 * T ^ 3) ≤ N ^ 4 * T ^ 5 := by
    have e : N ^ 4 * T ^ 5 = (N ^ 4 * T ^ 3) * T ^ 2 := by ring
    rw [e]
    calc 200 * (N ^ 4 * T ^ 3) = (N ^ 4 * T ^ 3) * 200 := by ring
      _ ≤ (N ^ 4 * T ^ 3) * T ^ 2 := Nat.mul_le_mul_left _ (by omega)
  have a5 : 2 * J + 8 ≤ 27 * (N ^ 4 * T ^ 3) := by
    have h2 : T ≤ T ^ 3 := Nat.le_self_pow (by norm_num) T
    have h3 : T ^ 3 ≤ N ^ 4 * T ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  omega

/-- **The size of the program with all the records**: at most `211158 N⁴ T⁵`. -/
theorem letsSize_oprog4_le (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    letsSize (oprog4 n p W E1 Uin) ≤ 211158 * (2 ^ n) ^ 4 * Tb n p ^ 5 := by
  have h1 := letsSize_oprog3_le n p W E1 Uin
  have h2 := letsSize_colsP_le n p W E1 (oR4 n p W E1) (J n) le_rfl
  have h3 : letsSize [fin4E n p W E1] ≤ 2 * J n + 8 := by
    simp only [letsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact size_fin4E n p W E1
  obtain ⟨-, hJ, -, -, -, -, -, -, hT⟩ := Tb_facts n p
  have h4 := poly_oprog4 (N := 2 ^ n) Nat.one_le_two_pow hT (show J n ≤ Tb n p by omega)
  unfold oprog4
  rw [letsSize_append, letsSize_append]
  have e : 211158 * (2 ^ n) ^ 4 * Tb n p ^ 5 =
      211157 * (2 ^ n) ^ 4 * Tb n p ^ 5 + (2 ^ n) ^ 4 * Tb n p ^ 5 := by ring
  omega

/-- **The number of gates of one oracle bit with all the records**: at most `2^{35} N⁴ T^{13}`,
`N = 2^n`, `T = 2000 (n + p + 1)`. -/
theorem oracle_bit_gates4 (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    2 + 6 * wJ4 n p ^ 2 * letsSize (oprog4 n p (wJ4 n p) (eJ4 n p) Uin) ≤
      2 ^ 35 * (2 ^ n) ^ 4 * Tb n p ^ 13 := by
  have hW := wJ4_le n p
  have hS := letsSize_oprog4_le n p (wJ4 n p) (eJ4 n p) Uin
  set T := Tb n p
  have hT1 : 1 ≤ T := by have := Tb_ge n p; omega
  have hW2 : wJ4 n p ^ 2 ≤ (141 * T ^ 4) ^ 2 := Nat.pow_le_pow_left hW 2
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left 6 hW2) hS
  have e : 6 * (141 * T ^ 4) ^ 2 * (211158 * (2 ^ n) ^ 4 * T ^ 5) =
      25188193188 * ((2 ^ n) ^ 4 * T ^ 13) := by ring
  have e2 : 2 ^ 35 * (2 ^ n) ^ 4 * T ^ 13 = 34359738368 * ((2 ^ n) ^ 4 * T ^ 13) := by
    norm_num; ring
  have h1 : 1 ≤ (2 ^ n) ^ 4 * T ^ 13 := Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

/-- **One oracle bit from a raw address, at every address: the acceptance statement.** For every
input matrix `U_in` within `2^{-800(n+p+1)}` of a unitary (entrywise) there is one generated
Boolean circuit (`wcirc` of `oprog4`, its input wires carrying the address bits, `inBits_inOf_W`)
which is well formed, holds every word on every address, outputs `oracleBitX U_in a` on **every**
address `a` (padding, the permutation tags, the terminal records, the row records and the column
records of every level), and has at most `2^{35} N⁴ T^{13}` gates, `N = 2^n`,
`T = 2000 (n + p + 1)`. -/
theorem oracle_bit_circuit_all (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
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
  obtain ⟨h1, h2, h3⟩ := oracle_bit_circuit4 n p Uin U hU
  exact ⟨h1, h2, h3.trans (oracle_bit_gates4 n p Uin)⟩

/-! ### The cost of writing the circuit -/

/-- The number of address bits is at most `2T³`. -/
theorem widthX_le : widthX n p ≤ 2 * Tb n p ^ 3 := by
  obtain ⟨-, -, -, hKs⟩ := row_params n p
  have hAw : Aw n p ≤ Tb n p ^ 3 := le_trans (by
    show addrW (J n) (2 ^ n) (cRTop n p) ≤ width n p; unfold width; omega) (width_le n p)
  have hT := Tb_ge n p
  have h2 : 2000 * Tb n p ≤ Tb n p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hT
  have h3 : Tb n p ^ 2 ≤ Tb n p ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  show K₁ n p + (K₂ n p + (Kh n p + bF n p)) + Aw n p ≤ _
  omega

omit n p in
theorem pow_le_two_pow (T k : ℕ) : T ^ k ≤ 2 ^ (k * T) := by
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k

/-- **Writing the generated circuit**: the binary digits of the wire numbers of all its gates
(`SelC.writeCost`) cost at most `2^{41} N⁴ T^{14}` bit operations, `N = 2^n`,
`T = 2000 (n + p + 1)`. Every wire number is below `widthX · W₄ + #gates < 2^{18T}`. -/
theorem oracle_bit_write (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    SelC.writeCost (wcirc (wJ4 n p) (widthX n p)
        (letsProg (widthX n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin))) ≤
      2 ^ 41 * (2 ^ n) ^ 4 * Tb n p ^ 14 := by
  obtain ⟨hwf, -, hlen⟩ := oracle_bit_circuit_all n p Uin U hU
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

end LinearQuerySynthesis
