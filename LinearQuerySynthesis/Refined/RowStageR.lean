/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.RowStageO

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The erasure stage of the raw-address circuit: ranges and circuit

* `inp_rangeR`: the input words are in range (they are bits, digits and grid words);
* `pre_allInR`, `sel_allInR`, `fin_allInR`: the words of the program outside the decoders and
  the row-word blocks are in range; the decoders (`DecC.DPar.LIn.Lev_allIn`) and the row-word
  blocks (`RwC.RPar.RIn.Row_allIn`) stay in range by their own bounds;
* **`stage_circuitR`**: the circuit `circR` of the stage computes the values of the stage, with at
  most `2 + 32 W² · size` gates.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrR

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

section Ranges

variable {n p : ℕ}

/-- A word in `[0, 2^k)` with `k ≤ 2 A_q + 12` is in range. -/
theorem inRR {x : ℤ} {k : ℕ} (h0 : 0 ≤ x) (h1 : x < 2 ^ k) (hk : k ≤ 2 * Aq n p + 12) :
    InRange (WR n p) x :=
  AddrP.inRange_of h0 h1.le (pow_lt_pow_right₀ (by norm_num) (by have := WR_big n p; omega))

theorem inRRa {x : ℤ} {k : ℕ} (h : x.natAbs ≤ 2 ^ k) (hk : k ≤ 2 * Aq n p + 12) :
    InRange (WR n p) x := by
  apply CholC.inRange_of_abs
  have h1 : |x| ≤ 2 ^ k := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
  exact lt_of_le_of_lt h1 (pow_lt_pow_right₀ (by norm_num) (by have := WR_big n p; omega))

theorem gridWord_lt (z : BGrid (Prm.L n p) (fieldDeg n)) (t : ℕ) :
    0 ≤ PhaseC.gridWord z t ∧ PhaseC.gridWord z t < 2 ^ estar (Prm.L n p) := by
  unfold PhaseC.gridWord
  split_ifs with h0 h1
  · refine ⟨by positivity, ?_⟩
    exact_mod_cast ZMod.val_lt z.1
  · refine ⟨by positivity, ?_⟩
    have h := ZMod.val_lt (z.2 ⟨(t - 1) / fieldDeg n, PhaseC.dec_lt h1⟩
      ⟨(t - 1) % fieldDeg n, PhaseC.dec_mod h1⟩)
    have hu : ((t - 1) / fieldDeg n) < Prm.L n p := PhaseC.dec_lt h1
    have hu1 : 1 ≤ (t - 1) / fieldDeg n + 1 := Nat.le_add_left 1 _
    have hu2 : (t - 1) / fieldDeg n + 1 ≤ Prm.L n p := hu
    have he : eu (Prm.L n p) ((t - 1) / fieldDeg n + 1) ≤ estar (Prm.L n p) :=
      eu_le_estar hu1 hu2
    have h2 : 2 ^ eu (Prm.L n p) ((t - 1) / fieldDeg n + 1) ≤ 2 ^ estar (Prm.L n p) :=
      Nat.pow_le_pow_right (by norm_num) he
    exact_mod_cast lt_of_lt_of_le h h2
  · exact ⟨le_rfl, by positivity⟩

theorem estar_le : estar (Prm.L n p) ≤ Prm.L n p + 1 := by
  unfold estar
  refine Nat.clog_le_of_le_pow ?_
  have := Nat.lt_two_pow_self (n := Prm.L n p)
  rw [pow_succ]; omega

variable {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

theorem lab_lt (i : ℕ) :
    ((Enum.equiv (lbR a i) : Fin _) : ℕ) < 2 ^ Prm.K₁ n p := by
  have h := (Enum.equiv (lbR a i)).2
  have hc : Enum.card (Fin (Prm.K₁ n p) → ZMod 2) = 2 ^ Prm.K₁ n p := by
    show ∏ u : Fin (Prm.K₁ n p), Enum.card (ZMod 2) = 2 ^ Prm.K₁ n p
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
  exact lt_of_lt_of_eq h hc

/-- **The inputs of the stage are in range.** -/
theorem inp_rangeR (hA : AddrP.Adm n p Uin) {q : ℕ} (hq : q < nIn n p) :
    InRange (WR n p) (GR n p Uin a q) := by
  have hAq := Aq_ge n p
  have hJ := J8_sq (n := n) (p := p)
  have hJ' : ((Prm.J n + 8 : ℕ) : ℤ) < 2 ^ (WR n p - 1) := by
    have : ((Prm.J n + 8 : ℕ) : ℤ) ≤ ((Prm.J n + 8 : ℕ) : ℤ) * ((Prm.J n + 8 : ℕ) : ℤ) := by
      have : (1 : ℤ) ≤ ((Prm.J n + 8 : ℕ) : ℤ) := by push_cast; omega
      nlinarith
    linarith
  by_cases h1 : q < KMr n p
  · rw [GR_mask a h1]
    exact inRR (k := 1) (by positivity) (by
      have := ZMod.val_lt (a ⟨q, by
        have e : KMr n p = AddrP.KM n p := rfl
        show q < AddrP.KM n p + AddrP.AN n p; omega⟩)
      push_cast; omega) (by omega)
  by_cases h2 : q = KMr n p
  · subst h2; rw [GR_valid a hA]
    split_ifs
    · exact inRR (k := 1) (by norm_num) (by norm_num) (by omega)
    · exact inRR (k := 1) (by norm_num) (by norm_num) (by omega)
  by_cases h3 : q = KMr n p + 1
  · subst h3; rw [GR_level a hA]
    have := AddrC.jdv_le (n := n) (p := p) a
    exact AddrP.inRange_of (by positivity) (by exact_mod_cast (show AddrP.jdv n p a ≤ Prm.J n + 8
      by omega)) hJ'
  by_cases h4 : q = KMr n p + 2
  · subst h4; rw [GR_kind a hA]
    have := AddrC.kdv_lt (n := n) (p := p) a
    exact AddrP.inRange_of (by positivity) (by exact_mod_cast (show AddrP.kdv n p a ≤ Prm.J n + 8
      by omega)) hJ'
  -- the words of a level
  have hge : KMr n p + 3 ≤ q := by omega
  set i := (q - (KMr n p + 3)) / nB n p with hi
  set r := (q - (KMr n p + 3)) % nB n p with hr
  have hnB : 0 < nB n p := by unfold nB; omega
  have hq' : q = iB n p i + r := by
    have := Nat.div_add_mod (q - (KMr n p + 3)) (nB n p)
    rw [← hi, ← hr] at this
    unfold iB; rw [Nat.mul_comm i]; omega
  have hrB : r < nB n p := Nat.mod_lt _ hnB
  have hiJ : i < Prm.J n := by
    have h1 : q - (KMr n p + 3) < nB n p * Prm.J n := by
      unfold nIn iB at hq; rw [Nat.mul_comm]; omega
    exact Nat.div_lt_of_lt_mul h1
  rw [hq']
  by_cases r0 : r = 0
  · rw [r0, Nat.add_zero, GR_off a hA hiJ]
    exact inRR (k := Prm.qQ n p) (by positivity) (by exact_mod_cast offR_lt a i) (by omega)
  by_cases r1 : r = 1
  · rw [r1, GR_lab a hA hiJ]
    exact inRR (k := Prm.K₁ n p) (by positivity) (by exact_mod_cast lab_lt a i) (by omega)
  by_cases r2 : r = 2
  · rw [r2, GR_a a hA hiJ]
    have h1 := aR_lt a i
    have h2 := Lk_le n p hiJ
    have h3 : kL n i ≤ 2 ^ Prm.K₁ n p := by nlinarith
    exact inRR (k := Prm.K₁ n p) (by positivity) (by exact_mod_cast (show aR a i < 2 ^ Prm.K₁ n p
      by omega)) (by omega)
  by_cases r3 : r = 3
  · rw [r3, GR_m a hA hiJ]
    have h1 := mR_le a i
    have h2 : Prm.L n p < 2 ^ Prm.L n p := Nat.lt_two_pow_self
    exact inRR (k := Prm.L n p) (by positivity) (by exact_mod_cast (show mR a i < 2 ^ Prm.L n p
      by omega)) (by omega)
  · have hr4 : r - 4 < nZ n p := by unfold nB at hrB; omega
    rw [show iB n p i + r = iB n p i + 4 + (r - 4) by omega, GR_grid a hA hiJ hr4]
    obtain ⟨g0, g1⟩ := gridWord_lt (AddrC.yE n p a i).2.1.1.1 (r - 4)
    have := estar_le (n := n) (p := p)
    exact inRR (k := estar (Prm.L n p)) g0 g1 (by omega)

theorem GR_bit01 (hA : AddrP.Adm n p Uin) {i u : ℕ} (hi : i < Prm.J n) (hu : u < Prm.K₁ n p) :
    0 ≤ GR n p Uin a (oc n p i + u) ∧ GR n p Uin a (oc n p i + u) ≤ 1 := by
  rw [GR_bits a hA hi hu]
  constructor
  · exact Int.emod_nonneg _ (by norm_num)
  · have := Int.emod_lt_of_pos ((((Enum.equiv (lbR a i) : Fin _) : ℕ) : ℤ) /
      2 ^ (Prm.K₁ n p - 1 - u)) (by norm_num : (0 : ℤ) < 2)
    omega

set_option maxHeartbeats 1000000 in
/-- **The words before the decoder are in range.** -/
theorem pre_allInR (hA : AddrP.Adm n p Uin) {i u : ℕ} (hi : i < Prm.J n)
    (hu : u < Prm.K₁ n p + 2) : (preR n p i u).AllIn (WR n p) (GR n p Uin a) := by
  have hAq := Aq_ge n p
  have hWb := WR_big n p
  have h2 : (2 : ℤ) < 2 ^ (WR n p - 1) := by
    calc (2 : ℤ) < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (WR n p - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hlab := GR_lab a hA hi
  have hl0 : 0 ≤ GR n p Uin a (iB n p i + 1) := by rw [hlab]; positivity
  have hl1 : GR n p Uin a (iB n p i + 1) < 2 ^ Prm.K₁ n p := by
    rw [hlab]; exact_mod_cast lab_lt a i
  unfold preR
  split_ifs with h1 h3
  · exact (XC.bitE_spec (x := var (iB n p i + 1)) (inRR hl0 hl1 (by omega)) hl0
      (lt_of_lt_of_le hl1 (pow_le_pow_right₀ (by norm_num) (by omega))) h2 _).2
  · subst h3
    refine sumF_allIn _ _ (fun b hb => ?_) (fun j hj => ?_)
    · obtain ⟨b0, b1⟩ := GR_bit01 a hA hi hb
      have hpi : (2 : ℤ) ^ b < 2 ^ (b + 1) := pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self b)
      have hb1 : GR n p Uin a (oc n p i + b) < 2 ^ 1 := by norm_num; omega
      refine ⟨inRR (by positivity) hpi (by omega), inRR b0 hb1 (by omega), ?_⟩
      show InRange _ (2 ^ b * GR n p Uin a (oc n p i + b))
      exact inRR (by positivity) (by
        calc (2 : ℤ) ^ b * GR n p Uin a (oc n p i + b) ≤ 2 ^ b * 1 :=
              mul_le_mul_of_nonneg_left b1 (by positivity)
          _ < 2 ^ (b + 1) := by rw [pow_succ]; linarith [(by positivity : (0 : ℤ) < 2 ^ b)])
        (show b + 1 ≤ _ by omega)
    · have hb : ∀ b ∈ Finset.range j, 0 ≤ (mul (cst (2 ^ b)) (var (oc n p i + b))).eval
          (GR n p Uin a) ∧ (mul (cst (2 ^ b)) (var (oc n p i + b))).eval (GR n p Uin a) ≤ 2 ^ b :=
        fun b hb => by
          have hb' := Finset.mem_range.1 hb
          obtain ⟨b0, b1⟩ := GR_bit01 a hA hi (show b < Prm.K₁ n p by omega)
          simp only [WExp.eval]
          exact ⟨by positivity, by nlinarith [(by positivity : (0 : ℤ) < 2 ^ b)]⟩
      have hs0 : 0 ≤ ∑ b ∈ Finset.range j, (mul (cst (2 ^ b)) (var (oc n p i + b))).eval
          (GR n p Uin a) := Finset.sum_nonneg fun b hb' => (hb b hb').1
      have hs1 : ∑ b ∈ Finset.range j, (mul (cst (2 ^ b)) (var (oc n p i + b))).eval
          (GR n p Uin a) < 2 ^ j := by
        calc _ ≤ ∑ b ∈ Finset.range j, (2 : ℤ) ^ b := Finset.sum_le_sum fun b hb' => (hb b hb').2
          _ < 2 ^ j := by
            have := geom_sum_mul_of_one_le (x := (2 : ℤ)) (by norm_num) j
            norm_num at this
            linarith
      exact inRR hs0 hs1 (by omega)
  · -- the register number, by the bound machinery
    have hu' : u = Prm.K₁ n p + 1 := by omega
    subst hu'
    set B : ℕ → ℕ := fun v => (GR n p Uin a v).natAbs with hB
    set R : ℕ := 2 ^ (Aq n p + 2) with hR
    have hLk := Lk_le n p hi
    have hk1 := kL_pos n i
    have hcW := cWBr_le n p
    have hcWK : cWBr n p * 2 ^ Prm.K₁ n p ≤ 2 ^ Aq n p := by
      unfold cWBr; rw [← pow_add]; exact pow_Aq n p (by omega)
    have hAR : 2 ^ Aq n p ≤ R := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hAR2 : 2 * 2 ^ Aq n p ≤ R := by
      rw [hR, show Aq n p + 2 = (Aq n p + 1) + 1 by omega, pow_succ, pow_succ]; omega
    set P := 2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) with hP
    have hcWP : cWBr n p = 2 * (P * 2 ^ Prm.K₁ n p) := by
      unfold cWBr; rw [hP, ← pow_add, ← pow_succ']; congr 1; ring
    have hqP : 2 ^ Prm.qQ n p ≤ P := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hK1 : 1 ≤ 2 ^ Prm.K₁ n p := Nat.one_le_two_pow
    have hPK : P ≤ P * 2 ^ Prm.K₁ n p := Nat.le_mul_of_pos_right _ (by omega)
    -- the leaves
    have hK1R : 2 ^ Prm.K₁ n p ≤ R := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hk2 : kL n i ≤ 2 ^ Prm.K₁ n p := by nlinarith
    have hL2 : Prm.L n p ≤ 2 ^ Prm.K₁ n p := by nlinarith
    have hqR : 2 ^ Prm.qQ n p ≤ R := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hAR4 : 4 * 2 ^ Aq n p = R := by
      rw [hR, pow_add]; ring
    have bm : Bd B (var (iB n p i + 3)) (Prm.L n p) R := by
      refine Bd.var ?_ (by omega)
      show (GR n p Uin a (iB n p i + 3)).natAbs ≤ _
      rw [GR_m a hA hi, Int.natAbs_natCast]; exact mR_le a i
    have bk : Bd B (cst (kL n i : ℤ)) (kL n i) R := Bd.cst (by simp) (by omega)
    have ba : Bd B (var (iB n p i + 2)) (kL n i) R := by
      refine Bd.var ?_ (by omega)
      show (GR n p Uin a (iB n p i + 2)).natAbs ≤ _
      rw [GR_a a hA hi, Int.natAbs_natCast]; exact (aR_lt a i).le
    have hLk1 : Prm.L n p * kL n i + kL n i = (Prm.L n p + 1) * kL n i := by ring
    have bmk := Bd.mul bm bk (by
      have : Prm.L n p * kL n i ≤ (Prm.L n p + 1) * kL n i := Nat.mul_le_mul_right _ (by omega)
      omega)
    have bmka := Bd.add bmk ba (by omega)
    have bc := Bd.cst (B := B) (c := (cWBr n p : ℤ)) (V := cWBr n p) (R := R) (by simp) (by omega)
    have hprod : cWBr n p * (Prm.L n p * kL n i + kL n i) ≤ 2 ^ Aq n p := by
      rw [hLk1]
      exact (Nat.mul_le_mul_left _ hLk).trans hcWK
    have b1 := Bd.mul bc bmka (by omega)
    have b2c := Bd.cst (B := B) (c := 2) (V := 2) (R := R) (by simp) (by omega)
    have boff : Bd B (var (iB n p i)) (2 ^ Prm.qQ n p) R := by
      refine Bd.var ?_ hqR
      show (GR n p Uin a (iB n p i)).natAbs ≤ _
      rw [GR_off a hA hi, Int.natAbs_natCast]; exact (offR_lt a i).le
    have bP := Bd.cst (B := B) (c := ((2 : ℤ) ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p)))
      (V := P) (R := R) (by rw [hP]; simp) (by omega)
    have bN : Bd B (var (oc n p i + Prm.K₁ n p)) (2 ^ Prm.K₁ n p) R := by
      refine Bd.var ?_ hK1R
      show (GR n p Uin a (oc n p i + Prm.K₁ n p)).natAbs ≤ _
      rw [GR_NN a hA hi, Int.natAbs_natCast]; exact (bitsNat_lt _).le
    have bPN := Bd.mul bP bN (by omega)
    have bsum := Bd.add boff bPN (by omega)
    have b2 := Bd.mul b2c bsum (by omega)
    have bt := Bd.add b1 b2 (by omega)
    apply allIn_nat
    have h := bt.2
    have hRW : ((R : ℕ) : ℤ) < 2 ^ (WR n p - 1) := by
      rw [hR]; push_cast
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    exact lt_of_le_of_lt (by exact_mod_cast h) hRW

/-- The masked bit sums are at most the number of bits. -/
theorem bsum_natAbs_le {G : ℕ → ℤ} {v pp K : ℕ} (hm : ∀ m < K, G (pp + m) = 0 ∨ G (pp + m) = 1) :
    (TmC.TPar.bsum G v pp K).natAbs ≤ K := by
  unfold TmC.TPar.bsum
  have h : ∀ m ∈ Finset.range K, |((v / 2 ^ m % 2 : ℕ) : ℤ) * G (pp + m)| ≤ 1 := by
    intro m hm'
    have hm'' := Finset.mem_range.1 hm'
    have hb := Nat.mod_lt (v / 2 ^ m) (show 0 < 2 by norm_num)
    have h0 : (0 : ℤ) ≤ ((v / 2 ^ m % 2 : ℕ) : ℤ) := by positivity
    have h1 : ((v / 2 ^ m % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (by omega : v / 2 ^ m % 2 ≤ 1)
    rcases hm m hm'' with h | h
    · rw [h, mul_zero, abs_zero]; norm_num
    · rw [h, mul_one, abs_of_nonneg h0]; exact h1
  have := Finset.abs_sum_le_sum_abs (fun m => ((v / 2 ^ m % 2 : ℕ) : ℤ) * G (pp + m))
    (Finset.range K)
  have h2 := Finset.sum_le_sum h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
  have h3 : |∑ m ∈ Finset.range K, ((v / 2 ^ m % 2 : ℕ) : ℤ) * G (pp + m)| ≤ K := le_trans this h2
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  omega

/-- The mask bits are `0` or `1`. -/
theorem mask01 {pp K : ℕ} (h : pp + K ≤ Prm.K₁ n p + (Prm.K₂ n p + (Prm.Kh n p + Prm.bF n p))) :
    ∀ m < K, GR n p Uin a (pp + m) = 0 ∨ GR n p Uin a (pp + m) = 1 := fun m hm => by
  have hKW : Prm.KW n p = Prm.K₂ n p + (Prm.Kh n p + Prm.bF n p) := rfl
  rw [mask_eq a (pp + m) (by omega)]
  have := ZMod.val_lt (AddrS.maskOf n p a ⟨pp + m, by omega⟩)
  omega

/-- A masked sum of four fields is at most the mask width. -/
theorem bsum4 (v₁ v₂ v₃ v₄ : ℕ) :
    (TmC.TPar.bsum (GR n p Uin a) v₁ 0 (Prm.K₁ n p) +
      TmC.TPar.bsum (GR n p Uin a) v₂ (Prm.K₁ n p) (Prm.K₂ n p) +
      TmC.TPar.bsum (GR n p Uin a) v₃ (Prm.K₁ n p + Prm.K₂ n p) (Prm.Kh n p) +
      TmC.TPar.bsum (GR n p Uin a) v₄ (Prm.K₁ n p + Prm.K₂ n p + Prm.Kh n p) (Prm.bF n p)).natAbs ≤
      Prm.K₁ n p + Prm.K₂ n p + Prm.Kh n p + Prm.bF n p := by
  have h1 := bsum_natAbs_le (G := GR n p Uin a) (v := v₁)
    (mask01 a (pp := 0) (K := Prm.K₁ n p) (by omega))
  have h2 := bsum_natAbs_le (G := GR n p Uin a) (v := v₂)
    (mask01 a (pp := Prm.K₁ n p) (K := Prm.K₂ n p) (by omega))
  have h3 := bsum_natAbs_le (G := GR n p Uin a) (v := v₃)
    (mask01 a (pp := Prm.K₁ n p + Prm.K₂ n p) (K := Prm.Kh n p) (by omega))
  have h4 := bsum_natAbs_le (G := GR n p Uin a) (v := v₄)
    (mask01 a (pp := Prm.K₁ n p + Prm.K₂ n p + Prm.Kh n p) (K := Prm.bF n p) (by omega))
  have e1 := Int.natAbs_add_le (TmC.TPar.bsum (GR n p Uin a) v₁ 0 (Prm.K₁ n p) +
    TmC.TPar.bsum (GR n p Uin a) v₂ (Prm.K₁ n p) (Prm.K₂ n p) +
    TmC.TPar.bsum (GR n p Uin a) v₃ (Prm.K₁ n p + Prm.K₂ n p) (Prm.Kh n p))
    (TmC.TPar.bsum (GR n p Uin a) v₄ (Prm.K₁ n p + Prm.K₂ n p + Prm.Kh n p) (Prm.bF n p))
  have e2 := Int.natAbs_add_le (TmC.TPar.bsum (GR n p Uin a) v₁ 0 (Prm.K₁ n p) +
    TmC.TPar.bsum (GR n p Uin a) v₂ (Prm.K₁ n p) (Prm.K₂ n p))
    (TmC.TPar.bsum (GR n p Uin a) v₃ (Prm.K₁ n p + Prm.K₂ n p) (Prm.Kh n p))
  have e3 := Int.natAbs_add_le (TmC.TPar.bsum (GR n p Uin a) v₁ 0 (Prm.K₁ n p))
    (TmC.TPar.bsum (GR n p Uin a) v₂ (Prm.K₁ n p) (Prm.K₂ n p))
  omega

theorem Kt_le : Prm.K₁ n p + Prm.K₂ n p + Prm.Kh n p + Prm.bF n p ≤ 2 ^ (Aq n p + 1) := by
  have hAq := Aq_ge n p
  have hKh : Prm.Kh n p ≤ Prm.qQ n p := by
    unfold Prm.Kh
    refine Nat.clog_le_of_le_pow ?_
    have : 1 ≤ Prm.qQ n p := by unfold Prm.qQ; omega
    have := Nat.lt_two_pow_self (n := Prm.qQ n p)
    omega
  have hbF : Prm.bF n p ≤ Prm.qQ n p := by unfold Prm.bF Prm.qQ Prm.D; omega
  have h := Nat.lt_two_pow_self (n := Aq n p)
  rw [pow_succ]
  omega

/-- The parity words of the block of level `i + 1`. -/
theorem par_bd (hA : AddrP.Adm n p Uin) {i u : ℕ} (hi : i < Prm.J n) (hu : u < 2) :
    (GR n p Uin a ((rP n p (WR n p) i).oP (oRw n p i) + u)).natAbs ≤ 2 ^ (Aq n p + 1) := by
  have S := row_RIn a hA hi
  obtain ⟨x₁, V⟩ := row_valid a i (WR n p)
  refine le_trans ?_ (Kt_le (n := n) (p := p))
  rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
  · rw [Nat.add_zero, S.row1_parity V.hx₁ V.hsel (V.hFQ _ V.hx₁)]
    exact bsum4 a _ _ _ _
  · rw [S.row2_parity V.hm2 (V.hFQ _ S.x2_lt)]
    have h := bsum4 (Uin := Uin) a 0 (TermS.recIdx (rP n p (WR n p) i).Q (rP n p (WR n p) i).B
      (RwC.RPar.FN (rP n p (WR n p) i) (qR a i) (m0R a i) (okR a i) (uR a i)
        (RwC.RPar.x2N (rP n p (WR n p) i) (qR a i)))
      (RwC.RPar.FN (rP n p (WR n p) i) (qR a i) (m0R a i) (okR a i) (uR a i)
        (RwC.RPar.x2N (rP n p (WR n p) i) (qR a i) + 1) -
        RwC.RPar.FN (rP n p (WR n p) i) (qR a i) (m0R a i) (okR a i) (uR a i)
          (RwC.RPar.x2N (rP n p (WR n p) i) (qR a i))) 0)
      (flagH (RwC.RPar.FN (rP n p (WR n p) i) (qR a i) (m0R a i) (okR a i) (uR a i)
        (RwC.RPar.x2N (rP n p (WR n p) i) (qR a i) + 1) -
        RwC.RPar.FN (rP n p (WR n p) i) (qR a i) (m0R a i) (okR a i) (uR a i)
          (RwC.RPar.x2N (rP n p (WR n p) i) (qR a i))))
      (flagRes (Prm.bF n p) (RwC.RPar.FN (rP n p (WR n p) i) (qR a i) (m0R a i) (okR a i) (uR a i)
        (RwC.RPar.x2N (rP n p (WR n p) i) (qR a i) + 1) -
        RwC.RPar.FN (rP n p (WR n p) i) (qR a i) (m0R a i) (okR a i) (uR a i)
          (RwC.RPar.x2N (rP n p (WR n p) i) (qR a i))))
    rw [Prm.bsum_zero, zero_add] at h
    exact h

/-- The selection word of level `i + 1` is at most `2^{A_q + 2}`. -/
theorem sel_bd (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (GR n p Uin a (pSel n p i)).natAbs ≤ 2 ^ (Aq n p + 3) := by
  have h0 := par_bd a hA hi (u := 0) (by norm_num)
  have h1 := par_bd a hA hi (u := 1) (by norm_num)
  rw [Nat.add_zero] at h0
  rw [GR_selv a hA hi]
  have i01 : ∀ (c : Prop) [Decidable c], ((if c then (1 : ℤ) else 0)).natAbs ≤ 1 := by
    intro c _; split_ifs <;> simp
  have mb : ∀ (x y : ℤ) (k : ℕ), x.natAbs ≤ 1 → y.natAbs ≤ 2 ^ k → (x * y).natAbs ≤ 2 ^ k := by
    intro x y k hx hy
    rw [Int.natAbs_mul]
    calc x.natAbs * y.natAbs ≤ 1 * 2 ^ k := Nat.mul_le_mul hx hy
      _ = 2 ^ k := by ring
  rw [Int.natAbs_mul]
  refine (Nat.mul_le_mul (i01 _) ((Int.natAbs_add_le _ _).trans (Nat.add_le_add
    (mb _ _ _ (i01 _) h0) (mb _ _ _ (i01 _) h1)))).trans ?_
  rw [pow_succ 2 (Aq n p + 2), pow_succ 2 (Aq n p + 1)]; omega

set_option maxHeartbeats 2000000 in
/-- **The selection word of level `i + 1` is in range.** -/
theorem sel_allInR (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (selR n p (WR n p) i).AllIn (WR n p) (GR n p Uin a) := by
  have hJ := J8_sq (n := n) (p := p)
  have hj := AddrC.jdv_le (n := n) (p := p) a
  have hk := AddrC.kdv_lt (n := n) (p := p) a
  have hl := GR_level a hA
  have hκ := GR_kind a hA
  have hX1 : (1 : ℤ) ≤ ((Prm.J n + 8 : ℕ) : ℤ) := by push_cast; omega
  have l0 : 0 ≤ GR n p Uin a (KMr n p + 1) := by rw [hl]; positivity
  have l1 : GR n p Uin a (KMr n p + 1) ≤ ((Prm.J n + 8 : ℕ) : ℤ) := by
    rw [hl]; exact_mod_cast (show AddrP.jdv n p a ≤ Prm.J n + 8 by omega)
  have k0 : 0 ≤ GR n p Uin a (KMr n p + 2) := by rw [hκ]; positivity
  have k1 : GR n p Uin a (KMr n p + 2) ≤ ((Prm.J n + 8 : ℕ) : ℤ) := by
    rw [hκ]; exact_mod_cast (show AddrP.kdv n p a ≤ Prm.J n + 8 by omega)
  have hJ8 : ((Prm.J n + 8 : ℕ) : ℤ) = (Prm.J n : ℤ) + 8 := by push_cast; ring
  obtain ⟨e1, a1⟩ := AddrC.eqE_vc (W := WR n p) (c := ((i + 1 : ℕ) : ℤ)) l0 l1 (by positivity)
    (by exact_mod_cast (show i + 1 ≤ Prm.J n + 8 by omega)) hX1 hJ
  obtain ⟨e2, a2⟩ := AddrC.eqE_vc (W := WR n p) (c := 2) k0 k1 (by norm_num) (by rw [hJ8]; omega)
    hX1 hJ
  obtain ⟨e3, a3⟩ := AddrC.eqE_vc (W := WR n p) (c := 3) k0 k1 (by norm_num) (by rw [hJ8]; omega)
    hX1 hJ
  have h0 := par_bd a hA hi (u := 0) (by norm_num)
  have h1 := par_bd a hA hi (u := 1) (by norm_num)
  rw [Nat.add_zero] at h0
  have r : ∀ (x : ℤ) (k : ℕ), x.natAbs ≤ 2 ^ k → k ≤ Aq n p + 3 → InRange (WR n p) x :=
    fun x k hx hk => inRRa hx (by omega)
  have i01 : ∀ (c : Prop) [Decidable c], ((if c then (1 : ℤ) else 0)).natAbs ≤ 1 := by
    intro c _; split_ifs <;> simp
  have mb : ∀ (x y : ℤ) (k : ℕ), x.natAbs ≤ 1 → y.natAbs ≤ 2 ^ k → (x * y).natAbs ≤ 2 ^ k := by
    intro x y k hx hy
    rw [Int.natAbs_mul]
    calc x.natAbs * y.natAbs ≤ 1 * 2 ^ k := Nat.mul_le_mul hx hy
      _ = 2 ^ k := by ring
  have hs : ((if (GR n p Uin a (KMr n p + 2)) = 2 then (1 : ℤ) else 0) *
      GR n p Uin a ((rP n p (WR n p) i).oP (oRw n p i)) +
      (if (GR n p Uin a (KMr n p + 2)) = 3 then (1 : ℤ) else 0) *
      GR n p Uin a ((rP n p (WR n p) i).oP (oRw n p i) + 1)).natAbs ≤ 2 ^ (Aq n p + 2) := by
    refine (Int.natAbs_add_le _ _).trans ?_
    refine (Nat.add_le_add (mb _ _ _ (i01 _) h0) (mb _ _ _ (i01 _) h1)).trans ?_
    rw [pow_succ 2 (Aq n p + 1)]; omega
  simp only [selR, kd2, kd3, WExp.AllIn, WExp.eval]
  rw [e1, e2, e3]
  refine ⟨a1, ⟨⟨a2, r _ (Aq n p + 1) h0 (by omega),
      r _ (Aq n p + 1) (mb _ _ _ (i01 _) h0) (by omega)⟩,
    ⟨a3, r _ (Aq n p + 1) h1 (by omega), r _ (Aq n p + 1) (mb _ _ _ (i01 _) h1) (by omega)⟩,
    r _ (Aq n p + 2) hs (by omega)⟩, r _ (Aq n p + 2) (mb _ _ _ (i01 _) hs) (by omega)⟩

set_option maxHeartbeats 2000000 in
/-- **The output word is in range.** -/
theorem fin_allInR (hA : AddrP.Adm n p Uin) : (finR n p).AllIn (WR n p) (GR n p Uin a) := by
  have hWb := WR_big n p
  have hWg := WR_ge n p
  have hJp : Prm.J n < 2 ^ Prm.J n := Nat.lt_two_pow_self
  have hval : GR n p Uin a (KMr n p) = 0 ∨ GR n p Uin a (KMr n p) = 1 := by
    rw [GR_valid a hA]; split_ifs <;> simp
  have hs : ∀ j ≤ Prm.J n, (∑ i ∈ Finset.range j, GR n p Uin a (pSel n p i)).natAbs ≤
      j * 2 ^ (Aq n p + 3) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      refine (Int.natAbs_add_le _ _).trans ?_
      have := ih (by omega)
      have := sel_bd a hA (i := j) (by omega)
      rw [Nat.succ_mul]; omega
  have hJb : Prm.J n * 2 ^ (Aq n p + 3) ≤ 2 ^ (Prm.J n + (Aq n p + 3)) := by
    have := Nat.mul_le_mul_right (2 ^ (Aq n p + 3)) hJp.le
    rwa [← pow_add] at this
  have hJW : Prm.J n + (Aq n p + 3) < WR n p - 1 := by
    have h2 : 26 * tD n p ≤ tD n p * (11 * Prm.L n p + 26) := by nlinarith
    have h3 : tD n p = 2 * Aq n p + 2 := rfl
    omega
  have hr : ∀ j ≤ Prm.J n, InRange (WR n p) (∑ i ∈ Finset.range j, GR n p Uin a (pSel n p i)) :=
    fun j hj => by
      apply CholC.inRange_of_abs
      have h1 : |∑ i ∈ Finset.range j, GR n p Uin a (pSel n p i)| ≤ 2 ^ (Prm.J n + (Aq n p + 3)) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast (hs j hj).trans ((Nat.mul_le_mul_right _ hj).trans hJb)
      exact lt_of_le_of_lt h1 (pow_lt_pow_right₀ (by norm_num) hJW)
  have hr' : ∀ j ≤ Prm.J n, InRange (WR n p)
      (∑ i ∈ Finset.range j, (var (pSel n p i)).eval (GR n p Uin a)) := hr
  refine ⟨inp_rangeR a hA (by have := nIn_ge n p; omega),
    sumF_allIn _ _ (fun i hi => inRRa (sel_bd a hA hi) (by omega)) hr', ?_⟩
  rw [sumF_eval]
  show InRange _ (GR n p Uin a (KMr n p) * ∑ i ∈ Finset.range (Prm.J n), GR n p Uin a (pSel n p i))
  rcases hval with h0 | h1
  · rw [h0, zero_mul]; exact XC.inRange_zero
  · rw [h1, one_mul]; exact hr _ le_rfl

theorem mem_blksR {W : ℕ} {e : WExp} : ∀ j, e ∈ blksR n p W j → ∃ i < j, e ∈ blkR n p W i
  | 0, h => by simp [blksR] at h
  | j + 1, h => by
    simp only [blksR, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i, hi, hm⟩ := mem_blksR j h
      exact ⟨i, by omega, hm⟩
    · exact ⟨j, by omega, h⟩

/-- **Every entry of the erasure stage is in range.** -/
theorem allIn_R (hA : AddrP.Adm n p Uin) :
    ∀ y ∈ progR n p, y.AllIn (WR n p) (GR n p Uin a) ∧ y.Pre (GR n p Uin a) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  refine ⟨?_, trivial⟩
  show x.AllIn (WR n p) (GR n p Uin a)
  simp only [progW, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · obtain ⟨i, hi, hm⟩ := mem_blksR (n := n) (p := p) _ hx
    simp only [blkR, List.mem_append, List.mem_ofFn, List.mem_singleton] at hm
    rcases hm with ⟨u, rfl⟩ | hm | hm | rfl
    · exact pre_allInR a hA hi u.2
    · exact (dec_LIn a hA hi).Lev_allIn (Rl_lt hi) x hm
    · have S := row_RIn a hA hi
      obtain ⟨x₁, V⟩ := row_valid a i (WR n p)
      have hAq := Aq_ge n p
      refine S.Row_allIn V (by show Aq n p + 1 ≤ tD n p; unfold tD; omega)
        (by show tD n p * (11 * Prm.L n p + 26) < WR n p - 1; unfold WR; omega)
        ?_ ?_ ?_ x hm
      · show Prm.K₁ n p + Prm.K₂ n p + Prm.Kh n p + Prm.bF n p ≤ 2 ^ tD n p
        exact (Kt_le (n := n) (p := p)).trans (Nat.pow_le_pow_right (by norm_num) (by unfold tD; omega))
      · show Prm.bF n p ≤ tD n p
        have : Prm.bF n p ≤ Prm.qQ n p := by unfold Prm.bF Prm.qQ Prm.D; omega
        unfold tD; omega
      · intro m hm'
        rcases mask01 a (pp := 0) (K := Prm.K₁ n p + Prm.K₂ n p + Prm.Kh n p + Prm.bF n p)
          (by omega) m hm' with h | h
        · rw [zero_add] at h; rw [h]; simp
        · rw [zero_add] at h; rw [h]; simp
    · exact sel_allInR a hA hi
  · exact fin_allInR a hA

end Ranges

/-! ### The circuit of the stage -/

section Circuit

variable (n p : ℕ)

/-- **The circuit of the erasure stage** (independent of the input matrix). -/
def circR : List Gt := xwcirc (WR n p) (nIn n p) (xletsProg (nIn n p) (progR n p))

/-- The output word of variable `u`. -/
def outWR (u : ℕ) : List ℕ :=
  xwout (WR n p) (nIn n p) (xletsProg (nIn n p) (progR n p)) (xletsReg (nIn n p) (progR n p) u)

variable {n p} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- **The circuit of the erasure stage computes its values.** -/
theorem stage_circuitR (hA : AddrP.Adm n p Uin) :
    WF (nIn n p * WR n p) (circR n p) ∧
      (∀ u < nIn n p + (progR n p).length,
        Holds (run (inBits (WR n p) (nIn n p) (GR n p Uin a)) (nIn n p * WR n p) (circR n p))
          (outWR n p u) (WR n p) (GR n p Uin a u)) ∧
      (∀ u < nIn n p + (progR n p).length,
        Below (nIn n p * WR n p + (circR n p).length) (outWR n p u)) ∧
      (circR n p).length ≤ 2 + 32 * WR n p ^ 2 * xletsSize (progR n p) := by
  have hW : 1 ≤ WR n p := by have := WR_ge n p; omega
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW (progR_ok n p) (x := GR n p Uin a) (fun _ _ => rfl)
    (fun u hu => inp_rangeR a hA hu) (GR_fix a) (allIn_R a hA)
  exact ⟨c1, c2, xletCirc_below hW (progR_ok n p) (fun u hu => inp_rangeR a hA hu) (GR_fix a)
    (allIn_R a hA), c3⟩

end Circuit

end AddrR

end Refined

end LinearQuerySynthesis
