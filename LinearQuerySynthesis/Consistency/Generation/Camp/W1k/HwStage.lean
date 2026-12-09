import LinearQuerySynthesis.Refined.GenCost1
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.HwLen

set_option autoImplicit false

/-!
With `X = WireM.V n p r` (the envelope, `≥ 16384`) and `N = 2^n`:

* `stP_le`: first stage, `≤ 461648 N³ (W_h + 1) + 360 X⁵ N²` (from `chainLen_sharp`);
* `stT_le`: terminal stage, `≤ 5140 X⁶`;
* `stC_le`: column stage, `≤ 2184500 X⁶ N²`;
* `stR_le`: row stage, `≤ 2210200 X¹¹ N²`;
* `stQ_le`: permutation stage, `≤ 560 X³ N²`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Bin

/-! ### Monomials -/

theorem XN_le {X N : ℕ} (hX : 1 ≤ X) (hN : 1 ≤ N) {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    X ^ a * N ^ b ≤ X ^ a' * N ^ b'  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Gen.AsmT.NT_le, *]

/-! ### The decoder of a row level -/

section Dec

variable (D : DecC.DPar) {X N : ℕ} (hX : 1 ≤ X) (hN : 1 ≤ N) (hL : D.L ≤ X) (hm : D.m ≤ X) (hs : D.s ≤ N)
include hX hN hL hm hs

/-- The words of one round of the decoder. -/
theorem nRd_le (j : ℕ) : D.nRd j ≤ 58 * (X ^ 4 * N) := by
  have ht : D.tt j ≤ X := (Nat.min_le_right _ _).trans ((Nat.div_le_self _ _).trans hL)
  have hM : D.nM (D.tt j) ≤ 2 * X ^ 2 := by
    show (D.tt j + 1) * D.m ≤ _
    calc (D.tt j + 1) * D.m ≤ (2 * X) * X := Nat.mul_le_mul (by omega) hm
      _ = 2 * X ^ 2 := by ring
  have hXx : D.nX (D.tt j) ≤ 2 * X ^ 3 := by
    show D.tt j * D.nM (D.tt j) ≤ _
    calc D.tt j * D.nM (D.tt j) ≤ X * (2 * X ^ 2) := Nat.mul_le_mul ht hM
      _ = 2 * X ^ 3 := by ring
  have hmm : D.m * D.m ≤ X ^ 2 := by
    calc D.m * D.m ≤ X * X := Nat.mul_le_mul hm hm
      _ = X ^ 2 := by ring
  have x1 : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) _
  have x2 : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right hX (by norm_num)
  have hC : D.nCol (D.tt j) ≤ 22 * X ^ 3 := by
    show 5 * D.tt j + 3 + 3 * D.nM (D.tt j) + 2 * (D.m * D.m) + 3 * D.nX (D.tt j) ≤ _
    omega
  have hTC : (D.tt j + 1) * D.nCol (D.tt j) ≤ 44 * X ^ 4 := by
    calc (D.tt j + 1) * D.nCol (D.tt j) ≤ (2 * X) * (22 * X ^ 3) := Nat.mul_le_mul (by omega) hC
      _ = 44 * X ^ 4 := by ring
  have hS : 2 * D.tt j * D.m ≤ 2 * X ^ 2 := by
    calc 2 * D.tt j * D.m ≤ 2 * X * X := Nat.mul_le_mul (by omega) hm
      _ = 2 * X ^ 2 := by ring
  have hsM : D.s * D.nM (D.tt j) ≤ 2 * (X ^ 2 * N) := by
    calc D.s * D.nM (D.tt j) ≤ N * (2 * X ^ 2) := Nat.mul_le_mul hs hM
      _ = 2 * (X ^ 2 * N) := by ring
  have hst : D.s * (D.tt j + 1) ≤ 2 * (X * N) := by
    calc D.s * (D.tt j + 1) ≤ N * (2 * X) := Nat.mul_le_mul hs (by omega)
      _ = 2 * (X * N) := by ring
  have q1 := XN_le hX hN (a := 2) (b := 0) (a' := 4) (b' := 1) (by norm_num) (by norm_num)
  have q2 := XN_le hX hN (a := 0) (b := 0) (a' := 4) (b' := 1) (by norm_num) (by norm_num)
  have q3 := XN_le hX hN (a := 1) (b := 0) (a' := 4) (b' := 1) (by norm_num) (by norm_num)
  have q4 := XN_le hX hN (a := 4) (b := 0) (a' := 4) (b' := 1) (by norm_num) (by norm_num)
  have q5 := XN_le hX hN (a := 2) (b := 1) (a' := 4) (b' := 1) (by norm_num) (by norm_num)
  have q6 := XN_le hX hN (a := 1) (b := 1) (a' := 4) (b' := 1) (by norm_num) (by norm_num)
  have q7 := XN_le hX hN (a := 0) (b := 1) (a' := 4) (b' := 1) (by norm_num) (by norm_num)
  simp only [pow_zero, pow_one, one_mul, mul_one] at q1 q2 q3 q4 q5 q6 q7
  show D.nS j + 1 + (D.tt j + 1) * D.nCol (D.tt j) + (D.tt j + 2) + (D.tt j + 1) + D.s * D.nM (D.tt j) +
    D.s * (D.tt j + 1) + 2 * D.s ≤ _
  have e : D.nS j = 2 * D.tt j * D.m := rfl
  omega

omit hX hN hL hm hs in
theorem oRd_le_of {B : ℕ} (hB : ∀ j, D.nRd j ≤ B) : ∀ j, D.oRd j ≤ j * B
  | 0 => by simp [DecC.DPar.oRd]
  | j + 1 => by
    have ih := oRd_le_of hB j
    have h := hB j
    show D.oRd j + D.nRd j ≤ _
    rw [Nat.succ_mul]
    omega

/-- **The words of the decoder of a row level**: at most `124 X⁵ N`. -/
theorem nLev_le : D.nLev ≤ 124 * (X ^ 5 * N) := by
  have h1 := oRd_le_of D (nRd_le D hX hN hL hm hs) (D.L + 1)
  have h2 : (D.L + 1) * (58 * (X ^ 4 * N)) ≤ 116 * (X ^ 5 * N) := by
    calc (D.L + 1) * (58 * (X ^ 4 * N)) ≤ (2 * X) * (58 * (X ^ 4 * N)) := Nat.mul_le_mul_right _ (by omega)
      _ = 116 * (X ^ 5 * N) := by ring
  have hW : D.nW ≤ X ^ 2 := by
    show D.L * D.m ≤ _
    calc D.L * D.m ≤ X * X := Nat.mul_le_mul hL hm
      _ = X ^ 2 := by ring
  have q1 := XN_le hX hN (a := 2) (b := 0) (a' := 5) (b' := 1) (by norm_num) (by norm_num)
  have q2 := XN_le hX hN (a := 0) (b := 1) (a' := 5) (b' := 1) (by norm_num) (by norm_num)
  have q3 := XN_le hX hN (a := 0) (b := 0) (a' := 5) (b' := 1) (by norm_num) (by norm_num)
  simp only [pow_zero, pow_one, one_mul, mul_one] at q1 q2 q3
  show D.nW + D.s + D.oRd (D.L + 1) + 4 + D.nW + D.s ≤ _
  omega

end Dec

/-! ### The envelope -/

section Stages

variable (n p r : ℕ)

theorem envV : Prm.L n p ≤ WireM.V n p r ∧ Prm.J n ≤ WireM.V n p r ∧ fieldDeg n ≤ WireM.V n p r ∧
    Prm.K₁ n p ≤ WireM.V n p r ∧ Prm.qQ n p ≤ WireM.V n p r ∧ Prm.bB n p ≤ WireM.V n p r ∧
    estar (Prm.L n p) ≤ WireM.V n p r ∧ PrmB.Wh n p ≤ WireM.V n p r ∧ GateX.U n p ≤ WireM.V n p r ∧
    16384 ≤ WireM.V n p r := by
  obtain ⟨hL, -, -, hJ, hm, hK₁, hqQ, -, -, -, hbB, -, -, hes, -, -, hWh, -⟩ := GateX.env n p
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hU := GateX.U_big n p
  omega



theorem KM_le_width : OW.KM n p r ≤ OW.width n p r := by unfold OW.width; omega

/-- Powers of the envelope. -/
theorem xpow {X : ℕ} (hX : 16384 ≤ X) :
    16384 * X ≤ X ^ 2 ∧ 16384 * X ^ 2 ≤ X ^ 3 ∧ 16384 * X ^ 3 ≤ X ^ 4 := by
  refine ⟨?_, ?_, ?_⟩
  · calc 16384 * X ≤ X * X := Nat.mul_le_mul_right _ hX
      _ = X ^ 2 := by ring
  · calc 16384 * X ^ 2 = X ^ 2 * 16384 := by ring
      _ ≤ X ^ 2 * X := Nat.mul_le_mul_left _ hX
      _ = X ^ 3 := by ring
  · calc 16384 * X ^ 3 = X ^ 3 * 16384 := by ring
      _ ≤ X ^ 3 * X := Nat.mul_le_mul_left _ hX
      _ = X ^ 4 := by ring

/-! ### The terminal stage -/

theorem stT_le : stH (WireT.WT n p r) (WireT.nT n p r) (WireT.progT n p r) ≤ 5140 * WireM.V n p r ^ 6 := by
  obtain ⟨hL, hJ, hm, hK1, hq, hbB, hes, hWh, hU, hX⟩ := envV n p r
  have hw := WireM.widthW_le n p r
  have hKM := KM_le_width n p r
  have hd : Prm.d₀ n < 256 := (Prm.ok n p).hd0'
  have hdd : Prm.d₀ n * Prm.d₀ n ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
  have hS := WireM.STW_le n p r
  have hW := WireM.WTW_le n p r
  have hTm := AsmT.nTermT_le (WireT.T n p r) (N := 1) (T := WireM.V n p r) le_rfl (by omega)
    (show Prm.d₀ n ≤ 255 by omega) (show Prm.qQ n p ≤ 3 * _ + 3 by omega) (show 1 ≤ _ + 5 by omega)
    (show Prm.bB n p - 1 ≤ _ by omega) (show 1 - 1 ≤ _ + 5 by omega)
  unfold stH
  rw [GenX.xletsProg_length, WireT.progT_length]
  set X := WireM.V n p r with hXd
  obtain ⟨x2, x3, x4⟩ := xpow hX
  have e2 : X * X = X ^ 2 := by ring
  have hS1 : WireT.nT n p r + xletsSize (WireT.progT n p r) +
      (4 + TmW.nTW (WireT.T n p r) (Prm.qQ n p) (Prm.bB n p) + 1) + 1 ≤ 20 * X ^ 4 := by
    show OW.KM n p r + 5 + Prm.K₁ n p + 2 * (Prm.d₀ n * Prm.d₀ n) + xletsSize (WireT.progT n p r) +
      (4 + ((WireT.T n p r).nTerm + 2 + 2 * (Prm.qQ n p + 13 + 7 * Prm.bB n p + 15) + 3) + 1) + 1 ≤ _
    omega
  have hW1 : WireT.WT n p r + 1 ≤ 257 * X ^ 2 := by omega
  calc _ ≤ (20 * X ^ 4) * (257 * X ^ 2) := Nat.mul_le_mul hS1 hW1
    _ = 5140 * X ^ 6 := by ring

/-! ### The column stage -/

theorem nCWL_le {i : ℕ} (hi : i < Prm.J n) : WireC.nCWL n p r i ≤ 240 * (WireM.V n p r * (2 ^ n) ^ 2) := by
  obtain ⟨hL, hJ, hm, hK1, hq, hbB, hes, hWh, hU, hX⟩ := envV n p r
  have hk := _root_.LinearQuerySynthesis.Gen.PrmC.dimR_le_N n (i := i) hi.le
  have hs := _root_.LinearQuerySynthesis.Prm.s_le_N n hi
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have eq : (WireC.cP n p r 0 i).qQ = Prm.qQ n p := rfl
  have eb : (WireC.cP n p r 0 i).bB = Prm.bB n p := rfl
  have ef : (WireC.cP n p r 0 i).bF = 1 := rfl
  have hq' : (WireC.cP n p r 0 i).qQ ≤ 3 * WireM.V n p r + 3 := by rw [eq]; omega
  have hb' : (WireC.cP n p r 0 i).bB - 1 ≤ WireM.V n p r := by rw [eb]; omega
  have hf' : (WireC.cP n p r 0 i).bF ≤ WireM.V n p r + 5 := by rw [ef]; omega
  have hf1' : (WireC.cP n p r 0 i).bF - 1 ≤ WireM.V n p r + 5 := by rw [ef]; omega
  have hC := AsmT.nColC_le (WireC.cP n p r 0 i) (N := 2 ^ n) (T := WireM.V n p r) hN (by omega) hL hk hs
    hes hq' hf' hb' hf1'
  have e : (2 ^ n) ^ 2 * WireM.V n p r = WireM.V n p r * (2 ^ n) ^ 2 := by ring
  have q : WireM.V n p r ≤ WireM.V n p r * (2 ^ n) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  show (WireC.cP n p r 0 i).nCol + 2 + 2 * (Prm.qQ n p + 13 + 7 * Prm.bB n p + 15) + 2 ≤ _
  generalize (WireC.cP n p r 0 i).nCol = c at hC ⊢
  omega

theorem nBC_le {i : ℕ} (hi : i < Prm.J n) : WireC.nB n p i ≤ 3 * (WireM.V n p r * (2 ^ n) ^ 2) := by
  obtain ⟨hL, hJ, hm, hK1, hq, hbB, hes, hWh, hU, hX⟩ := envV n p r
  have hd : dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) ≤ 2 ^ n := _root_.LinearQuerySynthesis.Gen.PrmC.dimR_le_N n (i := i + 1) hi
  have hs := _root_.LinearQuerySynthesis.Prm.s_le_N n hi
  have h1 : (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) * (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) ≤
      (2 ^ n) ^ 2 := by
    calc _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hd hd
      _ = (2 ^ n) ^ 2 := by ring
  have h2 : Prm.s n (i + 1) * estar (Prm.L n p) ≤ WireM.V n p r * (2 ^ n) ^ 2 := by
    calc _ ≤ 2 ^ n * WireM.V n p r := Nat.mul_le_mul hs hes
      _ ≤ (2 ^ n) ^ 2 * WireM.V n p r := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
      _ = WireM.V n p r * (2 ^ n) ^ 2 := by ring
  have h3 : (2 ^ n) ^ 2 ≤ WireM.V n p r * (2 ^ n) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  show 2 * ((dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) * (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1))) +
    Prm.s n (i + 1) * estar (Prm.L n p) ≤ _
  omega

theorem iB_le : ∀ i ≤ Prm.J n, WireC.iB n p r i ≤ WireC.iB n p r 0 + i * (3 * (WireM.V n p r * (2 ^ n) ^ 2))
  | 0, _ => by simp
  | i + 1, hi => by
    have ih := iB_le i (by omega)
    have h := nBC_le n p r (i := i) (by omega)
    show WireC.iB n p r i + WireC.nB n p i ≤ _
    rw [Nat.succ_mul]
    omega

theorem ocC_le : ∀ i ≤ Prm.J n,
    WireC.oc n p r i ≤ WireC.nC n p r + 2 + i * (243 * (WireM.V n p r * (2 ^ n) ^ 2))
  | 0, _ => by show WireC.nC n p r + 2 ≤ _; simp
  | i + 1, hi => by
    have ih := ocC_le i (by omega)
    have h := nCWL_le n p r (i := i) (by omega)
    have hf : 1 ≤ WireM.V n p r * (2 ^ n) ^ 2 :=
      Nat.one_le_iff_ne_zero.mpr (by have := (envV n p r).2.2.2.2.2.2.2.2.2; positivity)
    show WireC.oc n p r i + (2 + WireC.nCWL n p r i + 1) ≤ _
    rw [Nat.succ_mul]
    omega

theorem stC_le : stH (WireC.WW n p r) (WireC.nC n p r) (WireC.progC n p r) ≤
    2184500 * (WireM.V n p r ^ 6 * (2 ^ n) ^ 2) := by
  obtain ⟨hL, hJ, hm, hK1, hq, hbB, hes, hWh, hU, hX⟩ := envV n p r
  have hw := WireM.widthW_le n p r
  have hKM := KM_le_width n p r
  have hl := WireC.progC_length n p r
  have ho : WireC.outC n p r ≤ WireC.nC n p r + 2 + Prm.J n * (243 * (WireM.V n p r * (2 ^ n) ^ 2)) :=
    ocC_le n p r (Prm.J n) le_rfl
  have hiB : WireC.nC n p r ≤ WireC.iB n p r 0 + Prm.J n * (3 * (WireM.V n p r * (2 ^ n) ^ 2)) :=
    iB_le n p r (Prm.J n) le_rfl
  have hi0 : WireC.iB n p r 0 = OW.KM n p r + 5 + Prm.K₁ n p := rfl
  have hS := WireC.SCW_le n p r
  have hW := WireC.WWW_le n p r
  unfold stH
  rw [GenX.xletsProg_length]
  set X := WireM.V n p r with hXd
  set N := 2 ^ n with hNd
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hX1 : 1 ≤ X := by omega
  obtain ⟨x2, x3, x4⟩ := xpow hX
  have j1 : Prm.J n * (3 * (X * N ^ 2)) ≤ 3 * (X ^ 2 * N ^ 2) := by
    calc _ ≤ X * (3 * (X * N ^ 2)) := Nat.mul_le_mul_right _ hJ
      _ = 3 * (X ^ 2 * N ^ 2) := by ring
  have j2 : Prm.J n * (243 * (X * N ^ 2)) ≤ 243 * (X ^ 2 * N ^ 2) := by
    calc _ ≤ X * (243 * (X * N ^ 2)) := Nat.mul_le_mul_right _ hJ
      _ = 243 * (X ^ 2 * N ^ 2) := by ring
  have e3 : X * (X * X * (N * N)) = X ^ 3 * N ^ 2 := by ring
  have e2 : X * X = X ^ 2 := by ring
  have q1 := XN_le hX1 hN (a := 4) (b := 0) (a' := 4) (b' := 2) (by norm_num) (by norm_num)
  have q2 := XN_le hX1 hN (a := 0) (b := 0) (a' := 4) (b' := 2) (by norm_num) (by norm_num)
  have q3 := XN_le hX1 hN (a := 1) (b := 0) (a' := 4) (b' := 2) (by norm_num) (by norm_num)
  have q4 := XN_le hX1 hN (a := 2) (b := 2) (a' := 4) (b' := 2) (by norm_num) (by norm_num)
  have q5 := XN_le hX1 hN (a := 3) (b := 2) (a' := 4) (b' := 2) (by norm_num) (by norm_num)
  simp only [pow_zero, pow_one, mul_one] at q1 q2 q3 q4 q5
  have hS1 : WireC.nC n p r + xletsSize (WireC.progC n p r) + (WireC.progC n p r).length + 1 ≤
      8500 * (X ^ 4 * N ^ 2) := by
    omega
  have hW1 : WireC.WW n p r + 1 ≤ 257 * X ^ 2 := by omega
  calc _ ≤ (8500 * (X ^ 4 * N ^ 2)) * (257 * X ^ 2) := Nat.mul_le_mul hS1 hW1
    _ = 2184500 * (X ^ 6 * N ^ 2) := by ring

/-! ### The row stage -/

theorem nRWL_le {i : ℕ} (hi : i < Prm.J n) : WireR.nRWL n p r i ≤ 200 * (WireM.V n p r * 2 ^ n) := by
  obtain ⟨hL, hJ, hm, hK1, hq, hbB, hes, hWh, hU, hX⟩ := envV n p r
  have hk := _root_.LinearQuerySynthesis.Gen.PrmC.dimR_le_N n (i := i) hi.le
  have hs := _root_.LinearQuerySynthesis.Prm.s_le_N n hi
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hR := AsmT.nRowR_le (WireR.rP n p r 0 i) (N := 2 ^ n) (T := WireM.V n p r) hN (by omega) hL hk hs
    (show Prm.qQ n p ≤ 3 * _ + 3 by omega) (show 1 ≤ _ + 5 by omega) (show 1 - 1 ≤ _ + 5 by omega)
  have e : 2 ^ n * WireM.V n p r = WireM.V n p r * 2 ^ n := by ring
  have q : WireM.V n p r ≤ WireM.V n p r * 2 ^ n := Nat.le_mul_of_pos_right _ (by positivity)
  show (WireR.rP n p r 0 i).nRow + 1 + 2 * (Prm.qQ n p + 13 + 7 * Prm.bB n p + 15) + 2 ≤ _
  omega

theorem nER_le {i : ℕ} (hi : i < Prm.J n) : WireR.nE n p r i ≤ 330 * (WireM.V n p r ^ 5 * 2 ^ n) := by
  obtain ⟨hL, hJ, hm, hK1, hq, hbB, hes, hWh, hU, hX⟩ := envV n p r
  have hs := _root_.LinearQuerySynthesis.Prm.s_le_N n hi
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hD := nLev_le (AddrR.dP n p 0 i) (X := WireM.V n p r) (N := 2 ^ n) (by omega) hN hL hm hs
  have hRW := nRWL_le n p r hi
  have q1 := XN_le (X := WireM.V n p r) (N := 2 ^ n) (by omega) hN (a := 1) (b := 1) (a' := 5) (b' := 1)
    (by norm_num) (by norm_num)
  have q2 := XN_le (X := WireM.V n p r) (N := 2 ^ n) (by omega) hN (a := 0) (b := 0) (a' := 5) (b' := 1)
    (by norm_num) (by norm_num)
  simp only [pow_zero, pow_one, mul_one] at q1 q2
  show 4 + (AddrR.dP n p 0 i).nLev + WireR.nRWL n p r i + 1 ≤ _
  omega

theorem ocR_le : ∀ i ≤ Prm.J n,
    WireR.oc n p r i ≤ WireR.nIn n p r + 3 + i * (330 * (WireM.V n p r ^ 5 * 2 ^ n))
  | 0, _ => by show WireR.nIn n p r + 3 ≤ _; simp
  | i + 1, hi => by
    have ih := ocR_le i (by omega)
    have h := nER_le n p r (i := i) (by omega)
    show WireR.oc n p r i + WireR.nE n p r i ≤ _
    rw [Nat.succ_mul]
    omega

theorem stR_le : stH (WireR.WWr n p r) (WireR.nIn n p r) (WireR.progR n p r) ≤
    2210200 * (WireM.V n p r ^ 11 * (2 ^ n) ^ 2) := by
  obtain ⟨hL, hJ, hm, hK1, hq, hbB, hes, hWh, hU, hX⟩ := envV n p r
  have hw := WireM.widthW_le n p r
  have hKM := KM_le_width n p r
  have hl := WireR.progR_length n p r
  have ho : WireR.outR n p r ≤ WireR.nIn n p r + 3 + Prm.J n * (330 * (WireM.V n p r ^ 5 * 2 ^ n)) :=
    ocR_le n p r (Prm.J n) le_rfl
  have hnI : WireR.nIn n p r = OW.KM n p r + 4 + 3 * Prm.K₁ n p + Prm.J n * (1 + Prm.L n p * fieldDeg n) := rfl
  have hS := WireR.SRW_le n p r
  have hW := WireR.WWr_le n p r
  unfold stH
  rw [GenX.xletsProg_length]
  set X := WireM.V n p r with hXd
  set N := 2 ^ n with hNd
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hX1 : 1 ≤ X := by omega
  obtain ⟨x2, x3, x4⟩ := xpow hX
  have z1 : Prm.J n * (1 + Prm.L n p * fieldDeg n) ≤ 2 * X ^ 3 := by
    calc _ ≤ X * (2 * X ^ 2) := Nat.mul_le_mul hJ (by
          have : Prm.L n p * fieldDeg n ≤ X * X := Nat.mul_le_mul hL hm
          have e : X * X = X ^ 2 := by ring
          omega)
      _ = 2 * X ^ 3 := by ring
  have j2 : Prm.J n * (330 * (X ^ 5 * N)) ≤ 330 * (X ^ 6 * N) := by
    calc _ ≤ X * (330 * (X ^ 5 * N)) := Nat.mul_le_mul_right _ hJ
      _ = 330 * (X ^ 6 * N) := by ring
  have e9 : X * (X ^ 8 * (N * N)) = X ^ 9 * N ^ 2 := by ring
  have e2 : X * X = X ^ 2 := by ring
  have q1 := XN_le hX1 hN (a := 4) (b := 0) (a' := 9) (b' := 2) (by norm_num) (by norm_num)
  have q2 := XN_le hX1 hN (a := 0) (b := 0) (a' := 9) (b' := 2) (by norm_num) (by norm_num)
  have q3 := XN_le hX1 hN (a := 1) (b := 0) (a' := 9) (b' := 2) (by norm_num) (by norm_num)
  have q4 := XN_le hX1 hN (a := 3) (b := 0) (a' := 9) (b' := 2) (by norm_num) (by norm_num)
  have q5 := XN_le hX1 hN (a := 6) (b := 1) (a' := 9) (b' := 2) (by norm_num) (by norm_num)
  simp only [pow_zero, pow_one, mul_one] at q1 q2 q3 q4 q5
  have hS1 : WireR.nIn n p r + xletsSize (WireR.progR n p r) + (WireR.progR n p r).length + 1 ≤
      8600 * (X ^ 9 * N ^ 2) := by
    omega
  have hW1 : WireR.WWr n p r + 1 ≤ 257 * X ^ 2 := by omega
  calc _ ≤ (8600 * (X ^ 9 * N ^ 2)) * (257 * X ^ 2) := Nat.mul_le_mul hS1 hW1
    _ = 2210200 * (X ^ 11 * N ^ 2) := by ring

/-! ### The permutation stage -/

theorem stQ_le : stH (WireQ.Wq n p) (WireQ.nInq n p) (WireQ.progQ n p) ≤
    560 * (WireM.V n p r ^ 3 * (2 ^ n) ^ 2) := by
  obtain ⟨hL, hJ, hm, hK1, hq, hbB, hes, hWh, hU, hX⟩ := envV n p r
  have hl := WireQ.progQ_length n p
  have hS := WireQ.SQW_le n p r
  have hW := WireQ.WqW_le n p r
  have hnI : WireQ.nInq n p = Prm.K₁ n p + 4 + Prm.J n * 2 ^ n := rfl
  have hBq : WireQ.Bq n = 2 * 2 ^ n + 7 := rfl
  unfold stH
  rw [GenX.xletsProg_length, hl, hnI, hBq]
  set X := WireM.V n p r with hXd
  set N := 2 ^ n with hNd
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hX1 : 1 ≤ X := by omega
  have j1 : Prm.J n * N ≤ X * N := Nat.mul_le_mul_right _ hJ
  have j2 : Prm.J n * (2 * N + 7) ≤ 9 * (X * N) := by
    calc _ ≤ X * (2 * N + 7) := Nat.mul_le_mul_right _ hJ
      _ ≤ X * (9 * N) := Nat.mul_le_mul_left _ (by omega)
      _ = 9 * (X * N) := by ring
  have e2 : X * (X * (N * N)) = X ^ 2 * N ^ 2 := by ring
  have q1 := XN_le hX1 hN (a := 1) (b := 0) (a' := 2) (b' := 2) (by norm_num) (by norm_num)
  have q2 := XN_le hX1 hN (a := 0) (b := 0) (a' := 2) (b' := 2) (by norm_num) (by norm_num)
  have q3 := XN_le hX1 hN (a := 1) (b := 1) (a' := 2) (b' := 2) (by norm_num) (by norm_num)
  simp only [pow_zero, pow_one, mul_one] at q1 q2 q3
  have hS1 : Prm.K₁ n p + 4 + Prm.J n * N + xletsSize (WireQ.progQ n p) + (Prm.J n * (2 * N + 7) + 1) + 1 ≤
      280 * (X ^ 2 * N ^ 2) := by
    omega
  have hW1 : WireQ.Wq n p + 1 ≤ 2 * X := by omega
  calc _ ≤ (280 * (X ^ 2 * N ^ 2)) * (2 * X) := Nat.mul_le_mul hS1 hW1
    _ = 560 * (X ^ 3 * N ^ 2) := by ring

/-! ### The first stage -/

theorem stP_le (M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) :
    stH (PrmB.Wh n p) (WireP.nIn n p r) (WireP.prog n p r M) ≤
      461648 * ((2 ^ n) ^ 3 * (PrmB.Wh n p + 1)) + 360 * (WireM.V n p r ^ 5 * (2 ^ n) ^ 2) := by
  obtain ⟨hL, hJ, hm, hK1, hq, hbB, hes, hWh, hU, hX⟩ := envV n p r
  have hw : WireP.nIn n p r ≤ 19 * WireM.V n p r ^ 4 := WireM.widthW_le n p r
  have hS := WireM.S1W_le n p r M
  have hc := chainLen_sharp n p
  have hnC := GateX.nCh_le n p
  unfold stH
  rw [GenX.xletsProg_length, WireP.prog_length]
  set X := WireM.V n p r with hXd
  set N := 2 ^ n with hNd
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hX1 : 1 ≤ X := by omega
  obtain ⟨x2, x3, x4⟩ := xpow hX
  have u4 : GateX.U n p ^ 4 * (N * N) ≤ X ^ 4 * N ^ 2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hU 4) (le_of_eq (by ring))
  have u3 : GateX.U n p ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left hU 3
  have c1 : (Prm.J n + 1) * (Prm.J n + 1) * (1 + Prm.L n p * fieldDeg n) ≤ 8 * X ^ 4 := by
    have hLm : 1 + Prm.L n p * fieldDeg n ≤ 2 * X ^ 2 := by
      have : Prm.L n p * fieldDeg n ≤ X * X := Nat.mul_le_mul hL hm
      have e : X * X = X ^ 2 := by ring
      omega
    calc _ ≤ (2 * X) * (2 * X) * (2 * X ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hLm
      _ = 8 * X ^ 4 := by ring
  have c2 : 3 * (estar (Prm.L n p) + 1) * N ≤ 6 * (X * N) := by
    calc _ ≤ 3 * (2 * X) * N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 6 * (X * N) := by ring
  have eN : N * N = N ^ 2 := by ring
  have q1 := XN_le hX1 hN (a := 4) (b := 0) (a' := 4) (b' := 2) (by norm_num) (by norm_num)
  have q2 := XN_le hX1 hN (a := 0) (b := 0) (a' := 4) (b' := 2) (by norm_num) (by norm_num)
  have q3 := XN_le hX1 hN (a := 3) (b := 0) (a' := 4) (b' := 2) (by norm_num) (by norm_num)
  have q4 := XN_le hX1 hN (a := 0) (b := 2) (a' := 4) (b' := 2) (by norm_num) (by norm_num)
  have q5 := XN_le hX1 hN (a := 1) (b := 1) (a' := 4) (b' := 2) (by norm_num) (by norm_num)
  simp only [pow_zero, pow_one, one_mul, mul_one] at q1 q2 q3 q4 q5
  have hS1 : WireP.nIn n p r + xletsSize (WireP.prog n p r M) +
      (5 + (AddrP.nCh n p + (AddrP.chainP n p).length)) + 1 ≤ 461648 * N ^ 3 + 180 * (X ^ 4 * N ^ 2) := by
    omega
  have hW1 : PrmB.Wh n p + 1 ≤ 2 * X := by omega
  calc _ ≤ (461648 * N ^ 3 + 180 * (X ^ 4 * N ^ 2)) * (PrmB.Wh n p + 1) := Nat.mul_le_mul_right _ hS1
    _ = 461648 * (N ^ 3 * (PrmB.Wh n p + 1)) + 180 * (X ^ 4 * N ^ 2) * (PrmB.Wh n p + 1) := by ring
    _ ≤ 461648 * (N ^ 3 * (PrmB.Wh n p + 1)) + 180 * (X ^ 4 * N ^ 2) * (2 * X) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hW1) _
    _ = 461648 * (N ^ 3 * (PrmB.Wh n p + 1)) + 360 * (X ^ 5 * N ^ 2) := by ring

end Stages

end W1k

end IBC

end LinearQuerySynthesis

