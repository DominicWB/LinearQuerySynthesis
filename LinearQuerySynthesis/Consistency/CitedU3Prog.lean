import LinearQuerySynthesis.Consistency.CitedAngleDefs

/-! # Theorem F.1: the let-program of the angle circuit and its values -/

/-!
One let-program on the two input words `X = var 0`, `Y = var 1` (position `2` onwards):

* `blk1`: `|X|`, `|Y|`, the order bit `[|X| < |Y|]`, `max`, `min` (multiplexed by the order bit),
  `[max ≥ 1]` and `N₁ = (X² + Y²) 4^t` (`t = tQ m = m + 8`);
* `SqC.Sq` on `N₁` (`K₁ = P + t + 2` bits): `R = ⌊√N₁⌋`;
* `AngC.Ang` on `(max, min)`: the floor residue of the acute angle;
* `blk2`: the clip `s = min(R, 3 · 2^(Q-2))` (`Q = P + t`) and `N₂ = 4^Q - s²`;
* `SqC.Sq` on `N₂` (`Q + 1` bits): `c = ⌊√N₂⌋`;
* `AngC.Ang` on `(c, s)`: the floor residue of the clipped angle;
* `blk3`: the two `angOut` words (one multiplication, one addition, one shift and a capped
  `geZ`-multiplexed minimum), the acute one multiplied by `[max ≥ 1]`.

**`PIn.al_val`, `PIn.th_val`, `PIn.ord_val`**: at a fixed point, the words hold `alNum m X Y`,
`thNum P m X Y` and `[|X| < |Y|]`.
-/

namespace LinearQuerySynthesis

namespace Sec6

namespace FlagAngleProof

namespace FAC

open SLC SLC.WExp Exec FbC

/-! ### Layout -/

/-- Bits of the first square root. -/
abbrev K1 (P m : ℕ) : ℕ := P + m + 10
/-- The clip scale `Q = P + tQ m`. -/
abbrev Qc (P m : ℕ) : ℕ := P + m + 8
/-- Start of the first angle block. -/
abbrev oA1 (P m : ℕ) : ℕ := 9 + K1 P m
/-- Start of `blk2`. -/
abbrev o2 (P m : ℕ) : ℕ := oA1 P m + AngC.nA (m + 6)
/-- Start of the second square root block. -/
abbrev oS2 (P m : ℕ) : ℕ := o2 P m + 2
/-- Start of the second angle block. -/
abbrev oA2 (P m : ℕ) : ℕ := oS2 P m + (Qc P m + 1)
/-- Start of `blk3`. -/
abbrev o3 (P m : ℕ) : ℕ := oA2 P m + AngC.nA (m + 6)
/-- Position of `R = ⌊√N₁⌋`. -/
abbrev pR (P m : ℕ) : ℕ := 9 + (K1 P m - 1)
/-- Position of the acute floor residue. -/
abbrev pFa (P m : ℕ) : ℕ := oA1 P m + 6 + 3 * AngC.nS (m + 6)
/-- Position of `c = ⌊√N₂⌋`. -/
abbrev pC (P m : ℕ) : ℕ := oS2 P m + (Qc P m + 1 - 1)
/-- Position of the clipped floor residue. -/
abbrev pFt (P m : ℕ) : ℕ := oA2 P m + 6 + 3 * AngC.nS (m + 6)

/-- `omega` after unfolding the layout. -/
macro "fomega" : tactic => `(tactic| ((try simp only [FAC.K1, FAC.Qc, FAC.oA1, FAC.o2, FAC.oS2,
  FAC.oA2, FAC.o3, FAC.pR, FAC.pFa, FAC.pC, FAC.pFt, AngC.nA, AngC.nS] at *) <;> omega))

/-! ### The program -/

/-- `|x|` from the word at position `i`: `(2 [x ≥ 0] - 1) x`. -/
def absE (W i : ℕ) : WExp := mul (sub (mul (cst 2) (geZ W (var i))) (cst 1)) (var i)

/-- The first words (positions `2, …, 8`). -/
def blk1 (m W : ℕ) : List WExp :=
  [absE W 0, absE W 1, geZ W (sub (sub (var 3) (var 2)) (cst 1)),
    add (var 2) (mul (var 4) (sub (var 3) (var 2))),
    sub (var 3) (mul (var 4) (sub (var 3) (var 2))),
    geZ W (sub (var 5) (cst 1)),
    mul (add (mul (var 0) (var 0)) (mul (var 1) (var 1))) (cst (4 ^ (m + 8)))]

/-- The clip constant `3 · 2^(Q - 2)`. -/
def clipC (P m : ℕ) : ℤ := 3 * 2 ^ (P + m + 6)

/-- The clip `s = min(R, 3 · 2^(Q-2))` and `N₂ = 4^Q - s²`. -/
def blk2 (P m W : ℕ) : List WExp :=
  [sub (var (pR P m)) (mul (geZ W (sub (var (pR P m)) (cst (clipC P m))))
      (sub (var (pR P m)) (cst (clipC P m)))),
    sub (cst (4 ^ Qc P m)) (mul (var (o2 P m)) (var (o2 P m)))]

/-- `⌊(k ⌊2π 2^q⌋ + 2^(m+10)) / 2^(m+11)⌋` from the word `k` at position `F`. -/
noncomputable def outN (m F : ℕ) : WExp :=
  sar (add (mul (var F) (cst (twoPiNum m : ℤ))) (cst (2 ^ (m + 10)))) (m + 11)

/-- `[N ≥ 2^m]` for the word `N` at position `p`. -/
def gE (m W p : ℕ) : WExp := geZ W (sub (var p) (cst (2 ^ m)))

/-- `min(N, 2^m - 1)` from `N` at `p` and `[N ≥ 2^m]` at `p + 1`. -/
def capE (m p : ℕ) : WExp := sub (var p) (mul (var (p + 1)) (sub (var p) (cst (2 ^ m - 1))))

/-- The three words of an `angOut` word (positions `p, p + 1, p + 2`). -/
noncomputable def outB (m W F p : ℕ) : List WExp := [outN m F, gE m W p, capE m p]

/-- The output words. -/
noncomputable def blk3 (P m W : ℕ) : List WExp :=
  outB m W (pFa P m) (o3 P m) ++ ([mul (var 7) (var (o3 P m + 2))] ++
    outB m W (pFt P m) (o3 P m + 4))

/-- **The let-program of the angle circuit.** -/
noncomputable def prog (P m W : ℕ) : List WExp :=
  blk1 m W ++ (SqC.Sq W (K1 P m) 8 9 ++ (AngC.Ang W (precA m) (m + 6) 5 6 (oA1 P m) ++
    (blk2 P m W ++ (SqC.Sq W (Qc P m + 1) (o2 P m + 1) (oS2 P m) ++
    (AngC.Ang W (precA m) (m + 6) (pC P m) (o2 P m) (oA2 P m) ++ blk3 P m W)))))

/-! ### Well-formedness -/

theorem blk1_ok (m W : ℕ) : LetsOK (blk1 m W) 2 := by
  intro j hj
  simp only [blk1, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [blk1, absE, geZ, VarsLt]

theorem blk2_ok (P m W : ℕ) : LetsOK (blk2 P m W) (o2 P m) := by
  intro j hj
  simp only [blk2, List.length_cons, List.length_nil] at hj
  interval_cases j <;>
    simp only [blk2, List.getElem_cons_zero, List.getElem_cons_succ, VarsLt, geZ, and_true,
      true_and] <;> (repeat' apply And.intro) <;> fomega

theorem outB_ok (m W : ℕ) {F p : ℕ} (hF : F < p) : LetsOK (outB m W F p) p := by
  intro j hj
  simp only [outB, List.length_cons, List.length_nil] at hj
  interval_cases j <;>
    simp only [outB, outN, gE, capE, List.getElem_cons_zero, List.getElem_cons_succ, VarsLt, geZ,
      and_true, true_and] <;> (repeat' apply And.intro) <;> omega

theorem blk3_ok (P m W : ℕ) : LetsOK (blk3 P m W) (o3 P m) := by
  unfold blk3
  refine LetsOK_append (outB_ok m W (by fomega)) (LetsOK_append ?_ ?_)
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [outB, List.length_cons, List.length_nil, List.getElem_cons_zero, VarsLt]
    constructor <;> fomega
  · exact FPar.letsOK_eq (outB_ok m W (by fomega)) (by simp [outB])

theorem prog_ok (P m W : ℕ) : LetsOK (prog P m W) 2 := by
  have h6 : LetsOK (AngC.Ang W (precA m) (m + 6) (pC P m) (o2 P m) (oA2 P m) ++ blk3 P m W)
      (oA2 P m) :=
    LetsOK_append (AngC.Ang_ok W _ _ (by fomega) (by fomega))
      (FPar.letsOK_eq (blk3_ok P m W) (by rw [AngC.Ang_length]))
  have h5 := LetsOK_append (SqC.Sq_ok W (Qc P m + 1) (px := o2 P m + 1) (o := oS2 P m) (by fomega))
    (FPar.letsOK_eq h6 (by rw [SqC.Sq_length]))
  have h4 := LetsOK_append (blk2_ok P m W) (FPar.letsOK_eq h5 (by simp [blk2]))
  have h3 := LetsOK_append (AngC.Ang_ok W (precA m) (m + 6) (px := 5) (py := 6) (o := oA1 P m)
    (by fomega) (by fomega)) (FPar.letsOK_eq h4 (by rw [AngC.Ang_length]))
  have h2 := LetsOK_append (SqC.Sq_ok W (K1 P m) (px := 8) (o := 9) (by omega))
    (FPar.letsOK_eq h3 (by rw [SqC.Sq_length]))
  exact LetsOK_append (blk1_ok m W) (FPar.letsOK_eq h2 (by simp [blk1]))

/-! ### Helpers -/

/-- A value within `±2^n`, `n < W - 1`, is in range. -/
theorem inR' {W n : ℕ} {x : ℤ} (h1 : -(2 : ℤ) ^ n ≤ x) (h2 : x ≤ 2 ^ n) (hn : n < W - 1) :
    InRange W x := by
  have : (2 : ℤ) ^ n < 2 ^ (W - 1) := pow_lt_pow_right₀ (by norm_num) hn
  exact ⟨by linarith, by linarith⟩

theorem natAbs_le_pow {z : ℤ} {n : ℕ} (h : |z| ≤ 2 ^ n) : z.natAbs ≤ 2 ^ n := by
  have : ((z.natAbs : ℕ) : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) := by rw [Int.natCast_natAbs]; push_cast; exact h
  exact_mod_cast this

theorem fixSplit {A R : List WExp} {G : ℕ → ℤ} {t t' : ℕ} (h : IsFix (A ++ R) G t)
    (e : t + A.length = t') : IsFix A G t ∧ IsFix R G t' :=
  ⟨h.left, IsFix.congr_t h.right e⟩

theorem absE_val {W n i : ℕ} {G : ℕ → ℤ} {Z : ℤ} (hZ : G i = Z) (hb : |Z| ≤ 2 ^ n)
    (hn : n < W - 1) : (absE W i).eval G = |Z| := by
  have hR : InRange W ((var i).eval G) := by
    simp only [eval, hZ]; obtain ⟨h1, h2⟩ := abs_le.1 hb; exact inR' h1 h2 hn
  simp only [absE, eval]
  rw [eval_geZ G (var i) hR]
  simp only [eval, hZ]
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (not_le.1 h)]; ring

theorem twoPi_lt (m : ℕ) : twoPiNum m < 2 ^ (m + 7) := by
  have hpi := Real.pi_lt_d2
  have h1 : (twoPiNum m : ℝ) ≤ 2 * Real.pi * 2 ^ qPi m := by
    unfold twoPiNum; exact Nat.floor_le (by positivity)
  have h2 : (2 : ℝ) * Real.pi * 2 ^ qPi m < 2 ^ (m + 7) := by
    rw [qPi, show m + 7 = m + 4 + 3 by ring, pow_add (2 : ℝ) (m + 4) 3]
    have : (0 : ℝ) < 2 ^ (m + 4) := by positivity
    nlinarith
  exact_mod_cast h1.trans_lt h2

/-- **An `angOut` word.** At a fixed point of `outB m W F p` with the word `k ≤ 2^(m+7)` at `F`,
the word at `p + 2` is `angOut m k`. -/
theorem outB_val {m W F p k : ℕ} {G : ℕ → ℤ} (hfix : IsFix (outB m W F p) G p) (hF : G F = k)
    (hk : k ≤ 2 ^ (m + 7)) (hW : 2 * m + 16 < W - 1) :
    G (p + 2) = (angOut m k : ℤ) ∧ (G p).natAbs ≤ 2 ^ (2 * m + 15) ∧
      (G (p + 1)).natAbs ≤ 1 := by
  have h0 := hfix 0 (by simp [outB])
  have h1 := hfix 1 (by simp [outB])
  have h2 := hfix 2 (by simp [outB])
  simp only [outB, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1 h2
  set N := (k * twoPiNum m + 2 ^ (m + 10)) / 2 ^ (m + 11) with hN
  have hp : G p = (N : ℤ) := by
    rw [h0]; simp only [outN, eval, hF]
    rw [hN, Int.natCast_div]; push_cast; rfl
  have hT := twoPi_lt m
  have hkT : k * twoPiNum m ≤ 2 ^ (m + 7) * 2 ^ (m + 7) := Nat.mul_le_mul hk hT.le
  have hNb : N ≤ 2 ^ (2 * m + 15) := by
    have : N ≤ k * twoPiNum m + 2 ^ (m + 10) := Nat.div_le_self _ _
    have e1 : 2 ^ (m + 7) * 2 ^ (m + 7) = 2 ^ (2 * m + 14) := by rw [← pow_add]; congr 1; omega
    have e2 : 2 ^ (m + 10) ≤ 2 ^ (2 * m + 14) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2 ^ (2 * m + 15) = 2 * 2 ^ (2 * m + 14) := by rw [pow_succ]; ring
    omega
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hmN : 2 ^ m ≤ 2 ^ (2 * m + 15) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hin : (sub (var p) (cst (2 ^ m))).eval G = (N : ℤ) - 2 ^ m := by simp only [eval, hp]
  have hR : InRange W ((sub (var p) (cst (2 ^ m))).eval G) := by
    rw [hin]
    have a1 : ((2 ^ m : ℕ) : ℤ) ≤ ((2 ^ (2 * m + 15) : ℕ) : ℤ) := by exact_mod_cast hmN
    have a2 : (N : ℤ) ≤ ((2 ^ (2 * m + 15) : ℕ) : ℤ) := by exact_mod_cast hNb
    have a3 : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
    have a4 : (2 : ℤ) ^ (2 * m + 16) = 2 * 2 ^ (2 * m + 15) := by rw [pow_succ]; ring
    have a5 : (0 : ℤ) ≤ 2 ^ m := by positivity
    push_cast at a1 a2
    exact inR' (n := 2 * m + 16) (by linarith) (by linarith) (by omega)
  have hg : G (p + 1) = if 2 ^ m ≤ N then 1 else 0 := by
    rw [h1, gE, eval_geZ G _ hR, hin]
    by_cases hc : 2 ^ m ≤ N
    · have : ((2 ^ m : ℕ) : ℤ) ≤ N := by exact_mod_cast hc
      push_cast at this
      rw [ite_eq_left (by linarith), ite_eq_left hc]
    · have : (N : ℤ) < ((2 ^ m : ℕ) : ℤ) := by exact_mod_cast not_le.1 hc
      push_cast at this
      rw [ite_eq_right (by linarith), ite_eq_right hc]
  refine ⟨?_, ?_, ?_⟩
  · rw [h2, capE]
    simp only [eval, hp, hg]
    unfold angOut
    rw [show bA m + qPi m - m - 1 = m + 10 by unfold bA qPi; omega,
      show bA m + qPi m - m = m + 11 by unfold bA qPi; omega, ← hN]
    by_cases hc : 2 ^ m ≤ N
    · rw [ite_eq_left hc, min_eq_left (by omega)]
      push_cast [Nat.cast_sub hm1]
      ring
    · rw [ite_eq_right hc, min_eq_right (by omega)]
      ring
  · rw [hp, Int.natAbs_natCast]; exact hNb
  · rw [hg]; split_ifs <;> simp

/-- `N₁ = (X² + Y²) 4^t`. -/
def n1 (m : ℕ) (X Y : ℤ) : ℕ := (X.natAbs ^ 2 + Y.natAbs ^ 2) * 4 ^ (m + 8)

/-! ### The values -/

/-- **The inputs of the program**: a fixed point with the input words `X`, `Y` (at most
`2^(P+1)` in absolute value) and the word size. -/
structure PIn (P m W : ℕ) (G : ℕ → ℤ) (X Y : ℤ) : Prop where
  fix : IsFix (prog P m W) G 2
  h0 : G 0 = X
  h1 : G 1 = Y
  bX : |X| ≤ 2 ^ (P + 1)
  bY : |Y| ≤ 2 ^ (P + 1)
  hW : 6 * (P + m) + (precA m + 3) * (m + 6 + 1) + 99 < W - 1

namespace PIn

variable {P m W : ℕ} {G : ℕ → ℤ} {X Y : ℤ} (S : PIn P m W G X Y)
include S

theorem fixes : IsFix (blk1 m W) G 2 ∧ IsFix (SqC.Sq W (K1 P m) 8 9) G 9 ∧
    IsFix (AngC.Ang W (precA m) (m + 6) 5 6 (oA1 P m)) G (oA1 P m) ∧
    IsFix (blk2 P m W) G (o2 P m) ∧
    IsFix (SqC.Sq W (Qc P m + 1) (o2 P m + 1) (oS2 P m)) G (oS2 P m) ∧
    IsFix (AngC.Ang W (precA m) (m + 6) (pC P m) (o2 P m) (oA2 P m)) G (oA2 P m) ∧
    IsFix (outB m W (pFa P m) (o3 P m)) G (o3 P m) ∧
    IsFix [mul (var 7) (var (o3 P m + 2))] G (o3 P m + 3) ∧
    IsFix (outB m W (pFt P m) (o3 P m + 4)) G (o3 P m + 4) := by
  have h := S.fix
  unfold prog at h
  obtain ⟨a1, r1⟩ := fixSplit h (t' := 9) rfl
  obtain ⟨a2, r2⟩ := fixSplit r1 (t' := oA1 P m) (by rw [SqC.Sq_length])
  obtain ⟨a3, r3⟩ := fixSplit r2 (t' := o2 P m) (by rw [AngC.Ang_length])
  obtain ⟨a4, r4⟩ := fixSplit r3 (t' := oS2 P m) rfl
  obtain ⟨a5, r5⟩ := fixSplit r4 (t' := oA2 P m) (by rw [SqC.Sq_length])
  obtain ⟨a6, r6⟩ := fixSplit r5 (t' := o3 P m) (by rw [AngC.Ang_length])
  unfold blk3 at r6
  obtain ⟨a7, r7⟩ := fixSplit r6 (t' := o3 P m + 3) rfl
  obtain ⟨a8, a9⟩ := fixSplit r7 (t' := o3 P m + 4) rfl
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

omit S in
theorem e1 : (1 : ℤ) ≤ 2 ^ (P + 1) := one_le_pow₀ (by norm_num)

theorem aX_val : G 2 = |X| := by
  have h := S.fixes.1 0 (by simp [blk1])
  simp only [blk1, List.getElem_cons_zero] at h
  rw [h]; exact absE_val S.h0 S.bX (by have := S.hW; omega)

theorem aY_val : G 3 = |Y| := by
  have h := S.fixes.1 1 (by simp [blk1])
  simp only [blk1, List.getElem_cons_zero, List.getElem_cons_succ] at h
  rw [h]; exact absE_val S.h1 S.bY (by have := S.hW; omega)

theorem ord_val : G 4 = if |X| < |Y| then 1 else 0 := by
  have h := S.fixes.1 2 (by simp [blk1])
  simp only [blk1, List.getElem_cons_zero, List.getElem_cons_succ] at h
  have hev : (sub (sub (var 3) (var 2)) (cst 1)).eval G = |Y| - |X| - 1 := by
    simp only [eval, S.aX_val, S.aY_val]
  have hR : InRange W ((sub (sub (var 3) (var 2)) (cst 1)).eval G) := by
    rw [hev]
    have := S.bX; have := S.bY; have := abs_nonneg X; have := abs_nonneg Y; have : (1 : ℤ) ≤ 2 ^ (P + 1) := e1
    have e2 : (2 : ℤ) ^ (P + 2) = 2 * 2 ^ (P + 1) := by rw [pow_succ]; ring
    exact inR' (n := P + 2) (by linarith) (by linarith) (by have := S.hW; omega)
  rw [h, eval_geZ G _ hR, hev]
  by_cases hc : |X| < |Y|
  · rw [ite_eq_left (by omega), ite_eq_left hc]
  · rw [ite_eq_right (by omega), ite_eq_right hc]

theorem mx_val : G 5 = max |X| |Y| := by
  have h := S.fixes.1 3 (by simp [blk1])
  simp only [blk1, List.getElem_cons_zero, List.getElem_cons_succ] at h
  rw [h]; simp only [eval, S.aX_val, S.aY_val, S.ord_val]
  split_ifs with hc
  · rw [max_eq_right hc.le]; ring
  · rw [max_eq_left (not_lt.1 hc)]; ring

theorem mn_val : G 6 = min |X| |Y| := by
  have h := S.fixes.1 4 (by simp [blk1])
  simp only [blk1, List.getElem_cons_zero, List.getElem_cons_succ] at h
  rw [h]; simp only [eval, S.aX_val, S.aY_val, S.ord_val]
  split_ifs with hc
  · rw [min_eq_left hc.le]; ring
  · rw [min_eq_right (not_lt.1 hc)]; ring

theorem mx_bd : abs (max |X| |Y|) ≤ 2 ^ (P + 1) := by
  rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg X))]; exact max_le S.bX S.bY

theorem mn_bd : abs (min |X| |Y|) ≤ 2 ^ (P + 1) := by
  rw [abs_of_nonneg (le_min (abs_nonneg X) (abs_nonneg Y))]
  exact (min_le_left _ _).trans S.bX

theorem nz_val : G 7 = if X = 0 ∧ Y = 0 then 0 else 1 := by
  have h := S.fixes.1 5 (by simp [blk1])
  simp only [blk1, List.getElem_cons_zero, List.getElem_cons_succ] at h
  have hev : (sub (var 5) (cst 1)).eval G = max |X| |Y| - 1 := by simp only [eval, S.mx_val]
  have hR : InRange W ((sub (var 5) (cst 1)).eval G) := by
    rw [hev]
    obtain ⟨b1, b2⟩ := abs_le.1 S.mx_bd
    have : (1 : ℤ) ≤ 2 ^ (P + 1) := e1
    have e2 : (2 : ℤ) ^ (P + 2) = 2 * 2 ^ (P + 1) := by rw [pow_succ]; ring
    exact inR' (n := P + 2) (by linarith) (by linarith) (by have := S.hW; omega)
  rw [h, eval_geZ G _ hR, hev]
  by_cases hz : X = 0 ∧ Y = 0
  · obtain ⟨hx, hy⟩ := hz
    subst hx hy
    simp
  · have h1 : 1 ≤ max |X| |Y| := by
      rcases not_and_or.1 hz with hx | hx
      · have := abs_pos.2 hx; exact le_trans (by omega) (le_max_left _ _)
      · have := abs_pos.2 hx; exact le_trans (by omega) (le_max_right _ _)
    rw [ite_eq_left (by linarith), ite_eq_right hz]

theorem n1_val : G 8 = (n1 m X Y : ℤ) := by
  have h := S.fixes.1 6 (by simp [blk1])
  simp only [blk1, List.getElem_cons_zero, List.getElem_cons_succ] at h
  rw [h]; simp only [eval, S.h0, S.h1]
  unfold n1
  push_cast
  rw [sq_abs, sq_abs]
  ring

theorem nX : X.natAbs ≤ 2 ^ (P + 1) := natAbs_le_pow S.bX
theorem nY : Y.natAbs ≤ 2 ^ (P + 1) := natAbs_le_pow S.bY

theorem n1_lt : n1 m X Y < 4 ^ K1 P m := by
  have h4 : (2 ^ (P + 1)) ^ 2 = 4 ^ (P + 1) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hx2 : X.natAbs ^ 2 ≤ 4 ^ (P + 1) := h4 ▸ Nat.pow_le_pow_left S.nX 2
  have hy2 : Y.natAbs ^ 2 ≤ 4 ^ (P + 1) := h4 ▸ Nat.pow_le_pow_left S.nY 2
  have e : 4 ^ K1 P m = 4 * (4 ^ (P + 1) * 4 ^ (m + 8)) := by
    rw [show K1 P m = (P + 1 + (m + 8)) + 1 by simp only [K1]; omega, pow_succ', pow_add]
  unfold n1
  rw [e]
  have hp : 0 < 4 ^ (P + 1) * 4 ^ (m + 8) := by positivity
  calc (X.natAbs ^ 2 + Y.natAbs ^ 2) * 4 ^ (m + 8) ≤ (2 * 4 ^ (P + 1)) * 4 ^ (m + 8) :=
        Nat.mul_le_mul_right _ (by omega)
    _ < 4 * (4 ^ (P + 1) * 4 ^ (m + 8)) := by nlinarith

theorem sq1 : SqC.SIn W (K1 P m) 8 9 G (n1 m X Y) :=
  ⟨S.fixes.2.1, S.n1_val, S.n1_lt, by have := S.hW; fomega⟩

theorem r_val : G (pR P m) = (Nat.sqrt (n1 m X Y) : ℤ) := S.sq1.sqrt_val (by fomega)

theorem ang1 : AngC.AIn W (precA m) (m + 6) 5 6 (oA1 P m) G (acutePt X Y) 0 (P + 1) := by
  refine ⟨S.fixes.2.2.1, ?_, ?_, ?_, ?_, by unfold precA; omega, by omega,
    by have := S.hW; omega⟩
  · rw [S.mx_val]; simp [acutePt]
  · rw [S.mn_val]; simp [acutePt]
  · rw [S.mx_val]; exact natAbs_le_pow S.mx_bd
  · rw [S.mn_val]; exact natAbs_le_pow S.mn_bd

theorem fa_val : G (pFa P m) = (angleFloor (precA m) (bA m) (acutePt X Y) : ℤ) :=
  S.ang1.floor_val

omit S in
/-- The clip constant as a natural number. -/
theorem clipC_eq : clipC P m = ((3 * 2 ^ (P + tQ m - 2) : ℕ) : ℤ) := by
  rw [clipC, show P + tQ m - 2 = P + m + 6 by unfold tQ; omega]; push_cast; ring

omit S in
theorem sInt_le : sInt P m X Y ≤ 2 ^ Qc P m := by
  have h1 : sInt P m X Y ≤ 3 * 2 ^ (P + tQ m - 2) := Nat.min_le_right _ _
  rw [show P + tQ m - 2 = P + m + 6 by unfold tQ; omega] at h1
  have : 2 ^ Qc P m = 4 * 2 ^ (P + m + 6) := by
    rw [show Qc P m = P + m + 6 + 2 by unfold Qc; omega, pow_add]; ring
  omega

theorem sI_val : G (o2 P m) = (sInt P m X Y : ℤ) := by
  have h := S.fixes.2.2.2.1 0 (by simp [blk2])
  simp only [blk2, List.getElem_cons_zero, Nat.add_zero] at h
  have hc := clipC_eq (P := P) (m := m)
  have hrv := S.r_val
  have hRb : Nat.sqrt (n1 m X Y) ≤ 2 ^ K1 P m := (SqC.sqrt_lt_pow S.n1_lt).le
  have hcb : 3 * 2 ^ (P + tQ m - 2) ≤ 2 ^ K1 P m := by
    have h1 : P + tQ m - 2 = P + m + 6 := by unfold tQ; omega
    have h2 : 2 ^ K1 P m = 16 * 2 ^ (P + m + 6) := by
      rw [show K1 P m = P + m + 6 + 4 by unfold K1; omega, pow_add]; ring
    rw [h1, h2]; omega
  generalize hRd : Nat.sqrt (n1 m X Y) = R at hrv hRb
  generalize hcd : 3 * 2 ^ (P + tQ m - 2) = c at hc hcb
  have hev : (sub (var (pR P m)) (cst (clipC P m))).eval G = (R : ℤ) - c := by
    simp only [eval, hrv, hc]
  have hR : InRange W ((sub (var (pR P m)) (cst (clipC P m))).eval G) := by
    rw [hev]
    have a1 : (R : ℤ) ≤ ((2 ^ K1 P m : ℕ) : ℤ) := by exact_mod_cast hRb
    have a2 : (c : ℤ) ≤ ((2 ^ K1 P m : ℕ) : ℤ) := by exact_mod_cast hcb
    have a3 : (0 : ℤ) ≤ R := Int.natCast_nonneg _
    have a4 : (0 : ℤ) ≤ c := Int.natCast_nonneg _
    push_cast at a1 a2
    exact inR' (n := K1 P m) (by linarith) (by linarith) (by have := S.hW; fomega)
  rw [h]
  simp only [eval]
  rw [eval_geZ G _ hR, hev]
  simp only [hrv, hc]
  unfold sInt
  rw [show (X.natAbs ^ 2 + Y.natAbs ^ 2) * 4 ^ tQ m = n1 m X Y from rfl, hRd, hcd]
  by_cases hle : c ≤ R
  · have : (c : ℤ) ≤ (R : ℤ) := by exact_mod_cast hle
    rw [ite_eq_left (by linarith), min_eq_right hle]; ring
  · have : (R : ℤ) < (c : ℤ) := by exact_mod_cast not_le.1 hle
    rw [ite_eq_right (by linarith), min_eq_left (by omega)]; ring

/-- `N₂ = 4^Q - s²`. -/
theorem n2_val : G (o2 P m + 1) = ((4 ^ Qc P m - sInt P m X Y ^ 2 : ℕ) : ℤ) := by
  have h := S.fixes.2.2.2.1 1 (by simp [blk2])
  simp only [blk2, List.getElem_cons_zero, List.getElem_cons_succ] at h
  have hs : sInt P m X Y ^ 2 ≤ 4 ^ Qc P m := by
    have := Nat.pow_le_pow_left (sInt_le (P := P) (m := m) (X := X) (Y := Y)) 2
    rwa [← pow_mul, mul_comm, pow_mul, show (2 ^ 2 : ℕ) = 4 by norm_num] at this
  rw [h]; simp only [eval, S.sI_val]
  push_cast [hs]
  ring

omit S in
theorem n2_le : 4 ^ Qc P m - sInt P m X Y ^ 2 < 4 ^ (Qc P m + 1) := by
  have : 4 ^ (Qc P m + 1) = 4 * 4 ^ Qc P m := by rw [pow_succ]; ring
  have := Nat.one_le_pow (Qc P m) 4 (by norm_num)
  omega

theorem sq2 : SqC.SIn W (Qc P m + 1) (o2 P m + 1) (oS2 P m) G (4 ^ Qc P m - sInt P m X Y ^ 2) :=
  ⟨S.fixes.2.2.2.2.1, S.n2_val, n2_le, by have := S.hW; fomega⟩

theorem c_val : G (pC P m) = (cInt P m X Y : ℤ) := by
  rw [show pC P m = oS2 P m + (Qc P m + 1 - 1) from rfl, S.sq2.sqrt_val (by omega)]
  unfold cInt
  rw [show P + tQ m = Qc P m by unfold tQ Qc; omega]

theorem ang2 : AngC.AIn W (precA m) (m + 6) (pC P m) (o2 P m) (oA2 P m) G (clipPt P m X Y) 0
    (Qc P m + 1) := by
  refine ⟨S.fixes.2.2.2.2.2.1, ?_, ?_, ?_, ?_, by unfold precA; omega, by omega,
    by have := S.hW; fomega⟩
  · rw [S.c_val]
    show _ = ((cInt P m X Y : ℕ) : ℚ) * 2 ^ 0
    simp only [pow_zero, mul_one, Int.cast_natCast]
  · rw [S.sI_val]
    show _ = ((sInt P m X Y : ℕ) : ℚ) * 2 ^ 0
    simp only [pow_zero, mul_one, Int.cast_natCast]
  · exact S.sq2.bd (u := Qc P m + 1 - 1) (by omega)
  · rw [S.sI_val, Int.natAbs_natCast]
    exact (sInt_le (P := P) (m := m) (X := X) (Y := Y)).trans (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem ft_val : G (pFt P m) = (angleFloor (precA m) (bA m) (clipPt P m X Y) : ℤ) :=
  S.ang2.floor_val

theorem outA : G (o3 P m + 2) = (angOut m (angleFloor (precA m) (bA m) (acutePt X Y)) : ℤ) ∧
    (G (o3 P m)).natAbs ≤ 2 ^ (2 * m + 15) ∧ (G (o3 P m + 1)).natAbs ≤ 1 := by
  have hk : angleFloor (precA m) (bA m) (acutePt X Y) ≤ 2 ^ (m + 7) := by
    have h := S.ang1.floor_bd.2
    rw [S.ang1.floor_val] at h
    exact_mod_cast h
  exact outB_val S.fixes.2.2.2.2.2.2.1 S.fa_val hk (by have := S.hW; omega)

theorem outT : G (o3 P m + 4 + 2) =
      (angOut m (angleFloor (precA m) (bA m) (clipPt P m X Y)) : ℤ) ∧
    (G (o3 P m + 4)).natAbs ≤ 2 ^ (2 * m + 15) ∧ (G (o3 P m + 4 + 1)).natAbs ≤ 1 := by
  have hk : angleFloor (precA m) (bA m) (clipPt P m X Y) ≤ 2 ^ (m + 7) := by
    have h := S.ang2.floor_bd.2
    rw [S.ang2.floor_val] at h
    exact_mod_cast h
  exact outB_val S.fixes.2.2.2.2.2.2.2.2 S.ft_val hk (by have := S.hW; omega)

/-- **The acute-angle word.** -/
theorem al_val : G (o3 P m + 3) = (alNum m X Y : ℤ) := by
  have h := S.fixes.2.2.2.2.2.2.2.1 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at h
  rw [h]; simp only [eval, S.nz_val, S.outA.1]
  unfold alNum
  split_ifs <;> simp

/-- **The clipped-angle word.** -/
theorem th_val : G (o3 P m + 6) = (thNum P m X Y : ℤ) := by
  have h := S.outT.1
  rw [show o3 P m + 4 + 2 = o3 P m + 6 by omega] at h
  rw [h]; rfl

end PIn

end FAC

end FlagAngleProof

end Sec6

end LinearQuerySynthesis
