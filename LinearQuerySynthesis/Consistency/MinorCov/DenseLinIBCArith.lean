import LinearQuerySynthesis.Consistency.MinorCov.DenseLinRawCircuit
import LinearQuerySynthesis.Consistency.MinorCov.IBCEmitTools
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.RootTab
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.Isqrt

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-!
# Exact integer arithmetic and initialization subprograms for linear-width dense IBC generation

Provides the exact integer-mass, phase, and flag-residue bridges between a supplied dyadic vector
`y : Fin D → QC` (`∀ x, Bd (2 ^ bi) 2 (y x)`) and `Dense.recs`, `Dense.lo`, `Dense.valid`,
`GateRecord.flagH`, and `GateRecord.flagRes`, together with the first three subprograms of the
indexed bit-cost generator for `denseCircL D e y`:

* `denseInitP`: computes all scalar parameters, wire offsets, field width `denseWidthL D e`, and
  power-of-two constants into permanent registers `0 .. 30`.
* `denseRootTabsP`: populates the two root-of-unity tables `(prec e, bP e + 1)` and
  `(2 * bF e + 12, bF e + 1)` into arrays `1, 2` and `3, 4` via `W1x.rtP`.
* `denseSumP`: computes the exact integer total squared norm `totInt bi y` into register `31`.
-/

namespace LinearQuerySynthesis

namespace MinorCov

open Exec Elem Gen IBC IBC.W1jB IBC.W1x
open _root_.LinearQuerySynthesis.Dense

/-! ### 1. Dyadic input format and exact integer arithmetic bridges -/

section IntBridge

/-- Exact integer numerator of a dyadic rational `r` at scale `2^bi`. -/
def dyNum (bi : ℕ) (r : ℚ) : ℤ := (r * (2 ^ bi : ℚ)).num

theorem dyNum_eq_mul {bi : ℕ} {r : ℚ} (hd : r.den ∣ 2 ^ bi) :
    ((dyNum bi r : ℤ) : ℚ) = r * (2 ^ bi : ℚ) := by
  obtain ⟨k, hk⟩ := hd
  have h1 : r * (2 ^ bi : ℚ) = ((r.num * (k : ℤ) : ℤ) : ℚ) := by
    have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
    have hr := Rat.num_div_den r
    have h2 : ((2 ^ bi : ℕ) : ℚ) = (r.den : ℚ) * (k : ℚ) := by exact_mod_cast hk
    calc r * (2 ^ bi : ℚ)
        = ((r.num : ℚ) / (r.den : ℚ)) * ((2 ^ bi : ℕ) : ℚ) := by rw [hr]; push_cast; rfl
      _ = ((r.num : ℚ) / (r.den : ℚ)) * ((r.den : ℚ) * (k : ℚ)) := by rw [h2]
      _ = (r.num : ℚ) * (k : ℚ) := by field_simp
      _ = ((r.num * (k : ℤ) : ℤ) : ℚ) := by push_cast; rfl
  unfold dyNum
  rw [h1, Rat.num_intCast]

theorem dyNum_div {bi : ℕ} {r : ℚ} (hd : r.den ∣ 2 ^ bi) :
    ((dyNum bi r : ℤ) : ℚ) / (2 ^ bi : ℚ) = r := by
  rw [dyNum_eq_mul hd]
  have h2 : (2 ^ bi : ℚ) ≠ 0 := by positivity
  field_simp

theorem dyNum_natAbs_lt {bi : ℕ} {z : QC} (hb : Bd (2 ^ bi) 2 z) :
    (dyNum bi z.re).natAbs < 2 ^ (bi + 2) ∧ (dyNum bi z.im).natAbs < 2 ^ (bi + 2) := by
  have hre : |(z.re : ℝ)| ≤ 2 := by
    calc |(z.re : ℝ)| = |(QC.toC z).re| := rfl
      _ ≤ ‖QC.toC z‖ := Complex.abs_re_le_norm (QC.toC z)
      _ ≤ 2 := hb.2
  have him : |(z.im : ℝ)| ≤ 2 := by
    calc |(z.im : ℝ)| = |(QC.toC z).im| := rfl
      _ ≤ ‖QC.toC z‖ := Complex.abs_im_le_norm (QC.toC z)
      _ ≤ 2 := hb.2
  have aux : ∀ r : ℚ, r.den ∣ 2 ^ bi → |(r : ℝ)| ≤ 2 → (dyNum bi r).natAbs < 2 ^ (bi + 2) := by
    intro r hd hr
    have hq := dyNum_eq_mul hd
    have hR : ((dyNum bi r : ℤ) : ℝ) = (r : ℝ) * (2 : ℝ) ^ bi := by
      have h' := congrArg (fun x : ℚ => (x : ℝ)) hq
      simpa using h'
    have habs : ((dyNum bi r).natAbs : ℝ) ≤ 2 * (2 : ℝ) ^ bi := by
      have h1 : (((dyNum bi r).natAbs : ℕ) : ℝ) = |((dyNum bi r : ℤ) : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ bi := by positivity
      rw [h1, hR, abs_mul, abs_of_nonneg h2pos]
      exact mul_le_mul_of_nonneg_right hr h2pos
    have hlt : ((dyNum bi r).natAbs : ℝ) < ((2 ^ (bi + 2) : ℕ) : ℝ) := by
      have hpow : ((2 ^ (bi + 2) : ℕ) : ℝ) = 4 * (2 : ℝ) ^ bi := by
        push_cast; rw [pow_add]; ring
      have hpos : (0 : ℝ) < (2 : ℝ) ^ bi := by positivity
      linarith
    exact_mod_cast hlt
  exact ⟨aux z.re hb.1.1 hre, aux z.im hb.1.2 him⟩

/-- Machine input for the linear-width dense state generator:
registers `0, 1, 2` hold `(D, e, bi)` and array `0` holds the `2 * D` integer numerators
`[dyNum bi (y x).re, dyNum bi (y x).im]` for `x = 0, …, D - 1`. -/
def denseIn (D e bi : ℕ) (y : Fin D → QC) : IBC.Input :=
  IBC.Input.ofLists [(D : ℤ), (e : ℤ), (bi : ℤ)]
    [(List.finRange D).flatMap fun x => [dyNum bi (y x).re, dyNum bi (y x).im]]

theorem flatMap_pair_getD {α β : Type*} (f g : α → β) (d : β) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length),
      (l.flatMap fun a => [f a, g a]).getD (2 * i) d = f (l[i]'hi) ∧
      (l.flatMap fun a => [f a, g a]).getD (2 * i + 1) d = g (l[i]'hi)
  | [], _, hi => by simp at hi
  | a :: l, 0, _ => by simp
  | a :: l, i + 1, hi => by
    have hi' : i < l.length := by simp at hi; omega
    have h := flatMap_pair_getD f g d l i hi'
    have e1 : 2 * (i + 1) = (2 * i) + 2 := by omega
    have e2 : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
    simpa [List.flatMap_cons, e1, e2] using h

theorem denseIn_arr0_re {D e bi : ℕ} (y : Fin D → QC) (x : Fin D) :
    (denseIn D e bi y).arr 0 (2 * x.val) = dyNum bi (y x).re := by
  unfold denseIn IBC.Input.ofLists
  simp only [List.getD_cons_zero]
  have h := (flatMap_pair_getD (fun z : Fin D => dyNum bi (y z).re)
    (fun z : Fin D => dyNum bi (y z).im) (0 : ℤ) (List.finRange D) x.val
    (by rw [List.length_finRange]; exact x.2)).1
  simpa [List.getElem_finRange] using h

theorem denseIn_arr0_im {D e bi : ℕ} (y : Fin D → QC) (x : Fin D) :
    (denseIn D e bi y).arr 0 (2 * x.val + 1) = dyNum bi (y x).im := by
  unfold denseIn IBC.Input.ofLists
  simp only [List.getD_cons_zero]
  have h := (flatMap_pair_getD (fun z : Fin D => dyNum bi (y z).re)
    (fun z : Fin D => dyNum bi (y z).im) (0 : ℤ) (List.finRange D) x.val
    (by rw [List.length_finRange]; exact x.2)).2
  simpa [List.getElem_finRange] using h

/-- Exact integer squared norm `(2^bi * re)^2 + (2^bi * im)^2` of `y x`. -/
def nmInt (bi : ℕ) {D : ℕ} (y : Fin D → QC) (x : Fin D) : ℕ :=
  (dyNum bi (y x).re).natAbs ^ 2 + (dyNum bi (y x).im).natAbs ^ 2

/-- Exact integer total squared norm `∑_x nmInt bi y x`. -/
def totInt (bi : ℕ) {D : ℕ} (y : Fin D → QC) : ℕ :=
  ∑ x : Fin D, nmInt bi y x

/-- Exact integer cumulative mass strictly before index `k`. -/
def cumInt (bi : ℕ) {D : ℕ} (y : Fin D → QC) (k : ℕ) : ℕ :=
  ∑ j : Fin D, if j.val < k then nmInt bi y j else 0

theorem nmInt_eq_int {bi D : ℕ} (y : Fin D → QC) (x : Fin D) :
    ((nmInt bi y x : ℕ) : ℤ) = dyNum bi (y x).re * dyNum bi (y x).re +
      dyNum bi (y x).im * dyNum bi (y x).im := by
  unfold nmInt
  push_cast
  rw [sq_abs, sq_abs, sq, sq]

theorem normSq_eq_nmInt {bi D : ℕ} {y : Fin D → QC} (x : Fin D) (hb : Bd (2 ^ bi) 2 (y x)) :
    QC.normSq (y x) = (nmInt bi y x : ℚ) / (4 ^ bi : ℚ) := by
  have hre := dyNum_div hb.1.1
  have him := dyNum_div hb.1.2
  have h4 : (4 ^ bi : ℚ) = (2 ^ bi : ℚ) * (2 ^ bi : ℚ) := by
    rw [show (4 : ℚ) = 2 * 2 by norm_num, mul_pow]
  have hsq : ∀ a : ℤ, ((a.natAbs ^ 2 : ℕ) : ℚ) = (a : ℚ) * (a : ℚ) := fun a => by
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natCast_natAbs, Int.cast_pow, Int.cast_abs, sq_abs, sq]
  rw [QC.normSq, ← hre, ← him]
  unfold nmInt
  rw [Nat.cast_add, hsq, hsq, h4]
  field_simp

theorem tot_eq_totInt {bi D : ℕ} {y : Fin D → QC} (hb : ∀ x, Bd (2 ^ bi) 2 (y x)) :
    tot D y = (totInt bi y : ℚ) / (4 ^ bi : ℚ) := by
  unfold tot totInt
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => normSq_eq_nmInt x (hb x)

theorem nmInt_lt {bi D : ℕ} {y : Fin D → QC} (x : Fin D) (hb : Bd (2 ^ bi) 2 (y x)) :
    nmInt bi y x < 2 ^ (2 * bi + 5) := by
  have ⟨h1, h2⟩ := dyNum_natAbs_lt hb
  unfold nmInt
  have hs1 : (dyNum bi (y x).re).natAbs ^ 2 < 2 ^ (2 * bi + 4) := by
    have : 2 ^ (bi + 2) * 2 ^ (bi + 2) = 2 ^ (2 * bi + 4) := by rw [← pow_add]; congr 1; ring
    rw [sq, ← this]; exact Nat.mul_lt_mul'' h1 h1
  have hs2 : (dyNum bi (y x).im).natAbs ^ 2 < 2 ^ (2 * bi + 4) := by
    have : 2 ^ (bi + 2) * 2 ^ (bi + 2) = 2 ^ (2 * bi + 4) := by rw [← pow_add]; congr 1; ring
    rw [sq, ← this]; exact Nat.mul_lt_mul'' h2 h2
  have h5 : 2 ^ (2 * bi + 5) = 2 ^ (2 * bi + 4) + 2 ^ (2 * bi + 4) := by rw [pow_succ]; ring
  omega

theorem totInt_lt {bi D : ℕ} {y : Fin D → QC} (hb : ∀ x, Bd (2 ^ bi) 2 (y x)) :
    totInt bi y < 2 ^ (Nat.clog 2 D + 2 * bi + 5) := by
  unfold totInt
  have hle : ∑ x : Fin D, nmInt bi y x ≤ ∑ _x : Fin D, (2 ^ (2 * bi + 5) - 1) :=
    Finset.sum_le_sum fun x _ => Nat.le_sub_one_of_lt (nmInt_lt x (hb x))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hD : D ≤ 2 ^ Nat.clog 2 D := card_le D
  have hpos : 0 < 2 ^ (2 * bi + 5) := Nat.two_pow_pos _
  have h1 : D * (2 ^ (2 * bi + 5) - 1) < 2 ^ Nat.clog 2 D * 2 ^ (2 * bi + 5) := by
    by_cases hD0 : D = 0
    · rw [hD0, zero_mul]; exact Nat.mul_pos (Nat.two_pow_pos _) hpos
    · have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
      calc D * (2 ^ (2 * bi + 5) - 1) < D * 2 ^ (2 * bi + 5) :=
            Nat.mul_lt_mul_of_pos_left (by omega) hDpos
        _ ≤ 2 ^ Nat.clog 2 D * 2 ^ (2 * bi + 5) := Nat.mul_le_mul_right _ hD
  rw [← pow_add] at h1
  have he : Nat.clog 2 D + (2 * bi + 5) = Nat.clog 2 D + 2 * bi + 5 := by omega
  rw [he] at h1
  exact lt_of_le_of_lt hle h1

theorem cumInt_zero (bi D : ℕ) (y : Fin D → QC) : cumInt bi y 0 = 0 := by
  simp [cumInt]

theorem cumInt_succ {bi D : ℕ} (y : Fin D → QC) (x : Fin D) :
    cumInt bi y (x.val + 1) = cumInt bi y x.val + nmInt bi y x := by
  unfold cumInt
  have h1 : nmInt bi y x = ∑ j : Fin D, if j = x then nmInt bi y j else 0 := by
    simp
  have h2 : ∑ j : Fin D, (if j.val < x.val + 1 then nmInt bi y j else 0) =
      ∑ j : Fin D, ((if j.val < x.val then nmInt bi y j else 0) +
        (if j = x then nmInt bi y j else 0)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : j.val < x.val
    · have hne : j ≠ x := fun h => by subst h; omega
      have hlt' : j.val < x.val + 1 := by omega
      simp [hlt, hne, hlt']
    · by_cases heq : j = x
      · subst heq; simp
      · have hne : j.val ≠ x.val := fun h => heq (Fin.ext h)
        have hlt' : ¬ j.val < x.val + 1 := by omega
        simp [hlt, heq, hlt']
  rw [h2, Finset.sum_add_distrib, ← h1]

theorem cumInt_le_totInt {bi D : ℕ} (y : Fin D → QC) (k : ℕ) : cumInt bi y k ≤ totInt bi y := by
  unfold cumInt totInt
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs <;> omega

theorem floor_nat_div_eq (a b : ℕ) (hb : 0 < b) :
    ⌊(a : ℚ) / (b : ℚ)⌋₊ = a / b := by
  apply le_antisymm
  · refine Nat.lt_succ_iff.1 ((Nat.floor_lt (by positivity)).2 ?_)
    have hdiv : a < (a / b + 1) * b := by
      have := Nat.div_add_mod a b
      have := Nat.mod_lt a hb
      nlinarith
    have hbq : (0 : ℚ) < b := Nat.cast_pos.2 hb
    rw [div_lt_iff₀ hbq]
    exact_mod_cast hdiv
  · rw [Nat.le_floor_iff (by positivity)]
    have hdiv : (a / b) * b ≤ a := Nat.div_mul_le_self a b
    have hbq : (0 : ℚ) < b := Nat.cast_pos.2 hb
    rw [le_div_iff₀ hbq]
    exact_mod_cast hdiv

/-- Exact integer formula for `Dense.recs`, `Dense.lo`, and `Dense.valid`. -/
theorem dense_int_mass_eq {D e bi : ℕ} [NeZero D] {y : Fin D → QC}
    (hb : ∀ x, Bd (2 ^ bi) 2 (y x)) :
    (valid D e y = decide (0 < totInt bi y)) ∧
    (∀ x : Fin D,
      lo D e y x = (if totInt bi y = 0 then 0 else Qn D e * cumInt bi y x.val / totInt bi y) ∧
      lo D e y x + (recs D e y).len x =
        (if totInt bi y = 0 then 0 else Qn D e * (cumInt bi y x.val + nmInt bi y x) / totInt bi y) ∧
      (recs D e y).len x =
        (if totInt bi y = 0 then 0 else
          Qn D e * (cumInt bi y x.val + nmInt bi y x) / totInt bi y -
            Qn D e * cumInt bi y x.val / totInt bi y)) := by
  have hlabels : Enum.labels (Fin D) = List.finRange D := by
    unfold Enum.labels
    refine List.ext_getElem (by simp [Enum.card]) fun i h1 h2 => ?_
    apply Fin.ext; simp [Enum.equiv]; rfl
  by_cases hS0 : totInt bi y = 0
  · have htot0 : tot D y = 0 := by rw [tot_eq_totInt hb, hS0]; simp
    have hmass0 : mass D y = fun _ => 0 := by funext x; simp [mass, htot0]
    have hlen0 : ∀ x, (recs D e y).len x = 0 := fun x => by
      have haux : ∀ (ys : List (Fin D)), lensAux (Qn D e) (fun _ => (0 : ℚ)) ys 0 x = 0 := by
        intro ys
        induction ys with
        | nil => rfl
        | cons z zs ih => simp [lensAux, ih]
      change lensQ (Qn D e) (mass D y) (Enum.labels (Fin D)) x = 0
      rw [hmass0]; exact haux _
    have hlo0 : ∀ x, lo D e y x = 0 := fun x => by
      unfold lo ivLeft
      simp [hlen0]
    have hval0 : valid D e y = false := by
      unfold valid
      have hsum : ∑ x : Fin D, (recs D e y).len x = 0 := by simp [hlen0]
      have hQpos : 0 < Qn D e := Nat.two_pow_pos _
      rw [hsum]; simp [Nat.ne_of_lt hQpos]
    refine ⟨by simp [hval0, hS0], fun x => by simp [hS0, hlo0, hlen0]⟩
  · have hSpos : 0 < totInt bi y := Nat.pos_of_ne_zero hS0
    have hmass : ∀ x : Fin D, mass D y x = (nmInt bi y x : ℚ) / (totInt bi y : ℚ) := fun x => by
      unfold mass
      rw [normSq_eq_nmInt x (hb x), tot_eq_totInt hb]
      have h4 : (4 ^ bi : ℚ) ≠ 0 := by positivity
      field_simp
    -- Helper on tails of `finRange D`
    have htail : ∀ (k : ℕ) (hk : k ≤ D) (x : Fin D), k ≤ x.val →
        lensAux (Qn D e) (mass D y) ((List.finRange D).drop k)
            ((cumInt bi y k : ℚ) / (totInt bi y : ℚ)) x =
          Qn D e * (cumInt bi y x.val + nmInt bi y x) / totInt bi y -
            Qn D e * cumInt bi y x.val / totInt bi y := by
      intro k hk
      induction hrem : D - k generalizing k with
      | zero =>
        intro x hkx; exfalso; omega
      | succ r ih =>
        intro x hkx
        have hkD : k < D := by omega
        set xk : Fin D := ⟨k, hkD⟩
        have hdrop : (List.finRange D).drop k = xk :: (List.finRange D).drop (k + 1) := by
          rw [List.drop_eq_getElem_cons (by rw [List.length_finRange]; exact hkD)]
          simp [xk]
        rw [hdrop, lensAux]
        by_cases hxxk : x = xk
        · subst hxxk
          simp only [↓reduceIte, xk]
          rw [hmass ⟨k, hkD⟩]
          have h1 : (Qn D e : ℚ) * ((cumInt bi y k : ℚ) / (totInt bi y : ℚ) +
              (nmInt bi y ⟨k, hkD⟩ : ℚ) / (totInt bi y : ℚ)) =
              ((Qn D e * (cumInt bi y k + nmInt bi y ⟨k, hkD⟩) : ℕ) : ℚ) / (totInt bi y : ℚ) := by
            push_cast; ring
          have h2 : (Qn D e : ℚ) * ((cumInt bi y k : ℚ) / (totInt bi y : ℚ)) =
              ((Qn D e * cumInt bi y k : ℕ) : ℚ) / (totInt bi y : ℚ) := by
            push_cast; ring
          rw [h1, h2, floor_nat_div_eq _ _ hSpos, floor_nat_div_eq _ _ hSpos]
        · have hne : x.val ≠ k := fun h => hxxk (Fin.ext h)
          have hkx' : k + 1 ≤ x.val := by omega
          simp only [hxxk, ↓reduceIte]
          have hadd : (cumInt bi y k : ℚ) / (totInt bi y : ℚ) + mass D y xk =
              (cumInt bi y (k + 1) : ℚ) / (totInt bi y : ℚ) := by
            rw [hmass xk, cumInt_succ y xk]; push_cast; ring
          rw [hadd]
          exact ih (k + 1) (by omega) (by omega) x hkx'
    have hlen : ∀ x : Fin D, (recs D e y).len x =
        Qn D e * (cumInt bi y x.val + nmInt bi y x) / totInt bi y -
          Qn D e * cumInt bi y x.val / totInt bi y := fun x => by
      change lensAux (Qn D e) (mass D y) (Enum.labels (Fin D)) 0 x = _
      rw [hlabels]
      have h0 := htail 0 (Nat.zero_le D) x (Nat.zero_le _)
      simpa [cumInt_zero] using h0
    have hlo_aux : ∀ (k : ℕ) (hk : k ≤ D),
        (∑ j : Fin D, if j.val < k then (recs D e y).len j else 0) =
          Qn D e * cumInt bi y k / totInt bi y := by
      intro k hk
      induction k with
      | zero => simp [cumInt_zero]
      | succ k ih =>
        have hkD : k < D := by omega
        set xk : Fin D := ⟨k, hkD⟩
        have hsplit : (∑ j : Fin D, if j.val < k + 1 then (recs D e y).len j else 0) =
            (∑ j : Fin D, if j.val < k then (recs D e y).len j else 0) + (recs D e y).len xk := by
          have h1 : (recs D e y).len xk = ∑ j : Fin D, if j = xk then (recs D e y).len j else 0 := by simp
          rw [h1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hlt : j.val < k
          · have hne : j ≠ xk := fun h => by subst h; dsimp only [xk] at hlt; omega
            have hlt' : j.val < k + 1 := by omega
            simp [hlt, hne, hlt']
          · by_cases heq : j = xk
            · subst heq; simp [xk]
            · have hne : j.val ≠ k := fun h => heq (Fin.ext h)
              have hlt' : ¬ j.val < k + 1 := by omega
              simp [hlt, heq, hlt']
        rw [hsplit, ih (by omega), hlen xk]
        have hxk : xk.val = k := rfl
        have hcs := cumInt_succ (bi := bi) y xk
        rw [hxk] at hcs ⊢
        rw [hcs]
        have hmono : Qn D e * cumInt bi y k / totInt bi y ≤
            Qn D e * (cumInt bi y k + nmInt bi y xk) / totInt bi y :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
        omega
    have hlo : ∀ x : Fin D, lo D e y x = Qn D e * cumInt bi y x.val / totInt bi y := fun x => by
      have h1 : lo D e y x = ∑ j : Fin D, if j.val < x.val then (recs D e y).len j else 0 := by
        unfold lo ivLeft
        have hstep : ∀ (k : ℕ) (hk : k ≤ D),
            (∑ j : Fin k, (recs D e y).len (Enum.equiv.symm (Fin.castLE hk j))) =
              ∑ j : Fin D, if j.val < k then (recs D e y).len j else 0 := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Fin.sum_univ_castSucc]
            have hcast : ∀ i : Fin k, Fin.castLE hk i.castSucc = Fin.castLE (by omega) i := fun _ => Fin.ext rfl
            simp_rw [hcast]
            rw [ih (by omega)]
            have hlast : (Enum.equiv.symm (Fin.castLE hk (Fin.last k)) : Fin D) = ⟨k, by omega⟩ := rfl
            rw [hlast]
            set xk : Fin D := ⟨k, by omega⟩
            have h1' : (recs D e y).len xk = ∑ j : Fin D, if j = xk then (recs D e y).len j else 0 := by simp
            rw [h1', ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hlt : j.val < k
            · have hne : j ≠ xk := fun h => by subst h; dsimp only [xk] at hlt; omega
              have hlt' : j.val < k + 1 := by omega
              simp [hlt, hne, hlt']
            · by_cases heq : j = xk
              · subst heq; simp [xk]
              · have hne : j.val ≠ k := fun h => heq (Fin.ext h)
                have hlt' : ¬ j.val < k + 1 := by omega
                simp [hlt, heq, hlt']
        exact hstep x.val (le_of_lt x.2)
      rw [h1]
      exact hlo_aux x.val (le_of_lt x.2)
    have hsum_all : ∑ x : Fin D, (recs D e y).len x = Qn D e := by
      have h1 := hlo_aux D le_rfl
      have h2 : ∑ j : Fin D, (if j.val < D then (recs D e y).len j else 0) =
          ∑ j : Fin D, (recs D e y).len j := by
        refine Finset.sum_congr rfl fun j _ => by simp [j.2]
      have h3 : cumInt bi y D = totInt bi y := by
        unfold cumInt totInt
        refine Finset.sum_congr rfl fun j _ => by simp [j.2]
      rw [h2, h3, Nat.mul_div_cancel _ hSpos] at h1
      exact h1
    refine ⟨by simp [valid, hsum_all, hSpos], fun x => ?_⟩
    simp only [hS0, ↓reduceIte, hlo x, hlen x]
    have hmono : Qn D e * cumInt bi y x.val / totInt bi y ≤
        Qn D e * (cumInt bi y x.val + nmInt bi y x) / totInt bi y :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    exact ⟨trivial, by omega, trivial⟩

/-- Exact integer angle index for `y x` matches `(recs D e y).ph x`. -/
theorem ph_intAngleIdx_eq {D e bi : ℕ} [NeZero D] {y : Fin D → QC} (x : Fin D)
    (hb : Bd (2 ^ bi) 2 (y x)) :
    intAngleIdx (prec e) (bP e) (dyNum bi (y x).re) (dyNum bi (y x).im) = (recs D e y).ph x := by
  have hbP : 2 ≤ bP e := by unfold bP; omega
  have hpos : (0 : ℚ) < (2 ^ bi : ℚ) := by positivity
  have h := intAngleIdx_eq_angleIdx (prec e) (bP e) hbP (dyNum bi (y x).re) (dyNum bi (y x).im)
    (scale := (2 ^ bi : ℚ)) hpos
  have hz : (⟨(dyNum bi (y x).re : ℚ) / (2 ^ bi : ℚ), (dyNum bi (y x).im : ℚ) / (2 ^ bi : ℚ)⟩ : QC) = y x := by
    apply QC.ext
    · exact dyNum_div hb.1.1
    · exact dyNum_div hb.1.2
  rw [hz] at h
  exact h

/-- Newton `isqrt` + `intAngleIdx` yields `flagRes (bF e) d` exactly for every `1 ≤ d ≤ Qn D e`. -/
theorem flagZ_newton_exact {D e d : ℕ} (hd1 : 1 ≤ d) (hdQ : d ≤ Qn D e) :
    let h := Nat.clog 2 d
    let s := 2 * bF e + 10
    let N_sq := 2 ^ h * (4 * d - 2 ^ h) * 4 ^ s
    let x₀ := 2 * 2 ^ h * 2 ^ s
    N_sq < (x₀ + 1) * (x₀ + 1) ∧
    x₀ * x₀ ≤ 4 * N_sq ∧
    Nat.log 2 (Nat.size N_sq) + 2 ≤ 2 * q D e + 4 * bF e + 24 ∧
    N_sq < 2 ^ (2 * q D e + 2 * s + 2) ∧
    intAngleIdx (2 * bF e + 12) (bF e)
      (((2 * d - 2 ^ h) * 2 ^ s : ℕ) : ℤ) ((Nat.sqrt N_sq : ℕ) : ℤ) = flagRes (bF e) d := by
  set h := Nat.clog 2 d
  set s := 2 * bF e + 10
  set N_sq := 2 ^ h * (4 * d - 2 ^ h) * 4 ^ s
  set x₀ := 2 * 2 ^ h * 2 ^ s
  have hle : d ≤ 2 ^ h := Nat.le_pow_clog (by norm_num) d
  have h2h_le_2d : 2 ^ h ≤ 2 * d := by
    by_cases hd2 : d = 1
    · subst hd2; simp [h]
    · have hhpos : 1 ≤ h := by
        have : 0 < Nat.clog 2 d := Nat.clog_pos (by norm_num) (by omega)
        omega
      have hlt : 2 ^ (h - 1) < d := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
      have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
  have h4pow : 4 ^ s = 2 ^ s * 2 ^ s := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  have h4s_pos : 0 < 4 ^ s := Nat.pos_of_ne_zero (by positivity)
  have h2h_pos : 0 < 2 ^ h := Nat.two_pow_pos h
  have hN_lt_x0sq : N_sq < x₀ * x₀ := by
    have h1 : 4 * d - 2 ^ h < 4 * 2 ^ h := by omega
    have h2 : 2 ^ h * (4 * d - 2 ^ h) < 4 * 2 ^ h * 2 ^ h := by
      have := Nat.mul_lt_mul_of_pos_left h1 h2h_pos
      calc 2 ^ h * (4 * d - 2 ^ h) < 2 ^ h * (4 * 2 ^ h) := this
        _ = 4 * 2 ^ h * 2 ^ h := by ring
    have h3 : N_sq < (4 * 2 ^ h * 2 ^ h) * 4 ^ s := Nat.mul_lt_mul_of_pos_right h2 h4s_pos
    have hx : x₀ * x₀ = (4 * 2 ^ h * 2 ^ h) * 4 ^ s := by
      dsimp only [x₀]; rw [h4pow]; ring
    omega
  have hN_lt_x0p1 : N_sq < (x₀ + 1) * (x₀ + 1) := by nlinarith
  have hx0sq_le_4N : x₀ * x₀ ≤ 4 * N_sq := by
    have h1 : 2 ^ h ≤ 4 * d - 2 ^ h := by omega
    have h2 : 2 ^ h * 2 ^ h ≤ 2 ^ h * (4 * d - 2 ^ h) := Nat.mul_le_mul_left _ h1
    have h3 : (4 * 2 ^ h * 2 ^ h) * 4 ^ s ≤ 4 * N_sq := by
      have := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (4 ^ s) h2)
      calc (4 * 2 ^ h * 2 ^ h) * 4 ^ s = 4 * (2 ^ h * 2 ^ h * 4 ^ s) := by ring
        _ ≤ 4 * (2 ^ h * (4 * d - 2 ^ h) * 4 ^ s) := this
    have hx : x₀ * x₀ = (4 * 2 ^ h * 2 ^ h) * 4 ^ s := by
      dsimp only [x₀]; rw [h4pow]; ring
    omega
  have hh_le_q : h ≤ q D e := Nat.clog_le_of_le_pow hdQ
  have hN_pow : N_sq < 2 ^ (2 * q D e + 2 * s + 2) := by
    have hxpow : x₀ * x₀ = 2 ^ (2 * h + 2 * s + 2) := by
      dsimp only [x₀]
      have h4' : 4 = 2 ^ 2 := by norm_num
      calc 2 * 2 ^ h * 2 ^ s * (2 * 2 ^ h * 2 ^ s)
          = (2 ^ h * 2 ^ h) * (2 ^ s * 2 ^ s) * 4 := by ring
        _ = 2 ^ (2 * h) * 2 ^ (2 * s) * 2 ^ 2 := by
            rw [← pow_add, ← pow_add, show h + h = 2 * h by ring, show s + s = 2 * s by ring, h4']
        _ = 2 ^ (2 * h + 2 * s + 2) := by rw [← pow_add, ← pow_add]
    have hpow_le : 2 ^ (2 * h + 2 * s + 2) ≤ 2 ^ (2 * q D e + 2 * s + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlog : Nat.log 2 (Nat.size N_sq) + 2 ≤ 2 * q D e + 4 * bF e + 24 := by
    have hsize : Nat.size N_sq ≤ 2 * q D e + 2 * s + 2 := Nat.size_le.2 hN_pow
    have hlog_le : Nat.log 2 (Nat.size N_sq) ≤ Nat.size N_sq := Nat.log_le_self 2 _
    omega
  have hang : intAngleIdx (2 * bF e + 12) (bF e)
      (((2 * d - 2 ^ h) * 2 ^ s : ℕ) : ℤ) ((Nat.sqrt N_sq : ℕ) : ℤ) = flagRes (bF e) d := by
    have hbf : 2 ≤ bF e := by unfold bF; omega
    have hpos : (0 : ℚ) < (2 ^ s : ℚ) := by positivity
    have h1 := intAngleIdx_eq_angleIdx (2 * bF e + 12) (bF e) hbf
      (((2 * d - 2 ^ h) * 2 ^ s : ℕ) : ℤ) ((Nat.sqrt N_sq : ℕ) : ℤ) (scale := (2 ^ s : ℚ)) hpos
    have hfh : flagH d = h := flagH_eq_clog d
    have hre : ((((2 * d - 2 ^ h) * 2 ^ s : ℕ) : ℤ) : ℚ) / (2 ^ s : ℚ) =
        ((2 * d - 2 ^ flagH d : ℕ) : ℚ) := by
      rw [hfh]
      have h2s : (2 ^ s : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
    have him : (((Nat.sqrt N_sq : ℕ) : ℤ) : ℚ) / (2 ^ s : ℚ) =
        ((Nat.sqrt (2 ^ flagH d * (4 * d - 2 ^ flagH d) * 4 ^ s) : ℕ) : ℚ) / (2 ^ s : ℚ) := by
      rw [hfh]; push_cast; rfl
    have hz : (⟨((((2 * d - 2 ^ h) * 2 ^ s : ℕ) : ℤ) : ℚ) / (2 ^ s : ℚ),
        (((Nat.sqrt N_sq : ℕ) : ℤ) : ℚ) / (2 ^ s : ℚ)⟩ : QC) = flagZ s d := by
      apply QC.ext
      · exact hre
      · exact him
    rw [hz] at h1
    rw [h1]
    unfold flagRes
    simp [Nat.ne_of_gt hd1, s]
  exact ⟨hN_lt_x0p1, hx0sq_le_4N, hlog, hN_pow, hang⟩

end IntBridge

/-! ### 2. Global register layout and parameter-loaded invariant -/

section Layout

/-- Register index width `Zi = 8` (`2^8 = 256` addresses; we use registers `0 .. 79`, arrays `0 .. 4`). -/
abbrev denseZi : ℕ := 8

/-- Global bit-width bound `V` covering every scalar value during `denseGenProg`. -/
def denseV (D e bi : ℕ) : ℕ :=
  let M := Nat.clog 2 D + e + bi + 1
  4 * M ^ 2 + 200 * M + 300

/-- Predicate asserting that permanent parameter registers `0 .. 30` hold all constants of `(D, e, bi)`. -/
structure DenseRegsLoaded (D e bi : ℕ) (s : IBC.St) : Prop where
  r0  : s.reg 0  = (D : ℤ)
  r1  : s.reg 1  = (e : ℤ)
  r2  : s.reg 2  = (bi : ℤ)
  r3  : s.reg 3  = (K₁ D : ℤ)
  r4  : s.reg 4  = (q D e : ℤ)
  r5  : s.reg 5  = (bP e : ℤ)
  r6  : s.reg 6  = (bF e : ℤ)
  r7  : s.reg 7  = (K₂ D e : ℤ)
  r8  : s.reg 8  = (Kh D e : ℤ)
  r9  : s.reg 9  = (KD D e : ℤ)
  r10 : s.reg 10 = (nRawL D e : ℤ)
  r11 : s.reg 11 = (denseWidthL D e : ℤ)
  r12 : s.reg 12 = (nRawL D e : ℤ)
  r13 : s.reg 13 = ((nRawL D e + 1 : ℕ) : ℤ)
  r14 : s.reg 14 = (posTagL D e : ℤ)
  r15 : s.reg 15 = (posLabL D e : ℤ)
  r16 : s.reg 16 = (posOffL D e : ℤ)
  r17 : s.reg 17 = (K₁ D : ℤ)
  r18 : s.reg 18 = ((K₁ D + K₂ D e : ℕ) : ℤ)
  r19 : s.reg 19 = ((K₁ D + K₂ D e + Kh D e : ℕ) : ℤ)
  r20 : s.reg 20 = (Qn D e : ℤ)
  r21 : s.reg 21 = (Bn e : ℤ)
  r22 : s.reg 22 = ((2 ^ (bP e - 1) : ℕ) : ℤ)
  r23 : s.reg 23 = ((2 ^ bF e : ℕ) : ℤ)
  r24 : s.reg 24 = ((2 ^ (bF e - 1) : ℕ) : ℤ)
  r25 : s.reg 25 = ((2 ^ (2 * bF e + 10) : ℕ) : ℤ)
  r26 : s.reg 26 = ((4 ^ (2 * bF e + 10) : ℕ) : ℤ)
  r27 : s.reg 27 = ((nRawL D e + 5 + pRecOff D e : ℕ) : ℤ)
  r28 : s.reg 28 = ((2 * q D e + 4 * bF e + 24 : ℕ) : ℤ)
  r29 : s.reg 29 = 0
  r30 : s.reg 30 = (denseStepLen D e : ℤ)

theorem DenseRegsLoaded.of_frame {D e bi : ℕ} {s s' : IBC.St}
    (h : DenseRegsLoaded D e bi s) (hfr : ∀ r, r ≤ 30 → s'.reg r = s.reg r) :
    DenseRegsLoaded D e bi s' :=
  ⟨by rw [hfr 0 (by omega), h.r0], by rw [hfr 1 (by omega), h.r1], by rw [hfr 2 (by omega), h.r2],
   by rw [hfr 3 (by omega), h.r3], by rw [hfr 4 (by omega), h.r4], by rw [hfr 5 (by omega), h.r5],
   by rw [hfr 6 (by omega), h.r6], by rw [hfr 7 (by omega), h.r7], by rw [hfr 8 (by omega), h.r8],
   by rw [hfr 9 (by omega), h.r9], by rw [hfr 10 (by omega), h.r10], by rw [hfr 11 (by omega), h.r11],
   by rw [hfr 12 (by omega), h.r12], by rw [hfr 13 (by omega), h.r13], by rw [hfr 14 (by omega), h.r14],
   by rw [hfr 15 (by omega), h.r15], by rw [hfr 16 (by omega), h.r16], by rw [hfr 17 (by omega), h.r17],
   by rw [hfr 18 (by omega), h.r18], by rw [hfr 19 (by omega), h.r19], by rw [hfr 20 (by omega), h.r20],
   by rw [hfr 21 (by omega), h.r21], by rw [hfr 22 (by omega), h.r22], by rw [hfr 23 (by omega), h.r23],
   by rw [hfr 24 (by omega), h.r24], by rw [hfr 25 (by omega), h.r25], by rw [hfr 26 (by omega), h.r26],
   by rw [hfr 27 (by omega), h.r27], by rw [hfr 28 (by omega), h.r28], by rw [hfr 29 (by omega), h.r29],
   by rw [hfr 30 (by omega), h.r30]⟩

/-- Fast local helper tactic peeling nested `setReg` lookups without unfolding states. -/
macro "peel_setReg" : tactic =>
  `(tactic| repeat (first | rw [setReg_reg_self] | rw [setReg_reg_ne _ _ (by first | decide | omega)]))

/-- Helper: every linear expression `≤ 100 * M + 150` is bounded by `denseV D e bi`. -/
theorem denseV_ge (D e bi : ℕ) [NeZero D] :
    let M := Nat.clog 2 D + e + bi + 1
    denseV D e bi = 4 * M ^ 2 + 200 * M + 300 ∧ 504 ≤ denseV D e bi ∧
    Nat.clog 2 D + 2 ≤ denseV D e bi ∧
    2 * q D e + 4 * bF e + 30 ≤ denseV D e bi ∧
    denseWidthL D e + 2 ≤ denseV D e bi := by
  have h1 := denseWidthL_le D e
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold denseV; dsimp only; nlinarith
  · unfold denseV; dsimp only; nlinarith
  · unfold denseV q bF; dsimp only; nlinarith
  · unfold denseV; dsimp only; nlinarith

theorem denseV_ge_bi (D e bi : ℕ) : Nat.clog 2 D + 2 * bi + 6 ≤ denseV D e bi := by
  unfold denseV; dsimp only; nlinarith

theorem denseV_ge_qbi (D e bi : ℕ) : q D e + Nat.clog 2 D + 2 * bi + 5 ≤ denseV D e bi := by
  unfold denseV q; dsimp only; nlinarith

theorem denseV_ge_ph (D e bi : ℕ) :
    (bi + 2) + (bP e + 1) * (prec e + 2) + bP e + 5 ≤ denseV D e bi := by
  unfold denseV bP prec; dsimp only; nlinarith

theorem denseV_ge_fl (D e bi : ℕ) :
    (q D e + (2 * bF e + 10) + 2) + (bF e + 1) * (2 * bF e + 12 + 2) + bF e + 5 ≤ denseV D e bi := by
  unfold denseV q bF; dsimp only; nlinarith

theorem denseV_ge_K2 (D e bi : ℕ) : K₂ D e + 10 ≤ denseV D e bi := by
  unfold denseV K₂ q bP; dsimp only; nlinarith

/-- Convenient power-of-two bound `n < 2 ^ denseV D e bi` for any `n < 2 ^ k` with `k ≤ denseV`. -/
theorem lt_two_pow_denseV {D e bi n k : ℕ} (hn : n < 2 ^ k) (hk : k ≤ denseV D e bi) :
    n < 2 ^ denseV D e bi :=
  lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hk)

/-- Helper: `D < 2 ^ denseV D e bi`. -/
theorem D_lt_two_pow_denseV (D e bi : ℕ) [NeZero D] : D < 2 ^ denseV D e bi :=
  lt_two_pow_denseV (lt_of_le_of_lt (Nat.le_pow_clog (by norm_num) D) (Nat.pow_lt_pow_right (by norm_num) (by omega)))
    (denseV_ge D e bi).2.2.1

/-- Helper: any small linear expression in `Nat.clog 2 D, e, bi` is `< 2 ^ denseV D e bi`. -/
theorem lin_lt_two_pow_denseV {D e bi n : ℕ} (hn : n < 2 ^ (2 * (Nat.clog 2 D + e + bi + 1) + 30)) :
    n < 2 ^ denseV D e bi :=
  lt_two_pow_denseV hn (by unfold denseV; dsimp only; nlinarith)

end Layout

/-! ### 3. Subprogram 1: `denseInitP` (parameters, layout offsets, field width, powers of 2) -/

section InitSub

/-- Phase 1a-i: compute `K₁, q, bP, bF, K₂, Kh, KD, nRaw` into regs `3..10`. -/
def denseInit1aP : Prog :=
  -- 3: K₁ = clog2(D) using cap D (reg 0), scratch 60, 61
  .seq (clog2P 0 0 3 60 61)
  -- 4: q = K₁ + 2*e + 8
  (.seq (.ins (.op .add (.reg 60) (.reg 1) (.reg 1)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 3)))
  (.seq (.ins (.op .add (.reg 4) (.reg 60) (.imm 8)))
  -- 5: bP = e + 4; 6: bF = e + 6
  (.seq (.ins (.op .add (.reg 5) (.reg 1) (.imm 4)))
  (.seq (.ins (.op .add (.reg 6) (.reg 1) (.imm 6)))
  -- 7: K₂ = 2*q + bP + 2
  (.seq (.ins (.op .add (.reg 60) (.reg 4) (.reg 4)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 5)))
  (.seq (.ins (.op .add (.reg 7) (.reg 60) (.imm 2)))
  -- 8: Kh = clog2(q + 1) using cap q + 1 (reg 62)
  (.seq (.ins (.op .add (.reg 62) (.reg 4) (.imm 1)))
  (.seq (clog2P 62 62 8 60 61)
  -- 9: KD = K₁ + K₂ + Kh + bF
  (.seq (.ins (.op .add (.reg 60) (.reg 3) (.reg 7)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 8)))
  (.seq (.ins (.op .add (.reg 9) (.reg 60) (.reg 6)))
  -- 10: nRaw = 2*KD + 2*K₁ + q + 2 + 600*K₂
  (.seq (.ins (.op .mul (.reg 60) (.reg 7) (.imm 600)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 9)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 9)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 3)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 3)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 4)))
        (.ins (.op .add (.reg 10) (.reg 60) (.imm 2))))))))))))))))))))))

/-- Phase 1a-ii: compute `stepLen` and `v = denseWidthL D e` into regs `30, 11`. -/
def denseInit1bP : Prog :=
  -- 30: stepLen = 8*q + 4*K₁ + 2*K₂ + 2*Kh + 2*bF + 19
  .seq (.ins (.op .mul (.reg 60) (.reg 4) (.imm 8)))
  (.seq (.ins (.op .mul (.reg 61) (.reg 3) (.imm 4)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 61)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 7)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 7)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 8)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 8)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 6)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 6)))
  (.seq (.ins (.op .add (.reg 30) (.reg 60) (.imm 19)))
  -- 62: wArg = nRaw + (5 + D * stepLen + 8) + 1 = nRaw + D * stepLen + 14
  (.seq (.ins (.op .mul (.reg 60) (.reg 0) (.reg 30)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 10)))
  (.seq (.ins (.op .add (.reg 62) (.reg 60) (.imm 14)))
  -- 63: wCap = 2*(K₁ + e + 1) + 22
  (.seq (.ins (.op .add (.reg 63) (.reg 3) (.reg 1)))
  (.seq (.ins (.op .add (.reg 63) (.reg 63) (.reg 63)))
  (.seq (.ins (.op .add (.reg 63) (.reg 63) (.imm 24)))
  -- 11: v = 3 + clog2(wArg)
  (.seq (clog2P 62 63 11 60 61)
        (.ins (.op .add (.reg 11) (.reg 11) (.imm 3)))))))))))))))))))

/-- Phase 1a: compute `K₁, q, bP, bF, K₂, Kh, KD, nRaw, stepLen, v` into regs `3..11, 30`. -/
def denseInit1P : Prog := .seq denseInit1aP denseInit1bP

/-- Phase 1b: compute offsets `z0, z1, posTag, posLab, posOff, posMask*, pRec0Wire, isqSteps, 0`
into regs `12..19, 27..29`. -/
def denseInit2P : Prog :=
  .seq (.ins (.mov (.reg 12) (.reg 10)))
  (.seq (.ins (.op .add (.reg 13) (.reg 10) (.imm 1)))
  (.seq (.ins (.mov (.reg 14) (.reg 9)))
  (.seq (.ins (.op .add (.reg 15) (.reg 9) (.imm 1)))
  (.seq (.ins (.op .add (.reg 16) (.reg 15) (.reg 3)))
  (.seq (.ins (.mov (.reg 17) (.reg 3)))
  (.seq (.ins (.op .add (.reg 18) (.reg 3) (.reg 7)))
  (.seq (.ins (.op .add (.reg 19) (.reg 18) (.reg 8)))
  -- 27: pRec0Wire = nRaw + 5 + (8*q + 2*K₁ + 2*K₂ + 2*Kh + 2*bF + 11) = nRaw + stepLen - 2*K₁ - 3
  -- compute directly: nRaw + 8*q + 2*K₁ + 2*K₂ + 2*Kh + 2*bF + 16
  (.seq (.ins (.op .add (.reg 60) (.reg 10) (.reg 30)))
  (.seq (.ins (.op .sub (.reg 60) (.reg 60) (.reg 3)))
  (.seq (.ins (.op .sub (.reg 60) (.reg 60) (.reg 3)))
  (.seq (.ins (.op .sub (.reg 27) (.reg 60) (.imm 3)))
  -- 28: isqSteps = 2*q + 4*bF + 24
  (.seq (.ins (.op .add (.reg 60) (.reg 4) (.reg 4)))
  (.seq (.ins (.op .mul (.reg 61) (.reg 6) (.imm 4)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 61)))
  (.seq (.ins (.op .add (.reg 28) (.reg 60) (.imm 24)))
        (.ins (.mov (.reg 29) (.imm 0))))))))))))))))))

/-- Phase 1c: compute powers of two `Qn, Bn, 2^(bP-1), 2^bF, 2^(bF-1), 2^(2*bF+10), 4^(2*bF+10)`
into regs `20..26`. -/
def denseInit3P : Prog :=
  .seq (pow2P 4 20)
  (.seq (pow2P 5 21)
  (.seq (.ins (.op .sub (.reg 60) (.reg 5) (.imm 1)))
  (.seq (pow2P 60 22)
  (.seq (pow2P 6 23)
  (.seq (.ins (.op .sub (.reg 60) (.reg 6) (.imm 1)))
  (.seq (pow2P 60 24)
  (.seq (.ins (.op .add (.reg 60) (.reg 6) (.reg 6)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.imm 10)))
  (.seq (pow2P 60 25)
        (.ins (.op .mul (.reg 26) (.reg 25) (.reg 25))))))))))))

/-- Full initialization subprogram `denseInitP`. -/
def denseInitP : Prog :=
  .seq denseInit1P (.seq denseInit2P denseInit3P)

theorem nRawL_formula (D e : ℕ) :
    nRawL D e = 600 * K₂ D e + KD D e + KD D e + K₁ D + K₁ D + q D e + 2 := by
  unfold nRawL nRestWL KD Kx; ring

theorem pRec0_formula (D e : ℕ) :
    nRawL D e + 5 + pRecOff D e = nRawL D e + denseStepLen D e - K₁ D - K₁ D - 3 := by
  unfold pRecOff denseStepLen; omega

set_option maxHeartbeats 800000 in
theorem denseInit1aP_spec (D e bi : ℕ) [NeZero D] (s : IBC.St)
    (h0 : s.reg 0 = (D : ℤ)) (h1 : s.reg 1 = (e : ℤ)) (h2 : s.reg 2 = (bi : ℤ)) :
    let V := denseV D e bi
    ∃ s', Runs denseInit1aP s s' ((5 * D + 10 * (Nat.clog 2 D + e + 1) + 70) * iC V denseZi) ∧
      s'.reg 0 = (D : ℤ) ∧ s'.reg 1 = (e : ℤ) ∧ s'.reg 2 = (bi : ℤ) ∧
      s'.reg 3 = (K₁ D : ℤ) ∧ s'.reg 4 = (q D e : ℤ) ∧ s'.reg 5 = (bP e : ℤ) ∧
      s'.reg 6 = (bF e : ℤ) ∧ s'.reg 7 = (K₂ D e : ℤ) ∧ s'.reg 8 = (Kh D e : ℤ) ∧
      s'.reg 9 = (KD D e : ℤ) ∧ s'.reg 10 = (nRawL D e : ℤ) ∧
      s'.arr = s.arr ∧ s'.out = s.out := by
  set V := denseV D e bi
  set M := Nat.clog 2 D + e + bi + 1
  have hV_ge := denseV_ge D e bi
  have hZ : ∀ r < 80, r < 2 ^ denseZi := fun r hr => by unfold denseZi; omega
  have hD_lt : D < 2 ^ V := D_lt_two_pow_denseV D e bi
  have hM_lt : ∀ n ≤ 100000 * M + 100000, n < 2 ^ V := fun n hn => by
    have hM2 : M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : 100000 * M + 100000 < 2 ^ (M + 20) := by
      have : 2 ^ (M + 20) = 2 ^ 20 * 2 ^ M := by rw [pow_add]; ring
      have : 2 ^ 20 = 1048576 := by norm_num
      have : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      nlinarith
    exact lt_two_pow_denseV (lt_of_le_of_lt hn h2) (by dsimp only [V, M]; unfold denseV; dsimp only; nlinarith)
  have hKh : Kh D e = Nat.clog 2 (q D e + 1) := rfl
  have hKh_le : Kh D e ≤ q D e := Kh_le_q (D := D) (e := e)
  have hK1 : K₁ D = Nat.clog 2 D := rfl
  have hq : q D e = Nat.clog 2 D + 2 * e + 8 := rfl
  have hbP : bP e = e + 4 := rfl
  have hbF : bF e = e + 6 := rfl
  have hK2 : K₂ D e = 2 * Nat.clog 2 D + 5 * e + 22 := by unfold K₂ q bP; ring
  have hKD : KD D e ≤ 4 * K₂ D e := KD_le (D := D) (e := e)
  have hnRaw : nRawL D e ≤ 610 * K₂ D e := nRawL_le D e
  have hD_le_pow : D ≤ 2 ^ D := Nat.le_of_lt Nat.lt_two_pow_self
  obtain ⟨u1, R1, u1_3, _, u1_fr, u1_a, u1_o⟩ :=
    clog2P_spec 0 0 3 60 61 D D V denseZi s
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hZ 0 (by omega)) (hZ 0 (by omega)) (hZ 3 (by omega)) (hZ 60 (by omega)) (hZ 61 (by omega))
      hD_le_pow hV_ge.2.2.1 hD_lt h0 h0
  have u1_0 : u1.reg 0 = (D : ℤ) := by rw [u1_fr 0 (by omega) (by omega) (by omega), h0]
  have u1_1 : u1.reg 1 = (e : ℤ) := by rw [u1_fr 1 (by omega) (by omega) (by omega), h1]
  have u1_2 : u1.reg 2 = (bi : ℤ) := by rw [u1_fr 2 (by omega) (by omega) (by omega), h2]
  have u1_3' : u1.reg 3 = (K₁ D : ℤ) := by rw [u1_3, hK1]
  have r2 := op_rr' (V := V) .add 60 1 1 u1 ((2 * e : ℕ) : ℤ)
    (by show u1.reg 1 + u1.reg 1 = _; rw [u1_1]; push_cast; ring)
    (hZ 60 (by omega)) (hZ 1 (by omega)) (hZ 1 (by omega))
    (by rw [u1_1]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [u1_1]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u2 := u1.setReg 60 ((2 * e : ℕ) : ℤ)
  have r3 := op_rr' (V := V) .add 60 60 3 u2 ((2 * e + K₁ D : ℕ) : ℤ)
    (by show u2.reg 60 + u2.reg 3 = _; dsimp only [u2]; peel_setReg; rw [u1_3']; push_cast; ring)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 3 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [setReg_reg_ne _ _ (by omega), u1_3']; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u3 := u2.setReg 60 ((2 * e + K₁ D : ℕ) : ℤ)
  have r4 := op_ri' (V := V) .add 4 60 8 u3 (q D e : ℤ)
    (by show u3.reg 60 + 8 = _; rw [setReg_reg_self]; unfold q; rw [hK1]; push_cast; ring)
    (hZ 4 (by omega)) (hZ 60 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (hM_lt 8 (by omega)) (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u4 := u3.setReg 4 (q D e : ℤ)
  have r5 := op_ri' (V := V) .add 5 1 4 u4 (bP e : ℤ)
    (by show u4.reg 1 + 4 = _; dsimp only [u4, u3, u2]; peel_setReg; rw [u1_1, hbP]; push_cast; ring)
    (hZ 5 (by omega)) (hZ 1 (by omega))
    (by dsimp only [u4, u3, u2]; peel_setReg; rw [u1_1]; refine natAbs_lt (hM_lt _ ?_); omega)
    (hM_lt 4 (by omega)) (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u5 := u4.setReg 5 (bP e : ℤ)
  have r6 := op_ri' (V := V) .add 6 1 6 u5 (bF e : ℤ)
    (by show u5.reg 1 + 6 = _; dsimp only [u5, u4, u3, u2]; peel_setReg; rw [u1_1, hbF]; push_cast; ring)
    (hZ 6 (by omega)) (hZ 1 (by omega))
    (by dsimp only [u5, u4, u3, u2]; peel_setReg; rw [u1_1]; refine natAbs_lt (hM_lt _ ?_); omega)
    (hM_lt 6 (by omega)) (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u6 := u5.setReg 6 (bF e : ℤ)
  have r7 := op_rr' (V := V) .add 60 4 4 u6 ((2 * q D e : ℕ) : ℤ)
    (by show u6.reg 4 + u6.reg 4 = _; dsimp only [u6, u5, u4]; peel_setReg; push_cast; ring)
    (hZ 60 (by omega)) (hZ 4 (by omega)) (hZ 4 (by omega))
    (by dsimp only [u6, u5, u4]; peel_setReg; refine natAbs_lt (hM_lt _ ?_); omega)
    (by dsimp only [u6, u5, u4]; peel_setReg; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u7 := u6.setReg 60 ((2 * q D e : ℕ) : ℤ)
  have r8 := op_rr' (V := V) .add 60 60 5 u7 ((2 * q D e + bP e : ℕ) : ℤ)
    (by show u7.reg 60 + u7.reg 5 = _; dsimp only [u7, u6, u5]; peel_setReg; push_cast; ring)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 5 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by dsimp only [u7, u6, u5]; peel_setReg; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u8 := u7.setReg 60 ((2 * q D e + bP e : ℕ) : ℤ)
  have r9 := op_ri' (V := V) .add 7 60 2 u8 (K₂ D e : ℤ)
    (by show u8.reg 60 + 2 = _; rw [setReg_reg_self]; unfold K₂; push_cast; ring)
    (hZ 7 (by omega)) (hZ 60 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (hM_lt 2 (by omega)) (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u9 := u8.setReg 7 (K₂ D e : ℤ)
  have r10 := op_ri' (V := V) .add 62 4 1 u9 ((q D e + 1 : ℕ) : ℤ)
    (by show u9.reg 4 + 1 = _; dsimp only [u9, u8, u7, u6, u5, u4]; peel_setReg; push_cast; ring)
    (hZ 62 (by omega)) (hZ 4 (by omega))
    (by dsimp only [u9, u8, u7, u6, u5, u4]; peel_setReg; refine natAbs_lt (hM_lt _ ?_); omega)
    (hM_lt 1 (by omega)) (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u10 := u9.setReg 62 ((q D e + 1 : ℕ) : ℤ)
  obtain ⟨u11, R11, u11_8, _, u11_fr, u11_a, u11_o⟩ :=
    clog2P_spec 62 62 8 60 61 (q D e + 1) (q D e + 1) V denseZi u10
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hZ 62 (by omega)) (hZ 62 (by omega)) (hZ 8 (by omega)) (hZ 60 (by omega)) (hZ 61 (by omega))
      (Nat.le_of_lt Nat.lt_two_pow_self)
      (by have : Nat.clog 2 (q D e + 1) ≤ q D e := hKh_le; omega)
      (by refine hM_lt _ ?_; omega) (by rw [setReg_reg_self]) (by rw [setReg_reg_self])
  have hu11 : ∀ r, r ≤ 7 → u11.reg r = u10.reg r := fun r hr => u11_fr r (by omega) (by omega) (by omega)
  have u11_0 : u11.reg 0 = (D : ℤ) := by rw [hu11 0 (by omega)]; dsimp only [u10, u9, u8, u7, u6, u5, u4, u3, u2]; peel_setReg; exact u1_0
  have u11_1 : u11.reg 1 = (e : ℤ) := by rw [hu11 1 (by omega)]; dsimp only [u10, u9, u8, u7, u6, u5, u4, u3, u2]; peel_setReg; exact u1_1
  have u11_2 : u11.reg 2 = (bi : ℤ) := by rw [hu11 2 (by omega)]; dsimp only [u10, u9, u8, u7, u6, u5, u4, u3, u2]; peel_setReg; exact u1_2
  have u11_3 : u11.reg 3 = (K₁ D : ℤ) := by rw [hu11 3 (by omega)]; dsimp only [u10, u9, u8, u7, u6, u5, u4, u3, u2]; peel_setReg; exact u1_3'
  have u11_4 : u11.reg 4 = (q D e : ℤ) := by rw [hu11 4 (by omega)]; dsimp only [u10, u9, u8, u7, u6, u5, u4]; peel_setReg
  have u11_5 : u11.reg 5 = (bP e : ℤ) := by rw [hu11 5 (by omega)]; dsimp only [u10, u9, u8, u7, u6, u5]; peel_setReg
  have u11_6 : u11.reg 6 = (bF e : ℤ) := by rw [hu11 6 (by omega)]; dsimp only [u10, u9, u8, u7, u6]; peel_setReg
  have u11_7 : u11.reg 7 = (K₂ D e : ℤ) := by rw [hu11 7 (by omega)]; dsimp only [u10, u9]; peel_setReg
  have u11_8' : u11.reg 8 = (Kh D e : ℤ) := u11_8
  have r12 := op_rr' (V := V) .add 60 3 7 u11 ((K₁ D + K₂ D e : ℕ) : ℤ)
    (by show u11.reg 3 + u11.reg 7 = _; rw [u11_3, u11_7]; push_cast; rfl)
    (hZ 60 (by omega)) (hZ 3 (by omega)) (hZ 7 (by omega))
    (by rw [u11_3]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [u11_7]; refine natAbs_lt (hM_lt _ ?_); omega) (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u12 := u11.setReg 60 ((K₁ D + K₂ D e : ℕ) : ℤ)
  have r13 := op_rr' (V := V) .add 60 60 8 u12 ((K₁ D + K₂ D e + Kh D e : ℕ) : ℤ)
    (by show u12.reg 60 + u12.reg 8 = _; rw [setReg_reg_self, setReg_reg_ne _ _ (by omega), u11_8']; push_cast; rfl)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 8 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [setReg_reg_ne _ _ (by omega), u11_8']; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u13 := u12.setReg 60 ((K₁ D + K₂ D e + Kh D e : ℕ) : ℤ)
  have r14 := op_rr' (V := V) .add 9 60 6 u13 (KD D e : ℤ)
    (by show u13.reg 60 + u13.reg 6 = _
        rw [setReg_reg_self, setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), u11_6]
        unfold KD Kx; push_cast; ring)
    (hZ 9 (by omega)) (hZ 60 (by omega)) (hZ 6 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), u11_6]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u14 := u13.setReg 9 (KD D e : ℤ)
  have r15 := op_ri' (V := V) .mul 60 7 600 u14 ((600 * K₂ D e : ℕ) : ℤ)
    (by show u14.reg 7 * 600 = _; dsimp only [u14, u13, u12]; peel_setReg; rw [u11_7]; push_cast; ring)
    (hZ 60 (by omega)) (hZ 7 (by omega))
    (by dsimp only [u14, u13, u12]; peel_setReg; rw [u11_7]; refine natAbs_lt (hM_lt _ ?_); omega)
    (hM_lt 600 (by omega)) (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u15 := u14.setReg 60 ((600 * K₂ D e : ℕ) : ℤ)
  have r16 := op_rr' (V := V) .add 60 60 9 u15 ((600 * K₂ D e + KD D e : ℕ) : ℤ)
    (by show u15.reg 60 + u15.reg 9 = _; dsimp only [u15, u14]; peel_setReg; push_cast; ring)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 9 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u16 := u15.setReg 60 ((600 * K₂ D e + KD D e : ℕ) : ℤ)
  have r17 := op_rr' (V := V) .add 60 60 9 u16 ((600 * K₂ D e + KD D e + KD D e : ℕ) : ℤ)
    (by show u16.reg 60 + u16.reg 9 = _; dsimp only [u16, u15, u14]; peel_setReg; push_cast; ring)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 9 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by dsimp only [u16, u15, u14]; peel_setReg; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u17 := u16.setReg 60 ((600 * K₂ D e + KD D e + KD D e : ℕ) : ℤ)
  have r18 := op_rr' (V := V) .add 60 60 3 u17 ((600 * K₂ D e + KD D e + KD D e + K₁ D : ℕ) : ℤ)
    (by show u17.reg 60 + u17.reg 3 = _; dsimp only [u17, u16, u15, u14, u13, u12]; peel_setReg; rw [u11_3]; push_cast; ring)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 3 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by dsimp only [u17, u16, u15, u14, u13, u12]; peel_setReg; rw [u11_3]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u18 := u17.setReg 60 ((600 * K₂ D e + KD D e + KD D e + K₁ D : ℕ) : ℤ)
  have r19 := op_rr' (V := V) .add 60 60 3 u18 ((600 * K₂ D e + KD D e + KD D e + K₁ D + K₁ D : ℕ) : ℤ)
    (by show u18.reg 60 + u18.reg 3 = _; dsimp only [u18, u17, u16, u15, u14, u13, u12]; peel_setReg; rw [u11_3]; push_cast; ring)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 3 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by dsimp only [u18, u17, u16, u15, u14, u13, u12]; peel_setReg; rw [u11_3]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u19 := u18.setReg 60 ((600 * K₂ D e + KD D e + KD D e + K₁ D + K₁ D : ℕ) : ℤ)
  have r21 := op_rr' (V := V) .add 60 60 4 u19
    ((600 * K₂ D e + KD D e + KD D e + K₁ D + K₁ D + q D e : ℕ) : ℤ)
    (by show u19.reg 60 + u19.reg 4 = _; dsimp only [u19, u18, u17, u16, u15, u14, u13, u12]; peel_setReg; rw [u11_4]; push_cast; ring)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 4 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by dsimp only [u19, u18, u17, u16, u15, u14, u13, u12]; peel_setReg; rw [u11_4]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by refine natAbs_lt (hM_lt _ ?_); omega)
  set u21 := u19.setReg 60 ((600 * K₂ D e + KD D e + KD D e + K₁ D + K₁ D + q D e : ℕ) : ℤ)
  have r22 := op_ri' (V := V) .add 10 60 2 u21 (nRawL D e : ℤ)
    (by show u21.reg 60 + 2 = _; rw [setReg_reg_self, nRawL_formula]; push_cast; rfl)
    (hZ 10 (by omega)) (hZ 60 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (hM_lt 2 (by omega)) (by refine natAbs_lt (hM_lt _ ?_); omega)
  set u22 := u21.setReg 10 (nRawL D e : ℤ)
  have hu22_le : ∀ r, r ≤ 8 → u22.reg r = u11.reg r := fun r hr => by
    dsimp only [u22, u21, u19, u18, u17, u16, u15, u14, u13, u12]; peel_setReg
  have hall := R1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq (r10.seq
    (R11.seq (r12.seq (r13.seq (r14.seq (r15.seq (r16.seq (r17.seq (r18.seq (r19.seq
    (r21.seq r22)))))))))))))))))))
  refine ⟨u22, hall.mono ?_,
    by rw [hu22_le 0 (by omega), u11_0], by rw [hu22_le 1 (by omega), u11_1],
    by rw [hu22_le 2 (by omega), u11_2], by rw [hu22_le 3 (by omega), u11_3],
    by rw [hu22_le 4 (by omega), u11_4], by rw [hu22_le 5 (by omega), u11_5],
    by rw [hu22_le 6 (by omega), u11_6], by rw [hu22_le 7 (by omega), u11_7],
    by rw [hu22_le 8 (by omega), u11_8'],
    by dsimp only [u22, u21, u19, u18, u17, u16, u15]; peel_setReg,
    by rw [setReg_reg_self],
    by dsimp only [u22, u21, u19, u18, u17, u16, u15, u14, u13, u12]; (repeat rw [setReg_arr]); rw [u11_a]; dsimp only [u10, u9, u8, u7, u6, u5, u4, u3, u2]; (repeat rw [setReg_arr]); exact u1_a,
    by dsimp only [u22, u21, u19, u18, u17, u16, u15, u14, u13, u12]; (repeat rw [setReg_out]); rw [u11_o]; dsimp only [u10, u9, u8, u7, u6, u5, u4, u3, u2]; (repeat rw [setReg_out]); exact u1_o⟩
  set C := iC V denseZi
  have h1' : (5 * D + 3) * C = 5 * D * C + 3 * C := by ring
  have h2' : (5 * (q D e + 1) + 3) * C = (5 * Nat.clog 2 D + 10 * e + 48) * C := by rw [hq]; ring
  have hle : (5 * D + 3) * C + (5 * (q D e + 1) + 3) * C + 19 * C ≤
      (5 * D + 10 * (Nat.clog 2 D + e + 1) + 70) * C := by
    rw [h1', h2']
    have hlhs : 5 * D * C + 3 * C + (5 * Nat.clog 2 D + 10 * e + 48) * C + 19 * C =
        (5 * D + 5 * Nat.clog 2 D + 10 * e + 70) * C := by ring
    rw [hlhs]; exact Nat.mul_le_mul_right C (by omega)
  exact (le_of_eq (by ring)).trans hle

set_option maxHeartbeats 800000 in
theorem denseInit1bP_spec (D e bi : ℕ) [NeZero D] (s : IBC.St)
    (h0 : s.reg 0 = (D : ℤ)) (h1 : s.reg 1 = (e : ℤ)) (h2 : s.reg 2 = (bi : ℤ))
    (h3 : s.reg 3 = (K₁ D : ℤ)) (h4 : s.reg 4 = (q D e : ℤ)) (h5 : s.reg 5 = (bP e : ℤ))
    (h6 : s.reg 6 = (bF e : ℤ)) (h7 : s.reg 7 = (K₂ D e : ℤ)) (h8 : s.reg 8 = (Kh D e : ℤ))
    (h9 : s.reg 9 = (KD D e : ℤ)) (h10 : s.reg 10 = (nRawL D e : ℤ)) :
    let V := denseV D e bi
    ∃ s', Runs denseInit1bP s s' ((10 * (Nat.clog 2 D + e + 1) + 150) * iC V denseZi) ∧
      s'.reg 0 = (D : ℤ) ∧ s'.reg 1 = (e : ℤ) ∧ s'.reg 2 = (bi : ℤ) ∧
      s'.reg 3 = (K₁ D : ℤ) ∧ s'.reg 4 = (q D e : ℤ) ∧ s'.reg 5 = (bP e : ℤ) ∧
      s'.reg 6 = (bF e : ℤ) ∧ s'.reg 7 = (K₂ D e : ℤ) ∧ s'.reg 8 = (Kh D e : ℤ) ∧
      s'.reg 9 = (KD D e : ℤ) ∧ s'.reg 10 = (nRawL D e : ℤ) ∧
      s'.reg 11 = (denseWidthL D e : ℤ) ∧ s'.reg 30 = (denseStepLen D e : ℤ) ∧
      s'.arr = s.arr ∧ s'.out = s.out := by
  set V := denseV D e bi
  set M := Nat.clog 2 D + e + bi + 1
  have hZ : ∀ r < 80, r < 2 ^ denseZi := fun r hr => by unfold denseZi; omega
  have hD_lt : D < 2 ^ V := D_lt_two_pow_denseV D e bi
  have hM_lt : ∀ n ≤ 100000 * M + 100000, n < 2 ^ V := fun n hn => by
    have hM2 : M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : 100000 * M + 100000 < 2 ^ (M + 20) := by
      have : 2 ^ (M + 20) = 2 ^ 20 * 2 ^ M := by rw [pow_add]; ring
      have : 2 ^ 20 = 1048576 := by norm_num
      have : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      nlinarith
    exact lt_two_pow_denseV (lt_of_le_of_lt hn h2) (by dsimp only [V, M]; unfold denseV; dsimp only; nlinarith)
  have hKh_le : Kh D e ≤ q D e := Kh_le_q (D := D) (e := e)
  have hK1 : K₁ D = Nat.clog 2 D := rfl
  have hq : q D e = Nat.clog 2 D + 2 * e + 8 := rfl
  have hbP : bP e = e + 4 := rfl
  have hbF : bF e = e + 6 := rfl
  have hK2 : K₂ D e = 2 * Nat.clog 2 D + 5 * e + 22 := by unfold K₂ q bP; ring
  have hKD : KD D e ≤ 4 * K₂ D e := KD_le (D := D) (e := e)
  have hnRaw : nRawL D e ≤ 610 * K₂ D e := nRawL_le D e
  have hstep : denseStepLen D e ≤ 500 * (Nat.clog 2 D + e + 1) := by unfold denseStepLen; omega
  have r23 := op_ri' (V := V) .mul 60 4 8 s ((8 * q D e : ℕ) : ℤ)
    (by show s.reg 4 * 8 = _; rw [h4]; push_cast; ring)
    (hZ 60 (by omega)) (hZ 4 (by omega))
    (by rw [h4]; refine natAbs_lt (hM_lt _ ?_); omega)
    (hM_lt 8 (by omega)) (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u23 := s.setReg 60 ((8 * q D e : ℕ) : ℤ)
  have r24 := op_ri' (V := V) .mul 61 3 4 u23 ((4 * K₁ D : ℕ) : ℤ)
    (by show u23.reg 3 * 4 = _; rw [setReg_reg_ne _ _ (by omega), h3]; push_cast; ring)
    (hZ 61 (by omega)) (hZ 3 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega), h3]; refine natAbs_lt (hM_lt _ ?_); omega)
    (hM_lt 4 (by omega)) (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u24 := u23.setReg 61 ((4 * K₁ D : ℕ) : ℤ)
  have r25 := op_rr' (V := V) .add 60 60 61 u24 ((8 * q D e + 4 * K₁ D : ℕ) : ℤ)
    (by show u24.reg 60 + u24.reg 61 = _; dsimp only [u24, u23]; peel_setReg; push_cast; ring)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 61 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega) (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u25 := u24.setReg 60 ((8 * q D e + 4 * K₁ D : ℕ) : ℤ)
  have r26 := op_rr' (V := V) .add 60 60 7 u25 ((8 * q D e + 4 * K₁ D + K₂ D e : ℕ) : ℤ)
    (by show u25.reg 60 + u25.reg 7 = _; dsimp only [u25, u24, u23]; peel_setReg; rw [h7]; push_cast; rfl)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 7 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by dsimp only [u25, u24, u23]; peel_setReg; rw [h7]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u26 := u25.setReg 60 ((8 * q D e + 4 * K₁ D + K₂ D e : ℕ) : ℤ)
  have r27 := op_rr' (V := V) .add 60 60 7 u26 ((8 * q D e + 4 * K₁ D + 2 * K₂ D e : ℕ) : ℤ)
    (by show u26.reg 60 + u26.reg 7 = _; dsimp only [u26, u25, u24, u23]; peel_setReg; rw [h7]; push_cast; ring)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 7 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by dsimp only [u26, u25, u24, u23]; peel_setReg; rw [h7]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u27 := u26.setReg 60 ((8 * q D e + 4 * K₁ D + 2 * K₂ D e : ℕ) : ℤ)
  have r28 := op_rr' (V := V) .add 60 60 8 u27 ((8 * q D e + 4 * K₁ D + 2 * K₂ D e + Kh D e : ℕ) : ℤ)
    (by show u27.reg 60 + u27.reg 8 = _; dsimp only [u27, u26, u25, u24, u23]; peel_setReg; rw [h8]; push_cast; ring)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 8 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by dsimp only [u27, u26, u25, u24, u23]; peel_setReg; rw [h8]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u28 := u27.setReg 60 ((8 * q D e + 4 * K₁ D + 2 * K₂ D e + Kh D e : ℕ) : ℤ)
  have r29 := op_rr' (V := V) .add 60 60 8 u28 ((8 * q D e + 4 * K₁ D + 2 * K₂ D e + 2 * Kh D e : ℕ) : ℤ)
    (by show u28.reg 60 + u28.reg 8 = _; dsimp only [u28, u27, u26, u25, u24, u23]; peel_setReg; rw [h8]; push_cast; ring)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 8 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by dsimp only [u28, u27, u26, u25, u24, u23]; peel_setReg; rw [h8]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u29 := u28.setReg 60 ((8 * q D e + 4 * K₁ D + 2 * K₂ D e + 2 * Kh D e : ℕ) : ℤ)
  have r30 := op_rr' (V := V) .add 60 60 6 u29 ((8 * q D e + 4 * K₁ D + 2 * K₂ D e + 2 * Kh D e + bF e : ℕ) : ℤ)
    (by show u29.reg 60 + u29.reg 6 = _; dsimp only [u29, u28, u27, u26, u25, u24, u23]; peel_setReg; rw [h6]; push_cast; ring)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 6 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by dsimp only [u29, u28, u27, u26, u25, u24, u23]; peel_setReg; rw [h6]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u30 := u29.setReg 60 ((8 * q D e + 4 * K₁ D + 2 * K₂ D e + 2 * Kh D e + bF e : ℕ) : ℤ)
  have r31 := op_rr' (V := V) .add 60 60 6 u30 ((8 * q D e + 4 * K₁ D + 2 * K₂ D e + 2 * Kh D e + 2 * bF e : ℕ) : ℤ)
    (by show u30.reg 60 + u30.reg 6 = _; dsimp only [u30, u29, u28, u27, u26, u25, u24, u23]; peel_setReg; rw [h6]; push_cast; ring)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 6 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by dsimp only [u30, u29, u28, u27, u26, u25, u24, u23]; peel_setReg; rw [h6]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u31 := u30.setReg 60 ((8 * q D e + 4 * K₁ D + 2 * K₂ D e + 2 * Kh D e + 2 * bF e : ℕ) : ℤ)
  have r32 := op_ri' (V := V) .add 30 60 19 u31 (denseStepLen D e : ℤ)
    (by show u31.reg 60 + 19 = _; rw [setReg_reg_self]; unfold denseStepLen; push_cast; ring)
    (hZ 30 (by omega)) (hZ 60 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (hM_lt 19 (by omega)) (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u32 := u31.setReg 30 (denseStepLen D e : ℤ)
  have hu32_le : ∀ r, r ≤ 10 → u32.reg r = s.reg r := fun r hr => by
    dsimp only [u32, u31, u30, u29, u28, u27, u26, u25, u24, u23]; peel_setReg
  have hwArg_bound : nRawL D e + denseCircLen D e + 1 ≤ 2 ^ (2 * (K₁ D + e + 1) + 22) := by
    have hD1 : 1 ≤ D := NeZero.pos D
    have hG := denseCircLen_le D e
    have hD2 : D ≤ 2 ^ K₁ D := card_le D
    set M0 := K₁ D + e + 1
    have hM0pow : M0 ≤ 2 ^ M0 := Nat.le_of_lt Nat.lt_two_pow_self
    have hA : nRawL D e + denseCircLen D e + 1 ≤ 2 ^ 22 * D * M0 := by
      have hR' : nRawL D e ≤ 14000 * M0 := by omega
      have hMle : M0 ≤ D * M0 := Nat.le_mul_of_pos_left M0 hD1
      have h22 : 2 ^ 22 * D * M0 = 4194304 * (D * M0) := by ring
      have hG' : denseCircLen D e ≤ 1000 * (D * M0) := by simpa [M0, K₁, mul_assoc] using hG
      rw [h22]; omega
    calc nRawL D e + denseCircLen D e + 1
        ≤ 2 ^ 22 * D * M0 := hA
      _ ≤ 2 ^ 22 * 2 ^ K₁ D * 2 ^ M0 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hD2) hM0pow
      _ ≤ 2 ^ 22 * 2 ^ M0 * 2 ^ M0 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
      _ = 2 ^ (2 * M0 + 22) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hwArg_ltV : nRawL D e + denseCircLen D e + 1 < 2 ^ V :=
    lt_of_le_of_lt hwArg_bound (Nat.pow_lt_pow_right (by norm_num) (by dsimp only [V, M]; unfold denseV; dsimp only; nlinarith))
  have hDstep_le : D * denseStepLen D e ≤ denseCircLen D e := by unfold denseCircLen; omega
  have r33 := op_rr' (V := V) .mul 60 0 30 u32 ((D * denseStepLen D e : ℕ) : ℤ)
    (by show u32.reg 0 * u32.reg 30 = _; rw [hu32_le 0 (by omega), h0, setReg_reg_self]; push_cast; rfl)
    (hZ 60 (by omega)) (hZ 0 (by omega)) (hZ 30 (by omega))
    (by rw [hu32_le 0 (by omega), h0]; exact natAbs_lt hD_lt)
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (natAbs_lt (by omega))
  set u33 := u32.setReg 60 ((D * denseStepLen D e : ℕ) : ℤ)
  have r34 := op_rr' (V := V) .add 60 60 10 u33 ((D * denseStepLen D e + nRawL D e : ℕ) : ℤ)
    (by show u33.reg 60 + u33.reg 10 = _; rw [setReg_reg_self, setReg_reg_ne _ _ (by omega), hu32_le 10 (by omega), h10]; push_cast; rfl)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 10 (by omega))
    (by rw [setReg_reg_self]; exact natAbs_lt (by omega))
    (by rw [setReg_reg_ne _ _ (by omega), hu32_le 10 (by omega), h10]; refine natAbs_lt (hM_lt _ ?_); omega)
    (natAbs_lt (by omega))
  set u34 := u33.setReg 60 ((D * denseStepLen D e + nRawL D e : ℕ) : ℤ)
  have r35 := op_ri' (V := V) .add 62 60 14 u34 ((nRawL D e + denseCircLen D e + 1 : ℕ) : ℤ)
    (by show u34.reg 60 + 14 = _; rw [setReg_reg_self]; unfold denseCircLen; push_cast; ring)
    (hZ 62 (by omega)) (hZ 60 (by omega))
    (by rw [setReg_reg_self]; exact natAbs_lt (by omega))
    (hM_lt 14 (by omega)) (natAbs_lt hwArg_ltV)
  set u35 := u34.setReg 62 ((nRawL D e + denseCircLen D e + 1 : ℕ) : ℤ)
  have r36 := op_rr' (V := V) .add 63 3 1 u35 ((K₁ D + e : ℕ) : ℤ)
    (by show u35.reg 3 + u35.reg 1 = _; dsimp only [u35, u34, u33]; peel_setReg; rw [h3, h1]; push_cast; rfl)
    (hZ 63 (by omega)) (hZ 3 (by omega)) (hZ 1 (by omega))
    (by dsimp only [u35, u34, u33]; peel_setReg; rw [h3]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by dsimp only [u35, u34, u33]; peel_setReg; rw [h1]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u36 := u35.setReg 63 ((K₁ D + e : ℕ) : ℤ)
  have r37 := op_rr' (V := V) .add 63 63 63 u36 ((2 * (K₁ D + e) : ℕ) : ℤ)
    (by show u36.reg 63 + u36.reg 63 = _; rw [setReg_reg_self]; push_cast; ring)
    (hZ 63 (by omega)) (hZ 63 (by omega)) (hZ 63 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega) (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u37 := u36.setReg 63 ((2 * (K₁ D + e) : ℕ) : ℤ)
  have r38 := op_ri' (V := V) .add 63 63 24 u37 ((2 * (K₁ D + e + 1) + 22 : ℕ) : ℤ)
    (by show u37.reg 63 + 24 = _; rw [setReg_reg_self]; push_cast; ring)
    (hZ 63 (by omega)) (hZ 63 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (hM_lt 24 (by omega)) (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u38 := u37.setReg 63 ((2 * (K₁ D + e + 1) + 22 : ℕ) : ℤ)
  obtain ⟨u39, R39, u39_11, _, u39_fr, u39_a, u39_o⟩ :=
    clog2P_spec 62 63 11 60 61 (nRawL D e + denseCircLen D e + 1) (2 * (K₁ D + e + 1) + 22) V denseZi u38
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hZ 62 (by omega)) (hZ 63 (by omega)) (hZ 11 (by omega)) (hZ 60 (by omega)) (hZ 61 (by omega))
      hwArg_bound
      (by have hcl := Nat.clog_le_of_le_pow hwArg_bound; dsimp only [V, M]; unfold denseV; dsimp only; nlinarith)
      (by refine hM_lt _ ?_; omega)
      (by dsimp only [u38, u37, u36]; peel_setReg)
      (by rw [setReg_reg_self])
  have r40 := op_ri' (V := V) .add 11 11 3 u39 (denseWidthL D e : ℤ)
    (by show u39.reg 11 + 3 = _; rw [u39_11]; unfold denseWidthL RandomSubcubic.EvaluateBit.width; push_cast; ring)
    (hZ 11 (by omega)) (hZ 11 (by omega))
    (by rw [u39_11]; exact natAbs_lt (by have := Nat.clog_le_of_le_pow hwArg_bound; exact hM_lt _ (by omega)))
    (hM_lt 3 (by omega)) (natAbs_lt (by have := denseWidthL_le D e; exact hM_lt _ (by omega)))
  set u40 := u39.setReg 11 (denseWidthL D e : ℤ)
  have hu39_30 : u39.reg 30 = (denseStepLen D e : ℤ) := by
    rw [u39_fr 30 (by omega) (by omega) (by omega)]
    dsimp only [u38, u37, u36, u35, u34, u33]; peel_setReg
  have hu39_le : ∀ r, r ≤ 10 → u39.reg r = s.reg r := fun r hr => by
    rw [u39_fr r (by omega) (by omega) (by omega)]
    rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega),
        setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega),
        hu32_le r hr]
  have hall := r23.seq (r24.seq (r25.seq (r26.seq (r27.seq (r28.seq (r29.seq (r30.seq
    (r31.seq (r32.seq (r33.seq (r34.seq (r35.seq (r36.seq (r37.seq (r38.seq (R39.seq r40))))))))))))))))
  refine ⟨u40, hall.mono ?_,
    by rw [setReg_reg_ne _ _ (by omega), hu39_le 0 (by omega), h0],
    by rw [setReg_reg_ne _ _ (by omega), hu39_le 1 (by omega), h1],
    by rw [setReg_reg_ne _ _ (by omega), hu39_le 2 (by omega), h2],
    by rw [setReg_reg_ne _ _ (by omega), hu39_le 3 (by omega), h3],
    by rw [setReg_reg_ne _ _ (by omega), hu39_le 4 (by omega), h4],
    by rw [setReg_reg_ne _ _ (by omega), hu39_le 5 (by omega), h5],
    by rw [setReg_reg_ne _ _ (by omega), hu39_le 6 (by omega), h6],
    by rw [setReg_reg_ne _ _ (by omega), hu39_le 7 (by omega), h7],
    by rw [setReg_reg_ne _ _ (by omega), hu39_le 8 (by omega), h8],
    by rw [setReg_reg_ne _ _ (by omega), hu39_le 9 (by omega), h9],
    by rw [setReg_reg_ne _ _ (by omega), hu39_le 10 (by omega), h10],
    by rw [setReg_reg_self],
    by rw [setReg_reg_ne _ _ (by omega), hu39_30],
    by dsimp only [u40]; rw [setReg_arr, u39_a]; dsimp only [u38, u37, u36, u35, u34, u33, u32, u31, u30, u29, u28, u27, u26, u25, u24, u23]; (repeat rw [setReg_arr]),
    by dsimp only [u40]; rw [setReg_out, u39_o]; dsimp only [u38, u37, u36, u35, u34, u33, u32, u31, u30, u29, u28, u27, u26, u25, u24, u23]; (repeat rw [setReg_out])⟩
  set C := iC V denseZi
  have h3' : (5 * (2 * (K₁ D + e + 1) + 22) + 3) * C = (10 * Nat.clog 2 D + 10 * e + 123) * C := by
    rw [hK1]; ring
  have hle : (5 * (2 * (K₁ D + e + 1) + 22) + 3) * C + 17 * C ≤
      (10 * (Nat.clog 2 D + e + 1) + 150) * C := by
    rw [h3']
    have hlhs : (10 * Nat.clog 2 D + 10 * e + 123) * C + 17 * C =
        (10 * Nat.clog 2 D + 10 * e + 140) * C := by ring
    rw [hlhs]; exact Nat.mul_le_mul_right C (by omega)
  exact (le_of_eq (by ring)).trans hle

theorem denseInit1P_spec (D e bi : ℕ) [NeZero D] (s : IBC.St)
    (h0 : s.reg 0 = (D : ℤ)) (h1 : s.reg 1 = (e : ℤ)) (h2 : s.reg 2 = (bi : ℤ)) :
    let V := denseV D e bi
    ∃ s', Runs denseInit1P s s' ((5 * D + 20 * (Nat.clog 2 D + e + 1) + 220) * iC V denseZi) ∧
      s'.reg 0 = (D : ℤ) ∧ s'.reg 1 = (e : ℤ) ∧ s'.reg 2 = (bi : ℤ) ∧
      s'.reg 3 = (K₁ D : ℤ) ∧ s'.reg 4 = (q D e : ℤ) ∧ s'.reg 5 = (bP e : ℤ) ∧
      s'.reg 6 = (bF e : ℤ) ∧ s'.reg 7 = (K₂ D e : ℤ) ∧ s'.reg 8 = (Kh D e : ℤ) ∧
      s'.reg 9 = (KD D e : ℤ) ∧ s'.reg 10 = (nRawL D e : ℤ) ∧
      s'.reg 11 = (denseWidthL D e : ℤ) ∧ s'.reg 30 = (denseStepLen D e : ℤ) ∧
      s'.arr = s.arr ∧ s'.out = s.out := by
  obtain ⟨s1, R1, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, aa1, ao1⟩ :=
    denseInit1aP_spec D e bi s h0 h1 h2
  obtain ⟨s2, R2, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b30, aa2, ao2⟩ :=
    denseInit1bP_spec D e bi s1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  refine ⟨s2, (R1.seq R2).mono (le_of_eq (by ring)),
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b30, aa2.trans aa1, ao2.trans ao1⟩

theorem denseInit2P_spec (D e bi : ℕ) [NeZero D] (s : IBC.St)
    (h0 : s.reg 0 = (D : ℤ)) (h1 : s.reg 1 = (e : ℤ)) (h2 : s.reg 2 = (bi : ℤ))
    (h3 : s.reg 3 = (K₁ D : ℤ)) (h4 : s.reg 4 = (q D e : ℤ)) (h5 : s.reg 5 = (bP e : ℤ))
    (h6 : s.reg 6 = (bF e : ℤ)) (h7 : s.reg 7 = (K₂ D e : ℤ)) (h8 : s.reg 8 = (Kh D e : ℤ))
    (h9 : s.reg 9 = (KD D e : ℤ)) (h10 : s.reg 10 = (nRawL D e : ℤ))
    (h11 : s.reg 11 = (denseWidthL D e : ℤ)) (h30 : s.reg 30 = (denseStepLen D e : ℤ)) :
    let V := denseV D e bi
    ∃ s', Runs denseInit2P s s' (17 * iC V denseZi) ∧
      s'.reg 0 = (D : ℤ) ∧ s'.reg 1 = (e : ℤ) ∧ s'.reg 2 = (bi : ℤ) ∧
      s'.reg 3 = (K₁ D : ℤ) ∧ s'.reg 4 = (q D e : ℤ) ∧ s'.reg 5 = (bP e : ℤ) ∧
      s'.reg 6 = (bF e : ℤ) ∧ s'.reg 7 = (K₂ D e : ℤ) ∧ s'.reg 8 = (Kh D e : ℤ) ∧
      s'.reg 9 = (KD D e : ℤ) ∧ s'.reg 10 = (nRawL D e : ℤ) ∧
      s'.reg 11 = (denseWidthL D e : ℤ) ∧
      s'.reg 12 = (nRawL D e : ℤ) ∧ s'.reg 13 = ((nRawL D e + 1 : ℕ) : ℤ) ∧
      s'.reg 14 = (posTagL D e : ℤ) ∧ s'.reg 15 = (posLabL D e : ℤ) ∧
      s'.reg 16 = (posOffL D e : ℤ) ∧ s'.reg 17 = (K₁ D : ℤ) ∧
      s'.reg 18 = ((K₁ D + K₂ D e : ℕ) : ℤ) ∧ s'.reg 19 = ((K₁ D + K₂ D e + Kh D e : ℕ) : ℤ) ∧
      s'.reg 27 = ((nRawL D e + 5 + pRecOff D e : ℕ) : ℤ) ∧
      s'.reg 28 = ((2 * q D e + 4 * bF e + 24 : ℕ) : ℤ) ∧
      s'.reg 29 = 0 ∧ s'.reg 30 = (denseStepLen D e : ℤ) ∧
      s'.arr = s.arr ∧ s'.out = s.out := by
  set V := denseV D e bi
  set M := Nat.clog 2 D + e + bi + 1
  have hZ : ∀ r < 80, r < 2 ^ denseZi := fun r hr => by unfold denseZi; omega
  have hM_lt : ∀ n ≤ 100000 * M + 100000, n < 2 ^ V := fun n hn => by
    have hM2 : M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : 100000 * M + 100000 < 2 ^ (M + 20) := by
      have : 2 ^ (M + 20) = 2 ^ 20 * 2 ^ M := by rw [pow_add]; ring
      have : 2 ^ 20 = 1048576 := by norm_num
      have : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      nlinarith
    exact lt_two_pow_denseV (lt_of_le_of_lt hn h2) (by dsimp only [V, M]; unfold denseV; dsimp only; nlinarith)
  have hKh : Kh D e = Nat.clog 2 (q D e + 1) := rfl
  have hKh_le : Kh D e ≤ q D e := Kh_le_q (D := D) (e := e)
  have hK1 : K₁ D = Nat.clog 2 D := rfl
  have hq : q D e = Nat.clog 2 D + 2 * e + 8 := rfl
  have hbP : bP e = e + 4 := rfl
  have hbF : bF e = e + 6 := rfl
  have hK2 : K₂ D e = 2 * Nat.clog 2 D + 5 * e + 22 := by unfold K₂ q bP; ring
  have hKD : KD D e ≤ 4 * K₂ D e := KD_le (D := D) (e := e)
  have hnRaw : nRawL D e ≤ 610 * K₂ D e := nRawL_le D e
  have hstep : denseStepLen D e ≤ 500 * (Nat.clog 2 D + e + 1) := by unfold denseStepLen; omega
  have hpRec_sub : 2 * K₁ D + 3 ≤ denseStepLen D e := by unfold denseStepLen; omega
  have r1 := mov_rr' (V := V) 12 10 s (nRawL D e : ℤ) h10 (hZ 12 (by omega)) (hZ 10 (by omega))
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u1 := s.setReg 12 (nRawL D e : ℤ)
  have r2 := op_ri' (V := V) .add 13 10 1 u1 ((nRawL D e + 1 : ℕ) : ℤ)
    (by show u1.reg 10 + 1 = _; dsimp only [u1]; peel_setReg; rw [h10]; push_cast; ring) (hZ 13 (by omega)) (hZ 10 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega), h10]; refine natAbs_lt (hM_lt _ ?_); omega)
    (hM_lt 1 (by omega)) (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u2 := u1.setReg 13 ((nRawL D e + 1 : ℕ) : ℤ)
  have r3 := mov_rr' (V := V) 14 9 u2 (posTagL D e : ℤ)
    (by dsimp only [u2, u1]; peel_setReg; exact h9) (hZ 14 (by omega)) (hZ 9 (by omega))
    (natAbs_lt (by unfold posTagL; exact hM_lt _ (by omega)))
  set u3 := u2.setReg 14 (posTagL D e : ℤ)
  have r4 := op_ri' (V := V) .add 15 9 1 u3 (posLabL D e : ℤ)
    (by show u3.reg 9 + 1 = _; dsimp only [u3, u2, u1]; peel_setReg; rw [h9]; unfold posLabL; push_cast; ring) (hZ 15 (by omega)) (hZ 9 (by omega))
    (by dsimp only [u3, u2, u1]; peel_setReg; rw [h9]; refine natAbs_lt (hM_lt _ ?_); omega)
    (hM_lt 1 (by omega)) (natAbs_lt (by unfold posLabL; exact hM_lt _ (by omega)))
  set u4 := u3.setReg 15 (posLabL D e : ℤ)
  have r5 := op_rr' (V := V) .add 16 15 3 u4 (posOffL D e : ℤ)
    (by show u4.reg 15 + u4.reg 3 = _; dsimp only [u4, u3, u2, u1]; peel_setReg; rw [h3]; unfold posLabL posOffL; push_cast; ring)
    (hZ 16 (by omega)) (hZ 15 (by omega)) (hZ 3 (by omega))
    (by rw [setReg_reg_self]; exact natAbs_lt (by unfold posLabL; exact hM_lt _ (by omega)))
    (by dsimp only [u4, u3, u2, u1]; peel_setReg; rw [h3]; refine natAbs_lt (hM_lt _ ?_); omega)
    (natAbs_lt (by unfold posOffL; exact hM_lt _ (by omega)))
  set u5 := u4.setReg 16 (posOffL D e : ℤ)
  have r6 := mov_rr' (V := V) 17 3 u5 (K₁ D : ℤ)
    (by dsimp only [u5, u4, u3, u2, u1]; peel_setReg; exact h3) (hZ 17 (by omega)) (hZ 3 (by omega))
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u6 := u5.setReg 17 (K₁ D : ℤ)
  have r7 := op_rr' (V := V) .add 18 3 7 u6 ((K₁ D + K₂ D e : ℕ) : ℤ)
    (by show u6.reg 3 + u6.reg 7 = _; dsimp only [u6, u5, u4, u3, u2, u1]; peel_setReg; rw [h3, h7]; push_cast; rfl)
    (hZ 18 (by omega)) (hZ 3 (by omega)) (hZ 7 (by omega))
    (by dsimp only [u6, u5, u4, u3, u2, u1]; peel_setReg; rw [h3]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by dsimp only [u6, u5, u4, u3, u2, u1]; peel_setReg; rw [h7]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u7 := u6.setReg 18 ((K₁ D + K₂ D e : ℕ) : ℤ)
  have r8 := op_rr' (V := V) .add 19 18 8 u7 ((K₁ D + K₂ D e + Kh D e : ℕ) : ℤ)
    (by show u7.reg 18 + u7.reg 8 = _; dsimp only [u7, u6, u5, u4, u3, u2, u1]; peel_setReg; rw [h8]; push_cast; rfl)
    (hZ 19 (by omega)) (hZ 18 (by omega)) (hZ 8 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by dsimp only [u7, u6, u5, u4, u3, u2, u1]; peel_setReg; rw [h8]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u8 := u7.setReg 19 ((K₁ D + K₂ D e + Kh D e : ℕ) : ℤ)
  have hu8 : ∀ r, (r ≤ 11 ∨ r = 30) → u8.reg r = s.reg r := fun r hr => by
    dsimp only [u8, u7, u6, u5, u4, u3, u2, u1]; peel_setReg
  have r9 := op_rr' (V := V) .add 60 10 30 u8 ((nRawL D e + denseStepLen D e : ℕ) : ℤ)
    (by show u8.reg 10 + u8.reg 30 = _; rw [hu8 10 (by omega), hu8 30 (by omega), h10, h30]; push_cast; rfl)
    (hZ 60 (by omega)) (hZ 10 (by omega)) (hZ 30 (by omega))
    (by rw [hu8 10 (by omega), h10]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [hu8 30 (by omega), h30]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u9 := u8.setReg 60 ((nRawL D e + denseStepLen D e : ℕ) : ℤ)
  have r10 := op_rr' (V := V) .sub 60 60 3 u9 ((nRawL D e + denseStepLen D e - K₁ D : ℕ) : ℤ)
    (by show u9.reg 60 - u9.reg 3 = _
        rw [setReg_reg_self, setReg_reg_ne _ _ (by omega), hu8 3 (by omega), h3]; omega)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 3 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [setReg_reg_ne _ _ (by omega), hu8 3 (by omega), h3]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u10 := u9.setReg 60 ((nRawL D e + denseStepLen D e - K₁ D : ℕ) : ℤ)
  have r11 := op_rr' (V := V) .sub 60 60 3 u10 ((nRawL D e + denseStepLen D e - K₁ D - K₁ D : ℕ) : ℤ)
    (by show u10.reg 60 - u10.reg 3 = _
        rw [setReg_reg_self, setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu8 3 (by omega), h3]; omega)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 3 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by dsimp only [u10, u9]; peel_setReg; rw [h3]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u11 := u10.setReg 60 ((nRawL D e + denseStepLen D e - K₁ D - K₁ D : ℕ) : ℤ)
  have r12 := op_ri' (V := V) .sub 27 60 3 u11 ((nRawL D e + 5 + pRecOff D e : ℕ) : ℤ)
    (by show u11.reg 60 - 3 = _; rw [setReg_reg_self, pRec0_formula]; omega)
    (hZ 27 (by omega)) (hZ 60 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (hM_lt 3 (by omega)) (natAbs_lt (by rw [pRec0_formula]; exact hM_lt _ (by omega)))
  set u12 := u11.setReg 27 ((nRawL D e + 5 + pRecOff D e : ℕ) : ℤ)
  have r13 := op_rr' (V := V) .add 60 4 4 u12 ((2 * q D e : ℕ) : ℤ)
    (by show u12.reg 4 + u12.reg 4 = _
        dsimp only [u12, u11, u10, u9]; peel_setReg; rw [h4]; push_cast; ring)
    (hZ 60 (by omega)) (hZ 4 (by omega)) (hZ 4 (by omega))
    (by dsimp only [u12, u11, u10, u9]; peel_setReg; rw [h4]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by dsimp only [u12, u11, u10, u9]; peel_setReg; rw [h4]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u13 := u12.setReg 60 ((2 * q D e : ℕ) : ℤ)
  have r14 := op_ri' (V := V) .mul 61 6 4 u13 ((4 * bF e : ℕ) : ℤ)
    (by show u13.reg 6 * 4 = _
        dsimp only [u13, u12, u11, u10, u9]; peel_setReg; rw [h6]; push_cast; ring)
    (hZ 61 (by omega)) (hZ 6 (by omega))
    (by dsimp only [u13, u12, u11, u10, u9]; peel_setReg; rw [h6]; refine natAbs_lt (hM_lt _ ?_); omega)
    (hM_lt 4 (by omega)) (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u14 := u13.setReg 61 ((4 * bF e : ℕ) : ℤ)
  have r15 := op_rr' (V := V) .add 60 60 61 u14 ((2 * q D e + 4 * bF e : ℕ) : ℤ)
    (by show u14.reg 60 + u14.reg 61 = _; dsimp only [u14, u13]; peel_setReg; push_cast; ring)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 61 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega) (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u15 := u14.setReg 60 ((2 * q D e + 4 * bF e : ℕ) : ℤ)
  have r16 := op_ri' (V := V) .add 28 60 24 u15 ((2 * q D e + 4 * bF e + 24 : ℕ) : ℤ)
    (by show u15.reg 60 + 24 = _; rw [setReg_reg_self]; push_cast; rfl)
    (hZ 28 (by omega)) (hZ 60 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hM_lt _ ?_); omega)
    (hM_lt 24 (by omega)) (by rw [Int.natAbs_natCast]; refine hM_lt _ ?_; omega)
  set u16 := u15.setReg 28 ((2 * q D e + 4 * bF e + 24 : ℕ) : ℤ)
  have r17 := mov_ri' (V := V) 29 0 u16 (hZ 29 (by omega)) (natAbs_lt (hM_lt 0 (by omega)))
  set u17 := u16.setReg 29 0
  have hu17_u8 : ∀ r, r ≤ 19 → u17.reg r = u8.reg r := fun r hr => by
    dsimp only [u17, u16, u15, u14, u13, u12, u11, u10, u9]; peel_setReg
  have hall := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq (r10.seq
    (r11.seq (r12.seq (r13.seq (r14.seq (r15.seq (r16.seq r17)))))))))))))))
  refine ⟨u17, hall.mono (le_of_eq (by ring)),
    by rw [hu17_u8 0 (by omega), hu8 0 (by omega), h0],
    by rw [hu17_u8 1 (by omega), hu8 1 (by omega), h1],
    by rw [hu17_u8 2 (by omega), hu8 2 (by omega), h2],
    by rw [hu17_u8 3 (by omega), hu8 3 (by omega), h3],
    by rw [hu17_u8 4 (by omega), hu8 4 (by omega), h4],
    by rw [hu17_u8 5 (by omega), hu8 5 (by omega), h5],
    by rw [hu17_u8 6 (by omega), hu8 6 (by omega), h6],
    by rw [hu17_u8 7 (by omega), hu8 7 (by omega), h7],
    by rw [hu17_u8 8 (by omega), hu8 8 (by omega), h8],
    by rw [hu17_u8 9 (by omega), hu8 9 (by omega), h9],
    by rw [hu17_u8 10 (by omega), hu8 10 (by omega), h10],
    by rw [hu17_u8 11 (by omega), hu8 11 (by omega), h11],
    by rw [hu17_u8 12 (by omega)]; dsimp only [u8, u7, u6, u5, u4, u3, u2, u1]; peel_setReg,
    by rw [hu17_u8 13 (by omega)]; dsimp only [u8, u7, u6, u5, u4, u3, u2]; peel_setReg,
    by rw [hu17_u8 14 (by omega)]; dsimp only [u8, u7, u6, u5, u4, u3]; peel_setReg,
    by rw [hu17_u8 15 (by omega)]; dsimp only [u8, u7, u6, u5, u4]; peel_setReg,
    by rw [hu17_u8 16 (by omega)]; dsimp only [u8, u7, u6, u5]; peel_setReg,
    by rw [hu17_u8 17 (by omega)]; dsimp only [u8, u7, u6]; peel_setReg,
    by rw [hu17_u8 18 (by omega)]; dsimp only [u8, u7]; peel_setReg,
    by rw [hu17_u8 19 (by omega)]; dsimp only [u8]; peel_setReg,
    by dsimp only [u17, u16, u15, u14, u13, u12]; peel_setReg,
    by dsimp only [u17, u16]; peel_setReg,
    by dsimp only [u17]; peel_setReg,
    by dsimp only [u17, u16, u15, u14, u13, u12, u11, u10, u9]; peel_setReg; exact h30,
    rfl, rfl⟩

theorem denseInit3P_spec (D e bi : ℕ) [NeZero D] (s : IBC.St)
    (h0 : s.reg 0 = (D : ℤ)) (h1 : s.reg 1 = (e : ℤ)) (h2 : s.reg 2 = (bi : ℤ))
    (h3 : s.reg 3 = (K₁ D : ℤ)) (h4 : s.reg 4 = (q D e : ℤ)) (h5 : s.reg 5 = (bP e : ℤ))
    (h6 : s.reg 6 = (bF e : ℤ)) (h7 : s.reg 7 = (K₂ D e : ℤ)) (h8 : s.reg 8 = (Kh D e : ℤ))
    (h9 : s.reg 9 = (KD D e : ℤ)) (h10 : s.reg 10 = (nRawL D e : ℤ))
    (h11 : s.reg 11 = (denseWidthL D e : ℤ))
    (h12 : s.reg 12 = (nRawL D e : ℤ)) (h13 : s.reg 13 = ((nRawL D e + 1 : ℕ) : ℤ))
    (h14 : s.reg 14 = (posTagL D e : ℤ)) (h15 : s.reg 15 = (posLabL D e : ℤ))
    (h16 : s.reg 16 = (posOffL D e : ℤ)) (h17 : s.reg 17 = (K₁ D : ℤ))
    (h18 : s.reg 18 = ((K₁ D + K₂ D e : ℕ) : ℤ)) (h19 : s.reg 19 = ((K₁ D + K₂ D e + Kh D e : ℕ) : ℤ))
    (h27 : s.reg 27 = ((nRawL D e + 5 + pRecOff D e : ℕ) : ℤ))
    (h28 : s.reg 28 = ((2 * q D e + 4 * bF e + 24 : ℕ) : ℤ))
    (h29 : s.reg 29 = 0) (h30 : s.reg 30 = (denseStepLen D e : ℤ)) :
    let V := denseV D e bi
    ∃ s', Runs denseInit3P s s' ((20 * (Nat.clog 2 D + e + 1) + 120) * iC V denseZi) ∧
      DenseRegsLoaded D e bi s' ∧ s'.arr = s.arr ∧ s'.out = s.out := by
  set V := denseV D e bi
  have hZ : ∀ r < 80, r < 2 ^ denseZi := fun r hr => by unfold denseZi; omega
  have hV_ge := denseV_ge D e bi
  have hq : q D e = Nat.clog 2 D + 2 * e + 8 := rfl
  have hbP : bP e = e + 4 := rfl
  have hbF : bF e = e + 6 := rfl
  have hltV : ∀ n, n + 2 ≤ 2 * q D e + 4 * bF e + 30 → n < 2 ^ V := fun n hn =>
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- 20: Qn = 2^q
  obtain ⟨u1, R1, u1_20, u1_fr, u1_a, u1_o⟩ :=
    pow2P_spec 4 20 (q D e) V denseZi s (by omega) (hZ 4 (by omega)) (hZ 20 (by omega)) (by omega) h4
  -- 21: Bn = 2^bP
  obtain ⟨u2, R2, u2_21, u2_fr, u2_a, u2_o⟩ :=
    pow2P_spec 5 21 (bP e) V denseZi u1 (by omega) (hZ 5 (by omega)) (hZ 21 (by omega)) (by omega)
      (by rw [u1_fr 5 (by omega), h5])
  -- 60: bP - 1; 22: 2^(bP - 1)
  have hu2_5 : u2.reg 5 = (bP e : ℤ) := by rw [u2_fr 5 (by omega), u1_fr 5 (by omega), h5]
  have r3 := op_ri' (V := V) .sub 60 5 1 u2 ((bP e - 1 : ℕ) : ℤ)
    (by show u2.reg 5 - 1 = _; rw [hu2_5]; omega)
    (hZ 60 (by omega)) (hZ 5 (by omega))
    (by rw [hu2_5]; refine natAbs_lt (hltV _ ?_); omega) (hltV 1 (by omega))
    (by rw [Int.natAbs_natCast]; refine hltV _ ?_; omega)
  set u3 := u2.setReg 60 ((bP e - 1 : ℕ) : ℤ)
  obtain ⟨u4, R4, u4_22, u4_fr, u4_a, u4_o⟩ :=
    pow2P_spec 60 22 (bP e - 1) V denseZi u3 (by omega) (hZ 60 (by omega)) (hZ 22 (by omega))
      (by omega) (by rw [setReg_reg_self])
  -- 23: 2^bF
  have hu4_6 : u4.reg 6 = (bF e : ℤ) := by
    rw [u4_fr 6 (by omega), setReg_reg_ne _ _ (by omega), u2_fr 6 (by omega), u1_fr 6 (by omega), h6]
  obtain ⟨u5, R5, u5_23, u5_fr, u5_a, u5_o⟩ :=
    pow2P_spec 6 23 (bF e) V denseZi u4 (by omega) (hZ 6 (by omega)) (hZ 23 (by omega)) (by omega) hu4_6
  -- 60: bF - 1; 24: 2^(bF - 1)
  have hu5_6 : u5.reg 6 = (bF e : ℤ) := by rw [u5_fr 6 (by omega), hu4_6]
  have r6 := op_ri' (V := V) .sub 60 6 1 u5 ((bF e - 1 : ℕ) : ℤ)
    (by show u5.reg 6 - 1 = _; rw [hu5_6]; omega)
    (hZ 60 (by omega)) (hZ 6 (by omega))
    (by rw [hu5_6]; refine natAbs_lt (hltV _ ?_); omega) (hltV 1 (by omega))
    (by rw [Int.natAbs_natCast]; refine hltV _ ?_; omega)
  set u6 := u5.setReg 60 ((bF e - 1 : ℕ) : ℤ)
  obtain ⟨u7, R7, u7_24, u7_fr, u7_a, u7_o⟩ :=
    pow2P_spec 60 24 (bF e - 1) V denseZi u6 (by omega) (hZ 60 (by omega)) (hZ 24 (by omega))
      (by omega) (by rw [setReg_reg_self])
  -- 60: 2*bF + 10; 25: 2^(2*bF + 10); 26: 4^(2*bF + 10)
  have hu7_6 : u7.reg 6 = (bF e : ℤ) := by rw [u7_fr 6 (by omega), setReg_reg_ne _ _ (by omega), hu5_6]
  have r8 := op_rr' (V := V) .add 60 6 6 u7 ((2 * bF e : ℕ) : ℤ)
    (by show u7.reg 6 + u7.reg 6 = _; rw [hu7_6]; push_cast; ring)
    (hZ 60 (by omega)) (hZ 6 (by omega)) (hZ 6 (by omega))
    (by rw [hu7_6]; refine natAbs_lt (hltV _ ?_); omega)
    (by rw [hu7_6]; refine natAbs_lt (hltV _ ?_); omega) (by try rw [Int.natAbs_natCast]; refine hltV _ ?_; omega)
  set u8 := u7.setReg 60 ((2 * bF e : ℕ) : ℤ)
  have r9 := op_ri' (V := V) .add 60 60 10 u8 ((2 * bF e + 10 : ℕ) : ℤ)
    (by show u8.reg 60 + 10 = _; rw [setReg_reg_self]; push_cast; rfl)
    (hZ 60 (by omega)) (hZ 60 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hltV _ ?_); omega)
    (hltV 10 (by omega)) (by rw [Int.natAbs_natCast]; refine hltV _ ?_; omega)
  set u9 := u8.setReg 60 ((2 * bF e + 10 : ℕ) : ℤ)
  obtain ⟨u10, R10, u10_25, u10_fr, u10_a, u10_o⟩ :=
    pow2P_spec 60 25 (2 * bF e + 10) V denseZi u9 (by omega) (hZ 60 (by omega)) (hZ 25 (by omega))
      (by omega) (by rw [setReg_reg_self])
  have h4eq : 2 ^ (2 * bF e + 10) * 2 ^ (2 * bF e + 10) = 4 ^ (2 * bF e + 10) := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  have h25lt : 2 ^ (2 * bF e + 10) < 2 ^ V :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h26lt : 4 ^ (2 * bF e + 10) < 2 ^ V := by
    rw [← h4eq, ← pow_add]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have r11 := op_rr' (V := V) .mul 26 25 25 u10 ((4 ^ (2 * bF e + 10) : ℕ) : ℤ)
    (by show u10.reg 25 * u10.reg 25 = _; rw [u10_25, ← Int.natCast_mul, h4eq])
    (hZ 26 (by omega)) (hZ 25 (by omega)) (hZ 25 (by omega))
    (by rw [u10_25]; exact natAbs_lt h25lt) (by rw [u10_25]; exact natAbs_lt h25lt)
    (natAbs_lt h26lt)
  set u11 := u10.setReg 26 ((4 ^ (2 * bF e + 10) : ℕ) : ℤ)
  have hall := R1.seq (R2.seq (r3.seq (R4.seq (R5.seq (r6.seq (R7.seq (r8.seq (r9.seq (R10.seq r11)))))))))
  have hpres : ∀ r, (r ≤ 19 ∨ (27 ≤ r ∧ r ≤ 30)) → u11.reg r = s.reg r := fun r hr => by
    rw [setReg_reg_ne _ _ (by omega), u10_fr r (by omega), setReg_reg_ne _ _ (by omega),
        setReg_reg_ne _ _ (by omega), u7_fr r (by omega), setReg_reg_ne _ _ (by omega),
        u5_fr r (by omega), u4_fr r (by omega), setReg_reg_ne _ _ (by omega),
        u2_fr r (by omega), u1_fr r (by omega)]
  refine ⟨u11, hall.mono ?_,
    ⟨by rw [hpres 0 (by omega), h0], by rw [hpres 1 (by omega), h1], by rw [hpres 2 (by omega), h2],
     by rw [hpres 3 (by omega), h3], by rw [hpres 4 (by omega), h4], by rw [hpres 5 (by omega), h5],
     by rw [hpres 6 (by omega), h6], by rw [hpres 7 (by omega), h7], by rw [hpres 8 (by omega), h8],
     by rw [hpres 9 (by omega), h9], by rw [hpres 10 (by omega), h10], by rw [hpres 11 (by omega), h11],
     by rw [hpres 12 (by omega), h12], by rw [hpres 13 (by omega), h13], by rw [hpres 14 (by omega), h14],
     by rw [hpres 15 (by omega), h15], by rw [hpres 16 (by omega), h16], by rw [hpres 17 (by omega), h17],
     by rw [hpres 18 (by omega), h18], by rw [hpres 19 (by omega), h19],
     by rw [setReg_reg_ne _ _ (by omega), u10_fr 20 (by omega), setReg_reg_ne _ _ (by omega),
            setReg_reg_ne _ _ (by omega), u7_fr 20 (by omega), setReg_reg_ne _ _ (by omega),
            u5_fr 20 (by omega), u4_fr 20 (by omega), setReg_reg_ne _ _ (by omega),
            u2_fr 20 (by omega), u1_20],
     by rw [setReg_reg_ne _ _ (by omega), u10_fr 21 (by omega), setReg_reg_ne _ _ (by omega),
            setReg_reg_ne _ _ (by omega), u7_fr 21 (by omega), setReg_reg_ne _ _ (by omega),
            u5_fr 21 (by omega), u4_fr 21 (by omega), setReg_reg_ne _ _ (by omega), u2_21],
     by rw [setReg_reg_ne _ _ (by omega), u10_fr 22 (by omega), setReg_reg_ne _ _ (by omega),
            setReg_reg_ne _ _ (by omega), u7_fr 22 (by omega), setReg_reg_ne _ _ (by omega),
            u5_fr 22 (by omega), u4_22],
     by rw [setReg_reg_ne _ _ (by omega), u10_fr 23 (by omega), setReg_reg_ne _ _ (by omega),
            setReg_reg_ne _ _ (by omega), u7_fr 23 (by omega), setReg_reg_ne _ _ (by omega), u5_23],
     by rw [setReg_reg_ne _ _ (by omega), u10_fr 24 (by omega), setReg_reg_ne _ _ (by omega),
            setReg_reg_ne _ _ (by omega), u7_24],
     by rw [setReg_reg_ne _ _ (by omega), u10_25],
     by rw [setReg_reg_self],
     by rw [hpres 27 (by omega), h27], by rw [hpres 28 (by omega), h28],
     by rw [hpres 29 (by omega), h29], by rw [hpres 30 (by omega), h30]⟩,
    by dsimp only [u11]; rw [setReg_arr, u10_a]; dsimp only [u9, u8]; (repeat rw [setReg_arr]); rw [u7_a]; dsimp only [u6]; rw [setReg_arr, u5_a, u4_a]; dsimp only [u3]; rw [setReg_arr, u2_a, u1_a],
    by dsimp only [u11]; rw [setReg_out, u10_o]; dsimp only [u9, u8]; (repeat rw [setReg_out]); rw [u7_o]; dsimp only [u6]; rw [setReg_out, u5_o, u4_o]; dsimp only [u3]; rw [setReg_out, u2_o, u1_o]⟩
  set C := iC V denseZi
  have hsum : (2 * q D e + 2) * C + (2 * bP e + 2) * C + C + (2 * (bP e - 1) + 2) * C +
      (2 * bF e + 2) * C + C + (2 * (bF e - 1) + 2) * C + C + C + (2 * (2 * bF e + 10) + 2) * C + C =
      (2 * q D e + 2 * bP e + 2 * (bP e - 1) + 2 * bF e + 2 * (bF e - 1) + 4 * bF e + 37) * C := by ring
  have hbound : 2 * q D e + 2 * bP e + 2 * (bP e - 1) + 2 * bF e + 2 * (bF e - 1) + 4 * bF e + 37 ≤
      20 * (Nat.clog 2 D + e + 1) + 120 := by omega
  have hmul := Nat.mul_le_mul_right C hbound
  omega

/-- Combined specification of `denseInitP`. -/
theorem denseInitP_spec (D e bi : ℕ) [NeZero D] (s : IBC.St)
    (h0 : s.reg 0 = (D : ℤ)) (h1 : s.reg 1 = (e : ℤ)) (h2 : s.reg 2 = (bi : ℤ)) :
    let V := denseV D e bi
    ∃ s', Runs denseInitP s s' ((5 * D + 40 * (Nat.clog 2 D + e + 1) + 360) * iC V denseZi) ∧
      DenseRegsLoaded D e bi s' ∧ s'.arr = s.arr ∧ s'.out = s.out := by
  obtain ⟨u1, R1, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a30, ua1, uo1⟩ :=
    denseInit1P_spec D e bi s h0 h1 h2
  obtain ⟨u2, R2, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16,
    b17, b18, b19, b27, b28, b29, b30, ua2, uo2⟩ :=
    denseInit2P_spec D e bi u1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a30
  obtain ⟨u3, R3, hL, ua3, uo3⟩ :=
    denseInit3P_spec D e bi u2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16
      b17 b18 b19 b27 b28 b29 b30
  have hall := R1.seq (R2.seq R3)
  refine ⟨u3, hall.mono ?_, hL, by rw [ua3, ua2, ua1], by rw [uo3, uo2, uo1]⟩
  set C := iC (denseV D e bi) denseZi
  have h1' : (5 * D + 20 * (Nat.clog 2 D + e + 1) + 220) * C +
      (17 * C + (20 * (Nat.clog 2 D + e + 1) + 120) * C) =
      (5 * D + 40 * (Nat.clog 2 D + e + 1) + 357) * C := by ring
  rw [h1']
  exact Nat.mul_le_mul_right C (by omega)

end InitSub

/-! ### 4. Subprogram 2: `denseRootTabsP` (both root-of-unity tables into arrays `1, 2` and `3, 4`) -/

section RootTabsSub

/-- Populates root table `(prec e, bP e + 1)` in arrays `1, 2` and `(2 * bF e + 12, bF e + 1)`
in arrays `3, 4`, using scratch registers `60 .. 75`. -/
def denseRootTabsP : Prog :=
  -- Table 1: pr = 2*e + 18, bb = bP + 1
  .seq (.ins (.op .add (.reg 60) (.reg 1) (.reg 1)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.imm 18)))
  (.seq (.ins (.op .add (.reg 61) (.reg 5) (.imm 1)))
  (.seq (W1x.rtP 60 1 2)
  -- Table 2: pr = 2*bF + 12, bb = bF + 1
  (.seq (.ins (.op .add (.reg 60) (.reg 6) (.reg 6)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.imm 12)))
  (.seq (.ins (.op .add (.reg 61) (.reg 6) (.imm 1)))
        (W1x.rtP 60 3 4)))))))

theorem denseRootTabsP_spec (D e bi : ℕ) [NeZero D] (s : IBC.St)
    (hL : DenseRegsLoaded D e bi s)
    (hz1 : ∀ i, s.arr 1 i = 0) (hz2 : ∀ i, s.arr 2 i = 0)
    (hz3 : ∀ i, s.arr 3 i = 0) (hz4 : ∀ i, s.arr 4 i = 0) :
    let V := denseV D e bi
    ∃ s', Runs denseRootTabsP s s'
        (6 * iC V denseZi +
          W1x.rtTime (prec e) (bP e + 1) denseZi +
          W1x.rtTime (2 * bF e + 12) (bF e + 1) denseZi) ∧
      DenseRegsLoaded D e bi s' ∧
      s'.arr 0 = s.arr 0 ∧
      (∀ i, s'.arr 1 i = (AsmT.rreL (prec e) (bP e + 1)).getD i 0) ∧
      (∀ i, s'.arr 2 i = (AsmT.rimL (prec e) (bP e + 1)).getD i 0) ∧
      (∀ i, s'.arr 3 i = (AsmT.rreL (2 * bF e + 12) (bF e + 1)).getD i 0) ∧
      (∀ i, s'.arr 4 i = (AsmT.rimL (2 * bF e + 12) (bF e + 1)).getD i 0) ∧
      s'.out = s.out := by
  set V := denseV D e bi
  have hZ : ∀ r < 80, r < 2 ^ denseZi := fun r hr => by unfold denseZi; omega
  have hV_ge := denseV_ge D e bi
  have hltV : ∀ n, n + 2 ≤ 2 * q D e + 4 * bF e + 30 → n < 2 ^ V := fun n hn =>
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hbP : bP e = e + 4 := rfl
  have hbF : bF e = e + 6 := rfl
  have hpr : prec e = 2 * e + 18 := rfl
  have hq : q D e = Nat.clog 2 D + 2 * e + 8 := rfl
  have r1 := op_rr' (V := V) .add 60 1 1 s ((2 * e : ℕ) : ℤ)
    (by show s.reg 1 + s.reg 1 = _; rw [hL.r1]; push_cast; ring)
    (hZ 60 (by omega)) (hZ 1 (by omega)) (hZ 1 (by omega))
    (by rw [hL.r1]; refine natAbs_lt (hltV _ ?_); omega)
    (by rw [hL.r1]; refine natAbs_lt (hltV _ ?_); omega) (by try rw [Int.natAbs_natCast]; refine hltV _ ?_; omega)
  set u1 := s.setReg 60 ((2 * e : ℕ) : ℤ)
  have r2 := op_ri' (V := V) .add 60 60 18 u1 (prec e : ℤ)
    (by show u1.reg 60 + 18 = _; rw [setReg_reg_self, hpr]; push_cast; rfl)
    (hZ 60 (by omega)) (hZ 60 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hltV _ ?_); omega)
    (hltV 18 (by omega)) (by rw [Int.natAbs_natCast]; refine hltV _ ?_; omega)
  set u2 := u1.setReg 60 (prec e : ℤ)
  have r3 := op_ri' (V := V) .add 61 5 1 u2 ((bP e + 1 : ℕ) : ℤ)
    (by show u2.reg 5 + 1 = _; dsimp only [u2, u1]; peel_setReg; rw [hL.r5]; push_cast; rfl)
    (hZ 61 (by omega)) (hZ 5 (by omega))
    (by dsimp only [u2, u1]; peel_setReg; rw [hL.r5]; refine natAbs_lt (hltV _ ?_); omega)
    (hltV 1 (by omega)) (by rw [Int.natAbs_natCast]; refine hltV _ ?_; omega)
  set u3 := u2.setReg 61 ((bP e + 1 : ℕ) : ℤ)
  obtain ⟨⟨hA1, hA2, hfr4, hArr4, ho4⟩, hc4⟩ :=
    W1x.rootTab_spec 60 1 2 denseZi (by decide) (by unfold denseZi; omega) (prec e) (bP e + 1) u3
      ⟨by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self], by rw [setReg_reg_self], hz1, hz2⟩
  set u4 := ((W1x.rtP 60 1 2).run u3).val
  have R4 : Runs (W1x.rtP 60 1 2) u3 u4 (W1x.rtTime (prec e) (bP e + 1) denseZi) := ⟨rfl, hc4⟩
  have hu4_6 : u4.reg 6 = (bF e : ℤ) := by
    rw [hfr4 6 (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega),
        setReg_reg_ne _ _ (by omega), hL.r6]
  have r5 := op_rr' (V := V) .add 60 6 6 u4 ((2 * bF e : ℕ) : ℤ)
    (by show u4.reg 6 + u4.reg 6 = _; rw [hu4_6]; push_cast; ring)
    (hZ 60 (by omega)) (hZ 6 (by omega)) (hZ 6 (by omega))
    (by rw [hu4_6]; refine natAbs_lt (hltV _ ?_); omega)
    (by rw [hu4_6]; refine natAbs_lt (hltV _ ?_); omega) (by try rw [Int.natAbs_natCast]; refine hltV _ ?_; omega)
  set u5 := u4.setReg 60 ((2 * bF e : ℕ) : ℤ)
  have r6 := op_ri' (V := V) .add 60 60 12 u5 ((2 * bF e + 12 : ℕ) : ℤ)
    (by show u5.reg 60 + 12 = _; rw [setReg_reg_self]; push_cast; rfl)
    (hZ 60 (by omega)) (hZ 60 (by omega))
    (by rw [setReg_reg_self]; refine natAbs_lt (hltV _ ?_); omega)
    (hltV 12 (by omega)) (by rw [Int.natAbs_natCast]; refine hltV _ ?_; omega)
  set u6 := u5.setReg 60 ((2 * bF e + 12 : ℕ) : ℤ)
  have r7 := op_ri' (V := V) .add 61 6 1 u6 ((bF e + 1 : ℕ) : ℤ)
    (by show u6.reg 6 + 1 = _; dsimp only [u6, u5]; peel_setReg; rw [hu4_6]; push_cast; rfl)
    (hZ 61 (by omega)) (hZ 6 (by omega))
    (by dsimp only [u6, u5]; peel_setReg; rw [hu4_6]; refine natAbs_lt (hltV _ ?_); omega)
    (hltV 1 (by omega)) (by rw [Int.natAbs_natCast]; refine hltV _ ?_; omega)
  set u7 := u6.setReg 61 ((bF e + 1 : ℕ) : ℤ)
  have hu7_z3 : ∀ i, u7.arr 3 i = 0 := fun i => by
    change u4.arr 3 i = 0; rw [hArr4 3 (by omega) (by omega)]; exact hz3 i
  have hu7_z4 : ∀ i, u7.arr 4 i = 0 := fun i => by
    change u4.arr 4 i = 0; rw [hArr4 4 (by omega) (by omega)]; exact hz4 i
  obtain ⟨⟨hA3, hA4, hfr8, hArr8, ho8⟩, hc8⟩ :=
    W1x.rootTab_spec 60 3 4 denseZi (by decide) (by unfold denseZi; omega) (2 * bF e + 12) (bF e + 1) u7
      ⟨by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self], by rw [setReg_reg_self], hu7_z3, hu7_z4⟩
  set u8 := ((W1x.rtP 60 3 4).run u7).val
  have R8 : Runs (W1x.rtP 60 3 4) u7 u8 (W1x.rtTime (2 * bF e + 12) (bF e + 1) denseZi) := ⟨rfl, hc8⟩
  have hall := r1.seq (r2.seq (r3.seq (R4.seq (r5.seq (r6.seq (r7.seq R8))))))
  have hL8 : DenseRegsLoaded D e bi u8 := hL.of_frame fun r hr => by
    rw [hfr8 r (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega),
        setReg_reg_ne _ _ (by omega), hfr4 r (by omega), setReg_reg_ne _ _ (by omega),
        setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega)]
  refine ⟨u8, hall.mono (by omega), hL8,
    by rw [hArr8 0 (by omega) (by omega)]; change u4.arr 0 = _; rw [hArr4 0 (by omega) (by omega)]; rfl,
    fun i => by rw [hArr8 1 (by omega) (by omega)]; exact hA1 i,
    fun i => by rw [hArr8 2 (by omega) (by omega)]; exact hA2 i,
    hA3, hA4, by rw [ho8]; exact ho4⟩

end RootTabsSub

/-! ### 5. Subprogram 3: `denseSumP` (exact integer total squared norm into register `31`) -/

section SumSub

/-- Computes `reg 31 := totInt bi y` by looping `x = 0 .. D - 1` over array `0`.
Modifies only registers `31, 32, 38, 39, 60, 61`. -/
def denseSumP : Prog :=
  .seq (.ins (.mov (.reg 31) (.imm 0)))
  (.seq (.ins (.mov (.reg 32) (.imm 0)))
    (.rep (.reg 0)
      (.seq (.ins (.op .add (.reg 60) (.reg 32) (.reg 32)))
      (.seq (.ins (.mov (.reg 38) (.idx 0 60)))
      (.seq (.ins (.op .add (.reg 61) (.reg 60) (.imm 1)))
      (.seq (.ins (.mov (.reg 39) (.idx 0 61)))
      (.seq (.ins (.op .mul (.reg 60) (.reg 38) (.reg 38)))
      (.seq (.ins (.op .mul (.reg 61) (.reg 39) (.reg 39)))
      (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 61)))
      (.seq (.ins (.op .add (.reg 31) (.reg 31) (.reg 60)))
            (.ins (.op .add (.reg 32) (.reg 32) (.imm 1)))))))))))))

theorem denseSumP_spec (D e bi : ℕ) [NeZero D] (y : Fin D → QC)
    (hb : ∀ x, Bd (2 ^ bi) 2 (y x)) (s : IBC.St)
    (hL : DenseRegsLoaded D e bi s)
    (harr0 : s.arr 0 = (denseIn D e bi y).arr 0) :
    let V := denseV D e bi
    ∃ s', Runs denseSumP s s' ((10 * D + 3) * iC V denseZi) ∧
      DenseRegsLoaded D e bi s' ∧
      s'.reg 31 = (totInt bi y : ℤ) ∧
      s'.arr = s.arr ∧ s'.out = s.out := by
  set V := denseV D e bi
  have hZ : ∀ r < 80, r < 2 ^ denseZi := fun r hr => by unfold denseZi; omega
  have hV_ge := denseV_ge D e bi
  have hV_bi : Nat.clog 2 D + 2 * bi + 6 ≤ V := denseV_ge_bi D e bi
  have hD_lt : D < 2 ^ V := D_lt_two_pow_denseV D e bi
  have h2D_lt : 2 * D + 1 < 2 ^ V := by
    have h1 : 2 * D + 1 < 2 ^ (Nat.clog 2 D + 2) := by
      have hD : D ≤ 2 ^ Nat.clog 2 D := card_le D
      have hpow : 2 ^ (Nat.clog 2 D + 2) = 4 * 2 ^ Nat.clog 2 D := by rw [pow_add]; ring
      have hpos : 1 ≤ 2 ^ Nat.clog 2 D := Nat.one_le_two_pow
      omega
    exact lt_two_pow_denseV h1 hV_ge.2.2.1
  have hS_lt : totInt bi y < 2 ^ V :=
    lt_two_pow_denseV (totInt_lt hb) (by omega)
  have hbi_lt : 2 ^ (2 * bi + 5) ≤ 2 ^ V :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h0V : (0 : ℤ).natAbs < 2 ^ V := by simp
  have h1V : (1 : ℤ).natAbs < 2 ^ V := by simpa using Nat.one_lt_two_pow (by omega : V ≠ 0)
  have r1 := mov_ri' (V := V) 31 0 s (hZ 31 (by omega)) h0V
  set u1 := s.setReg 31 0
  have r2 := mov_ri' (V := V) 32 0 u1 (hZ 32 (by omega)) h0V
  set u2 := u1.setReg 32 0
  let body :=
    Prog.seq (.ins (.op .add (.reg 60) (.reg 32) (.reg 32)))
    (.seq (.ins (.mov (.reg 38) (.idx 0 60)))
    (.seq (.ins (.op .add (.reg 61) (.reg 60) (.imm 1)))
    (.seq (.ins (.mov (.reg 39) (.idx 0 61)))
    (.seq (.ins (.op .mul (.reg 60) (.reg 38) (.reg 38)))
    (.seq (.ins (.op .mul (.reg 61) (.reg 39) (.reg 39)))
    (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 61)))
    (.seq (.ins (.op .add (.reg 31) (.reg 31) (.reg 60)))
          (.ins (.op .add (.reg 32) (.reg 32) (.imm 1))))))))))
  let I : ℕ → IBC.St → Prop := fun j t => j ≤ D ∧
    t.reg 32 = ((D - j : ℕ) : ℤ) ∧
    t.reg 31 = (cumInt bi y (D - j) : ℤ) ∧
    (∀ r, r ≤ 30 → t.reg r = s.reg r) ∧
    t.arr = s.arr ∧ t.out = s.out
  have hstep : ∀ j t, I (j + 1) t → I j (body.run t).val ∧ (body.run t).cost ≤ 9 * iC V denseZi := by
    intro j t ⟨hj, ht32, ht31, htfr, hta, hto⟩
    set k := D - (j + 1)
    have hkD : k < D := by omega
    set xk : Fin D := ⟨k, hkD⟩
    have hkn : D - j = k + 1 := by omega
    have hrxB := (dyNum_natAbs_lt (hb xk)).1
    have hsxB := (dyNum_natAbs_lt (hb xk)).2
    have hnmB := nmInt_lt xk (hb xk)
    have hcumB : cumInt bi y k < 2 ^ V := lt_of_le_of_lt (cumInt_le_totInt y k) hS_lt
    have hcumNext : cumInt bi y (k + 1) < 2 ^ V := lt_of_le_of_lt (cumInt_le_totInt y (k + 1)) hS_lt
    have hrxV : (dyNum bi (y xk).re).natAbs < 2 ^ V :=
      lt_of_lt_of_le hrxB (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hsxV : (dyNum bi (y xk).im).natAbs < 2 ^ V :=
      lt_of_lt_of_le hsxB (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hsqReV : (dyNum bi (y xk).re * dyNum bi (y xk).re).natAbs < 2 ^ V := by
      rw [Int.natAbs_mul]
      have hlt : (dyNum bi (y xk).re).natAbs * (dyNum bi (y xk).re).natAbs < 2 ^ (2 * bi + 5) := by
        have h1 : (dyNum bi (y xk).re).natAbs ^ 2 ≤ nmInt bi y xk := by unfold nmInt; omega
        rw [sq] at h1; omega
      exact lt_of_lt_of_le hlt hbi_lt
    have hsqImV : (dyNum bi (y xk).im * dyNum bi (y xk).im).natAbs < 2 ^ V := by
      rw [Int.natAbs_mul]
      have hlt : (dyNum bi (y xk).im).natAbs * (dyNum bi (y xk).im).natAbs < 2 ^ (2 * bi + 5) := by
        have h1 : (dyNum bi (y xk).im).natAbs ^ 2 ≤ nmInt bi y xk := by unfold nmInt; omega
        rw [sq] at h1; omega
      exact lt_of_lt_of_le hlt hbi_lt
    have q1 := op_rr' (V := V) .add 60 32 32 t ((2 * k : ℕ) : ℤ)
      (by show t.reg 32 + t.reg 32 = _; rw [ht32]; push_cast; ring)
      (hZ 60 (by omega)) (hZ 32 (by omega)) (hZ 32 (by omega))
      (by rw [ht32]; exact natAbs_lt (by omega)) (by rw [ht32]; exact natAbs_lt (by omega))
      (natAbs_lt (by omega))
    set t1 := t.setReg 60 ((2 * k : ℕ) : ℤ)
    have q2 := mov_ra' (V := V) 38 0 60 t1 (dyNum bi (y xk).re)
      (by rw [setReg_arr, hta, harr0, setReg_reg_self, Int.toNat_natCast]; exact denseIn_arr0_re y xk)
      (hZ 38 (by omega)) (hZ 0 (by omega)) (hZ 60 (by omega))
      (by rw [setReg_reg_self]; exact natAbs_lt (by omega)) hrxV
    set t2 := t1.setReg 38 (dyNum bi (y xk).re)
    have q3 := op_ri' (V := V) .add 61 60 1 t2 ((2 * k + 1 : ℕ) : ℤ)
      (by show t2.reg 60 + 1 = _; simp [t2, t1])
      (hZ 61 (by omega)) (hZ 60 (by omega))
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]; exact natAbs_lt (by omega))
      h1V (natAbs_lt (by omega))
    set t3 := t2.setReg 61 ((2 * k + 1 : ℕ) : ℤ)
    have q4 := mov_ra' (V := V) 39 0 61 t3 (dyNum bi (y xk).im)
      (by rw [setReg_arr, setReg_arr, setReg_arr, hta, harr0, setReg_reg_self, Int.toNat_natCast]
          exact denseIn_arr0_im y xk)
      (hZ 39 (by omega)) (hZ 0 (by omega)) (hZ 61 (by omega))
      (by rw [setReg_reg_self]; exact natAbs_lt (by omega)) hsxV
    set t4 := t3.setReg 39 (dyNum bi (y xk).im)
    have ht4_38 : t4.reg 38 = dyNum bi (y xk).re := by
      simp [t4, t3, t2]
    have q5 := op_rr' (V := V) .mul 60 38 38 t4 (dyNum bi (y xk).re * dyNum bi (y xk).re)
      (by show t4.reg 38 * t4.reg 38 = _; rw [ht4_38])
      (hZ 60 (by omega)) (hZ 38 (by omega)) (hZ 38 (by omega))
      (by rw [ht4_38]; exact hrxV) (by rw [ht4_38]; exact hrxV) hsqReV
    set t5 := t4.setReg 60 (dyNum bi (y xk).re * dyNum bi (y xk).re)
    have ht5_39 : t5.reg 39 = dyNum bi (y xk).im := by simp [t5, t4]
    have q6 := op_rr' (V := V) .mul 61 39 39 t5 (dyNum bi (y xk).im * dyNum bi (y xk).im)
      (by show t5.reg 39 * t5.reg 39 = _; rw [ht5_39])
      (hZ 61 (by omega)) (hZ 39 (by omega)) (hZ 39 (by omega))
      (by rw [ht5_39]; exact hsxV) (by rw [ht5_39]; exact hsxV) hsqImV
    set t6 := t5.setReg 61 (dyNum bi (y xk).im * dyNum bi (y xk).im)
    have q7 := op_rr' (V := V) .add 60 60 61 t6 (nmInt bi y xk : ℤ)
      (by show t6.reg 60 + t6.reg 61 = _; simp [t6, t5, nmInt_eq_int])
      (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 61 (by omega))
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]; exact hsqReV)
      (by rw [setReg_reg_self]; exact hsqImV) (natAbs_lt (lt_of_lt_of_le hnmB hbi_lt))
    set t7 := t6.setReg 60 (nmInt bi y xk : ℤ)
    have ht7_31 : t7.reg 31 = (cumInt bi y k : ℤ) := by
      simp [t7, t6, t5, t4, t3, t2, t1, ht31]
    have q8 := op_rr' (V := V) .add 31 31 60 t7 (cumInt bi y (k + 1) : ℤ)
      (by show t7.reg 31 + t7.reg 60 = _; rw [ht7_31, setReg_reg_self, cumInt_succ y xk]; push_cast; rfl)
      (hZ 31 (by omega)) (hZ 31 (by omega)) (hZ 60 (by omega))
      (by rw [ht7_31]; exact natAbs_lt hcumB) (by rw [setReg_reg_self]; exact natAbs_lt (lt_of_lt_of_le hnmB hbi_lt))
      (natAbs_lt hcumNext)
    set t8 := t7.setReg 31 (cumInt bi y (k + 1) : ℤ)
    have ht8_32 : t8.reg 32 = (k : ℤ) := by
      simp [t8, t7, t6, t5, t4, t3, t2, t1, ht32]
    have q9 := op_ri' (V := V) .add 32 32 1 t8 ((k + 1 : ℕ) : ℤ)
      (by show t8.reg 32 + 1 = _; rw [ht8_32]; push_cast; rfl)
      (hZ 32 (by omega)) (hZ 32 (by omega))
      (by rw [ht8_32]; exact natAbs_lt (by omega)) h1V (natAbs_lt (by omega))
    have hall := q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq (q7.seq (q8.seq q9)))))))
    rw [hall.1]
    refine ⟨⟨by omega, by rw [setReg_reg_self, hkn],
      by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self, hkn],
      fun r hr => by dsimp only [t8, t7, t6, t5, t4, t3, t2, t1]; peel_setReg; rw [htfr r hr],
      by simpa [t8, t7, t6, t5, t4, t3, t2, t1] using hta,
      by simpa [t8, t7, t6, t5, t4, t3, t2, t1] using hto⟩, hall.2.trans (by omega)⟩
  have hI0 : I D u2 := ⟨le_rfl, by simp [u2], by simp [u2, u1, cumInt_zero],
    fun r hr => by dsimp only [u2, u1]; peel_setReg, rfl, rfl⟩
  have hu2_0 : u2.reg 0 = (D : ℤ) := by simp [u2, u1, hL.r0]
  obtain ⟨⟨_, _, hf31, hffr, hfa, hfo⟩, hC⟩ :=
    rep_runs (V := V) I (hZ 0 (by omega)) hu2_0 hD_lt hstep hI0
  have hrep : Runs (.rep (.reg 0) body) u2 _ (iC V denseZi + D * (iC V denseZi + 9 * iC V denseZi)) := ⟨rfl, hC⟩
  have hall := r1.seq (r2.seq hrep)
  have hcumD : cumInt bi y D = totInt bi y := by
    unfold cumInt totInt
    exact Finset.sum_congr rfl fun j _ => by simp [j.2]
  refine ⟨_, hall.mono ?_, hL.of_frame hffr, by simpa [hcumD] using hf31, hfa, hfo⟩
  set C := iC V denseZi
  have e : C + (C + (C + D * (C + 9 * C))) = (10 * D + 3) * C := by ring
  omega

end SumSub

end MinorCov

end LinearQuerySynthesis

