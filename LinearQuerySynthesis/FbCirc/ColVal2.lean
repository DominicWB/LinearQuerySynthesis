/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.ColVal

/-!
# The values of the column-word block, II: the records and the parities

From the output words `g` of the block (`gW`), the mass numerators `MN`, their prefix sums `PN`
and the floors `FN` (`F_x = ⌊Q P_x / 2^{2 b_R + 2}⌋`): the label `k1N` of the first word (the
interval holding the offset), the label `x2N` of the second word, the selected left ends,
lengths, entries `conj g` and phase flags, the phase residues (angle blocks), the record indices,
the gate fields and **the parities of the two complete words with the mask** (`P1_val`,
`P2_val`).
-/

open scoped Matrix

namespace LinearQuerySynthesis

namespace ClC

open SLC SLC.WExp Exec FbC Matrix
open SelC.Par (cmulE)

/-- The point of an angle block from its two input words at scale `2^E`. -/
def zOfB (E : ℕ) (G : ℕ → ℤ) (px py : ℕ) : QC :=
  ⟨((G px : ℤ) : ℚ) / 2 ^ E, ((G py : ℤ) : ℚ) / 2 ^ E⟩

namespace CPar

variable (C : CPar)

/-! ### The masses and the floors -/

/-- The mass numerators of the labels at scale `2^{2 b_R + 2}`, from the output numerators `gv`:
`[ρ = x] 2^{2 b_R}` for `x < k`; `[k ≤ ρ < d] m |g_{m-1,a}|²` for `x = k + (m - 1) k + a`. -/
def MN (ρ : ℕ) (gv : ℕ → ℕ → ℕ → ℤ) (x : ℕ) : ℤ :=
  if x < C.k then (if ρ = x then 2 ^ (2 * C.bR) else 0)
  else if C.k ≤ ρ ∧ ρ < C.d then
    (((x - C.k) / C.k + 1 : ℕ) : ℤ) *
      (gv ((x - C.k) / C.k) ((x - C.k) % C.k) 0 * gv ((x - C.k) / C.k) ((x - C.k) % C.k) 0 +
        gv ((x - C.k) / C.k) ((x - C.k) % C.k) 1 * gv ((x - C.k) / C.k) ((x - C.k) % C.k) 1)
  else 0

/-- Their prefix sums. -/
def PN (ρ : ℕ) (gv : ℕ → ℕ → ℕ → ℤ) (x : ℕ) : ℤ := ∑ y ∈ Finset.range x, C.MN ρ gv y

/-- The floors `F_x = ⌊Q P_x / 2^{2 b_R + 2}⌋`. -/
def FN (ρ : ℕ) (gv : ℕ → ℕ → ℕ → ℤ) (x : ℕ) : ℕ := (C.PN ρ gv x).toNat * 2 ^ C.qQ / 2 ^ C.eM

/-- The right end of interval `x`: `F_{x+1}`, or `Q` for the failure label. -/
def FRN (ρ : ℕ) (gv : ℕ → ℕ → ℕ → ℤ) (x : ℕ) : ℕ := if x < C.D then C.FN ρ gv (x + 1) else C.Q

/-- The label of the first word: the last `x ≤ D` with `F_x ≤ t`. -/
def k1N (ρ : ℕ) (gv : ℕ → ℕ → ℕ → ℤ) (t : ℕ) : ℕ :=
  Nat.findGreatest (fun x => C.FN ρ gv x ≤ t) C.D

/-- The entry `g` of a label `x ≥ k` (zero for the other labels). -/
def gx (gv : ℕ → ℕ → ℕ → ℤ) (x q : ℕ) : ℤ :=
  if C.k ≤ x ∧ x < C.D then gv ((x - C.k) / C.k) ((x - C.k) % C.k) q else 0

/-- The phase flag of a label: `[k ≤ ρ < d][k ≤ x < D]`. -/
def flN (ρ x : ℕ) : ℕ := if C.k ≤ ρ ∧ ρ < C.d ∧ C.k ≤ x ∧ x < C.D then 1 else 0

variable {C}

theorem MN_nonneg (ρ : ℕ) (gv : ℕ → ℕ → ℕ → ℤ) (x : ℕ) : 0 ≤ C.MN ρ gv x := by
  unfold MN
  split_ifs
  · positivity
  · exact le_rfl
  · exact mul_nonneg (by positivity) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  · exact le_rfl

theorem PN_nonneg (ρ : ℕ) (gv : ℕ → ℕ → ℕ → ℤ) (x : ℕ) : 0 ≤ C.PN ρ gv x :=
  Finset.sum_nonneg fun y _ => MN_nonneg ρ gv y

theorem PN_mono (ρ : ℕ) (gv : ℕ → ℕ → ℕ → ℤ) : Monotone (C.PN ρ gv) := by
  refine monotone_nat_of_le_succ fun x => ?_
  unfold PN
  rw [Finset.sum_range_succ]
  linarith [MN_nonneg (C := C) ρ gv x]

theorem FN_mono (ρ : ℕ) (gv : ℕ → ℕ → ℕ → ℤ) : Monotone (C.FN ρ gv) := by
  intro x y hxy
  unfold FN
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_right
  have := PN_mono (C := C) ρ gv hxy
  omega

theorem FN_zero (ρ : ℕ) (gv : ℕ → ℕ → ℕ → ℤ) : C.FN ρ gv 0 = 0 := by
  simp [FN, PN]

theorem k1N_le (ρ : ℕ) (gv : ℕ → ℕ → ℕ → ℤ) (t : ℕ) : C.k1N ρ gv t ≤ C.D := Nat.findGreatest_le _

theorem x2N_le (q : ℕ) : C.x2N q ≤ C.D := by
  unfold x2N; split_ifs with h <;> omega

theorem FN_le_FRN {ρ : ℕ} {gv : ℕ → ℕ → ℕ → ℤ} (hS : C.FN ρ gv C.D ≤ C.Q) {x : ℕ} (hx : x ≤ C.D) :
    C.FN ρ gv x ≤ C.FRN ρ gv x := by
  unfold FRN; split_ifs with h
  · exact FN_mono ρ gv (Nat.le_succ x)
  · exact (FN_mono ρ gv hx).trans hS

theorem FRN_le {ρ : ℕ} {gv : ℕ → ℕ → ℕ → ℤ} (hS : C.FN ρ gv C.D ≤ C.Q) {x : ℕ} :
    C.FRN ρ gv x ≤ C.Q := by
  unfold FRN; split_ifs with h
  · exact (FN_mono ρ gv (show x + 1 ≤ C.D by omega)).trans hS
  · exact le_rfl

/-- **The interval of the first word's label** contains the offset. -/
theorem k1N_spec {ρ : ℕ} {gv : ℕ → ℕ → ℕ → ℤ} {t : ℕ} (htQ : t < C.Q) :
    C.k1N ρ gv t ≤ C.D ∧ C.FN ρ gv (C.k1N ρ gv t) ≤ t ∧ t < C.FRN ρ gv (C.k1N ρ gv t) := by
  refine ⟨Nat.findGreatest_le _, Nat.findGreatest_spec (P := fun x => C.FN ρ gv x ≤ t)
    (m := 0) (Nat.zero_le _) (by show C.FN ρ gv 0 ≤ t; rw [FN_zero]; exact Nat.zero_le _), ?_⟩
  unfold FRN
  split_ifs with h
  · have := Nat.findGreatest_is_greatest (P := fun x => C.FN ρ gv x ≤ t)
      (Nat.lt_succ_self (C.k1N ρ gv t)) h
    exact not_le.1 this
  · exact htQ

/-- **The first word's label is unique.** -/
theorem k1N_unique {ρ : ℕ} {gv : ℕ → ℕ → ℕ → ℤ} {t : ℕ} (htQ : t < C.Q) {x : ℕ} (hx : x ≤ C.D)
    (h1 : C.FN ρ gv x ≤ t) (h2 : t < C.FRN ρ gv x) : x = C.k1N ρ gv t := by
  obtain ⟨hk, hk1, hk2⟩ := k1N_spec (ρ := ρ) (gv := gv) htQ
  have hm := FN_mono (C := C) ρ gv
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hxd : x < C.D := by omega
    unfold FRN at h2
    rw [ite_eq_left hxd] at h2
    have := hm (show x + 1 ≤ C.k1N ρ gv t by omega)
    omega
  · have hkd : C.k1N ρ gv t < C.D := by omega
    unfold FRN at hk2
    rw [ite_eq_left hkd] at hk2
    have := hm (show C.k1N ρ gv t + 1 ≤ x by omega)
    omega

variable (C)

/-- **The inputs of the record part**: the floors at most `Q`, the outputs at most `2^{b_R + 1}`,
and the word size for the angle and gate blocks. -/
structure CIn2 (pq pρ pκ pW pB o : ℕ) (G : ℕ → ℤ) (qr ρ κ A : ℕ) : Prop
    extends C.CIn pq pρ pκ pW pB o G qr ρ κ A where
  hS : C.FN ρ (fun h a q => G (C.gP o h a q)) C.D ≤ C.Q
  hgb : ∀ h < C.L, ∀ a < C.k, ∀ q < 2, (G (C.gP o h a q)).natAbs ≤ 2 ^ (C.bR + 1)
  hprec : 7 ≤ C.prec
  hbB : 1 ≤ C.bB
  hbF : 1 ≤ C.bF
  hWang : C.bR + 1 + (C.prec + 3) * (C.bB + 1) + 4 < C.W - 1
  hWgate : 3 * GtC.Ks C.qQ C.bF + (GtC.pF C.bF + 3) * (C.bF + 1) + 8 < C.W - 1

namespace CIn2

variable {C} {pq pρ pκ pW pB o : ℕ} {G : ℕ → ℤ} {qr ρ κ A : ℕ}
variable (S : C.CIn2 pq pρ pκ pW pB o G qr ρ κ A)
include S

/-- The output numerators of the block. -/
abbrev gW (_S : C.CIn2 pq pρ pκ pW pB o G qr ρ κ A) : ℕ → ℕ → ℕ → ℤ := fun h a q => G (C.gP o h a q)

/-! #### The masses, the prefix sums and the floors -/

theorem m_val {x : ℕ} (hx : x < C.D) : G (C.mP o x) = C.MN ρ S.gW x := by
  rw [S.toCIn.atM hx]
  unfold mE MN
  by_cases h : x < C.k
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [eval]
    rw [S.toCIn.eq_val (by comega)]
    split_ifs <;> ring
  · rw [ite_eq_right h, ite_eq_right h]
    simp only [eval]
    rw [S.toCIn.mid_val]
    split_ifs <;> ring

theorem p_val : ∀ x ≤ C.D, G (C.pP o x) = C.PN ρ S.gW x := by
  intro x
  induction x with
  | zero => intro _; rw [S.toCIn.atPs (by comega)]; simp [pE, PN, eval]
  | succ x ih =>
    intro hx
    rw [S.toCIn.atPs (by comega)]
    unfold pE
    rw [ite_eq_right (by omega)]
    simp only [eval, show x + 1 - 1 = x by omega]
    rw [ih (by omega), S.m_val (by omega)]
    unfold PN
    rw [Finset.sum_range_succ]

theorem f_val {x : ℕ} (hx : x ≤ C.D) : G (C.fP o x) = (C.FN ρ S.gW x : ℤ) := by
  rw [S.toCIn.atF (by omega)]
  have hP : G (C.pP o x) = (((C.PN ρ S.gW x).toNat : ℕ) : ℤ) := by
    rw [S.p_val x hx, Int.toNat_of_nonneg (PN_nonneg ρ S.gW x)]
  unfold fE shE FN
  split_ifs with h
  · simp only [eval, hP]
    have e : (C.PN ρ S.gW x).toNat * 2 ^ C.qQ / 2 ^ C.eM =
        (C.PN ρ S.gW x).toNat * 2 ^ (C.qQ - C.eM) := by
      rw [show 2 ^ C.qQ = 2 ^ (C.qQ - C.eM) * 2 ^ C.eM by
        rw [← pow_add]; congr 1; omega, ← Nat.mul_assoc,
        Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    rw [e]; push_cast; ring
  · simp only [eval, hP]
    rw [Prm.cast_div_pow]
    congr 1
    rw [show 2 ^ C.eM = 2 ^ C.qQ * 2 ^ (C.eM - C.qQ) by
      rw [← pow_add]; congr 1; omega, Nat.mul_comm (2 ^ C.qQ),
      Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]

theorem FN_le {x : ℕ} (hx : x ≤ C.D) : C.FN ρ S.gW x ≤ C.Q :=
  (FN_mono ρ S.gW hx).trans S.hS

theorem fR_val {x : ℕ} (hx : x ≤ C.D) : (C.fR o x).eval G = (C.FRN ρ S.gW x : ℤ) := by
  have _ := hx  -- not needed by this proof; kept in the statement
  unfold fR FRN
  split_ifs with h
  · simp only [eval]; rw [S.f_val (by omega)]
  · rfl

/-! #### The indicators -/

theorem tQ : C.tN qr < C.Q := S.toCIn.tN_lt

theorem e_val0 {x : ℕ} (hx : x ≤ C.D) :
    G (C.eP o x) = if C.FN ρ S.gW x ≤ C.tN qr ∧ C.tN qr < C.FRN ρ S.gW x then 1 else 0 := by
  have hQA := S.toCIn.QA
  have ht := S.tQ
  have hFx := S.FN_le hx
  have hrange : ∀ a b : ℕ, a ≤ C.Q → b ≤ C.Q → InRange C.W ((a : ℤ) - (b : ℤ)) := fun a b ha hb =>
    S.toCIn.inRq (CIn.absN (ha.trans hQA) (hb.trans hQA))
  rw [S.toCIn.atE (by omega)]
  unfold eE
  by_cases hxd : x < C.D
  · rw [ite_eq_left hxd]
    have hFx1 := S.FN_le (show x + 1 ≤ C.D by omega)
    have hFR : C.FRN ρ S.gW x = C.FN ρ S.gW (x + 1) := by unfold FRN; rw [ite_eq_left hxd]
    simp only [eval]
    rw [FqC.geZ_eq (x := (C.tN qr : ℤ) - C.FN ρ S.gW x)
        (by simp only [eval, S.toCIn.t_val, S.f_val hx]) (hrange _ _ ht.le hFx),
      FqC.geZ_eq (x := (C.FN ρ S.gW (x + 1) : ℤ) - ((C.tN qr + 1 : ℕ) : ℤ))
        (by simp only [eval, S.toCIn.t_val, S.f_val (show x + 1 ≤ C.D by omega)]
            rw [Nat.cast_succ]; ring)
        (hrange _ _ hFx1 (by omega)), hFR]
    by_cases c1 : C.FN ρ S.gW x ≤ C.tN qr
    · by_cases c2 : C.tN qr < C.FN ρ S.gW (x + 1)
      · rw [ite_eq_left (show (0 : ℤ) ≤ (C.tN qr : ℤ) - C.FN ρ S.gW x by omega),
          ite_eq_left (show (0 : ℤ) ≤ (C.FN ρ S.gW (x + 1) : ℤ) - ((C.tN qr + 1 : ℕ) : ℤ) by omega),
          ite_eq_left ⟨c1, c2⟩]; norm_num
      · rw [ite_eq_left (show (0 : ℤ) ≤ (C.tN qr : ℤ) - C.FN ρ S.gW x by omega),
          ite_eq_right (show ¬ (0 : ℤ) ≤ (C.FN ρ S.gW (x + 1) : ℤ) - ((C.tN qr + 1 : ℕ) : ℤ) by omega),
          ite_eq_right (show ¬ (C.FN ρ S.gW x ≤ C.tN qr ∧ C.tN qr < C.FN ρ S.gW (x + 1)) by tauto)]
        norm_num
    · rw [ite_eq_right (show ¬ (0 : ℤ) ≤ (C.tN qr : ℤ) - C.FN ρ S.gW x by omega), zero_mul,
        ite_eq_right (show ¬ (C.FN ρ S.gW x ≤ C.tN qr ∧ C.tN qr < C.FN ρ S.gW (x + 1)) by tauto)]
  · rw [ite_eq_right hxd]
    have hxD : x = C.D := by omega
    subst hxD
    have hFR : C.FRN ρ S.gW C.D = C.Q := by unfold FRN; rw [ite_eq_right (lt_irrefl _)]
    rw [FqC.geZ_eq (x := (C.tN qr : ℤ) - C.FN ρ S.gW C.D)
        (by simp only [eval, S.toCIn.t_val, S.f_val le_rfl]) (hrange _ _ ht.le hFx), hFR]
    by_cases c1 : C.FN ρ S.gW C.D ≤ C.tN qr
    · rw [ite_eq_left (show (0 : ℤ) ≤ (C.tN qr : ℤ) - C.FN ρ S.gW C.D by omega), ite_eq_left ⟨c1, ht⟩]
    · rw [ite_eq_right (show ¬ (0 : ℤ) ≤ (C.tN qr : ℤ) - C.FN ρ S.gW C.D by omega),
        ite_eq_right (show ¬ (C.FN ρ S.gW C.D ≤ C.tN qr ∧ C.tN qr < C.Q) by tauto)]

/-- **The indicators of the first word.** -/
theorem e_val {x : ℕ} (hx : x ≤ C.D) :
    G (C.eP o x) = if x = C.k1N ρ S.gW (C.tN qr) then 1 else 0 := by
  rw [S.e_val0 hx]
  obtain ⟨-, h1, h2⟩ := k1N_spec (C := C) (ρ := ρ) (gv := S.gW) S.tQ
  by_cases hc : C.FN ρ S.gW x ≤ C.tN qr ∧ C.tN qr < C.FRN ρ S.gW x
  · rw [ite_eq_left hc, ite_eq_left (k1N_unique S.tQ hx hc.1 hc.2)]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (by rw [h]; exact ⟨h1, h2⟩))]

/-- **The indicators of the second word.** -/
theorem e2_val {x : ℕ} (hx : x ≤ C.D) : G (C.e2P o x) = if x = C.x2N qr then 1 else 0 := by
  rw [S.toCIn.atE2 (by omega)]
  have hok := S.toCIn.ok2_val
  unfold e2E
  by_cases hxd : x < C.D
  · rw [ite_eq_left hxd]
    simp only [eval]
    have hNh : C.NN qr / 2 ≤ 2 ^ A := (Nat.div_le_self _ _).trans S.toCIn.NN_le
    have hxA : x ≤ 2 ^ A := by have := S.toCIn.DA; omega
    rw [FqC.eqW_eq (x := ((C.NN qr / 2 : ℕ) : ℤ)) (y := (x : ℤ))
      (by simp only [eval, S.toCIn.Nh_val]) rfl
      (S.toCIn.inRq (CIn.absN hNh hxA)) (S.toCIn.inRq (CIn.absN hxA hNh)), hok]
    unfold x2N
    split_ifs with c1 c2 c3 <;> first | rfl | omega
  · rw [ite_eq_right hxd]
    have hxD : x = C.D := by omega
    subst hxD
    simp only [eval, hok]
    unfold x2N
    split_ifs with c1 c2 <;> first | rfl | omega

/-! #### The selections -/

theorem shift_sum (xs : ℕ) (e g : ℕ → ℤ)
    (he : ∀ μ < C.L * C.k, e μ = if C.k + μ = xs then 1 else 0) :
    ∑ μ ∈ Finset.range (C.L * C.k), e μ * g μ =
      if C.k ≤ xs ∧ xs < C.D then g (xs - C.k) else 0 := by
  have hD : C.D = C.k + C.L * C.k := by simp only [CPar.D]; ring
  by_cases hk : C.k ≤ xs
  · rw [TmC.TPar.sel_sum' (k := xs - C.k) e g (fun μ hμ => by
      rw [he μ hμ]
      by_cases h : μ = xs - C.k
      · rw [ite_eq_left (by omega), ite_eq_left h]
      · rw [ite_eq_right (by omega), ite_eq_right h])]
    by_cases h2 : xs - C.k < C.L * C.k
    · rw [ite_eq_left h2, ite_eq_left ⟨hk, by omega⟩]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]
  · rw [ite_eq_right (by tauto)]
    exact Finset.sum_eq_zero fun μ hμ => by rw [he μ (Finset.mem_range.1 hμ), ite_eq_right (by omega)]; ring

theorem shift_sum1 (xs : ℕ) (e : ℕ → ℤ)
    (he : ∀ μ < C.L * C.k, e μ = if C.k + μ = xs then 1 else 0) :
    ∑ μ ∈ Finset.range (C.L * C.k), e μ = if C.k ≤ xs ∧ xs < C.D then 1 else 0 := by
  have := S.shift_sum xs e (fun _ => 1) he
  simpa using this

theorem wS_vals {pe : ℕ → ℕ} {b xs : ℕ} (hxs : xs ≤ C.D)
    (he : ∀ x ≤ C.D, G (pe x) = if x = xs then 1 else 0) :
    (C.wS pe o b 0).eval G = (C.FN ρ S.gW xs : ℤ) ∧
    (C.wS pe o b 1).eval G = (C.FRN ρ S.gW xs : ℤ) ∧
    (C.wS pe o b 3).eval G = C.gx S.gW xs 0 ∧
    (C.wS pe o b 4).eval G = - C.gx S.gW xs 1 ∧
    (C.wS pe o b 5).eval G = (C.flN ρ xs : ℤ) := by
  have he' : ∀ μ < C.L * C.k, G (pe (C.k + μ)) = if C.k + μ = xs then 1 else 0 := fun μ hμ =>
    he _ (by simp only [CPar.D]; nlinarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold wS
    rw [ite_eq_left rfl, eval_sumE, List.map_map, SelC.listSum_range]
    simp only [Function.comp, eval]
    calc _ = ∑ x ∈ Finset.range (C.D + 1), G (pe x) * (C.FN ρ S.gW x : ℤ) :=
          Finset.sum_congr rfl fun x hx => by
            rw [S.f_val (by have := Finset.mem_range.1 hx; omega)]
      _ = _ := TmC.TPar.sel_sum (Nat.lt_succ_of_le hxs) (fun x => G (pe x))
          (fun x => (C.FN ρ S.gW x : ℤ)) (fun x hx => he x (by omega))
  · unfold wS
    rw [ite_eq_right (by norm_num), ite_eq_left rfl, eval_sumE, List.map_map, SelC.listSum_range]
    simp only [Function.comp, eval]
    calc _ = ∑ x ∈ Finset.range (C.D + 1), G (pe x) * (C.FRN ρ S.gW x : ℤ) :=
          Finset.sum_congr rfl fun x hx => by
            rw [S.fR_val (by have := Finset.mem_range.1 hx; omega)]
      _ = _ := TmC.TPar.sel_sum (Nat.lt_succ_of_le hxs) (fun x => G (pe x))
          (fun x => (C.FRN ρ S.gW x : ℤ)) (fun x hx => he x (by omega))
  · unfold wS
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl, eval_sumE,
      List.map_map, SelC.listSum_range]
    simp only [Function.comp, eval]
    rw [S.shift_sum xs (fun μ => G (pe (C.k + μ)))
      (fun μ => G (C.gP o (μ / C.k) (μ % C.k) 0)) he']
    unfold gx; rfl
  · unfold wS
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_left rfl]
    simp only [eval]
    rw [eval_sumE, List.map_map, SelC.listSum_range]
    simp only [Function.comp, eval]
    rw [S.shift_sum xs (fun μ => G (pe (C.k + μ)))
      (fun μ => G (C.gP o (μ / C.k) (μ % C.k) 1)) he']
    unfold gx; ring
  · unfold wS
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num)]
    simp only [eval]
    rw [eval_sumE, List.map_map, SelC.listSum_range]
    simp only [Function.comp, eval]
    rw [S.shift_sum1 xs (fun μ => G (pe (C.k + μ))) he', S.toCIn.mid_val]
    unfold flN
    split_ifs <;> first | rfl | omega

theorem s_word1 {j : ℕ} (hj1 : 1 ≤ j) (hj : j < 7) : G (C.sP o j) = (C.wS (C.eP o) o 1 (j - 1)).eval G := by
  rw [S.toCIn.atS (by omega), sE, ite_eq_right (by omega), ite_eq_left hj]

theorem s_word2 {j : ℕ} (hj1 : 7 ≤ j) (hj : j < 13) : G (C.sP o j) = (C.wS (C.e2P o) o 7 (j - 7)).eval G := by
  rw [S.toCIn.atS hj, sE, ite_eq_right (by omega), ite_eq_right (by omega)]

abbrev k1 : ℕ := C.k1N ρ S.gW (C.tN qr)

theorem code1_val : G (C.sP o 0) = (C.codeN S.k1 : ℤ) := by
  rw [S.toCIn.atS (by norm_num), sE, ite_eq_left rfl, eval_sumE, List.map_map, SelC.listSum_range]
  simp only [Function.comp, eval]
  exact TmC.TPar.sel_sum (Nat.lt_succ_of_le (k1N_le ρ S.gW _)) (fun x => G (C.eP o x))
    (fun x => (C.codeN x : ℤ)) (fun x hx => S.e_val (by omega))

theorem left1_val : G (C.sP o 1) = (C.FN ρ S.gW S.k1 : ℤ) := by
  rw [S.s_word1 (by norm_num) (by norm_num)]
  exact (S.wS_vals (pe := C.eP o) (b := 1) (k1N_le ρ S.gW (C.tN qr)) fun x hx => S.e_val hx).1

theorem right1_val : G (C.sP o 2) = (C.FRN ρ S.gW S.k1 : ℤ) := by
  rw [S.s_word1 (by norm_num) (by norm_num)]
  exact (S.wS_vals (pe := C.eP o) (b := 1) (k1N_le ρ S.gW (C.tN qr)) fun x hx => S.e_val hx).2.1

theorem len1_val : G (C.sP o 3) = ((C.FRN ρ S.gW S.k1 - C.FN ρ S.gW S.k1 : ℕ) : ℤ) := by
  rw [S.s_word1 (by norm_num) (by norm_num)]
  unfold wS
  rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]
  simp only [eval]
  rw [show C.sP o (1 + 1) = C.sP o 2 from rfl, S.right1_val, S.left1_val,
    Nat.cast_sub (FN_le_FRN S.hS (k1N_le ρ S.gW _))]

theorem X1_val : G (C.sP o 4) = C.gx S.gW S.k1 0 := by
  rw [S.s_word1 (by norm_num) (by norm_num)]
  exact (S.wS_vals (pe := C.eP o) (b := 1) (k1N_le ρ S.gW (C.tN qr)) fun x hx => S.e_val hx).2.2.1

theorem Y1_val : G (C.sP o 5) = - C.gx S.gW S.k1 1 := by
  rw [S.s_word1 (by norm_num) (by norm_num)]
  exact (S.wS_vals (pe := C.eP o) (b := 1) (k1N_le ρ S.gW (C.tN qr)) fun x hx => S.e_val hx).2.2.2.1

theorem fl1_val : G (C.sP o 6) = (C.flN ρ S.k1 : ℤ) := by
  rw [S.s_word1 (by norm_num) (by norm_num)]
  exact (S.wS_vals (pe := C.eP o) (b := 1) (k1N_le ρ S.gW (C.tN qr)) fun x hx => S.e_val hx).2.2.2.2

/-- The label of the second word. -/
abbrev k2 (_S : C.CIn2 pq pρ pκ pW pB o G qr ρ κ A) : ℕ := C.x2N qr

theorem left2_val : G (C.sP o 7) = (C.FN ρ S.gW S.k2 : ℤ) := by
  rw [S.s_word2 (by norm_num) (by norm_num)]
  exact (S.wS_vals (pe := C.e2P o) (b := 7) (x2N_le qr) fun x hx => S.e2_val hx).1

theorem right2_val : G (C.sP o 8) = (C.FRN ρ S.gW S.k2 : ℤ) := by
  rw [S.s_word2 (by norm_num) (by norm_num)]
  exact (S.wS_vals (pe := C.e2P o) (b := 7) (x2N_le qr) fun x hx => S.e2_val hx).2.1

theorem len2_val : G (C.sP o 9) = ((C.FRN ρ S.gW S.k2 - C.FN ρ S.gW S.k2 : ℕ) : ℤ) := by
  rw [S.s_word2 (by norm_num) (by norm_num)]
  unfold wS
  rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]
  simp only [eval]
  rw [show C.sP o (7 + 1) = C.sP o 8 from rfl, S.right2_val, S.left2_val,
    Nat.cast_sub (FN_le_FRN S.hS (x2N_le qr))]

theorem X2_val : G (C.sP o 10) = C.gx S.gW S.k2 0 := by
  rw [S.s_word2 (by norm_num) (by norm_num)]
  exact (S.wS_vals (pe := C.e2P o) (b := 7) (x2N_le qr) fun x hx => S.e2_val hx).2.2.1

theorem Y2_val : G (C.sP o 11) = - C.gx S.gW S.k2 1 := by
  rw [S.s_word2 (by norm_num) (by norm_num)]
  exact (S.wS_vals (pe := C.e2P o) (b := 7) (x2N_le qr) fun x hx => S.e2_val hx).2.2.2.1

theorem fl2_val : G (C.sP o 12) = (C.flN ρ S.k2 : ℤ) := by
  rw [S.s_word2 (by norm_num) (by norm_num)]
  exact (S.wS_vals (pe := C.e2P o) (b := 7) (x2N_le qr) fun x hx => S.e2_val hx).2.2.2.2

/-! #### The fixed points of the blocks -/

theorem fixA1 : IsFix (AngC.Ang C.W C.prec C.bB (C.sP o 4) (C.sP o 5) (C.oA1 o)) G (C.oA1 o) := by
  have := S.fix.left.left.left.left.left.right
  rw [List.length_ofFn] at this
  exact IsFix.congr_t this rfl

theorem fixA2 : IsFix (AngC.Ang C.W C.prec C.bB (C.sP o 10) (C.sP o 11) (C.oA2 o)) G (C.oA2 o) := by
  have := S.fix.left.left.left.left.right
  simp only [List.length_append, List.length_ofFn, AngC.Ang_length] at this
  exact IsFix.congr_t this (by comega)

theorem fixR : IsFix (List.ofFn fun u : Fin 2 => C.rE o u) G (C.oR o) := by
  have := S.fix.left.left.left.right
  simp only [List.length_append, List.length_ofFn, AngC.Ang_length] at this
  exact IsFix.congr_t this (by comega)

theorem fixG1 : IsFix (GtC.Gate C.W C.qQ C.bF (C.sP o 3) (C.oG1 o)) G (C.oG1 o) := by
  have := S.fix.left.left.right
  simp only [List.length_append, List.length_ofFn, AngC.Ang_length] at this
  exact IsFix.congr_t this (by comega)

theorem fixG2 : IsFix (GtC.Gate C.W C.qQ C.bF (C.sP o 9) (C.oG2 o)) G (C.oG2 o) := by
  have := S.fix.left.right
  simp only [List.length_append, List.length_ofFn, AngC.Ang_length, GtC.Gate_length] at this
  exact IsFix.congr_t this (by comega)

theorem fixT : IsFix (List.ofFn fun u : Fin 2 => C.tE o u) G (C.oT o) := by
  have := S.fix.right
  simp only [List.length_append, List.length_ofFn, AngC.Ang_length, GtC.Gate_length] at this
  exact IsFix.congr_t this (by comega)

/-! #### The phase residues and the record indices -/

theorem gx_bd (x : ℕ) {q : ℕ} (hq : q < 2) : (C.gx S.gW x q).natAbs ≤ 2 ^ (C.bR + 1) := by
  unfold gx
  split_ifs with h
  · have hk := S.hk
    have hD : x - C.k < C.L * C.k := by
      have : C.D = C.k + C.L * C.k := by simp only [CPar.D]; ring
      omega
    exact S.hgb _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hD)) _ (Nat.mod_lt _ hk) q hq
  · simp

theorem angIn1 : AngC.AIn C.W C.prec C.bB (C.sP o 4) (C.sP o 5) (C.oA1 o) G
    (zOfB C.bR G (C.sP o 4) (C.sP o 5)) C.bR (C.bR + 1) := by
  refine ⟨S.fixA1, ?_, ?_, ?_, ?_, S.hprec, S.hbB, S.hWang⟩
  · show _ = (((G (C.sP o 4) : ℤ) : ℚ) / 2 ^ C.bR) * 2 ^ C.bR
    field_simp
  · show _ = (((G (C.sP o 5) : ℤ) : ℚ) / 2 ^ C.bR) * 2 ^ C.bR
    field_simp
  · rw [S.X1_val]; exact S.gx_bd _ (by norm_num)
  · rw [S.Y1_val, Int.natAbs_neg]; exact S.gx_bd _ (by norm_num)

theorem angIn2 : AngC.AIn C.W C.prec C.bB (C.sP o 10) (C.sP o 11) (C.oA2 o) G
    (zOfB C.bR G (C.sP o 10) (C.sP o 11)) C.bR (C.bR + 1) := by
  refine ⟨S.fixA2, ?_, ?_, ?_, ?_, S.hprec, S.hbB, S.hWang⟩
  · show _ = (((G (C.sP o 10) : ℤ) : ℚ) / 2 ^ C.bR) * 2 ^ C.bR
    field_simp
  · show _ = (((G (C.sP o 11) : ℤ) : ℚ) / 2 ^ C.bR) * 2 ^ C.bR
    field_simp
  · rw [S.X2_val]; exact S.gx_bd _ (by norm_num)
  · rw [S.Y2_val, Int.natAbs_neg]; exact S.gx_bd _ (by norm_num)

/-- The phase residue of the first word's label. -/
abbrev ph1 : ℕ := C.flN ρ S.k1 * angleIdx C.prec C.bB (zOfB C.bR G (C.sP o 4) (C.sP o 5))

/-- The phase residue of the second word's label. -/
abbrev ph2 : ℕ := C.flN ρ S.k2 * angleIdx C.prec C.bB (zOfB C.bR G (C.sP o 10) (C.sP o 11))

theorem rec1_val : G (C.oR o) =
    (TermS.recIdx C.Q (2 ^ C.bB) (C.FN ρ S.gW S.k1) (C.FRN ρ S.gW S.k1 - C.FN ρ S.gW S.k1)
      S.ph1 : ℤ) := by
  have := S.fixR.ofFn ⟨0, by norm_num⟩
  simp only [Nat.add_zero] at this
  rw [this, rE, ite_eq_left rfl]
  unfold recE TermS.recIdx
  simp only [eval]
  rw [S.fl1_val, show C.pIdx (C.oA1 o) = C.oA1 o + 7 + 3 * AngC.nS C.bB from rfl, S.angIn1.idx,
    S.len1_val, S.left1_val]
  push_cast; ring

theorem rec2_val : G (C.oR o + 1) =
    (TermS.recIdx C.Q (2 ^ C.bB) (C.FN ρ S.gW S.k2) (C.FRN ρ S.gW S.k2 - C.FN ρ S.gW S.k2)
      S.ph2 : ℤ) := by
  have := S.fixR.ofFn ⟨1, by norm_num⟩
  simp only at this
  rw [this, rE, ite_eq_right (by norm_num)]
  unfold recE TermS.recIdx
  simp only [eval]
  rw [S.fl2_val, show C.pIdx (C.oA2 o) = C.oA2 o + 7 + 3 * AngC.nS C.bB from rfl, S.angIn2.idx,
    S.len2_val, S.left2_val]
  push_cast; ring

/-! #### The gate fields and the parities -/

theorem gIn1 : GtC.GIn C.W C.qQ C.bF (C.sP o 3) (C.oG1 o) G
    (C.FRN ρ S.gW S.k1 - C.FN ρ S.gW S.k1) :=
  ⟨S.fixG1, S.len1_val, (Nat.sub_le _ _).trans (FRN_le S.hS), S.hbF, S.hWgate⟩

theorem gIn2 : GtC.GIn C.W C.qQ C.bF (C.sP o 9) (C.oG2 o) G
    (C.FRN ρ S.gW S.k2 - C.FN ρ S.gW S.k2) :=
  ⟨S.fixG2, S.len2_val, (Nat.sub_le _ _).trans (FRN_le S.hS), S.hbF, S.hWgate⟩

omit S in
theorem bitDot_val {pv p K v : ℕ} (hv : G pv = (v : ℤ)) :
    (TmC.TPar.bitDot pv p K).eval G = TmC.TPar.bsum G v p K := by
  unfold TmC.TPar.bitDot TmC.TPar.bsum
  rw [eval_sumE, List.map_map, SelC.listSum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp, TmC.TPar.bitE, eval, hv]
  rw [Prm.cast_div_pow, Prm.cast_div_pow, pow_succ, ← Nat.div_div_eq_div_mul,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Prm.sub_mul_div]

/-- **The parity of the first column word with the mask.** -/
theorem P1_val : G (C.oT o) =
    TmC.TPar.bsum G (C.codeN S.k1) 0 C.K₁ +
      TmC.TPar.bsum G (TermS.recIdx C.Q (2 ^ C.bB) (C.FN ρ S.gW S.k1)
        (C.FRN ρ S.gW S.k1 - C.FN ρ S.gW S.k1) S.ph1) C.K₁ C.K₂ +
      TmC.TPar.bsum G (flagH (C.FRN ρ S.gW S.k1 - C.FN ρ S.gW S.k1)) (C.K₁ + C.K₂) C.Kh +
      TmC.TPar.bsum G (flagRes C.bF (C.FRN ρ S.gW S.k1 - C.FN ρ S.gW S.k1))
        (C.K₁ + C.K₂ + C.Kh) C.bF := by
  have := S.fixT.ofFn ⟨0, by norm_num⟩
  simp only [Nat.add_zero] at this
  rw [this, tE, ite_eq_left rfl]
  simp only [eval]
  rw [bitDot_val S.code1_val, bitDot_val S.rec1_val, bitDot_val S.gIn1.h_val,
    bitDot_val S.gIn1.fr_val]

/-- **The parity of the second column word with the mask.** -/
theorem P2_val : G (C.oT o + 1) =
    TmC.TPar.bsum G (TermS.recIdx C.Q (2 ^ C.bB) (C.FN ρ S.gW S.k2)
        (C.FRN ρ S.gW S.k2 - C.FN ρ S.gW S.k2) S.ph2) C.K₁ C.K₂ +
      TmC.TPar.bsum G (flagH (C.FRN ρ S.gW S.k2 - C.FN ρ S.gW S.k2)) (C.K₁ + C.K₂) C.Kh +
      TmC.TPar.bsum G (flagRes C.bF (C.FRN ρ S.gW S.k2 - C.FN ρ S.gW S.k2))
        (C.K₁ + C.K₂ + C.Kh) C.bF := by
  have := S.fixT.ofFn ⟨1, by norm_num⟩
  simp only at this
  rw [this, tE, ite_eq_right (by norm_num)]
  simp only [eval]
  rw [bitDot_val S.rec2_val, bitDot_val S.gIn2.h_val, bitDot_val S.gIn2.fr_val]

end CIn2

end CPar

end ClC

end LinearQuerySynthesis
