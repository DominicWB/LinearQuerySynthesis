/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.RowCirc

/-!
# The size and the ranges of the row-word block

* `letsSize_Row`: the block has size at most
  `n_pre (11L + 3X + s + 30) + 2 (gate block) + 2 (7 (K₁ + K₂ + K_h + b_F) + 7)`.
* **`Row_allIn`**: when the floors are those of valid row records (a label whose interval holds the
  offset, floors at most `Q`, monotone at the decoded label) and the record indices fit, every word
  of the block is in range for `24 t_D < W - 1`.
-/

namespace LinearQuerySynthesis

namespace RwC

open SLC SLC.WExp Exec FbC

namespace RPar

variable (R : RPar)

/-! ### Size -/

theorem size_aE (pq pm pu pok o u : ℕ) : (R.aE pq pm pu pok o u).size ≤ R.s + 20 := by
  match u with
  | 0 => simp [aE, divE, size]
  | 1 => simp [aE, size]
  | 2 => simp [aE, divE, size]
  | 3 => simp [aE, divE, size]
  | 4 => simp [aE, size]
  | 5 => simp [aE, divE, size]
  | 6 => simp [aE, size]
  | 7 => simp [aE, size]
  | 8 => simp [aE, size]
  | 9 => simp [aE, size]
  | 10 => simp [aE, size]
  | 11 =>
    have := FqC.size_sumE_range (n := R.s) (c := 0) (f := fun i => var (pu + i))
      (fun i _ => by simp [size])
    simp only [aE]; omega
  | 12 => simp [aE, size]
  | 13 => simp [aE, size, geZ, Prm.eqW]
  | 14 => simp [aE, size, geZ]
  | j + 15 => simp [aE, size, Prm.eqW, geZ]

theorem size_aE' (pq pm pu pok o u : ℕ) (h : u ≠ 11) : (R.aE pq pm pu pok o u).size ≤ 20 := by
  match u, h with
  | 0, _ => simp [aE, divE, size]
  | 1, _ => simp [aE, size]
  | 2, _ => simp [aE, divE, size]
  | 3, _ => simp [aE, divE, size]
  | 4, _ => simp [aE, size]
  | 5, _ => simp [aE, divE, size]
  | 6, _ => simp [aE, size]
  | 7, _ => simp [aE, size]
  | 8, _ => simp [aE, size]
  | 9, _ => simp [aE, size]
  | 10, _ => simp [aE, size]
  | 12, _ => simp [aE, size]
  | 13, _ => simp [aE, size, geZ, Prm.eqW]
  | 14, _ => simp [aE, size, geZ]
  | j + 15, _ => simp [aE, size, Prm.eqW, geZ]

theorem size_selE (pu o x : ℕ) : (R.selE pu o x).size ≤ 5 := by
  unfold selE; split_ifs <;> simp [size, geZ]

theorem size_FgE (o x : ℕ) : (R.FgE o x).size ≤ 11 * R.L + 1 := by
  unfold FgE
  have := FqC.size_sumE_range (n := R.L) (c := 10)
    (f := fun j => mul (var (o + 15 + j)) (divE (mul (cst (R.Q : ℤ)) (var (R.pCc o x))) (j + 1) 0 R.tD))
    (fun i _ => by simp [size, divE])
  omega

theorem size_FbE (o x : ℕ) : (R.FbE o x).size ≤ 9 := by simp [FbE, size, geZ]

theorem size_bE (pu o v : ℕ) : (R.bE pu o v).size ≤ 11 * R.L + 15 := by
  unfold bE
  have h1 := R.size_selE pu o (v / 2 - 1)
  have h2 := R.size_FgE o (v / 2)
  have h3 := R.size_FbE o (v / 2)
  split_ifs <;> simp only [size] <;> omega

theorem size_cE (o v : ℕ) : (R.cE o v).size ≤ 11 := by
  unfold cE; split_ifs <;> simp [size, geZ, Prm.eqW]

theorem size_dE (o j : ℕ) : (R.dE o j).size ≤ 3 * R.X + 5 := by
  have s1 : ∀ (f : ℕ → ℕ) (g : ℕ → WExp), (∀ x, (g x).size ≤ 1) →
      (sumE ((List.range R.X).map fun x => mul (var (f x)) (g x))).size ≤ 3 * R.X + 1 := by
    intro f g hg
    have := FqC.size_sumE_range (n := R.X) (c := 2) (f := fun x => mul (var (f x)) (g x))
      (fun i _ => by have := hg i; simp only [size]; omega)
    omega
  unfold dE
  split_ifs
  · exact (s1 _ _ fun x => by simp [size]).trans (by omega)
  · exact (s1 _ _ fun x => by simp [size]).trans (by omega)
  · exact (s1 _ _ fun x => by simp [size]).trans (by omega)
  · simp [size]
  · exact (s1 _ _ fun x => by simp [size]).trans (by omega)
  · exact (s1 _ _ fun x => by simp [size]).trans (by omega)
  · simp [size]
  · simp [size]
  · simp [size]

theorem size_preE (pq pm pu pok o u : ℕ) :
    (R.preE pq pm pu pok o u).size ≤ 11 * R.L + 3 * R.X + R.s + 30 := by
  unfold preE
  have := R.size_aE pq pm pu pok o u
  have := R.size_bE pu o (u - R.oB)
  have := R.size_cE o (u - R.oC)
  have := R.size_dE o (u - R.oD)
  split_ifs <;> omega

theorem size_parE (o u : ℕ) : (R.parE o u).size ≤ 7 * (R.K₁ + R.K₂ + R.Kh + R.bF) + 7 := by
  have b1 := TmC.TPar.size_bitDot (o + R.oD) 0 R.K₁
  have b2 := TmC.TPar.size_bitDot (o + R.oD + 7) R.K₁ R.K₂
  have b2' := TmC.TPar.size_bitDot (o + R.oD + 8) R.K₁ R.K₂
  have b3 := TmC.TPar.size_bitDot (GtC.pH R.qQ (R.oG1 o)) (R.K₁ + R.K₂) R.Kh
  have b3' := TmC.TPar.size_bitDot (GtC.pH R.qQ (R.oG2 o)) (R.K₁ + R.K₂) R.Kh
  have b4 := TmC.TPar.size_bitDot (GtC.pR R.qQ R.bF (R.oG1 o)) (R.K₁ + R.K₂ + R.Kh) R.bF
  have b4' := TmC.TPar.size_bitDot (GtC.pR R.qQ R.bF (R.oG2 o)) (R.K₁ + R.K₂ + R.Kh) R.bF
  unfold parE; split_ifs <;> simp only [size] <;> omega

/-- **The size of the row-word block.** -/
theorem letsSize_Row (pq pm pu pok o : ℕ) :
    letsSize (R.Row pq pm pu pok o) ≤ R.nPre * (11 * R.L + 3 * R.X + R.s + 30) +
      2 * ((R.qQ + 7) * (3 * R.qQ + 7) + 15 * (R.qQ + 2 * R.bF + 12) +
        (3 * R.bF + 8) * (3 * R.bF + 20) + 2) + 2 * (7 * (R.K₁ + R.K₂ + R.Kh + R.bF) + 7) := by
  unfold Row
  rw [letsSize_append, letsSize_append, letsSize_append]
  have h1 := letsSize_ofFn_le (f := fun u : Fin R.nPre => R.preE pq pm pu pok o u)
    fun u => R.size_preE pq pm pu pok o u
  have h2 := GtC.letsSize_Gate R.W R.qQ R.bF (o + R.oD + 3) (R.oG1 o)
  have h3 := GtC.letsSize_Gate R.W R.qQ R.bF (o + R.oD + 6) (R.oG2 o)
  have h4 := letsSize_ofFn_le (f := fun u : Fin 2 => R.parE o u) fun u => R.size_parE o u
  omega

/-! ### The words are small -/

/-- The conditions of valid row records at the floors of the block. -/
structure Valid (q m₀ Aq : ℕ) (uN : ℕ → ℕ) (okN x₁ : ℕ) : Prop where
  hx₁ : x₁ < R.X
  hsel : ∀ x < R.X, (FN R q m₀ okN uN x ≤ offN R q ∧ offN R q < FN R q m₀ okN uN (x + 1)) ↔ x = x₁
  hFQ : ∀ x ≤ R.X, FN R q m₀ okN uN x ≤ R.Q
  hm2 : FN R q m₀ okN uN (x2N R q) ≤ FN R q m₀ okN uN (x2N R q + 1)
  hBQ : R.B * ((R.Q + 1) * (R.Q + 1)) ≤ 2 ^ Aq

namespace RIn

variable {R} {pq pm pu pok o : ℕ} {G : ℕ → ℤ} {q m₀ Aq : ℕ} {uN : ℕ → ℕ} {okN : ℕ}
variable (S : R.RIn pq pm pu pok o G q m₀ Aq uN okN)
include S

theorem nat_bd {y : ℕ} (h : y ≤ 2 ^ Aq) : ((y : ℤ)).natAbs ≤ 2 ^ Aq := by
  rw [Int.natAbs_natCast]; exact h

theorem le_q {y : ℕ} (h : y ≤ q) : ((y : ℤ)).natAbs ≤ 2 ^ Aq := S.nat_bd (h.trans S.hqA.le)

theorem X_le : R.X ≤ 2 ^ Aq := by
  have := S.hX; have := S.QX; omega

theorem Q_le : R.Q ≤ 2 ^ Aq := by
  have := S.hX
  have : R.Q ≤ R.Q * (R.X + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem s_le : R.s ≤ 2 ^ Aq := by have := S.hX; omega

theorem zo_bd {y : ℤ} (h : y = 0 ∨ y = 1) : y.natAbs ≤ 2 ^ Aq := by
  rcases h with rfl | rfl <;> simp [Nat.one_le_two_pow]

/-- **Every word before the gate blocks is at most `2^{A_q}`** for valid records. -/
theorem pre_bd {x₁ : ℕ} (V : R.Valid q m₀ Aq uN okN x₁) {u : ℕ} (hu : u < R.nPre) :
    (G (o + u)).natAbs ≤ 2 ^ Aq := by
  have hX := S.X_le
  have hQ := S.Q_le
  by_cases hA : u < R.nA
  · match u, hA with
    | 0, _ => rw [S.qB_val]; exact S.le_q (Nat.div_le_self _ _)
    | 1, _ => rw [S.rB_val]; exact S.le_q (Nat.mod_le _ _)
    | 2, _ => rw [S.q2_val]; exact S.le_q ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _))
    | 3, _ => rw [S.q3_val]; exact S.le_q ((Nat.div_le_self _ _).trans
        ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)))
    | 4, _ => rw [S.ma_val]; exact S.le_q ((Nat.mod_le _ _).trans
        ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)))
    | 5, _ => rw [S.m_val]; exact S.le_q ((Nat.div_le_self _ _).trans ((Nat.mod_le _ _).trans
        ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _))))
    | 6, _ => rw [S.a_val]; exact S.le_q ((Nat.mod_le _ _).trans ((Nat.mod_le _ _).trans
        ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _))))
    | 7, _ => rw [S.s1_val]; exact S.le_q ((Nat.div_le_self _ _).trans (Nat.mod_le _ _))
    | 8, _ => rw [S.s2_val]; exact S.le_q ((Nat.div_le_self _ _).trans
        ((Nat.div_le_self _ _).trans (Nat.mod_le _ _)))
    | 9, _ => rw [S.off_val]; exact S.le_q ((Nat.mod_le _ _).trans
        ((Nat.div_le_self _ _).trans (Nat.mod_le _ _)))
    | 10, _ => rw [S.N_val]; exact S.le_q ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans
        ((Nat.div_le_self _ _).trans (Nat.mod_le _ _))))
    | 11, _ => rw [S.c_val]; exact S.nat_bd ((cN_le (R := R) S.huN).trans S.s_le)
    | 12, _ =>
      rw [S.mc_val]
      have h1 : mN R q < 2 ^ Aq := S.m_bd
      have h2 : cN R uN ≤ 2 ^ Aq := (cN_le (R := R) S.huN).trans S.s_le
      have : |((mN R q : ℕ) : ℤ) - (cN R uN : ℤ)| ≤ 2 ^ Aq := by
        rw [abs_le]
        have : ((mN R q : ℕ) : ℤ) < 2 ^ Aq := by exact_mod_cast h1
        have : ((cN R uN : ℕ) : ℤ) ≤ 2 ^ Aq := by exact_mod_cast h2
        have h0 : (0 : ℤ) ≤ ((mN R q : ℕ) : ℤ) := Nat.cast_nonneg _
        have h0' : (0 : ℤ) ≤ ((cN R uN : ℕ) : ℤ) := Nat.cast_nonneg _
        constructor <;> linarith
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    | 13, _ => rw [S.gd_val]; exact S.zo_bd (by rcases S.gd01 with h | h <;> rw [h] <;> simp)
    | 14, _ => rw [S.x2_val]; exact S.nat_bd (S.x2_lt.le.trans hX)
    | j + 15, hj =>
      rw [show o + (j + 15) = o + 15 + j by omega, S.ind_val (by simp only [RPar.nA] at hj; omega)]
      exact S.zo_bd (by split_ifs <;> simp)
  by_cases hB : u < R.oC
  · have hv : u - R.oB < 2 * (R.X + 1) := by romega
    have e := Nat.div_add_mod (u - R.oB) 2
    rcases Nat.mod_two_eq_zero_or_one (u - R.oB) with h | h
    · have hp : o + u = R.pCc o ((u - R.oB) / 2) := by romega
      rw [hp, S.C_val _ (by romega)]
      exact S.nat_bd ((CN_le (R := R) S.huN q _).trans (by romega))
    · have hp : o + u = R.pFl o ((u - R.oB) / 2) := by romega
      rw [hp, S.F_val (by romega)]
      exact S.nat_bd ((V.hFQ _ (by romega)).trans hQ)
  by_cases hC : u < R.oD
  · have e := Nat.div_add_mod (u - R.oC) 2
    rcases Nat.mod_two_eq_zero_or_one (u - R.oC) with h | h
    · have hp : o + u = R.pEs o ((u - R.oC) / 2) := by romega
      rw [hp, S.e_val (by romega)]
      exact S.zo_bd (by split_ifs <;> simp)
    · have hp : o + u = R.pDs o ((u - R.oC) / 2) := by romega
      rw [hp, S.d_val (by romega)]
      exact S.zo_bd (by split_ifs <;> simp)
  obtain ⟨a1, a2, a3⟩ := S.agg1 V.hx₁ V.hsel
  obtain ⟨b1, b2⟩ := S.agg2
  have hle1 : FN R q m₀ okN uN x₁ ≤ FN R q m₀ okN uN (x₁ + 1) := by
    have := (V.hsel x₁ V.hx₁).2 rfl; omega
  have f1 := V.hFQ x₁ (by have := V.hx₁; omega)
  have f2 := V.hFQ (x₁ + 1) (by have := V.hx₁; omega)
  have f3 := V.hFQ (x2N R q) S.x2_lt.le
  have f4 := V.hFQ (x2N R q + 1) S.x2_lt
  have hm2 := V.hm2
  have hBQ := V.hBQ
  have hlen1 : G (o + R.oD + 3) = ((FN R q m₀ okN uN (x₁ + 1) - FN R q m₀ okN uN x₁ : ℕ) : ℤ) := by
    rw [S.len1_val, a2, a3]; push_cast [hle1]; ring
  have hlen2 : G (o + R.oD + 6) =
      ((FN R q m₀ okN uN (x2N R q + 1) - FN R q m₀ okN uN (x2N R q) : ℕ) : ℤ) := by
    rw [S.len2_val, b1, b2]; push_cast [hm2]; ring
  have hrec : ∀ {l d : ℕ}, l ≤ R.Q → d ≤ R.Q → R.B * (d + (R.Q + 1) * l) ≤ 2 ^ Aq := by
    intro l d hl hd
    have : d + (R.Q + 1) * l ≤ (R.Q + 1) * (R.Q + 1) := by nlinarith
    exact (Nat.mul_le_mul_left _ this).trans hBQ
  have hj : u - R.oD < 9 := by romega
  have hp : o + u = o + R.oD + (u - R.oD) := by romega
  rw [hp]
  match u - R.oD, hj with
  | 0, _ => rw [a1]; exact S.nat_bd (V.hx₁.le.trans hX)
  | 1, _ => rw [a2]; exact S.nat_bd (f1.trans hQ)
  | 2, _ => rw [a3]; exact S.nat_bd (f2.trans hQ)
  | 3, _ => rw [hlen1]; exact S.nat_bd ((Nat.sub_le _ _).trans (f2.trans hQ))
  | 4, _ => rw [b1]; exact S.nat_bd (f3.trans hQ)
  | 5, _ => rw [b2]; exact S.nat_bd (f4.trans hQ)
  | 6, _ => rw [hlen2]; exact S.nat_bd ((Nat.sub_le _ _).trans (f4.trans hQ))
  | 7, _ =>
    rw [S.rec1_val, hlen1, a2]
    have := hrec (d := FN R q m₀ okN uN (x₁ + 1) - FN R q m₀ okN uN x₁) f1 ((Nat.sub_le _ _).trans f2)
    exact_mod_cast S.nat_bd (y := R.B * ((FN R q m₀ okN uN (x₁ + 1) - FN R q m₀ okN uN x₁) +
      (R.Q + 1) * FN R q m₀ okN uN x₁)) this
  | 8, _ =>
    rw [S.rec2_val, hlen2, b1]
    have := hrec (d := FN R q m₀ okN uN (x2N R q + 1) - FN R q m₀ okN uN (x2N R q)) f3
      ((Nat.sub_le _ _).trans f4)
    exact_mod_cast S.nat_bd (y := R.B * ((FN R q m₀ okN uN (x2N R q + 1) -
      FN R q m₀ okN uN (x2N R q)) + (R.Q + 1) * FN R q m₀ okN uN (x2N R q))) this

/-! ### The range condition -/

section Ranges

variable {x₁ : ℕ} (V : R.Valid q m₀ Aq uN okN x₁) (htA : Aq + 1 ≤ R.tD)
  (hWr : R.tD * (11 * R.L + 26) < R.W - 1)
  (hK : R.K₁ + R.K₂ + R.Kh + R.bF ≤ 2 ^ R.tD) (hbF : R.bF ≤ R.tD)
  (hmask : ∀ m < R.K₁ + R.K₂ + R.Kh + R.bF, (G m).natAbs ≤ 1)
include V htA hWr

theorem pAt : (2 : ℕ) ^ Aq ≤ 2 ^ R.tD := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem cv {x : ℕ} (h : (G x).natAbs ≤ 2 ^ Aq) : (var x).CBd (fun v => (G v).natAbs) R.tD :=
  (show (G x).natAbs ≤ 2 ^ Aq from h).trans (S.pAt V htA hWr)

theorem cc {c : ℤ} (h : c.natAbs ≤ 2 ^ Aq) : (cst c).CBd (fun v => (G v).natAbs) R.tD :=
  (show c.natAbs ≤ 2 ^ Aq from h).trans (S.pAt V htA hWr)

theorem cn {c : ℕ} (h : c ≤ 2 ^ Aq) : (cst (c : ℤ)).CBd (fun v => (G v).natAbs) R.tD :=
  S.cc V htA hWr (by rw [Int.natAbs_natCast]; exact h)

theorem cblk {x : ℕ} (h1 : o ≤ x) (h2 : x < o + R.nPre) :
    (var x).CBd (fun v => (G v).natAbs) R.tD := by
  have := S.pre_bd V (u := x - o) (by omega)
  rw [show o + (x - o) = x by omega] at this
  exact S.cv V htA hWr this

theorem cdiv {e : WExp} (he : e.CBd (fun v => (G v).natAbs) R.tD) {m : ℕ} (hm : 0 < m) :
    (divE e m 0 R.tD).CBd (fun v => (G v).natAbs) R.tD := by
  refine ⟨⟨⟨he, ?_⟩, ?_⟩, ?_⟩
  · show (((0 * m : ℕ) : ℤ)).natAbs ≤ 2 ^ R.tD; simp
  · show ((((2 ^ R.tD + m - 1) / m : ℕ) : ℤ)).natAbs ≤ 2 ^ R.tD
    rw [Int.natAbs_natCast]
    apply Nat.div_le_of_le_mul
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have : 1 ≤ 2 ^ R.tD := Nat.one_le_two_pow
    rw [show 2 ^ R.tD + (k + 1) - 1 = 2 ^ R.tD + k by omega]
    nlinarith
  · show (((0 : ℕ) : ℤ)).natAbs ≤ 2 ^ R.tD; simp

theorem crude {e : WExp} (hc : e.CBd (fun v => (G v).natAbs) R.tD) (hs : e.size ≤ 11 * R.L + 25) :
    e.AllIn R.W G :=
  allIn_crude (by omega) hc (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hWr)

theorem pw {k : ℕ} (hk : k ≤ 25) : 2 ^ (R.tD * k) < 2 ^ (R.W - 1) :=
  Nat.pow_lt_pow_right (by norm_num) (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hWr)

theorem cnt {n k : ℕ} (hn : n ≤ 2 ^ R.tD) (hk : k ≤ 23) :
    n * 2 ^ (R.tD * k) + 2 ^ (R.tD * k) < 2 ^ (R.W - 1) := by
  have h2 : 2 ≤ 2 ^ R.tD := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ R.tD := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : 2 ^ (R.tD * (k + 2)) = 2 ^ R.tD * 2 ^ R.tD * 2 ^ (R.tD * k) := by
    rw [← pow_add, ← pow_add]; ring_nf
  have h3 : 2 * 2 ^ R.tD ≤ 2 ^ R.tD * 2 ^ R.tD := Nat.mul_le_mul_right _ h2
  have h4 : n + 1 ≤ 2 ^ R.tD * 2 ^ R.tD := by omega
  calc n * 2 ^ (R.tD * k) + 2 ^ (R.tD * k) = (n + 1) * 2 ^ (R.tD * k) := by ring
    _ ≤ 2 ^ R.tD * 2 ^ R.tD * 2 ^ (R.tD * k) := Nat.mul_le_mul_right _ h4
    _ = 2 ^ (R.tD * (k + 2)) := e.symm
    _ < 2 ^ (R.W - 1) := S.pw V htA hWr (by omega)

omit V htA hWr in
theorem inp_bd : (G pq).natAbs ≤ 2 ^ Aq ∧ (G pm).natAbs ≤ 2 ^ Aq ∧ (G pok).natAbs ≤ 2 ^ Aq ∧
    ∀ i < R.s, (G (pu + i)).natAbs ≤ 2 ^ Aq := by
  have h1 : 1 ≤ 2 ^ Aq := Nat.one_le_two_pow
  refine ⟨by rw [S.hq, Int.natAbs_natCast]; exact S.hqA.le,
    by rw [S.hm0, Int.natAbs_natCast]; exact S.hm0A.le,
    by rw [S.hok.1, Int.natAbs_natCast]; have := S.hok.2; omega,
    fun i hi => by rw [(S.hu i hi).1, Int.natAbs_natCast]; have := (S.hu i hi).2; omega⟩

/-- The words before the gate blocks are in range. -/
theorem pre_allIn {u : ℕ} (hu : u < R.nPre) :
    (R.preE pq pm pu pok o u).AllIn R.W G := by
  have hX := S.X_le
  have hQ := S.Q_le
  have hs := S.s_le
  obtain ⟨i1, i2, i3, i4⟩ := S.inp_bd
  have cb := fun {x : ℕ} (h1 : o ≤ x) (h2 : x < o + R.nPre) => S.cblk V htA hWr (x := x) h1 h2
  have hcWB := S.hcWB
  have hcWc := S.hcWc
  have hcMA := S.hcMA
  have hk := S.hk
  have hkA := S.kA
  have h1A : 1 ≤ 2 ^ Aq := Nat.one_le_two_pow
  have hsz := R.size_preE pq pm pu pok o u
  unfold preE at hsz ⊢
  by_cases hA : u < R.nA
  · rw [ite_eq_left hA] at hsz ⊢
    by_cases h11 : u = 11
    · subst h11
      show (sumE ((List.range R.s).map fun i => var (pu + i))).AllIn R.W G
      have hS := FqC.MO_sumE (W := R.W) (c := 0) (V := R.tD) (by omega)
        (fun e he => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
          exact S.cv V htA hWr (i4 i (List.mem_range.1 hi)))
        (fun e he => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he; simp [size])
        (by have := hWr; nlinarith)
        (by
          rw [List.length_map, List.length_range]
          have := S.cnt V htA hWr (n := R.s) (k := 0 + 1) (hs.trans (S.pAt V htA hWr)) (by norm_num)
          exact lt_of_le_of_lt (Nat.le_add_right _ _) this)
      exact allIn_of_MO hS
    refine S.crude V htA hWr ?_ (by have := R.size_aE' pq pm pu pok o u h11; omega)
    match u, hA, h11 with
    | 0, _, _ => exact S.cdiv V htA hWr (S.cv V htA hWr i1) hcWB.1
    | 1, _, _ => exact ⟨S.cv V htA hWr i1, S.cn V htA hWr hcWB.2, cb (by omega) (by romega)⟩
    | 2, _, _ => exact S.cdiv V htA hWr (cb (by omega) (by romega)) hcWc.1
    | 3, _, _ => exact S.cdiv V htA hWr (cb (by omega) (by romega)) hcMA.1
    | 4, _, _ => exact ⟨cb (by omega) (by romega), S.cn V htA hWr hcMA.2, cb (by omega) (by romega)⟩
    | 5, _, _ => exact S.cdiv V htA hWr (cb (by omega) (by romega)) hk
    | 6, _, _ => exact ⟨cb (by omega) (by romega), S.cn V htA hWr hkA, cb (by omega) (by romega)⟩
    | 7, _, _ => exact cb (by omega) (by romega)
    | 8, _, _ => exact cb (by omega) (by romega)
    | 9, _, _ => exact ⟨cb (by omega) (by romega), S.cn V htA hWr hQ, cb (by omega) (by romega)⟩
    | 10, _, _ => exact cb (by omega) (by romega)
    | 12, _, _ => exact ⟨cb (by omega) (by romega), cb (by omega) (by romega)⟩
    | 13, _, _ =>
      exact ⟨S.cv V htA hWr i3, CBd_geZ ⟨cb (by omega) (by romega), S.cn V htA hWr h1A⟩,
        CBd_geZ ⟨S.cv V htA hWr i2, cb (by omega) (by romega)⟩,
        CBd_geZ ⟨cb (by omega) (by romega), S.cv V htA hWr i2⟩⟩
    | 14, _, _ =>
      exact ⟨CBd_geZ ⟨S.cn V htA hWr (by omega), cb (by omega) (by romega)⟩, cb (by omega) (by romega)⟩
    | j + 15, hj, _ =>
      have hjA : j + 1 ≤ 2 ^ Aq := by romega
      exact ⟨CBd_geZ ⟨cb (by omega) (by romega), S.cn V htA hWr hjA⟩,
        CBd_geZ ⟨S.cn V htA hWr hjA, cb (by omega) (by romega)⟩⟩
  rw [ite_eq_right hA] at hsz ⊢
  by_cases hB : u < R.oC
  · rw [ite_eq_left hB] at hsz ⊢
    refine S.crude V htA hWr ?_ ((R.size_bE pu o (u - R.oB)).trans (by omega))
    have hv : u - R.oB < 2 * (R.X + 1) := by romega
    unfold bE
    split_ifs with h1 h2
    · exact S.cc V htA hWr (by simp)
    · refine ⟨cb (by romega) (by romega), ?_⟩
      unfold selE
      split_ifs with h3 h4
      · exact S.cc V htA hWr (by simp)
      · exact S.cv V htA hWr (i4 ((u - R.oB) / 2 - 1 - R.k) (by omega))
      · have hxA : (u - R.oB) / 2 - 1 - (R.k + R.s) + 1 ≤ 2 ^ Aq := by romega
        exact CBd_geZ ⟨cb (by omega) (by romega), S.cn V htA hWr hxA⟩
    · have hxA : (u - R.oB) / 2 ≤ 2 ^ Aq := by romega
      refine ⟨⟨cb (by romega) (by romega), ?_⟩, ⟨S.cn V htA hWr h1A, cb (by romega) (by romega)⟩,
        S.cn V htA hWr hQ, CBd_geZ ⟨S.cn V htA hWr hxA,
          cb (by romega) (by romega), S.cn V htA hWr h1A⟩⟩
      refine CBd_sumE fun e he => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
      have := List.mem_range.1 hj
      exact ⟨cb (by romega) (by romega), S.cdiv V htA hWr
        (e := mul (cst (R.Q : ℤ)) (var (R.pCc o ((u - R.oB) / 2))))
        ⟨S.cn V htA hWr hQ, cb (by romega) (by romega)⟩ (by omega)⟩
  rw [ite_eq_right hB] at hsz ⊢
  by_cases hC : u < R.oD
  · rw [ite_eq_left hC] at hsz ⊢
    refine S.crude V htA hWr ?_ ((R.size_cE o (u - R.oC)).trans (by omega))
    unfold cE
    split_ifs with h1
    · exact ⟨CBd_geZ ⟨cb (by romega) (by romega), cb (by romega) (by romega)⟩,
        CBd_geZ ⟨⟨cb (by romega) (by romega), cb (by romega) (by romega)⟩, S.cn V htA hWr h1A⟩⟩
    · have hxA : (u - R.oC) / 2 ≤ 2 ^ Aq := by romega
      exact ⟨CBd_geZ ⟨cb (by romega) (by romega), S.cn V htA hWr hxA⟩,
        CBd_geZ ⟨S.cn V htA hWr hxA, cb (by romega) (by romega)⟩⟩
  rw [ite_eq_right hC] at hsz ⊢
  have hj : u - R.oD < 9 := by romega
  have sv : ∀ (f : ℕ → ℕ) (g : ℕ → WExp), (∀ x < R.X, o ≤ f x ∧ f x < o + R.nPre ∧
      (g x).CBd (fun v => (G v).natAbs) R.tD ∧ (g x).size ≤ 1) →
      (sumE ((List.range R.X).map fun x => mul (var (f x)) (g x))).AllIn R.W G := by
    intro f g h
    have hS := FqC.MO_sumE (B := fun v => (G v).natAbs) (W := R.W) (c := 2) (V := R.tD)
      (l := (List.range R.X).map fun x => mul (var (f x)) (g x)) (by omega)
      (fun e he => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
        have := h x (List.mem_range.1 hx)
        exact (⟨cb this.1 this.2.1, this.2.2.1⟩ :
          (mul (var (f x)) (g x)).CBd (fun v => (G v).natAbs) R.tD))
      (fun e he => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
        have := (h x (List.mem_range.1 hx)).2.2.2
        show (mul (var (f x)) (g x)).size ≤ 2
        simp only [WExp.size]; omega)
      (by have := hWr; nlinarith)
      (by
        rw [List.length_map, List.length_range]
        have := S.cnt V htA hWr (n := R.X) (k := 2 + 1) (hX.trans (S.pAt V htA hWr)) (by norm_num)
        exact lt_of_le_of_lt (Nat.le_add_right _ _) this)
    exact allIn_of_MO hS
  have hBA : R.B ≤ 2 ^ Aq :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) V.hBQ
  have hQ1 : R.Q + 1 ≤ 2 ^ Aq := by
    have := S.hX
    have : R.Q ≤ R.Q * (R.X + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have := S.hk
    simp only [RPar.X] at *; omega
  have hXA : R.X ≤ 2 ^ Aq := hX
  unfold dE
  split_ifs with d0 d1 d2 d3 d4 d5 d6 d7
  · exact sv _ _ fun x hx => ⟨by romega, by romega, S.cn V htA hWr (by omega), by simp [size]⟩
  · exact sv _ _ fun x hx => ⟨by romega, by romega, cb (by romega) (by romega), by simp [size]⟩
  · exact sv _ _ fun x hx => ⟨by romega, by romega, cb (by romega) (by romega), by simp [size]⟩
  · exact S.crude V htA hWr ⟨cb (by romega) (by romega), cb (by romega) (by romega)⟩ (by simp [size])
  · exact sv _ _ fun x hx => ⟨by romega, by romega, cb (by romega) (by romega), by simp [size]⟩
  · exact sv _ _ fun x hx => ⟨by romega, by romega, cb (by romega) (by romega), by simp [size]⟩
  · exact S.crude V htA hWr ⟨cb (by romega) (by romega), cb (by romega) (by romega)⟩ (by simp [size])
  · exact S.crude V htA hWr ⟨S.cn V htA hWr hBA,
      cb (by romega) (by romega), S.cn V htA hWr hQ1, cb (by romega) (by romega)⟩
      (by simp [size])
  · exact S.crude V htA hWr ⟨S.cn V htA hWr hBA,
      cb (by romega) (by romega), S.cn V htA hWr hQ1, cb (by romega) (by romega)⟩
      (by simp [size])

omit htA hWr in
/-- The inputs of the first gate block: the interval width of the label `x₁`. -/
theorem gate1_in : GtC.GIn R.W R.qQ R.bF (o + R.oD + 3) (R.oG1 o) G
    (FN R q m₀ okN uN (x₁ + 1) - FN R q m₀ okN uN x₁) := by
  obtain ⟨_, a2, a3⟩ := S.agg1 V.hx₁ V.hsel
  have hle : FN R q m₀ okN uN x₁ ≤ FN R q m₀ okN uN (x₁ + 1) := by
    have := (V.hsel x₁ V.hx₁).2 rfl; omega
  have hd : G (o + R.oD + 3) = ((FN R q m₀ okN uN (x₁ + 1) - FN R q m₀ okN uN x₁ : ℕ) : ℤ) := by
    rw [S.len1_val, a2, a3]; push_cast [hle]; ring
  exact S.gIn1 hd ((Nat.sub_le _ _).trans (V.hFQ _ V.hx₁))

omit htA hWr in
/-- The inputs of the second gate block: the interval width of the decoded label. -/
theorem gate2_in : GtC.GIn R.W R.qQ R.bF (o + R.oD + 6) (R.oG2 o) G
    (FN R q m₀ okN uN (x2N R q + 1) - FN R q m₀ okN uN (x2N R q)) := by
  obtain ⟨b1, b2⟩ := S.agg2
  have hd : G (o + R.oD + 6) =
      ((FN R q m₀ okN uN (x2N R q + 1) - FN R q m₀ okN uN (x2N R q) : ℕ) : ℤ) := by
    rw [S.len2_val, b1, b2]; push_cast [V.hm2]; ring
  exact S.gIn2 hd ((Nat.sub_le _ _).trans (V.hFQ _ S.x2_lt))

omit S V htA hWr in
/-- The static bound of a masked bit sum. -/
theorem bitDot_MO {pv p K Vb : ℕ} (hV : 1 ≤ Vb) (hv : (G pv).natAbs ≤ 2 ^ Vb)
    (hm : ∀ m < K, (G (p + m)).natAbs ≤ 2 ^ Vb) (hW1 : Vb * 7 < R.W - 1)
    (hW2 : K * 2 ^ (Vb * 7) < 2 ^ (R.W - 1)) :
    MO (fun v => (G v).natAbs) R.W (TmC.TPar.bitDot pv p K) (K * 2 ^ (Vb * 7)) := by
  have h2 : (2 : ℤ).natAbs ≤ 2 ^ Vb := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hV
    simpa using this
  have := FqC.MO_sumE (B := fun v => (G v).natAbs) (W := R.W) (c := 6) (V := Vb)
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

include hK hbF hmask in
/-- The parity words are in range. -/
theorem par_allIn {u : ℕ} (hu : u < 2) : (R.parE o u).AllIn R.W G := by
  have _ := hu  -- not needed by this proof; kept in the statement
  have hQ := S.Q_le
  have hAt := S.pAt V htA hWr
  have hV : 1 ≤ R.tD := by omega
  have hW1 : R.tD * 7 < R.W - 1 := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hWr
  have hlt : ∀ x : ℕ, x ≤ (R.K₁ + R.K₂ + R.Kh + R.bF) * 2 ^ (R.tD * 7) → x < 2 ^ (R.W - 1) := by
    intro x hx
    refine lt_of_le_of_lt hx (lt_of_le_of_lt ?_ (S.pw V htA hWr (k := 8) (by norm_num)))
    calc (R.K₁ + R.K₂ + R.Kh + R.bF) * 2 ^ (R.tD * 7) ≤ 2 ^ R.tD * 2 ^ (R.tD * 7) :=
          Nat.mul_le_mul_right _ hK
      _ = 2 ^ (R.tD * 8) := by rw [← pow_add]; ring_nf
  have hmk : ∀ p K, p + K ≤ R.K₁ + R.K₂ + R.Kh + R.bF → ∀ m < K, (G (p + m)).natAbs ≤ 2 ^ R.tD :=
    fun p K h m hm => (hmask (p + m) (by omega)).trans Nat.one_le_two_pow
  have pb : ∀ {j : ℕ}, j < 9 → (G (o + R.oD + j)).natAbs ≤ 2 ^ R.tD := fun {j} hj =>
    (S.pre_bd V (u := R.oD + j) (by romega)).trans hAt |>.trans' (by rw [Nat.add_assoc])
  have hq : R.qQ ≤ 2 ^ Aq := (Nat.lt_two_pow_self (n := R.qQ)).le.trans hQ
  have hh1 : (G (GtC.pH R.qQ (R.oG1 o))).natAbs ≤ 2 ^ R.tD := by
    rw [(S.gate1_in V).h_val, Int.natAbs_natCast]
    exact ((S.gate1_in V).flagH_le'.trans hq).trans hAt
  have hh2 : (G (GtC.pH R.qQ (R.oG2 o))).natAbs ≤ 2 ^ R.tD := by
    rw [(S.gate2_in V).h_val, Int.natAbs_natCast]
    exact ((S.gate2_in V).flagH_le'.trans hq).trans hAt
  have hbt : 2 ^ R.bF ≤ 2 ^ R.tD := Nat.pow_le_pow_right (by norm_num) hbF
  have hf1 : (G (GtC.pR R.qQ R.bF (R.oG1 o))).natAbs ≤ 2 ^ R.tD := by
    rw [(S.gate1_in V).fr_val, Int.natAbs_natCast]; exact (flagRes_lt _ _).le.trans hbt
  have hf2 : (G (GtC.pR R.qQ R.bF (R.oG2 o))).natAbs ≤ 2 ^ R.tD := by
    rw [(S.gate2_in V).fr_val, Int.natAbs_natCast]; exact (flagRes_lt _ _).le.trans hbt
  have bm : ∀ {pv p K : ℕ}, (G pv).natAbs ≤ 2 ^ R.tD → p + K ≤ R.K₁ + R.K₂ + R.Kh + R.bF →
      MO (fun v => (G v).natAbs) R.W (TmC.TPar.bitDot pv p K) (K * 2 ^ (R.tD * 7)) :=
    fun hv hp => bitDot_MO (R := R) hV hv (hmk _ _ hp) hW1
      (hlt _ (Nat.mul_le_mul_right _ (by omega)))
  have e : (R.K₁ + R.K₂ + R.Kh + R.bF) * 2 ^ (R.tD * 7) =
      R.K₁ * 2 ^ (R.tD * 7) + R.K₂ * 2 ^ (R.tD * 7) +
        R.Kh * 2 ^ (R.tD * 7) + R.bF * 2 ^ (R.tD * 7) := by ring
  unfold parE
  split_ifs with h0
  · have m1 := bm (pv := o + R.oD) (p := 0) (K := R.K₁) (by simpa using pb (j := 0) (by norm_num))
      (by omega)
    have m2 := bm (pv := o + R.oD + 7) (p := R.K₁) (K := R.K₂) (pb (by norm_num)) (by omega)
    have m3 := bm (pv := GtC.pH R.qQ (R.oG1 o)) (p := R.K₁ + R.K₂) (K := R.Kh) hh1 (by omega)
    have m4 := bm (pv := GtC.pR R.qQ R.bF (R.oG1 o)) (p := R.K₁ + R.K₂ + R.Kh) (K := R.bF) hf1
      (by omega)
    exact allIn_of_MO (MO.add' (MO.add' (MO.add' m1 m2 (hlt _ (by omega))) m3 (hlt _ (by omega)))
      m4 (hlt _ (by omega)))
  · have m2 := bm (pv := o + R.oD + 8) (p := R.K₁) (K := R.K₂) (pb (by norm_num)) (by omega)
    have m3 := bm (pv := GtC.pH R.qQ (R.oG2 o)) (p := R.K₁ + R.K₂) (K := R.Kh) hh2 (by omega)
    have m4 := bm (pv := GtC.pR R.qQ R.bF (R.oG2 o)) (p := R.K₁ + R.K₂ + R.Kh) (K := R.bF) hf2
      (by omega)
    exact allIn_of_MO (MO.add' (MO.add' m2 m3 (hlt _ (by omega))) m4 (hlt _ (by omega)))

include hK hbF hmask in
/-- **The row-word block is in range** for valid row records. -/
theorem Row_allIn : ∀ ex ∈ R.Row pq pm pu pok o, ex.AllIn R.W G := by
  intro ex he
  simp only [Row, List.mem_append] at he
  rcases he with ((h1 | h2) | h3) | h4
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h1
    exact S.pre_allIn V htA hWr u.2
  · exact (S.gate1_in V).allIn ex h2
  · exact (S.gate2_in V).allIn ex h3
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h4
    exact S.par_allIn V htA hWr hK hbF hmask u.2

end Ranges

end RIn

end RPar

end RwC

end LinearQuerySynthesis
