/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCostV

set_option autoImplicit false

/-!
# The cost of counted generation: monomial bounds and the operations of the first stage

`PB N T c a b x` states `x ≤ c N^a T^b`; sums, products and powers of such bounds compose. With `N = 2^n` and
`T = Tb n p`, the operations charged to the templates of the first stage around the chain are at most
`2^33 N² T⁷` (`p1Ops_le`), those of a level of the chain at most `2^24 N³ T²` (`lvOps_le`), and those of the chain at
most `2^25 N³ T³` (`chOps_le`).
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

/-! ### Monomial bounds -/

/-- `x ≤ c N^a T^b`. -/
def PB (N T c a b x : ℕ) : Prop := x ≤ c * (N ^ a * T ^ b)

section PBs

variable {N T : ℕ}

theorem pb_le {c a b x y : ℕ} (h : PB N T c a b x) (hy : y ≤ x) : PB N T c a b y := hy.trans h

theorem pb_mono {c c' a b x : ℕ} (hc : c ≤ c') (h : PB N T c a b x) : PB N T c' a b x :=
  h.trans (Nat.mul_le_mul_right _ hc)

theorem pb_const {x c : ℕ} (h : x ≤ c) : PB N T c 0 0 x := by unfold PB; simpa using h

theorem pb_N {x : ℕ} (h : x ≤ N) : PB N T 1 1 0 x := by unfold PB; simpa using h

theorem pb_T {x c : ℕ} (h : x ≤ c * T) : PB N T c 0 1 x := by unfold PB; simpa using h

theorem pb_lift (hN : 1 ≤ N) (hT : 1 ≤ T) {c a b a' b' x : ℕ} (ha : a ≤ a') (hb : b ≤ b')
    (h : PB N T c a b x) : PB N T c a' b' x :=
  h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right hN ha) (Nat.pow_le_pow_right hT hb)))

theorem pb_add (hN : 1 ≤ N) (hT : 1 ≤ T) {c a b c' a' b' x y : ℕ} (hx : PB N T c a b x) (hy : PB N T c' a' b' y) :
    PB N T (c + c') (max a a') (max b b') (x + y) := by
  have h1 := pb_lift hN hT (le_max_left a a') (le_max_left b b') hx
  have h2 := pb_lift hN hT (le_max_right a a') (le_max_right b b') hy
  unfold PB at *
  rw [Nat.add_mul]
  exact Nat.add_le_add h1 h2

theorem pb_mul {c a b c' a' b' x y : ℕ} (hx : PB N T c a b x) (hy : PB N T c' a' b' y) :
    PB N T (c * c') (a + a') (b + b') (x * y) := by
  unfold PB at *
  calc x * y ≤ (c * (N ^ a * T ^ b)) * (c' * (N ^ a' * T ^ b')) := Nat.mul_le_mul hx hy
    _ = c * c' * (N ^ (a + a') * T ^ (b + b')) := by rw [pow_add, pow_add]; ring

theorem pb_pow {c a b x : ℕ} (hx : PB N T c a b x) : ∀ k, PB N T (c ^ k) (a * k) (b * k) (x ^ k)
  | 0 => by unfold PB; simp
  | k + 1 => by
    have := pb_mul (pb_pow hx k) hx
    rw [pow_succ, pow_succ, show a * (k + 1) = a * k + a by ring, show b * (k + 1) = b * k + b by ring]
    exact this

/-- Collecting a bound at the stated exponents. -/
theorem pb_fin (hN : 1 ≤ N) (hT : 1 ≤ T) {c a b c' a' b' x : ℕ} (h : PB N T c a b x) (hc : c ≤ c') (ha : a ≤ a')
    (hb : b ≤ b') : x ≤ c' * (N ^ a' * T ^ b') :=
  pb_mono hc (pb_lift hN hT ha hb h)

theorem pb_conv (hN : 1 ≤ N) (hT : 1 ≤ T) {c a b c' a' b' x : ℕ} (h : PB N T c a b x) (hc : c ≤ c') (ha : a ≤ a')
    (hb : b ≤ b') : PB N T c' a' b' x :=
  pb_mono hc (pb_lift hN hT ha hb h)

end PBs

variable (n p : ℕ)

theorem one_le_N : 1 ≤ 2 ^ n := Nat.one_le_two_pow

/-! ### The parameters -/

theorem U_le9 : GateX.U n p ≤ 9 * Tb n p := U_le_Tb n p

theorem T_ge9 : 9 ≤ Tb n p := by have := Tb_ge n p; omega

theorem pbT (x : ℕ) (hx : x ≤ GateX.U n p) : PB (2 ^ n) (Tb n p) 9 0 1 x := pb_T (hx.trans (U_le9 n p))

theorem AN_pb : PB (2 ^ n) (Tb n p) 19683 0 4 (AddrP.AN n p) := by
  unfold PB; simpa using (AN_meets n p).1 (by decide)

theorem FD_pb : PB (2 ^ n) (Tb n p) 1458 0 3 (AddrP.FD n p) := by
  unfold PB; simpa using (FD_meets n p).1 (by decide)

theorem nCh_pb : PB (2 ^ n) (Tb n p) 1460 2 3 (AddrP.nCh n p) := by
  have h := GateX.nCh_le n p
  have hU := U_le9 n p
  have hU3 : GateX.U n p ^ 3 ≤ 729 * Tb n p ^ 3 := by
    calc GateX.U n p ^ 3 ≤ (9 * Tb n p) ^ 3 := Nat.pow_le_pow_left hU 3
      _ = 729 * Tb n p ^ 3 := by ring
  have hN := one_le_N n
  have hT : 1 ≤ Tb n p := one_le_T n p
  have h1 : Tb n p ^ 3 ≤ (2 ^ n) ^ 2 * Tb n p ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
  have h2 : 2 ^ n * 2 ^ n ≤ (2 ^ n) ^ 2 * Tb n p ^ 3 := by
    rw [← sq]; exact Nat.le_mul_of_pos_right _ (by positivity)
  unfold PB
  omega

theorem dimR_le_N {i : ℕ} (hi : i ≤ J n) : dimR (d₀ n) (s n) i ≤ 2 ^ n := AddrP.dimR_le_Nm n hi

theorem s_le_N (i : ℕ) : s n i ≤ 2 ^ n := AsmT.s_le_top n i

/-! ### The operations of the first stage around the chain -/

theorem p1Ops_eq (g rads tn1 tn2 tn3 tn4 : List ℕ) (mw : List ℤ) (ds : List LvData) :
    GenS.FirstT.p1Ops (p1EnvsOf g rads tn1 tn2 tn3 tn4 mw ds) =
      2 * g.getD 4 0 + 210 * (g.getD 4 0 * g.getD 1 0) + (40 + 39 * g.getD 1 0) + 36 * g.getD 11 0 +
        (85 * g.getD 17 0 + 31 * (g.getD 17 0 * lmax tn1) + 34 * (g.getD 17 0 * g.getD 15 0)) +
        (131 + 253 * g.getD 22 0 + 24 * g.getD 22 0 ^ 2) := by
  simp only [GenS.FirstT.p1Ops, GenS.FirstT.decX_ob, GenS.FirstT.valX_ob, GenS.FirstT.adX_ob,
    GenS.FirstT.permX_ob, GenS.FirstT.finX_ob]
  rfl

theorem lmax_tn1R : lmax (tn1R n) ≤ 2 * 2 ^ n := by
  refine lmax_le fun x hx => ?_
  simp only [tn1R, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have := dimR_le_N n (i := i) hi.le
  have := s_le_N n (i + 1)
  omega

/-- **The operations of the first stage around the chain**: at most `2^33 N² T⁷`. -/
theorem p1Ops_le (tn2 tn3 tn4 : List ℕ) (mw : List ℤ) (ds : List LvData) :
    GenS.FirstT.p1Ops (p1EnvsOf (gls n p) (AddrP.rads n p) (tn1R n) tn2 tn3 tn4 mw ds) ≤
      2 ^ 33 * ((2 ^ n) ^ 2 * Tb n p ^ 7) := by
  have hN := one_le_N n
  have hT := one_le_T n p
  rw [p1Ops_eq, gls_eq]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have hAN := AN_pb n p
  have hFD := FD_pb n p
  have hCh := nCh_pb n p
  have hJ : PB (2 ^ n) (Tb n p) 1 0 1 (J n) := pb_T (by have := J_le_T n p; omega)
  have hK : PB (2 ^ n) (Tb n p) 1 0 1 (K₁ n p) := pb_T (by have := (Tb_facts n p).2.2.2.2.1; omega)
  have hB : PB (2 ^ n) (Tb n p) 7 1 0 (AddrP.Bsz n) := by
    unfold PB AddrP.Bsz AddrP.Nm; simp; omega
  have hM : PB (2 ^ n) (Tb n p) 2 1 0 (lmax (tn1R n)) := by
    unfold PB; simpa using lmax_tn1R n
  have h1 := pb_add hN hT (pb_mul (pb_const (le_refl 2)) hFD) (pb_mul (pb_const (le_refl 210)) (pb_mul hFD hAN))
  have h2 := pb_add hN hT (pb_const (le_refl 40)) (pb_mul (pb_const (le_refl 39)) hAN)
  have h3 := pb_mul (pb_const (le_refl 36)) hCh
  have hJB := pb_mul hJ hB
  have h4 := pb_add hN hT (pb_add hN hT (pb_mul (pb_const (le_refl 85)) hJB)
    (pb_mul (pb_const (le_refl 31)) (pb_mul hJB hM))) (pb_mul (pb_const (le_refl 34)) (pb_mul hJB hK))
  have h5 := pb_add hN hT (pb_add hN hT (pb_const (le_refl 131)) (pb_mul (pb_const (le_refl 253)) hJ))
    (pb_mul (pb_const (le_refl 24)) (pb_pow hJ 2))
  have h := pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT h1 h2) h3) h4) h5
  exact pb_fin hN hT h (by norm_num) (by norm_num) (by norm_num)

/-! ### The operations of the chain -/

theorem lvOps_eq {l : ℕ} (hl : l < J n) :
    GenS.LvT.lvOps ((chEnvsOf (lvDs n p)).lv l) =
      11285 * (dimL n l + s n (l + 1) + 1) ^ 3 +
        (1 + 7 * StageC.nW (dimL n l) (s n (l + 1)) + 7 * (1 + L n p * fieldDeg n)) +
        (1239 * ((s n (l + 1) + 1) * ((1 + L n p * fieldDeg n) + estar (L n p) + 1)) +
            200 * (dimL n l + s n (l + 1) + 1) ^ 2 +
          (1256 * (dimL n l + s n (l + 1) + 1) ^ 3 +
            30000 * ((s n (l + 1) + 1) ^ 2 * (CholC.bc (s n (l + 1)) + dimL n l + 1)) + 1) + 2) + 2 := by
  simp only [chEnvsOf, lvDs_get n p hl, lvEnvsOf, GenS.LvT.lvOps, GenS.LvT.stOps, GenS.envLZ]
  rw [lvRE_val]
  rfl

/-- **The operations of a level of the chain**: at most `2^24 N³ T²`. -/
theorem lvOps_le {l : ℕ} (hl : l < J n) :
    GenS.LvT.lvOps ((chEnvsOf (lvDs n p)).lv l) ≤ 2 ^ 24 * ((2 ^ n) ^ 3 * Tb n p ^ 2) := by
  have hN := one_le_N n
  have hT := one_le_T n p
  rw [lvOps_eq n p hl]
  have hk : PB (2 ^ n) (Tb n p) 1 1 0 (dimL n l) := pb_N (dimR_le_N n hl.le)
  have hs : PB (2 ^ n) (Tb n p) 1 1 0 (s n (l + 1)) := pb_N (s_le_N n _)
  have h1 : PB (2 ^ n) (Tb n p) 1 0 0 1 := pb_const le_rfl
  have hD := pb_add hN hT (pb_add hN hT hk hs) h1
  have hs1 := pb_add hN hT hs h1
  have hZ : PB (2 ^ n) (Tb n p) 2 0 2 (1 + L n p * fieldDeg n) := by
    have hL := L_le_T n p
    have hm := m_le_T n p
    have : L n p * fieldDeg n ≤ Tb n p * Tb n p := Nat.mul_le_mul (by omega) hm
    have hT1 : 1 ≤ Tb n p ^ 2 := Nat.one_le_pow _ _ hT
    unfold PB; rw [sq] at hT1 ⊢; simp; nlinarith
  have hK : PB (2 ^ n) (Tb n p) 9 0 1 (estar (L n p)) := pbT n p _ (GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW : PB (2 ^ n) (Tb n p) 8 2 0 (StageC.nW (dimL n l) (s n (l + 1))) := by
    unfold StageC.nW
    exact pb_conv hN hT (pb_mul (pb_const (le_refl 2)) (pb_mul (pb_add hN hT hk hs) (pb_add hN hT hk hs)))
      (by norm_num) (by norm_num) (by norm_num)
  have hbc : PB (2 ^ n) (Tb n p) 12 1 0 (CholC.bc (s n (l + 1))) := by
    unfold CholC.bc
    exact pb_mono (by norm_num) (pb_add hN hT (pb_const (le_refl 2)) (pb_mul (pb_const (le_refl 10)) hs))
  have t1 := pb_mul (pb_const (le_refl 11285)) (pb_pow hD 3)
  have t2 := pb_add hN hT (pb_add hN hT h1 (pb_mul (pb_const (le_refl 7)) hW)) (pb_mul (pb_const (le_refl 7)) hZ)
  have t3 := pb_mul (pb_const (le_refl 1239)) (pb_mul hs1 (pb_add hN hT (pb_add hN hT hZ hK) h1))
  have t4 := pb_mul (pb_const (le_refl 200)) (pb_pow hD 2)
  have t5 := pb_mul (pb_const (le_refl 1256)) (pb_pow hD 3)
  have t6 := pb_mul (pb_const (le_refl 30000)) (pb_mul (pb_pow hs1 2) (pb_add hN hT (pb_add hN hT hbc hk) h1))
  have h2 : PB (2 ^ n) (Tb n p) 2 0 0 2 := pb_const le_rfl
  have h := pb_add hN hT (pb_add hN hT (pb_add hN hT t1 t2)
    (pb_add hN hT (pb_add hN hT (pb_add hN hT t3 t4) (pb_add hN hT (pb_add hN hT t5 t6) h1)) h2)) h2
  exact pb_fin hN hT h (by norm_num) (by norm_num) (by norm_num)

theorem inCh_le {l : ℕ} (hl : l ≤ J n) :
    ChainC.inCh (L n p) (fieldDeg n) (d₀ n) (s n) l ≤ 2 ^ 3 * ((2 ^ n) ^ 3 * Tb n p ^ 3) := by
  have hN := one_le_N n
  have hT := one_le_T n p
  have hl' : PB (2 ^ n) (Tb n p) 1 0 1 l := pb_T (by have := J_le_T n p; omega)
  have hZ : PB (2 ^ n) (Tb n p) 2 0 2 (1 + L n p * fieldDeg n) := by
    have hL := L_le_T n p
    have hm := m_le_T n p
    have : L n p * fieldDeg n ≤ Tb n p * Tb n p := Nat.mul_le_mul (by omega) hm
    have hT1 : 1 ≤ Tb n p ^ 2 := Nat.one_le_pow _ _ hT
    unfold PB; rw [sq] at hT1 ⊢; simp; nlinarith
  have hd : PB (2 ^ n) (Tb n p) 1 1 0 (dimR (d₀ n) (s n) l) := pb_N (dimR_le_N n hl)
  have h := pb_add hN hT (pb_mul hl' hZ) (pb_mul (pb_const (le_refl 2)) (pb_mul hd hd))
  unfold ChainC.inCh
  exact pb_fin hN hT h (by norm_num) (by norm_num) (by norm_num)

/-- **The operations of the chain below `i`**: at most `i · 2^25 N³ T³`. -/
theorem chOps_le : ∀ i ≤ J n, GenS.LvT.chOps (chEnvsOf (lvDs n p)) i ≤ i * (2 ^ 25 * ((2 ^ n) ^ 3 * Tb n p ^ 3))
  | 0, _ => by simp [GenS.LvT.chOps]
  | i + 1, hi => by
    have ih := chOps_le i (by omega)
    have h1 := lvOps_le n p (l := i) (by omega)
    have h2 : ((chEnvsOf (lvDs n p)).Ead i).en 0 = ChainC.inCh (L n p) (fieldDeg n) (d₀ n) (s n) i := by
      simp only [chEnvsOf, lvDs_get n p (show i < J n by omega), GenS.envLZ]
      rw [lvRE_val]; rfl
    have h3 := inCh_le n p (l := i) (by omega)
    have hN := one_le_N n
    have hT := one_le_T n p
    have hX : 1 ≤ (2 ^ n) ^ 3 * Tb n p ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hT2 : Tb n p ^ 2 ≤ Tb n p ^ 3 := Nat.pow_le_pow_right hT (by norm_num)
    have h1' : GenS.LvT.lvOps ((chEnvsOf (lvDs n p)).lv i) ≤ 2 ^ 24 * ((2 ^ n) ^ 3 * Tb n p ^ 3) :=
      h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hT2))
    rw [GenS.LvT.chOps, h2]
    generalize (2 ^ n) ^ 3 * Tb n p ^ 3 = X at *
    rw [Nat.add_mul]
    omega

end PrmC

end Gen

end LinearQuerySynthesis
