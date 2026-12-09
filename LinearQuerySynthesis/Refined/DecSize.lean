/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.DecProg
import LinearQuerySynthesis.FbCirc.Size

set_option autoImplicit false

/-!
# The size of the decoder program

* `letsSize_colB`: a column block of the oblivious elimination has size at most
  `160 (t + m + 1)^6`;
* `letsSize_rdB`: a round has size at most `320 (s + 1) (t + m + 1)^7`;
* **`letsSize_Lev`**: the decoder of one grid point has size at most
  `460 (s + 1) (L + 1) (L + m + 1)^7`, linear in the number `s` of labels.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

open SLC SLC.WExp XC FbC

theorem size_eqE (W : ℕ) (x y : WExp) : (eqE W x y).size = 2 * (x.size + y.size) + 6 := by
  simp only [eqE, WExp.size]; ring

theorem size_bitE (x : WExp) (b : ℕ) : (bitE x b).size = 2 * x.size + 5 := by
  simp only [bitE, WExp.size]; ring

theorem size_sumF_le {n c : ℕ} {f : ℕ → WExp} (h : ∀ i < n, (f i).size ≤ c) :
    (sumF n f).size ≤ n * (c + 1) + 1 := by
  rw [sumF_size]
  have : ∑ i ∈ Finset.range n, ((f i).size + 1) ≤ ∑ _i ∈ Finset.range n, (c + 1) :=
    Finset.sum_le_sum fun i hi => by have := h i (Finset.mem_range.1 hi); omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  omega

theorem size_sumF_const {n c : ℕ} {f : ℕ → WExp} (h : ∀ i, (f i).size = c) :
    (sumF n f).size = n * (c + 1) + 1 := by
  rw [sumF_size]
  simp only [h, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- A product of two bounds by powers of `Z`. -/
theorem prod_bd {a b k k' x y e Z : ℕ} (hZ : 1 ≤ Z) (ha : a ≤ k * Z ^ x) (hb : b ≤ k' * Z ^ y)
    (hxy : x + y ≤ e) : a * b ≤ (k * k') * Z ^ e := by
  calc a * b ≤ (k * Z ^ x) * (k' * Z ^ y) := Nat.mul_le_mul ha hb
    _ = (k * k') * Z ^ (x + y) := by rw [pow_add]; ring
    _ ≤ (k * k') * Z ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hZ hxy)

theorem pw_le {a k x e Z : ℕ} (hZ : 1 ≤ Z) (ha : a ≤ k * Z ^ x) (hx : x ≤ e) : a ≤ k * Z ^ e :=
  ha.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hZ hx))

theorem pw1 {a Z : ℕ} (h : a ≤ Z) : a ≤ 1 * Z ^ 1 := by simpa using h

theorem pw0 {a c : ℕ} (h : a ≤ c) (Z : ℕ) : a ≤ c * Z ^ 0 := by simpa using h

/-- `8 m² + 4 m + 9 ≤ 21 Z²` for `m < Z`. -/
theorem quad_bd {m Z : ℕ} (hm : m + 1 ≤ Z) : 8 * m ^ 2 + 4 * m + 9 ≤ 21 * Z ^ 2 := by
  have h1 : m ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : Z ≤ Z ^ 2 := Nat.le_self_pow (by norm_num) Z
  omega

namespace DPar

variable (D : DPar)

theorem size_mulE (pa pb : ℕ → ℕ) (h : ℕ) : (D.mulE pa pb h).size = 8 * D.m ^ 2 + 4 * D.m + 7 := by
  unfold mulE
  rw [size_bitE, size_sumF_const (c := D.m * (3 + 1) + 1) (fun u =>
    size_sumF_const (c := 3) (fun v => by simp [WExp.size]))]
  ring

theorem size_addMulE (pa : ℕ) (pb pc : ℕ → ℕ) (h : ℕ) :
    (D.addMulE pa pb pc h).size = 8 * D.m ^ 2 + 4 * D.m + 9 := by
  unfold addMulE
  rw [size_bitE]
  simp only [WExp.size]
  rw [size_sumF_const (c := D.m * (3 + 1) + 1) (fun u =>
    size_sumF_const (c := 3) (fun v => by simp [WExp.size]))]
  ring

theorem size_selX (f a b : WExp) : (selX f a b).size = 2 * f.size + a.size + b.size + 5 := by
  simp only [selX, WExp.size]; ring

theorem size_dvE (x : WExp) (e : ℕ) : (D.dvE x e).size = 4 * x.size + 16 := by
  simp only [dvE, size_eqE, WExp.size]; ring

/-! ### A column block -/

section Col

variable (t : ℕ) (pM : ℕ → ℕ → ℕ → ℕ) (pr c o : ℕ)

theorem letsSize_colB : letsSize (D.colB t pM pr c o) ≤ 160 * (t + D.m + 1) ^ 6 := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = t + D.m + 1 := ⟨_, rfl⟩
  rw [← hZ]
  have hZ1 : 1 ≤ Z := by omega
  have ht : t ≤ 1 * Z ^ 1 := pw1 (by omega)
  have ht1 : t + 1 ≤ 1 * Z ^ 1 := pw1 (by omega)
  have hm : D.m ≤ 1 * Z ^ 1 := pw1 (by omega)
  have hq7 : 8 * D.m ^ 2 + 4 * D.m + 7 ≤ 21 * Z ^ 2 := (Nat.le_add_right _ 2).trans (quad_bd (by omega))
  have hq9 : 8 * D.m ^ 2 + 4 * D.m + 9 ≤ 21 * Z ^ 2 := quad_bd (by omega)
  have hnM : D.nM t ≤ (1 * 1) * Z ^ 2 := prod_bd hZ1 ht1 hm (by norm_num)
  have hnX : D.nX t ≤ (1 * (1 * 1)) * Z ^ 3 := prod_bd hZ1 ht hnM (by norm_num)
  unfold colB
  simp only [letsSize_append]
  have e1 : letsSize (D.isrB t pr) ≤ t * 8 :=
    letsSize_ofFn_le fun x => by simp [size_eqE, WExp.size]
  have e2 : letsSize (geB t o) ≤ t * (t + 1) := letsSize_ofFn_le fun x => by
    rw [size_sumF_const (c := 0) (fun _ => rfl)]; have := x.2; omega
  have e3 : letsSize (D.candB t pM c o) ≤ t * (2 * D.m + 13) := letsSize_ofFn_le fun x => by
    simp only [WExp.size, size_eqE]
    rw [size_sumF_const (c := 0) (fun _ => rfl)]; omega
  have e4 : letsSize (npB t o) ≤ (t + 1) * 3 := letsSize_ofFn_le fun x => by
    split_ifs <;> simp [WExp.size]
  have e5 : letsSize (fsB t o) ≤ t * 1 := letsSize_ofFn_le fun x => by simp [WExp.size]
  have e6 : letsSize [fdE t o] = 2 := rfl
  have e7 : letsSize (D.prB t pM o) ≤ D.nM t * (2 * t + 1) := letsSize_ofFn_le fun w => by
    rw [size_sumF_const (c := 1) (fun _ => rfl)]; omega
  have e8 : letsSize (D.rrB t pM o) ≤ D.nM t * (2 * t + 1) := letsSize_ofFn_le fun w => by
    rw [size_sumF_const (c := 1) (fun _ => rfl)]; omega
  have e9 : letsSize (D.ivB t c o) ≤ 2 * (D.m * D.m) * (8 * D.m ^ 2 + 4 * D.m + 7) :=
    letsSize_ofFn_le fun w => by
      split_ifs
      all_goals first
        | (simp only [WExp.size]; omega)
        | (rw [size_mulE])
  have e10 : letsSize (D.nrB t o) ≤ D.nM t * (8 * D.m ^ 2 + 4 * D.m + 7) :=
    letsSize_ofFn_le fun w => by rw [size_mulE]
  have e11 : letsSize (D.srB t pM o) ≤ D.nX t * 5 :=
    letsSize_ofFn_le fun w => by rw [size_selX]; simp [WExp.size]
  have e12 : letsSize (D.elB t c o) ≤ D.nX t * (8 * D.m ^ 2 + 4 * D.m + 9) :=
    letsSize_ofFn_le fun w => by rw [size_addMulE]
  have e13 : letsSize (D.nwB t pM o) ≤ D.nX t * 10 :=
    letsSize_ofFn_le fun w => by rw [size_selX, size_selX]; simp [WExp.size]
  have e14 : letsSize [add (var pr) (var (oFd t o))] = 1 := rfl
  -- the bounds by `Z^6`
  have f1 := prod_bd (e := 6) hZ1 ht (pw0 (le_refl 8) Z) (by norm_num)
  have f2 := prod_bd (e := 6) hZ1 ht ht1 (by norm_num)
  have f3 := prod_bd (e := 6) hZ1 ht (show 2 * D.m + 13 ≤ 15 * Z ^ 1 by omega) (by norm_num)
  have f4 := prod_bd (e := 6) hZ1 ht1 (pw0 (le_refl 3) Z) (by norm_num)
  have f5 := prod_bd (e := 6) hZ1 ht (pw0 (le_refl 1) Z) (by norm_num)
  have f7 := prod_bd (e := 6) hZ1 hnM (show 2 * t + 1 ≤ 2 * Z ^ 1 by omega) (by norm_num)
  have f9 := prod_bd (e := 6) hZ1 (show 2 * (D.m * D.m) ≤ (2 * (1 * 1)) * Z ^ 2 by
    have := prod_bd (e := 2) hZ1 hm hm (by norm_num); omega) hq7 (by norm_num)
  have f10 := prod_bd (e := 6) hZ1 hnM hq7 (by norm_num)
  have f11 := prod_bd (e := 6) hZ1 hnX (pw0 (le_refl 5) Z) (by norm_num)
  have f12 := prod_bd (e := 6) hZ1 hnX hq9 (by norm_num)
  have f13 := prod_bd (e := 6) hZ1 hnX (pw0 (le_refl 10) Z) (by norm_num)
  have hZ6 : 1 ≤ Z ^ 6 := Nat.one_le_pow _ _ hZ1
  omega

end Col

/-! ### A round -/

section Round

variable (j : ℕ)

theorem tt_le : D.tt j ≤ D.L := (Nat.min_le_right _ _).trans (Nat.div_le_self _ _)

theorem letsSize_colsB (o : ℕ) : ∀ c, letsSize (D.colsB j o c) ≤ c * (160 * (D.tt j + D.m + 1) ^ 6)
  | 0 => by simp [colsB, letsSize]
  | c + 1 => by
    rw [colsB, letsSize_append, Nat.succ_mul]
    have := letsSize_colsB o c
    have := D.letsSize_colB (D.tt j) (D.pMc j o c) (D.prc j o c) c (D.oCl j o c)
    omega

theorem letsSize_rdB (pw pd o : ℕ) :
    letsSize (D.rdB j pw pd o) ≤ 320 * (D.s + 1) * (D.tt j + D.m + 1) ^ 7 := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = D.tt j + D.m + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = D.tt j := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = D.s + 1 := ⟨_, rfl⟩
  have hZ1 : 1 ≤ Z := by omega
  have hS1 : 1 ≤ S := by omega
  have htZ : t ≤ 1 * Z ^ 1 := pw1 (by omega)
  have ht1 : t + 1 ≤ 1 * Z ^ 1 := pw1 (by omega)
  have hm : D.m ≤ 1 * Z ^ 1 := pw1 (by omega)
  have hq7 : 8 * D.m ^ 2 + 4 * D.m + 7 ≤ 21 * Z ^ 2 := (Nat.le_add_right _ 2).trans (quad_bd (by omega))
  have hnM : D.nM t ≤ (1 * 1) * Z ^ 2 := prod_bd hZ1 ht1 hm (by norm_num)
  have hsS : D.s ≤ S := by omega
  have goal_eq : 320 * (D.s + 1) * (D.tt j + D.m + 1) ^ 7 = 320 * (S * Z ^ 7) := by
    rw [hS, hZ]; ring
  rw [goal_eq]
  unfold rdB
  simp only [letsSize_append]
  rw [← ht]
  have e1 : letsSize (D.sB j pw pd o) ≤ D.nS j * (6 * D.s + 8 * D.m ^ 2 + 4 * D.m + 9) :=
    letsSize_ofFn_le fun w => by
      split_ifs
      · rw [size_bitE]; simp only [WExp.size]
        rw [size_sumF_const (c := 2) (fun _ => by simp [WExp.size])]; omega
      · rw [size_mulE]; omega
  have e2 : letsSize [cst 0] = 1 := rfl
  have e3 := D.letsSize_colsB j o (t + 1)
  rw [← ht] at e3
  have e4 : letsSize (D.apB j o) ≤ (t + 2) * 1 := by
    rw [ht]; exact letsSize_ofFn_le fun k => by split_ifs <;> simp [WExp.size]
  have e5 : letsSize (D.fnB j o) ≤ (t + 1) * 3 := by
    rw [ht]; exact letsSize_ofFn_le fun k => by simp [WExp.size]
  have e6 : letsSize (D.e2B j o) ≤ D.s * D.nM t * (6 * (t * D.m) + 4 * t + 11) := by
    rw [ht]
    refine letsSize_ofFn_le fun w => ?_
    rw [size_bitE]; simp only [WExp.size]
    have hk : (w : ℕ) / D.m % (D.tt j + 1) ≤ D.tt j := Nat.lt_succ_iff.1 (Nat.mod_lt _ (by omega))
    have := size_sumF_le (n := (w : ℕ) / D.m % (D.tt j + 1)) (c := D.m * (2 + 1) + 1)
      (f := fun b => sumF D.m fun v => mul (cst (D.cm ((w : ℕ) / D.nM (D.tt j)) b v ((w : ℕ) % D.m)))
        (var (D.pMc j o (D.tt j + 1) b ((w : ℕ) / D.m % (D.tt j + 1)) v)))
      (fun b _ => by rw [size_sumF_const (c := 2) (fun _ => by simp [WExp.size])])
    have h2 : (w : ℕ) / D.m % (D.tt j + 1) * (D.m * (2 + 1) + 1 + 1) ≤
        D.tt j * (3 * D.m + 2) := Nat.mul_le_mul hk (by omega)
    have h3 : D.tt j * (3 * D.m + 2) = 3 * (D.tt j * D.m) + 2 * D.tt j := by ring
    omega
  have e7 : letsSize (D.zB j o) ≤ D.s * (t + 1) * (2 * D.m + 10) := by
    rw [ht]; exact letsSize_ofFn_le fun w => by
      rw [size_eqE, size_sumF_const (c := 0) (fun _ => rfl)]; simp only [WExp.size]; omega
  have e8 : letsSize (D.hB j o) ≤ D.s * (2 * t + 3) := by
    rw [ht]; exact letsSize_ofFn_le fun i => by
      rw [size_sumF_const (c := 1) (fun _ => rfl)]; omega
  have e9 : letsSize (D.dB j pd o) ≤ D.s * 3 := letsSize_ofFn_le fun i => by simp [WExp.size]
  -- the bounds by `S Z^7`
  have hs1 : D.s ≤ S * Z ^ 0 := by simpa using hsS
  have hnS : D.nS j ≤ 2 * Z ^ 2 := by
    show 2 * D.tt j * D.m ≤ _
    rw [← ht]
    have := prod_bd (e := 2) hZ1 htZ hm (by norm_num)
    have e : 2 * t * D.m = 2 * (t * D.m) := by ring
    omega
  have g1 : D.nS j * (6 * D.s + 8 * D.m ^ 2 + 4 * D.m + 9) ≤ 54 * (S * Z ^ 7) := by
    have h1 : 6 * D.s + 8 * D.m ^ 2 + 4 * D.m + 9 ≤ 27 * (S * Z ^ 2) := by
      have a1 : 8 * D.m ^ 2 + 4 * D.m + 9 ≤ 21 * Z ^ 2 := quad_bd (by omega)
      have a2 : Z ^ 2 ≤ S * Z ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      have a3 : D.s * 1 ≤ S * Z ^ 2 := Nat.mul_le_mul hsS (Nat.one_le_pow _ _ hZ1)
      omega
    have h2 : D.nS j * (6 * D.s + 8 * D.m ^ 2 + 4 * D.m + 9) ≤ (2 * Z ^ 2) * (27 * (S * Z ^ 2)) :=
      Nat.mul_le_mul hnS h1
    have h3 : (2 * Z ^ 2) * (27 * (S * Z ^ 2)) = 54 * (S * Z ^ 4) := by ring
    have h4 : S * Z ^ 4 ≤ S * Z ^ 7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hZ1 (by norm_num))
    omega
  have g3 : (t + 1) * (160 * (t + D.m + 1) ^ 6) ≤ 160 * (S * Z ^ 7) := by
    have hZt : t + D.m + 1 = Z := by omega
    rw [hZt]
    have h1 : (t + 1) * (160 * Z ^ 6) ≤ Z * (160 * Z ^ 6) := Nat.mul_le_mul_right _ (by omega)
    have h2 : Z * (160 * Z ^ 6) = 160 * Z ^ 7 := by ring
    have h3 : Z ^ 7 ≤ S * Z ^ 7 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have g4 : (t + 2) * 1 + (t + 1) * 3 + 1 ≤ 8 * (S * Z ^ 7) := by
    have h1 : Z ≤ Z ^ 7 := Nat.le_self_pow (by norm_num) Z
    have h3 : Z ^ 7 ≤ S * Z ^ 7 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have g6 : D.s * D.nM t * (6 * (t * D.m) + 4 * t + 11) ≤ 21 * (S * Z ^ 7) := by
    have h2 : 6 * (t * D.m) + 4 * t + 11 ≤ 21 * Z ^ 2 := by
      have a1 := prod_bd (e := 2) hZ1 htZ hm (by norm_num)
      have a2 : Z ≤ Z ^ 2 := Nat.le_self_pow (by norm_num) Z
      have a3 : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ hZ1
      omega
    have h3 : D.s * D.nM t * (6 * (t * D.m) + 4 * t + 11) ≤ (S * (1 * Z ^ 2)) * (21 * Z ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul hsS (by simpa using hnM)) h2
    have h4 : (S * (1 * Z ^ 2)) * (21 * Z ^ 2) = 21 * (S * Z ^ 4) := by ring
    have h5 : S * Z ^ 4 ≤ S * Z ^ 7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hZ1 (by norm_num))
    omega
  have g7 : D.s * (t + 1) * (2 * D.m + 10) + D.s * (2 * t + 3) + D.s * 3 ≤ 20 * (S * Z ^ 7) := by
    have h1 : D.s * (t + 1) * (2 * D.m + 10) ≤ S * Z * (12 * Z) :=
      Nat.mul_le_mul (Nat.mul_le_mul hsS (by omega)) (by omega)
    have h2 : D.s * (2 * t + 3) ≤ S * (3 * Z) := Nat.mul_le_mul hsS (by omega)
    have h3 : D.s * 3 ≤ S * (3 * Z) := Nat.mul_le_mul hsS (by omega)
    have h4 : S * Z * (12 * Z) = 12 * (S * Z ^ 2) := by ring
    have h5 : S * (3 * Z) = 3 * (S * Z ^ 1) := by ring
    have h6 : S * Z ^ 2 ≤ S * Z ^ 7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hZ1 (by norm_num))
    have h7 : S * Z ^ 1 ≤ S * Z ^ 7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hZ1 (by norm_num))
    omega
  omega

end Round

/-! ### The decoder of a grid point -/

section Lev

theorem letsSize_rdsB (o : ℕ) : ∀ j', letsSize (D.rdsB o j') ≤
    j' * (320 * (D.s + 1) * (D.L + D.m + 1) ^ 7)
  | 0 => by simp [rdsB, letsSize]
  | j + 1 => by
    rw [rdsB, letsSize_append, Nat.succ_mul]
    have h1 := letsSize_rdsB o j
    have h2 := D.letsSize_rdB j o (D.pdR o j) (D.oR0 o + D.oRd j)
    have h3 : (D.tt j + D.m + 1) ^ 7 ≤ (D.L + D.m + 1) ^ 7 :=
      Nat.pow_le_pow_left (by have := D.tt_le j; omega) 7
    have h4 : 320 * (D.s + 1) * (D.tt j + D.m + 1) ^ 7 ≤ 320 * (D.s + 1) * (D.L + D.m + 1) ^ 7 :=
      Nat.mul_le_mul_left _ h3
    omega

/-- **The size of the decoder of a grid point.** -/
theorem letsSize_Lev (pg o : ℕ) :
    letsSize (D.Lev pg o) ≤ 460 * ((D.s + 1) * (D.L + 1) * (D.L + D.m + 1) ^ 7) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = D.L + D.m + 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = D.s + 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = S * (D.L + 1) * Z ^ 7 := ⟨_, rfl⟩
  have hZ1 : 1 ≤ Z := by omega
  have hS1 : 1 ≤ S := by omega
  have goal_eq : (D.s + 1) * (D.L + 1) * (D.L + D.m + 1) ^ 7 = P := by rw [hP, hS, hZ]
  rw [goal_eq]
  unfold Lev
  simp only [letsSize_append]
  have e1 : letsSize (D.wvB pg) ≤ D.nW * 13 := letsSize_ofFn_le fun w => by
    simp [size_eqE, WExp.size]
  have e2 : letsSize D.d0B ≤ D.s * 1 := letsSize_ofFn_le fun _ => by simp [WExp.size]
  have e3 := D.letsSize_rdsB o (D.L + 1)
  have e4 : letsSize (D.finB pg o) ≤ (D.s + 1) + ((D.L + 1) * 9 + 1) + 20 +
      D.nW * (12 * D.s + 24) + (6 * D.nW + 22) + D.s * 10 := by
    unfold finB
    simp only [letsSize_append]
    have c1 : letsSize [sumF D.s fun i => var (D.pdR o (D.L + 1) + i),
        sumF (D.L + 1) fun v => eqE D.W (var (D.pSd o)) (cst (v : ℕ)),
        D.dvE (add (var pg) (var (D.pSd o))) D.es] = (D.s + 1) + ((D.L + 1) * 9 + 1) + 20 := by
      simp only [letsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [size_sumF_const (c := 0) (fun _ => rfl), size_sumF_const (c := 8) (fun _ => by
        simp [size_eqE, WExp.size]), size_dvE]
      simp [WExp.size]; ring
    have c2 : letsSize (D.cuB pg o) ≤ D.nW * (12 * D.s + 24) := letsSize_ofFn_le fun w => by
      rw [size_dvE]; simp only [WExp.size]
      rw [size_sumF_const (c := 2) (fun _ => by simp [WExp.size])]; omega
    have c3 : letsSize [eqE D.W (add (add (sub (cst 1) (var (D.pLe o))) (sub (cst 1) (var (D.pC0 o))))
        (sumF D.nW fun w => sub (cst 1) (var (D.oCu o + w)))) (cst 0)] = 6 * D.nW + 22 := by
      simp only [letsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [size_eqE]; simp only [WExp.size]
      rw [size_sumF_const (c := 2) (fun _ => by simp [WExp.size])]; ring
    have c4 : letsSize (List.ofFn fun i : Fin D.s =>
        sub (cst 1) (eqE D.W (var (D.pdR o (D.L + 1) + i)) (cst 0))) ≤ D.s * 10 :=
      letsSize_ofFn_le fun i => by simp [size_eqE, WExp.size]
    omega
  -- the bounds
  have hP1 : 1 ≤ P := by
    rw [hP]
    calc 1 = 1 * 1 * 1 := by ring
      _ ≤ S * (D.L + 1) * Z ^ 7 := Nat.mul_le_mul (Nat.mul_le_mul hS1 (by omega))
        (Nat.one_le_pow _ _ hZ1)
  have hSP : S ≤ P := by
    rw [hP]; calc S = S * 1 * 1 := by ring
      _ ≤ S * (D.L + 1) * Z ^ 7 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
        (Nat.one_le_pow _ _ hZ1)
  have hLP : D.L + 1 ≤ P := by
    rw [hP]; calc D.L + 1 = 1 * (D.L + 1) * 1 := by ring
      _ ≤ S * (D.L + 1) * Z ^ 7 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hS1)
        (Nat.one_le_pow _ _ hZ1)
  have hSZ2 : S * Z ^ 2 ≤ P := by
    rw [hP]; calc S * Z ^ 2 = S * 1 * Z ^ 2 := by ring
      _ ≤ S * (D.L + 1) * Z ^ 7 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
        (Nat.pow_le_pow_right hZ1 (by norm_num))
  have hnW : D.nW ≤ Z ^ 2 := by
    have := prod_bd (e := 2) hZ1 (pw1 (show D.L ≤ Z by omega)) (pw1 (show D.m ≤ Z by omega))
      (by norm_num)
    simpa using this
  have hZS : Z ^ 2 ≤ S * Z ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have q4 : D.nW * (12 * D.s + 24) ≤ 36 * (S * Z ^ 2) := by
    have : D.nW * (12 * D.s + 24) ≤ Z ^ 2 * (36 * S) := Nat.mul_le_mul hnW (by omega)
    have e : Z ^ 2 * (36 * S) = 36 * (S * Z ^ 2) := by ring
    omega
  have e3' : (D.L + 1) * (320 * (D.s + 1) * (D.L + D.m + 1) ^ 7) = 320 * P := by
    rw [hP, hS, hZ]; ring
  omega

end Lev

end DPar

end DecC

end Refined

end LinearQuerySynthesis
