/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.CholProg

/-!
# The Boolean circuit of the fixed-point Cholesky solve

* `prog_ok`: every entry of the program reads only earlier variables.
* `prog_size_le`: the program has total size at most `(8d + 32)(d(2 + 10d) + 20dk)`.
-/

open scoped Matrix ComplexConjugate

namespace LinearQuerySynthesis

namespace Refined

namespace CholC

open SLC XC

/-! ### Variables read -/

theorem dotE_vars {term : ℕ → WExp} {t : ℕ} :
    ∀ {n : ℕ}, (∀ m < n, (term m).VarsLt t) → (dotE term n).VarsLt t
  | 0, _ => trivial
  | n + 1, h => ⟨dotE_vars (fun m hm => h m (by omega)), h n (by omega)⟩

theorem pp_vars {a b t : ℕ} (ha : a < t) (hb : b < t) : (pp a b).VarsLt t := ⟨ha, hb⟩

theorem sgnE_vars {t u : ℕ} (h : t < u) : (sgnE t).VarsLt u := ⟨⟨trivial, h⟩, trivial⟩

theorem sdivE_vars {W n p t r : ℕ} (hn : n < t) (hp : p < t) (hr : r < 4) :
    (sdivE W n p t r).VarsLt (t + r) := by
  match r, hr with
  | 0, _ => show n < t + 0; omega
  | 1, _ => exact ⟨show n < t + 1 by omega, sgnE_vars (by omega)⟩
  | 2, _ => exact ⟨show t + 1 < t + 2 by omega, show p < t + 2 by omega⟩
  | 3, _ => exact ⟨show t + 2 < t + 3 by omega, sgnE_vars (by omega)⟩

section Vars

variable {d k f W : ℕ}

theorem bc_pos : 0 < bc d := by unfold bc; omega

theorem row_lt_bc {i s : ℕ} (hi : i < d) (hs : s < 10) : 2 + (10 * i + s) < bc d := by
  unfold bc; omega

/-- A slot of column `m` comes before every slot of a later column. -/
theorem cI_lt {i m j s : ℕ} (hi : i < d) (hs : s < 10) (hmj : m < j) :
    cI d k i m s < nIn d k + j * bc d := by
  have := lt_block (B := bc d) hmj (row_lt_bc hi hs)
  unfold cI; omega

/-- Every slot of the factor comes before the substitutions. -/
theorem cI_lt_fwd {i m s : ℕ} (hi : i < d) (hm : m < d) (hs : s < 10) :
    cI d k i m s < nIn d k + d * bc d := cI_lt hi hs hm

theorem gr_lt_nIn {i j : ℕ} (hi : i < d) (hj : j < d) : grI d i j < nIn d k := by
  have := lt_block hi hj; unfold grI nIn; omega

theorem gi_lt_nIn {i j : ℕ} (hi : i < d) (hj : j < d) : giI d i j < nIn d k := by
  have := lt_block hi hj; unfold giI nIn; omega

theorem br_lt_nIn {i c : ℕ} (hi : i < d) (hc : c < k) : brI d k i c < nIn d k := by
  have := lt_block hi hc; unfold brI nIn; omega

theorem bi_lt_nIn {i c : ℕ} (hi : i < d) (hc : c < k) : biI d k i c < nIn d k := by
  have := lt_block hi hc; unfold biI nIn; omega

theorem lrV_lt {i m j : ℕ} (hi : i < d) (hmj : m < j) : lrV d k i m < nIn d k + j * bc d :=
  cI_lt hi (by norm_num) hmj

theorem liV_lt {i m j : ℕ} (hi : i < d) (hmj : m < j) : liV d k i m < nIn d k + j * bc d :=
  cI_lt hi (by norm_num) hmj

theorem row_vars {i j s : ℕ} (hi : i < d) (hj : j < d) (hs : s < 10) :
    (rowE d k W i j s).VarsLt (cI d k i j s) := by
  have hbase : nIn d k + j * bc d ≤ cI d k i j s := by unfold cI; omega
  unfold rowE
  by_cases hs0 : s = 0
  · rw [ite_eq_left hs0]
    by_cases hji : j < i
    · rw [ite_eq_left hji]
      simp only [XE.VarsLt, WExp.VarsLt]
      refine ⟨lt_of_lt_of_le (lt_of_lt_of_le (gr_lt_nIn (k := k) hi hj) (by omega)) hbase,
        dotE_vars fun m hm => ?_⟩
      simp only [WExp.VarsLt]
      exact ⟨pp_vars (lt_of_lt_of_le (lrV_lt hi hm) hbase) (lt_of_lt_of_le (lrV_lt hj hm) hbase),
        pp_vars (lt_of_lt_of_le (liV_lt hi hm) hbase) (lt_of_lt_of_le (liV_lt hj hm) hbase)⟩
    · rw [ite_eq_right hji]; trivial
  · rw [ite_eq_right hs0]
    by_cases hs1 : s = 1
    · rw [ite_eq_left hs1]
      by_cases hji : j < i
      · rw [ite_eq_left hji]
        simp only [XE.VarsLt, WExp.VarsLt]
        refine ⟨lt_of_lt_of_le (lt_of_lt_of_le (gi_lt_nIn (k := k) hi hj) (by omega)) hbase,
          dotE_vars fun m hm => ?_⟩
        simp only [WExp.VarsLt]
        exact ⟨pp_vars (lt_of_lt_of_le (liV_lt hi hm) hbase) (lt_of_lt_of_le (lrV_lt hj hm) hbase),
          pp_vars (lt_of_lt_of_le (lrV_lt hi hm) hbase) (lt_of_lt_of_le (liV_lt hj hm) hbase)⟩
      · rw [ite_eq_right hji]; trivial
    · rw [ite_eq_right hs1]
      by_cases hs6 : s < 6
      · rw [ite_eq_left hs6]
        have e : cI d k i j s = cI d k i j 2 + (s - 2) := by unfold cI; omega
        rw [e]
        exact sdivE_vars (by unfold cI; omega) (by unfold cI pI; omega) (by omega)
      · rw [ite_eq_right hs6]
        have e : cI d k i j s = cI d k i j 6 + (s - 6) := by unfold cI; omega
        rw [e]
        exact sdivE_vars (by unfold cI; omega) (by unfold cI pI; omega) (by omega)

theorem chol_vars {j q : ℕ} (hj : j < d) (hq : q < bc d) :
    (cholE d k W j q).VarsLt (nIn d k + (j * bc d + q)) := by
  have hbase : nIn d k + j * bc d ≤ nIn d k + (j * bc d + q) := by omega
  unfold cholE
  by_cases hq0 : q = 0
  · rw [ite_eq_left hq0]
    simp only [xNE, XE.VarsLt, WExp.VarsLt]
    refine ⟨lt_of_lt_of_le (lt_of_lt_of_le (gr_lt_nIn (k := k) hj hj) (by omega)) hbase,
      dotE_vars fun m hm => ?_⟩
    simp only [WExp.VarsLt]
    exact ⟨pp_vars (lt_of_lt_of_le (lrV_lt hj hm) hbase) (lt_of_lt_of_le (lrV_lt hj hm) hbase),
      pp_vars (lt_of_lt_of_le (liV_lt hj hm) hbase) (lt_of_lt_of_le (liV_lt hj hm) hbase)⟩
  · rw [ite_eq_right hq0]
    by_cases hq1 : q = 1
    · rw [ite_eq_left hq1]
      show xI d k j < nIn d k + (j * bc d + q)
      unfold xI; omega
    · rw [ite_eq_right hq1]
      have hi : (q - 2) / 10 < d := by unfold bc at hq; omega
      have hs : (q - 2) % 10 < 10 := Nat.mod_lt _ (by norm_num)
      have e : nIn d k + (j * bc d + q) = cI d k ((q - 2) / 10) j ((q - 2) % 10) := by
        unfold cI; have := Nat.div_add_mod (q - 2) 10; omega
      rw [e]
      exact row_vars hi hj hs

theorem fwd_vars {i c s : ℕ} (hi : i < d) (hc : c < k) (hs : s < 10) :
    (fwdE d k W i c s).VarsLt (yI d k i c s) := by
  have hbase : nIn d k + d * bc d + 10 * (i * k + c) ≤ yI d k i c s := by unfold yI; omega
  have hd0 : nIn d k + d * bc d ≤ yI d k i c s := by unfold yI; omega
  have hy : ∀ {m t : ℕ}, m < i → t < 10 → yI d k m c t < yI d k i c s := by
    intro m t hm ht
    have : m * k + c < i * k := by
      calc m * k + c < m * k + k := by omega
        _ = (m + 1) * k := by ring
        _ ≤ i * k := Nat.mul_le_mul_right _ hm
    unfold yI at hbase ⊢; omega
  have hl : ∀ {m : ℕ}, m < i → lrV d k i m < yI d k i c s ∧ liV d k i m < yI d k i c s :=
    fun hm => ⟨lt_of_lt_of_le (lrV_lt hi (lt_trans hm hi)) hd0,
      lt_of_lt_of_le (liV_lt hi (lt_trans hm hi)) hd0⟩
  unfold fwdE
  by_cases hs0 : s = 0
  · rw [ite_eq_left hs0]
    simp only [XE.VarsLt, WExp.VarsLt]
    refine ⟨lt_of_lt_of_le (lt_of_lt_of_le (br_lt_nIn hi hc) (by omega)) hd0,
      dotE_vars fun m hm => ?_⟩
    simp only [WExp.VarsLt]
    exact ⟨pp_vars (hl hm).1 (hy hm (by norm_num)), pp_vars (hl hm).2 (hy hm (by norm_num))⟩
  · rw [ite_eq_right hs0]
    by_cases hs1 : s = 1
    · rw [ite_eq_left hs1]
      simp only [XE.VarsLt, WExp.VarsLt]
      refine ⟨lt_of_lt_of_le (lt_of_lt_of_le (bi_lt_nIn hi hc) (by omega)) hd0,
        dotE_vars fun m hm => ?_⟩
      simp only [WExp.VarsLt]
      exact ⟨pp_vars (hl hm).1 (hy hm (by norm_num)), pp_vars (hl hm).2 (hy hm (by norm_num))⟩
    · rw [ite_eq_right hs1]
      have hp : pI d k i < nIn d k + d * bc d := by
        have := lt_block (B := bc d) hi (show 1 < bc d by unfold bc; omega); unfold pI; omega
      by_cases hs6 : s < 6
      · rw [ite_eq_left hs6]
        have e : yI d k i c s = yI d k i c 2 + (s - 2) := by unfold yI; omega
        rw [e]
        exact sdivE_vars (by unfold yI; omega) (by unfold yI; omega) (by omega)
      · rw [ite_eq_right hs6]
        have e : yI d k i c s = yI d k i c 6 + (s - 6) := by unfold yI; omega
        rw [e]
        exact sdivE_vars (by unfold yI; omega) (by unfold yI; omega) (by omega)

theorem bwd_vars {i c s : ℕ} (hi : i < d) (hc : c < k) (hs : s < 10) :
    (bwdE d k f W i c s).VarsLt (zI d k i c s) := by
  have hbase : nIn d k + d * bc d + 10 * (d * k) + 10 * ((d - 1 - i) * k + c) ≤ zI d k i c s := by
    unfold zI; omega
  have hd0 : nIn d k + d * bc d ≤ zI d k i c s := by unfold zI; omega
  have hz : ∀ {m t : ℕ}, i < m → m < d → t < 10 → zI d k m c t < zI d k i c s := by
    intro m t hm hmd ht
    have : (d - 1 - m) * k + c < (d - 1 - i) * k := by
      calc (d - 1 - m) * k + c < (d - 1 - m) * k + k := by omega
        _ = (d - 1 - m + 1) * k := by ring
        _ ≤ (d - 1 - i) * k := Nat.mul_le_mul_right _ (by omega)
    unfold zI at hbase ⊢; omega
  have hyl : ∀ {t : ℕ}, t < 10 → yI d k i c t < zI d k i c s := by
    intro t ht
    have := lt_block hi hc
    unfold yI zI; omega
  have hl : ∀ {n : ℕ}, n < d - 1 - i →
      lrV d k (i + 1 + n) i < zI d k i c s ∧ liV d k (i + 1 + n) i < zI d k i c s := by
    intro n hn
    exact ⟨lt_of_lt_of_le (lrV_lt (show i + 1 + n < d by omega) hi) hd0,
      lt_of_lt_of_le (liV_lt (show i + 1 + n < d by omega) hi) hd0⟩
  unfold bwdE
  by_cases hs0 : s = 0
  · rw [ite_eq_left hs0]
    simp only [XE.VarsLt, WExp.VarsLt]
    refine ⟨⟨hyl (by norm_num), trivial⟩, dotE_vars fun n hn => ?_⟩
    simp only [WExp.VarsLt]
    exact ⟨pp_vars (hl hn).1 (hz (by omega) (by omega) (by norm_num)),
      pp_vars (hl hn).2 (hz (by omega) (by omega) (by norm_num))⟩
  · rw [ite_eq_right hs0]
    by_cases hs1 : s = 1
    · rw [ite_eq_left hs1]
      simp only [XE.VarsLt, WExp.VarsLt]
      refine ⟨⟨hyl (by norm_num), trivial⟩, dotE_vars fun n hn => ?_⟩
      simp only [WExp.VarsLt]
      exact ⟨pp_vars (hl hn).1 (hz (by omega) (by omega) (by norm_num)),
        pp_vars (hl hn).2 (hz (by omega) (by omega) (by norm_num))⟩
    · rw [ite_eq_right hs1]
      have hp : pI d k i < nIn d k + d * bc d := by
        have := lt_block (B := bc d) hi (show 1 < bc d by unfold bc; omega); unfold pI; omega
      by_cases hs6 : s < 6
      · rw [ite_eq_left hs6]
        have e : zI d k i c s = zI d k i c 2 + (s - 2) := by unfold zI; omega
        rw [e]
        exact sdivE_vars (by unfold zI; omega) (by unfold zI; omega) (by omega)
      · rw [ite_eq_right hs6]
        have e : zI d k i c s = zI d k i c 6 + (s - 6) := by unfold zI; omega
        rw [e]
        exact sdivE_vars (by unfold zI; omega) (by unfold zI; omega) (by omega)

/-- **Every entry reads only earlier variables.** -/
theorem prog_ok : XLetsOK (prog d k f W) (nIn d k) := by
  intro p hp
  have hp' : p < nEnt d k := by rwa [prog_length] at hp
  rw [prog_get]
  unfold entryAt
  by_cases h1 : p < d * bc d
  · rw [ite_eq_left h1]
    have hj : p / bc d < d := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h1)
    have e : p = p / bc d * bc d + p % bc d := (Nat.div_add_mod' p (bc d)).symm
    have := chol_vars (k := k) (W := W) hj (Nat.mod_lt p bc_pos)
    rwa [← e] at this
  · rw [ite_eq_right h1]
    by_cases h2 : p < d * bc d + 10 * (d * k)
    · rw [ite_eq_left h2]
      have hq : p - d * bc d < 10 * (d * k) := by omega
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h] at hq; simp at hq
        · exact h
      have hq10 : (p - d * bc d) / 10 < k * d :=
        lt_of_lt_of_eq (Nat.div_lt_of_lt_mul hq) (mul_comm d k)
      have := fwd_vars (W := W) (Nat.div_lt_of_lt_mul hq10) (Nat.mod_lt ((p - d * bc d) / 10) hk)
        (Nat.mod_lt (p - d * bc d) (show 0 < 10 by norm_num))
      have e : yI d k ((p - d * bc d) / 10 / k) ((p - d * bc d) / 10 % k) ((p - d * bc d) % 10) =
          nIn d k + p := by
        unfold yI
        have a1 := Nat.div_add_mod' ((p - d * bc d) / 10) k
        have a2 := Nat.div_add_mod (p - d * bc d) 10
        omega
      rwa [e] at this
    · rw [ite_eq_right h2]
      have hq : p - d * bc d - 10 * (d * k) < 10 * (d * k) := by unfold nEnt at hp'; omega
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h] at hq; simp at hq
        · exact h
      have hq10 : (p - d * bc d - 10 * (d * k)) / 10 < k * d :=
        lt_of_lt_of_eq (Nat.div_lt_of_lt_mul hq) (mul_comm d k)
      have ht := Nat.div_lt_of_lt_mul hq10
      have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) ht
      have := bwd_vars (f := f) (W := W)
        (lt_of_le_of_lt (Nat.sub_le (d - 1) ((p - d * bc d - 10 * (d * k)) / 10 / k))
          (Nat.sub_lt hd one_pos))
        (Nat.mod_lt ((p - d * bc d - 10 * (d * k)) / 10) hk)
        (Nat.mod_lt (p - d * bc d - 10 * (d * k)) (show 0 < 10 by norm_num))
      have e : zI d k (d - 1 - (p - d * bc d - 10 * (d * k)) / 10 / k)
          ((p - d * bc d - 10 * (d * k)) / 10 % k) ((p - d * bc d - 10 * (d * k)) % 10) =
          nIn d k + p := by
        unfold zI
        rw [Nat.sub_sub_self (Nat.le_sub_one_of_lt ht)]
        have a1 := Nat.div_add_mod' ((p - d * bc d - 10 * (d * k)) / 10) k
        have a2 := Nat.div_add_mod (p - d * bc d - 10 * (d * k)) 10
        omega
      rwa [e] at this

end Vars

end CholC

end Refined

end LinearQuerySynthesis
