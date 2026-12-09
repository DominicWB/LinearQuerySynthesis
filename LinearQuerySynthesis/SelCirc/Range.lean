/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.SelCirc.Stage

/-!
# The word width of the stage circuit

Every value of the stage program is at most `g = G + D_X` (`all_bounded`). The static bound
`magU g e` of an expression (every variable at most `g`, every leaf counted at least `1`) bounds
every subexpression (`magOK_of_magU`); for the expressions of the program it is at most
`M = 16 (d + s + 1)² (g + 1)³`, except inside the constant divisions, which stay below
`2^{5E₁ + 3}` (`magU_exprAt`). Hence, with `M < 2^{E₁}` and `W = 5E₁ + 4`, every subexpression
value lies in the range of `W`-bit two's complement (`lets_in`), the hypothesis of the circuit
compiler `letCirc_spec`.
-/

namespace LinearQuerySynthesis

namespace SLC

namespace WExp

/-- The static bound with every variable at most `g` and every leaf counted at least `1`. -/
def magU (g : ℕ) : WExp → ℕ
  | var _ => g
  | cst c => max c.natAbs 1
  | add a b => magU g a + magU g b
  | sub a b => magU g a + magU g b
  | mul a b => magU g a * magU g b
  | sar a _ => magU g a

theorem one_le_magU {g : ℕ} (hg : 1 ≤ g) : ∀ e : WExp, 1 ≤ magU g e
  | var _ => hg
  | cst _ => le_max_right _ _
  | add a b => by simp only [magU]; have := one_le_magU hg a; omega
  | sub a b => by simp only [magU]; have := one_le_magU hg a; omega
  | mul a b => by
    simp only [magU]
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := one_le_magU hg a; omega)
      (by have := one_le_magU hg b; omega))
  | sar a _ => one_le_magU hg a

theorem mag_le_magU (g : ℕ) : ∀ e : WExp, mag (fun _ => g) e ≤ magU g e
  | var _ => le_rfl
  | cst _ => le_max_left _ _
  | add a b => Nat.add_le_add (mag_le_magU g a) (mag_le_magU g b)
  | sub a b => Nat.add_le_add (mag_le_magU g a) (mag_le_magU g b)
  | mul a b => Nat.mul_le_mul (mag_le_magU g a) (mag_le_magU g b)
  | sar a _ => mag_le_magU g a

/-- **A static bound on the root bounds every node.** -/
theorem magOK_of_magU {g W : ℕ} (hg : 1 ≤ g) :
    ∀ e : WExp, magU g e < 2 ^ (W - 1) → MagOK (fun _ => g) W e
  | var _, h => h
  | cst _, h => lt_of_le_of_lt (le_max_left _ _) h
  | add a b, h => by
    simp only [magU] at h
    exact ⟨magOK_of_magU hg a (by omega), magOK_of_magU hg b (by omega),
      lt_of_le_of_lt (Nat.add_le_add (mag_le_magU g a) (mag_le_magU g b)) h⟩
  | sub a b, h => by
    simp only [magU] at h
    exact ⟨magOK_of_magU hg a (by omega), magOK_of_magU hg b (by omega),
      lt_of_le_of_lt (Nat.add_le_add (mag_le_magU g a) (mag_le_magU g b)) h⟩
  | mul a b, h => by
    simp only [magU] at h
    have ha := one_le_magU hg a
    have hb := one_le_magU hg b
    exact ⟨magOK_of_magU hg a (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hb) h),
      magOK_of_magU hg b (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) h),
      lt_of_le_of_lt (Nat.mul_le_mul (mag_le_magU g a) (mag_le_magU g b)) h⟩
  | sar a _, h => magOK_of_magU hg a h

theorem magU_sumE (g : ℕ) : ∀ l : List WExp, magU g (sumE l) = (l.map (magU g)).sum + 1
  | [] => rfl
  | e :: es => by simp only [sumE, magU, magU_sumE g es, List.map_cons, List.sum_cons]; omega

theorem magU_sumE_range (g : ℕ) {m c : ℕ} {f : ℕ → WExp} (h : ∀ i < m, magU g (f i) ≤ c) :
    magU g (sumE ((List.range m).map f)) ≤ m * c + 1 := by
  rw [magU_sumE, List.map_map]
  have : ((List.range m).map (magU g ∘ f)).sum ≤ m * c := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      have h1 := ih (fun i hi => h i (by omega))
      have h2 := h m (by omega)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp]
      rw [Nat.succ_mul]
      omega
  omega

theorem magU_geZ (g W : ℕ) (e : WExp) : magU g (geZ W e) = 1 + magU g e := by
  simp [geZ, magU]

theorem magU_divE (g : ℕ) (e : WExp) (m o t : ℕ) :
    magU g (divE e m o t) = (magU g e + max (o * m) 1) * max ((2 ^ t + m - 1) / m) 1 +
      max o 1 := by
  simp only [divE, magU, Int.natAbs_natCast]

theorem magic_le (m t : ℕ) : max ((2 ^ t + m - 1) / m) 1 ≤ 2 ^ t := by
  have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [h1]
  · refine max_le ?_ h1
    rw [Nat.div_le_iff_le_mul_add_pred hm]
    have : 2 ^ t ≤ m * 2 ^ t := Nat.le_mul_of_pos_left _ hm
    omega

end WExp

end SLC

namespace SelC

open SLC SLC.WExp Exec

namespace Par

variable (P : Par)

/-- The bound on all values of the program. -/
def g : ℕ := P.G + P.DX

/-- The static bound of the expressions outside the constant divisions. -/
def Mb : ℕ := 32 * ((P.n + P.s + 1) ^ 2 * (P.g + 1) ^ 3)

/-- **The word sizes**: `M < 2^{E₁}` and `W = 5E₁ + 4`. -/
structure Ranges : Prop where
  hMb : P.Mb < 2 ^ P.E1
  hW : P.W = 5 * P.E1 + 4

theorem magU_cmulE (g p a b c d : ℕ) :
    magU g (cmulE p (var a) (var b) (var c) (var d)) = g * g + g * g := by
  unfold cmulE; split_ifs <;> rfl

theorem magU_prodE (g s : ℕ) (A B : ℕ → ℕ → ℕ → ℕ) (a c p : ℕ) :
    magU g (prodE s A B a c p) ≤ s * (g * g + g * g) + 1 :=
  magU_sumE_range g fun _i _ => le_of_eq (magU_cmulE g p _ _ _ _)

theorem g_ge (hG : 1 ≤ P.G) : 1 ≤ P.g ∧ P.DX ≤ P.g ∧ P.G ≤ P.g := by
  unfold g; omega

theorem magU_gramTerm (g p a b c d : ℕ) :
    magU g (gramTerm p (var a) (var b) (var c) (var d)) = g * g + g * g := by
  unfold gramTerm; split_ifs <;> rfl

theorem magU_wTerm (g p a b c d : ℕ) :
    magU g (wTerm p (var a) (var b) (var c) (var d)) = g * g + g * g := by
  unfold wTerm; split_ifs <;> rfl

section Bounds

variable {P}

/-- The two factors of `M`. -/
theorem basic :
    P.n ≤ (P.n + P.s + 1) ^ 2 ∧ P.s ≤ (P.n + P.s + 1) ^ 2 ∧ 1 ≤ (P.n + P.s + 1) ^ 2 ∧
      P.n * P.n ≤ (P.n + P.s + 1) ^ 2 ∧ P.s * P.s ≤ (P.n + P.s + 1) ^ 2 ∧
      P.g ≤ (P.g + 1) ^ 3 ∧ P.g * P.g ≤ (P.g + 1) ^ 3 ∧ P.g * P.g * P.g ≤ (P.g + 1) ^ 3 ∧
      1 ≤ (P.g + 1) ^ 3 := by
  have hN : P.n + P.s + 1 ≤ (P.n + P.s + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  have hG : P.g + 1 ≤ (P.g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  refine ⟨by omega, by omega, by omega, ?_, ?_, by omega, ?_, ?_, by omega⟩
  · rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  · rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  · have : P.g * P.g ≤ (P.g + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (P.g + 1) ^ 2 ≤ (P.g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  · rw [show P.g * P.g * P.g = P.g ^ 3 by ring]
    exact Nat.pow_le_pow_left (by omega) 3

theorem mono {x y : ℕ} (hx : x ≤ (P.n + P.s + 1) ^ 2) (hy : y ≤ (P.g + 1) ^ 3) :
    x * y ≤ (P.n + P.s + 1) ^ 2 * (P.g + 1) ^ 3 := Nat.mul_le_mul hx hy

theorem magU_tE (j a c p : ℕ) : magU P.g (P.tE j a c p) ≤ P.Mb := by
  have h := magU_sumE_range (m := P.n) (c := P.g * (P.g * P.g + P.g * P.g)) P.g
    (f := fun r => mul (var (P.uIn j r)) (gramTerm p (var (P.xI r a 0)) (var (P.xI r a 1))
      (var (P.xI r c 0)) (var (P.xI r c 1)))) fun r _ => by
        simp only [magU]; rw [magU_gramTerm]
  obtain ⟨b1, b2, b3, b4, b5, c1, c2, c3, c4⟩ := (basic (P := P))
  have m1 := mono b1 c3
  have m2 := mono b3 c4
  have e : P.n * (P.g * (P.g * P.g + P.g * P.g)) = 2 * (P.n * (P.g * P.g * P.g)) := by ring
  unfold Mb Par.tE
  omega

theorem magU_eE {j z a c p : ℕ} (hj : j < P.s) (hz : z < 2) : magU P.g (P.eE j z a c p) ≤ P.Mb := by
  obtain ⟨b1, b2, b3, b4, b5, c1, c2, c3, c4⟩ := (basic (P := P))
  have hG := (g_ge P (by unfold G; omega))
  have hD : P.DX * P.DX ≤ P.g * P.g := Nat.mul_le_mul hG.2.1 hG.2.1
  simp only [eE, magU, Int.natAbs_natCast]
  have h1 : (dlt a c p * P.eC j z).natAbs ≤ (P.n + 8 * P.s + 4) * (P.g * P.g) := by
    rw [Int.natAbs_mul]
    have hd : (dlt a c p).natAbs ≤ 1 := by unfold dlt; split_ifs <;> simp
    have he : (P.eC j z).natAbs ≤ (P.n + 8 * P.s + 4) * (P.g * P.g) := by
      unfold eC
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      refine Nat.mul_le_mul ?_ hD
      omega
    calc _ ≤ 1 * ((P.n + 8 * P.s + 4) * (P.g * P.g)) := Nat.mul_le_mul hd he
      _ = _ := one_mul _
  have m1 := mono b1 c2
  have m2 := mono b2 c2
  have m3 := mono b3 c2
  have m4 := mono b1 c1
  have m5 := mono b3 c1
  have m6 := mono b3 c4
  have e : (P.n + 8 * P.s + 4) * (P.g * P.g) = P.n * (P.g * P.g) + 8 * (P.s * (P.g * P.g)) +
      4 * (1 * (P.g * P.g)) := by ring
  have e2 : max P.n 1 * P.g ≤ P.n * P.g + 1 * P.g := by
    rcases Nat.eq_zero_or_pos P.n with h | h
    · simp [h]
    · rw [max_eq_left h]; omega
  have e3 : max (dlt a c p * P.eC j z).natAbs 1 ≤ (dlt a c p * P.eC j z).natAbs + 1 * 1 := by
    omega
  unfold Mb
  omega

theorem magU_nE_late {j z k w a c p : ℕ} (hk : ¬ k ≤ 1) : magU P.g (P.nE j z k w a c p) ≤ P.Mb := by
  obtain ⟨b1, b2, b3, b4, b5, c1, c2, c3, c4⟩ := (basic (P := P))
  have hp1 := magU_prodE P.g P.s (P.nI j z (k - 1) 0) (P.nI j z (k - 1) 0) a c p
  have hp2 := magU_prodE P.g P.s (P.nI j z (k - 1) 0) (P.nI j z (k - 1) 1) a c p
  have m1 := mono b2 c2
  have m2 := mono b3 c4
  have m3 := mono b3 c1
  have e : P.s * (P.g * P.g + P.g * P.g) = 2 * (P.s * (P.g * P.g)) := by ring
  unfold Par.nE
  rw [ite_eq_right hk]
  split_ifs
  · simp only [magU]; unfold Mb; omega
  · simp only [magU]; unfold Mb; omega

theorem magU_r2E {j a c p : ℕ} : magU P.g (P.r2E j a c p) ≤ P.Mb := by
  obtain ⟨b1, b2, b3, b4, b5, c1, c2, c3, c4⟩ := (basic (P := P))
  have hp := magU_prodE P.g P.s (P.nI j 1 P.K 1) (P.nI j 1 P.K 1) a c p
  have m1 := mono b2 c2
  have m2 := mono b3 c4
  have e : P.s * (P.g * P.g + P.g * P.g) = 2 * (P.s * (P.g * P.g)) := by ring
  unfold Par.r2E Mb; omega

theorem magU_bE {j : ℕ} : magU P.g (P.bE j) ≤ P.Mb := by
  obtain ⟨b1, b2, b3, b4, b5, c1, c2, c3, c4⟩ := (basic (P := P))
  have h1 := magU_sumE_range (m := P.s) (c := P.g) P.g
    (f := fun a => var (P.nI j 0 P.K 1 a a 0)) fun _ _ => le_rfl
  have h2 := magU_sumE_range (m := P.s) (c := P.g) P.g
    (f := fun a => var (P.nI j 1 P.K 1 a a 0)) fun _ _ => le_rfl
  have m1 := mono b2 c1
  have m2 := mono b3 c4
  unfold Par.bE Mb
  simp only [magU]
  omega

theorem magU_wE {j z r a p : ℕ} : magU P.g (P.wE j z r a p) ≤ P.Mb := by
  obtain ⟨b1, b2, b3, b4, b5, c1, c2, c3, c4⟩ := (basic (P := P))
  have h := magU_sumE_range (m := P.s) (c := P.g * P.g + P.g * P.g) P.g
    (f := fun c => wTerm p (var (P.mOf j z a c 0)) (var (P.mOf j z a c 1)) (var (P.xI r c 0))
      (var (P.xI r c 1))) fun _ _ => le_of_eq (magU_wTerm _ _ _ _ _ _)
  have m1 := mono b2 c2
  have m2 := mono b3 c4
  have e : P.s * (P.g * P.g + P.g * P.g) = 2 * (P.s * (P.g * P.g)) := by ring
  unfold Par.wE Mb; omega

theorem magU_qE {j z r : ℕ} : magU P.g (P.qE j z r) ≤ P.Mb := by
  obtain ⟨b1, b2, b3, b4, b5, c1, c2, c3, c4⟩ := (basic (P := P))
  have h := magU_sumE_range (m := P.s) (c := P.g * P.g + P.g * P.g) P.g
    (f := fun a => sub (mul (var (P.xI r a 0)) (var (P.wI j z r a 0)))
      (mul (var (P.xI r a 1)) (var (P.wI j z r a 1)))) fun _ _ => le_rfl
  have m1 := mono b2 c2
  have m2 := mono b3 c4
  have e : P.s * (P.g * P.g + P.g * P.g) = 2 * (P.s * (P.g * P.g)) := by ring
  unfold Par.qE Mb; omega

theorem magU_accE {j r : ℕ} (hc3 : 3 * (P.DX * P.DX) * 2 ^ P.b ≤ 3 * P.g) (hg : 1 ≤ P.g) :
    magU P.g (P.accE j r) ≤ P.Mb := by
  obtain ⟨b1, b2, b3, b4, b5, c1, c2, c3, c4⟩ := (basic (P := P))
  have hm : max (((3 * (P.DX * P.DX) * 2 ^ P.b : ℕ) : ℤ).natAbs) 1 ≤ 3 * P.g := by
    rw [Int.natAbs_natCast]; exact max_le hc3 (by omega)
  have h4 : max (Int.natAbs 4) 1 = 4 := rfl
  have h1 : max (Int.natAbs 1) 1 = 1 := rfl
  have ht : magU P.g (P.testE j r) ≤ 7 * (P.g * P.g) + 4 * P.g + 1 := by
    simp only [Par.testE, magU]
    rw [h4, h1]
    have := Nat.mul_le_mul_right P.g hm
    nlinarith
  have ha : magU P.g (P.accE j r) ≤ 7 * (P.g * P.g * P.g) + 11 * (P.g * P.g) + 6 * P.g + 2 := by
    simp only [Par.accE, magU, magU_geZ]
    rw [h1]
    have : (1 + P.g) * (1 + magU P.g (P.testE j r)) ≤
        (1 + P.g) * (1 + (7 * (P.g * P.g) + 4 * P.g + 1)) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have m1 := mono b3 c3
  have m2 := mono b3 c2
  have m3 := mono b3 c1
  have m4 := mono b3 c4
  unfold Mb; omega

theorem magU_hE {j r : ℕ} (hr : r < P.n) : magU P.g (P.hE j r) ≤ P.Mb := by
  obtain ⟨b1, b2, b3, b4, b5, c1, c2, c3, c4⟩ := (basic (P := P))
  have h := magU_sumE_range (m := r) (c := P.g) P.g
    (f := fun r' => var (P.accI j r')) fun _ _ => le_rfl
  have h1 : max (Int.natAbs 0) 1 = 1 := rfl
  have hb : magU P.g (P.hE j r) ≤ P.n * (P.g * P.g) + 3 * P.g := by
    simp only [Par.hE, magU, magU_geZ]
    rw [h1]
    have : r * P.g ≤ P.n * P.g := Nat.mul_le_mul_right _ hr.le
    have h2 : P.g * (1 + (1 + magU P.g (sumE ((List.range r).map fun r' => var (P.accI j r'))))) ≤
        P.g * (1 + (1 + (P.n * P.g + 1))) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have m1 := mono b1 c2
  have m2 := mono b3 c1
  unfold Mb; omega

theorem magU_idxE {j : ℕ} : magU P.g (P.idxE j) ≤ P.Mb := by
  obtain ⟨b1, b2, b3, b4, b5, c1, c2, c3, c4⟩ := (basic (P := P))
  have h := magU_sumE_range (m := P.n) (c := P.n * P.g) P.g
    (f := fun (r : ℕ) => mul (cst (r : ℤ)) (var (P.hI j r))) fun r hr => by
      simp only [magU, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right _ (max_le hr.le (by omega))
  have m1 := mono b4 c1
  have m2 := mono b3 c4
  have e : P.n * (P.n * P.g) = P.n * P.n * P.g := by ring
  unfold Par.idxE Mb; omega

theorem magU_uE {j r : ℕ} : magU P.g (P.uE j r) ≤ P.Mb := by
  obtain ⟨b1, b2, b3, b4, b5, c1, c2, c3, c4⟩ := (basic (P := P))
  have m1 := mono b3 c1
  simp only [Par.uE, magU]
  unfold Mb; omega

theorem magU_dE {r : ℕ} (hr : r < P.n) : magU P.g (P.dE r) ≤ P.Mb := by
  obtain ⟨b1, b2, b3, b4, b5, c1, c2, c3, c4⟩ := (basic (P := P))
  have hj := magU_sumE_range (m := P.s) (c := P.s * P.g) P.g
    (f := fun (j : ℕ) => mul (cst (j : ℤ)) (var (P.hI j r))) fun j hj => by
      simp only [magU, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right _ (max_le hj.le (by omega))
  have h1 : max (Int.natAbs 1) 1 = 1 := rfl
  have hr' := magU_sumE_range (m := r) (c := 1 + P.g) P.g
    (f := fun r' => sub (cst 1) (var (P.uIn P.s r'))) fun _ _ => by simp only [magU]; rw [h1]
  have hns : max (((P.n - P.s : ℕ) : ℤ).natAbs) 1 ≤ P.n + 1 := by
    rw [Int.natAbs_natCast]; exact max_le (by omega) (by omega)
  have hb : magU P.g (P.dE r) ≤ P.s * P.s * (P.g * P.g) + P.n * (P.g * P.g) +
      3 * (P.n * P.g) + 3 * P.g + P.n + 1 := by
    simp only [Par.dE, magU]
    rw [h1]
    have k1 : P.g * (max (((P.n - P.s : ℕ) : ℤ).natAbs) 1 +
        magU P.g (sumE ((List.range P.s).map fun (j : ℕ) => mul (cst (j : ℤ)) (var (P.hI j r))))) ≤
        P.g * (P.n + 1 + (P.s * (P.s * P.g) + 1)) := Nat.mul_le_mul_left _ (by omega)
    have k2 : (1 + P.g) * magU P.g (sumE ((List.range r).map fun r' => sub (cst 1)
        (var (P.uIn P.s r')))) ≤ (1 + P.g) * (P.n * (1 + P.g) + 1) := by
      refine Nat.mul_le_mul_left _ ?_
      have : r * (1 + P.g) ≤ P.n * (1 + P.g) := Nat.mul_le_mul_right _ hr.le
      omega
    nlinarith
  have m1 := mono b5 c2
  have m2 := mono b1 c2
  have m3 := mono b1 c1
  have m4 := mono b3 c1
  have m5 := mono b1 c4
  have m6 := mono b3 c4
  unfold Mb; omega

/-- **The constant divisions** stay below `2^{5E₁ + 3} = 2^{W - 1}`. -/
theorem magU_divE_lt (hr : P.Ranges) {e : WExp} {m : ℕ} (he : magU P.g e ≤ P.Mb)
    (hm : m ≤ P.Mb) : magU P.g (divE e m P.offs P.dT) < 2 ^ (P.W - 1) := by
  rw [magU_divE]
  have hMb := hr.hMb
  have hA1 : 1 ≤ 2 ^ P.E1 := Nat.one_le_two_pow
  have hW : P.W - 1 = 5 * P.E1 + 3 := by rw [hr.hW]; omega
  have hpow : 2 ^ (P.W - 1) = 8 * (2 ^ P.E1 * 2 ^ P.E1 * 2 ^ P.E1 * 2 ^ P.E1 * 2 ^ P.E1) := by
    rw [hW]; ring
  have hdT : 2 ^ P.dT = 2 * (2 ^ P.E1 * 2 ^ P.E1 * 2 ^ P.E1) := by unfold Par.dT; ring
  have hg' := (magic_le m P.dT).trans (le_of_eq hdT)
  have hoff : P.offs = 2 ^ P.E1 := rfl
  generalize 2 ^ P.E1 = A at *
  have hX : magU P.g e + max (P.offs * m) 1 ≤ 2 * (A * A) := by
    have h3 : P.offs * m ≤ A * A := by rw [hoff]; exact Nat.mul_le_mul_left _ (by omega)
    have h4 : 1 ≤ A * A := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : max (P.offs * m) 1 ≤ A * A := max_le h3 h4
    have h5 : A ≤ A * A := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hprod := Nat.mul_le_mul hX hg'
  have hmo : max P.offs 1 = A := by rw [hoff]; exact max_eq_left hA1
  rw [hmo, hpow]
  have e1 : 2 * (A * A) * (2 * (A * A * A)) = 4 * (A * A * A * A * A) := by ring
  have h5 : A ≤ A * A * A * A * A := by
    have : 1 ≤ A * A * A * A := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc A = 1 * A := (one_mul A).symm
      _ ≤ A * A * A * A * A := by
        rw [show A * A * A * A * A = (A * A * A * A) * A by ring]
        exact Nat.mul_le_mul_right _ this
  have h6 : 1 ≤ A * A * A * A * A := Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

/-- The first doublings: the constant divisions. -/
theorem magU_nE_first (hr : P.Ranges) (hbg : 2 ^ P.b ≤ P.g) (hLg : P.L ≤ P.g) (hg : 1 ≤ P.g)
    {j z k w a c p : ℕ} (hk : k ≤ 1) : magU P.g (P.nE j z k w a c p) < 2 ^ (P.W - 1) := by
  obtain ⟨b1, b2, b3, b4, b5, c1, c2, c3, c4⟩ := (basic (P := P))
  have m1 := mono b2 c3
  have m2 := mono b3 c1
  have m3 := mono b3 c2
  have m4 := mono b3 c4
  unfold Par.nE
  rw [ite_eq_left hk]
  split_ifs
  · apply magU_divE_lt hr
    · simp only [magU, Int.natAbs_natCast]
      have hp := magU_prodE P.g P.s (P.eI j z) (P.eI j z) a c p
      have hb : max (2 ^ P.b) 1 ≤ P.g := max_le hbg hg
      have := Nat.mul_le_mul hp hb
      have e : (P.s * (P.g * P.g + P.g * P.g) + 1) * P.g = 2 * (P.s * (P.g * P.g * P.g)) + 1 * P.g :=
        by ring
      unfold Mb; omega
    · have : P.L * P.L ≤ P.g * P.g := Nat.mul_le_mul hLg hLg
      unfold Mb; omega
  · apply magU_divE_lt hr
    · simp only [magU, Int.natAbs_natCast]
      have hd : max (dlt a c p * (P.L : ℤ)).natAbs 1 ≤ P.g := by
        refine max_le ?_ hg
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        have : (dlt a c p).natAbs ≤ 1 := by unfold dlt; split_ifs <;> simp
        calc _ ≤ 1 * P.L := Nat.mul_le_mul_right _ this
          _ ≤ P.g := by omega
      have hb : max (2 ^ P.b) 1 ≤ P.g := max_le hbg hg
      have := Nat.mul_le_mul (Nat.add_le_add_right hd P.g) hb
      have e : (P.g + P.g) * P.g = 2 * (1 * (P.g * P.g)) := by ring
      unfold Mb; omega
    · unfold Mb; omega

theorem g_facts : 1 ≤ P.g ∧ 2 ^ P.b ≤ P.g ∧ P.L ≤ P.g ∧ 3 * (P.DX * P.DX) * 2 ^ P.b ≤ 3 * P.g ∧
    P.DX ≤ P.g := by
  have h1 : 2 ^ P.b ≤ 2 * (2 ^ P.K + 1) * 2 ^ P.b := by
    have : 1 ≤ 2 * (2 ^ P.K + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc 2 ^ P.b = 1 * 2 ^ P.b := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ this
  have h2 : P.n * (P.DX * P.DX) ≤ 2 * P.n * (P.DX * P.DX) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
  have h3 : P.DX * P.DX * 2 ^ P.b ≤ (2 ^ P.K + 1) * (2 ^ P.b * (P.DX * P.DX)) := by
    have : 1 ≤ 2 ^ P.K + 1 := Nat.le_add_left 1 _
    calc P.DX * P.DX * 2 ^ P.b = 1 * (2 ^ P.b * (P.DX * P.DX)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ this
  refine ⟨by unfold g G; omega, by unfold g G; omega, by unfold g G L; omega, ?_, by unfold g; omega⟩
  have : P.DX * P.DX * 2 ^ P.b ≤ P.g := by unfold g G; omega
  have e : 3 * (P.DX * P.DX) * 2 ^ P.b = 3 * (P.DX * P.DX * 2 ^ P.b) := by ring
  omega

/-- **Every expression of the program is statically below `2^{W-1}`.** -/
theorem magU_exprAt (hr : P.Ranges) : ∀ u < P.total, magU P.g (P.exprAt u) < 2 ^ (P.W - 1) := by
  have hMbW : P.Mb < 2 ^ (P.W - 1) :=
    lt_of_lt_of_le hr.hMb (Nat.pow_le_pow_right (by norm_num) (by rw [hr.hW]; omega))
  obtain ⟨hg, hbg, hLg, hc3, -⟩ := g_facts (P := P)
  have hMb1 : 1 ≤ P.Mb := by
    have := (basic (P := P))
    unfold Mb
    have : 1 ≤ (P.n + P.s + 1) ^ 2 * (P.g + 1) ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  refine P.exprAt_cases (fun _ e => magU P.g e < 2 ^ (P.W - 1)) ?_ ?_ ?_
  · intro r _
    show max (Int.natAbs 0) 1 < 2 ^ (P.W - 1)
    have : max (Int.natAbs 0) 1 = 1 := rfl
    rw [this]; omega
  · intro j o hj ho
    refine P.stepE_cases (fun _ e => magU P.g e < 2 ^ (P.W - 1)) j ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      o ho
    · intro a c p _ _ _; exact lt_of_le_of_lt (magU_tE j a c p) hMbW
    · intro z a c p hz _ _ _; exact lt_of_le_of_lt (magU_eE hj hz) hMbW
    · intro z k w a c p _ _ _ _ _ _ _
      by_cases hk : k ≤ 1
      · exact magU_nE_first hr hbg hLg hg hk
      · exact lt_of_le_of_lt (magU_nE_late hk) hMbW
    · intro a c p _ _ _; exact lt_of_le_of_lt magU_r2E hMbW
    · exact lt_of_le_of_lt magU_bE hMbW
    · intro z r a p _ _ _ _; exact lt_of_le_of_lt magU_wE hMbW
    · intro z r _ _; exact lt_of_le_of_lt magU_qE hMbW
    · intro r _; exact lt_of_le_of_lt (magU_accE hc3 hg) hMbW
    · intro r hr'; exact lt_of_le_of_lt (magU_hE hr') hMbW
    · exact lt_of_le_of_lt magU_idxE hMbW
    · intro r _; exact lt_of_le_of_lt magU_uE hMbW
  · intro r hr'; exact lt_of_le_of_lt (magU_dE hr') hMbW

end Bounds

section Circuit

variable {P} {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {X : Matrix ρ (Fin P.s) QC}
  {rows : List ρ} {dflt : ρ} {x : ℕ → ℤ}

/-- **Every subexpression value of the stage program lies in the range of `W`-bit two's
complement.** -/
theorem lets_in (hv : P.Valid X rows) (hr : P.Ranges) (hx : P.FrameIn X rows dflt x) :
    LetsIn P.W P.prog x P.nIn := by
  have hK := hK_of hv
  obtain ⟨hg, -⟩ := g_facts (P := P)
  apply LetsIn_of_fix _ _ _ _ (P.prog_ok hK)
  intro j hj
  rw [P.prog_get]
  have hj' : j < P.total := by rw [prog_length] at hj; exact hj
  have hvars := P.exprAt_vars hK j hj'
  have hbnd : ∀ u < P.nIn + j, |letsEval P.prog x P.nIn u| ≤ ((fun _ => P.g) u : ℕ) := by
    intro u hu
    exact all_bounded hv hx u (by omega)
  exact allIn_of_magOK hbnd hvars (magOK_of_magU hg _ (magU_exprAt hr j hj'))

/-- **The stage circuit**: the generated straight-line circuit is well formed on the input words,
holds the value of every variable of the stage program on its output word, and has at most
`2 + 6W² × size` gates. -/
theorem circuit (hv : P.Valid X rows) (hr : P.Ranges) (hx : P.FrameIn X rows dflt x) :
    WF (P.nIn * P.W) (wcirc P.W P.nIn (letsProg P.nIn P.prog)) ∧
      (∀ u < P.nIn + P.total,
        Holds (run (inBits P.W P.nIn x) (P.nIn * P.W) (wcirc P.W P.nIn (letsProg P.nIn P.prog)))
          (wout P.W P.nIn (letsProg P.nIn P.prog) (letsReg P.nIn P.prog u)) P.W (P.V x u)) ∧
      (wcirc P.W P.nIn (letsProg P.nIn P.prog)).length ≤ 2 + 6 * P.W ^ 2 * letsSize P.prog := by
  have hK := hK_of hv
  obtain ⟨hg, -, -, -, hDg⟩ := g_facts (P := P)
  have hW1 : 1 ≤ P.W := by rw [hr.hW]; omega
  have hgW : P.g < 2 ^ (P.W - 1) := by
    have hMbW : P.Mb < 2 ^ (P.W - 1) :=
      lt_of_lt_of_le hr.hMb (Nat.pow_le_pow_right (by norm_num) (by rw [hr.hW]; omega))
    have : P.g ≤ P.Mb := by
      obtain ⟨b1, b2, b3, b4, b5, c1, c2, c3, c4⟩ := (basic (P := P))
      have := mono b3 c1
      unfold Mb; omega
    omega
  have hin : ∀ i < P.nIn, InRange P.W (x i) := by
    intro i hi
    have := all_bounded hv hx i (by omega)
    rw [P.V_in x hi] at this
    exact WExp.inRange_of_abs this hgW
  have h := letCirc_spec hW1 (P.prog_ok hK) x hin (lets_in hv hr hx)
  rw [prog_length] at h
  exact h

end Circuit

end Par

end SelC

end LinearQuerySynthesis
