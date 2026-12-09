/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCostS

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the costs of the radices and of the numbers of the first stage
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

theorem cB_succ_le {Z : ℕ} (hZ : 2 ≤ Z) : cB (Z + 1) ≤ 2 * cB Z := by
  unfold cB; nlinarith

/-! ### The radices -/

theorem gridRowC_cost_le {L m u Z : ℕ} (hZ : 2 ≤ Z) (hu : u < L) (hL : 2 * L < 2 ^ Z) (hm : m < 2 ^ Z) :
    (gridRowC L m u).cost ≤ (4 * Z + 4 + m) * cB Z := by
  have hZ1 : 1 ≤ Z := by omega
  have hLZ : L < 2 ^ Z := by omega
  have hL1 : L < 2 ^ (Z - 1) := by
    have : 2 ^ Z = 2 * 2 ^ (Z - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hq : L / (L - u) ≤ L := Nat.div_le_self _ _
  have hs : (L / (L - u)).size ≤ Z - 1 := Nat.size_le.2 (lt_of_le_of_lt hq hL1)
  have hZp : Z < 2 ^ Z := Nat.lt_two_pow_self
  have c1 := cN_le_cB (a := L) (b := u) (Z := Z) hLZ (by omega)
  have c2 := cN_le_cB (a := L) (b := L - u) (Z := Z) hLZ (by omega)
  have c3 := sizeC_cost_le (w := L / (L - u)) hZ (by omega)
  have c4 := cN_le_cB (a := (L / (L - u)).size) (b := 1) (Z := Z) (by omega) (one_lt_two_pow hZ1)
  have c5 := cN_le_cB (a := (L / (L - u)).size - 1) (b := 1) (Z := Z) (by omega) (one_lt_two_pow hZ1)
  have c6 := pw2C_cost_le ((L / (L - u)).size - 1 + 1)
  have c6' : ((L / (L - u)).size - 1 + 1) * cB ((L / (L - u)).size - 1 + 1 + 1) ≤ (Z - 1) * cB Z :=
    Nat.mul_le_mul (by omega) (cB_mono (by omega))
  have c7 : m * cN m 1 ≤ m * cB Z := Nat.mul_le_mul_left _ (cN_le_cB hm (one_lt_two_pow hZ1))
  simp only [gridRowC, cost_bind, subN_cost, divN_cost, subN_val, divN_val, sizeC_val, addN_cost, subN_val,
    addN_val]
  simp only [repC]
  have e : (4 * Z + 4 + m) * cB Z = cB Z + cB Z + (3 * Z + 1) * cB Z + cB Z + cB Z + (Z - 1) * cB Z +
      m * cB Z := by
    rw [show 4 * Z + 4 + m = 1 + 1 + (3 * Z + 1) + 1 + 1 + (Z - 1) + m by omega]; ring
  rw [e]
  omega

theorem gridRadsC_cost_le {L m Z : ℕ} (hZ : 2 ≤ Z) (hL : 4 * L + 2 < 2 ^ Z) (hm : m < 2 ^ Z) :
    (gridRadsC L m).cost ≤ (L * (4 * Z + 5 + m) + 4 * Z + 3) * cB Z := by
  have hZ1 : 1 ≤ Z := by omega
  have h1 := mapC_cost_le (gridRowC L m) (c := (4 * Z + 4 + m) * cB Z) hZ1 0 L (by omega)
    (fun j _ hj => gridRowC_cost_le hZ (by omega) (by omega) hm)
  have hcl : Nat.clog 2 (L + L + 1) ≤ Z - 1 := by
    apply Nat.clog_le_of_le_pow
    have : 2 ^ Z = 2 * 2 ^ (Z - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have c1 := cN_le_cB (a := L) (b := L) (Z := Z) (by omega) (by omega)
  have c2 := cN_le_cB (a := L + L) (b := 1) (Z := Z) (by omega) (one_lt_two_pow hZ1)
  have c3 := clogC_cost_le (v := L + L + 1) hZ (by omega)
  have c4 := pw2C_cost_le (Nat.clog 2 (L + L + 1))
  have c4' : Nat.clog 2 (L + L + 1) * cB (Nat.clog 2 (L + L + 1) + 1) ≤ (Z - 1) * cB Z :=
    Nat.mul_le_mul hcl (cB_mono (by omega))
  simp only [gridRadsC, cost_bind, addN_cost, addN_val, clogC_val, cost_pure]
  have e1 : L * ((4 * Z + 4 + m) * cB Z + cB Z) = L * (4 * Z + 5 + m) * cB Z := by ring
  have e2 : (L * (4 * Z + 5 + m) + 4 * Z + 3) * cB Z = L * (4 * Z + 5 + m) * cB Z + cB Z + cB Z +
      (3 * Z + 2) * cB Z + (Z - 1) * cB Z := by
    rw [show L * (4 * Z + 5 + m) + 4 * Z + 3 = L * (4 * Z + 5 + m) + 1 + 1 + (3 * Z + 2) + (Z - 1) by
      omega]; ring
  rw [e2]
  omega

theorem encRadsC_cost_le {L Q a b k s Z : ℕ} {G : List ℕ} (h : k + s + L + 1 < 2 ^ Z) :
    (encRadsC L Q a b k s G).cost ≤ 3 * cB Z := by
  have c1 := cN_le_cB (a := L) (b := 1) (Z := Z) (by omega) (by omega)
  have c2 := cN_le_cB (a := k) (b := s) (Z := Z) (by omega) (by omega)
  have c3 := cN_le_cB (a := k + s) (b := L) (Z := Z) (by omega) (by omega)
  simp only [encRadsC, cost_bind, addN_cost, addN_val, cost_pure]
  omega

theorem regRadsC_cost_le {L Q a b d₀ J Z : ℕ} {G sL dL : List ℕ} (hZ : 1 ≤ Z) (hd : d₀ + L < 2 ^ Z)
    (hJ : J < 2 ^ Z) (hi : ∀ i < J, dL.getD i 0 + sL.getD (i + 1) 0 + L + 1 < 2 ^ Z) :
    (regRadsC L Q a b d₀ J G sL dL).cost ≤ (4 * J + 1) * cB Z := by
  have c0 := cN_le_cB (a := d₀) (b := L) (Z := Z) (by omega) (by omega)
  have h1 := mapC_cost_le (fun i => encRadsC L Q a b (dL.getD i 0) (sL.getD (i + 1) 0) G) (c := 3 * cB Z) hZ 0 J
    (by omega) (fun j _ hj => encRadsC_cost_le (hi j (by omega)))
  simp only [regRadsC, termRadsC, cost_bind, addN_cost, addN_val, cost_pure]
  have e : (4 * J + 1) * cB Z = J * (3 * cB Z + cB Z) + cB Z := by ring
  rw [e]
  omega

theorem prodC_cost_le {Z : ℕ} : ∀ xs : List ℕ, (∀ x ∈ xs, 0 < x) → xs.prod < 2 ^ Z →
    (prodC xs).cost ≤ xs.length * cB Z
  | [], _, _ => by simp [prodC]
  | x :: xs, h1, h2 => by
    have hx : 0 < x := h1 x (by simp)
    have hxs : ∀ y ∈ xs, 0 < y := fun y hy => h1 y (by simp [hy])
    have hp : 0 < xs.prod := List.prod_pos hxs
    rw [List.prod_cons] at h2
    have hxl : x < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hp) h2
    have hpl : xs.prod < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hx) h2
    have ih := prodC_cost_le xs hxs hpl
    have c := cN_le_cB hxl hpl
    simp only [prodC, cost_bind, mulN_cost, prodC_val, List.length_cons]
    rw [add_one_mul]
    omega

/-! ### The numbers of the first stage -/

theorem chLenC_cost_le {ds : List LvData} {Z X : ℕ} (hX : X < 2 ^ Z)
    (h43 : ∀ i, (ds.getD i dflt).1.getD 43 0 ≤ X) (h57 : ∀ i, (ds.getD i dflt).1.getD 57 0 ≤ X)
    (hv : ∀ i, (chLenC ds i).val ≤ X) : ∀ i, (chLenC ds i).cost ≤ 2 * i * cB Z
  | 0 => by simp [chLenC]
  | i + 1 => by
    have ih := chLenC_cost_le hX h43 h57 hv i
    have hv1 := hv (i + 1)
    simp only [chLenC, val_bind, addN_val] at hv1
    have c1 := cN_le_cB (a := (ds.getD i dflt).1.getD 43 0) (b := (chLenC ds i).val) (Z := Z)
      (lt_of_le_of_lt (h43 i) hX) (lt_of_le_of_lt (hv i) hX)
    have c2 := cN_le_cB (a := (ds.getD i dflt).1.getD 57 0)
      (b := (ds.getD i dflt).1.getD 43 0 + (chLenC ds i).val) (Z := Z)
      (lt_of_le_of_lt (h57 i) hX) (by omega)
    simp only [chLenC, cost_bind, addN_cost, addN_val]
    rw [show 2 * (i + 1) * cB Z = 2 * i * cB Z + cB Z + cB Z by ring]
    omega

theorem bLC_cost_le {ds : List LvData} {Z X : ℕ} (hX : X < 2 ^ Z) (hZ : 1 ≤ Z)
    (h45 : ∀ i, (ds.getD i dflt).1.getD 45 0 ≤ X) (h57 : ∀ i, (ds.getD i dflt).1.getD 57 0 ≤ X)
    (hv : ∀ i l, (ds.getD i dflt).1.getD 45 0 + (ds.getD i dflt).1.getD 57 0 + (bLC ds i l).val ≤ X) :
    ∀ i l, i + l < 2 ^ Z → (bLC ds i l).cost ≤ 3 * i * cB Z
  | 0, _, _ => by simp [bLC]
  | i + 1, l, hil => by
    have c0 := cN_le_cB (a := i + 1) (b := l) (Z := Z) (by omega) (by omega)
    by_cases h : i + 1 = l
    · subst h
      simp only [bLC, cost_bind, eqN_cost, eqN_val, decide_true, ↓reduceIte, cost_pure]
      have : cB Z ≤ 3 * (i + 1) * cB Z := Nat.le_mul_of_pos_left (cB Z) (by omega)
      omega
    · simp only [bLC, cost_bind, eqN_cost, eqN_val, h, decide_false, Bool.false_eq_true, ↓reduceIte,
        cost_bind, addN_cost, addN_val]
      have ih := bLC_cost_le hX hZ h45 h57 hv i l (by omega)
      have hvi := hv i l
      have c1 := cN_le_cB (a := (ds.getD i dflt).1.getD 45 0) (b := (ds.getD i dflt).1.getD 57 0) (Z := Z)
        (lt_of_le_of_lt (h45 i) hX) (lt_of_le_of_lt (h57 i) hX)
      have c2 := cN_le_cB (a := (ds.getD i dflt).1.getD 45 0 + (ds.getD i dflt).1.getD 57 0)
        (b := (bLC ds i l).val) (Z := Z) (by omega) (by omega)
      rw [show 3 * (i + 1) * cB Z = 3 * i * cB Z + cB Z + cB Z + cB Z by ring]
      omega

theorem anC_cost_le {J N cR Z : ℕ} (hZ : 2 ≤ Z) (h : ((J + 1) * 8 + 1) * (N * cR) < 2 ^ Z) (hN : 1 ≤ N)
    (hc : 1 ≤ cR) : (anC J N cR).cost ≤ (3 * Z + 7) * cB Z := by
  have hZ1 : 1 ≤ Z := by omega
  have hNc : N * cR < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) h
  have hN' : N < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hc) hNc
  have hc' : cR < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hN) hNc
  have hJ : (J + 1) * 8 + 1 < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hc)) h
  have c1 := cN_le_cB (a := J) (b := 1) (Z := Z) (by omega) (one_lt_two_pow hZ1)
  have c2 := cN_le_cB (a := J + 1) (b := 8) (Z := Z) (by omega) (by omega)
  have c3 := cN_le_cB (a := (J + 1) * 8) (b := 1) (Z := Z) (by omega) (one_lt_two_pow hZ1)
  have c4 := cN_le_cB hN' hc'
  have c5 := cN_le_cB hJ hNc
  have c6 := clogC_cost_le hZ h
  simp only [anC, cost_bind, addN_cost, mulN_cost, addN_val, mulN_val]
  have e : (3 * Z + 7) * cB Z = cB Z + cB Z + cB Z + cB Z + cB Z + (3 * Z + 2) * cB Z := by ring
  rw [e]
  omega

theorem mwC_cost_le {n E : ℕ} (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC E)) {d q Z : ℕ}
    (hq : q < 2 ^ Z) (hd : d * d < 2 ^ Z) (hd1 : d < 2 ^ Z) : (mwC n Uin d (d * d) q).cost ≤ 4 * cB Z := by
  have c1 := cN_le_cB hq hd
  have c2 := cN_le_cB hq hd1
  have c3 := cN_le_cB (a := q - d * d) (b := d) (Z := Z) (by omega) hd1
  simp only [mwC, cost_bind, ltN_cost, ltN_val]
  by_cases hc : q < d * d
  · simp only [hc, decide_true, ↓reduceIte, cost_bind, divN_cost, modN_cost, cost_pure]; omega
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, cost_bind, subN_cost, subN_val, divN_cost,
      modN_cost, cost_pure]; omega

theorem mwsC_cost_le {n E : ℕ} (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC E)) {d Z : ℕ} (hZ : 1 ≤ Z)
    (hd : 2 * (d * d) + 1 < 2 ^ Z) (hd1 : d < 2 ^ Z) :
    (mwsC n Uin d).cost ≤ (10 * (d * d) + 2) * cB Z := by
  have c1 := cN_le_cB hd1 hd1
  have c2 := cN_le_cB (a := d * d) (b := d * d) (Z := Z) (by omega) (by omega)
  have h3 := mapC_cost_le (mwC n Uin d (d * d)) (c := 4 * cB Z) hZ 0 (d * d + d * d) (by omega)
    (fun q _ hq => mwC_cost_le Uin (by omega) (by omega) hd1)
  simp only [mwsC, cost_bind, mulN_cost, addN_cost, mulN_val, addN_val]
  have e : (10 * (d * d) + 2) * cB Z = cB Z + cB Z + (d * d + d * d) * (4 * cB Z + cB Z) := by ring
  rw [e]
  omega

theorem prC_cost_le {g : List ℕ} {i Z : ℕ} (hi : i < 2 ^ Z) (h27 : g.getD 27 0 < 2 ^ Z)
    (h29 : g.getD 29 0 < 2 ^ Z) (h1 : i * g.getD 27 0 + g.getD 28 0 < 2 ^ Z)
    (h2 : g.getD 2 0 + g.getD 29 0 * (i * g.getD 27 0 + g.getD 28 0) + g.getD 30 0 < 2 ^ Z) :
    (prC g i).cost ≤ 5 * cB Z := by
  have c1 := cN_le_cB hi h27
  have c2 := cN_le_cB (a := i * g.getD 27 0) (b := g.getD 28 0) (Z := Z) (by omega) (by omega)
  have c3 := cN_le_cB h29 h1
  have c4 := cN_le_cB (a := g.getD 2 0) (b := g.getD 29 0 * (i * g.getD 27 0 + g.getD 28 0)) (Z := Z)
    (by omega) (by omega)
  have c5 := cN_le_cB (a := g.getD 2 0 + g.getD 29 0 * (i * g.getD 27 0 + g.getD 28 0)) (b := g.getD 30 0)
    (Z := Z) (by omega) (by omega)
  simp only [prC, cost_bind, mulN_cost, addN_cost, mulN_val, addN_val]
  omega

end PrmC

end Gen

end LinearQuerySynthesis
