/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenX

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the cost of the compiler

* `GenX.udivC_cost_le`, `GenX.usqrtC_cost_le`: the counted division and square-root circuits cost
  `O(|a| |b|)` and `O(|a|²)` operations on numbers below `2^Z`;
* `GenX.xcompInsC_cost_le`: one instruction of word length `W` costs at most `60 (W + 1)² cB Z_c`
  together with the count of its gates;
* **`GenX.xcompWC_cost_le`**, **`GenX.xwcircC_cost_le`**: the counted circuit of an extended word
  program costs at most `(W + 1 + n_in (W + 1) + |prog| · 60 (W + 1)² + 4) cB Z_c`;
* **`GenX.xletsProgC_cost_le`**: the counted compilation of an extended let-program costs at most
  `(size + length) cB Z`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenX

open Exec SLC Gen XC

variable {Z : ℕ}

/-! ### Lengths -/

theorem sqStepR_length (k lo hi one : ℕ) (rs : List ℕ) :
    (sqStepR k lo hi one rs).length = rs.length := by
  have hS : (sqS k lo hi one rs).length = rs.length + 2 := by
    rw [sqS, addSum_length _ _ _ _ (by simp)]; simp
  rw [sqStepR, muxOut_length _ _ _ (by
    rw [List.length_take, List.length_take, hS]; simp only [List.length_cons])]
  simp only [List.length_take, hS]; omega

theorem sqStepG_length {k lo hi one zr : ℕ} {rs qs : List ℕ} (hq : qs.length ≤ rs.length) :
    (sqStepG k lo hi one zr rs qs).length = 9 * rs.length + 12 := by
  have hS : (sqS k lo hi one rs).length = rs.length + 2 := by
    rw [sqS, addSum_length _ _ _ _ (by simp)]; simp
  rw [sqStepG, List.length_append, List.length_append, notW_length,
    addW_length _ _ _ _ (by simp),
    muxW_length _ _ _ _ (by
      rw [List.length_take, List.length_take, hS]; simp only [List.length_cons])]
  simp only [sqT, List.length_cons, List.length_append, List.length_replicate, List.length_take, hS]
  omega

theorem loopG_length {one : ℕ} {nbs : List ℕ} :
    ∀ (as : List ℕ) (k : ℕ) (rs : List ℕ), nbs.length = rs.length →
      (loopG k one nbs rs as).length = as.length * (8 * rs.length + 5)
  | [], _, _, _ => by simp [loopG]
  | a :: as, k, rs, hl => by
    rw [loopG, List.length_append, stepG_length hl,
      loopG_length as _ _ (by rw [stepR_length hl]; exact hl), stepR_length hl]
    simp only [List.length_cons]; ring

theorem loopQ_length {one : ℕ} {nbs : List ℕ} :
    ∀ (as : List ℕ) (k : ℕ) (rs qs : List ℕ), nbs.length = rs.length →
      (loopQ k one nbs rs qs as).length = qs.length + as.length
  | [], _, _, _, _ => by simp [loopQ]
  | a :: as, k, rs, qs, hl => by
    rw [loopQ, loopQ_length as _ _ _ (by rw [stepR_length hl]; exact hl)]
    simp only [List.length_cons]; omega

theorem udivG_length (k : ℕ) (as bs : List ℕ) :
    (udivG k as bs).length = bs.length + 2 + as.length * (8 * bs.length + 5) := by
  rw [udivG, List.length_append, List.length_append, notW_length,
    loopG_length _ _ _ (by simp)]
  simp

theorem udivQ_length (k : ℕ) (as bs : List ℕ) : (udivQ k as bs).length = as.length := by
  rw [udivQ, loopQ_length _ _ _ _ (by simp)]
  simp

theorem sqLoopG_length {one zr : ℕ} :
    ∀ (ps : List (ℕ × ℕ)) (k : ℕ) (rs qs : List ℕ), qs.length ≤ rs.length → 1 ≤ rs.length →
      (sqLoopG k one zr rs qs ps).length = ps.length * (9 * rs.length + 12)
  | [], _, _, _, _, _ => by simp [sqLoopG]
  | p :: ps, k, rs, qs, hq, h1 => by
    rw [sqLoopG, List.length_append, sqStepG_length hq,
      sqLoopG_length ps _ _ _ (by rw [sqStepR_length]; simp [sqStepQ]; omega)
        (by rw [sqStepR_length]; exact h1),
      sqStepR_length]
    simp only [List.length_cons]; ring

theorem sqLoopQ_length {one zr : ℕ} :
    ∀ (ps : List (ℕ × ℕ)) (k : ℕ) (rs qs : List ℕ), 1 ≤ qs.length →
      (sqLoopQ k one zr rs qs ps).length = qs.length
  | [], _, _, _, _ => by simp [sqLoopQ]
  | p :: ps, k, rs, qs, h1 => by
    rw [sqLoopQ, sqLoopQ_length ps _ _ _ (by simp [sqStepQ])]
    simp [sqStepQ]; omega

theorem usqrtG_length (k : ℕ) (as : List ℕ) :
    (usqrtG k as).length = 2 + (as.length + 1) / 2 * (9 * ((as.length + 1) / 2 + 1) + 12) := by
  rw [usqrtG, List.length_append, sqLoopG_length _ _ _ _ (by simp) (by simp)]
  simp [pairsOf_length]

theorem usqrtQ_length (k : ℕ) (as : List ℕ) : (usqrtQ k as).length = (as.length + 1) / 2 := by
  rcases Nat.eq_zero_or_pos ((as.length + 1) / 2) with h | h
  · have : as = [] := by
      rcases as with _ | ⟨a, as⟩
      · rfl
      · simp at h
    subst this; rfl
  · rw [usqrtQ, sqLoopQ_length _ _ _ _ (by simp; omega)]
    simp

/-! ### The gadgets -/

theorem addCarryC_cost_le : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), k + 5 * as.length < 2 ^ Z →
    (addCarryC k as bs c).cost ≤ as.length * (2 * cB Z)
  | k, a :: as, b :: bs, c, h => by
    simp only [List.length_cons] at h
    have ih := addCarryC_cost_le (k + 5) as bs (k + 4) (by omega)
    have h5 := cN_le_cB (a := k) (b := 5) (Z := Z) (by omega) (by omega)
    have h4 := cN_le_cB (a := k) (b := 4) (Z := Z) (by omega) (by omega)
    simp only [addCarryC, cost_bind, addN_cost, addN_val, List.length_cons, add_one_mul]
    omega
  | _, [], _, _, _ => by simp [addCarryC]
  | _, _ :: _, [], _, _ => by simp [addCarryC]

theorem muxWC_cost_le : ∀ (k c : ℕ) (as bs : List ℕ), k + 3 * as.length < 2 ^ Z →
    (muxWC k c as bs).cost ≤ as.length * (2 * cB Z)
  | k, c, a :: as, b :: bs, h => by
    simp only [List.length_cons] at h
    have ih := muxWC_cost_le (k + 3) c as bs (by omega)
    have h1 := cN_le_cB (a := k) (b := 1) (Z := Z) (by omega) (by omega)
    have h3 := cN_le_cB (a := k) (b := 3) (Z := Z) (by omega) (by omega)
    simp only [muxWC, cost_bind, addN_cost, addN_val, cost_pure, List.length_cons, add_one_mul]
    omega
  | _, _, [], _, _ => by simp [muxWC]
  | _, _, _ :: _, [], _ => by simp [muxWC]

theorem muxOutC_cost_le : ∀ (k : ℕ) (as bs : List ℕ), k + 3 * as.length < 2 ^ Z →
    (muxOutC k as bs).cost ≤ as.length * (2 * cB Z)
  | k, a :: as, b :: bs, h => by
    simp only [List.length_cons] at h
    have ih := muxOutC_cost_le (k + 3) as bs (by omega)
    have h2 := cN_le_cB (a := k) (b := 2) (Z := Z) (by omega) (by omega)
    have h3 := cN_le_cB (a := k) (b := 3) (Z := Z) (by omega) (by omega)
    simp only [muxOutC, cost_bind, addN_cost, addN_val, cost_pure, List.length_cons, add_one_mul]
    omega
  | _, [], _, _ => by simp [muxOutC]
  | _, _ :: _, [], _ => by simp [muxOutC]

theorem stepC'_cost_le {k a one : ℕ} {rs nbs : List ℕ} (hl : nbs.length = rs.length)
    (hZ : 16 < 2 ^ Z) (h : k + (8 * rs.length + 5) < 2 ^ Z) :
    (stepC' k a one rs nbs).cost ≤ (16 * rs.length + 12) * cB Z := by
  have hlen1 : (a :: rs).length = (nbs ++ [one]).length := by simp [hl]
  have hS : (addSum k (a :: rs) (nbs ++ [one]) one).length = rs.length + 1 := by
    rw [addSum_length _ _ _ _ hlen1]; simp
  have h1 := addWC_cost_le (Z := Z) k (a :: rs) (nbs ++ [one]) one (by simp; omega)
  have h2 := addCarryC_cost_le (Z := Z) k (a :: rs) (nbs ++ [one]) one (by simp; omega)
  have h3 := addSumC_cost_le (Z := Z) k (a :: rs) (nbs ++ [one]) one (by simp; omega)
  have h4 := lenC_cost_le (Z := Z) (l := rs) (by omega)
  have h5 := cN_le_cB (a := rs.length) (b := 1) (Z := Z) (by omega) (by omega)
  have h6 := cN_le_cB (a := 5) (b := rs.length + 1) (Z := Z) (by omega) (by omega)
  have h7 := cN_le_cB (a := k) (b := 5 * (rs.length + 1)) (Z := Z) (by omega) (by omega)
  have h8 := mul_cN_le (m := rs.length) (Z := Z) (by omega)
  have h9 := muxWC_cost_le (Z := Z) (k + 5 * (rs.length + 1))
    (addCarry k (a :: rs) (nbs ++ [one]) one)
    ((addSum k (a :: rs) (nbs ++ [one]) one).take rs.length) ((a :: rs).take rs.length)
    (by rw [List.length_take, hS]; omega)
  have h10 := muxOutC_cost_le (Z := Z) (k + 5 * (rs.length + 1))
    ((addSum k (a :: rs) (nbs ++ [one]) one).take rs.length) ((a :: rs).take rs.length)
    (by rw [List.length_take, hS]; omega)
  rw [List.length_take, hS, min_eq_left (by omega)] at h9 h10
  simp only [List.length_cons] at h1 h2 h3
  simp only [stepC', cost_bind, addWC_val, addCarryC_val, addSumC_val, lenC_val, addN_cost, addN_val,
    mulN_cost, mulN_val, takeC_val, cost_pure]
  simp only [takeC]
  nlinarith

theorem loopC_cost_le {one : ℕ} {nbs : List ℕ} :
    ∀ (as : List ℕ) (k : ℕ) (rs qs : List ℕ), nbs.length = rs.length →
      16 < 2 ^ Z → k + as.length * (8 * rs.length + 5) < 2 ^ Z →
      (loopC k one nbs rs qs as).cost ≤ as.length * ((17 * rs.length + 15) * cB Z)
  | [], _, _, _, _, _, _ => by simp [loopC]
  | a :: as, k, rs, qs, hl, hZ, h => by
    simp only [List.length_cons, add_one_mul] at h
    have hR := stepR_length (k := k) (a := a) (one := one) hl
    have h1 := stepC'_cost_le (Z := Z) (k := k) (a := a) (one := one) hl hZ (by nlinarith)
    have h2 := lenC_cost_le (Z := Z) (l := rs) (by nlinarith)
    have h3 := cN_le_cB (a := 8) (b := rs.length) (Z := Z) (by nlinarith) (by nlinarith)
    have h4 := cN_le_cB (a := 8 * rs.length) (b := 5) (Z := Z) (by nlinarith) (by nlinarith)
    have h5 := cN_le_cB (a := k) (b := 8 * rs.length + 5) (Z := Z) (by nlinarith) (by nlinarith)
    have ih := loopC_cost_le (one := one) (nbs := nbs) as (k + (8 * rs.length + 5)) (stepR k a one rs nbs)
      (stepC k a one rs nbs :: qs) (hl.trans hR.symm) hZ (by rw [hR]; omega)
    rw [hR] at ih
    simp only [loopC, cost_bind, stepC'_val, lenC_val, mulN_cost, mulN_val, addN_cost, addN_val,
      cost_pure, List.length_cons, add_one_mul]
    have e : (17 * rs.length + 15) * cB Z =
        (16 * rs.length + 12) * cB Z + rs.length * cB Z + 3 * cB Z := by ring
    omega

/-- **The cost of the counted division circuit.** -/
theorem udivC_cost_le {k : ℕ} {as bs : List ℕ} (hZ : 16 < 2 ^ Z)
    (h : k + (udivG k as bs).length < 2 ^ Z) :
    (udivC k as bs).cost ≤ (4 * bs.length + 3 + as.length * (17 * bs.length + 15)) * cB Z := by
  rw [udivG_length] at h
  have h1 := notWC_cost_le (Z := Z) k bs (by omega)
  have h2 := lenC_cost_le (Z := Z) (l := bs) (by omega)
  have h3 := cN_le_cB (a := k) (b := bs.length) (Z := Z) (by omega) (by omega)
  have h4 := cN_le_cB (a := k + bs.length) (b := 1) (Z := Z) (by omega) (by omega)
  have h5 := cN_le_cB (a := k + bs.length) (b := 2) (Z := Z) (by omega) (by omega)
  have h6 := rangeC_cost_le (u := k) (m := bs.length) (Z := Z) (by omega)
  have h7 := mul_cN_le (m := bs.length) (Z := Z) (by omega)
  have h8 := loopC_cost_le (Z := Z) (one := k + bs.length) (nbs := List.range' k bs.length)
    as.reverse (k + bs.length + 2) (List.replicate bs.length (k + bs.length + 1)) [] (by simp) hZ
    (by simp; omega)
  simp only [List.length_reverse, List.length_replicate] at h8
  simp only [udivC, cost_bind, notWC_val, lenC_val, addN_cost, addN_val, rangeC_val, repC_val,
    cost_pure]
  simp only [repC]
  nlinarith

theorem sqStepC_cost_le {k lo hi one zr : ℕ} {rs qs : List ℕ} (hq : qs.length ≤ rs.length)
    (hZ : 16 < 2 ^ Z) (h : k + (9 * rs.length + 12) < 2 ^ Z) :
    (sqStepC k lo hi one zr rs qs).cost ≤ (19 * rs.length + 27) * cB Z := by
  have hS : (addSum (k + (rs.length + 2)) (lo :: hi :: rs) (List.range' k (rs.length + 2)) one).length
      = rs.length + 2 := by rw [addSum_length _ _ _ _ (by simp)]; simp
  have h1 := lenC_cost_le (Z := Z) (l := rs) (by omega)
  have h2 := lenC_cost_le (Z := Z) (l := qs) (by omega)
  have h3 := cN_le_cB (a := rs.length) (b := qs.length) (Z := Z) (by omega) (by omega)
  have h4 := mul_cN_le (m := rs.length - qs.length) (Z := Z) (by omega)
  have h5 := notWC_cost_le (Z := Z) k
    (one :: zr :: (qs ++ List.replicate (rs.length - qs.length) zr)) (by simp; omega)
  have h6 := cN_le_cB (a := rs.length) (b := 2) (Z := Z) (by omega) (by omega)
  have h7 := cN_le_cB (a := k) (b := rs.length + 2) (Z := Z) (by omega) (by omega)
  have h8 := rangeC_cost_le (u := k) (m := rs.length + 2) (Z := Z) (by omega)
  have h9 := addWC_cost_le (Z := Z) (k + (rs.length + 2)) (lo :: hi :: rs)
    (List.range' k (rs.length + 2)) one (by simp; omega)
  have h10 := addCarryC_cost_le (Z := Z) (k + (rs.length + 2)) (lo :: hi :: rs)
    (List.range' k (rs.length + 2)) one (by simp; omega)
  have h11 := addSumC_cost_le (Z := Z) (k + (rs.length + 2)) (lo :: hi :: rs)
    (List.range' k (rs.length + 2)) one (by simp; omega)
  have h12 := cN_le_cB (a := 5) (b := rs.length + 2) (Z := Z) (by omega) (by omega)
  have h13 := cN_le_cB (a := k + (rs.length + 2)) (b := 5 * (rs.length + 2)) (Z := Z) (by omega)
    (by omega)
  have h14 := mul_cN_le (m := rs.length) (Z := Z) (by omega)
  have h15 := muxWC_cost_le (Z := Z) (k + (rs.length + 2) + 5 * (rs.length + 2))
    (addCarry (k + (rs.length + 2)) (lo :: hi :: rs) (List.range' k (rs.length + 2)) one)
    ((addSum (k + (rs.length + 2)) (lo :: hi :: rs) (List.range' k (rs.length + 2)) one).take
      rs.length) ((lo :: hi :: rs).take rs.length) (by rw [List.length_take, hS]; omega)
  have h16 := muxOutC_cost_le (Z := Z) (k + (rs.length + 2) + 5 * (rs.length + 2))
    ((addSum (k + (rs.length + 2)) (lo :: hi :: rs) (List.range' k (rs.length + 2)) one).take
      rs.length) ((lo :: hi :: rs).take rs.length) (by rw [List.length_take, hS]; omega)
  rw [List.length_take, hS, min_eq_left (by omega)] at h15 h16
  simp only [List.length_cons, List.length_append, List.length_replicate] at h5 h9 h10 h11
  simp only [sqStepC, cost_bind, lenC_val, subN_cost, subN_val, repC_val, addN_cost, addN_val,
    rangeC_val, addWC_val, addCarryC_val, addSumC_val, mulN_cost, mulN_val, takeC_val, cost_pure]
  simp only [repC, takeC]
  have e1 : qs.length + (rs.length - qs.length) = rs.length := by omega
  rw [e1] at h5
  nlinarith

theorem sqLoopC_cost_le {one zr : ℕ} :
    ∀ (ps : List (ℕ × ℕ)) (k : ℕ) (rs qs : List ℕ), qs.length ≤ rs.length → 1 ≤ rs.length →
      16 < 2 ^ Z → k + ps.length * (9 * rs.length + 12) < 2 ^ Z →
      (sqLoopC k one zr rs qs ps).cost ≤ ps.length * ((20 * rs.length + 30) * cB Z)
  | [], _, _, _, _, _, _, _ => by simp [sqLoopC]
  | p :: ps, k, rs, qs, hq, h1, hZ, h => by
    simp only [List.length_cons, add_one_mul] at h
    have hR := sqStepR_length k p.1 p.2 one rs
    have hQ : (sqStepQ k p.1 p.2 one rs qs).length ≤ rs.length := by
      simp only [sqStepQ, List.length_cons, List.length_dropLast]; omega
    have c1 := sqStepC_cost_le (Z := Z) (k := k) (lo := p.1) (hi := p.2) (one := one) (zr := zr)
      hq hZ (by nlinarith)
    have c2 := lenC_cost_le (Z := Z) (l := rs) (by nlinarith)
    have c3 := cN_le_cB (a := 9) (b := rs.length) (Z := Z) (by nlinarith) (by nlinarith)
    have c4 := cN_le_cB (a := 9 * rs.length) (b := 12) (Z := Z) (by nlinarith) (by nlinarith)
    have c5 := cN_le_cB (a := k) (b := 9 * rs.length + 12) (Z := Z) (by nlinarith) (by nlinarith)
    have ih := sqLoopC_cost_le (one := one) (zr := zr) ps (k + (9 * rs.length + 12))
      (sqStepR k p.1 p.2 one rs) (sqStepQ k p.1 p.2 one rs qs) (by rw [hR]; exact hQ)
      (by rw [hR]; exact h1) hZ (by rw [hR]; omega)
    rw [hR] at ih
    simp only [sqLoopC, cost_bind, sqStepC_val, lenC_val, mulN_cost, mulN_val, addN_cost, addN_val,
      cost_pure, List.length_cons, add_one_mul]
    have e : (20 * rs.length + 30) * cB Z =
        (19 * rs.length + 27) * cB Z + rs.length * cB Z + 3 * cB Z := by ring
    omega

/-- **The cost of the counted square-root circuit.** -/
theorem usqrtC_cost_le {k : ℕ} {as : List ℕ} (hZ : 16 < 2 ^ Z)
    (h : k + (usqrtG k as).length < 2 ^ Z) (ha : as.length + 1 < 2 ^ Z) :
    (usqrtC k as).cost ≤
      (as.length + 2 * ((as.length + 1) / 2) + 6 +
        (as.length + 1) / 2 * (20 * ((as.length + 1) / 2) + 50)) * cB Z := by
  rw [usqrtG_length] at h
  set m := (as.length + 1) / 2 with hm
  have hm2 : m ≤ as.length + 1 := Nat.div_le_self _ _
  have c1 := lenC_cost_le (Z := Z) (l := as) (by omega)
  have c2 := cN_le_cB (a := as.length) (b := 1) (Z := Z) (by omega) (by omega)
  have c3 := cN_le_cB (a := as.length + 1) (b := 2) (Z := Z) (by nlinarith) (by omega)
  have c4 := cN_le_cB (a := m) (b := 1) (Z := Z) (by nlinarith) (by omega)
  have c5 := cN_le_cB (a := k) (b := 1) (Z := Z) (by omega) (by omega)
  have c6 := cN_le_cB (a := k) (b := 2) (Z := Z) (by omega) (by omega)
  have c7 := mul_cN_le (m := m + 1) (Z := Z) (by nlinarith)
  have c8 := mul_cN_le (m := m) (Z := Z) (by nlinarith)
  have c9 := sqLoopC_cost_le (Z := Z) (one := k) (zr := k + 1) (pairsOf (k + 1) as).reverse (k + 2)
    (List.replicate (m + 1) (k + 1)) (List.replicate m (k + 1)) (by simp) (by simp) hZ
    (by simp only [List.length_reverse, pairsOf_length, List.length_replicate, ← hm]; omega)
  simp only [List.length_reverse, pairsOf_length, List.length_replicate, ← hm] at c9
  simp only [usqrtC, cost_bind, lenC_val, addN_cost, addN_val, divN_cost, divN_val, repC_val,
    cost_pure, ← hm]
  simp only [repC]
  have e : (20 * (m + 1) + 30) = 20 * m + 50 := by ring
  rw [e] at c9
  nlinarith

/-! ### The gate compiler -/

/-- The constants and shifts of an extended instruction are small. -/
def xinsSmall (Z Zc : ℕ) : XIns → Prop
  | .w ins => insSmall Z Zc ins
  | _ => True

theorem xcompIns_snd_length {W z0 z1 k : ℕ} {R : ℕ → List ℕ} (hR : ∀ i, (R i).length = W)
    (ins : XIns) : (xcompIns W z0 z1 k R ins).2.length = W := by
  cases ins with
  | w ins => exact compIns_snd_length hR ins
  | div i j => simp only [xcompIns]; rw [udivQ_length, hR]
  | sqrt i =>
    simp only [xcompIns, List.length_append, List.length_replicate, usqrtQ_length, hR]
    omega

theorem xcompIns_fst_length {W z0 z1 k : ℕ} {R : ℕ → List ℕ} (hR : ∀ i, (R i).length = W)
    (ins : XIns) : (xcompIns W z0 z1 k R ins).1.length ≤ 12 * (W + 1) ^ 2 := by
  cases ins with
  | w ins => have := compIns_fst_length (z0 := z0) (z1 := z1) (k := k) hR ins; simp only [xcompIns]; nlinarith
  | div i j => simp only [xcompIns]; rw [udivG_length, hR, hR]; nlinarith
  | sqrt i =>
    simp only [xcompIns]; rw [usqrtG_length, hR]
    have hmW : (W + 1) / 2 ≤ W := by omega
    have := Nat.mul_le_mul hmW hmW
    nlinarith

theorem xcompInsC_cost_le {W z0 z1 k Zc : ℕ} {R : ℕ → List ℕ} (hR : ∀ i, (R i).length = W)
    (hZ : Z ≤ Zc) (hWc : W + 2 ≤ Zc) (hW1 : W + 1 < 2 ^ Z) (h16 : 16 < 2 ^ Z) {ins : XIns}
    (hs : xinsSmall Z Zc ins) (h : k + (xcompIns W z0 z1 k R ins).1.length < 2 ^ Z) :
    (xcompInsC W z0 z1 (2 ^ W) k R ins).cost ≤ 40 * (W + 1) ^ 2 * cB Zc := by
  have hc : cB Z ≤ cB Zc := cB_mono hZ
  cases ins with
  | w ins =>
    have := compInsC_cost_le (z0 := z0) (z1 := z1) (k := k) hR hZ hWc hW1 hs h
    calc (xcompInsC W z0 z1 (2 ^ W) k R (.w ins)).cost = (compInsC W z0 z1 (2 ^ W) k R ins).cost := rfl
      _ ≤ (W + 1) * (15 * W + 17) * cB Zc := this
      _ ≤ 40 * (W + 1) ^ 2 * cB Zc := Nat.mul_le_mul_right _ (by nlinarith)
  | div i j =>
    have := udivC_cost_le (Z := Z) (k := k) (as := R i) (bs := R j) h16 h
    rw [hR, hR] at this
    calc (xcompInsC W z0 z1 (2 ^ W) k R (.div i j)).cost = (udivC k (R i) (R j)).cost := rfl
      _ ≤ (4 * W + 3 + W * (17 * W + 15)) * cB Z := this
      _ ≤ 40 * (W + 1) ^ 2 * cB Zc := Nat.mul_le_mul (by nlinarith) hc
  | sqrt i =>
    have hlen : k + (usqrtG k (R i)).length < 2 ^ Z := h
    have c1 := usqrtC_cost_le (Z := Z) (k := k) (as := R i) h16 hlen (by rw [hR]; omega)
    rw [hR] at c1
    have c2 := lenC_cost_le (Z := Z) (l := R i) (by rw [hR]; omega)
    rw [hR] at c2
    have c3 := cN_le_cB (a := W) (b := 1) (Z := Z) (by omega) (by omega)
    have c4 := cN_le_cB (a := W + 1) (b := 2) (Z := Z) (by omega) (by omega)
    have c5 := cN_le_cB (a := W) (b := (W + 1) / 2) (Z := Z) (by omega)
      (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
    have c6 := mul_cN_le (m := W - (W + 1) / 2) (Z := Z) (by omega)
    simp only [xcompInsC, cost_bind, usqrtC_val, lenC_val, addN_cost, addN_val, divN_cost, divN_val,
      subN_cost, subN_val, repC_val, cost_pure, hR]
    simp only [repC]
    have hm : (W + 1) / 2 ≤ W + 1 := Nat.div_le_self _ _
    have hm2 : 2 * ((W + 1) / 2) ≤ W + 1 := Nat.mul_div_le (W + 1) 2
    have e1 : (W - (W + 1) / 2) * cB Z ≤ W * cB Z := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hmW : (W + 1) / 2 ≤ W := by omega
    have hmm := Nat.mul_le_mul hmW hmW
    have key : W + 2 * ((W + 1) / 2) + 6 + (W + 1) / 2 * (20 * ((W + 1) / 2) + 50) + W + 3 + W ≤
        40 * (W + 1) ^ 2 := by nlinarith
    have : (W + 2 * ((W + 1) / 2) + 6 + (W + 1) / 2 * (20 * ((W + 1) / 2) + 50) + W + 3 + W) * cB Z ≤
        40 * (W + 1) ^ 2 * cB Zc := Nat.mul_le_mul key hc
    nlinarith

theorem xcompWC_cost_le {W z0 z1 Zc : ℕ} (hZ : Z ≤ Zc) (hWc : W + 2 ≤ Zc) (hW : W + 1 < 2 ^ Z)
    (h16 : 16 < 2 ^ Z) :
    ∀ (k : ℕ) (R : ℕ → List ℕ) (n : ℕ) (prog : List XIns), (∀ i, (R i).length = W) →
      (∀ ins ∈ prog, xinsSmall Z Zc ins) →
      k + (xcomp W z0 z1 k R n prog).1.length < 2 ^ Z → n + prog.length < 2 ^ Z →
      (xcompWC W z0 z1 (2 ^ W) k R n prog).cost ≤ prog.length * (60 * (W + 1) ^ 2 * cB Zc)
  | _, R, _, [], _, _, _, _ => by simp [xcompWC]
  | k, R, n, ins :: is, hR, hs, hk, hn => by
    simp only [List.length_cons] at hn
    have hc : cB Z ≤ cB Zc := cB_mono hZ
    have hlen : (xcomp W z0 z1 k R n (ins :: is)).1.length =
        (xcompIns W z0 z1 k R ins).1.length + (xcomp W z0 z1
          (k + (xcompIns W z0 z1 k R ins).1.length)
          (Function.update R n (xcompIns W z0 z1 k R ins).2) (n + 1) is).1.length := by
      rw [xcomp, List.length_append]
    rw [hlen] at hk
    have hR' : ∀ i, (Function.update R n (xcompIns W z0 z1 k R ins).2 i).length = W := by
      intro i
      by_cases hi : i = n
      · subst hi; rw [Function.update_self, xcompIns_snd_length hR]
      · rw [Function.update_of_ne hi, hR]
    have h1 := xcompInsC_cost_le (z0 := z0) (z1 := z1) (k := k) hR hZ hWc hW h16
      (hs ins (List.mem_cons_self ..)) (by omega)
    have hfl := xcompIns_fst_length (z0 := z0) (z1 := z1) (k := k) hR ins
    have h2 := lenC_cost_le (Z := Z) (l := (xcompIns W z0 z1 k R ins).1) (by omega)
    have h3 := cN_le_cB (a := k) (b := (xcompIns W z0 z1 k R ins).1.length) (Z := Z) (by omega)
      (by omega)
    have h4 := cN_le_cB (a := n) (b := 1) (Z := Z) (by omega) (by omega)
    have ih := xcompWC_cost_le (z0 := z0) (z1 := z1) hZ hWc hW h16
      (k + (xcompIns W z0 z1 k R ins).1.length)
      (Function.update R n (xcompIns W z0 z1 k R ins).2) (n + 1) is hR'
      (fun i hi => hs i (List.mem_cons_of_mem _ hi)) (by omega) (by omega)
    simp only [xcompWC, cost_bind, xcompInsC_val, lenC_val, addN_cost, addN_val, cost_pure]
    rw [List.length_cons, add_one_mul]
    have h5 : (xcompIns W z0 z1 k R ins).1.length * cB Z ≤ 12 * (W + 1) ^ 2 * cB Zc :=
      Nat.mul_le_mul hfl hc
    have e : 60 * (W + 1) ^ 2 * cB Zc = 40 * (W + 1) ^ 2 * cB Zc +
        12 * (W + 1) ^ 2 * cB Zc + cB Zc + cB Zc + (8 * (W + 1) ^ 2 - 2) * cB Zc := by
      have : 2 ≤ 8 * (W + 1) ^ 2 := by nlinarith
      rw [Nat.sub_mul, show 8 * (W + 1) ^ 2 * cB Zc = 8 * (W + 1) ^ 2 * cB Zc from rfl]
      have h2' : 2 * cB Zc ≤ 8 * (W + 1) ^ 2 * cB Zc := Nat.mul_le_mul_right _ this
      zify [h2']
      ring
    omega

/-- **The cost of the counted circuit of an extended word program.** -/
theorem xwcircC_cost_le {W nIn Zc : ℕ} (prog : List XIns) (hZ : Z ≤ Zc) (hWc : W + 2 ≤ Zc)
    (hW1 : W + 1 < 2 ^ Z) (h16 : 16 < 2 ^ Z)
    (hk : nIn * W + 2 + (xcomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn
      prog).1.length < 2 ^ Z)
    (hn : nIn + prog.length < 2 ^ Z) (hs : ∀ ins ∈ prog, xinsSmall Z Zc ins) :
    (xwcircC W nIn prog).cost ≤
      (W + 1 + nIn * (W + 1) + prog.length * (60 * (W + 1) ^ 2) + 4) * cB Zc := by
  have hc : cB Z ≤ cB Zc := cB_mono hZ
  have hW : W < 2 ^ Z := by omega
  have h1 := pow2C_cost_le (Zc := Zc) W (by omega)
  have h2 := cN_le_cB (a := nIn) (b := W) (Z := Z) (by omega) hW
  have h3 := cN_le_cB (a := nIn * W) (b := 1) (Z := Z) (by omega) (by omega)
  have h4 := cN_le_cB (a := nIn * W) (b := 2) (Z := Z) (by omega) (by omega)
  have h5 := inTabC_cost_le (Z := Z) hW nIn (by omega) (by omega)
  have hR : ∀ i, ((fun i => ((inTabC W nIn).val).getD i (inWords W i)) i).length = W := by
    intro i; rw [inTabC_val]
    show (((List.range nIn).map (inWords W)).getD i (inWords W i)).length = W
    rw [show ((List.range nIn).map (inWords W)).getD i (inWords W i) = inWords W i from
      congrFun (inTab_get W nIn) i]
    simp [inWords]
  have h6 := xcompWC_cost_le (z0 := nIn * W) (z1 := nIn * W + 1) hZ hWc hW1 h16 (nIn * W + 2)
    (fun i => ((inTabC W nIn).val).getD i (inWords W i)) nIn prog hR hs
    (by rw [inTabC_val, inTab_get]; exact hk) hn
  simp only [xwcircC, cost_bind, pow2C_val, mulN_cost, mulN_val, addN_cost, addN_val, cost_pure]
  have h7 : nIn * ((W + 1) * cB Z) ≤ nIn * (W + 1) * cB Zc := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hc
  have e : (W + 1 + nIn * (W + 1) + prog.length * (60 * (W + 1) ^ 2) + 4) * cB Zc =
      W * cB Zc + nIn * (W + 1) * cB Zc + prog.length * (60 * (W + 1) ^ 2 * cB Zc) +
        5 * cB Zc := by ring
  omega

/-! ### The expression compiler -/

theorem xcompEC_cost_le (env : ℕ → ℕ) (x : XE) (n : ℕ) (h : n + x.size < 2 ^ Z) :
    (xcompEC env x n).cost ≤ x.size * cB Z := by
  cases x with
  | e x =>
    have := compEC_cost_le (Z := Z) env x n h
    simp only [xcompEC, cost_bind, cost_pure, XE.size]
    omega
  | div a b =>
    simp only [XE.size] at h
    have := cN_le_cB (a := n) (b := 1) (Z := Z) (by omega) (by omega)
    simp only [xcompEC, cost_bind, addN_cost, cost_pure, XE.size]
    omega
  | sqrt a =>
    simp only [XE.size] at h
    have := cN_le_cB (a := n) (b := 1) (Z := Z) (by omega) (by omega)
    simp only [xcompEC, cost_bind, addN_cost, cost_pure, XE.size]
    omega

theorem xletsCompC_cost_le : ∀ (xs : List XE) (env : ℕ → ℕ) (t n : ℕ),
    n + xletsSize xs < 2 ^ Z → t + xs.length < 2 ^ Z →
    (xletsCompC xs env t n).cost ≤ (xletsSize xs + xs.length) * cB Z
  | [], env, t, n, _, _ => by simp [xletsCompC]
  | x :: xs, env, t, n, hn, ht => by
    simp only [xletsSize, List.map_cons, List.sum_cons] at hn
    simp only [List.length_cons] at ht
    have h1 := xcompEC_cost_le (Z := Z) env x n (by omega)
    have hv := (xcompEC_val env x n).2.2
    rw [XE.comp_length] at hv
    have h2 := cN_le_cB (a := t) (b := 1) (Z := Z) (by omega) (by omega)
    have ih := xletsCompC_cost_le xs (Function.update env t (xcompEC env x n).val.2.1) (t + 1)
      (xcompEC env x n).val.2.2 (by rw [hv]; simp only [xletsSize] at hn ⊢; omega) (by omega)
    simp only [xletsCompC, cost_bind, addN_cost, addN_val, cost_pure]
    simp only [xletsSize, List.map_cons, List.sum_cons, List.length_cons]
    simp only [xletsSize] at ih
    have e1 : ((x.size + (xs.map XE.size).sum) + (xs.length + 1)) * cB Z =
        x.size * cB Z + cB Z + ((xs.map XE.size).sum + xs.length) * cB Z := by ring
    omega

/-- **The cost of the counted compiled program of an extended let-program.** -/
theorem xletsProgC_cost_le {nIn : ℕ} (xs : List XE) (hn : nIn + xletsSize xs < 2 ^ Z)
    (ht : nIn + xs.length < 2 ^ Z) :
    (xletsProgC nIn xs).cost ≤ (xletsSize xs + xs.length) * cB Z :=
  xletsCompC_cost_le (Z := Z) xs id nIn nIn hn ht

end GenX

end Refined

end LinearQuerySynthesis
