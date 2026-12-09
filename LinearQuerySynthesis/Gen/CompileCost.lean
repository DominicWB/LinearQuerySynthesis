/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.Compile

/-!
# Counted generation: the cost of the compiler

With every wire number below `2^Z` (the final wire number of the circuit), every register number
below `2^Z`, the shifts below `2^Z`, and the constants below `2^{Z_c}` with `2^W < 2^{Z_c}`
(`Z ≤ Z_c`):

* the gadgets cost `O(W)` operations each, the multiplier `O(W²)` (`addWC_cost_le` …
  `mulGC_cost_le`); an instruction costs at most `(W + 1)(15W + 17)` operations
  (`compInsC_cost_le`), and with the counting of its gates at most `25 (W + 1)²` (`compWC_cost_le`);
* **`wcircC_cost_le`**: the circuit of a word program costs at most
  `(W + 1 + nIn (W + 1) + 25 (W + 1)² |prog| + 4) · cB Z_c`;
* **`letsProgC_cost_le`**: the compiled program of a let-program costs at most
  `(letsSize es + |es|) · cB Z`.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC

variable {Z : ℕ}

theorem mul_cN_le {m Z : ℕ} (hm : m < 2 ^ Z) : m * cN m 1 ≤ m * cB Z := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  exact Nat.mul_le_mul_left _ (cN_le_cB hm (by omega))

/-! ### Gadgets -/

theorem fullAddC_cost_le {k a b c : ℕ} (h : k + 3 < 2 ^ Z) : (fullAddC k a b c).cost ≤ 2 * cB Z := by
  have h1 := cN_le_cB (a := k) (b := 2) (Z := Z) (by omega) (by omega)
  have h2 := cN_le_cB (a := k) (b := 3) (Z := Z) (by omega) (by omega)
  simp only [fullAddC, cost_bind, addN_cost, cost_pure]
  omega

theorem addWC_cost_le : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), k + 5 * as.length < 2 ^ Z →
    (addWC k as bs c).cost ≤ as.length * (4 * cB Z)
  | k, a :: as, b :: bs, c, h => by
    simp only [List.length_cons] at h
    have ih := addWC_cost_le (k + 5) as bs (k + 4) (by omega)
    have h1 := fullAddC_cost_le (k := k) (a := a) (b := b) (c := c) (Z := Z) (by omega)
    have h5 := cN_le_cB (a := k) (b := 5) (Z := Z) (by omega) (by omega)
    have h4 := cN_le_cB (a := k) (b := 4) (Z := Z) (by omega) (by omega)
    simp only [addWC, cost_bind, addN_cost, addN_val, cost_pure, List.length_cons, add_one_mul]
    omega
  | _, [], _, _, _ => by simp [addWC]
  | _, _ :: _, [], _, _ => by simp [addWC]

theorem addSumC_cost_le : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), k + 5 * as.length < 2 ^ Z →
    (addSumC k as bs c).cost ≤ as.length * (3 * cB Z)
  | k, a :: as, b :: bs, c, h => by
    simp only [List.length_cons] at h
    have ih := addSumC_cost_le (k + 5) as bs (k + 4) (by omega)
    have h1 := cN_le_cB (a := k) (b := 1) (Z := Z) (by omega) (by omega)
    have h5 := cN_le_cB (a := k) (b := 5) (Z := Z) (by omega) (by omega)
    have h4 := cN_le_cB (a := k) (b := 4) (Z := Z) (by omega) (by omega)
    simp only [addSumC, cost_bind, addN_cost, addN_val, cost_pure, List.length_cons, add_one_mul]
    omega
  | _, [], _, _, _ => by simp [addSumC]
  | _, _ :: _, [], _, _ => by simp [addSumC]

theorem notWC_cost_le : ∀ (k : ℕ) (as : List ℕ), k + as.length < 2 ^ Z →
    (notWC k as).cost ≤ as.length * cB Z
  | _, [], _ => by simp [notWC]
  | k, a :: as, h => by
    simp only [List.length_cons] at h
    have ih := notWC_cost_le (k + 1) as (by omega)
    have h1 := cN_le_cB (a := k) (b := 1) (Z := Z) (by omega) (by omega)
    simp only [notWC, cost_bind, addN_cost, addN_val, cost_pure, List.length_cons, add_one_mul]
    omega

theorem subGC_cost_le {k : ℕ} {as bs : List ℕ} {z1 : ℕ} (h : k + bs.length + 5 * as.length < 2 ^ Z) :
    (subGC k as bs z1).cost ≤ (3 * bs.length + 4 * as.length + 1) * cB Z := by
  have h1 := notWC_cost_le (Z := Z) k bs (by omega)
  have h2 := lenC_cost_le (Z := Z) (l := bs) (by omega)
  have h3 := cN_le_cB (a := k) (b := bs.length) (Z := Z) (by omega) (by omega)
  have h4 := rangeC_cost_le (u := k) (m := bs.length) (Z := Z) (by omega)
  have h5 := addWC_cost_le (Z := Z) (k + bs.length) as (List.range' k bs.length) z1 (by omega)
  simp only [subGC, cost_bind, addN_cost, addN_val, lenC_val, rangeC_val, cost_pure]
  have e : (3 * bs.length + 4 * as.length + 1) * cB Z =
      bs.length * cB Z + bs.length * cB Z + cB Z + bs.length * cB Z + as.length * (4 * cB Z) := by
    ring
  omega

theorem subOutC_cost_le {k : ℕ} {as bs : List ℕ} {z1 : ℕ}
    (h : k + bs.length + 5 * as.length < 2 ^ Z) :
    (subOutC k as bs z1).cost ≤ (2 * bs.length + 3 * as.length + 1) * cB Z := by
  have h2 := lenC_cost_le (Z := Z) (l := bs) (by omega)
  have h3 := cN_le_cB (a := k) (b := bs.length) (Z := Z) (by omega) (by omega)
  have h4 := rangeC_cost_le (u := k) (m := bs.length) (Z := Z) (by omega)
  have h5 := addSumC_cost_le (Z := Z) (k + bs.length) as (List.range' k bs.length) z1 (by omega)
  simp only [subOutC, cost_bind, addN_cost, addN_val, lenC_val, rangeC_val]
  have e : (2 * bs.length + 3 * as.length + 1) * cB Z =
      bs.length * cB Z + cB Z + bs.length * cB Z + as.length * (3 * cB Z) := by ring
  omega

theorem mulStepC_cost_le {W z0 : ℕ} {as : List ℕ} {k : ℕ} {acc : List ℕ} {j b : ℕ}
    (hacc : acc.length = W) (hj : j ≤ W) (hW : W < 2 ^ Z) (h : k + (W - j + 5 * W) < 2 ^ Z) :
    (mulStepC W z0 as k acc j b).cost ≤ (9 * W + 2) * cB Z := by
  have h1 := cN_le_cB (a := W) (b := j) (Z := Z) hW (by omega)
  have h2 := cN_le_cB (a := k) (b := W - j) (Z := Z) (by omega) (by omega)
  have h3 := rangeC_cost_le (u := k) (m := W - j) (Z := Z) (by omega)
  have h4 := mul_cN_le (m := j) (Z := Z) (by omega)
  have h5 := mul_cN_le (m := W - j) (Z := Z) (by omega)
  have h6 := addWC_cost_le (Z := Z) (k + (W - j)) acc (List.replicate j z0 ++ List.range' k (W - j))
    z0 (by omega)
  have h7 := addSumC_cost_le (Z := Z) (k + (W - j)) acc
    (List.replicate j z0 ++ List.range' k (W - j)) z0 (by omega)
  simp only [mulStepC, cost_bind, subN_cost, subN_val, addN_cost, addN_val, rangeC_val, repC_val,
    takeC_val, cost_pure]
  show cN W j + (cN k (W - j) + ((rangeC k (W - j)).cost + (j * cN j 1 +
    ((W - j) * cN (W - j) 1 + ((addWC (k + (W - j)) acc
      (List.replicate j z0 ++ List.range' k (W - j)) z0).cost + ((addSumC (k + (W - j)) acc
      (List.replicate j z0 ++ List.range' k (W - j)) z0).cost + 0)))))) ≤ _
  rw [hacc] at h6 h7
  have e1 : (W - j) * cB Z + j * cB Z = W * cB Z := by rw [← Nat.add_mul, Nat.sub_add_cancel hj]
  have e2 : (W - j) * cB Z ≤ W * cB Z := Nat.mul_le_mul_right _ (Nat.sub_le W j)
  nlinarith

theorem mulStep_snd_length {W z0 : ℕ} {as : List ℕ} (k : ℕ) {acc : List ℕ} {j b : ℕ}
    (hacc : acc.length = W) (hj : j ≤ W) : (mulStep W z0 as k acc j b).2.length = W := by
  simp only [mulStep]
  rw [addSum_length _ _ _ _ (by simp [hacc]; omega), hacc]

theorem mulAux_length (W z0 : ℕ) (as : List ℕ) (has : as.length = W) :
    ∀ (k : ℕ) (acc : List ℕ) (j : ℕ) (bs : List ℕ), acc.length = W → j + bs.length ≤ W →
      (mulAux W z0 as k acc j bs).2.length = W ∧
        (mulAux W z0 as k acc j bs).1.length ≤ bs.length * (6 * W)
  | _, acc, _, [], hacc, _ => ⟨hacc, by simp [mulAux]⟩
  | k, acc, j, b :: bs, hacc, hj => by
    simp only [List.length_cons] at hj
    have hl := mulStep_length (W := W) (z0 := z0) (as := as) (acc := acc) (j := j) (b := b) k has
      hacc (by omega)
    have hs := mulStep_snd_length (W := W) (z0 := z0) (as := as) (acc := acc) (j := j) (b := b) k
      hacc (by omega)
    obtain ⟨r1, r2⟩ := mulAux_length W z0 as has (k + (mulStep W z0 as k acc j b).1.length)
      (mulStep W z0 as k acc j b).2 (j + 1) bs hs (by omega)
    have e1 : (mulAux W z0 as k acc j (b :: bs)).1 = (mulStep W z0 as k acc j b).1 ++
        (mulAux W z0 as (k + (mulStep W z0 as k acc j b).1.length) (mulStep W z0 as k acc j b).2
          (j + 1) bs).1 := rfl
    have e2 : (mulAux W z0 as k acc j (b :: bs)).2 =
        (mulAux W z0 as (k + (mulStep W z0 as k acc j b).1.length) (mulStep W z0 as k acc j b).2
          (j + 1) bs).2 := rfl
    refine ⟨by rw [e2]; exact r1, ?_⟩
    rw [e1, List.length_append, List.length_cons, add_one_mul]
    omega

theorem mulAuxC_cost_le {W z0 : ℕ} {as : List ℕ} (has : as.length = W) (hW : W < 2 ^ Z) :
    ∀ (k : ℕ) (acc : List ℕ) (j : ℕ) (bs : List ℕ), acc.length = W → j + bs.length ≤ W →
      k + (mulAux W z0 as k acc j bs).1.length < 2 ^ Z →
      (mulAuxC W z0 as k acc j bs).cost ≤ bs.length * ((15 * W + 4) * cB Z)
  | _, acc, _, [], _, _, _ => by simp [mulAuxC]
  | k, acc, j, b :: bs, hacc, hj, h => by
    simp only [List.length_cons] at hj
    have hl := mulStep_length (W := W) (z0 := z0) (as := as) (acc := acc) (j := j) (b := b) k has
      hacc (by omega)
    have hs := mulStep_snd_length (W := W) (z0 := z0) (as := as) (acc := acc) (j := j) (b := b) k
      hacc (by omega)
    have e1 : (mulAux W z0 as k acc j (b :: bs)).1 = (mulStep W z0 as k acc j b).1 ++
        (mulAux W z0 as (k + (mulStep W z0 as k acc j b).1.length) (mulStep W z0 as k acc j b).2
          (j + 1) bs).1 := rfl
    have hlen : (mulAux W z0 as k acc j (b :: bs)).1.length =
        (mulStep W z0 as k acc j b).1.length + (mulAux W z0 as
          (k + (mulStep W z0 as k acc j b).1.length) (mulStep W z0 as k acc j b).2 (j + 1) bs).1.length :=
      by rw [e1, List.length_append]
    rw [hlen] at h
    have h1 := mulStepC_cost_le (z0 := z0) (as := as) (k := k) (j := j) (b := b) hacc (by omega) hW
      (Z := Z) (by omega)
    have h2 := lenC_cost_le (Z := Z) (l := (mulStep W z0 as k acc j b).1) (by omega)
    have h3 := cN_le_cB (a := k) (b := (mulStep W z0 as k acc j b).1.length) (Z := Z) (by omega)
      (by omega)
    have h4 := cN_le_cB (a := j) (b := 1) (Z := Z) (by omega) (by omega)
    have ih := mulAuxC_cost_le (z0 := z0) has hW (k + (mulStep W z0 as k acc j b).1.length)
      (mulStep W z0 as k acc j b).2 (j + 1) bs hs (by omega) (by omega)
    simp only [mulAuxC, cost_bind, mulStepC_val, lenC_val, addN_cost, addN_val, cost_pure]
    rw [hl] at h2
    rw [List.length_cons, add_one_mul]
    have e2 : (W - j + 5 * W) * cB Z ≤ 6 * W * cB Z := Nat.mul_le_mul_right _ (by omega)
    linarith

theorem mulGC_cost_le {W z0 k : ℕ} {as bs : List ℕ} (has : as.length = W) (hbs : bs.length = W)
    (hW : W < 2 ^ Z) (h : k + (mulG W z0 k as bs).1.length < 2 ^ Z) :
    (mulGC W z0 k as bs).cost ≤ (W + 1) * ((15 * W + 5) * cB Z) := by
  have h1 := mul_cN_le (m := W) (Z := Z) hW
  have h2 := mulAuxC_cost_le (z0 := z0) has hW k (List.replicate W z0) 0 bs (by simp) (by omega) h
  simp only [mulGC, cost_bind, repC_val]
  show W * cN W 1 + (mulAuxC W z0 as k (List.replicate W z0) 0 bs).cost ≤ _
  rw [hbs] at h2
  nlinarith

theorem natGC_cost_le {Zc : ℕ} (h2 : 2 < 2 ^ Zc) : ∀ (W m : ℕ), W < 2 ^ Zc → m < 2 ^ Zc →
    (natGC W m).cost ≤ W * (3 * cB Zc)
  | 0, _, _, _ => by simp [natGC]
  | W + 1, m, hW, hm => by
    have h1 := cN_le_cB (a := W + 1) (b := 1) (Z := Zc) hW (by omega)
    have h2' := cN_le_cB (a := m) (b := 2) (Z := Zc) hm h2
    have ih := natGC_cost_le h2 W (m / 2) (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) hm)
    simp only [natGC, cost_bind, subN_cost, modN_cost, divN_cost, divN_val, cost_pure, add_one_mul]
    omega

theorem topWC_cost_le {as : List ℕ} (h' : as.length + 1 < 2 ^ Z) :
    (topWC as).cost ≤ (2 * as.length + 1) * cB Z := by
  have h : as.length < 2 ^ Z := by omega
  have h1 := lenC_cost_le (Z := Z) (l := as) h
  have h2 := cN_le_cB (a := as.length) (b := 1) (Z := Z) h (by omega)
  have h3 := mul_cN_le (m := as.length - 1) (Z := Z) (by omega)
  simp only [topWC, cost_bind, lenC_val, subN_cost, subN_val]
  show (lenC as).cost + (cN as.length 1 + (as.length - 1) * cN (as.length - 1) 1) ≤ _
  have e : (2 * as.length + 1) * cB Z = as.length * cB Z + cB Z + as.length * cB Z := by ring
  have : (as.length - 1) * cB Z ≤ as.length * cB Z := Nat.mul_le_mul_right _ (by omega)
  omega

theorem sarWC_cost_le {as : List ℕ} {c : ℕ} (h' : as.length + 1 < 2 ^ Z) (hc : c < 2 ^ Z) :
    (sarWC as c).cost ≤ (5 * as.length + 2) * cB Z := by
  have h : as.length < 2 ^ Z := by omega
  have h1 := topWC_cost_le (Z := Z) h'
  have h2 := lenC_cost_le (Z := Z) (l := as) h
  have h3 := cN_le_cB (a := c) (b := as.length) (Z := Z) hc h
  simp only [sarWC, cost_bind, topWC_val, lenC_val, ltN_cost, ltN_val, cost_pure]
  set m := if decide (c < as.length) = true then c else as.length with hm
  have hml : m ≤ as.length := by rw [hm]; split_ifs with hh <;> simp at hh <;> omega
  have h4 := mul_cN_le (m := m) (Z := Z) (by omega)
  show (topWC as).cost + ((lenC as).cost + (cN c as.length + (m * cN m 1 + (m * cN m 1 + 0)))) ≤ _
  have h5 : m * cB Z ≤ as.length * cB Z := Nat.mul_le_mul_right _ hml
  have e : (5 * as.length + 2) * cB Z = (2 * as.length + 1) * cB Z + as.length * cB Z + cB Z +
      as.length * cB Z + as.length * cB Z := by ring
  omega

/-! ### Instructions -/

/-- The constants and shifts of an instruction are small. -/
def insSmall (Z Zc : ℕ) : WIns → Prop
  | .cst c => c.natAbs < 2 ^ Zc
  | .sar _ c => c < 2 ^ Z
  | _ => True

theorem compIns_snd_length {W z0 z1 k : ℕ} {R : ℕ → List ℕ} (hR : ∀ i, (R i).length = W)
    (ins : WIns) : (compIns W z0 z1 k R ins).2.length = W := by
  cases ins with
  | cst c => simp [compIns]
  | add i j => simp only [compIns]; rw [addSum_length _ _ _ _ (by rw [hR, hR]), hR]
  | sub i j =>
    simp only [compIns, subOut]
    rw [addSum_length _ _ _ _ (by rw [List.length_range', hR, hR]), hR]
  | mul i j =>
    exact (mulAux_length W z0 (R i) (hR i) k _ 0 (R j) (by simp) (by rw [hR]; omega)).1
  | sar i c => simp only [compIns]; rw [sarW_length, hR]

theorem compIns_fst_length {W z0 z1 k : ℕ} {R : ℕ → List ℕ} (hR : ∀ i, (R i).length = W)
    (ins : WIns) : (compIns W z0 z1 k R ins).1.length ≤ 6 * (W + 1) ^ 2 := by
  cases ins with
  | cst c => simp only [compIns, natG_length]; nlinarith
  | add i j => simp only [compIns]; rw [addW_length _ _ _ _ (by rw [hR, hR]), hR]; nlinarith
  | sub i j => simp only [compIns]; rw [subG_length _ _ _ _ (by rw [hR, hR]), hR]; nlinarith
  | mul i j =>
    have := (mulAux_length W z0 (R i) (hR i) k (List.replicate W z0) 0 (R j) (by simp)
      (by rw [hR]; omega)).2
    simp only [compIns, mulG]
    rw [hR] at this
    nlinarith
  | sar i c => simp [compIns]

theorem compInsC_cost_le {W z0 z1 k Zc : ℕ} {R : ℕ → List ℕ} (hR : ∀ i, (R i).length = W)
    (hZ : Z ≤ Zc) (hWc : W + 2 ≤ Zc) (hW1 : W + 1 < 2 ^ Z) {ins : WIns} (hs : insSmall Z Zc ins)
    (h : k + (compIns W z0 z1 k R ins).1.length < 2 ^ Z) :
    (compInsC W z0 z1 (2 ^ W) k R ins).cost ≤ (W + 1) * (15 * W + 17) * cB Zc := by
  have hc : cB Z ≤ cB Zc := cB_mono hZ
  have hW : W < 2 ^ Z := by omega
  have hWZ : 2 ^ W < 2 ^ Zc := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2Zc : 2 < 2 ^ Zc := by
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ Zc := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hWZc : W < 2 ^ Zc := lt_of_lt_of_le hW (Nat.pow_le_pow_right (by norm_num) hZ)
  cases ins with
  | cst c =>
    simp only [insSmall] at hs
    simp only [compIns, natG_length] at h
    have hm : (c % (2 ^ W : ℕ)).toNat < 2 ^ Zc := by
      have h0 : (0 : ℤ) ≤ c % (2 ^ W : ℕ) := Int.emod_nonneg _ (by positivity)
      have h1 : c % (2 ^ W : ℕ) < (2 ^ W : ℕ) := Int.emod_lt_of_pos _ (by positivity)
      have : (c % (2 ^ W : ℕ)).toNat < 2 ^ W := by omega
      omega
    have h1 : cI c (2 ^ W : ℕ) ≤ cB Zc := cI_le_cB hs (by simpa using hWZ)
    have h2 := natGC_cost_le (Zc := Zc) h2Zc W _ hWZc hm
    have h3 := rangeC_cost_le (u := k) (m := W) (Z := Z) h
    simp only [compInsC, cost_bind, emodI_cost, emodI_val, cost_pure]
    have h4 : W * cB Z ≤ W * cB Zc := Nat.mul_le_mul_left _ hc
    have e : (W + 1) * (15 * W + 17) * cB Zc = cB Zc + W * (3 * cB Zc) + W * cB Zc +
        (15 * W ^ 2 + 28 * W + 16) * cB Zc := by ring
    have : 0 ≤ (15 * W ^ 2 + 28 * W + 16) * cB Zc := Nat.zero_le _
    omega
  | add i j =>
    simp only [compIns] at h
    rw [addW_length _ _ _ _ (by rw [hR, hR]), hR] at h
    have h1 := addWC_cost_le (Z := Z) k (R i) (R j) z0 (by rw [hR]; omega)
    have h2 := addSumC_cost_le (Z := Z) k (R i) (R j) z0 (by rw [hR]; omega)
    rw [hR] at h1 h2
    simp only [compInsC, cost_bind, cost_pure]
    have e : (W + 1) * (15 * W + 17) * cB Zc = W * (4 * cB Zc) + W * (3 * cB Zc) +
        (15 * W ^ 2 + 25 * W + 17) * cB Zc := by ring
    have h3 : W * (4 * cB Z) ≤ W * (4 * cB Zc) := Nat.mul_le_mul_left _ (by omega)
    have h4 : W * (3 * cB Z) ≤ W * (3 * cB Zc) := Nat.mul_le_mul_left _ (by omega)
    have : 0 ≤ (15 * W ^ 2 + 25 * W + 17) * cB Zc := Nat.zero_le _
    omega
  | sub i j =>
    simp only [compIns] at h
    rw [subG_length _ _ _ _ (by rw [hR, hR]), hR] at h
    have h1 := subGC_cost_le (Z := Z) (k := k) (as := R i) (bs := R j) (z1 := z1)
      (by rw [hR, hR]; omega)
    have h2 := subOutC_cost_le (Z := Z) (k := k) (as := R i) (bs := R j) (z1 := z1)
      (by rw [hR, hR]; omega)
    rw [hR, hR] at h1 h2
    simp only [compInsC, cost_bind, cost_pure]
    have h3 : (3 * W + 4 * W + 1) * cB Z ≤ (3 * W + 4 * W + 1) * cB Zc :=
      Nat.mul_le_mul_left _ hc
    have h4 : (2 * W + 3 * W + 1) * cB Z ≤ (2 * W + 3 * W + 1) * cB Zc :=
      Nat.mul_le_mul_left _ hc
    have e : (W + 1) * (15 * W + 17) * cB Zc = (3 * W + 4 * W + 1) * cB Zc +
        (2 * W + 3 * W + 1) * cB Zc + (15 * W ^ 2 + 20 * W + 15) * cB Zc := by ring
    have : 0 ≤ (15 * W ^ 2 + 20 * W + 15) * cB Zc := Nat.zero_le _
    omega
  | mul i j =>
    have h1 := mulGC_cost_le (Z := Z) (z0 := z0) (k := k) (hR i) (hR j) hW h
    simp only [compInsC]
    have h3 : (W + 1) * ((15 * W + 5) * cB Z) ≤ (W + 1) * ((15 * W + 5) * cB Zc) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
    have e : (W + 1) * (15 * W + 17) * cB Zc = (W + 1) * ((15 * W + 5) * cB Zc) +
        (12 * W + 12) * cB Zc := by ring
    have : 0 ≤ (12 * W + 12) * cB Zc := Nat.zero_le _
    omega
  | sar i c =>
    simp only [insSmall] at hs
    have h1 := sarWC_cost_le (Z := Z) (as := R i) (c := c) (by rw [hR]; exact hW1) hs
    rw [hR] at h1
    simp only [compInsC, cost_bind, cost_pure]
    have h3 : (5 * W + 2) * cB Z ≤ (5 * W + 2) * cB Zc := Nat.mul_le_mul_left _ hc
    have e : (W + 1) * (15 * W + 17) * cB Zc = (5 * W + 2) * cB Zc +
        (15 * W ^ 2 + 27 * W + 15) * cB Zc := by ring
    have : 0 ≤ (15 * W ^ 2 + 27 * W + 15) * cB Zc := Nat.zero_le _
    omega

/-! ### Programs -/

theorem compWC_cost_le {W z0 z1 Zc : ℕ} (hZ : Z ≤ Zc) (hWc : W + 2 ≤ Zc) (hW : W + 1 < 2 ^ Z) :
    ∀ (k : ℕ) (R : ℕ → List ℕ) (n : ℕ) (prog : List WIns), (∀ i, (R i).length = W) →
      (∀ ins ∈ prog, insSmall Z Zc ins) →
      k + (SLC.comp W z0 z1 k R n prog).1.length < 2 ^ Z → n + prog.length < 2 ^ Z →
      (compWC W z0 z1 (2 ^ W) k R n prog).cost ≤ prog.length * (25 * (W + 1) ^ 2 * cB Zc)
  | _, R, _, [], _, _, _, _ => by simp [compWC]
  | k, R, n, ins :: is, hR, hs, hk, hn => by
    simp only [List.length_cons] at hn
    have hc : cB Z ≤ cB Zc := cB_mono hZ
    have e1 : (SLC.comp W z0 z1 k R n (ins :: is)).1 = (compIns W z0 z1 k R ins).1 ++
        (SLC.comp W z0 z1 (k + (compIns W z0 z1 k R ins).1.length)
          (Function.update R n (compIns W z0 z1 k R ins).2) (n + 1) is).1 := rfl
    have hlen : (SLC.comp W z0 z1 k R n (ins :: is)).1.length =
        (compIns W z0 z1 k R ins).1.length + (SLC.comp W z0 z1
          (k + (compIns W z0 z1 k R ins).1.length)
          (Function.update R n (compIns W z0 z1 k R ins).2) (n + 1) is).1.length := by
      rw [e1, List.length_append]
    rw [hlen] at hk
    have hR' : ∀ i, (Function.update R n (compIns W z0 z1 k R ins).2 i).length = W := by
      intro i
      by_cases hi : i = n
      · subst hi; rw [Function.update_self, compIns_snd_length hR]
      · rw [Function.update_of_ne hi, hR]
    have h1 := compInsC_cost_le (z0 := z0) (z1 := z1) (k := k) hR hZ hWc hW
      (hs ins (List.mem_cons_self ..)) (by omega)
    have hfl := compIns_fst_length (z0 := z0) (z1 := z1) (k := k) hR ins
    have h2 := lenC_cost_le (Z := Z) (l := (compIns W z0 z1 k R ins).1) (by omega)
    have h3 := cN_le_cB (a := k) (b := (compIns W z0 z1 k R ins).1.length) (Z := Z) (by omega)
      (by omega)
    have h4 := cN_le_cB (a := n) (b := 1) (Z := Z) (by omega) (by omega)
    have ih := compWC_cost_le (z0 := z0) (z1 := z1) hZ hWc hW (k + (compIns W z0 z1 k R ins).1.length)
      (Function.update R n (compIns W z0 z1 k R ins).2) (n + 1) is hR'
      (fun i hi => hs i (List.mem_cons_of_mem _ hi)) (by omega) (by omega)
    simp only [compWC, cost_bind, compInsC_val, lenC_val, addN_cost, addN_val, cost_pure]
    rw [List.length_cons, add_one_mul]
    have h5 : (compIns W z0 z1 k R ins).1.length * cB Z ≤ 6 * (W + 1) ^ 2 * cB Zc :=
      Nat.mul_le_mul hfl hc
    have e : 25 * (W + 1) ^ 2 * cB Zc = (W + 1) * (15 * W + 17) * cB Zc +
        6 * (W + 1) ^ 2 * cB Zc + cB Zc + cB Zc + (4 * W ^ 2 + 6 * W) * cB Zc := by ring
    have : 0 ≤ (4 * W ^ 2 + 6 * W) * cB Zc := Nat.zero_le _
    omega

theorem inTabC_cost_le {W : ℕ} (hW : W < 2 ^ Z) : ∀ m, m * W < 2 ^ Z → m < 2 ^ Z →
    (inTabC W m).cost ≤ m * ((W + 1) * cB Z)
  | 0, _, _ => by simp [inTabC]
  | m + 1, h, hm => by
    rw [add_one_mul] at h
    have ih := inTabC_cost_le hW m (by omega) (by omega)
    have h1 := cN_le_cB (a := m) (b := W) (Z := Z) (by omega) hW
    have h2 := rangeC_cost_le (u := m * W) (m := W) (Z := Z) h
    simp only [inTabC, cost_bind, mulN_cost, mulN_val, cost_pure]
    linarith

theorem pow2C_cost_le {Zc : ℕ} : ∀ W, W + 1 ≤ Zc → (pow2C W).cost ≤ W * cB Zc
  | 0, _ => by simp [pow2C]
  | W + 1, h => by
    have ih := pow2C_cost_le (Zc := Zc) W (by omega)
    have h1 := cN_le_cB (a := 2 ^ W) (b := 2) (Z := Zc)
      (Nat.pow_lt_pow_right (by norm_num) (by omega))
      (by calc 2 = 2 ^ 1 := by norm_num
            _ < 2 ^ Zc := Nat.pow_lt_pow_right (by norm_num) (by omega))
    simp only [pow2C, cost_bind, mulN_cost, pow2C_val, add_one_mul]
    omega

/-- **The cost of the counted circuit of a word program.** -/
theorem wcircC_cost_le {W nIn Zc : ℕ} (prog : List WIns) (hZ : Z ≤ Zc) (hWc : W + 2 ≤ Zc)
    (hW1 : W + 1 < 2 ^ Z)
    (hk : nIn * W + 2 + (SLC.comp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn
      prog).1.length < 2 ^ Z)
    (hn : nIn + prog.length < 2 ^ Z) (hs : ∀ ins ∈ prog, insSmall Z Zc ins) :
    (wcircC W nIn prog).cost ≤
      (W + 1 + nIn * (W + 1) + prog.length * (25 * (W + 1) ^ 2) + 4) * cB Zc := by
  have hc : cB Z ≤ cB Zc := cB_mono hZ
  have hW : W < 2 ^ Z := by omega
  have h1 := pow2C_cost_le (Zc := Zc) W (by omega)
  have h2 := cN_le_cB (a := nIn) (b := W) (Z := Z) (by omega) hW
  have h3 := cN_le_cB (a := nIn * W) (b := 1) (Z := Z) (by omega) (by omega)
  have h4 := cN_le_cB (a := nIn * W) (b := 2) (Z := Z) (by omega) (by omega)
  have h5 := inTabC_cost_le (Z := Z) hW nIn (by omega) (by omega)
  have hR : ∀ i, ((fun i => ((inTabC W nIn).val).getD i (inWords W i)) i).length = W := by
    intro i; rw [inTabC_val]; show (((List.range nIn).map (inWords W)).getD i (inWords W i)).length = W
    rw [show ((List.range nIn).map (inWords W)).getD i (inWords W i) = inWords W i from
      congrFun (inTab_get W nIn) i]
    simp [inWords]
  have h6 := compWC_cost_le (z0 := nIn * W) (z1 := nIn * W + 1) hZ hWc hW1 (nIn * W + 2)
    (fun i => ((inTabC W nIn).val).getD i (inWords W i)) nIn prog hR hs
    (by rw [inTabC_val, inTab_get]; exact hk) hn
  simp only [wcircC, cost_bind, pow2C_val, mulN_cost, mulN_val, addN_cost, addN_val, cost_pure]
  have h7 : nIn * ((W + 1) * cB Z) ≤ nIn * (W + 1) * cB Zc := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hc
  have e : (W + 1 + nIn * (W + 1) + prog.length * (25 * (W + 1) ^ 2) + 4) * cB Zc =
      W * cB Zc + nIn * (W + 1) * cB Zc + prog.length * (25 * (W + 1) ^ 2 * cB Zc) +
        5 * cB Zc := by ring
  omega

/-! ### The expression compiler -/

/-- The constants and shifts of an expression are small. -/
def expSmall (Z Zc : ℕ) : WExp → Prop
  | .var _ => True
  | .cst c => c.natAbs < 2 ^ Zc
  | .add a b => expSmall Z Zc a ∧ expSmall Z Zc b
  | .sub a b => expSmall Z Zc a ∧ expSmall Z Zc b
  | .mul a b => expSmall Z Zc a ∧ expSmall Z Zc b
  | .sar a c => expSmall Z Zc a ∧ c < 2 ^ Z

theorem compEC_cost_le (env : ℕ → ℕ) : ∀ (e : WExp) (n : ℕ), n + e.size < 2 ^ Z →
    (compEC env e n).cost ≤ e.size * cB Z
  | .var t, n, _ => by simp [compEC]
  | .cst c, n, h => by
    simp only [WExp.size] at h
    have := cN_le_cB (a := n) (b := 1) (Z := Z) (by omega) (by omega)
    simp only [compEC, cost_bind, addN_cost, cost_pure, WExp.size]
    omega
  | .add a b, n, h => by
    simp only [WExp.size] at h
    have ha := compEC_cost_le env a n (by omega)
    have hv := (compEC_val env a n).2.2
    rw [WExp.comp_length] at hv
    have hb := compEC_cost_le env b (compEC env a n).val.2.2 (by rw [hv]; omega)
    have hvb := (compEC_val env b (compEC env a n).val.2.2).2.2
    rw [WExp.comp_length] at hvb
    have h1 := cN_le_cB (a := (compEC env b (compEC env a n).val.2.2).val.2.2) (b := 1) (Z := Z)
      (by omega) (by omega)
    simp only [compEC, cost_bind, addN_cost, cost_pure, WExp.size]
    have e : (a.size + b.size + 1) * cB Z = a.size * cB Z + b.size * cB Z + cB Z := by ring
    omega
  | .sub a b, n, h => by
    simp only [WExp.size] at h
    have ha := compEC_cost_le env a n (by omega)
    have hv := (compEC_val env a n).2.2
    rw [WExp.comp_length] at hv
    have hb := compEC_cost_le env b (compEC env a n).val.2.2 (by rw [hv]; omega)
    have hvb := (compEC_val env b (compEC env a n).val.2.2).2.2
    rw [WExp.comp_length] at hvb
    have h1 := cN_le_cB (a := (compEC env b (compEC env a n).val.2.2).val.2.2) (b := 1) (Z := Z)
      (by omega) (by omega)
    simp only [compEC, cost_bind, addN_cost, cost_pure, WExp.size]
    have e : (a.size + b.size + 1) * cB Z = a.size * cB Z + b.size * cB Z + cB Z := by ring
    omega
  | .mul a b, n, h => by
    simp only [WExp.size] at h
    have ha := compEC_cost_le env a n (by omega)
    have hv := (compEC_val env a n).2.2
    rw [WExp.comp_length] at hv
    have hb := compEC_cost_le env b (compEC env a n).val.2.2 (by rw [hv]; omega)
    have hvb := (compEC_val env b (compEC env a n).val.2.2).2.2
    rw [WExp.comp_length] at hvb
    have h1 := cN_le_cB (a := (compEC env b (compEC env a n).val.2.2).val.2.2) (b := 1) (Z := Z)
      (by omega) (by omega)
    simp only [compEC, cost_bind, addN_cost, cost_pure, WExp.size]
    have e : (a.size + b.size + 1) * cB Z = a.size * cB Z + b.size * cB Z + cB Z := by ring
    omega
  | .sar a c, n, h => by
    simp only [WExp.size] at h
    have ha := compEC_cost_le env a n (by omega)
    have hv := (compEC_val env a n).2.2
    rw [WExp.comp_length] at hv
    have h1 := cN_le_cB (a := (compEC env a n).val.2.2) (b := 1) (Z := Z) (by rw [hv]; omega)
      (by omega)
    simp only [compEC, cost_bind, addN_cost, cost_pure, WExp.size]
    have e : (a.size + 1) * cB Z = a.size * cB Z + cB Z := by ring
    omega

theorem letsCompC_cost_le : ∀ (es : List WExp) (env : ℕ → ℕ) (t n : ℕ),
    n + letsSize es < 2 ^ Z → t + es.length < 2 ^ Z →
    (letsCompC es env t n).cost ≤ (letsSize es + es.length) * cB Z
  | [], env, t, n, _, _ => by simp [letsCompC]
  | e :: es, env, t, n, hn, ht => by
    simp only [letsSize, List.map_cons, List.sum_cons] at hn
    simp only [List.length_cons] at ht
    have h1 := compEC_cost_le (Z := Z) env e n (by omega)
    have hv := (compEC_val env e n).2.2
    rw [WExp.comp_length] at hv
    have h2 := cN_le_cB (a := t) (b := 1) (Z := Z) (by omega) (by omega)
    have ih := letsCompC_cost_le es (Function.update env t (compEC env e n).val.2.1) (t + 1)
      (compEC env e n).val.2.2 (by rw [hv]; simp only [letsSize] at hn ⊢; omega) (by omega)
    simp only [letsCompC, cost_bind, addN_cost, addN_val, cost_pure]
    simp only [letsSize, List.map_cons, List.sum_cons, List.length_cons]
    simp only [letsSize] at ih
    have e1 : ((e.size + (es.map WExp.size).sum) + (es.length + 1)) * cB Z =
        e.size * cB Z + cB Z + ((es.map WExp.size).sum + es.length) * cB Z := by ring
    omega

/-- **The cost of the counted compiled program of a let-program.** -/
theorem letsProgC_cost_le {nIn : ℕ} (es : List WExp) (hn : nIn + letsSize es < 2 ^ Z)
    (ht : nIn + es.length < 2 ^ Z) :
    (letsProgC nIn es).cost ≤ (letsSize es + es.length) * cB Z := by
  have := letsCompC_cost_le (Z := Z) es id nIn nIn hn ht
  simp only [letsProgC, cost_bind, cost_pure]
  omega

end Gen

end LinearQuerySynthesis
