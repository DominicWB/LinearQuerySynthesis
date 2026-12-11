import LinearQuerySynthesis.Refined.GenXCost

set_option autoImplicit false

/-!
The package's `GenX.xcompWC_cost_le` charges every instruction `60 (W + 1)² cB`. Only the multiplication,
division and square root cost `Θ(W²)`; they also write `Θ(W²)` gates (`mulAux_length_ge`, `udivG_length`,
`usqrtG_length`). The constant, addition, subtraction and shift cost `O(W)`. Hence:

* **`compInsC_cost_sharp`**: a word instruction costs at most `(3 L + 20 (W + 1)) cB Zc`, `L` its gates;
* **`xcompInsC_cost_sharp`**: an extended instruction at most `(20 L + 60 (W + 1)) cB Zc`;
* **`xcompWC_cost_sharp`**: a program at most `21 G cB Zc + |prog| · 62 (W + 1) cB Zc`, `G` its gates.

This is the accounting in Appendix H.5, “Evaluation and generation” (`O(S v²)`: a constant number of operations
per gate) at the instruction level.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenX

namespace W1kS

open Exec SLC Gen XC

variable {Z : ℕ}

/-- **The schoolbook multiplier writes at least `5 W` gates per bit of the multiplier.** -/
theorem mulAux_length_ge (W z0 : ℕ) (as : List ℕ) (has : as.length = W) :
    ∀ (k : ℕ) (acc : List ℕ) (j : ℕ) (bs : List ℕ), acc.length = W → j + bs.length ≤ W →
      bs.length * (5 * W) ≤ (mulAux W z0 as k acc j bs).1.length
  | _, _, _, [], _, _ => by simp
  | k, acc, j, b :: bs, hacc, hj => by
    simp only [List.length_cons] at hj
    have hl := mulStep_length (W := W) (z0 := z0) (as := as) (acc := acc) (j := j) (b := b) k has
      hacc (by omega)
    have hs := mulStep_snd_length (W := W) (z0 := z0) (as := as) (acc := acc) (j := j) (b := b) k
      hacc (by omega)
    have ih := mulAux_length_ge W z0 as has (k + (mulStep W z0 as k acc j b).1.length)
      (mulStep W z0 as k acc j b).2 (j + 1) bs hs (by omega)
    have e1 : (mulAux W z0 as k acc j (b :: bs)).1 = (mulStep W z0 as k acc j b).1 ++
        (mulAux W z0 as (k + (mulStep W z0 as k acc j b).1.length) (mulStep W z0 as k acc j b).2
          (j + 1) bs).1 := rfl
    have h5 : 5 * W ≤ (mulStep W z0 as k acc j b).1.length := by rw [hl]; omega
    rw [e1, List.length_append, List.length_cons, Nat.add_mul, one_mul]
    omega

/-- **A word instruction costs at most `(3 L + 20 (W + 1)) cB Zc`**, `L` the gates it writes. -/
theorem compInsC_cost_sharp {W z0 z1 k Zc : ℕ} {R : ℕ → List ℕ} (hR : ∀ i, (R i).length = W)
    (hZ : Z ≤ Zc) (hWc : W + 2 ≤ Zc) (hW1 : W + 1 < 2 ^ Z) {ins : WIns} (hs : insSmall Z Zc ins)
    (h : k + (compIns W z0 z1 k R ins).1.length < 2 ^ Z) :
    (compInsC W z0 z1 (2 ^ W) k R ins).cost ≤
      (3 * (compIns W z0 z1 k R ins).1.length + 20 * (W + 1)) * cB Zc := by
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
    have e : cB Zc + W * (3 * cB Zc) + W * cB Zc = (4 * W + 1) * cB Zc := by ring
    have h5 : (4 * W + 1) * cB Zc ≤ (3 * (compIns W z0 z1 k R (.cst c)).1.length + 20 * (W + 1)) * cB Zc :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  | add i j =>
    simp only [compIns] at h
    rw [addW_length _ _ _ _ (by rw [hR, hR]), hR] at h
    have h1 := addWC_cost_le (Z := Z) k (R i) (R j) z0 (by rw [hR]; omega)
    have h2 := addSumC_cost_le (Z := Z) k (R i) (R j) z0 (by rw [hR]; omega)
    rw [hR] at h1 h2
    simp only [compInsC, cost_bind, cost_pure]
    have h3 : W * (4 * cB Z) ≤ W * (4 * cB Zc) := Nat.mul_le_mul_left _ (by omega)
    have h4 : W * (3 * cB Z) ≤ W * (3 * cB Zc) := Nat.mul_le_mul_left _ (by omega)
    have e : W * (4 * cB Zc) + W * (3 * cB Zc) = (7 * W) * cB Zc := by ring
    have h5 : (7 * W) * cB Zc ≤ (3 * (compIns W z0 z1 k R (.add i j)).1.length + 20 * (W + 1)) * cB Zc :=
      Nat.mul_le_mul_right _ (by omega)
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
    have h3 : (3 * W + 4 * W + 1) * cB Z ≤ (3 * W + 4 * W + 1) * cB Zc := Nat.mul_le_mul_left _ hc
    have h4 : (2 * W + 3 * W + 1) * cB Z ≤ (2 * W + 3 * W + 1) * cB Zc := Nat.mul_le_mul_left _ hc
    have e : (3 * W + 4 * W + 1) * cB Zc + (2 * W + 3 * W + 1) * cB Zc = (12 * W + 2) * cB Zc := by ring
    have h5 : (12 * W + 2) * cB Zc ≤ (3 * (compIns W z0 z1 k R (.sub i j)).1.length + 20 * (W + 1)) * cB Zc :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  | mul i j =>
    have h1 := mulGC_cost_le (Z := Z) (z0 := z0) (k := k) (hR i) (hR j) hW h
    have hL := mulAux_length_ge W z0 (R i) (hR i) k (List.replicate W z0) 0 (R j) (by simp)
      (by rw [hR]; omega)
    rw [hR] at hL
    have eL : (compIns W z0 z1 k R (.mul i j)).1 = (mulAux W z0 (R i) k (List.replicate W z0) 0 (R j)).1 :=
      rfl
    simp only [compInsC]
    rw [eL]
    have h3 : (W + 1) * ((15 * W + 5) * cB Z) ≤ (W + 1) * ((15 * W + 5) * cB Zc) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
    have e : (W + 1) * ((15 * W + 5) * cB Zc) = (15 * W * W + 20 * W + 5) * cB Zc := by ring
    have h5 : (15 * W * W + 20 * W + 5) * cB Zc ≤
        (3 * (mulAux W z0 (R i) k (List.replicate W z0) 0 (R j)).1.length + 20 * (W + 1)) * cB Zc :=
      Nat.mul_le_mul_right _ (by nlinarith)
    have h1' : (mulGC W z0 k (R i) (R j)).cost ≤ (W + 1) * ((15 * W + 5) * cB Z) := h1
    omega
  | sar i c =>
    simp only [insSmall] at hs
    have h1 := sarWC_cost_le (Z := Z) (as := R i) (c := c) (by rw [hR]; exact hW1) hs
    rw [hR] at h1
    simp only [compInsC, cost_bind, cost_pure]
    have h3 : (5 * W + 2) * cB Z ≤ (5 * W + 2) * cB Zc := Nat.mul_le_mul_left _ hc
    have h5 : (5 * W + 2) * cB Zc ≤ (3 * (compIns W z0 z1 k R (.sar i c)).1.length + 20 * (W + 1)) * cB Zc :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- **An extended instruction costs at most `(20 L + 60 (W + 1)) cB Zc`**, `L` the gates it writes. -/
theorem xcompInsC_cost_sharp {W z0 z1 k Zc : ℕ} {R : ℕ → List ℕ} (hR : ∀ i, (R i).length = W)
    (hZ : Z ≤ Zc) (hWc : W + 2 ≤ Zc) (hW1 : W + 1 < 2 ^ Z) (h16 : 16 < 2 ^ Z) {ins : XIns}
    (hs : xinsSmall Z Zc ins) (h : k + (xcompIns W z0 z1 k R ins).1.length < 2 ^ Z) :
    (xcompInsC W z0 z1 (2 ^ W) k R ins).cost ≤
      (20 * (xcompIns W z0 z1 k R ins).1.length + 60 * (W + 1)) * cB Zc := by
  have hc : cB Z ≤ cB Zc := cB_mono hZ
  cases ins with
  | w ins =>
    have := compInsC_cost_sharp (z0 := z0) (z1 := z1) (k := k) hR hZ hWc hW1 hs h
    calc (xcompInsC W z0 z1 (2 ^ W) k R (.w ins)).cost = (compInsC W z0 z1 (2 ^ W) k R ins).cost := rfl
      _ ≤ (3 * (compIns W z0 z1 k R ins).1.length + 20 * (W + 1)) * cB Zc := this
      _ ≤ (20 * (xcompIns W z0 z1 k R (.w ins)).1.length + 60 * (W + 1)) * cB Zc :=
        Nat.mul_le_mul_right _ (by simp only [xcompIns]; omega)
  | div i j =>
    have := udivC_cost_le (Z := Z) (k := k) (as := R i) (bs := R j) h16 h
    rw [hR, hR] at this
    have hl : (xcompIns W z0 z1 k R (.div i j)).1.length = W + 2 + W * (8 * W + 5) := by
      simp only [xcompIns]; rw [udivG_length, hR, hR]
    calc (xcompInsC W z0 z1 (2 ^ W) k R (.div i j)).cost = (udivC k (R i) (R j)).cost := rfl
      _ ≤ (4 * W + 3 + W * (17 * W + 15)) * cB Z := this
      _ ≤ (20 * (xcompIns W z0 z1 k R (.div i j)).1.length + 60 * (W + 1)) * cB Zc := by
        rw [hl]; exact Nat.mul_le_mul (by nlinarith) hc
  | sqrt i =>
    have hcr := xcompInsC_cost_le (z0 := z0) (z1 := z1) (k := k) hR hZ hWc hW1 h16 (ins := .sqrt i) hs h
    have hl : (xcompIns W z0 z1 k R (.sqrt i)).1.length =
        2 + (W + 1) / 2 * (9 * ((W + 1) / 2 + 1) + 12) := by
      simp only [xcompIns]; rw [usqrtG_length, hR]
    refine hcr.trans (Nat.mul_le_mul_right _ ?_)
    rw [hl]
    have h2 : W ≤ 2 * ((W + 1) / 2) := by omega
    have h3 : W * W ≤ (2 * ((W + 1) / 2)) * (2 * ((W + 1) / 2)) := Nat.mul_le_mul h2 h2
    nlinarith

/-- **A program costs at most `21 G cB Zc + |prog| · 62 (W + 1) cB Zc`**, `G` the gates it writes. -/
theorem xcompWC_cost_sharp {W z0 z1 Zc : ℕ} (hZ : Z ≤ Zc) (hWc : W + 2 ≤ Zc) (hW : W + 1 < 2 ^ Z)
    (h16 : 16 < 2 ^ Z) :
    ∀ (k : ℕ) (R : ℕ → List ℕ) (n : ℕ) (prog : List XIns), (∀ i, (R i).length = W) →
      (∀ ins ∈ prog, xinsSmall Z Zc ins) →
      k + (xcomp W z0 z1 k R n prog).1.length < 2 ^ Z → n + prog.length < 2 ^ Z →
      (xcompWC W z0 z1 (2 ^ W) k R n prog).cost ≤
        21 * ((xcomp W z0 z1 k R n prog).1.length * cB Zc) + prog.length * (62 * ((W + 1) * cB Zc))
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
    have h1 := xcompInsC_cost_sharp (z0 := z0) (z1 := z1) (k := k) hR hZ hWc hW h16
      (hs ins (List.mem_cons_self ..)) (by omega)
    have h2 := lenC_cost_le (Z := Z) (l := (xcompIns W z0 z1 k R ins).1) (by omega)
    have h3 := cN_le_cB (a := k) (b := (xcompIns W z0 z1 k R ins).1.length) (Z := Z) (by omega)
      (by omega)
    have h4 := cN_le_cB (a := n) (b := 1) (Z := Z) (by omega) (by omega)
    have ih := xcompWC_cost_sharp (z0 := z0) (z1 := z1) hZ hWc hW h16
      (k + (xcompIns W z0 z1 k R ins).1.length)
      (Function.update R n (xcompIns W z0 z1 k R ins).2) (n + 1) is hR'
      (fun i hi => hs i (List.mem_cons_of_mem _ hi)) (by omega) (by omega)
    simp only [xcompWC, cost_bind, xcompInsC_val, lenC_val, addN_cost, addN_val, cost_pure]
    rw [hlen, List.length_cons]
    set L := (xcompIns W z0 z1 k R ins).1.length
    set Lr := (xcomp W z0 z1 (k + L) (Function.update R n (xcompIns W z0 z1 k R ins).2) (n + 1) is).1.length
    have e1 : (20 * L + 60 * (W + 1)) * cB Zc = 20 * (L * cB Zc) + 60 * ((W + 1) * cB Zc) := by ring
    have e2 : 21 * ((L + Lr) * cB Zc) = 21 * (L * cB Zc) + 21 * (Lr * cB Zc) := by ring
    have e3 : (is.length + 1) * (62 * ((W + 1) * cB Zc)) =
        is.length * (62 * ((W + 1) * cB Zc)) + 62 * ((W + 1) * cB Zc) := by ring
    have h5 : L * cB Z ≤ L * cB Zc := Nat.mul_le_mul_left _ hc
    have h6 : cB Zc ≤ (W + 1) * cB Zc := Nat.le_mul_of_pos_left _ (by omega)
    rw [e2, e3]
    omega

end W1kS

end GenX

end Refined

end LinearQuerySynthesis

