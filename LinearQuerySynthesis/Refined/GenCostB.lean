/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCostP

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the bounds of the numbers

The numbers computed by the generator are bounded by their static bounds: every value of a reflected list whose
static exponential bounds have degree at most one and coefficient at most `K` is at most `2^{K T}`, `T = Tb n p`
(`le_of_expK`). This file establishes the bounds of the atoms of the reflected lists of the refined generator.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

/-- One step of `expK`. -/
def kStep (x : SB) (m : ℕ) : ℕ := if x.2.2.2 ≤ 1 then Max.max m x.2.2.1 else 1000000

/-- The largest coefficient of the exponential bounds of degree at most one of a list (a large number if one has a
larger degree). -/
def expK (ca : List SB) (es : List AE) : ℕ := (stL ca es).foldr kStep 0

theorem foldK_get : ∀ (l : List SB) (i : ℕ) (hi : i < l.length),
    l.foldr kStep 0 < 1000000 → (l[i]).2.2.2 ≤ 1 ∧ (l[i]).2.2.1 ≤ l.foldr kStep 0
  | [], i, hi, _ => by simp at hi
  | x :: xs, i, hi, h => by
    simp only [List.foldr_cons, kStep] at h ⊢
    by_cases hx : x.2.2.2 ≤ 1
    · simp only [hx, ↓reduceIte] at h ⊢
      rcases i with _ | i
      · exact ⟨hx, le_max_right _ _⟩
      · obtain ⟨a, b⟩ := foldK_get xs i (by simp at hi; omega) (lt_of_le_of_lt (le_max_left _ _) h)
        exact ⟨a, b.trans (le_max_left _ _)⟩
    · simp only [hx, ↓reduceIte] at h; omega

theorem expK_get {ca : List SB} {es : List AE} {i : ℕ} (hi : i < es.length) (h : expK ca es < 1000000) :
    ((stL ca es).getD i nb).2.2.2 ≤ 1 ∧ ((stL ca es).getD i nb).2.2.1 ≤ expK ca es := by
  have hl : i < (stL ca es).length := by simp [stL, hi]
  rw [List.getD_eq_getElem _ _ hl]
  exact foldK_get (stL ca es) i hl h

/-- **The values of a reflected list are at most `2^{K T}`.** -/
theorem le_of_expK {T K : ℕ} {as : List ℕ} {ca : List SB} (hT : 1 ≤ T) (hA : AtomsOK T as ca) {es : List AE}
    (h : expK ca es ≤ K) (hK : K < 1000000) : ∀ i, (es.map (eval as)).getD i 0 ≤ 2 ^ (K * T) := by
  intro i
  by_cases hi : i < es.length
  · have hlt : expK ca es < 1000000 := by omega
    obtain ⟨hd, hc⟩ := expK_get hi hlt
    have hm := atomsOK_map hT hA es i
    have h2 := hm.2 (by unfold dInf; omega)
    calc (es.map (eval as)).getD i 0 ≤ 2 ^ (((stL ca es).getD i nb).2.2.1 * T ^ ((stL ca es).getD i nb).2.2.2) := h2
      _ ≤ 2 ^ (K * T) := by
        apply Nat.pow_le_pow_right (by norm_num)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with h0 | h1
        · rw [h0, pow_zero, mul_one]; nlinarith
        · rw [h1, pow_one]; exact Nat.mul_le_mul_right _ (by omega)
  · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _

/-! ### The atoms of the first stage -/

variable (n p : ℕ)

theorem U_le_Tb : GateX.U n p ≤ 9 * Tb n p := by unfold GateX.U Tb; omega

theorem poly_le_exp {c k T : ℕ} (hc : c ≤ 2 ^ T) : c * T ^ k ≤ 2 ^ ((k + 1) * T) := by
  have h1 := Prm.pow_le_two_pow T k
  calc c * T ^ k ≤ 2 ^ T * 2 ^ (k * T) := Nat.mul_le_mul hc h1
    _ = 2 ^ ((k + 1) * T) := by rw [← pow_add]; ring_nf

theorem AN_meets : Meets (Tb n p) (AddrP.AN n p) (19683, 4, 5, 1) := by
  have h1 := GateX.AN_le' n p
  have hU := U_le_Tb n p
  have hT := Tb_ge n p
  have h2 : AddrP.AN n p ≤ 19683 * Tb n p ^ 4 := by
    have : GateX.U n p ^ 4 ≤ (9 * Tb n p) ^ 4 := Nat.pow_le_pow_left hU 4
    have e : (9 * Tb n p) ^ 4 = 6561 * Tb n p ^ 4 := by ring
    omega
  have hc : 19683 ≤ 2 ^ Tb n p := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 15 ≤ Tb n p by omega))
  refine ⟨fun _ => h2, fun _ => ?_⟩
  rw [pow_one]
  exact h2.trans (poly_le_exp hc)

theorem FD_meets : Meets (Tb n p) (AddrP.FD n p) (1458, 3, 5, 1) := by
  have h1 := GateX.FD_le n p
  have hU := U_le_Tb n p
  have hT := Tb_ge n p
  have h2 : AddrP.FD n p ≤ 1458 * Tb n p ^ 3 := by
    have : GateX.U n p ^ 3 ≤ (9 * Tb n p) ^ 3 := Nat.pow_le_pow_left hU 3
    have e : (9 * Tb n p) ^ 3 = 729 * Tb n p ^ 3 := by ring
    omega
  have hc : 1458 ≤ 2 ^ Tb n p := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 11 ≤ Tb n p by omega))
  refine ⟨fun _ => h2, fun _ => ?_⟩
  show AddrP.FD n p ≤ 2 ^ (5 * Tb n p ^ 1)
  rw [pow_one]
  exact h2.trans ((poly_le_exp hc).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem fU_meets : Meets (Tb n p) (AddrP.fU n p) (1458, 3, 5, 1) :=
  meets_le (FD_meets n p) (by rw [AddrP.FD_eq]; omega)

theorem chP_length_eq : ∀ i, (ChainC.chP (L n p) (fieldDeg n) (d₀ n) (Bin.PrmB.Wh n p) (Prm.Dτ n p) (s n)
    (Bin.PrmB.Kf n) (Bin.PrmB.eS n p) i).length =
      ∑ l ∈ Finset.range i, (lvLen n p l + ChainC.inCh (L n p) (fieldDeg n) (d₀ n) (s n) l)
  | 0 => rfl
  | i + 1 => by
    rw [AddrP.chP_succ_length, PL_length, chP_length_eq i, Finset.sum_range_succ]
    ring

theorem chainLen_meets : Meets (Tb n p) (AddrP.chainP n p).length (28, 3001, 37, 1) := by
  have hT : 1 ≤ Tb n p := by have := Tb_ge n p; omega
  have e : mulB (1, 1, 1, 1) (addB ((stL caM lvRE).getD 57 nb) ((stL caM lvRE).getD 43 nb)) =
      (28, 3001, 37, 1) := by decide
  rw [← e, AddrP.chainP, chP_length_eq]
  refine meets_sum hT (meets_T (by obtain ⟨-, hJ, -⟩ := Tb_facts n p; omega)) (fun l hl => ?_)
  have hA := atomsOK_map hT (atomsMr n p (le_of_lt hl)) lvRE
  have h57 := hA 57
  have h43 := hA 43
  rw [lvRE_val] at h57 h43
  exact meets_addB hT h57 h43

/-- The bounds of the atoms of the first stage hold. -/
theorem atomsG : AtomsOK (Tb n p) (aG n p) caG := by
  obtain ⟨hn, hJ, -⟩ := Tb_facts n p
  have hp : p ≤ Tb n p := by unfold Tb; omega
  refine atomsOK_cons (meets_T (by omega)) (atomsOK_cons (meets_T hp) (atomsOK_cons (meets_T (by omega)) ?_))
  refine atomsOK_cons (meets_255 (by have := d0_lt n; omega)) (atomsOK_cons (dimL_meets n p (by omega)) ?_)
  refine atomsOK_cons (AN_meets n p) (atomsOK_cons (chainLen_meets n p) ?_)
  exact atomsOK_cons (FD_meets n p) (atomsOK_cons (fU_meets n p) atomsOK_nil)

theorem globE_expK : expK caG globE ≤ 531 := by decide

/-- **The numbers of the first stage are at most `2^{531 T}`.** -/
theorem gls_le (k : ℕ) : (gls n p).getD k 0 ≤ 2 ^ (531 * Tb n p) :=
  le_of_expK (by have := Tb_ge n p; omega) (atomsG n p) (globE_expK) (by norm_num) k

end PrmC

end Gen

end LinearQuerySynthesis
