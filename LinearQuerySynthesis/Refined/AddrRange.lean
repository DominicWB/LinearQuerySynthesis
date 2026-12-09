/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrFin

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The word length of the program of the refined oracle bit

The program runs at the word length `Wh = 2 e_P + 4 t_P + 8 e_* + 27 (n + 1) + ⌈log₂(2 + L m)⌉ + 207`
of the chain of levels. This file checks that every other value of the program fits:

* `Wh_ge`: `Wh ≥ 1600 (n + p + 1) + 6 D + 30 J`;
* `radOK`: every radix `R` of the address number has `1 ≤ R ≤ 2^{Wh-3}` (so `2R < 2^{Wh-1}`);
* `hX_perm`: `4 (2^{K₁})² < 2^{Wh-1}` (the permutation blocks); `hX_fin`: `4 X_F² < 2^{Wh-1}`
  (the selection);
* `matIn_range`: the words of the top matrix lie within `2^{800(n+p+1)+1} < 2^{Wh-1}`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrP

open SLC XC Exec Bin ChainC

section Wh

variable (n p : ℕ)

theorem Wh_ge : 1600 * (n + p + 1) + 6 * Prm.D n p + 30 * Prm.J n ≤ PrmB.Wh n p := by
  unfold PrmB.Wh PrmB.eP PrmB.tP Prm.Dτ Prm.inExp
  omega

theorem K₁_le_Wh : 2 * Prm.K₁ n p + 2 * Prm.J n + 40 ≤ PrmB.Wh n p := by
  have h1 := Wh_ge n p
  have h2 := Prm.K₁_le' n p
  have h3 := Prm.L_le' n p
  have h4 := Prm.J_le n
  omega

theorem qQ_le_Wh : Prm.qQ n p + 3 ≤ PrmB.Wh n p := by
  have h1 := Wh_ge n p
  have h2 := Prm.K₁_le' n p
  have h3 := Prm.L_le' n p
  have h5 := Prm.D_le' n p
  unfold Prm.qQ
  omega

theorem KW_le_Wh : Prm.KW n p + 3 ≤ PrmB.Wh n p := by
  have h1 := Wh_ge n p
  have h2 := Prm.K₁_le' n p
  have h3 := Prm.L_le' n p
  have h5 := Prm.D_le' n p
  have h6 := Prm.K₂_le' n p
  have h7 : Prm.Kh n p ≤ Prm.qQ n p + 1 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold Prm.KW Prm.bF
  unfold Prm.qQ at h7
  omega

theorem estar_le_Wh : estar (Prm.L n p) + 3 ≤ PrmB.Wh n p := by
  have h1 := Wh_ge n p
  have h3 := Prm.L_le' n p
  have h4 : estar (Prm.L n p) ≤ 2 * Prm.L n p + 1 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  omega

theorem n_le_K₁ : n ≤ Prm.K₁ n p := Bin.n_le_K₁ n p

theorem hX_perm : 4 * ((2 : ℤ) ^ Prm.K₁ n p) * (2 ^ Prm.K₁ n p) < 2 ^ (PrmB.Wh n p - 1) := by
  have h := K₁_le_Wh n p
  have e : 4 * ((2 : ℤ) ^ Prm.K₁ n p) * (2 ^ Prm.K₁ n p) = 2 ^ (2 * Prm.K₁ n p + 2) := by
    rw [show 2 * Prm.K₁ n p + 2 = Prm.K₁ n p + Prm.K₁ n p + 2 by ring, pow_add, pow_add]; ring
  rw [e]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

theorem hX_fin : 4 * XF n p * XF n p < 2 ^ (PrmB.Wh n p - 1) := by
  have h := K₁_le_Wh n p
  have hJ : (Prm.J n + 9 : ℤ) ≤ 2 ^ (Prm.J n + 9) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := Prm.J n + 9)).le
  have hK : (Prm.K₁ n p + 9 : ℤ) ≤ 2 ^ (Prm.K₁ n p + 9) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := Prm.K₁ n p + 9)).le
  have h0 : (0 : ℤ) ≤ XF n p := by unfold XF; positivity
  have hXF : XF n p ≤ 2 ^ (Prm.J n + 9) * 2 ^ (Prm.K₁ n p + 9) := by
    unfold XF
    exact mul_le_mul hJ hK (by positivity) (by positivity)
  have e : 4 * ((2 : ℤ) ^ (Prm.J n + 9) * 2 ^ (Prm.K₁ n p + 9)) *
      (2 ^ (Prm.J n + 9) * 2 ^ (Prm.K₁ n p + 9)) = 2 ^ (2 * Prm.J n + 2 * Prm.K₁ n p + 38) := by
    rw [show 2 * Prm.J n + 2 * Prm.K₁ n p + 38 =
      2 + (Prm.J n + 9) + (Prm.K₁ n p + 9) + (Prm.J n + 9) + (Prm.K₁ n p + 9) by ring]
    simp only [pow_add]; ring
  have h2 : (2 : ℤ) ^ (2 * Prm.J n + 2 * Prm.K₁ n p + 38) < 2 ^ (PrmB.Wh n p - 1) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  calc 4 * XF n p * XF n p
      ≤ 4 * ((2 : ℤ) ^ (Prm.J n + 9) * 2 ^ (Prm.K₁ n p + 9)) *
        (2 ^ (Prm.J n + 9) * 2 ^ (Prm.K₁ n p + 9)) := by
        have := mul_le_mul hXF hXF h0 (by positivity)
        nlinarith
    _ < _ := by rw [e]; exact h2

end Wh

section Rads

open Dig DigE

/-- Every radix lies in `[1, B]`. -/
def RB (B : ℕ) (rs : List ℕ) : Prop := ∀ R ∈ rs, 1 ≤ R ∧ R ≤ B

theorem RB_atom {B : ℕ} (α : Type*) [Enum α] (h1 : 1 ≤ Enum.card α) (h2 : Enum.card α ≤ B) :
    RB B (atom α).rads := fun R hR => by
  have : R = Enum.card α := List.mem_singleton.1 hR
  subst this; exact ⟨h1, h2⟩

theorem RB_pair {B : ℕ} {α β : Type*} [Enum α] [Enum β] {A : DigE α} {D : DigE β}
    (hA : RB B A.rads) (hD : RB B D.rads) : RB B (pair A D).rads := fun R hR => by
  rcases List.mem_append.1 hR with h | h
  · exact hD R h
  · exact hA R h

theorem RB_piDep {B : ℕ} : ∀ (L : ℕ) (β : Fin L → Type*) [∀ u, Enum (β u)] (D : ∀ u, DigE (β u)),
    (∀ u, RB B (D u).rads) → RB B (piDep L β D).rads
  | 0, _, _, _, _ => fun R hR => absurd hR (by simp [piDep])
  | L + 1, β, _, D, h => fun R hR => by
    rcases List.mem_append.1 hR with h1 | h1
    · exact RB_piDep L (fun u => β u.succ) (fun u => D u.succ) (fun u => h u.succ) R h1
    · exact h 0 R h1

theorem card_word (K : ℕ) : Enum.card (Fin K → ZMod 2) = 2 ^ K := by
  show ∏ _u : Fin K, Enum.card (ZMod 2) = 2 ^ K
  simp [Enum.card_zmod]

theorem RB_scr {B K₁ KW Q : ℕ} (h2 : 2 ≤ B) (hQ1 : 1 ≤ Q) (hQ : Q ≤ B) (hK₁ : 2 ^ K₁ ≤ B)
    (hKW : 2 ^ KW ≤ B) : RB B (scrD K₁ KW Q).rads := by
  have hw : ∀ K, 2 ^ K ≤ B → RB B (atom (Fin K → ZMod 2)).rads := fun K hK =>
    RB_atom _ (by rw [card_word]; exact Nat.one_le_two_pow) (by rw [card_word]; exact hK)
  exact RB_pair (RB_pair (hw _ hK₁) (RB_pair (hw _ hKW) (hw _ hK₁)))
    (RB_pair (RB_atom _ hQ1 hQ) (RB_atom _ (by decide) h2))

theorem RB_grid {B L m : ℕ} (h : 2 ^ estar L ≤ B) : RB B (gridD L m).rads := by
  refine RB_pair (RB_atom _ (by show 1 ≤ 2 ^ estar L; exact Nat.one_le_two_pow) h)
    (RB_piDep L _ _ fun u => RB_piDep m _ _ fun _ => RB_atom _ ?_ ?_)
  · show 1 ≤ 2 ^ eu L (u + 1); exact Nat.one_le_two_pow
  · show 2 ^ eu L (u + 1) ≤ B
    exact le_trans (Nat.pow_le_pow_right (by norm_num)
      (Bin.eu_le_estar (by omega) (by have := u.2; omega))) h

theorem RB_enc {B L m K₁ KW Q k s : ℕ} (h2 : 2 ≤ B) (hQ1 : 1 ≤ Q) (hQ : Q ≤ B)
    (hK₁ : 2 ^ K₁ ≤ B) (hKW : 2 ^ KW ≤ B) (hE : 2 ^ estar L ≤ B) (hk1 : 1 ≤ k)
    (hT : k + s + L ≤ B) (hL : L + 1 ≤ B) :
    RB B (encD L m K₁ KW Q k s).rads := by
  have hscr := RB_scr h2 hQ1 hQ hK₁ hKW
  refine RB_pair (RB_atom _ ?_ ?_) (RB_pair (RB_pair (RB_pair (RB_grid hE)
    (RB_pair (RB_atom _ (by simp [Enum.card_fin]) (by simpa [Enum.card_fin] using hL))
      (RB_atom _ (by simpa [Enum.card_fin] using hk1) (by simp [Enum.card_fin]; omega))))
    (RB_pair (RB_atom _ (by decide) h2) hscr)) (RB_pair hscr (RB_atom _ (by decide) h2)))
  · show 1 ≤ k + s + L; omega
  · show k + s + L ≤ B; exact hT

theorem RB_term {B L K₁ KW Q d : ℕ} (h2 : 2 ≤ B) (hQ1 : 1 ≤ Q) (hQ : Q ≤ B)
    (hK₁ : 2 ^ K₁ ≤ B) (hKW : 2 ^ KW ≤ B) (hd1 : 1 ≤ d) (hT : d + L ≤ B) :
    RB B (termD (L := L) (K₁ := K₁) (KW := KW) (Q := Q) d).rads := by
  have hscr := RB_scr h2 hQ1 hQ hK₁ hKW
  refine RB_pair (RB_atom _ ?_ ?_) (RB_pair (RB_pair (RB_pair
    (RB_atom _ (by simpa [Enum.card_fin] using hd1) (by simp [Enum.card_fin]; omega))
    (RB_atom _ (by decide) h2)) (RB_atom _ (by decide) h2)) hscr)
  · show 1 ≤ d + L; omega
  · show d + L ≤ B; exact hT

variable (n p : ℕ)

/-- **Every radix of the address number lies in `[1, 2^{Wh-3}]`.** -/
theorem rads_RB : RB (2 ^ (PrmB.Wh n p - 3)) (rads n p) := by
  have h := Prm.ok n p
  have hKW := KW_le_Wh n p
  have hqQ := qQ_le_Wh n p
  have hK := K₁_le_Wh n p
  have hE := estar_le_Wh n p
  have hn := n_le_K₁ n p
  set B := 2 ^ (PrmB.Wh n p - 3) with hB
  have hpow : ∀ e, e + 3 ≤ PrmB.Wh n p → 2 ^ e ≤ B := fun e he =>
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ≤ B := by have := hpow 1 (by omega); simpa using this
  have hQ1 : 1 ≤ Prm.Q n p := Nat.one_le_two_pow
  have hQB : Prm.Q n p ≤ B := hpow _ (by unfold Prm.qQ at hqQ; omega)
  have hK1B : 2 ^ Prm.K₁ n p ≤ B := hpow _ (by omega)
  have hKWB : 2 ^ Prm.KW n p ≤ B := hpow _ (by omega)
  have hEB : 2 ^ estar (Prm.L n p) ≤ B := hpow _ (by omega)
  have hnK : 2 ^ n ≤ 2 ^ Prm.K₁ n p := Nat.pow_le_pow_right (by norm_num) hn
  have hreg : ∀ i ≤ Prm.J n, RB B (Dig.regRads (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p)
      (Prm.Q n p) (Prm.d₀ n) (Prm.s n) i) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hd := h.hDmax 0 (by omega)
      exact RB_term h2 hQ1 hQB hK1B hKWB h.hd0 (by
        have : Prm.d₀ n = dimR (Prm.d₀ n) (Prm.s n) 0 := rfl
        have := h.hK'; omega)
    | succ i ih =>
      intro hi
      have hd := h.hDmax (i + 1) hi
      have hd1 := dimR_pos (Prm.s n) h.hd0 i
      have hT : dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) + Prm.L n p ≤ B := by
        have : dimR (Prm.d₀ n) (Prm.s n) (i + 1) = dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) :=
          rfl
        have := h.hK'; omega
      have hL : Prm.L n p + 1 ≤ B := by
        have := h.hK
        have : Prm.L n p + 1 ≤ 2 * (Prm.L n p + 1) * 2 ^ n := by
          have := Nat.one_le_two_pow (n := n); nlinarith
        omega
      intro R hR
      rcases List.mem_append.1 hR with h1 | h1
      · exact ih (by omega) R h1
      · exact RB_enc h2 hQ1 hQB hK1B hKWB hEB (by omega) hT hL R h1
  intro R hR
  rcases List.mem_append.1 hR with h1 | h1
  · exact hreg _ le_rfl R h1
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1
    have hJ : Prm.J n + 1 ≤ B := by
      have := hpow (Prm.J n) (by omega)
      have := Nat.lt_two_pow_self (n := Prm.J n)
      omega
    rcases h1 with rfl | rfl | rfl
    · exact ⟨Nat.one_le_two_pow, by omega⟩
    · exact ⟨by norm_num, by have := hpow 3 (by omega); simpa using this⟩
    · exact ⟨by omega, hJ⟩

/-- **The radix bounds of the decoder.** -/
theorem radOK : RadOK n p := by
  intro f hf
  have hR := rads_RB n p (Dig.radF (rads n p) f) (by
    unfold Dig.radF
    rw [List.getD_eq_getElem _ _ hf]
    exact List.getElem_mem _)
  have hW := K₁_le_Wh n p
  refine ⟨hR.1, ?_⟩
  calc 2 * Dig.radF (rads n p) f ≤ 2 * 2 ^ (PrmB.Wh n p - 3) := Nat.mul_le_mul_left _ hR.2
    _ = 2 ^ (PrmB.Wh n p - 3 + 1) := by rw [pow_succ]; ring
    _ < 2 ^ (PrmB.Wh n p - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

end Rads

end AddrP

end Refined

end LinearQuerySynthesis
