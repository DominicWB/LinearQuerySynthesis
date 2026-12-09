/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrVal

set_option autoImplicit false

/-!
# The values of the permutation blocks

For a level `i + 1` whose label `ρ` and position words `pos(u)` lie in `[0, X)` with
`4 X² < 2^{W-1}`, the entries of the permutation block (`AddrP.pbEnt`) hold

* `[ρ = u]`, `[pos(u) = ρ]` and `[ρ < k + s]`;
* `idx₆ = ∑_u u [pos(u) = ρ] + [ρ ≥ k + s] ρ` and `idx₇ = [ρ < k + s] pos(ρ) + [ρ ≥ k + s] ρ`;
* the parities `∑_b bit_b(idx) m_b` with the mask bits `m_b`,

and every entry lies in range (`blk_allIn`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrP

open SLC XC Exec Bin ChainC WExp

section Block

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

theorem blk_fix (hA : Adm n p Uin) {i r : ℕ} (hi : i < Prm.J n) (hr : r < Bsz n) :
    G n p Uin a (oP n p + i * Bsz n + r) = (pbEnt n p i r).eval (G n p Uin a) := by
  have hB : 0 < Bsz n := by unfold Bsz; omega
  have hq : i * Bsz n + r < Prm.J n * Bsz n := by
    have : (i + 1) * Bsz n ≤ Prm.J n * Bsz n := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this; omega
  have e := (fix_parts a hA).2.2.2.1 (i * Bsz n + r) (by rw [permP_length]; exact hq)
  simp only [permP, List.getElem_ofFn] at e
  rw [Nat.add_assoc, e]
  have h1 : (i * Bsz n + r) / Bsz n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hr, zero_add]
  have h2 : (i * Bsz n + r) % Bsz n = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [h1, h2]

/-- The standing hypotheses of a permutation block: the label `ρ`, the position words `pt`, the
mask bits and the bounds. -/
structure BlkH (n p : ℕ) (G : ℕ → ℤ) (i ρ : ℕ) (pt : ℕ → ℤ) (X : ℤ) : Prop where
  hρ : G (pρ n p (i + 1)) = ρ
  hρX : (ρ : ℤ) < X
  hpt : ∀ u < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1),
    G (pPos n p i u) = pt u ∧ 0 ≤ pt u ∧ pt u < X
  hmask : ∀ b < Prm.K₁ n p, G b = 0 ∨ G b = 1
  hX1 : 1 ≤ X
  hX : 4 * X * X < 2 ^ (PrmB.Wh n p - 1)
  hnl : ((dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) : ℕ) : ℤ) ≤ X
  hK : (Prm.K₁ n p : ℤ) ≤ X

theorem inRange_of {W : ℕ} {x X : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ X) (hX : X < 2 ^ (W - 1)) :
    InRange W x := by
  have : (0 : ℤ) < 2 ^ (W - 1) := by positivity
  exact ⟨by linarith, by linarith⟩

variable {a}

/-- The indicators `[ρ = u]`. -/
theorem blk_eqρ (hA : Adm n p Uin) {i ρ : ℕ} {pt : ℕ → ℤ} {X : ℤ} (hi : i < Prm.J n)
    (H : BlkH n p (G n p Uin a) i ρ pt X) {u : ℕ}
    (hu : u < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) :
    G n p Uin a (oP n p + i * Bsz n + u) = (if (ρ : ℤ) = u then 1 else 0) ∧
      (pbEnt n p i u).AllIn (PrmB.Wh n p) (G n p Uin a) := by
  have hnm : u < Nm n := lt_of_lt_of_le hu (nl_le n hi)
  have hB : u < Bsz n := by unfold Bsz; omega
  have he := (pbEnt_eq n p i).1 u hnm
  rw [ite_eq_left hu] at he
  have hXX : X * X < 2 ^ (PrmB.Wh n p - 1) := by nlinarith [H.hX1, H.hX]
  have hρ0 : (0 : ℤ) ≤ ρ := Nat.cast_nonneg _
  have hu' : (u : ℤ) ≤ X := by have := H.hnl; push_cast at this; omega
  have hspec := eqE_spec (W := PrmB.Wh n p) (x := .var (pρ n p (i + 1))) (y := .cst u)
    (v := G n p Uin a) (X := X)
    (by show InRange _ _; rw [H.hρ]; exact inRange_of hρ0 H.hρX.le (by nlinarith [H.hX1, H.hX]))
    (by show InRange _ _; exact inRange_of (Nat.cast_nonneg _) hu' (by nlinarith [H.hX1, H.hX]))
    (by show 0 ≤ G n p Uin a _; rw [H.hρ]; exact hρ0)
    (by show G n p Uin a _ ≤ X; rw [H.hρ]; exact H.hρX.le)
    (by show (0 : ℤ) ≤ u; exact Nat.cast_nonneg _) (by show (u : ℤ) ≤ X; exact hu')
    H.hX1 hXX
  refine ⟨?_, ?_⟩
  · rw [blk_fix a hA hi hB, he]
    simp only [XE.eval]
    rw [hspec.1]
    simp only [WExp.eval, H.hρ]
  · rw [he]; exact hspec.2

/-- The indicators `[pos(u) = ρ]`. -/
theorem blk_eqpos (hA : Adm n p Uin) {i ρ : ℕ} {pt : ℕ → ℤ} {X : ℤ} (hi : i < Prm.J n)
    (H : BlkH n p (G n p Uin a) i ρ pt X) {u : ℕ}
    (hu : u < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) :
    G n p Uin a (oP n p + i * Bsz n + (Nm n + u)) = (if pt u = ρ then 1 else 0) ∧
      (pbEnt n p i (Nm n + u)).AllIn (PrmB.Wh n p) (G n p Uin a) := by
  have hnm : u < Nm n := lt_of_lt_of_le hu (nl_le n hi)
  have hB : Nm n + u < Bsz n := by unfold Bsz; omega
  have he := (pbEnt_eq n p i).2.1 u hnm
  rw [ite_eq_left hu] at he
  have hXX : X * X < 2 ^ (PrmB.Wh n p - 1) := by nlinarith [H.hX1, H.hX]
  have hρ0 : (0 : ℤ) ≤ ρ := Nat.cast_nonneg _
  obtain ⟨hp1, hp2, hp3⟩ := H.hpt u hu
  have hspec := eqE_spec (W := PrmB.Wh n p) (x := .var (pPos n p i u)) (y := .var (pρ n p (i + 1)))
    (v := G n p Uin a) (X := X)
    (by show InRange _ _; rw [hp1]; exact inRange_of hp2 hp3.le (by nlinarith [H.hX1, H.hX]))
    (by show InRange _ _; rw [H.hρ]; exact inRange_of hρ0 H.hρX.le (by nlinarith [H.hX1, H.hX]))
    (by show 0 ≤ G n p Uin a _; rw [hp1]; exact hp2)
    (by show G n p Uin a _ ≤ X; rw [hp1]; exact hp3.le)
    (by show 0 ≤ G n p Uin a _; rw [H.hρ]; exact hρ0)
    (by show G n p Uin a _ ≤ X; rw [H.hρ]; exact H.hρX.le)
    H.hX1 hXX
  refine ⟨?_, ?_⟩
  · rw [blk_fix a hA hi hB, he]
    simp only [XE.eval]
    rw [hspec.1]
    simp only [WExp.eval, H.hρ, hp1]
  · rw [he]; exact hspec.2


theorem sum_bound {f : ℕ → ℤ} {B : ℤ} : ∀ (j : ℕ), (∀ u < j, 0 ≤ f u ∧ f u ≤ B) →
    0 ≤ ∑ u ∈ Finset.range j, f u ∧ ∑ u ∈ Finset.range j, f u ≤ j * B
  | 0, _ => by simp
  | j + 1, h => by
    obtain ⟨h1, h2⟩ := sum_bound j fun u hu => h u (by omega)
    obtain ⟨h3, h4⟩ := h j (by omega)
    rw [Finset.sum_range_succ]
    push_cast
    constructor <;> nlinarith

/-- The indicator `[ρ < k + s]`. -/
theorem blk_inR (hA : Adm n p Uin) {i ρ : ℕ} {pt : ℕ → ℤ} {X : ℤ} (hi : i < Prm.J n)
    (H : BlkH n p (G n p Uin a) i ρ pt X) :
    G n p Uin a (oP n p + i * Bsz n + 2 * Nm n) =
        (if ρ < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) then 1 else 0) ∧
      (pbEnt n p i (2 * Nm n)).AllIn (PrmB.Wh n p) (G n p Uin a) := by
  have hB : 2 * Nm n < Bsz n := by unfold Bsz; omega
  have he := (pbEnt_eq n p i).2.2.1
  have hterm : ∀ u < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1),
      G n p Uin a (oP n p + i * Bsz n + u) = if (ρ : ℤ) = u then 1 else 0 :=
    fun u hu => (blk_eqρ hA hi H hu).1
  have hsum : ∀ j ≤ dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1),
      ∑ u ∈ Finset.range j, G n p Uin a (oP n p + i * Bsz n + u) =
        ∑ u ∈ Finset.range j, (if ρ = u then (1 : ℤ) else 0) := by
    intro j hj
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hterm u (by have := Finset.mem_range.1 hu; omega)]
    simp only [Nat.cast_inj]
  refine ⟨?_, ?_⟩
  · rw [blk_fix a hA hi hB, he]
    simp only [XE.eval]
    rw [sumF_eval]
    simp only [WExp.eval]
    rw [hsum _ le_rfl, Finset.sum_ite_eq]
    simp only [Finset.mem_range]
  · rw [he]
    refine sumF_allIn _ _ (fun u hu => ?_) (fun j hj => ?_)
    · show InRange _ _
      rw [hterm u hu]
      split_ifs
      · exact inRange_of (X := X) (by norm_num) H.hX1 (by nlinarith [H.hX1, H.hX])
      · exact inRange_of (X := X) le_rfl (by linarith [H.hX1]) (by nlinarith [H.hX1, H.hX])
    · simp only [WExp.eval]
      rw [hsum j hj]
      obtain ⟨b1, b2⟩ := sum_bound (f := fun u => if ρ = u then (1 : ℤ) else 0) (B := 1) j
        fun u _ => by split_ifs <;> norm_num
      have hjX : (j : ℤ) ≤ X := by
        have h1 := H.hnl
        have h2 : (j : ℤ) ≤ ((dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) : ℕ) : ℤ) := by
          exact_mod_cast hj
        linarith
      exact inRange_of (X := X) b1 (by linarith) (by nlinarith [H.hX1, H.hX])

/-- The index `idx₆ = ∑_u u [pos(u) = ρ] + [ρ ≥ k + s] ρ`. -/
theorem blk_idx6 (hA : Adm n p Uin) {i ρ : ℕ} {pt : ℕ → ℤ} {X : ℤ} (hi : i < Prm.J n)
    (H : BlkH n p (G n p Uin a) i ρ pt X) :
    G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 1)) =
        (∑ u ∈ Finset.range (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)),
          (u : ℤ) * (if pt u = ρ then 1 else 0)) +
        (if ρ < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) then 0 else (ρ : ℤ)) ∧
      0 ≤ G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 1)) ∧
      G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 1)) ≤ X * X + X ∧
      (pbEnt n p i (2 * Nm n + 1)).AllIn (PrmB.Wh n p) (G n p Uin a) := by
  have hB : 2 * Nm n + 1 < Bsz n := by unfold Bsz; omega
  have he := (pbEnt_eq n p i).2.2.2.1
  have hXW : X * X + X < 2 ^ (PrmB.Wh n p - 1) := by nlinarith [H.hX1, H.hX]
  have hRange : ∀ x : ℤ, 0 ≤ x → x ≤ X * X + X → InRange (PrmB.Wh n p) x :=
    fun x h0 h1 => inRange_of h0 h1 hXW
  have hnlX := H.hnl
  push_cast at hnlX
  have hterm : ∀ u < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1),
      G n p Uin a (oP n p + i * Bsz n + Nm n + u) = if pt u = ρ then 1 else 0 :=
    fun u hu => by rw [Nat.add_assoc]; exact (blk_eqpos hA hi H hu).1
  have hsum : ∀ j ≤ dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1),
      ∑ u ∈ Finset.range j, (u : ℤ) * G n p Uin a (oP n p + i * Bsz n + Nm n + u) =
        ∑ u ∈ Finset.range j, (u : ℤ) * (if pt u = ρ then 1 else 0) := by
    intro j hj
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hterm u (by have := Finset.mem_range.1 hu; omega)]
  have hinR := (blk_inR hA hi H).1
  have hρ0 : (0 : ℤ) ≤ ρ := Nat.cast_nonneg _
  have hρX := H.hρX
  have hlast : (1 - G n p Uin a (oP n p + i * Bsz n + 2 * Nm n)) * G n p Uin a (pρ n p (i + 1)) =
      if ρ < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) then 0 else (ρ : ℤ) := by
    rw [hinR, H.hρ]; split_ifs <;> ring
  have hbnd : ∀ j ≤ dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1),
      0 ≤ ∑ u ∈ Finset.range j, (u : ℤ) * (if pt u = ρ then 1 else 0) ∧
      ∑ u ∈ Finset.range j, (u : ℤ) * (if pt u = ρ then 1 else 0) ≤ j * X := by
    intro j hj
    refine sum_bound j fun u hu => ?_
    have huX : (u : ℤ) ≤ X := by
      have : (u : ℤ) < ((dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) : ℕ) : ℤ) := by
        exact_mod_cast (show u < _ by omega)
      push_cast at this; linarith
    have hu0 : (0 : ℤ) ≤ u := Nat.cast_nonneg u
    split_ifs <;> constructor <;> nlinarith
  have hval : G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 1)) =
      (∑ u ∈ Finset.range (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)),
        (u : ℤ) * (if pt u = ρ then 1 else 0)) +
      (if ρ < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) then 0 else (ρ : ℤ)) := by
    rw [blk_fix a hA hi hB, he]
    simp only [XE.eval, WExp.eval]
    rw [sumF_eval]
    simp only [WExp.eval]
    rw [hsum _ le_rfl, hlast]
  obtain ⟨S0, S1⟩ := hbnd _ le_rfl
  have hS : ∑ u ∈ Finset.range (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)),
      (u : ℤ) * (if pt u = ρ then 1 else 0) ≤ X * X := by
    have := mul_le_mul_of_nonneg_right hnlX (show (0 : ℤ) ≤ X by linarith [H.hX1])
    push_cast at S1
    linarith
  have hv0 : 0 ≤ G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 1)) := by
    rw [hval]; split_ifs <;> linarith
  have hv1 : G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 1)) ≤ X * X + X := by
    rw [hval]; split_ifs <;> linarith
  have hρle : (ρ : ℤ) ≤ X * X + X := by have := mul_self_nonneg X; linarith
  have h1le : (1 : ℤ) ≤ X * X + X := by have := mul_self_nonneg X; linarith [H.hX1]
  refine ⟨hval, hv0, hv1, ?_⟩
  rw [he]
  simp only [XE.AllIn, WExp.AllIn]
  refine ⟨sumF_allIn _ _ (fun u hu => ?_) (fun j hj => ?_), ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · have huX : (u : ℤ) ≤ X := by
      have : (u : ℤ) < ((dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) : ℕ) : ℤ) := by
        exact_mod_cast hu
      push_cast at this; linarith
    have hu0 : (0 : ℤ) ≤ u := Nat.cast_nonneg u
    simp only [WExp.AllIn, WExp.eval]
    rw [hterm u hu]
    refine ⟨hRange _ hu0 (by nlinarith [H.hX1]), ?_, ?_⟩ <;> split_ifs <;>
      exact hRange _ (by positivity) (by nlinarith [H.hX1])
  · simp only [WExp.eval]
    rw [hsum j hj]
    obtain ⟨b1, b2⟩ := hbnd j hj
    have : (j : ℤ) ≤ X := by
      have : (j : ℤ) ≤ ((dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) : ℕ) : ℤ) := by
        exact_mod_cast hj
      push_cast at this; linarith
    exact hRange _ b1 (by nlinarith [H.hX1])
  · exact hRange 1 (by norm_num) h1le
  · show InRange _ _; rw [hinR]; split_ifs
    · exact hRange 1 (by norm_num) h1le
    · exact hRange 0 le_rfl (by linarith)
  · simp only [WExp.eval]; rw [hinR]; split_ifs
    · exact hRange (1 - 1) (by norm_num) (by linarith)
    · exact hRange (1 - 0) (by norm_num) (by linarith)
  · show InRange _ _; rw [H.hρ]; exact hRange (ρ : ℤ) hρ0 hρle
  · simp only [WExp.eval]; rw [hlast]; split_ifs
    · exact hRange 0 le_rfl (by linarith)
    · exact hRange (ρ : ℤ) hρ0 hρle
  · convert hRange _ hv0 hv1 using 1
    rw [blk_fix a hA hi hB, he]
    rfl


/-- The index `idx₇ = [ρ < k + s] pos(ρ) + [ρ ≥ k + s] ρ`. -/
theorem blk_idx7 (hA : Adm n p Uin) {i ρ : ℕ} {pt : ℕ → ℤ} {X : ℤ} (hi : i < Prm.J n)
    (H : BlkH n p (G n p Uin a) i ρ pt X) :
    G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 2)) =
        (if ρ < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) then pt ρ else 0) +
        (if ρ < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) then 0 else (ρ : ℤ)) ∧
      0 ≤ G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 2)) ∧
      G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 2)) ≤ X * X + X ∧
      (pbEnt n p i (2 * Nm n + 2)).AllIn (PrmB.Wh n p) (G n p Uin a) := by
  have hB : 2 * Nm n + 2 < Bsz n := by unfold Bsz; omega
  have he := (pbEnt_eq n p i).2.2.2.2.1
  have hXW : X * X + X < 2 ^ (PrmB.Wh n p - 1) := by nlinarith [H.hX1, H.hX]
  have hRange : ∀ x : ℤ, 0 ≤ x → x ≤ X * X + X → InRange (PrmB.Wh n p) x :=
    fun x h0 h1 => inRange_of h0 h1 hXW
  have hnlX := H.hnl
  push_cast at hnlX
  have hXX0 : 0 ≤ X * X := mul_self_nonneg X
  have hterm : ∀ u < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1),
      G n p Uin a (oP n p + i * Bsz n + u) * G n p Uin a (pPos n p i u) =
        if ρ = u then pt u else 0 := by
    intro u hu
    rw [(blk_eqρ hA hi H hu).1, (H.hpt u hu).1]
    simp only [Nat.cast_inj]
    split_ifs <;> ring
  have hsum : ∀ j ≤ dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1),
      ∑ u ∈ Finset.range j, G n p Uin a (oP n p + i * Bsz n + u) * G n p Uin a (pPos n p i u) =
        ∑ u ∈ Finset.range j, (if ρ = u then pt u else 0) := by
    intro j hj
    exact Finset.sum_congr rfl fun u hu => hterm u (by have := Finset.mem_range.1 hu; omega)
  have hinR := (blk_inR hA hi H).1
  have hρ0 : (0 : ℤ) ≤ ρ := Nat.cast_nonneg _
  have hρX := H.hρX
  have hlast : (1 - G n p Uin a (oP n p + i * Bsz n + 2 * Nm n)) * G n p Uin a (pρ n p (i + 1)) =
      if ρ < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) then 0 else (ρ : ℤ) := by
    rw [hinR, H.hρ]; split_ifs <;> ring
  have hbnd : ∀ j ≤ dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1),
      0 ≤ ∑ u ∈ Finset.range j, (if ρ = u then pt u else 0) ∧
      ∑ u ∈ Finset.range j, (if ρ = u then pt u else 0) ≤ j * X := by
    intro j hj
    refine sum_bound j fun u hu => ?_
    obtain ⟨-, h2, h3⟩ := H.hpt u (by omega)
    split_ifs
    · exact ⟨h2, h3.le⟩
    · exact ⟨le_rfl, by linarith [H.hX1]⟩
  have hsumv : ∑ u ∈ Finset.range (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)),
      (if ρ = u then pt u else 0) =
        if ρ < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) then pt ρ else 0 := by
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_range]
  have hval : G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 2)) =
      (if ρ < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) then pt ρ else 0) +
      (if ρ < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) then 0 else (ρ : ℤ)) := by
    rw [blk_fix a hA hi hB, he]
    simp only [XE.eval, WExp.eval]
    rw [sumF_eval]
    simp only [WExp.eval]
    rw [hsum _ le_rfl, hsumv, hlast]
  have hρle : (ρ : ℤ) ≤ X * X + X := by linarith
  have h1le : (1 : ℤ) ≤ X * X + X := by linarith [H.hX1]
  have hv0 : 0 ≤ G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 2)) := by
    rw [hval]
    split_ifs with h
    · have := (H.hpt ρ h).2.1; linarith
    · linarith
  have hv1 : G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 2)) ≤ X * X + X := by
    rw [hval]
    split_ifs with h
    · have := (H.hpt ρ h).2.2; linarith
    · linarith
  refine ⟨hval, hv0, hv1, ?_⟩
  rw [he]
  simp only [XE.AllIn, WExp.AllIn]
  refine ⟨sumF_allIn _ _ (fun u hu => ?_) (fun j hj => ?_), ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · obtain ⟨hp1, hp2, hp3⟩ := H.hpt u hu
    simp only [WExp.AllIn, WExp.eval]
    have he' := (blk_eqρ hA hi H hu).1
    refine ⟨?_, ?_, ?_⟩
    · show InRange _ _
      rw [he']; split_ifs
      · exact hRange 1 (by norm_num) h1le
      · exact hRange 0 le_rfl (by linarith)
    · show InRange _ _
      rw [hp1]; exact hRange _ hp2 (by linarith)
    · rw [hterm u hu]; split_ifs
      · exact hRange _ hp2 (by linarith)
      · exact hRange 0 le_rfl (by linarith)
  · simp only [WExp.eval]
    rw [hsum j hj]
    obtain ⟨b1, b2⟩ := hbnd j hj
    have : (j : ℤ) ≤ X := by
      have : (j : ℤ) ≤ ((dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) : ℕ) : ℤ) := by
        exact_mod_cast hj
      push_cast at this; linarith
    have : (j : ℤ) * X ≤ X * X := mul_le_mul_of_nonneg_right this (by linarith [H.hX1])
    exact hRange _ b1 (by linarith)
  · exact hRange 1 (by norm_num) h1le
  · show InRange _ _; rw [hinR]; split_ifs
    · exact hRange 1 (by norm_num) h1le
    · exact hRange 0 le_rfl (by linarith)
  · simp only [WExp.eval]; rw [hinR]; split_ifs
    · exact hRange (1 - 1) (by norm_num) (by linarith)
    · exact hRange (1 - 0) (by norm_num) (by linarith)
  · show InRange _ _; rw [H.hρ]; exact hRange (ρ : ℤ) hρ0 hρle
  · simp only [WExp.eval]; rw [hlast]; split_ifs
    · exact hRange 0 le_rfl (by linarith)
    · exact hRange (ρ : ℤ) hρ0 hρle
  · convert hRange _ hv0 hv1 using 1
    rw [blk_fix a hA hi hB, he]
    rfl


/-- **The parity of an index with the mask**: the value `∑_{b < K₁} bit_b(x) m_b` of the sum entry
for an index `0 ≤ x ≤ X² + X` held at `q`, with every subexpression in range. -/
theorem par_spec {W K q : ℕ} {G : ℕ → ℤ} {X : ℤ} (hX1 : 1 ≤ X) (hXW : 4 * X * X < 2 ^ (W - 1))
    (hKX : (K : ℤ) ≤ X) (hmask : ∀ b < K, G b = 0 ∨ G b = 1) (h0 : 0 ≤ G q)
    (h1 : G q ≤ X * X + X) :
    (sumF K fun b => .mul (bitE (.var q) b) (.var b)).eval G =
        ∑ b ∈ Finset.range K, (G q / 2 ^ b % 2) * G b ∧
      (sumF K fun b => .mul (bitE (.var q) b) (.var b)).AllIn W G := by
  have hXW' : X * X + X < 2 ^ (W - 1) := by nlinarith
  have hW2 : (2 : ℤ) < 2 ^ (W - 1) := by nlinarith
  have hqW : G q < 2 ^ (W - 1) := lt_of_le_of_lt h1 hXW'
  have hqA : (WExp.var q).AllIn W G := inRange_of h0 h1 hXW'
  have hbit := fun b => bitE_spec (W := W) (x := .var q) (v := G) hqA h0 hqW hW2 b
  have hterm : ∀ b < K, ((WExp.mul (bitE (.var q) b) (.var b)).eval G = (G q / 2 ^ b % 2) * G b) ∧
      0 ≤ (G q / 2 ^ b % 2) * G b ∧ (G q / 2 ^ b % 2) * G b ≤ 1 := by
    intro b hb
    have e : (WExp.mul (bitE (.var q) b) (.var b)).eval G =
        (bitE (.var q) b).eval G * G b := rfl
    rw [e, (hbit b).1]
    refine ⟨rfl, ?_, ?_⟩
    · have := Int.emod_nonneg (G q / 2 ^ b) (show (2 : ℤ) ≠ 0 by norm_num)
      rcases hmask b hb with h | h <;> rw [h] <;> nlinarith
    · have := Int.emod_lt_of_pos (G q / 2 ^ b) (show (0 : ℤ) < 2 by norm_num)
      have := Int.emod_nonneg (G q / 2 ^ b) (show (2 : ℤ) ≠ 0 by norm_num)
      rcases hmask b hb with h | h <;> rw [h] <;> nlinarith
  refine ⟨?_, ?_⟩
  · rw [sumF_eval]
    exact Finset.sum_congr rfl fun b hb => (hterm b (Finset.mem_range.1 hb)).1
  · refine sumF_allIn _ _ (fun b hb => ?_) (fun j hj => ?_)
    · obtain ⟨e, t0, t1⟩ := hterm b hb
      refine ⟨(hbit b).2, ?_, ?_⟩
      · show InRange _ _
        rcases hmask b hb with h | h <;> rw [h]
        · exact inRange_of le_rfl (by linarith) hXW'
        · exact inRange_of (by norm_num) (by nlinarith) hXW'
      · have e' : (bitE (.var q) b).eval G * (WExp.var b).eval G = (G q / 2 ^ b % 2) * G b := by
          rw [← e]; rfl
        rw [e']
        exact inRange_of t0 (by nlinarith) hXW'
    · have hsum : ∑ b ∈ Finset.range j, (WExp.mul (bitE (.var q) b) (.var b)).eval G =
          ∑ b ∈ Finset.range j, (G q / 2 ^ b % 2) * G b :=
        Finset.sum_congr rfl fun b hb => (hterm b (by have := Finset.mem_range.1 hb; omega)).1
      rw [hsum]
      obtain ⟨b1, b2⟩ := sum_bound (f := fun b => (G q / 2 ^ b % 2) * G b) (B := 1) j
        fun b hb => ⟨(hterm b (by omega)).2.1, (hterm b (by omega)).2.2⟩
      have : (j : ℤ) ≤ X := by
        have : (j : ℤ) ≤ K := by exact_mod_cast hj
        linarith
      exact inRange_of b1 (by nlinarith) hXW'

/-- The parities of the two indices with the mask. -/
theorem blk_par (hA : Adm n p Uin) {i ρ : ℕ} {pt : ℕ → ℤ} {X : ℤ} (hi : i < Prm.J n)
    (H : BlkH n p (G n p Uin a) i ρ pt X) :
    (G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 3)) =
        ∑ b ∈ Finset.range (Prm.K₁ n p),
          (G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 1)) / 2 ^ b % 2) * G n p Uin a b ∧
      (pbEnt n p i (2 * Nm n + 3)).AllIn (PrmB.Wh n p) (G n p Uin a)) ∧
    (G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 4)) =
        ∑ b ∈ Finset.range (Prm.K₁ n p),
          (G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 2)) / 2 ^ b % 2) * G n p Uin a b ∧
      (pbEnt n p i (2 * Nm n + 4)).AllIn (PrmB.Wh n p) (G n p Uin a)) := by
  obtain ⟨-, a0, a1, -⟩ := blk_idx6 hA hi H
  obtain ⟨-, c0, c1, -⟩ := blk_idx7 hA hi H
  have h6 := par_spec (q := oP n p + i * Bsz n + (2 * Nm n + 1)) H.hX1 H.hX H.hK H.hmask a0 a1
  have h7 := par_spec (q := oP n p + i * Bsz n + (2 * Nm n + 2)) H.hX1 H.hX H.hK H.hmask c0 c1
  have e3 := (pbEnt_eq n p i).2.2.2.2.2.1
  have e4 := (pbEnt_eq n p i).2.2.2.2.2.2
  rw [show oP n p + i * Bsz n + 2 * Nm n + 1 = oP n p + i * Bsz n + (2 * Nm n + 1) by ring] at e3
  rw [show oP n p + i * Bsz n + 2 * Nm n + 2 = oP n p + i * Bsz n + (2 * Nm n + 2) by ring] at e4
  have hB3 : 2 * Nm n + 3 < Bsz n := by unfold Bsz; omega
  have hB4 : 2 * Nm n + 4 < Bsz n := by unfold Bsz; omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [blk_fix a hA hi hB3, e3]; exact h6.1
  · rw [e3]; exact h6.2
  · rw [blk_fix a hA hi hB4, e4]; exact h7.1
  · rw [e4]; exact h7.2

/-- **Every entry of a permutation block lies in range.** -/
theorem blk_allIn (hA : Adm n p Uin) {i ρ : ℕ} {pt : ℕ → ℤ} {X : ℤ} (hi : i < Prm.J n)
    (H : BlkH n p (G n p Uin a) i ρ pt X) {r : ℕ} (hr : r < Bsz n) :
    (pbEnt n p i r).AllIn (PrmB.Wh n p) (G n p Uin a) := by
  have h0 : InRange (PrmB.Wh n p) 0 := inRange_zero
  rcases Nat.lt_or_ge r (Nm n) with h1 | h1
  · rw [(pbEnt_eq n p i).1 r h1]
    split_ifs with h
    · have := (blk_eqρ hA hi H h).2
      rwa [(pbEnt_eq n p i).1 r h1, ite_eq_left h] at this
    · exact h0
  rcases Nat.lt_or_ge r (2 * Nm n) with h2 | h2
  · obtain ⟨u, rfl⟩ : ∃ u, r = Nm n + u := ⟨r - Nm n, by omega⟩
    rw [(pbEnt_eq n p i).2.1 u (by omega)]
    split_ifs with h
    · have := (blk_eqpos hA hi H h).2
      rwa [(pbEnt_eq n p i).2.1 u (by omega), ite_eq_left h] at this
    · exact h0
  unfold Bsz at hr
  rcases (show r = 2 * Nm n ∨ r = 2 * Nm n + 1 ∨ r = 2 * Nm n + 2 ∨ r = 2 * Nm n + 3 ∨
      r = 2 * Nm n + 4 by omega) with h | h | h | h | h <;> subst h
  · exact (blk_inR hA hi H).2
  · exact (blk_idx6 hA hi H).2.2.2
  · exact (blk_idx7 hA hi H).2.2.2
  · exact (blk_par hA hi H).1.2
  · exact (blk_par hA hi H).2.2

end Block

end AddrP

end Refined

end LinearQuerySynthesis
