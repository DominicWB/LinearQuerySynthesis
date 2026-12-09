/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# The binary phase grid (Appendix H.3, `subsec:binary-grid`)

The refined construction replaces the `L + 1` equal cyclic registers of Theorem A.1 by one degree
register of modulus `2^{e_*}`, `e_* = ⌈log₂(2L + 1)⌉`, and, for each `1 ≤ u ≤ L`, `m` registers of
modulus `2^{e_u}`, `e_u = 1 + ⌊log₂(L/u)⌋` (Eq. (H.13)). The label `i` of an eliminated coordinate
is a nonzero field element `α_i` of a field of characteristic two with `m` binary coordinates; its
frequency has degree coordinate one and coordinate `(u, h)` equal to bit `h` of `α_i^{2u-1}`.

* `BGrid L m`: the grid; `chiB w z` its characters (Eq. (H.14)) with multiplication
  (`chiB_add_left`) and orthogonality (`sum_chiB_mul_star`).
* `freqB`, `msFreqB`: the frequency of a label and of a multiset of labels.
* `msFreqB_ne_of_card_ne`: different degrees through `2L` give different frequencies
  (`2^{e_*} > 2L`).
* **`msFreqB_injective`**: two multisets of at most `L` labels with the same frequency coincide.
  The proof follows the bitwise reconstruction of H.3: given the multiplicities modulo `2^j`, the
  registers with `e_u > j` give the odd power sums `S_{2u-1}` (`u ≤ ⌊L/2^j⌋`) of the labels whose
  multiplicity has bit `j` set, squaring gives the even ones, and two sets of at most `⌊L/2^j⌋`
  labels with equal power sums `S_1, …, S_{2⌊L/2^j⌋}` coincide: their symmetric difference has
  vanishing power sums, so it is empty by the Vandermonde determinant (`eq_empty_of_powerSums`).
* `sum_eu_lt`, `sum_eu_sq_lt`: `∑_{u=1}^L e_u < 2L` and `∑_{u=1}^L e_u² < 6L` (Eqs. (H.18),
  (H.19)) for `L ≥ 1`, by counting the `j` with `2^j u ≤ L`.
-/

open Finset

namespace LinearQuerySynthesis

namespace Refined

/-! ### Register widths -/

/-- `e_u = 1 + ⌊log₂(L/u)⌋`. -/
def eu (L u : ℕ) : ℕ := 1 + Nat.log 2 (L / u)

/-- `e_* = ⌈log₂(2L + 1)⌉`. -/
def estar (L : ℕ) : ℕ := Nat.clog 2 (2 * L + 1)

theorem two_mul_lt_pow_estar (L : ℕ) : 2 * L < 2 ^ estar L :=
  Nat.lt_of_succ_le (Nat.le_pow_clog (by norm_num) _)

/-- For `1 ≤ u ≤ L`, `j < e_u` exactly when `2^j u ≤ L`. -/
theorem lt_eu_iff {L u : ℕ} (hu : 1 ≤ u) (huL : u ≤ L) (j : ℕ) : j < eu L u ↔ u * 2 ^ j ≤ L := by
  have hq : L / u ≠ 0 := (Nat.div_pos huL (by omega)).ne'
  rw [eu, add_comm, Nat.lt_add_one_iff, Nat.le_log_iff_pow_le (by norm_num) hq,
    Nat.le_div_iff_mul_le (by omega), mul_comm]

/-! ### The grid and its characters -/

/-- The binary grid: the degree register `ℤ/2^{e_*}` and, for `u : Fin L` (standing for `u + 1`)
and `h : Fin m`, the register `ℤ/2^{e_{u+1}}`. -/
abbrev BGrid (L m : ℕ) := ZMod (2 ^ estar L) × ((u : Fin L) → Fin m → ZMod (2 ^ eu L (u + 1)))

variable {L m : ℕ}

/-- The character `χ_w(z) = exp(2πi [w₀z₀/2^{e_*} + ∑_{u,h} w_{u,h} z_{u,h}/2^{e_u}])`
(Eq. (H.14)). -/
noncomputable def chiB (w z : BGrid L m) : ℂ :=
  ZMod.stdAddChar (w.1 * z.1) * ∏ u, ∏ h, ZMod.stdAddChar (w.2 u h * z.2 u h)

theorem chiB_add_left (w w' z : BGrid L m) : chiB (w + w') z = chiB w z * chiB w' z := by
  simp only [chiB, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, AddChar.map_add_eq_mul,
    Finset.prod_mul_distrib]
  ring

theorem chiB_add_right (w z z' : BGrid L m) : chiB w (z + z') = chiB w z * chiB w z' := by
  simp only [chiB, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, AddChar.map_add_eq_mul,
    Finset.prod_mul_distrib]
  ring

theorem chiB_zero_left (z : BGrid L m) : chiB 0 z = 1 := by
  simp [chiB]

theorem chiB_zero_right (w : BGrid L m) : chiB w 0 = 1 := by
  simp [chiB]

theorem chiB_neg_left (w z : BGrid L m) : chiB (-w) z = star (chiB w z) := by
  simp only [chiB, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, neg_mul, AddChar.map_neg_eq_conj,
    star_mul', star_prod]
  rfl

theorem norm_chiB (w z : BGrid L m) : ‖chiB w z‖ = 1 := by
  simp [chiB, AddChar.norm_apply]

/-- The character `z ↦ χ_w(z)` of the grid. -/
noncomputable def chiBChar (w : BGrid L m) : AddChar (BGrid L m) ℂ where
  toFun z := chiB w z
  map_zero_eq_one' := chiB_zero_right w
  map_add_eq_mul' z z' := chiB_add_right w z z'

theorem stdAddChar_eq_one {N : ℕ} [NeZero N] {c : ZMod N} (hc : ZMod.stdAddChar c = 1) : c = 0 := by
  rw [← (ZMod.stdAddChar (N := N)).map_zero_eq_one] at hc
  exact ZMod.injective_stdAddChar hc

/-- Character orthogonality on the binary grid: `∑_z χ_w(z) = |G| [w = 0]`. -/
theorem sum_chiB (w : BGrid L m) :
    ∑ z, chiB w z = if w = 0 then (Fintype.card (BGrid L m) : ℂ) else 0 := by
  classical
  split_ifs with hw
  · subst hw; simp [chiB_zero_left]
  · have hne : chiBChar w ≠ 1 := by
      intro h1
      apply hw
      ext
      · have := congrArg (fun ψ : AddChar (BGrid L m) ℂ => ψ (1, 0)) h1
        simp only [chiBChar, AddChar.coe_mk, AddChar.one_apply, chiB, mul_one, Pi.zero_apply,
          mul_zero, AddChar.map_zero_eq_one, Finset.prod_const_one] at this
        simpa using stdAddChar_eq_one this
      · rename_i u h
        have := congrArg (fun ψ : AddChar (BGrid L m) ℂ =>
          ψ (0, fun u' h' => if u' = u ∧ h' = h then 1 else 0)) h1
        simp only [chiBChar, AddChar.coe_mk, AddChar.one_apply, chiB, mul_zero,
          AddChar.map_zero_eq_one, one_mul] at this
        rw [Finset.prod_eq_single u (fun b _ hb => by
              refine Finset.prod_eq_one fun h' _ => ?_
              simp [hb]) (by simp),
            Finset.prod_eq_single h (fun b _ hb => by simp [hb]) (by simp)] at this
        simpa using stdAddChar_eq_one (by simpa using this)
    exact AddChar.sum_eq_zero_of_ne_one hne

/-- `∑_z χ_w(z) conj(χ_{w'}(z)) = |G| [w = w']`. -/
theorem sum_chiB_mul_star (w w' : BGrid L m) :
    ∑ z, chiB w z * star (chiB w' z) = if w = w' then (Fintype.card (BGrid L m) : ℂ) else 0 := by
  simp_rw [← chiB_neg_left, ← chiB_add_left]
  rw [sum_chiB]
  simp [sub_eq_zero, ← sub_eq_add_neg]

/-! ### Frequencies of labels -/

variable {F : Type*} [Field F] {s : ℕ}

/-- The frequency `ν_i` of the label `α_j`: degree coordinate one and coordinate `(u, h)` the bit
`[α_j^{2u-1}]_h` (with `u + 1` for `u : Fin L`), read as an integer modulo `2^{e_u}`. -/
def freqB (coord : F →+ (Fin m → ZMod 2)) (α : Fin s → F) (j : Fin s) : BGrid L m :=
  (1, fun u h => (((coord (α j ^ (2 * ((u : ℕ) + 1) - 1))) h).val : ZMod (2 ^ eu L (u + 1))))

/-- The frequency `∑_{j∈μ} ν_j` of a multiset of labels. -/
def msFreqB (coord : F →+ (Fin m → ZMod 2)) (α : Fin s → F) (μ : Multiset (Fin s)) :
    BGrid L m :=
  (μ.map (freqB (L := L) coord α)).sum

section Freq

variable (coord : F →+ (Fin m → ZMod 2)) (α : Fin s → F)

theorem msFreqB_fst (μ : Multiset (Fin s)) :
    (msFreqB (L := L) coord α μ).1 = (Multiset.card μ : ZMod (2 ^ estar L)) := by
  induction μ using Multiset.induction_on with
  | empty => simp [msFreqB]
  | cons j μ ih =>
    simp only [msFreqB, Multiset.map_cons, Multiset.sum_cons, Prod.fst_add] at ih ⊢
    rw [ih, Multiset.card_cons]
    simp [freqB, add_comm]

/-- The bit `[α_j^{2u-1}]_h` as a natural number. -/
def bitB (j : Fin s) (u : Fin L) (h : Fin m) : ℕ :=
  ((coord (α j ^ (2 * ((u : ℕ) + 1) - 1))) h).val

theorem msFreqB_snd (μ : Multiset (Fin s)) (u : Fin L) (h : Fin m) :
    (msFreqB (L := L) coord α μ).2 u h =
      (((μ.map fun j => bitB coord α j u h).sum : ℕ) : ZMod (2 ^ eu L (u + 1))) := by
  induction μ using Multiset.induction_on with
  | empty => simp [msFreqB]
  | cons j μ ih =>
    simp only [msFreqB, Multiset.map_cons, Multiset.sum_cons, Prod.snd_add, Pi.add_apply]
      at ih ⊢
    rw [ih]
    simp [freqB, bitB]

/-- **Degree separation** (H.3): different degrees through `2L` give different frequencies. -/
theorem msFreqB_ne_of_card_ne {μ ν : Multiset (Fin s)} (hμ : Multiset.card μ ≤ 2 * L)
    (hν : Multiset.card ν ≤ 2 * L) (hne : Multiset.card μ ≠ Multiset.card ν) :
    msFreqB (L := L) coord α μ ≠ msFreqB coord α ν := by
  intro h
  have h1 := congrArg Prod.fst h
  rw [msFreqB_fst, msFreqB_fst] at h1
  have hlt := two_mul_lt_pow_estar L
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact hne this

end Freq

/-! ### Power sums determine a small set of nonzero labels -/

/-- **Vandermonde step.** A finite set `D` of indices with injective nonzero labels, of size at
most `K`, whose power sums `∑_{j∈D} α_j^k` vanish for `1 ≤ k ≤ K`, is empty. -/
theorem eq_empty_of_powerSums {ι : Type*} [DecidableEq ι] {α : ι → F} (hinj : Function.Injective α)
    (hne : ∀ j, α j ≠ 0) {D : Finset ι} {K : ℕ} (hDK : D.card ≤ K)
    (hpow : ∀ k, 1 ≤ k → k ≤ K → ∑ j ∈ D, α j ^ k = 0) : D = ∅ := by
  by_contra hD
  set r := D.card with hr
  have hr0 : 0 < r := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hD)
  let e : Fin r ≃ D := D.equivFin.symm
  let x : Fin r → F := fun i => α (e i)
  have hx : Function.Injective x := fun a b hab =>
    e.injective (Subtype.ext (hinj hab))
  -- `M k i = x_i^{k+1} = (Vᵀ diag x)_{k i}`
  let M : Matrix (Fin r) (Fin r) F := (Matrix.vandermonde x).transpose * Matrix.diagonal x
  have hM : M.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.2 hx)
      (Finset.prod_ne_zero_iff.2 fun i _ => hne _)
  have hMv : M.mulVec (fun _ => (1 : F)) = 0 := by
    funext k
    simp only [M, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one, Pi.zero_apply]
    have hk := hpow ((k : ℕ) + 1) (by omega) (by omega)
    rw [← hk]
    rw [← Finset.sum_coe_sort D]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    simp [x, pow_succ]
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hM hMv
  have := congrFun h0 ⟨0, hr0⟩
  simp at this

/-! ### Multiset injectivity through degree `L` -/

section Injective

variable (coord : F →+ (Fin m → ZMod 2)) (α : Fin s → F)

/-- The integer frequency coordinate `∑_j c_j [α_j^{2u-1}]_h` of a multiset. -/
theorem msFreqB_snd_count (μ : Multiset (Fin s)) (u : Fin L) (h : Fin m) :
    (μ.map fun j => bitB coord α j u h).sum = ∑ j, μ.count j * bitB coord α j u h := by
  classical
  rw [Finset.sum_multiset_map_count]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).trans ?_
  · rw [Multiset.mem_toFinset] at hj
    simp [Multiset.count_eq_zero.2 hj]
  · simp [smul_eq_mul]

theorem bitB_le_one (j : Fin s) (u : Fin L) (h : Fin m) : bitB coord α j u h ≤ 1 := by
  unfold bitB
  have := ZMod.val_lt ((coord (α j ^ (2 * ((u : ℕ) + 1) - 1))) h)
  omega

theorem bitB_cast (j : Fin s) (u : Fin L) (h : Fin m) :
    ((bitB coord α j u h : ℕ) : ZMod 2) = (coord (α j ^ (2 * ((u : ℕ) + 1) - 1))) h := by
  unfold bitB
  exact ZMod.natCast_zmod_val _

/-- One bit of the reconstruction: if the multiplicities agree modulo `2^k`, then the labels with
bit `k` set have equal odd power sums `S_{2v-1}` for `v ≤ ⌊L/2^k⌋`. -/
theorem oddPowerSums_eq {μ ν : Multiset (Fin s)} (hμν : msFreqB (L := L) coord α μ = msFreqB coord α ν)
    (hcoord : Function.Injective coord) {k : ℕ}
    (hk : ∀ j, μ.count j % 2 ^ k = ν.count j % 2 ^ k) {v : ℕ} (hv1 : 1 ≤ v) (hvL : v * 2 ^ k ≤ L) :
    ∑ j ∈ univ.filter (fun j => μ.count j / 2 ^ k % 2 = 1), α j ^ (2 * v - 1) =
      ∑ j ∈ univ.filter (fun j => ν.count j / 2 ^ k % 2 = 1), α j ^ (2 * v - 1) := by
  classical
  have hvL' : v ≤ L := le_trans (Nat.le_mul_of_pos_right v (Nat.two_pow_pos k))
    hvL
  set u : Fin L := ⟨v - 1, by omega⟩ with hu
  have huv : (u : ℕ) + 1 = v := by simp [hu]; omega
  apply hcoord
  funext h
  -- the integer coordinate equality modulo `2^{k+1}`
  have h1 := congrArg (fun w : BGrid L m => w.2 u h) hμν
  rw [msFreqB_snd, msFreqB_snd, msFreqB_snd_count, msFreqB_snd_count] at h1
  have hdvd : 2 ^ (k + 1) ∣ 2 ^ eu L (u + 1) := by
    refine Nat.pow_dvd_pow 2 ?_
    have := (lt_eu_iff (L := L) (u := (u : ℕ) + 1) (by omega) (by omega) k).2 (by rw [huv]; exact hvL)
    simpa using this
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
  have h3 : (∑ j, μ.count j * bitB coord α j u h) % 2 ^ (k + 1) =
      (∑ j, ν.count j * bitB coord α j u h) % 2 ^ (k + 1) := by
    rw [← Nat.mod_mod_of_dvd _ hdvd, h2, Nat.mod_mod_of_dvd _ hdvd]
  -- split each multiplicity at bit `k`
  have hsplit : ∀ c : ℕ, c = c % 2 ^ k + 2 ^ k * (c / 2 ^ k % 2) + 2 ^ (k + 1) * (c / 2 ^ (k + 1)) := by
    intro c
    have e1 := Nat.mod_add_div c (2 ^ k)
    have e2 := Nat.mod_add_div (c / 2 ^ k) 2
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at e2
    generalize c / 2 ^ (k + 1) = b at e2 ⊢
    generalize c / 2 ^ k % 2 = t at e2 ⊢
    generalize c / 2 ^ k = a at e1 e2 ⊢
    generalize c % 2 ^ k = r at e1 ⊢
    subst e2
    subst e1
    rw [pow_succ]
    ring
  -- reduce to the bit-`k` parities
  have hpar : (∑ j, (μ.count j / 2 ^ k % 2) * bitB coord α j u h) % 2 =
      (∑ j, (ν.count j / 2 ^ k % 2) * bitB coord α j u h) % 2 := by
    have expand : ∀ c : Fin s → ℕ, ∑ j, c j * bitB coord α j u h =
        ∑ j, (c j % 2 ^ k) * bitB coord α j u h +
          2 ^ k * ∑ j, (c j / 2 ^ k % 2) * bitB coord α j u h +
          2 ^ (k + 1) * ∑ j, (c j / 2 ^ (k + 1)) * bitB coord α j u h := by
      intro c
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [hsplit (c j)]
      ring
    rw [expand (fun j => μ.count j), expand (fun j => ν.count j)] at h3
    have hlow : ∑ j, (μ.count j % 2 ^ k) * bitB coord α j u h =
        ∑ j, (ν.count j % 2 ^ k) * bitB coord α j u h :=
      Finset.sum_congr rfl fun j _ => by rw [hk j]
    rw [hlow] at h3
    set A := ∑ j, (ν.count j % 2 ^ k) * bitB coord α j u h
    set X := ∑ j, (μ.count j / 2 ^ k % 2) * bitB coord α j u h
    set Y := ∑ j, (ν.count j / 2 ^ k % 2) * bitB coord α j u h
    set P := ∑ j, (μ.count j / 2 ^ (k + 1)) * bitB coord α j u h
    set Q := ∑ j, (ν.count j / 2 ^ (k + 1)) * bitB coord α j u h
    have hpk : (0 : ℕ) < 2 ^ k := Nat.two_pow_pos k
    -- `(A + 2^k X) ≡ (A + 2^k Y) mod 2^{k+1}`, so `X ≡ Y mod 2`
    have h4 : (A + 2 ^ k * X) % 2 ^ (k + 1) = (A + 2 ^ k * Y) % 2 ^ (k + 1) := by
      have := h3
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at this
    have h5 := (Nat.ModEq.add_left_cancel' A h4)
    have h6 : 2 ^ k * X ≡ 2 ^ k * Y [MOD 2 ^ k * 2] := by rw [← pow_succ]; exact h5
    exact Nat.ModEq.mul_left_cancel' hpk.ne' h6
  -- read in `ZMod 2`
  have hz := congrArg (fun n : ℕ => (n : ZMod 2)) hpar
  simp only [ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul] at hz
  rw [map_sum, map_sum]
  simp only [Finset.sum_apply]
  rw [Finset.sum_filter, Finset.sum_filter]
  have hterm : ∀ (c : ℕ) (j : Fin s), ((c / 2 ^ k : ℕ) : ZMod 2) * (bitB coord α j u h : ZMod 2) =
      if c / 2 ^ k % 2 = 1 then (coord (α j ^ (2 * v - 1))) h else 0 := by
    intro c j
    rw [bitB_cast, ← huv, ← ZMod.natCast_mod]
    rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ k) with h0 | h1
    · simp [h0]
    · simp [h1]
  simp only [hterm] at hz
  convert hz using 2

theorem card_filter_bit_le (μ : Multiset (Fin s)) (k : ℕ) :
    (univ.filter (fun j => μ.count j / 2 ^ k % 2 = 1)).card * 2 ^ k ≤ Multiset.card μ := by
  classical
  calc (univ.filter (fun j => μ.count j / 2 ^ k % 2 = 1)).card * 2 ^ k
      = ∑ j ∈ univ.filter (fun j => μ.count j / 2 ^ k % 2 = 1), 2 ^ k := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ j ∈ univ.filter (fun j => μ.count j / 2 ^ k % 2 = 1), μ.count j := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_filter] at hj
        have h1 : 1 ≤ μ.count j / 2 ^ k := by
          have hb := hj.2
          generalize μ.count j / 2 ^ k = t at hb ⊢
          omega
        have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).1 h1
        omega
    _ ≤ ∑ j, μ.count j := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = Multiset.card μ := by
        rw [← Multiset.toFinset_sum_count_eq]
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
        rw [Multiset.mem_toFinset] at hj
        exact Multiset.count_eq_zero.2 hj

/-- **Multiset recovery through degree `L`** (H.3). In a field of characteristic two with
injective additive binary coordinates, distinct nonzero labels give frequencies that determine
every multiset of at most `L` labels. -/
theorem msFreqB_injective [CharP F 2] (hcoord : Function.Injective coord)
    (hα : Function.Injective α) (hα0 : ∀ j, α j ≠ 0) {μ ν : Multiset (Fin s)}
    (hμ : Multiset.card μ ≤ L) (hν : Multiset.card ν ≤ L)
    (h : msFreqB (L := L) coord α μ = msFreqB coord α ν) : μ = ν := by
  classical
  have hF : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- multiplicities agree modulo every power of two
  have hmod : ∀ k, ∀ j, μ.count j % 2 ^ k = ν.count j % 2 ^ k := by
    intro k
    induction k with
    | zero => intro j; simp [Nat.mod_one]
    | succ k ih =>
      -- the labels with bit `k` set coincide
      set A := univ.filter (fun j => μ.count j / 2 ^ k % 2 = 1) with hA
      set A' := univ.filter (fun j => ν.count j / 2 ^ k % 2 = 1) with hA'
      set T := L / 2 ^ k with hT
      have hpk : 0 < 2 ^ k := Nat.two_pow_pos k
      have hAT : A.card ≤ T :=
        (Nat.le_div_iff_mul_le hpk).2 ((card_filter_bit_le μ k).trans hμ)
      have hA'T : A'.card ≤ T :=
        (Nat.le_div_iff_mul_le hpk).2 ((card_filter_bit_le ν k).trans hν)
      -- odd power sums agree for `2v - 1 ≤ 2T - 1`
      have hodd : ∀ v, 1 ≤ v → v ≤ T →
          ∑ j ∈ A, α j ^ (2 * v - 1) = ∑ j ∈ A', α j ^ (2 * v - 1) := fun v hv1 hvT =>
        oddPowerSums_eq coord α h hcoord ih hv1 ((Nat.le_div_iff_mul_le hpk).1 hvT)
      -- all power sums agree through `2T`
      have hall : ∀ q, 1 ≤ q → q ≤ 2 * T → ∑ j ∈ A, α j ^ q = ∑ j ∈ A', α j ^ q := by
        intro q
        induction q using Nat.strong_induction_on with
        | _ q ihq =>
          intro hq1 hqT
          rcases Nat.even_or_odd q with ⟨w, hw⟩ | ⟨w, hw⟩
          · -- `S_{2w} = S_w²`
            have hw1 : 1 ≤ w := by omega
            have e : ∀ B : Finset (Fin s), ∑ j ∈ B, α j ^ q = (∑ j ∈ B, α j ^ w) ^ 2 := by
              intro B
              rw [sum_pow_char]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← pow_mul, hw]; ring_nf
            rw [e, e, ihq w (by omega) hw1 (by omega)]
          · have := hodd (w + 1) (by omega) (by omega)
            have hq : 2 * (w + 1) - 1 = q := by omega
            rwa [hq] at this
      -- the symmetric difference has vanishing power sums
      have hsymm : symmDiff A A' = ∅ := by
        refine eq_empty_of_powerSums hα hα0 (K := 2 * T) ?_ fun q hq1 hqT => ?_
        · calc (symmDiff A A').card ≤ (A \ A').card + (A' \ A).card := by
                rw [Finset.symmDiff_def]; exact Finset.card_union_le _ _
            _ ≤ A.card + A'.card := add_le_add (Finset.card_le_card Finset.sdiff_subset)
                (Finset.card_le_card Finset.sdiff_subset)
            _ ≤ 2 * T := by omega
        · have hd : Disjoint (A \ A') (A' \ A) := disjoint_sdiff_sdiff
          rw [Finset.symmDiff_def, Finset.sum_union hd]
          have h1 := Finset.sum_sdiff_sub_sum_sdiff (s₁ := A) (s₂ := A') (f := fun j => α j ^ q)
          rw [hall q hq1 hqT, sub_self] at h1
          -- in characteristic two `x - y = x + y`
          have h2 : ∀ x y : F, x - y = x + y := fun x y => by
            rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero y)]
          rw [h2, add_comm] at h1
          exact h1
      have hAA : A = A' := by
        have hb : symmDiff A A' = ⊥ := hsymm
        exact symmDiff_eq_bot.1 hb
      intro j
      have hb : μ.count j / 2 ^ k % 2 = ν.count j / 2 ^ k % 2 := by
        have hj : j ∈ A ↔ j ∈ A' := by rw [hAA]
        simp only [hA, hA', Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rcases Nat.mod_two_eq_zero_or_one (μ.count j / 2 ^ k) with h0 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one (ν.count j / 2 ^ k) with h0' | h1' <;> simp_all
      -- `c mod 2^{k+1} = c mod 2^k + 2^k (bit k)`
      have hrec : ∀ c : ℕ, c % 2 ^ (k + 1) = c % 2 ^ k + 2 ^ k * (c / 2 ^ k % 2) := by
        intro c
        rw [pow_succ, Nat.mod_mul]
      rw [hrec, hrec, ih j, hb]
  -- for `2^k > L` the multiplicities agree
  apply Multiset.ext.2
  intro j
  have hlt : L < 2 ^ L := Nat.lt_two_pow_self
  have hcμ : μ.count j ≤ L := (Multiset.count_le_card j μ).trans hμ
  have hcν : ν.count j ≤ L := (Multiset.count_le_card j ν).trans hν
  have := hmod L j
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

end Injective

/-! ### The sums of the register widths -/

/-- `e_u` counts the `j` with `2^j u ≤ L`. -/
theorem eu_eq_card {L u : ℕ} (hu : 1 ≤ u) (huL : u ≤ L) :
    eu L u = ((range (L + 1)).filter fun j => u * 2 ^ j ≤ L).card := by
  have : (range (L + 1)).filter (fun j => u * 2 ^ j ≤ L) = range (eu L u) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [lt_eu_iff hu huL]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have : j < 2 ^ j := Nat.lt_two_pow_self
      have : 2 ^ j ≤ u * 2 ^ j := Nat.le_mul_of_pos_left _ (by omega)
      omega
  rw [this, Finset.card_range]

/-- `∑_{u=1}^L e_u = ∑_{j ≤ L} ⌊L/2^j⌋`. -/
theorem sum_eu_eq (L : ℕ) : ∑ u ∈ Icc 1 L, eu L u = ∑ j ∈ range (L + 1), L / 2 ^ j := by
  rw [Finset.sum_congr rfl fun u hu => eu_eq_card (Finset.mem_Icc.1 hu).1 (Finset.mem_Icc.1 hu).2]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.card_filter]
  have : (Icc 1 L).filter (fun u => u * 2 ^ j ≤ L) = Icc 1 (L / 2 ^ j) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hp : 0 < 2 ^ j := Nat.two_pow_pos j
    rw [Nat.le_div_iff_mul_le hp]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      exact le_trans (Nat.le_mul_of_pos_right u hp) h3
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

/-- `∑_{u=1}^L e_u² = ∑_{j ≤ L} (2j + 1)⌊L/2^j⌋`. -/
theorem sum_eu_sq_eq (L : ℕ) :
    ∑ u ∈ Icc 1 L, eu L u ^ 2 = ∑ j ∈ range (L + 1), (2 * j + 1) * (L / 2 ^ j) := by
  have hsq : ∀ n : ℕ, n ^ 2 = ∑ j ∈ range n, (2 * j + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; ring
  have hfil : ∀ u ∈ Icc 1 L, eu L u ^ 2 =
      ∑ j ∈ (range (L + 1)).filter (fun j => u * 2 ^ j ≤ L), (2 * j + 1) := by
    intro u hu
    have hu' := Finset.mem_Icc.1 hu
    rw [hsq]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [lt_eu_iff hu'.1 hu'.2]
    constructor
    · intro h
      refine ⟨?_, h⟩
      have : j < 2 ^ j := Nat.lt_two_pow_self
      have : 2 ^ j ≤ u * 2 ^ j := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · exact fun h => h.2
  rw [Finset.sum_congr rfl hfil]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  have : (Icc 1 L).filter (fun u => u * 2 ^ j ≤ L) = Icc 1 (L / 2 ^ j) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hp : 0 < 2 ^ j := Nat.two_pow_pos j
    rw [Nat.le_div_iff_mul_le hp]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      exact le_trans (Nat.le_mul_of_pos_right u hp) h3
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

theorem geom_half_sum (J : ℕ) : ∑ j ∈ range J, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2) ^ J := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem arith_geom_half_sum (J : ℕ) :
    ∑ j ∈ range J, (2 * (j : ℝ) + 1) * (1 / 2) ^ j = 6 - 2 * (2 * J + 3) * (1 / 2) ^ J := by
  induction J with
  | zero => simp; norm_num
  | succ J ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring

/-- **Eq. (H.18)**: `∑_{u=1}^L e_u < 2L` for `L ≥ 1`. -/
theorem sum_eu_lt {L : ℕ} (hL : 1 ≤ L) : ∑ u ∈ Icc 1 L, eu L u < 2 * L := by
  rw [sum_eu_eq]
  have h : ((∑ j ∈ range (L + 1), L / 2 ^ j : ℕ) : ℝ) < 2 * L := by
    push_cast
    calc ∑ j ∈ range (L + 1), ((L / 2 ^ j : ℕ) : ℝ) ≤ ∑ j ∈ range (L + 1), (L : ℝ) * (1 / 2) ^ j :=
          Finset.sum_le_sum fun j _ => by
            rw [one_div_pow, mul_one_div]
            simpa using (Nat.cast_div_le (α := ℝ) (m := L) (n := 2 ^ j))
      _ = L * (2 - 2 * (1 / 2) ^ (L + 1)) := by rw [← Finset.mul_sum, geom_half_sum]
      _ < 2 * L := by
          have : (0 : ℝ) < (1 / 2) ^ (L + 1) := by positivity
          have : (1 : ℝ) ≤ L := by exact_mod_cast hL
          nlinarith
  exact_mod_cast h

/-- **Eq. (H.19)**: `∑_{u=1}^L e_u² < 6L` for `L ≥ 1`. -/
theorem sum_eu_sq_lt {L : ℕ} (hL : 1 ≤ L) : ∑ u ∈ Icc 1 L, eu L u ^ 2 < 6 * L := by
  rw [sum_eu_sq_eq]
  have h : ((∑ j ∈ range (L + 1), (2 * j + 1) * (L / 2 ^ j) : ℕ) : ℝ) < 6 * L := by
    push_cast
    calc ∑ j ∈ range (L + 1), (2 * (j : ℝ) + 1) * ((L / 2 ^ j : ℕ) : ℝ)
        ≤ ∑ j ∈ range (L + 1), (L : ℝ) * ((2 * (j : ℝ) + 1) * (1 / 2) ^ j) :=
          Finset.sum_le_sum fun j _ => by
            have h1 : ((L / 2 ^ j : ℕ) : ℝ) ≤ L * (1 / 2) ^ j := by
              rw [one_div_pow, mul_one_div]; simpa using (Nat.cast_div_le (α := ℝ) (m := L) (n := 2 ^ j))
            have h2 : (0 : ℝ) ≤ 2 * j + 1 := by positivity
            nlinarith
      _ = L * (6 - 2 * (2 * (L + 1 : ℕ) + 3) * (1 / 2) ^ (L + 1)) := by
          rw [← Finset.mul_sum, arith_geom_half_sum]
      _ < 6 * L := by
          have : (0 : ℝ) < 2 * (2 * ((L + 1 : ℕ) : ℝ) + 3) * (1 / 2) ^ (L + 1) := by positivity
          have : (1 : ℝ) ≤ L := by exact_mod_cast hL
          nlinarith
  exact_mod_cast h

/-- The degree register has at most `L + 1` qubits. -/
theorem estar_le (L : ℕ) : estar L ≤ L + 1 := by
  unfold estar
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  have : 2 * L + 1 ≤ 2 ^ (L + 1) := by
    have := Nat.lt_two_pow_self (n := L)
    rw [pow_succ]; omega
  exact this

end Refined

end LinearQuerySynthesis
