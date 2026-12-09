/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Build

/-!
# Appendix F, Theorem F.1: the count arithmetic and the precision (`Spec_G_bound`)

Block G of the proof of Theorem F.1: the gate count (F.5), `Õ(sh + s C_Z + (k+s)√B_λ)`, from the
per-component costs and the precision (polynomially many bits and
logarithmically many Neumann terms in `L = log₂(d+1) + log₂(B_λ+1) + log₂(1/ε)`).

* `count_le`: with every per-entry quantity (`mcxC m`, `wl P`, one product, `t` products, one
  rotation) at most `Y`, `2^m ≤ 2k`, `C_Z`-bounded phases and `q ≤ 9√B_λ`, the count `tmplCount`
  is at most `690 Λ Y + 2 Λ E` with `Λ = sh + s C_Z + (k+s)√B_λ`. The recurrence is outside the
  amplification loop (`t(s + 2hs) + s` products, using `h ≤ s`), each of the `2q + 1`
  preparations costs `O(k + s)` entries, products and one rotation, and `q(k + s) ≤ 9(k+s)√B_λ`.
* `L ≥ 2` (`colL_parts`), `P = c₀(⌈L⌉ + 1) ≤ 2c₀L`, `m = ⌈log₂ k⌉ ≤ L` (`clog_le_logb`),
  `q = ⌈8√B_λ⌉ ≤ 9√B_λ` (`colQ_le`) and `log₂(1/ξ) ≤ 6 + L` (`logb_colXi`) make every per-entry
  quantity at most `A L^{1 + e_M + e_R}`, `A` depending on `c_M, c_R, e_M, e_R, c₀` only.
* `Spec_G_bound_holds`: `K = 690 A + 2 + 2c₀`, `e = 1 + e_M + e_R`.
-/

namespace LinearQuerySynthesis

namespace Sec6

namespace Col

open Gates

namespace GBound

/-- **The count of the template**: every per-entry quantity at most `Y` gives
`tmplCount ≤ 690 Λ Y + 2 Λ E`, `Λ = sh + s C_Z + (k+s)√B_λ` (`sqB` stands for `√B_λ`). -/
theorem count_le {k s h m P t q mulC rotC phC Cz : ℕ} {sqB E Y : ℝ}
    (hk : 1 ≤ k) (hh : h ≤ s) (hsq : 1 ≤ sqB) (hE : 1 ≤ E) (hY : 0 ≤ Y)
    (hm2 : 2 ^ m ≤ 2 * k)
    (heq : (mcxC m : ℝ) ≤ Y) (hwl : (wl P : ℝ) ≤ Y)
    (hmul : (mulC : ℝ) ≤ Y) (htm : (t : ℝ) * mulC ≤ Y) (hrot : (rotC : ℝ) ≤ Y)
    (hph : phC ≤ s * Cz) (hq : (q : ℝ) ≤ 9 * sqB) :
    (tmplCount k s h m P t q mulC rotC phC : ℝ) ≤
      690 * (((s : ℝ) * h + (s : ℝ) * Cz + ((k + s : ℝ)) * sqB) * Y) +
        2 * (((s : ℝ) * h + (s : ℝ) * Cz + ((k + s : ℝ)) * sqB) * E) := by
  simp only [tmplCount]
  push_cast at hwl ⊢
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = (s : ℝ) * h + (s : ℝ) * Cz + ((k + s : ℝ)) * sqB := ⟨_, rfl⟩
  rw [← hΛ]
  have hK1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hHS : (h : ℝ) ≤ s := by exact_mod_cast hh
  have hM2 : (2 : ℝ) ^ m ≤ 2 * k := by exact_mod_cast hm2
  have hF : (phC : ℝ) ≤ s * Cz := by exact_mod_cast hph
  have hS0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hH0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hC0 : (0 : ℝ) ≤ Cz := Nat.cast_nonneg Cz
  have he0 : (0 : ℝ) ≤ (mcxC m : ℝ) := Nat.cast_nonneg _
  have hW0 : (0 : ℝ) ≤ 2 * (P : ℝ) + 2 := by positivity
  have hmu0 : (0 : ℝ) ≤ mulC := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hSH0 : (0 : ℝ) ≤ (s : ℝ) * h := mul_nonneg hS0 hH0
  have hSC0 : (0 : ℝ) ≤ (s : ℝ) * Cz := mul_nonneg hS0 hC0
  have hKS1 : (k + s : ℝ) ≤ (k + s : ℝ) * sqB := le_mul_of_one_le_right (by linarith) hsq
  have hKSΛ : (k + s : ℝ) * sqB ≤ Λ := by rw [hΛ]; linarith
  have hΛK : (k : ℝ) ≤ Λ := by linarith
  have hΛS : (s : ℝ) ≤ Λ := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛSH : (s : ℝ) * h ≤ Λ := by rw [hΛ]; linarith
  have hΛSC : (s : ℝ) * Cz ≤ Λ := by rw [hΛ]; linarith
  -- the classical stage
  have l1 : (k : ℝ) * (mcxC m : ℝ) ≤ Λ * Y := mul_le_mul hΛK heq he0 hΛ0
  have l2 : (phC : ℝ) ≤ Λ * E := by
    have := le_mul_of_one_le_right hΛ0 hE
    linarith
  have hHS' : (h : ℝ) * s = s * h := mul_comm _ _
  have l3 : ((t : ℝ) * mulC) * ((s : ℝ) + 2 * ((h : ℝ) * s)) ≤ Y * (3 * Λ) :=
    mul_le_mul htm (by linarith) (by positivity) hY
  have l4 : (s : ℝ) * mulC ≤ Λ * Y := mul_le_mul hΛS hmul hmu0 hΛ0
  -- one entry, one preparation, one round
  have e1 : (2 : ℝ) ^ m * (mcxC m : ℝ) ≤ (2 * k) * Y := mul_le_mul hM2 heq he0 (by positivity)
  have e2 : (2 : ℝ) ^ m * (2 * (P : ℝ) + 2) ≤ (2 * k) * Y :=
    mul_le_mul hM2 hwl hW0 (by positivity)
  have e3 : (s : ℝ) * mulC ≤ s * Y := mul_le_mul_of_nonneg_left hmul hS0
  have hKY : Y ≤ (k : ℝ) * Y := le_mul_of_one_le_left hY hK1
  have hSY : 0 ≤ (s : ℝ) * Y := mul_nonneg hS0 hY
  have hent : (2 : ℝ) ^ m * (2 * (mcxC m : ℝ) + 2 * (2 * (P : ℝ) + 2)) +
      2 * ((2 : ℝ) ^ m * (2 * (mcxC m : ℝ))) + (s : ℝ) * mulC + mulC ≤
        17 * (((k : ℝ) + s) * Y) := by
    linarith
  have hprep : 2 * ((2 : ℝ) ^ m * (2 * (mcxC m : ℝ) + 2 * (2 * (P : ℝ) + 2)) +
      2 * ((2 : ℝ) ^ m * (2 * (mcxC m : ℝ))) + (s : ℝ) * mulC + mulC) + rotC ≤
        35 * (((k : ℝ) + s) * Y) := by
    linarith
  have hround : 2 * (2 * ((2 : ℝ) ^ m * (2 * (mcxC m : ℝ) + 2 * (2 * (P : ℝ) + 2)) +
      2 * ((2 : ℝ) ^ m * (2 * (mcxC m : ℝ))) + (s : ℝ) * mulC + mulC) + rotC) + (mcxC m : ℝ) ≤
        71 * (((k : ℝ) + s) * Y) := by
    linarith
  have hqr := mul_le_mul hq hround (by positivity) (by positivity)
  have hKSY : ((k : ℝ) + s) * sqB * Y ≤ Λ * Y := mul_le_mul_of_nonneg_right hKSΛ hY
  have hKSY' : ((k : ℝ) + s) * Y ≤ Λ * Y :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  have hKΛY : (k : ℝ) * Y ≤ Λ * Y := mul_le_mul_of_nonneg_right hΛK hY
  linarith

/-- `k' = 2^{⌈log₂ k⌉} ≤ 2k` for `k ≥ 1` (padding). -/
theorem two_pow_clog_le {k : ℕ} (hk : 1 ≤ k) : 2 ^ Nat.clog 2 k ≤ 2 * k := by
  rcases Nat.lt_or_ge 1 k with hk1 | hk1
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hk1
    rw [Nat.pred_eq_sub_one] at h1
    have h2 : 0 < Nat.clog 2 k := Nat.clog_pos (by norm_num) hk1
    have h3 : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  · have : k = 1 := by omega
    subst this
    simp

theorem one_le_logb_of_two_le {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  have := Real.logb_le_logb_of_le (b := 2) one_lt_two (by norm_num : (0 : ℝ) < 2) hx
  rwa [Real.logb_self_eq_one one_lt_two] at this

/-- The three logarithms of `L`: `log₂(d+1) ≥ 1`, `log₂(B_λ+1) ≥ 1`, `log₂(1/ε) ≥ 0`. -/
theorem colL_parts {k s b : ℕ} {δ ε : ℝ} (hk : 1 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    1 ≤ Real.logb 2 ((k + s : ℝ) + 1) ∧ 1 ≤ Real.logb 2 (Blam b k δ + 1) ∧
      0 ≤ Real.logb 2 (1 / ε) := by
  refine ⟨one_le_logb_of_two_le ?_, one_le_logb_of_two_le ?_,
    Real.logb_nonneg one_lt_two (one_le_one_div hε0 hε1)⟩
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    linarith
  · have := one_le_Blam (k := k) b hδ0 hδ1
    linarith

/-- `m = ⌈log₂ k⌉ ≤ 1 + log₂(d+1)`. -/
theorem clog_le_logb {k : ℕ} (s : ℕ) (hk : 1 ≤ k) :
    (Nat.clog 2 k : ℝ) ≤ 1 + Real.logb 2 ((k + s : ℝ) + 1) := by
  have h2 : ((2 ^ Nat.clog 2 k : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
    exact_mod_cast two_pow_clog_le hk
  push_cast at h2
  have hpos : (0 : ℝ) < 2 * ((k + s : ℝ) + 1) := by positivity
  have h3 : (Nat.clog 2 k : ℝ) ≤ Real.logb 2 (2 * ((k + s : ℝ) + 1)) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hpos, Real.rpow_natCast]
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    linarith
  rwa [Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two] at h3

/-- `q = ⌈8√B_λ⌉ ≤ 9√B_λ`. -/
theorem colQ_le {b k : ℕ} {δ : ℝ} (hB : 1 ≤ Blam b k δ) :
    (colQ b k δ : ℝ) ≤ 9 * Real.sqrt (Blam b k δ) := by
  have hs : 1 ≤ Real.sqrt (Blam b k δ) := Real.one_le_sqrt.2 hB
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 * Real.sqrt (Blam b k δ) by positivity)
  unfold colQ
  linarith

/-- `0 ≤ log₂(1/ξ) ≤ 6 + log₂(B_λ+1) + log₂(1/ε)` for `ξ = ε/(2(2q+1))`, `q ≤ 9√B_λ`. -/
theorem logb_colXi {q : ℕ} {ε B : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hB : 1 ≤ B)
    (hq : (q : ℝ) ≤ 9 * Real.sqrt B) :
    0 ≤ Real.logb 2 (1 / colXi q ε) ∧
      Real.logb 2 (1 / colXi q ε) ≤ 6 + Real.logb 2 (B + 1) + Real.logb 2 (1 / ε) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hc : 1 / colXi q ε = (2 * (2 * (q : ℝ) + 1)) * (1 / ε) := by
    unfold colXi
    rw [one_div_div]
    ring
  rw [hc]
  have hε' : 1 ≤ 1 / ε := one_le_one_div hε0 hε1
  constructor
  · apply Real.logb_nonneg one_lt_two
    nlinarith
  · rw [Real.logb_mul (by positivity) (by positivity)]
    have hsq : Real.sqrt B ≤ B + 1 := by
      nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ B), Real.sqrt_nonneg B]
    have h64 : 2 * (2 * (q : ℝ) + 1) ≤ 2 ^ 6 * (B + 1) := by linarith
    have h1 := Real.logb_le_logb_of_le (b := 2) one_lt_two (by positivity) h64
    have h6 : Real.logb 2 ((2 : ℝ) ^ 6 * (B + 1)) = 6 + Real.logb 2 (B + 1) := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      norm_num
    linarith

end GBound

open GBound in
/-- **Block G (count arithmetic and precision)**, (F.5). -/
theorem Spec_G_bound_holds : Spec_G_bound := by
  intro cM cR eM eR c₀
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 + (4 * (c₀ : ℝ) + 2) + max cM 0 * (4 * (c₀ : ℝ) + 2) ^ eM +
      (c₀ : ℝ) * (2 * c₀ + 1) * (max cM 0 * (4 * (c₀ : ℝ) + 2) ^ eM) +
        max cR 0 * (2 * (c₀ : ℝ) + 5) ^ eR := ⟨_, rfl⟩
  refine ⟨690 * A + 2 + 2 * c₀, 1 + eM + eR, ?_⟩
  intro k s h b hk hh δ ε hδ0 hδ1 hε0 hε1
  have hc₀ : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg c₀
  have hcM : 0 ≤ max cM 0 := le_max_right _ _
  have hcR : 0 ≤ max cR 0 := le_max_right _ _
  have hM0 : 0 ≤ max cM 0 * (4 * (c₀ : ℝ) + 2) ^ eM := by positivity
  have hR0 : 0 ≤ max cR 0 * (2 * (c₀ : ℝ) + 5) ^ eR := by positivity
  have hTM0 : 0 ≤ (c₀ : ℝ) * (2 * c₀ + 1) * (max cM 0 * (4 * (c₀ : ℝ) + 2) ^ eM) := by
    positivity
  have hA2 : 2 ≤ A := by rw [hA]; linarith
  have hA0 : 0 ≤ A := by linarith
  have hAw : 4 * (c₀ : ℝ) + 2 ≤ A := by rw [hA]; linarith
  have hAM : max cM 0 * (4 * (c₀ : ℝ) + 2) ^ eM ≤ A := by rw [hA]; linarith
  have hATM : (c₀ : ℝ) * (2 * c₀ + 1) * (max cM 0 * (4 * (c₀ : ℝ) + 2) ^ eM) ≤ A := by
    rw [hA]; linarith
  have hAR : max cR 0 * (2 * (c₀ : ℝ) + 5) ^ eR ≤ A := by rw [hA]; linarith
  have hδ1' : δ ≤ 1 := by linarith
  obtain ⟨hl1, hl2, hl3⟩ := colL_parts (s := s) (b := b) hk hδ0 hδ1' hε0 hε1
  have hB1 : 1 ≤ Blam b k δ := one_le_Blam b hδ0 hδ1'
  -- `L ≥ 2` and `E = L^e ≥ L`
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = colL k s b δ ε := ⟨_, rfl⟩
  rw [← hL]
  have hLsum : L = Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (Blam b k δ + 1) +
      Real.logb 2 (1 / ε) := by rw [hL]; rfl
  have hL2 : 2 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = L ^ (1 + eM + eR) := ⟨_, rfl⟩
  rw [← hEdef]
  have hE1 : 1 ≤ E := hEdef ▸ one_le_pow₀ hL1
  have hE0 : 0 ≤ E := by linarith
  have hLE : L ≤ E := hEdef ▸ le_self_pow₀ hL1 (by omega)
  have hLM : L ^ (eM + 1) ≤ E := hEdef ▸ pow_le_pow_right₀ hL1 (by omega)
  have hLM' : L ^ eM ≤ E := hEdef ▸ pow_le_pow_right₀ hL1 (by omega)
  have hLR : L ^ eR ≤ E := hEdef ▸ pow_le_pow_right₀ hL1 (by omega)
  -- the precision `P ≤ 2 c₀ L`
  have hP : (colP c₀ k s b δ ε : ℝ) ≤ 2 * c₀ * L := by
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ L by linarith)
    unfold colP
    rw [← hL]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hc.le hc₀
    have h2 := mul_le_mul_of_nonneg_left hL2 hc₀
    linarith
  -- `q ≤ 9√B_λ`, `log₂(1/ξ)`, `m = ⌈log₂ k⌉`
  have hq := colQ_le hB1
  obtain ⟨hX0, hX⟩ := logb_colXi hε0 hε1 hB1 hq
  have hm2 := two_pow_clog_le hk
  have hmL := clog_le_logb s hk
  generalize colP c₀ k s b δ ε = P at hP ⊢
  generalize colQ b k δ = q at hq hX0 hX ⊢
  generalize Real.logb 2 (1 / colXi q ε) = lx at hX0 hX ⊢
  generalize Nat.clog 2 k = m at hm2 hmL ⊢
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hLE (by positivity : (0 : ℝ) ≤ 2 * c₀)
    have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 690 * A + 2) hE0
    linarith
  intro mulC rotC phC Cz hmul hrot hph
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  -- `mcxC m ≤ 2m ≤ 2L`
  have heq : (mcxC m : ℝ) ≤ A * E := by
    have h0 : mcxC m ≤ 2 * m := by unfold mcxC; omega
    have h1 : (mcxC m : ℝ) ≤ 2 * m := by exact_mod_cast h0
    have h2 := mul_le_mul_of_nonneg_right hA2 hE0
    linarith
  -- the word length `wl P = 2P + 2`
  have hwl : (wl P : ℝ) ≤ A * E := by
    have h1 := mul_le_mul_of_nonneg_left hLE (by positivity : (0 : ℝ) ≤ 4 * c₀ + 2)
    have h2 := mul_le_mul_of_nonneg_right hAw hE0
    push_cast
    linarith
  -- the multiply–accumulate count `c_M (wl P + 1)^{e_M}`
  have hmulL : (mulC : ℝ) ≤ (max cM 0 * (4 * (c₀ : ℝ) + 2) ^ eM) * L ^ eM := by
    have hX10 : (0 : ℝ) ≤ ((wl P : ℕ) : ℝ) + 1 := by positivity
    have hX1 : ((wl P : ℕ) : ℝ) + 1 ≤ (4 * c₀ + 2) * L := by push_cast; linarith
    calc (mulC : ℝ) ≤ cM * (((wl P : ℕ) : ℝ) + 1) ^ eM := hmul
      _ ≤ max cM 0 * (((wl P : ℕ) : ℝ) + 1) ^ eM :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hX10 _)
      _ ≤ max cM 0 * ((4 * c₀ + 2) * L) ^ eM :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX10 hX1 _) hcM
      _ = (max cM 0 * (4 * (c₀ : ℝ) + 2) ^ eM) * L ^ eM := by rw [mul_pow]; ring
  have hmulY : (mulC : ℝ) ≤ A * E :=
    le_trans hmulL (mul_le_mul hAM hLM' (pow_nonneg (by linarith) _) hA0)
  -- the Neumann steps `t = c₀ (P + 1)` times one product
  have htmY : ((colT c₀ P : ℕ) : ℝ) * mulC ≤ A * E := by
    have ht : ((colT c₀ P : ℕ) : ℝ) ≤ c₀ * (2 * c₀ + 1) * L := by
      unfold colT
      push_cast
      have h1 := mul_le_mul_of_nonneg_left hP hc₀
      have h2 := le_mul_of_one_le_right hc₀ hL1
      linarith
    calc ((colT c₀ P : ℕ) : ℝ) * mulC
        ≤ (c₀ * (2 * c₀ + 1) * L) * ((max cM 0 * (4 * (c₀ : ℝ) + 2) ^ eM) * L ^ eM) :=
          mul_le_mul ht hmulL (Nat.cast_nonneg _) (by positivity)
      _ = ((c₀ : ℝ) * (2 * c₀ + 1) * (max cM 0 * (4 * (c₀ : ℝ) + 2) ^ eM)) * L ^ (eM + 1) := by
          ring
      _ ≤ A * E := mul_le_mul hATM hLM (pow_nonneg (by linarith) _) hA0
  -- the rotation count `c_R (P + log₂(1/ξ) + 1)^{e_R}`
  have hrotY : (rotC : ℝ) ≤ A * E := by
    have hX20 : (0 : ℝ) ≤ (P : ℝ) + lx + 1 := by linarith
    have hX2 : (P : ℝ) + lx + 1 ≤ (2 * c₀ + 5) * L := by linarith
    calc (rotC : ℝ) ≤ cR * ((P : ℝ) + lx + 1) ^ eR := hrot
      _ ≤ max cR 0 * ((P : ℝ) + lx + 1) ^ eR :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hX20 _)
      _ ≤ max cR 0 * ((2 * c₀ + 5) * L) ^ eR :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX20 hX2 _) hcR
      _ = (max cR 0 * (2 * (c₀ : ℝ) + 5) ^ eR) * L ^ eR := by rw [mul_pow]; ring
      _ ≤ A * E := mul_le_mul hAR hLR (pow_nonneg (by linarith) _) hA0
  have key := count_le (h := h) (sqB := Real.sqrt (Blam b k δ)) (E := E) (Y := A * E)
    (P := P) (t := colT c₀ P) (q := q) hk hh (Real.one_le_sqrt.2 hB1) hE1 (by positivity) hm2
    heq hwl hmulY htmY hrotY hph hq
  have h0 : 0 ≤ ((s : ℝ) * h + (s : ℝ) * Cz + ((k + s : ℝ)) * Real.sqrt (Blam b k δ)) * E := by
    positivity
  have h1 := mul_nonneg hc₀ h0
  linarith

end Col

end Sec6

end LinearQuerySynthesis
