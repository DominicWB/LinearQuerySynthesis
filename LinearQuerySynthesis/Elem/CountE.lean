/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.MainE

/-!
# The wires and the gates of the equal-register construction are polynomial

Every parameter of the equal-register construction is at most `Z = 1300 (n + p + 1)` (`PLe`, `ppT_le`, `KM_le_ZE`,
…). The wire and gate bounds are monotone in the parameters, so they are at most their values at
`ppZ Z` (all preparation parameters `Z`), which are explicit polynomials:

* **`widthE_le`**: `widthE n p ≤ 10⁶ Z⁶`;
* **`gatesE_le`**: `gatesE n p Lw ≤ 2·10¹⁰ Z⁶ (Lw + 1)` for rotation words of length at most `Lw`;
* **`thm11_elementary_poly`**: Equal-register synthesis in elementary gates with these counts;
* `inv_ηE_le`, `logb_ηE_le`: the rotation precision `ηE n p` is at least `2^{-(4n + 5p + 64)}`;
* **`thm11_elementary_rz`**: with the rotation synthesis `RzSynth`, rotation words of length at most
  `⌈c (4n + 5p + 65)^e⌉`, so the gate count is polynomial in `n + p`.

The constants are crude: the bounds only certify that the counts are polynomial in `n + p` and
linear in the length of the rotation words.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### The parameters -/

section Params

variable (n p : ℕ)

/-- The common bound of the equal-register parameters. -/
abbrev ZE : ℕ := 1300 * (n + p + 1)

theorem one_le_ZE : 1 ≤ ZE n p := by unfold ZE; omega

theorem cJ_le_J : Prm.cJ n ≤ Prm.J n + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem L_le_lin : Prm.L n p ≤ 180 * n + p + 11 := by
  have h1 := cJ_le_J n; have h2 := Prm.J_le n
  unfold Prm.L; have := Nat.div_le_self (p + 10 + Prm.cJ n) 2; omega

theorem D_le_lin : Prm.D n p ≤ 180 * n + p + 95 := by
  have h1 := cJ_le_J n; have h2 := Prm.J_le n
  unfold Prm.D; omega

theorem P_le_pow' : Prm.P n p ≤ 2 ^ (n + Prm.L n p + 2) := by
  have hP : Prm.P n p ≤ 2 * (2 ^ n + Prm.L n p) := (Nat.find_spec (Prm.prime_exists n p)).2.1
  have hL : Prm.L n p ≤ 2 ^ Prm.L n p := Nat.lt_two_pow_self.le
  have h1 : 2 ^ n ≤ 2 ^ (n + Prm.L n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ Prm.L n p ≤ 2 ^ (n + Prm.L n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : 2 ^ (n + Prm.L n p + 2) = 4 * 2 ^ (n + Prm.L n p) := by rw [pow_add]; ring
  omega

theorem KM_le_lin : Prm.KM n p ≤ n + 2 * Prm.L n p + 3 := Prm.KM_le_pub rfl (Prm.ok n p).hL1

theorem K₁_le_lin : Prm.K₁ n p ≤ n + Prm.L n p + 3 := by
  refine Nat.clog_le_of_le_pow ?_
  have hL : Prm.L n p + 1 ≤ 2 ^ (Prm.L n p + 1) := Nat.lt_two_pow_self.le
  have hL' : Prm.L n p ≤ 2 ^ Prm.L n p := Nat.lt_two_pow_self.le
  have h1 : 2 * (Prm.L n p + 1) * 2 ^ n ≤ 2 * 2 ^ (Prm.L n p + 1) * 2 ^ n := by gcongr
  have e1 : 2 * 2 ^ (Prm.L n p + 1) * 2 ^ n = 2 ^ (n + Prm.L n p + 2) := by
    rw [show n + Prm.L n p + 2 = 1 + (Prm.L n p + 1) + n by ring, pow_add, pow_add]; ring
  have h2 : 2 ^ Prm.L n p ≤ 2 ^ (n + Prm.L n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : 2 ^ (n + Prm.L n p + 3) = 2 * 2 ^ (n + Prm.L n p + 2) := by rw [pow_succ]; ring
  omega

theorem K₂_le_lin : Prm.K₂ n p ≤ 2 * (Prm.K₁ n p + 2 * Prm.D n p + 4) + Prm.D n p + 3 := by
  refine Nat.clog_le_of_le_pow ?_
  have hQ : Prm.Q n p + 1 ≤ 2 ^ (Prm.K₁ n p + 2 * Prm.D n p + 4) := by
    unfold Prm.Q
    have e : 2 ^ (Prm.K₁ n p + 2 * Prm.D n p + 4) = 2 * 2 ^ (Prm.K₁ n p + 2 * Prm.D n p + 3) := by
      rw [pow_succ]; ring
    have := Nat.one_le_two_pow (n := Prm.K₁ n p + 2 * Prm.D n p + 3)
    omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul hQ hQ) (le_refl (Prm.B n p))
  unfold Prm.B at h ⊢
  rw [← pow_add, ← pow_add] at h
  refine h.trans (le_of_eq ?_)
  congr 1; ring

/-- All preparation parameters at most `Z`. -/
structure PLe (pp : PPar) (Z : ℕ) : Prop where
  K₁ : pp.K₁ ≤ Z
  q : pp.q ≤ Z
  K₂ : pp.K₂ ≤ Z
  Kh : pp.Kh ≤ Z
  b : pp.b ≤ Z
  bB : pp.bB ≤ Z

theorem ppT_le : PLe (ppT n p) (ZE n p) := by
  have hL := L_le_lin n p
  have hD := D_le_lin n p
  have hK₁ := K₁_le_lin n p
  have hK₂ := K₂_le_lin n p
  have hq : Prm.qQ n p ≤ Prm.K₁ n p + 2 * Prm.D n p + 3 := le_rfl
  have hKh : Prm.Kh n p ≤ Prm.qQ n p + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Prm.K₁ n p ≤ _; unfold ZE; omega
  · show Prm.qQ n p ≤ _; unfold ZE; omega
  · show Prm.K₂ n p ≤ _; unfold ZE; omega
  · show Prm.Kh n p ≤ _; unfold ZE; omega
  · show Prm.bF n p ≤ _; unfold Prm.bF ZE; omega
  · show Prm.D n p + 3 ≤ _; unfold ZE; omega

theorem J_le_ZE : Prm.J n ≤ ZE n p := by have := Prm.J_le n; unfold ZE; omega

theorem L_le_ZE : Prm.L n p ≤ ZE n p := by have := L_le_lin n p; unfold ZE; omega

theorem KM_le_ZE : Prm.KM n p ≤ ZE n p := by
  have := KM_le_lin n p; have := L_le_lin n p; unfold ZE; omega

theorem mbT_le_ZE : mbT n p ≤ ZE n p := by
  have h1 : mbT n p ≤ Prm.L n p + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have := L_le_lin n p; unfold ZE; omega

theorem d₀_le : Prm.d₀ n ≤ 256 := (Prm.ok n 0).hd0'.le

end Params

/-- **All preparation parameters `Z`.** -/
abbrev ppZ (Z : ℕ) : PPar := ⟨Z, Z, Z, Z, Z, Z⟩

/-! ### The bounds with explicit widths -/

/-- The work wires of the rotation control, for the width `wC` and `nC` index bits. -/
abbrev ctGW (wC nC : ℕ) : ℕ := 2 + 6 * wC ^ 2 * (3 * nC + 3 * 0 + 15)

/-- The pool bound of a stage with explicit tested wires `nT` and widths `wO`, `wI`. -/
noncomputable abbrev poolB' (pp : PPar) (k L mb nT wO wI : ℕ) : ℕ :=
  1 + (Fintype.card (DtA k mb) + (Fintype.card (NegA k L) + (Fintype.card (PCore pp) +
    (Fintype.card (PMixA pp mb pp.K₁) + (Fintype.card (PDecA pp) + (Fintype.card (BsA pp.K₁) +
      (ptCard nT 0 wO + ptCard nT pp.K₁ wI)))))))

theorem poolB_eq (pp : PPar) (k L mb nR : ℕ) :
    poolB pp k L mb nR = poolB' pp k L mb (nTB pp k L mb nR) (wOB pp k L mb nR)
      (wIB pp k L mb nR) := rfl

/-- The pool bound of the terminal with explicit tested wires `nW`, widths `wT`, `wC` and `nC`
index bits of the rotation control. -/
noncomputable abbrev tPoolW (pp : PPar) (nW wT wC nC : ℕ) : ℕ :=
  Fintype.card (PCore pp) + (Fintype.card (PMixA pp pp.K₁ 0) + (Fintype.card (BsA pp.K₁) +
    (ptCard nW pp.K₁ wT + (Fintype.card (ShA pp) + (1 + (nC * wC + ctGW wC nC))))))

theorem card_TPool_le (pp : PPar) :
    Fintype.card (TPool pp) ≤ tPoolW pp (nWT pp) (wdT pp) (wdC pp) (nCt pp) := by
  have e : Fintype.card (TPool pp) = Fintype.card (PCore pp) + (Fintype.card (PMixA pp pp.K₁ 0) +
      (Fintype.card (BsA pp.K₁) + (Fintype.card (PtA (nWT pp) pp.K₁ (wdT pp)) +
        (Fintype.card (ShA pp) + Fintype.card (RtA pp))))) := by
    simp only [TPool, Fintype.card_sum]
  have h1 := card_PtA_le (nWT pp) pp.K₁ (wdT pp)
  have h2 : Fintype.card (RtA pp) ≤ 1 + (nCt pp * wdC pp + ctGW (wdC pp) (nCt pp)) := by
    simp only [RtA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, add_zero]
    have : nCt pp * (wdC pp - 1) ≤ nCt pp * wdC pp := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have e2 : ctG pp = ctGW (wdC pp) (nCt pp) := rfl
    omega
  rw [e]
  unfold tPoolW
  omega

/-- The gates of the terminal with explicit widths: `d₁ = d - 1` Givens rotations, the port test on
`nW` wires of width `wT`, the rotation control of width `wC` on `nC` index bits. -/
abbrev trmBW (pp : PPar) (d₁ Lw q nW wT wC nC : ℕ) : ℕ :=
  (2 * q + 1) * (prepG pp Lw + mixB pp pp.K₁ 0 +
    (d₁ * (shB pp + (2 * (19 * (4 * ctGW wC nC + 1)) + (6 + (2 * Lw + 2))) + shB pp) +
      ((2 * Lw + 18) + bsB pp.K₁))) + 2 * q * portB nW pp.K₁ wT

theorem trmB_eq (pp : PPar) (d Lw q : ℕ) :
    trmB pp d Lw q = trmBW pp (d - 1) Lw q (nWT pp) (wdT pp) (wdC pp) (nCt pp) := rfl

/-! ### Monotonicity -/

section Mono

variable {pp : PPar} {Z : ℕ}

theorem stG_le_ppZ (h : PLe pp Z) {k L mb Lw nO wO nI wI nO' wO' nI' wI' : ℕ} (hk : k ≤ Z)
    (hL : L ≤ Z) (hmb : mb ≤ Z) (h1 : nO ≤ nO') (h2 : wO ≤ wO') (h3 : nI ≤ nI') (h4 : wI ≤ wI') :
    stG pp k L mb Lw nO wO nI wI ≤ stG (ppZ Z) Z Z Z Lw nO' wO' nI' wI' := by
  obtain ⟨hK₁, hq, hK₂, hKh, hb, hbB⟩ := h
  simp only [stG, unOutB, unInB, qG, prepG, pUB, pAB, mixB, decB, dtB, negB, portsB, portB, bsB,
    ptG, pSubG, pXG, pDG, pNG, pPhG, pDecG, pMixG, pMixN, pMixWd, dtG, negG, bsG, pSubWd, pXWd,
    pDWd, pNWd, pPhWd, pDecWd, letsSize_negEs]
  gcongr

theorem poolB'_le_ppZ (h : PLe pp Z) {k L mb nT wO wI nT' wO' wI' : ℕ} (hk : k ≤ Z)
    (hL : L ≤ Z) (hmb : mb ≤ Z) (h1 : nT ≤ nT') (h2 : wO ≤ wO') (h3 : wI ≤ wI') :
    poolB' pp k L mb nT wO wI ≤ poolB' (ppZ Z) Z Z Z nT' wO' wI' := by
  obtain ⟨hK₁, hq, hK₂, hKh, hb, hbB⟩ := h
  simp only [poolB', DtA, NegA, PCore, PSubA, PPhA, PDgA, PXorA, PN0A, PMixA, PDecA, BsA,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  simp only [ptCard, ptG, dtG, negG, letsSize_negEs, pSubG, pPhG, pDG, pXG, pNG, pMixG, pDecG, bsG,
    pSubWd, pPhWd, pDWd, pXWd, pNWd, pMixN, pMixWd, pDecWd]
  gcongr

theorem tPoolW_le_ppZ (h : PLe pp Z) {nW wT wC nC nW' wT' wC' nC' : ℕ} (h1 : nW ≤ nW')
    (h2 : wT ≤ wT') (h3 : wC ≤ wC') (h4 : nC ≤ nC') :
    tPoolW pp nW wT wC nC ≤ tPoolW (ppZ Z) nW' wT' wC' nC' := by
  obtain ⟨hK₁, hq, hK₂, hKh, hb, hbB⟩ := h
  simp only [tPoolW, PCore, PSubA, PPhA, PDgA, PXorA, PN0A, PMixA, BsA, ShA,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  simp only [ctGW, ptCard, ptG, pSubG, pPhG, pDG, pXG, pNG, pMixG, bsG, shG, pSubWd, pPhWd, pDWd,
    pXWd, pNWd, pMixN, pMixWd]
  gcongr

theorem trmBW_le_ppZ (h : PLe pp Z) {d₁ Lw q nW wT wC nC d₁' nW' wT' wC' nC' : ℕ}
    (h0 : d₁ ≤ d₁') (h1 : nW ≤ nW') (h2 : wT ≤ wT') (h3 : wC ≤ wC') (h4 : nC ≤ nC') :
    trmBW pp d₁ Lw q nW wT wC nC ≤ trmBW (ppZ Z) d₁' Lw q nW' wT' wC' nC' := by
  obtain ⟨hK₁, hq, hK₂, hKh, hb, hbB⟩ := h
  simp only [trmBW, ctGW, prepG, pUB, pAB, mixB, shB, bsB, portB, ptG, pSubG, pXG, pDG, pNG,
    pPhG, pMixG, pMixN, pMixWd, shG, bsG, pSubWd, pXWd, pDWd, pNWd, pPhWd]
  gcongr

end Mono

/-! ### The widths -/

section Widths

variable {pp : PPar} {Z : ℕ}

theorem clog_two_le (x : ℕ) : Nat.clog 2 (x + 1) ≤ x := Nat.clog_le_of_le_pow Nat.lt_two_pow_self

theorem card_TWk_eq (pp : PPar) : Fintype.card (TWk pp) = 3 * pp.K₁ + pp.KW + pp.q + 3 := by
  simp only [TWk, MixW, SW, Fintype.card_sum, Fintype.card_fin]
  ring

theorem card_TWr_eq (pp : PPar) : Fintype.card (TWr pp) = 4 * pp.K₁ + pp.KW + pp.q + 3 := by
  simp only [TWr, TWk, MixW, SW, Fintype.card_sum, Fintype.card_fin]
  ring

theorem KW_le (h : PLe pp Z) : pp.KW ≤ 3 * Z := by
  have := h.K₂; have := h.Kh; have := h.b; unfold PPar.KW; omega

theorem nWT_le (h : PLe pp Z) : nWT pp ≤ 7 * Z + 3 := by
  have h1 := card_TWk_eq pp; have := KW_le h; have := h.K₁; have := h.q
  unfold nWT; omega

theorem wdT_le (h : PLe pp Z) : wdT pp ≤ 8 * Z + 5 := by
  have h1 := clog_two_le (nWT pp); have := nWT_le h; have := h.K₁; unfold wdT; omega

theorem nCt_le (h : PLe pp Z) : nCt pp ≤ Z := by have := h.K₁; unfold nCt; omega

theorem wdC_le (h : PLe pp Z) : wdC pp ≤ Z + 2 := by
  have h1 := clog_two_le (nCt pp); have := nCt_le h; unfold wdC; omega

theorem TWr_le (h : PLe pp Z) : Fintype.card (TWr pp) ≤ 8 * Z + 3 := by
  have h1 := card_TWr_eq pp; have := KW_le h; have := h.K₁; have := h.q; omega

theorem cEW_le (h : PLe pp Z) {k L mb : ℕ} (hk : k ≤ Z) (hL : L ≤ Z) (hmb : mb ≤ Z) :
    cEW pp k L mb ≤ Z ^ 2 + 16 * Z + 4 := by
  have h1 := card_StEW pp k L mb
  have := KW_le h; have := h.K₁; have := h.q
  have h2 : (L + 1) * k ≤ (Z + 1) * Z := Nat.mul_le_mul (by omega) hk
  have e : (Z + 1) * Z = Z ^ 2 + Z := by ring
  unfold cEW
  omega

theorem cube_le_two_pow (Z : ℕ) : Z ^ 3 ≤ 2 ^ (3 * Z) := by
  rw [pow_mul, show (2 : ℕ) ^ 3 = 8 from rfl]
  have h : Z ≤ 2 ^ Z := Nat.lt_two_pow_self.le
  calc Z ^ 3 ≤ (2 ^ Z) ^ 3 := Nat.pow_le_pow_left h 3
    _ = 8 ^ Z := by rw [← pow_mul, mul_comm, pow_mul]; rfl

/-- The width of a port test on at most `53 Z³` wires. -/
theorem clog_cube_le (hZ : 1 ≤ Z) {x : ℕ} (hx : x ≤ 53 * Z ^ 3) : Nat.clog 2 (x + 1) ≤ 3 * Z + 6 := by
  refine Nat.clog_le_of_le_pow ?_
  have h1 := cube_le_two_pow Z
  have h2 : 1 ≤ Z ^ 3 := Nat.one_le_pow _ _ hZ
  rw [pow_add, show (2 : ℕ) ^ 6 = 64 from rfl]
  omega

end Widths

/-! ### The explicit polynomials -/

section Poly

variable {Z : ℕ}

theorem poolB'_poly (hZ : 1 ≤ Z) :
    poolB' (ppZ Z) Z Z Z (53 * Z ^ 3) (3 * Z + 8) (4 * Z + 8) ≤ 400000 * Z ^ 5 := by
  simp only [poolB', DtA, NegA, PCore, PSubA, PPhA, PDgA, PXorA, PN0A, PMixA, PDecA, BsA,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  simp only [ptCard, ptG, dtG, negG, letsSize_negEs, pSubG, pPhG, pDG, pXG, pNG, pMixG, pDecG, bsG,
    pSubWd, pPhWd, pDWd, pXWd, pNWd, pMixN, pMixWd, pDecWd, Nat.reduceSubDiff]
  have h1 : Z ≤ Z ^ 5 := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ 5 := Nat.pow_le_pow_right hZ (by norm_num)
  have h2 : Z ^ 2 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ (by norm_num)
  have h3 : Z ^ 3 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ (by norm_num)
  have h4 : Z ^ 4 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ (by norm_num)
  have h0 : 1 ≤ Z ^ 5 := Nat.one_le_pow _ _ hZ
  ring_nf
  omega

theorem tPoolW_poly (hZ : 1 ≤ Z) :
    tPoolW (ppZ Z) (7 * Z + 3) (8 * Z + 5) (Z + 2) Z ≤ 200000 * Z ^ 4 := by
  simp only [tPoolW, PCore, PSubA, PPhA, PDgA, PXorA, PN0A, PMixA, BsA, ShA,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  simp only [ctGW, ptCard, ptG, pSubG, pPhG, pDG, pXG, pNG, pMixG, bsG, shG, pSubWd, pPhWd, pDWd,
    pXWd, pNWd, pMixN, pMixWd, Nat.reduceSubDiff]
  have h1 : Z ≤ Z ^ 4 := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
  have h2 : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
  have h3 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
  have h0 : 1 ≤ Z ^ 4 := Nat.one_le_pow _ _ hZ
  ring_nf
  omega

theorem stG_poly (hZ : 1 ≤ Z) (Lw : ℕ) :
    stG (ppZ Z) Z Z Z Lw (53 * Z ^ 3) (3 * Z + 8) (53 * Z ^ 3) (4 * Z + 8) ≤
      250000000 * Z ^ 5 * (Lw + 1) := by
  simp only [stG, unOutB, unInB, qG, prepG, pUB, pAB, mixB, decB, dtB, negB, portsB, portB, bsB,
    ptG, pSubG, pXG, pDG, pNG, pPhG, pDecG, pMixG, pMixN, pMixWd, dtG, negG, bsG, pSubWd, pXWd,
    pDWd, pNWd, pPhWd, pDecWd, letsSize_negEs]
  have p1 : Z ≤ Z ^ 5 := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ 5 := Nat.pow_le_pow_right hZ (by norm_num)
  have p2 : Z ^ 2 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ (by norm_num)
  have p3 : Z ^ 3 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ (by norm_num)
  have p4 : Z ^ 4 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ (by norm_num)
  have p0 : 1 ≤ Z ^ 5 := Nat.one_le_pow _ _ hZ
  have q1 : Z * Lw ≤ Z ^ 5 * Lw := Nat.mul_le_mul_right _ p1
  have q2 : Z ^ 2 * Lw ≤ Z ^ 5 * Lw := Nat.mul_le_mul_right _ p2
  have q3 : Z ^ 3 * Lw ≤ Z ^ 5 * Lw := Nat.mul_le_mul_right _ p3
  have q4 : Z ^ 4 * Lw ≤ Z ^ 5 * Lw := Nat.mul_le_mul_right _ p4
  have q0 : Lw ≤ Z ^ 5 * Lw := Nat.le_mul_of_pos_left _ (by omega)
  ring_nf
  ring_nf at q1 q2 q3 q4 q0
  omega

theorem trmBW_poly (hZ : 1 ≤ Z) (Lw : ℕ) :
    trmBW (ppZ Z) 255 Lw 26 (7 * Z + 3) (8 * Z + 5) (Z + 2) Z ≤
      11000000000 * Z ^ 4 * (Lw + 1) := by
  simp only [trmBW, ctGW, prepG, pUB, pAB, mixB, shB, bsB, portB, ptG, pSubG, pXG, pDG, pNG,
    pPhG, pMixG, pMixN, pMixWd, shG, bsG, pSubWd, pXWd, pDWd, pNWd, pPhWd]
  have p1 : Z ≤ Z ^ 4 := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
  have p2 : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
  have p3 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
  have p0 : 1 ≤ Z ^ 4 := Nat.one_le_pow _ _ hZ
  have q1 : Z * Lw ≤ Z ^ 4 * Lw := Nat.mul_le_mul_right _ p1
  have q2 : Z ^ 2 * Lw ≤ Z ^ 4 * Lw := Nat.mul_le_mul_right _ p2
  have q3 : Z ^ 3 * Lw ≤ Z ^ 4 * Lw := Nat.mul_le_mul_right _ p3
  have q0 : Lw ≤ Z ^ 4 * Lw := Nat.le_mul_of_pos_left _ (by omega)
  ring_nf
  ring_nf at q1 q2 q3 q0
  omega

end Poly

/-! ### Equal-register synthesis: the counts -/

section Final

variable (n p : ℕ)

theorem nRE_le : nRE n p ≤ ZE n p ^ 3 + 16 * ZE n p ^ 2 + 12 * ZE n p + 3 := by
  have h := ppT_le n p
  have h1 := TWr_le h
  have h2 := cEW_le h (KM_le_ZE n p) (L_le_ZE n p) (mbT_le_ZE n p)
  have h3 : Prm.J n * cEW (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) ≤
      ZE n p * (ZE n p ^ 2 + 16 * ZE n p + 4) := Nat.mul_le_mul (J_le_ZE n p) h2
  have e : ZE n p * (ZE n p ^ 2 + 16 * ZE n p + 4) = ZE n p ^ 3 + 16 * ZE n p ^ 2 + 4 * ZE n p := by
    ring
  show Fintype.card (TWr (ppT n p)) +
    Prm.J n * cEW (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) ≤ _
  omega

theorem nTB_le : nTB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) (nRE n p) ≤ 53 * ZE n p ^ 3 := by
  have h := ppT_le n p
  have h1 := nRE_le n p
  have h2 := cEW_le h (KM_le_ZE n p) (L_le_ZE n p) (mbT_le_ZE n p)
  have hZ := one_le_ZE n p
  have p1 : ZE n p ≤ ZE n p ^ 3 := by
    calc ZE n p = ZE n p ^ 1 := (pow_one _).symm
      _ ≤ ZE n p ^ 3 := Nat.pow_le_pow_right hZ (by norm_num)
  have p2 : ZE n p ^ 2 ≤ ZE n p ^ 3 := Nat.pow_le_pow_right hZ (by norm_num)
  have p0 : 1 ≤ ZE n p ^ 3 := Nat.one_le_pow _ _ hZ
  unfold nTB
  omega

theorem wOB_le : wOB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) (nRE n p) ≤ 3 * ZE n p + 8 := by
  have := clog_cube_le (one_le_ZE n p) (nTB_le n p)
  unfold wOB; omega

theorem wIB_le : wIB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) (nRE n p) ≤ 4 * ZE n p + 8 := by
  have := clog_cube_le (one_le_ZE n p) (nTB_le n p)
  have := (ppT_le n p).K₁
  unfold wIB; omega

theorem poolB_le : poolB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) (nRE n p) ≤
    400000 * ZE n p ^ 5 := by
  rw [poolB_eq]
  exact (poolB'_le_ppZ (ppT_le n p) (KM_le_ZE n p) (L_le_ZE n p) (mbT_le_ZE n p) (nTB_le n p)
    (wOB_le n p) (wIB_le n p)).trans (poolB'_poly (one_le_ZE n p))

theorem TPool_le : Fintype.card (TPool (ppT n p)) ≤ 200000 * ZE n p ^ 4 := by
  have h := ppT_le n p
  exact (card_TPool_le _).trans ((tPoolW_le_ppZ h (nWT_le h) (wdT_le h) (wdC_le h)
    (nCt_le h)).trans (tPoolW_poly (one_le_ZE n p)))

theorem stGB_le (Lw : ℕ) : stGB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) Lw (nRE n p) ≤
    250000000 * ZE n p ^ 5 * (Lw + 1) :=
  (stG_le_ppZ (ppT_le n p) (KM_le_ZE n p) (L_le_ZE n p) (mbT_le_ZE n p) (nTB_le n p)
    (wOB_le n p) (nTB_le n p) (wIB_le n p)).trans (stG_poly (one_le_ZE n p) Lw)

theorem trmB_le (Lw : ℕ) :
    trmB (ppT n p) (Prm.d₀ n) Lw 26 ≤ 11000000000 * ZE n p ^ 4 * (Lw + 1) := by
  have h := ppT_le n p
  rw [trmB_eq]
  exact (trmBW_le_ppZ h (by have := d₀_le n; omega) (nWT_le h) (wdT_le h) (wdC_le h)
    (nCt_le h)).trans (trmBW_poly (one_le_ZE n p) Lw)

/-- **The wires of the equal-register construction are polynomial**: at most `10⁶ Z⁶`, `Z = 1300 (n + p + 1)`. -/
theorem widthE_le : widthE n p ≤ 1000000 * ZE n p ^ 6 := by
  have h := ppT_le n p
  have hZ := one_le_ZE n p
  have h1 := nRE_le n p
  have h2 := TPool_le n p
  have h3 := poolB_le n p
  have hJ := J_le_ZE n p
  have hK₁ := h.K₁
  have hKW := KW_le h
  have h4 : Prm.J n * poolB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) (nRE n p) ≤
      ZE n p * (400000 * ZE n p ^ 5) := Nat.mul_le_mul hJ h3
  have e : ZE n p * (400000 * ZE n p ^ 5) = 400000 * ZE n p ^ 6 := by ring
  have p1 : ZE n p ≤ ZE n p ^ 6 := by
    calc ZE n p = ZE n p ^ 1 := (pow_one _).symm
      _ ≤ ZE n p ^ 6 := Nat.pow_le_pow_right hZ (by norm_num)
  have p2 : ZE n p ^ 2 ≤ ZE n p ^ 6 := Nat.pow_le_pow_right hZ (by norm_num)
  have p3 : ZE n p ^ 3 ≤ ZE n p ^ 6 := Nat.pow_le_pow_right hZ (by norm_num)
  have p4 : ZE n p ^ 4 ≤ ZE n p ^ 6 := Nat.pow_le_pow_right hZ (by norm_num)
  have p0 : 1 ≤ ZE n p ^ 6 := Nat.one_le_pow _ _ hZ
  unfold widthE nPE
  omega

/-- **The elementary gates of the equal-register construction are polynomial**: at most `2·10¹⁰ Z⁶ (Lw + 1)`,
`Z = 1300 (n + p + 1)`, for rotation words of length at most `Lw`. -/
theorem gatesE_le (Lw : ℕ) : gatesE n p Lw ≤ 20000000000 * ZE n p ^ 6 * (Lw + 1) := by
  have h := ppT_le n p
  have hZ := one_le_ZE n p
  have h1 := trmB_le n p Lw
  have h2 := stGB_le n p Lw
  have hJ := J_le_ZE n p
  have hK₁ := h.K₁
  have hKW := KW_le h
  set Z := ZE n p with hZdef
  set W := Lw + 1 with hW
  have hW1 : 1 ≤ W := by omega
  have h3 : Prm.J n * stGB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) Lw (nRE n p) ≤
      Z * (250000000 * Z ^ 5 * W) := Nat.mul_le_mul hJ h2
  have hK : (ppT n p).K₁ + (ppT n p).KW ≤ 4 * Z := by omega
  have h4 : (26 * Prm.J n + 106) * (2 * (19 * (3 * ((ppT n p).K₁ + (ppT n p).KW) + 1) + 7 +
      ((ppT n p).K₁ + (ppT n p).KW))) ≤ (132 * Z) * (516 * Z) :=
    Nat.mul_le_mul (by omega) (by omega)
  have p4 : Z ^ 4 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ (by norm_num)
  have p2 : Z ^ 2 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ (by norm_num)
  have q4 : Z ^ 4 * W ≤ Z ^ 6 * W := Nat.mul_le_mul_right _ p4
  have q2 : Z ^ 2 ≤ Z ^ 6 * W := p2.trans (Nat.le_mul_of_pos_right _ (by omega))
  have e1 : Z * (250000000 * Z ^ 5 * W) = 250000000 * (Z ^ 6 * W) := by ring
  have e2 : (132 * Z) * (516 * Z) = 68112 * Z ^ 2 := by ring
  have e3 : 11000000000 * Z ^ 4 * W = 11000000000 * (Z ^ 4 * W) := by ring
  have e4 : 20000000000 * Z ^ 6 * W = 20000000000 * (Z ^ 6 * W) := by ring
  unfold gatesE gE
  rw [e4]
  rw [e3] at h1
  omega

/-- **Equal-register synthesis in elementary gates, with polynomial counts.** For every `n`, `p` and rotation
words within `η` of length at most `Lw`, one elementary circuit with `26 J + 106 ≤ 4680 n + 106`
Boolean queries, at most `10⁶ Z⁶` wires and `2·10¹⁰ Z⁶ (Lw + 1)` gates `H`, `T`, `T†`, `CNOT`,
`Z = 1300 (n + p + 1)`, whose block on the clean data codes is within `2^{-(p+1)}/8 + εE n p η` of
`U` with the oracle `F U'` (as `thm11_elementary`). -/
theorem thm11_elementary_poly {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr A : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (_ : Fintype A) (_ : DecidableEq A)
      (K : ℕ) (ops : List (EOp Unit 1 (CW Wr K A))) (cl : Fin (2 ^ n) → St (CW Wr K A))
      (F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → (Fin K → ZMod 2) × (St A × St Wr) → ZMod 2),
      Function.Injective cl ∧ EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧
      Fintype.card (CW Wr K A) ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 ∧
      EOps.gates ops ≤ 20000000000 * (1300 * (n + p + 1)) ^ 6 * (Lw + 1) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (∀ i j, ‖U' i j - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(Matrix.of fun u' u => EOps.eval (qWord (F U')) ops (cl u') (cl u)) -
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η := by
  obtain ⟨Wr, A, i1, i2, i3, i4, K, ops, cl, F, hcl, hlk, hJ, hw, hg, hb⟩ :=
    thm11_elementary n p hwd hwL
  exact ⟨Wr, A, i1, i2, i3, i4, K, ops, cl, F, hcl, hlk, hJ, hw.trans (widthE_le n p),
    hg.trans (gatesE_le n p Lw), hb⟩

/-! ### The rotation precision -/

theorem CηE_le : CηE n p + 1 ≤ 32768 * (ZE n p : ℝ) ^ 4 := by
  have h := ppT_le n p
  have hb : ((ppT n p).b : ℝ) ≤ ZE n p := by exact_mod_cast h.b
  have hbB : ((ppT n p).bB : ℝ) ≤ ZE n p := by exact_mod_cast h.bB
  have hL : (Prm.L n p : ℝ) ≤ ZE n p := by exact_mod_cast L_le_ZE n p
  have hKM : (Prm.KM n p : ℝ) ≤ ZE n p := by exact_mod_cast KM_le_ZE n p
  have hJ : (Prm.J n : ℝ) ≤ ZE n p := by exact_mod_cast J_le_ZE n p
  have hd : ((Prm.d₀ n - 1 : ℕ) : ℝ) ≤ 255 := by
    have := d₀_le n
    exact_mod_cast (by omega : Prm.d₀ n - 1 ≤ 255)
  have hZ : (1 : ℝ) ≤ ZE n p := by exact_mod_cast one_le_ZE n p
  set Z : ℝ := (ZE n p : ℝ) with hZdef
  have h0b : (0 : ℝ) ≤ (ppT n p).b := Nat.cast_nonneg _
  have h0bB : (0 : ℝ) ≤ (ppT n p).bB := Nat.cast_nonneg _
  have h0L : (0 : ℝ) ≤ Prm.L n p := Nat.cast_nonneg _
  have h0KM : (0 : ℝ) ≤ Prm.KM n p := Nat.cast_nonneg _
  have h0J : (0 : ℝ) ≤ Prm.J n := Nat.cast_nonneg _
  have hA : 6 * ((ppT n p).b : ℝ) + 2 * (ppT n p).bB + 2 * ((Prm.d₀ n - 1 : ℕ) : ℝ) + 2 ≤
      8 * Z + 512 := by linarith
  have hB1 : ((Prm.L n p : ℝ) + 1) * (Prm.KM n p : ℝ) ^ 2 ≤ (Z + 1) * Z ^ 2 := by gcongr
  have hB : 36 * ((Prm.L n p : ℝ) + 1) * (Prm.KM n p : ℝ) ^ 2 +
      12 * (6 * ((ppT n p).b : ℝ) + 2 * (ppT n p).bB) ≤ 36 * ((Z + 1) * Z ^ 2) + 96 * Z := by
    nlinarith
  have hB0 : (0 : ℝ) ≤ 36 * ((Prm.L n p : ℝ) + 1) * (Prm.KM n p : ℝ) ^ 2 +
      12 * (6 * ((ppT n p).b : ℝ) + 2 * (ppT n p).bB) := by positivity
  have hJB := mul_le_mul hJ hB hB0 (by linarith)
  have p1 : Z ≤ Z ^ 4 := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ 4 := pow_le_pow_right₀ hZ (by norm_num)
  have p2 : Z ^ 2 ≤ Z ^ 4 := pow_le_pow_right₀ hZ (by norm_num)
  have p3 : Z ^ 3 ≤ Z ^ 4 := pow_le_pow_right₀ hZ (by norm_num)
  have p0 : 1 ≤ Z ^ 4 := one_le_pow₀ hZ
  unfold CηE
  nlinarith

theorem ZE_le_pow : ZE n p ≤ 2 ^ (n + p + 11) := by
  have h : n + p + 1 ≤ 2 ^ (n + p) := Nat.lt_two_pow_self
  rw [pow_add, show (2 : ℕ) ^ 11 = 2048 from rfl]
  unfold ZE
  omega

/-- **The rotation precision `ηE` of the equal-register construction is at least `2^{-(4n + 5p + 64)}`.** -/
theorem inv_ηE_le : 1 / ηE n p ≤ 2 ^ (4 * n + 5 * p + 64) := by
  have h1 := CηE_le n p
  have h0 := CηE_nonneg n p
  have hZ : ((ZE n p : ℕ) : ℝ) ^ 4 ≤ (2 : ℝ) ^ (4 * (n + p + 11)) := by
    rw [pow_mul']
    gcongr
    exact_mod_cast ZE_le_pow n p
  have e : 1 / ηE n p = 16 * (CηE n p + 1) * 2 ^ (p + 1) := by
    unfold ηE
    rw [one_div_div, _root_.one_div_pow, div_div_eq_mul_div, div_one]
  rw [e]
  calc 16 * (CηE n p + 1) * 2 ^ (p + 1) ≤ 16 * (32768 * (2 : ℝ) ^ (4 * (n + p + 11))) *
        2 ^ (p + 1) := by gcongr; exact h1.trans (by gcongr)
    _ = 2 ^ (4 * n + 5 * p + 64) := by
        rw [show 4 * n + 5 * p + 64 = 19 + 4 * (n + p + 11) + (p + 1) by ring, pow_add, pow_add]
        ring

theorem logb_ηE_le : Real.logb 2 (1 / ηE n p) ≤ 4 * n + 5 * p + 64 := by
  have h := inv_ηE_le n p
  have hpos : 0 < 1 / ηE n p := by have := ηE_pos n p; positivity
  calc Real.logb 2 (1 / ηE n p) ≤ Real.logb 2 ((2 : ℝ) ^ (4 * n + 5 * p + 64)) :=
        Real.logb_le_logb_of_le (by norm_num) hpos h
    _ = 4 * n + 5 * p + 64 := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        push_cast; ring

theorem logb_ηE_nonneg : 0 ≤ Real.logb 2 (1 / ηE n p) := by
  refine Real.logb_nonneg (by norm_num) ?_
  rw [le_div_iff₀ (ηE_pos n p), one_mul]
  exact ηE_le_one n p

end Final

/-- **Equal-register synthesis in elementary gates, with the rotation synthesis** (`RzSynth`, the cited result):
there are constants `c ≥ 0` and `e` such that for every `n` and `p` there are rotation words of
length at most `ℓ = ⌈c (4n + 5p + 65)^e⌉` and one elementary circuit with `26 J + 106 ≤ 4680 n + 106`
Boolean queries, at most `10⁶ Z⁶` wires and at most `2·10¹⁰ Z⁶ (ℓ + 1)` gates `H`, `T`, `T†`,
`CNOT`, `Z = 1300 (n + p + 1)`, whose block on the clean data codes is within `2^{-(p+1)}/4` of `U`
with the oracle `F U'`, for every unitary `U` on `n` qubits and every `U'` with entries within
`2^{-800(n+p+1)}` of those of `U`. -/
theorem thm11_elementary_rz (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr A : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (_ : Fintype A) (_ : DecidableEq A)
      (K : ℕ) (ops : List (EOp Unit 1 (CW Wr K A))) (cl : Fin (2 ^ n) → St (CW Wr K A))
      (F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → (Fin K → ZMod 2) × (St A × St Wr) → ZMod 2),
      Function.Injective cl ∧ EOps.looks ops ≤ 4680 * n + 106 ∧
      Fintype.card (CW Wr K A) ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 ∧
      EOps.gates ops ≤ 20000000000 * (1300 * (n + p + 1)) ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (∀ i j, ‖U' i j - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(Matrix.of fun u' u => EOps.eval (qWord (F U')) ops (cl u') (cl u)) -
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ (p + 1) / 4 := by
  obtain ⟨c, k, hw⟩ := hRz.words
  refine ⟨max c 0, k, le_max_right _ _, fun n p => ?_⟩
  obtain ⟨wd, hok, hlen⟩ := hw (ηE n p) (ηE_pos n p) (ηE_le_one n p)
  have hlen' : ∀ β, (wd β).length ≤ ⌈max c 0 * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ := by
    intro β
    refine (hlen β).trans (Nat.ceil_mono ?_)
    have h0 := logb_ηE_nonneg n p
    have h1 : Real.logb 2 (1 / ηE n p) + 1 ≤ ((4 * n + 5 * p + 65 : ℕ) : ℝ) := by
      have := logb_ηE_le n p
      push_cast
      linarith
    calc c * (Real.logb 2 (1 / ηE n p) + 1) ^ k
        ≤ max c 0 * (Real.logb 2 (1 / ηE n p) + 1) ^ k :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max c 0 * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k := by
          gcongr
  obtain ⟨Wr, A, i1, i2, i3, i4, K, ops, cl, F, hcl, hlk, hJ, hwi, hg, hb⟩ :=
    thm11_elementary_poly n p hok hlen'
  refine ⟨wd, hlen', Wr, A, i1, i2, i3, i4, K, ops, cl, F, hcl, by omega, hwi, hg,
    fun U U' hU' => ?_⟩
  have := hb U U' hU'
  have h2 := εE_ηE n p
  linarith

end Elem

end LinearQuerySynthesis
