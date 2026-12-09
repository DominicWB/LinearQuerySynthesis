/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Words

/-!
# Every word of the program of two stages is in range

With `Q = (d+1)²(L+1)(P+1)·2^{e_V + 3b_ph + b_S + 2K + 16} < 2^{W-1}`, every subexpression value
of the program lies in the range of `W`-bit two's complement (`prog_allIn`): the selectors by
`Par.allIn_exprAt`, the feedback blocks by static bounds from the word magnitudes of
`FbC.FPar.Setting`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace FbC

open SLC SLC.WExp Exec SelC Matrix
open SelC.Par (cmulE)

/-- The static bound of the variables: the absolute values. -/
def nb (G : ℕ → ℤ) : ℕ → ℕ := fun u => (G u).natAbs

theorem natAbs_le_of_lt_pow {x : ℤ} {K : ℕ} (h0 : 0 ≤ x) (h1 : x < 2 ^ K) : x.natAbs ≤ 2 ^ K := by
  have : x < ((2 ^ K : ℕ) : ℤ) := by push_cast; exact h1
  omega

theorem MO_cmulE {B : ℕ → ℕ} {W q a0 a1 b0 b1 A Bv : ℕ} (ha0 : B a0 ≤ A) (ha1 : B a1 ≤ A)
    (hb0 : B b0 ≤ Bv) (hb1 : B b1 ≤ Bv) (hA : A < 2 ^ (W - 1)) (hB : Bv < 2 ^ (W - 1))
    (h : A * Bv + A * Bv < 2 ^ (W - 1)) :
    MO B W (cmulE q (var a0) (var a1) (var b0) (var b1)) (A * Bv + A * Bv) := by
  have h1 : A * Bv < 2 ^ (W - 1) := by omega
  unfold cmulE
  split_ifs
  · exact MO.sub' (MO.mul' (MO.var' ha0 hA) (MO.var' hb0 hB) h1)
      (MO.mul' (MO.var' ha1 hA) (MO.var' hb1 hB) h1) h
  · exact MO.add' (MO.mul' (MO.var' ha0 hA) (MO.var' hb1 hB) h1)
      (MO.mul' (MO.var' ha1 hA) (MO.var' hb0 hB) h1) h

namespace FPar

variable (F : FPar)

/-- The factor and the exponent of the word bound. -/
def QF : ℕ := (F.d + 1) ^ 2 * ((F.L + 1) * (F.Pm + 1))

def QE : ℕ := F.eV + 3 * F.bph + F.bS + 2 * F.K + 16

/-- **The word bound** `Q = (d+1)²(L+1)(P+1)·2^{e_V + 3b_ph + b_S + 2K + 16}`. -/
def QB : ℕ := F.QF * 2 ^ F.QE

theorem QF_pos : 1 ≤ F.QF := by
  unfold QF
  have h1 : 1 ≤ (F.d + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ (F.L + 1) * (F.Pm + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  exact Nat.one_le_iff_ne_zero.2 (by positivity)

theorem mpw_QB {c a : ℕ} (hc : c ≤ F.QF) (ha : a ≤ F.QE) : c * 2 ^ a ≤ F.QB :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right (by norm_num) ha)

theorem pw_QB {a : ℕ} (ha : a ≤ F.QE) : 2 ^ a ≤ F.QB := by
  have := F.mpw_QB F.QF_pos ha; omega

theorem pw2_QB {a b : ℕ} (h : a + b ≤ F.QE) : 2 ^ a * 2 ^ b ≤ F.QB := by
  rw [← pow_add]; exact F.pw_QB h

theorem pw2d_QB {a b : ℕ} (h : a + b + 1 ≤ F.QE) : 2 ^ a * 2 ^ b + 2 ^ a * 2 ^ b ≤ F.QB := by
  rw [← pow_add, ← two_mul, ← pow_succ']; exact F.pw_QB h

theorem pwd_QB {a : ℕ} (h : a + 1 ≤ F.QE) : 2 ^ a + 2 ^ a ≤ F.QB := by
  rw [← two_mul, ← pow_succ']; exact F.pw_QB h

theorem d_le_QF : (F.d + 1) ^ 2 ≤ F.QF := by
  unfold QF
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem Pm_le_QF : F.Pm ≤ F.QF := by
  have h2 : (F.L + 1) * (F.Pm + 1) ≤ F.QF := by
    unfold QF; exact Nat.le_mul_of_pos_left _ (by positivity)
  nlinarith

/-- The tail of the block of row `j`: step `m`, field `f`. -/
theorem phE_tail (j m f : ℕ) (hf6 : f < 6) : F.phE j (4 + F.K + 6 * m + f) =
    (let bit := var (F.bitI j (F.K - 1 - m))
    if f = 0 then add (cst F.one) (mul bit (cst (F.wre - F.one)))
    else if f = 1 then mul bit (cst F.wim)
    else if f = 2 then sub (mul (var (F.vpI j m 0)) (var (F.vpI j m 0)))
      (mul (var (F.vpI j m 1)) (var (F.vpI j m 1)))
    else if f = 3 then mul (cst 2) (mul (var (F.vpI j m 0)) (var (F.vpI j m 1)))
    else if f = 4 then sar (sub (mul (var (F.stI j m 2)) (var (F.stI j m 0)))
      (mul (var (F.stI j m 3)) (var (F.stI j m 1)))) (2 * F.bph)
    else sar (add (mul (var (F.stI j m 2)) (var (F.stI j m 1)))
      (mul (var (F.stI j m 3)) (var (F.stI j m 0)))) (2 * F.bph)) := by
  have d1 : (4 + F.K + 6 * m + f - (4 + F.K)) / 6 = m := by omega
  have d2 : (4 + F.K + 6 * m + f - (4 + F.K)) % 6 = f := by omega
  rw [phE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [d1, d2]

theorem LP_le_QF : 1 + F.L * F.Pm ≤ F.QF := by
  have h1 : 1 + F.L * F.Pm ≤ (F.L + 1) * (F.Pm + 1) := by nlinarith
  have h2 : (F.L + 1) * (F.Pm + 1) ≤ F.QF := by
    unfold QF; exact Nat.le_mul_of_pos_left _ (by positivity)
  omega

namespace TSetting

variable {F} {G : ℕ → ℤ} {V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC}
  {z : Grid (2 ^ F.K) F.L} {dflt : Fin F.k ⊕ Fin F.s}
  {U : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) ℂ} {e : ℝ} {t : ℕ}

/-! ### The feedback blocks -/

theorem in1_MO (S : F.TSetting G V z dflt U e t) (hQ : F.QB < 2 ^ (F.W - 1)) {u : ℕ}
    (hu : u < F.P1.nIn) : ∃ N, MO (nb G) F.W (F.in1E u) N := by
  have hlt : ∀ {N : ℕ}, N ≤ F.QB → N < 2 ^ (F.W - 1) := fun h => lt_of_le_of_lt h hQ
  have hs : 0 < F.s := S.s1
  have hu' : u < 2 * (F.d * F.s) := hu
  obtain ⟨d1, d2, -⟩ := dec2 (m := F.d) (n := F.s) (by
    have : 2 * (F.d * F.s) = 2 * (F.d * F.s) := rfl; omega) hs
  have hi : u / (2 * F.s) < F.d := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
  have hj : F.k + u / 2 % F.s < F.d := by unfold d; have := Nat.mod_lt (u / 2) hs; omega
  have hv := S.vI_bd hi hj (q := u % 2) (Nat.mod_lt _ (by norm_num))
  have h16 : (16 : ℤ).natAbs ≤ 16 := le_rfl
  have hp : 16 * 2 ^ (F.eV + 1) ≤ F.QB := by
    have := F.pw_QB (a := F.eV + 5) (by unfold QE; omega)
    rw [show F.eV + 5 = (F.eV + 1) + 4 by ring, pow_add] at this; omega
  exact ⟨_, MO.mul' (MO.cst' h16 (hlt (by have := F.pw_QB (a := 4) (by unfold QE; omega); simpa using this)))
    (MO.var' hv (hlt (by have := F.pw_QB (a := F.eV + 1) (by unfold QE; omega); omega))) (hlt hp)⟩

theorem eq_MO (S : F.TSetting G V z dflt U e t) (hQ : F.QB < 2 ^ (F.W - 1)) {r p : ℕ}
    (hr : r < F.d) (hp : p < F.d) : ∃ N, MO (nb G) F.W (F.eqE r p) N := by
  have hlt : ∀ {N : ℕ}, N ≤ F.QB → N < 2 ^ (F.W - 1) := fun h => lt_of_le_of_lt h hQ
  obtain ⟨h0, h1⟩ := S.dest_bd hr
  have hdb : nb G (F.dest r) ≤ F.d := by unfold nb; omega
  have hpb : ((p : ℤ)).natAbs ≤ F.d := by simp; omega
  have hD : F.d ≤ F.QB := by
    have := F.mpw_QB (c := (F.d + 1) ^ 2) (a := 0) F.d_le_QF (by unfold QE; omega)
    have : F.d ≤ (F.d + 1) ^ 2 := by nlinarith
    simp at *; omega
  have h4 : (1 + (F.d + F.d)) * (1 + (F.d + F.d)) ≤ F.QB := by
    have := F.mpw_QB (c := (F.d + 1) ^ 2) (a := 2) F.d_le_QF (by unfold QE; omega)
    nlinarith
  have h3 : 1 + (F.d + F.d) ≤ F.QB := by nlinarith
  have h2 : F.d + F.d ≤ F.QB := by omega
  have h1' : (1 : ℤ).natAbs ≤ 1 := le_rfl
  have g1 : MO (nb G) F.W (geZ F.W (sub (var (F.dest r)) (cst p))) (1 + (F.d + F.d)) :=
    MO.add' (MO.cst' h1' (hlt (by omega)))
      (MO.sar' (MO.sub' (MO.var' hdb (hlt hD)) (MO.cst' hpb (hlt hD)) (hlt h2)) _) (hlt h3)
  have g2 : MO (nb G) F.W (geZ F.W (sub (cst p) (var (F.dest r)))) (1 + (F.d + F.d)) :=
    MO.add' (MO.cst' h1' (hlt (by omega)))
      (MO.sar' (MO.sub' (MO.cst' hpb (hlt hD)) (MO.var' hdb (hlt hD)) (hlt h2)) _) (hlt h3)
  exact ⟨_, MO.mul' g1 g2 (hlt h4)⟩

theorem w_MO (S : F.TSetting G V z dflt U e t) (hQ : F.QB < 2 ^ (F.W - 1)) {p c q : ℕ}
    (hp : p < F.d) (hc : c < F.d) (hq : q < 2) : ∃ N, MO (nb G) F.W (F.wE p c q) N := by
  have hlt : ∀ {N : ℕ}, N ≤ F.QB → N < 2 ^ (F.W - 1) := fun h => lt_of_le_of_lt h hQ
  have hV : 2 ^ (F.eV + 1) ≤ F.QB := F.pw_QB (by unfold QE; omega)
  have hS : F.d * (1 * 2 ^ (F.eV + 1)) ≤ F.QB := by
    have := F.mpw_QB (c := (F.d + 1) ^ 2) (a := F.eV + 1) F.d_le_QF (by unfold QE; omega)
    have : F.d ≤ (F.d + 1) ^ 2 := by nlinarith
    rw [one_mul]; nlinarith
  exact ⟨_, MO.sumE_range (fun r hr => MO.mul' (MO.var' (S.eqI_bd hr hp) (hlt (by
    have := F.QF_pos; have := F.pw_QB (a := 0) (by unfold QE; omega); simp at this; omega)))
    (MO.var' (S.vI_bd hr hc hq) (hlt hV)) (hlt (by rw [one_mul]; exact hV))) (hlt hS)⟩

theorem x_MO (S : F.TSetting G V z dflt U e t) (hQ : F.QB < 2 ^ (F.W - 1)) {i l q : ℕ}
    (hi : i < F.s) (hl : l < F.s) : ∃ N, MO (nb G) F.W (F.xE i l q) N := by
  have hlt : ∀ {N : ℕ}, N ≤ F.QB → N < 2 ^ (F.W - 1) := fun h => lt_of_le_of_lt h hQ
  have hkd : ∀ a < F.s, F.k + a < F.d := fun a ha => by unfold d; omega
  exact ⟨_, MO_cmulE (S.wI_bd (hkd i hi) (hkd l hl) (by norm_num))
    (S.wI_bd (hkd i hi) (hkd l hl) (by norm_num)) (S.vp_bd hl le_rfl (by norm_num))
    (S.vp_bd hl le_rfl (by norm_num)) (hlt (F.pw_QB (by unfold QE; omega)))
    (hlt (F.pw_QB (by unfold QE; omega))) (hlt (F.pw2d_QB (by unfold QE; omega)))⟩

theorem bz_MO (S : F.TSetting G V z dflt U e t) (hQ : F.QB < 2 ^ (F.W - 1)) {i l q : ℕ}
    (hi : i < F.k) (hl : l < F.s) : ∃ N, MO (nb G) F.W (F.bzE i l q) N := by
  have hlt : ∀ {N : ℕ}, N ≤ F.QB → N < 2 ^ (F.W - 1) := fun h => lt_of_le_of_lt h hQ
  have hid : i < F.d := by unfold d; omega
  have hld : F.k + l < F.d := by unfold d; omega
  exact ⟨_, MO_cmulE (S.wI_bd hid hld (by norm_num)) (S.wI_bd hid hld (by norm_num))
    (S.vp_bd hl le_rfl (by norm_num)) (S.vp_bd hl le_rfl (by norm_num))
    (hlt (F.pw_QB (by unfold QE; omega))) (hlt (F.pw_QB (by unfold QE; omega)))
    (hlt (F.pw2d_QB (by unfold QE; omega)))⟩

/-- The static bound of one rounded update. -/
theorem upd_MO (hQ : F.QB < 2 ^ (F.W - 1)) {q w c : ℕ} {a b : ℕ → ℕ → ℕ}
    (hw : nb G w ≤ 2 ^ (F.eV + 1)) (ha : ∀ l < F.s, ∀ q' < 2, nb G (a l q') ≤ 2 ^ (F.eV + F.bph + 3))
    (hb : ∀ l < F.s, ∀ q' < 2, nb G (b l q') ≤ 2 ^ (F.bS + 3)) :
    ∃ N, MO (nb G) F.W (sar (add (mul (cst F.cScale) (var w))
      (sumE ((List.range F.s).map fun l =>
        cmulE q (var (a l 0)) (var (a l 1)) (var (b l 0)) (var (b l 1))))) c) N := by
  have hlt : ∀ {N : ℕ}, N ≤ F.QB → N < 2 ^ (F.W - 1) := fun h => lt_of_le_of_lt h hQ
  have hcS : F.cScale.natAbs ≤ 2 ^ (F.bph + F.bS) := by
    unfold cScale; rw [Int.natAbs_pow]; rfl
  have hsd : F.s + 1 ≤ (F.d + 1) ^ 2 :=
    calc F.s + 1 ≤ F.d + 1 := by unfold d; omega
      _ ≤ (F.d + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hX : 2 ^ (F.eV + F.bph + 3) * 2 ^ (F.bS + 3) + 2 ^ (F.eV + F.bph + 3) * 2 ^ (F.bS + 3) =
      2 ^ (F.eV + F.bph + F.bS + 7) := by
    rw [← pow_add, ← two_mul, ← pow_succ']; congr 1; ring
  have hC : 2 ^ (F.bph + F.bS) * 2 ^ (F.eV + 1) ≤ 2 ^ (F.eV + F.bph + F.bS + 7) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have htot : 2 ^ (F.bph + F.bS) * 2 ^ (F.eV + 1) +
      F.s * (2 ^ (F.eV + F.bph + 3) * 2 ^ (F.bS + 3) + 2 ^ (F.eV + F.bph + 3) * 2 ^ (F.bS + 3)) ≤
      F.QB := by
    rw [hX]
    have := F.mpw_QB (c := F.s + 1) (a := F.eV + F.bph + F.bS + 7) (hsd.trans F.d_le_QF)
      (by unfold QE; omega)
    nlinarith
  have hsum : F.s * (2 ^ (F.eV + F.bph + 3) * 2 ^ (F.bS + 3) +
      2 ^ (F.eV + F.bph + 3) * 2 ^ (F.bS + 3)) ≤ F.QB := by omega
  have hprod : 2 ^ (F.bph + F.bS) * 2 ^ (F.eV + 1) ≤ F.QB := by omega
  exact ⟨_, MO.sar' (MO.add'
    (MO.mul' (MO.cst' hcS (hlt (F.pw_QB (by unfold QE; omega))))
      (MO.var' hw (hlt (F.pw_QB (by unfold QE; omega)))) (hlt hprod))
    (MO.sumE_range (fun l hl => MO_cmulE (ha l hl 0 (by norm_num)) (ha l hl 1 (by norm_num))
      (hb l hl 0 (by norm_num)) (hb l hl 1 (by norm_num)) (hlt (F.pw_QB (by unfold QE; omega)))
      (hlt (F.pw_QB (by unfold QE; omega))) (hlt (by rw [hX]; exact F.pw_QB (by unfold QE; omega))))
      (hlt hsum)) (hlt htot)) _⟩

theorem hAt_MO (S : F.TSetting G V z dflt U e t) (hQ : F.QB < 2 ^ (F.W - 1)) {u : ℕ}
    (hu : u < (F.nI + 1) * F.hsz) : ∃ N, MO (nb G) F.W (F.hAt u) N := by
  have hlt : ∀ {N : ℕ}, N ≤ F.QB → N < 2 ^ (F.W - 1) := fun h => lt_of_le_of_lt h hQ
  unfold hAt
  split_ifs with h
  · exact ⟨0, MO.cst' (by simp) (hlt (Nat.zero_le _))⟩
  · have hk : 0 < F.k := S.hk
    have hpos : 0 < F.hsz := by
      unfold hsz; have := S.s1; exact Nat.mul_pos (by norm_num) (Nat.mul_pos (by omega) hk)
    have hm : u / F.hsz - 1 + 1 ≤ F.nI := by
      have : u / F.hsz < F.nI + 1 := by rw [Nat.div_lt_iff_lt_mul hpos]; exact hu
      have : 1 ≤ u / F.hsz := (Nat.one_le_div_iff hpos).2 (by omega)
      omega
    obtain ⟨d1, d2, d3⟩ := dec2 (u := u % F.hsz) (m := F.s) (n := F.k)
      (by have := Nat.mod_lt u hpos; unfold hsz at this ⊢; exact this) hk
    exact upd_MO hQ (S.wI_bd (by unfold d; omega) (by unfold d; omega) d3)
      (fun l hl q' hq' => S.xI_bd d1 hl hq') (fun l hl q' hq' => S.hI_bd (by omega) hl d2 hq')

theorem f_MO (S : F.TSetting G V z dflt U e t) (hQ : F.QB < 2 ^ (F.W - 1)) {i j q : ℕ}
    (hi : i < F.k) (hj : j < F.k) (hq : q < 2) : ∃ N, MO (nb G) F.W (F.fE i j q) N := by
  unfold fE
  exact upd_MO hQ (S.wI_bd (by unfold d; omega) (by unfold d; omega) hq)
    (fun l hl q' hq' => S.bzI_bd hi hl hq') (fun l hl q' hq' => S.hI_bd le_rfl hl hj hq')

theorem phE_MO (S : F.TSetting G V z dflt U e t) (hQ : F.QB < 2 ^ (F.W - 1)) {j ℓ : ℕ}
    (hj : j < F.s) (hℓ : ℓ < F.Phs) : ∃ N, MO (nb G) F.W (F.phE j ℓ) N := by
  have hlt : ∀ {N : ℕ}, N ≤ F.QB → N < 2 ^ (F.W - 1) := fun h => lt_of_le_of_lt h hQ
  have hK : 2 ^ F.K ≤ F.QB := F.pw_QB (by unfold QE; omega)
  have h1K : 1 ≤ 2 ^ F.K := Nat.one_le_two_pow
  by_cases h0 : ℓ = 0
  · subst h0
    rw [phE, ite_eq_left rfl]
    have hz0 : nb G F.zI0 ≤ 2 ^ F.K := natAbs_le_of_lt_pow S.zI0_bd.1 S.zI0_bd.2
    have hzl : ∀ l < F.L, nb G (F.zIl l) ≤ 2 ^ F.K := fun l hl =>
      natAbs_le_of_lt_pow (S.zIl_bd hl).1 (S.zIl_bd hl).2
    have hc : ∀ l, ((F.coef j l : ℕ) : ℤ).natAbs ≤ F.Pm := fun l => by
      rw [Int.natAbs_natCast]; unfold coef; exact (Nat.mod_lt _ S.hPm).le
    have hA : F.Pm * 2 ^ F.K ≤ F.QB := F.mpw_QB F.Pm_le_QF (by unfold QE; omega)
    have hP : F.Pm ≤ F.QB := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hA
    have hB : 2 ^ F.K + F.L * (F.Pm * 2 ^ F.K) ≤ F.QB := by
      have := F.mpw_QB (c := 1 + F.L * F.Pm) (a := F.K) F.LP_le_QF (by unfold QE; omega)
      nlinarith
    have hB' : F.L * (F.Pm * 2 ^ F.K) ≤ F.QB := by omega
    exact ⟨_, MO.add' (MO.var' hz0 (hlt hK)) (MO.sumE_range (fun l hl =>
      MO.mul' (MO.cst' (hc l) (hlt hP)) (MO.var' (hzl l hl) (hlt hK)) (hlt hA)) (hlt hB'))
      (hlt hB)⟩
  by_cases h1 : ℓ = 1
  · subst h1
    rw [phE, ite_eq_right (by omega), ite_eq_left rfl]
    have hsI : nb G (F.sI j) ≤ (1 + F.L * F.Pm) * 2 ^ F.K := S.sI_bd hj
    have hc2 : ((2 : ℤ) ^ F.K).natAbs ≤ 2 ^ F.K := by rw [Int.natAbs_pow]; rfl
    have hT : (1 + F.L * F.Pm) * 2 ^ (2 * F.K + 1) ≤ F.QB :=
      F.mpw_QB F.LP_le_QF (by unfold QE; omega)
    have e2 : 2 ^ (2 * F.K + 1) = 2 ^ F.K * 2 ^ F.K * 2 := by
      rw [pow_succ, show 2 * F.K = F.K + F.K by ring, pow_add]
    rw [e2] at hT
    set c := 1 + F.L * F.Pm
    set P := 2 ^ F.K
    have hcP : c * P + P * (c * P) ≤ F.QB := by nlinarith
    have hA : c * P ≤ F.QB := by nlinarith
    have hB : P * (c * P) ≤ F.QB := by nlinarith
    exact ⟨_, MO.sub' (MO.var' hsI (hlt hA)) (MO.mul' (MO.cst' hc2 (hlt hK))
      (MO.sar' (MO.var' hsI (hlt hA)) _) (hlt hB)) (hlt hcP)⟩
  by_cases h2 : ℓ < 2 + F.K
  · rw [phE, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
    have hcI : nb G (F.cI j) ≤ 2 ^ F.K := natAbs_le_of_lt_pow (S.cI_bd hj).1 (S.cI_bd hj).2
    have h3K : 2 ^ F.K + 2 * 2 ^ F.K ≤ F.QB := by
      have := F.pw_QB (a := F.K + 2) (by unfold QE; omega)
      rw [pow_add] at this; omega
    have h2' : (2 : ℤ).natAbs ≤ 2 := le_rfl
    exact ⟨_, MO.sub' (MO.sar' (MO.var' hcI (hlt hK)) _) (MO.mul' (MO.cst' h2' (hlt (by omega)))
      (MO.sar' (MO.var' hcI (hlt hK)) _) (hlt (by omega))) (hlt h3K)⟩
  by_cases h3 : ℓ = 2 + F.K
  · rw [phE, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
    have : F.one.natAbs ≤ 2 ^ F.bph := by unfold one; rw [Int.natAbs_pow]; rfl
    exact ⟨_, MO.cst' this (hlt (F.pw_QB (by unfold QE; omega)))⟩
  by_cases h4 : ℓ = 3 + F.K
  · rw [phE, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
    exact ⟨0, MO.cst' (by simp) (hlt (Nat.zero_le _))⟩
  -- the steps
  obtain ⟨m, f, hf6, rfl, hm⟩ : ∃ m f, f < 6 ∧ ℓ = 4 + F.K + 6 * m + f ∧ m < F.K :=
    ⟨(ℓ - (4 + F.K)) / 6, (ℓ - (4 + F.K)) % 6, Nat.mod_lt _ (by norm_num), by omega,
      by unfold Phs at hℓ; omega⟩
  rw [F.phE_tail j m f hf6]
  have hb : nb G (F.bitI j (F.K - 1 - m)) ≤ 1 := S.bit_bd hj (by omega)
  have hv : ∀ q < 2, nb G (F.vpI j m q) ≤ 2 ^ (F.bph + 1) := fun q hq => S.vp_bd hj hm.le hq
  obtain ⟨s0, s1, s2, s3⟩ := S.st_bd hj hm
  have hone : F.one.natAbs ≤ 2 ^ F.bph := by unfold one; rw [Int.natAbs_pow]; rfl
  have hwo : (F.wre - F.one).natAbs ≤ 2 ^ (F.bph + 2) := by
    have := Int.natAbs_sub_le F.wre F.one
    have := S.wre_bd
    have e1 : 2 ^ (F.bph + 2) = 2 ^ (F.bph + 1) + 2 ^ (F.bph + 1) := by
      rw [← two_mul, ← pow_succ']
    have e2 : 2 ^ (F.bph + 1) = 2 ^ F.bph + 2 ^ F.bph := by rw [← two_mul, ← pow_succ']
    omega
  have P1 : 2 ^ F.bph ≤ F.QB := F.pw_QB (by unfold QE; omega)
  have P2 : 2 ^ (F.bph + 1) ≤ F.QB := F.pw_QB (by unfold QE; omega)
  have P3 : 2 ^ (F.bph + 2) ≤ F.QB := F.pw_QB (by unfold QE; omega)
  have P4 : 2 ^ (2 * F.bph + 3) ≤ F.QB := F.pw_QB (by unfold QE; omega)
  have P5 : 2 ^ (2 * F.bph + 3) * 2 ^ (F.bph + 2) ≤ F.QB := F.pw2_QB (by unfold QE; omega)
  have P6 : 2 ^ (2 * F.bph + 3) * 2 ^ (F.bph + 2) + 2 ^ (2 * F.bph + 3) * 2 ^ (F.bph + 2) ≤ F.QB :=
    F.pw2d_QB (by unfold QE; omega)
  have P7 : 2 ^ (F.bph + 1) * 2 ^ (F.bph + 1) ≤ F.QB := F.pw2_QB (by unfold QE; omega)
  have P8 : 2 ^ (F.bph + 1) * 2 ^ (F.bph + 1) + 2 ^ (F.bph + 1) * 2 ^ (F.bph + 1) ≤ F.QB :=
    F.pw2d_QB (by unfold QE; omega)
  have P9 : 2 ^ F.bph + 1 * 2 ^ (F.bph + 2) ≤ F.QB := by
    have := F.pw_QB (a := F.bph + 3) (by unfold QE; omega)
    have e1 : 2 ^ (F.bph + 3) = 2 ^ F.bph * 8 := by rw [pow_add]; rfl
    have e2 : 2 ^ (F.bph + 2) = 2 ^ F.bph * 4 := by rw [pow_add]; rfl
    omega
  have h22 : (2 : ℤ).natAbs ≤ 2 := le_rfl
  have P10 : 2 * (2 ^ (F.bph + 1) * 2 ^ (F.bph + 1)) ≤ F.QB := by omega
  have P11 : 2 ≤ F.QB := le_trans (by have := Nat.one_le_two_pow (n := F.bph); omega) P2
  interval_cases f <;> simp only [ite_true, ite_false, show (1 : ℕ) ≠ 0 by norm_num,
    show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 0 by norm_num,
    show (3 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 2 by norm_num, show (4 : ℕ) ≠ 0 by norm_num,
    show (4 : ℕ) ≠ 1 by norm_num, show (4 : ℕ) ≠ 2 by norm_num, show (4 : ℕ) ≠ 3 by norm_num,
    show (5 : ℕ) ≠ 0 by norm_num, show (5 : ℕ) ≠ 1 by norm_num, show (5 : ℕ) ≠ 2 by norm_num,
    show (5 : ℕ) ≠ 3 by norm_num, show (5 : ℕ) ≠ 4 by norm_num]
  · exact ⟨_, MO.add' (MO.cst' hone (hlt P1)) (MO.mul' (MO.var' hb (hlt (le_trans
      (Nat.one_le_two_pow) P1))) (MO.cst' hwo (hlt P3)) (hlt (by omega))) (hlt P9)⟩
  · exact ⟨_, MO.mul' (MO.var' hb (hlt (le_trans (Nat.one_le_two_pow) P1)))
      (MO.cst' S.wim_bd (hlt P2)) (hlt (by omega))⟩
  · exact ⟨_, MO.sub' (MO.mul' (MO.var' (hv 0 (by norm_num)) (hlt P2))
      (MO.var' (hv 0 (by norm_num)) (hlt P2)) (hlt P7))
      (MO.mul' (MO.var' (hv 1 (by norm_num)) (hlt P2)) (MO.var' (hv 1 (by norm_num)) (hlt P2))
        (hlt P7)) (hlt P8)⟩
  · exact ⟨_, MO.mul' (MO.cst' h22 (hlt P11)) (MO.mul' (MO.var' (hv 0 (by norm_num)) (hlt P2))
      (MO.var' (hv 1 (by norm_num)) (hlt P2)) (hlt P7)) (hlt P10)⟩
  · exact ⟨_, MO.sar' (MO.sub' (MO.mul' (MO.var' s2 (hlt P4)) (MO.var' s0 (hlt P3)) (hlt P5))
      (MO.mul' (MO.var' s3 (hlt P4)) (MO.var' (s1.trans le_rfl) (hlt P3)) (hlt P5)) (hlt P6)) _⟩
  · exact ⟨_, MO.sar' (MO.add' (MO.mul' (MO.var' s2 (hlt P4)) (MO.var' s1 (hlt P3)) (hlt P5))
      (MO.mul' (MO.var' s3 (hlt P4)) (MO.var' s0 (hlt P3)) (hlt P5)) (hlt P6)) _⟩

end TSetting

namespace Setting

variable {F} {G : ℕ → ℤ} {V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC}
  {z : Grid (2 ^ F.K) F.L} {dflt : Fin F.k ⊕ Fin F.s}
  {U : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) ℂ} {e : ℝ} {t : ℕ}

theorem in2_MO (S : F.Setting G V z dflt U e t) (hQ : F.QB < 2 ^ (F.W - 1)) {u : ℕ}
    (hu : u < F.P2.nIn) : ∃ N, MO (nb G) F.W (F.in2E u) N := by
  have hlt : ∀ {N : ℕ}, N ≤ F.QB → N < 2 ^ (F.W - 1) := fun h => lt_of_le_of_lt h hQ
  have hs : 0 < F.s2 := S.s21
  have hu' : u < 2 * (F.k * F.s2) := hu
  have hi : u / (2 * F.s2) < F.k := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
  have hj : F.k2 + u / 2 % F.s2 < F.k := by unfold k; have := Nat.mod_lt (u / 2) hs; omega
  have hv := S.fI_bd hi hj (q := u % 2) (Nat.mod_lt _ (by norm_num))
  have h16 : (16 : ℤ).natAbs ≤ 16 := le_rfl
  have hp : 16 * 2 ^ (F.bS + 1) ≤ F.QB := by
    have := F.pw_QB (a := F.bS + 5) (by unfold QE; omega)
    rw [show F.bS + 5 = (F.bS + 1) + 4 by ring, pow_add] at this; omega
  exact ⟨_, MO.mul' (MO.cst' h16 (hlt (by have := F.pw_QB (a := 4) (by unfold QE; omega); simpa using this)))
    (MO.var' hv (hlt (by have := F.pw_QB (a := F.bS + 1) (by unfold QE; omega); omega))) (hlt hp)⟩

end Setting


end FPar

end FbC

end LinearQuerySynthesis
