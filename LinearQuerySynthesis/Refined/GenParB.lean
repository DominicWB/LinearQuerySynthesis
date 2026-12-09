/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenParA

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the tables over `𝔽_{2^m}`

* `coefC`: the coefficient `a_{jt}` of the exponent of the frequency of label `j`
  (`PhaseC.codeCoef (PrmB.Kf n s) j t`), from the bits of the power `α_j^{2u+1}` of the label;
  `coefC_val`, `coefC_cost_le`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenS

namespace FieldC

open Exec Gen GF2

theorem log2_eq_size_sub_one (x : ℕ) : Nat.log 2 x = x.size - 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have hs : 0 < x.size := Nat.size_pos.2 hx
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · by_contra hc
      have := Nat.size_le.2 (show x < 2 ^ (x.size - 1) by omega)
      omega
    · rw [Nat.sub_add_cancel hs]; exact Nat.lt_size_self x

/-- **The code coefficient** `a_{jt}` (`fs = f.size`, `pw = 2^{f.size - 1}`, `es = e_*`). -/
def coefC (f fs pw L m es j t : ℕ) : Cnt ℕ := do
  let z ← eqN t 0
  if z then pure 1 else do
    let t1 ← subN t 1
    let u ← divN t1 m
    let h ← modN t1 m
    let j1 ← addN j 1
    let x ← modN j1 pw
    let u2 ← mulN 2 u
    let k ← addN u2 1
    let ks ← sizeC k
    let y ← gpowL f fs pw ks x k
    let ph ← pw2C h
    let q ← divN y ph
    let b ← modN q 2
    let u1 ← addN u 1
    let lq ← divN L u1
    let ls ← sizeC lq
    let lg ← subN ls 1
    let e ← addN 1 lg
    let d ← subN es e
    let pd ← pw2C d
    mulN b pd

theorem bitsZ_val {n : ℕ} (x : Fld n) (h : Fin (fieldDeg n)) :
    ((bits n x) h).val = x.val / 2 ^ (h : ℕ) % 2 := by
  rw [bits_apply, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_lt (x.val / 2 ^ (h : ℕ)) (show 0 < 2 by norm_num)
  by_cases hb : x.val / 2 ^ (h : ℕ) % 2 = 1
  · simp only [hb, decide_true, ↓reduceIte]; rfl
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [ZMod.val_zero]; omega

/-- **The counted code coefficient is the coefficient of the stage**, for `j < s`, `t < 1 + L m`. -/
theorem coefC_val {n s L j t : ℕ} (hj : j < s) (hL : 1 ≤ L) (ht : t < 1 + L * fieldDeg n) :
    (coefC (modulus n) (modulus n).size (2 ^ ((modulus n).size - 1)) L (fieldDeg n) (estar L) j t).val =
      PhaseC.codeCoef (L := L) (Bin.PrmB.Kf n s) j t := by
  have hes : 1 ≤ estar L := by
    unfold estar
    exact Nat.one_le_iff_ne_zero.2 fun h0 => by
      have := Nat.le_pow_clog (show 1 < 2 by norm_num) (2 * L + 1)
      rw [h0] at this; omega
  have hm : 1 ≤ fieldDeg n := one_le_fieldDeg n
  unfold PhaseC.codeCoef
  rw [dite_eq_left hj]
  unfold PhaseC.gridCoef
  by_cases h0 : t = 0
  · subst h0
    simp only [coefC, val_bind, eqN_val, decide_true, ↓reduceIte, val_pure, freqB]
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
  · have hlt : t - 1 < L * fieldDeg n := by omega
    rw [ite_eq_right h0, dite_eq_left hlt]
    set u := (t - 1) / fieldDeg n with hu
    set h := (t - 1) % fieldDeg n with hh
    have hgp := gpowL_val (2 * u + 1).size (label n s ⟨j, hj⟩) (2 * u + 1) le_rfl
    simp only [coefC, val_bind, eqN_val, h0, decide_false, Bool.false_eq_true, ↓reduceIte, subN_val,
      divN_val, modN_val, addN_val, mulN_val, sizeC_val, pw2C_val, ← hu, ← hh]
    have hx : (j + 1) % 2 ^ ((modulus n).size - 1) = (label n s ⟨j, hj⟩).val := rfl
    rw [hx, hgp]
    simp only [freqB, Bin.PrmB.Kf, Bin.gfCode]
    rw [ZMod.val_natCast, bitsZ_val]
    have e1 : 2 * (u + 1) - 1 = 2 * u + 1 := by omega
    have heu : eu L (u + 1) = 1 + ((L / (u + 1)).size - 1) := by
      unfold eu; rw [log2_eq_size_sub_one]
    have hb : (label n s ⟨j, hj⟩ ^ (2 * u + 1)).val / 2 ^ h % 2 < 2 ^ eu L (u + 1) := by
      have := Nat.mod_lt ((label n s ⟨j, hj⟩ ^ (2 * u + 1)).val / 2 ^ h) (show 0 < 2 by norm_num)
      have h2 : 2 ≤ 2 ^ eu L (u + 1) := by
        unfold eu
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (1 + Nat.log 2 (L / (u + 1))) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [← hu, e1, Nat.mod_eq_of_lt hb, heu]
    rfl

theorem pow3_facts (Z : ℕ) : 8 ≤ (Z + 2) ^ 3 ∧ 3 * Z + 1 ≤ (Z + 2) ^ 3 ∧ Z ≤ (Z + 2) ^ 3 ∧
    16 * (Z + 2) ^ 3 + 4 * (Z + 2) ≤ 17 * (Z + 2) ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le Z, sq_nonneg (Z + 2)]

theorem coefC_cost_le {f L m es j t Z : ℕ} (hf : f ≠ 0) (hZ : 2 * f.size + 2 ≤ Z) (hm : 1 ≤ m)
    (hmf : m < f.size) (hes : es + 1 ≤ Z) (ht : 2 * t + 1 < 2 ^ Z) (hj : j + 1 < 2 ^ Z) (hL : L < 2 ^ Z) :
    (coefC f f.size (2 ^ (f.size - 1)) L m es j t).cost ≤ 24 * ((Z + 2) ^ 3 * cB Z) := by
  have hZ2 : 2 ≤ Z := by omega
  have hZp : Z < 2 ^ Z := Nat.lt_two_pow_self
  have h1 : (1 : ℕ) < 2 ^ Z := Nat.one_lt_two_pow (by omega)
  have h2 : (2 : ℕ) < 2 ^ Z := by
    calc (2 : ℕ) < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ2
  have hpw : 2 ^ (f.size - 1) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hmZ : m < 2 ^ Z := by omega
  have hcube : 1 ≤ (Z + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  by_cases h0 : t = 0
  · subst h0
    simp only [coefC, cost_bind, eqN_cost, eqN_val, decide_true, ↓reduceIte, cost_pure, add_zero]
    have := cN_le_cB (show (0 : ℕ) < 2 ^ Z by positivity) (show (0 : ℕ) < 2 ^ Z by positivity)
    have := mul_cB_le (Z := Z) (show 1 ≤ (Z + 2) ^ 3 by omega)
    omega
  · -- the numbers
    have hu : (t - 1) / m ≤ t := le_trans (Nat.div_le_self _ _) (by omega)
    have hk : 2 * ((t - 1) / m) + 1 < 2 ^ Z := by omega
    have hks : (2 * ((t - 1) / m) + 1).size ≤ Z := Nat.size_le.2 hk
    have hh : (t - 1) % m < m := Nat.mod_lt _ (by omega)
    set x : GF f := GF.ofNat' (j + 1) with hxdef
    have hxv : x.val = (j + 1) % 2 ^ (f.size - 1) := rfl
    have hy := gpowL_val (2 * ((t - 1) / m) + 1).size x (2 * ((t - 1) / m) + 1) le_rfl
    rw [hxv] at hy
    have hyl : (GF.gpow x (2 * ((t - 1) / m) + 1)).val < 2 ^ Z := lt_trans (GF.isLt _) hpw
    have cg := gpowL_cost_le hf hZ (2 * ((t - 1) / m) + 1).size x (2 * ((t - 1) / m) + 1) le_rfl hk
    rw [hxv] at cg
    have cs1 := sizeC_cost_le hZ2 hk
    have hph : 2 ^ ((t - 1) % m) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have cp1 := pw2C_cost_le ((t - 1) % m)
    have cp1' : (t - 1) % m * cB ((t - 1) % m + 1) ≤ Z * cB Z := Nat.mul_le_mul (by omega) (cB_mono (by omega))
    have hq : (GF.gpow x (2 * ((t - 1) / m) + 1)).val / 2 ^ ((t - 1) % m) < 2 ^ Z :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hyl
    have hlq : L / ((t - 1) / m + 1) < 2 ^ Z := lt_of_le_of_lt (Nat.div_le_self _ _) hL
    have cs2 := sizeC_cost_le hZ2 hlq
    have hlqs : (L / ((t - 1) / m + 1)).size ≤ Z := Nat.size_le.2 hlq
    have hesZ : es < 2 ^ Z := by omega
    have he : 1 + ((L / ((t - 1) / m + 1)).size - 1) < 2 ^ Z := by omega
    set d := es - (1 + ((L / ((t - 1) / m + 1)).size - 1)) with hd
    have hdZ : d + 1 ≤ Z := by omega
    have cp2 := pw2C_cost_le d
    have cp2' : d * cB (d + 1) ≤ Z * cB Z := Nat.mul_le_mul (by omega) (cB_mono hdZ)
    have hpd : 2 ^ d < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hb : (GF.gpow x (2 * ((t - 1) / m) + 1)).val / 2 ^ ((t - 1) % m) % 2 < 2 ^ Z :=
      lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (le_of_lt h2)
    simp only [coefC, cost_bind, eqN_cost, eqN_val, h0, decide_false, Bool.false_eq_true,
      ↓reduceIte, subN_cost, subN_val, divN_cost, divN_val, modN_cost, modN_val, addN_cost, addN_val,
      mulN_cost, mulN_val, sizeC_val, pw2C_val, hy, ← hd]
    have c1 := cN_le_cB (show t < 2 ^ Z by omega) (show (0 : ℕ) < 2 ^ Z by positivity)
    have c2 := cN_le_cB (show t < 2 ^ Z by omega) h1
    have c3 := cN_le_cB (show t - 1 < 2 ^ Z by omega) hmZ
    have c4 := cN_le_cB (show t - 1 < 2 ^ Z by omega) hmZ
    have c5 := cN_le_cB (show j < 2 ^ Z by omega) h1
    have c6 := cN_le_cB (show j + 1 < 2 ^ Z by omega) hpw
    have c7 := cN_le_cB h2 (show (t - 1) / m < 2 ^ Z by omega)
    have c8 := cN_le_cB (show 2 * ((t - 1) / m) < 2 ^ Z by omega) h1
    have c9 := cN_le_cB hyl hph
    have c10 := cN_le_cB hq h2
    have c11 := cN_le_cB (show (t - 1) / m < 2 ^ Z by omega) h1
    have c12 := cN_le_cB hL (show (t - 1) / m + 1 < 2 ^ Z by omega)
    have c13 := cN_le_cB (show (L / ((t - 1) / m + 1)).size < 2 ^ Z by omega) h1
    have c14 := cN_le_cB h1 (show (L / ((t - 1) / m + 1)).size - 1 < 2 ^ Z by omega)
    have c15 := cN_le_cB hesZ he
    have c16 := cN_le_cB hb hpd
    -- every term against `Y = (Z + 2)³ cB Z`
    obtain ⟨p1, p2, p3, p4⟩ := pow3_facts Z
    have hY8 : 8 * cB Z ≤ (Z + 2) ^ 3 * cB Z := mul_cB_le p1
    have hY1 : (3 * Z + 1) * cB Z ≤ (Z + 2) ^ 3 * cB Z := mul_cB_le p2
    have hY2 : Z * cB Z ≤ (Z + 2) ^ 3 * cB Z := mul_cB_le p3
    have hY3 : ((2 * ((t - 1) / m) + 1).size + 1) * ((16 * (Z + 2) ^ 2 + 4) * cB Z) ≤
        17 * ((Z + 2) ^ 3 * cB Z) := by
      have hs : (2 * ((t - 1) / m) + 1).size + 1 ≤ Z + 2 := by omega
      calc ((2 * ((t - 1) / m) + 1).size + 1) * ((16 * (Z + 2) ^ 2 + 4) * cB Z)
          ≤ (Z + 2) * ((16 * (Z + 2) ^ 2 + 4) * cB Z) := Nat.mul_le_mul_right _ hs
        _ = (16 * (Z + 2) ^ 3 + 4 * (Z + 2)) * cB Z := by ring
        _ ≤ (17 * (Z + 2) ^ 3) * cB Z := mul_cB_le p4
        _ = 17 * ((Z + 2) ^ 3 * cB Z) := by ring
    generalize (Z + 2) ^ 3 * cB Z = Y at *
    linarith

/-! ### The table of a level -/

/-- **The code coefficients of a level**: entry `j nZ + t` is `a_{jt}`, `j < s`, `t < nZ`. -/
def coefTabC (f fs pw L m es s nZ : ℕ) : Cnt (List ℕ) := do
  let k ← mulN s nZ
  PrmC.mapC (fun i => do
    let j ← divN i nZ
    let t ← modN i nZ
    coefC f fs pw L m es j t) 0 k

/-- **The counted table holds the code coefficients**, at every entry `j (1 + L m) + t`. -/
theorem coefTabC_get {n s L : ℕ} (hL : 1 ≤ L) {j t : ℕ} (hj : j < s) (ht : t < 1 + L * fieldDeg n) :
    ((coefTabC (modulus n) (modulus n).size (2 ^ ((modulus n).size - 1)) L (fieldDeg n) (estar L) s
      (1 + L * fieldDeg n)).val).getD (j * (1 + L * fieldDeg n) + t) 0 =
      PhaseC.codeCoef (L := L) (Bin.PrmB.Kf n s) j t := by
  have hnZ : 0 < 1 + L * fieldDeg n := by omega
  have hi : j * (1 + L * fieldDeg n) + t < s * (1 + L * fieldDeg n) := by nlinarith
  simp only [coefTabC, val_bind, mulN_val, PrmC.mapC_val0]
  rw [getD_map_range _ _ hi]
  simp only [divN_val, modN_val]
  rw [show (j * (1 + L * fieldDeg n) + t) / (1 + L * fieldDeg n) = j by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnZ, Nat.div_eq_of_lt ht, Nat.zero_add],
    show (j * (1 + L * fieldDeg n) + t) % (1 + L * fieldDeg n) = t by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]]
  exact coefC_val hj hL ht

/-- **The cost of the table of a level**: at most `s nZ ((24 (Z + 2)³ + 3) cB Z) + cB Z`. -/
theorem coefTabC_cost_le {f L m es s nZ Z : ℕ} (hf : f ≠ 0) (hZ : 2 * f.size + 2 ≤ Z) (hm : 1 ≤ m)
    (hmf : m < f.size) (hes : es + 1 ≤ Z) (hs : s < 2 ^ Z) (hn : nZ < 2 ^ Z)
    (hsn : 2 * (s * nZ) + 1 < 2 ^ Z) (hL : L < 2 ^ Z) :
    (coefTabC f f.size (2 ^ (f.size - 1)) L m es s nZ).cost ≤
      s * nZ * ((24 * (Z + 2) ^ 3 + 3) * cB Z) + cB Z := by
  have hZ1 : 1 ≤ Z := by omega
  have c0 := cN_le_cB hs hn
  have hent : ∀ i, 0 ≤ i → i < 0 + s * nZ → (do
      let j ← divN i nZ
      let t ← modN i nZ
      coefC f f.size (2 ^ (f.size - 1)) L m es j t : Cnt ℕ).cost ≤ (24 * (Z + 2) ^ 3 + 2) * cB Z := by
    intro i _ hi
    have hiZ : i < 2 ^ Z := by omega
    have c1 := cN_le_cB hiZ hn
    have c2 := cN_le_cB hiZ hn
    have c3 := coefC_cost_le (L := L) (es := es) (j := i / nZ) (t := i % nZ) hf hZ hm hmf hes
      (by have := Nat.mod_le i nZ; omega) (by have := Nat.div_le_self i nZ; omega) hL
    simp only [cost_bind, divN_cost, divN_val, modN_cost, modN_val]
    have e : (24 * (Z + 2) ^ 3 + 2) * cB Z = 24 * ((Z + 2) ^ 3 * cB Z) + cB Z + cB Z := by ring
    omega
  have hmap := PrmC.mapC_cost_le _ hZ1 0 (s * nZ) (by omega) hent
  simp only [coefTabC, cost_bind, mulN_cost, mulN_val]
  have e : s * nZ * ((24 * (Z + 2) ^ 3 + 3) * cB Z) = s * nZ * ((24 * (Z + 2) ^ 3 + 2) * cB Z + cB Z) := by ring
  omega

/-! ### The tables of the decoder -/

/-- **Bit `h`** of a number. -/
def bitC (x h : ℕ) : Cnt ℕ := do
  let ph ← pw2C h
  let q ← divN x ph
  modN q 2

theorem bitC_val (x h : ℕ) : (bitC x h).val = x / 2 ^ h % 2 := by
  simp only [bitC, val_bind, pw2C_val, divN_val, modN_val]

theorem bz_eq {n : ℕ} (x : Fld n) (h : ℕ) : GFB.bz n x h = ((x.val / 2 ^ h % 2 : ℕ) : ℤ) := by
  unfold GFB.bz
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_lt (x.val / 2 ^ h) (show 0 < 2 by norm_num)
  by_cases hb : x.val / 2 ^ h % 2 = 1
  · simp [hb]
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    have : x.val / 2 ^ h % 2 = 0 := by omega
    rw [this]; rfl

/-- Entry `x = (u m + h) s + i` of the table `bn`: bit `h` of `α_i^{2u+1}`. -/
def bnC (f fs pw s m x : ℕ) : Cnt ℕ := do
  let i ← modN x s
  let y ← divN x s
  let h ← modN y m
  let u ← divN y m
  let i1 ← addN i 1
  let a ← modN i1 pw
  let u2 ← mulN 2 u
  let k ← addN u2 1
  let ks ← sizeC k
  let z ← gpowL f fs pw ks a k
  bitC z h

/-- Entry `x = (u m + v) m + h` of the table `rt`: bit `h` of `e_u e_v`. -/
def rtC (f fs pw m x : ℕ) : Cnt ℕ := do
  let h ← modN x m
  let y ← divN x m
  let v ← modN y m
  let u ← divN y m
  let pu ← pw2C u
  let a ← modN pu pw
  let pv ← pw2C v
  let b ← modN pv pw
  let z ← mulGC f fs pw a b
  bitC z h

/-- Entry `x = (i (s + 1) + k) m + h` of the table `ca`: bit `h` of `α_i^k`. -/
def caC (f fs pw s m x : ℕ) : Cnt ℕ := do
  let h ← modN x m
  let y ← divN x m
  let s1 ← addN s 1
  let k ← modN y s1
  let i ← divN y s1
  let i1 ← addN i 1
  let a ← modN i1 pw
  let ks ← sizeC k
  let z ← gpowL f fs pw ks a k
  bitC z h

/-- Entry `x = ((i (s + 1) + b) m + v) m + h` of the table `cm`: bit `h` of `α_i^b e_v`. -/
def cmC (f fs pw s m x : ℕ) : Cnt ℕ := do
  let h ← modN x m
  let y ← divN x m
  let v ← modN y m
  let y2 ← divN y m
  let s1 ← addN s 1
  let b ← modN y2 s1
  let i ← divN y2 s1
  let i1 ← addN i 1
  let a ← modN i1 pw
  let bs ← sizeC b
  let z ← gpowL f fs pw bs a b
  let pv ← pw2C v
  let ev ← modN pv pw
  let w ← mulGC f fs pw z ev
  bitC w h

section Values

variable {n : ℕ}

/-- The three abbreviations of the field of `n`. -/
abbrev fM (n : ℕ) : ℕ := modulus n
abbrev fS (n : ℕ) : ℕ := (modulus n).size
abbrev fP (n : ℕ) : ℕ := 2 ^ ((modulus n).size - 1)

theorem lab_val (i : ℕ) : (DecC.lab n i).val = (i + 1) % fP n := rfl
theorem e_val (u : ℕ) : (GFB.e n u).val = 2 ^ u % fP n := rfl

theorem bnC_val {s m u h i : ℕ} (hs : 0 < s) (hm : 0 < m) (hh : h < m) (hi : i < s) :
    ((bnC (fM n) (fS n) (fP n) s m ((u * m + h) * s + i)).val : ℤ) =
      GFB.bz n (DecC.lab n i ^ (2 * u + 1)) h := by
  have e1 : ((u * m + h) * s + i) % s = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have e2 : ((u * m + h) * s + i) / s = u * m + h := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hi, Nat.zero_add]
  have e3 : (u * m + h) % m = h := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hh]
  have e4 : (u * m + h) / m = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hh, Nat.zero_add]
  have hg := gpowL_val (2 * u + 1).size (DecC.lab n i) (2 * u + 1) le_rfl
  simp only [bnC, val_bind, modN_val, divN_val, addN_val, mulN_val, sizeC_val, e1, e2, e3, e4]
  rw [← lab_val, hg, bitC_val, bz_eq]
  rfl

theorem rtC_val {m u v h : ℕ} (hm : 0 < m) (hh : h < m) (hv : v < m) :
    ((rtC (fM n) (fS n) (fP n) m ((u * m + v) * m + h)).val : ℤ) = GFB.rt n u v h := by
  have e1 : ((u * m + v) * m + h) % m = h := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hh]
  have e2 : ((u * m + v) * m + h) / m = u * m + v := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hh, Nat.zero_add]
  have e3 : (u * m + v) % m = v := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  have e4 : (u * m + v) / m = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hv, Nat.zero_add]
  have hg := mulGC_val (GFB.e n u) (GFB.e n v)
  simp only [rtC, val_bind, modN_val, divN_val, pw2C_val, e1, e2, e3, e4]
  rw [← e_val, ← e_val, hg, bitC_val, GFB.rt, bz_eq]

theorem caC_val {s m i k h : ℕ} (hm : 0 < m) (hh : h < m) (hk : k < s + 1) :
    ((caC (fM n) (fS n) (fP n) s m ((i * (s + 1) + k) * m + h)).val : ℤ) =
      GFB.bz n (DecC.lab n i ^ k) h := by
  have e1 : ((i * (s + 1) + k) * m + h) % m = h := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hh]
  have e2 : ((i * (s + 1) + k) * m + h) / m = i * (s + 1) + k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hh, Nat.zero_add]
  have e3 : (i * (s + 1) + k) % (s + 1) = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have e4 : (i * (s + 1) + k) / (s + 1) = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
  have hg := gpowL_val k.size (DecC.lab n i) k le_rfl
  simp only [caC, val_bind, modN_val, divN_val, addN_val, sizeC_val, e1, e2, e3, e4]
  rw [← lab_val, hg, bitC_val, bz_eq]
  rfl

theorem cmC_val {s m i b v h : ℕ} (hm : 0 < m) (hh : h < m) (hv : v < m) (hb : b < s + 1) :
    ((cmC (fM n) (fS n) (fP n) s m (((i * (s + 1) + b) * m + v) * m + h)).val : ℤ) =
      GFB.bz n (DecC.lab n i ^ b * GFB.e n v) h := by
  have e1 : (((i * (s + 1) + b) * m + v) * m + h) % m = h := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hh]
  have e2 : (((i * (s + 1) + b) * m + v) * m + h) / m = (i * (s + 1) + b) * m + v := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hh, Nat.zero_add]
  have e3 : ((i * (s + 1) + b) * m + v) % m = v := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  have e4 : ((i * (s + 1) + b) * m + v) / m = i * (s + 1) + b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hv, Nat.zero_add]
  have e5 : (i * (s + 1) + b) % (s + 1) = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have e6 : (i * (s + 1) + b) / (s + 1) = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
  have hg := gpowL_val b.size (DecC.lab n i) b le_rfl
  simp only [cmC, val_bind, modN_val, divN_val, addN_val, sizeC_val, pw2C_val, e1, e2, e3, e4, e5, e6]
  rw [← lab_val, hg, ← e_val]
  have hm2 := mulGC_val (GF.gpow (DecC.lab n i) b) (GFB.e n v)
  rw [hm2, bitC_val, bz_eq]
  rfl

end Values

/-! ### The costs of the decoder tables -/

section Costs

variable {f Z : ℕ}

theorem bitC_cost_le {x h : ℕ} (hx : x < 2 ^ Z) (hh : h + 1 ≤ Z) (hZ : 2 ≤ Z) :
    (bitC x h).cost ≤ (Z + 2) * cB Z := by
  have h2 : (2 : ℕ) < 2 ^ Z := by
    calc (2 : ℕ) < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
  have c1 := pw2C_cost_le h
  have c1' : h * cB (h + 1) ≤ Z * cB Z := Nat.mul_le_mul (by omega) (cB_mono hh)
  have c2 := cN_le_cB hx (show 2 ^ h < 2 ^ Z from Nat.pow_lt_pow_right (by norm_num) (by omega))
  have c3 := cN_le_cB (show x / 2 ^ h < 2 ^ Z from lt_of_le_of_lt (Nat.div_le_self _ _) hx) h2
  simp only [bitC, cost_bind, pw2C_val, divN_cost, divN_val, modN_cost]
  rw [Nat.add_mul]
  omega

/-- The cost of a power `a^k` of a residue, for the tables. -/
theorem gpow_cost_Y (hf : f ≠ 0) (hZ : 2 * f.size + 2 ≤ Z) (x : GF f) {k : ℕ} (hk : k < 2 ^ Z) :
    (gpowL f f.size (2 ^ (f.size - 1)) k.size x.val k).cost ≤ 17 * ((Z + 2) ^ 3 * cB Z) := by
  have hks : k.size ≤ Z := Nat.size_le.2 hk
  have cg := gpowL_cost_le hf hZ k.size x k le_rfl hk
  obtain ⟨-, -, -, p4⟩ := pow3_facts Z
  calc (gpowL f f.size (2 ^ (f.size - 1)) k.size x.val k).cost
      ≤ (k.size + 1) * ((16 * (Z + 2) ^ 2 + 4) * cB Z) := cg
    _ ≤ (Z + 2) * ((16 * (Z + 2) ^ 2 + 4) * cB Z) := Nat.mul_le_mul_right _ (by omega)
    _ = (16 * (Z + 2) ^ 3 + 4 * (Z + 2)) * cB Z := by ring
    _ ≤ (17 * (Z + 2) ^ 3) * cB Z := mul_cB_le p4
    _ = 17 * ((Z + 2) ^ 3 * cB Z) := by ring

theorem pow3_facts2 (Z : ℕ) : 8 * (Z + 2) ^ 2 ≤ 4 * (Z + 2) ^ 3 ∧ Z + 2 ≤ (Z + 2) ^ 3 := by
  constructor <;> nlinarith [Nat.zero_le Z, sq_nonneg (Z + 2)]

theorem bnC_cost_le (hf : f ≠ 0) (hZ : 2 * f.size + 2 ≤ Z) {s m x : ℕ} (hs : s < 2 ^ Z) (hm1 : 1 ≤ m)
    (hmf : m < f.size) (hx : 2 * x + 1 < 2 ^ Z) :
    (bnC f f.size (2 ^ (f.size - 1)) s m x).cost ≤ 20 * ((Z + 2) ^ 3 * cB Z) := by
  have hZ2 : 2 ≤ Z := by omega
  have h1 : (1 : ℕ) < 2 ^ Z := Nat.one_lt_two_pow (by omega)
  have h2 : (2 : ℕ) < 2 ^ Z := by
    calc (2 : ℕ) < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ2
  have hpw : 2 ^ (f.size - 1) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hmZ : m < 2 ^ Z := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hxZ : x < 2 ^ Z := by omega
  have hyx : x / s ≤ x := Nat.div_le_self _ _
  have hux : x / s / m ≤ x := le_trans (Nat.div_le_self _ _) hyx
  have hix : x % s ≤ x := Nat.mod_le _ _
  have hk : 2 * (x / s / m) + 1 < 2 ^ Z := by omega
  have cs := sizeC_cost_le hZ2 hk
  have cg := gpow_cost_Y hf hZ (GF.ofNat' (x % s + 1)) hk
  have hzv := gpowL_val (2 * (x / s / m) + 1).size (GF.ofNat' (x % s + 1) : GF f) (2 * (x / s / m) + 1) le_rfl
  have hzl : (GF.gpow (GF.ofNat' (x % s + 1) : GF f) (2 * (x / s / m) + 1)).val < 2 ^ Z :=
    lt_trans (GF.isLt _) hpw
  have hh : x / s % m + 1 ≤ Z := by have := Nat.mod_lt (x / s) (show 0 < m by omega); omega
  have cb := bitC_cost_le (h := x / s % m) hzl hh hZ2
  have c1 := cN_le_cB hxZ hs
  have c2 := cN_le_cB hxZ hs
  have c3 := cN_le_cB (show x / s < 2 ^ Z by omega) hmZ
  have c4 := cN_le_cB (show x / s < 2 ^ Z by omega) hmZ
  have c5 := cN_le_cB (show x % s < 2 ^ Z by omega) h1
  have c6 := cN_le_cB (show x % s + 1 < 2 ^ Z by omega) hpw
  have c7 := cN_le_cB h2 (show x / s / m < 2 ^ Z by omega)
  have c8 := cN_le_cB (show 2 * (x / s / m) < 2 ^ Z by omega) h1
  simp only [bnC, cost_bind, modN_cost, modN_val, divN_cost, divN_val, addN_cost, addN_val, mulN_cost,
    mulN_val, sizeC_val]
  have ha : (x % s + 1) % 2 ^ (f.size - 1) = (GF.ofNat' (x % s + 1) : GF f).val := rfl
  rw [ha, hzv]
  obtain ⟨p1, p2, p3, -⟩ := pow3_facts Z
  obtain ⟨-, q2⟩ := pow3_facts2 Z
  have hY8 : 8 * cB Z ≤ (Z + 2) ^ 3 * cB Z := mul_cB_le p1
  have hY1 : (3 * Z + 1) * cB Z ≤ (Z + 2) ^ 3 * cB Z := mul_cB_le p2
  have hY2 : (Z + 2) * cB Z ≤ (Z + 2) ^ 3 * cB Z := mul_cB_le q2
  generalize (Z + 2) ^ 3 * cB Z = Y at *
  linarith

theorem rtC_cost_le (hf : f ≠ 0) (hZ : 2 * f.size + 2 ≤ Z) {m x : ℕ} (hm1 : 1 ≤ m)
    (hmf : m < f.size) (hx : x < m * m * m) (hxZ : x < 2 ^ Z) :
    (rtC f f.size (2 ^ (f.size - 1)) m x).cost ≤ 10 * ((Z + 2) ^ 3 * cB Z) := by
  have hZ2 : 2 ≤ Z := by omega
  have hpw : 2 ^ (f.size - 1) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hmZ : m < 2 ^ Z := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hm0 : 0 < m := by omega
  have hy : x / m < m * m := by rw [Nat.div_lt_iff_lt_mul hm0]; nlinarith
  have hu : x / m / m < m := by rw [Nat.div_lt_iff_lt_mul hm0]; exact hy
  have hv : x / m % m < m := Nat.mod_lt _ hm0
  have hh : x % m < m := Nat.mod_lt _ hm0
  have cp1 := pw2C_cost_le (x / m / m)
  have cp1' : x / m / m * cB (x / m / m + 1) ≤ Z * cB Z := Nat.mul_le_mul (by omega) (cB_mono (by omega))
  have cp2 := pw2C_cost_le (x / m % m)
  have cp2' : x / m % m * cB (x / m % m + 1) ≤ Z * cB Z := Nat.mul_le_mul (by omega) (cB_mono (by omega))
  have hpos : 0 < 2 ^ (f.size - 1) := by positivity
  have hA : 2 ^ (x / m / m) % 2 ^ (f.size - 1) < 2 ^ (f.size - 1) := Nat.mod_lt _ hpos
  have hB : 2 ^ (x / m % m) % 2 ^ (f.size - 1) < 2 ^ (f.size - 1) := Nat.mod_lt _ hpos
  have cm := mulGC_cost_le hf hA hB hZ
  have hz : pmod (pmul (2 ^ (x / m / m) % 2 ^ (f.size - 1)) (2 ^ (x / m % m) % 2 ^ (f.size - 1))) f %
      2 ^ (f.size - 1) < 2 ^ Z := lt_trans (Nat.mod_lt _ hpos) hpw
  have hzv : (mulGC f f.size (2 ^ (f.size - 1)) (2 ^ (x / m / m) % 2 ^ (f.size - 1))
      (2 ^ (x / m % m) % 2 ^ (f.size - 1))).val =
      pmod (pmul (2 ^ (x / m / m) % 2 ^ (f.size - 1)) (2 ^ (x / m % m) % 2 ^ (f.size - 1))) f %
        2 ^ (f.size - 1) := by
    simp only [mulGC, val_bind, sizeC_val, pmulL_val _ _ _ le_rfl, pmodAuxL_val, modN_val, pmod]
  have cb := bitC_cost_le (h := x % m) hz (by omega) hZ2
  have hdx := Nat.div_le_self x m
  have c1 := cN_le_cB hxZ hmZ
  have c2 := cN_le_cB hxZ hmZ
  have c3 := cN_le_cB (show x / m < 2 ^ Z by omega) hmZ
  have c4 := cN_le_cB (show x / m < 2 ^ Z by omega) hmZ
  have c5 := cN_le_cB (show 2 ^ (x / m / m) < 2 ^ Z from Nat.pow_lt_pow_right (by norm_num) (by omega)) hpw
  have c6 := cN_le_cB (show 2 ^ (x / m % m) < 2 ^ Z from Nat.pow_lt_pow_right (by norm_num) (by omega)) hpw
  simp only [rtC, cost_bind, modN_cost, modN_val, divN_cost, divN_val, pw2C_val, hzv]
  obtain ⟨p1, p2, p3, -⟩ := pow3_facts Z
  obtain ⟨q1, q2⟩ := pow3_facts2 Z
  have hY8 : 8 * cB Z ≤ (Z + 2) ^ 3 * cB Z := mul_cB_le p1
  have hY2 : Z * cB Z ≤ (Z + 2) ^ 3 * cB Z := mul_cB_le p3
  have hY3 : (Z + 2) * cB Z ≤ (Z + 2) ^ 3 * cB Z := mul_cB_le q2
  have hY4 : 8 * (Z + 2) ^ 2 * cB Z ≤ 4 * ((Z + 2) ^ 3 * cB Z) := by
    have := mul_cB_le (Z := Z) q1; linarith
  generalize (Z + 2) ^ 3 * cB Z = Y at *
  linarith

theorem caC_cost_le (hf : f ≠ 0) (hZ : 2 * f.size + 2 ≤ Z) {s m x : ℕ} (hs : s + 1 < 2 ^ Z) (hm1 : 1 ≤ m)
    (hmf : m < f.size) (hxZ1 : x + 1 < 2 ^ Z) :
    (caC f f.size (2 ^ (f.size - 1)) s m x).cost ≤ 20 * ((Z + 2) ^ 3 * cB Z) := by
  have hxZ : x < 2 ^ Z := by omega
  have hZ2 : 2 ≤ Z := by omega
  have h1 : (1 : ℕ) < 2 ^ Z := Nat.one_lt_two_pow (by omega)
  have hpw : 2 ^ (f.size - 1) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hmZ : m < 2 ^ Z := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hm0 : 0 < m := by omega
  have hdx := Nat.div_le_self x m
  have hdy := Nat.div_le_self (x / m) (s + 1)
  have hk : x / m % (s + 1) < 2 ^ Z := by have := Nat.mod_lt (x / m) (show 0 < s + 1 by omega); omega
  have cs := sizeC_cost_le hZ2 hk
  have cg := gpow_cost_Y hf hZ (GF.ofNat' (x / m / (s + 1) + 1)) hk
  have hzv := gpowL_val (x / m % (s + 1)).size (GF.ofNat' (x / m / (s + 1) + 1) : GF f) (x / m % (s + 1)) le_rfl
  have hzl : (GF.gpow (GF.ofNat' (x / m / (s + 1) + 1) : GF f) (x / m % (s + 1))).val < 2 ^ Z :=
    lt_trans (GF.isLt _) hpw
  have cb := bitC_cost_le (h := x % m) hzl (by have := Nat.mod_lt x hm0; omega) hZ2
  have c1 := cN_le_cB hxZ hmZ
  have c2 := cN_le_cB hxZ hmZ
  have c3 := cN_le_cB (show s < 2 ^ Z by omega) h1
  have c4 := cN_le_cB (show x / m < 2 ^ Z by omega) hs
  have c5 := cN_le_cB (show x / m < 2 ^ Z by omega) hs
  have c6 := cN_le_cB (show x / m / (s + 1) < 2 ^ Z by omega) h1
  have c7 := cN_le_cB (show x / m / (s + 1) + 1 < 2 ^ Z by omega) hpw
  simp only [caC, cost_bind, modN_cost, modN_val, divN_cost, divN_val, addN_cost, addN_val, sizeC_val]
  have ha : (x / m / (s + 1) + 1) % 2 ^ (f.size - 1) = (GF.ofNat' (x / m / (s + 1) + 1) : GF f).val := rfl
  rw [ha, hzv]
  obtain ⟨p1, p2, p3, -⟩ := pow3_facts Z
  obtain ⟨-, q2⟩ := pow3_facts2 Z
  have hY8 : 8 * cB Z ≤ (Z + 2) ^ 3 * cB Z := mul_cB_le p1
  have hY1 : (3 * Z + 1) * cB Z ≤ (Z + 2) ^ 3 * cB Z := mul_cB_le p2
  have hY2 : (Z + 2) * cB Z ≤ (Z + 2) ^ 3 * cB Z := mul_cB_le q2
  generalize (Z + 2) ^ 3 * cB Z = Y at *
  linarith

theorem cmC_cost_le (hf : f ≠ 0) (hZ : 2 * f.size + 2 ≤ Z) {s m x : ℕ} (hs : s + 1 < 2 ^ Z) (hm1 : 1 ≤ m)
    (hmf : m < f.size) (hxZ1 : x + 1 < 2 ^ Z) :
    (cmC f f.size (2 ^ (f.size - 1)) s m x).cost ≤ 30 * ((Z + 2) ^ 3 * cB Z) := by
  have hxZ : x < 2 ^ Z := by omega
  have hZ2 : 2 ≤ Z := by omega
  have h1 : (1 : ℕ) < 2 ^ Z := Nat.one_lt_two_pow (by omega)
  have hpw : 2 ^ (f.size - 1) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpos : 0 < 2 ^ (f.size - 1) := by positivity
  have hmZ : m < 2 ^ Z := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hm0 : 0 < m := by omega
  have hdx := Nat.div_le_self x m
  have hdy := Nat.div_le_self (x / m) m
  have hdz := Nat.div_le_self (x / m / m) (s + 1)
  have hb : x / m / m % (s + 1) < 2 ^ Z := by have := Nat.mod_lt (x / m / m) (show 0 < s + 1 by omega); omega
  have hv : x / m % m < m := Nat.mod_lt _ hm0
  have cs := sizeC_cost_le hZ2 hb
  have cg := gpow_cost_Y hf hZ (GF.ofNat' (x / m / m / (s + 1) + 1)) hb
  have hzv := gpowL_val (x / m / m % (s + 1)).size (GF.ofNat' (x / m / m / (s + 1) + 1) : GF f)
    (x / m / m % (s + 1)) le_rfl
  set z := GF.gpow (GF.ofNat' (x / m / m / (s + 1) + 1) : GF f) (x / m / m % (s + 1)) with hzd
  have cp := pw2C_cost_le (x / m % m)
  have cp' : x / m % m * cB (x / m % m + 1) ≤ Z * cB Z := Nat.mul_le_mul (by omega) (cB_mono (by omega))
  have hE : 2 ^ (x / m % m) % 2 ^ (f.size - 1) < 2 ^ (f.size - 1) := Nat.mod_lt _ hpos
  have cm := mulGC_cost_le hf z.isLt hE hZ
  have hw : pmod (pmul z.val (2 ^ (x / m % m) % 2 ^ (f.size - 1))) f % 2 ^ (f.size - 1) < 2 ^ Z :=
    lt_trans (Nat.mod_lt _ hpos) hpw
  have hwv : (mulGC f f.size (2 ^ (f.size - 1)) z.val (2 ^ (x / m % m) % 2 ^ (f.size - 1))).val =
      pmod (pmul z.val (2 ^ (x / m % m) % 2 ^ (f.size - 1))) f % 2 ^ (f.size - 1) := by
    simp only [mulGC, val_bind, sizeC_val, pmulL_val _ _ _ le_rfl, pmodAuxL_val, modN_val, pmod]
  have cb := bitC_cost_le (h := x % m) hw (by have := Nat.mod_lt x hm0; omega) hZ2
  have c1 := cN_le_cB hxZ hmZ
  have c2 := cN_le_cB hxZ hmZ
  have c3 := cN_le_cB (show x / m < 2 ^ Z by omega) hmZ
  have c4 := cN_le_cB (show x / m < 2 ^ Z by omega) hmZ
  have c5 := cN_le_cB (show s < 2 ^ Z by omega) h1
  have c6 := cN_le_cB (show x / m / m < 2 ^ Z by omega) hs
  have c7 := cN_le_cB (show x / m / m < 2 ^ Z by omega) hs
  have c8 := cN_le_cB (show x / m / m / (s + 1) < 2 ^ Z by omega) h1
  have c9 := cN_le_cB (show x / m / m / (s + 1) + 1 < 2 ^ Z by omega) hpw
  have c10 := cN_le_cB (show 2 ^ (x / m % m) < 2 ^ Z from Nat.pow_lt_pow_right (by norm_num) (by omega)) hpw
  simp only [cmC, cost_bind, modN_cost, modN_val, divN_cost, divN_val, addN_cost, addN_val, sizeC_val,
    pw2C_val]
  have ha : (x / m / m / (s + 1) + 1) % 2 ^ (f.size - 1) =
      (GF.ofNat' (x / m / m / (s + 1) + 1) : GF f).val := rfl
  rw [ha, hzv, hwv]
  obtain ⟨p1, p2, p3, -⟩ := pow3_facts Z
  obtain ⟨q1, q2⟩ := pow3_facts2 Z
  have hY8 : 8 * cB Z ≤ (Z + 2) ^ 3 * cB Z := mul_cB_le p1
  have hY1 : (3 * Z + 1) * cB Z ≤ (Z + 2) ^ 3 * cB Z := mul_cB_le p2
  have hY2 : Z * cB Z ≤ (Z + 2) ^ 3 * cB Z := mul_cB_le p3
  have hY3 : (Z + 2) * cB Z ≤ (Z + 2) ^ 3 * cB Z := mul_cB_le q2
  have hY4 : 8 * (Z + 2) ^ 2 * cB Z ≤ 4 * ((Z + 2) ^ 3 * cB Z) := by
    have := mul_cB_le (Z := Z) q1; linarith
  generalize (Z + 2) ^ 3 * cB Z = Y at *
  linarith

end Costs

end FieldC

end GenS

end Refined

end LinearQuerySynthesis
