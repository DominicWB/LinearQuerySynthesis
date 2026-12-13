/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.GateOracle
import LinearQuerySynthesis.BitCostBound

/-!
# The classical cost of the complete records

The gate fields of a record word are computed from the word alone (`gRec`): the length field is
read from the index of the word (`dNum`), then the interval width `h_d` (`flagH`) and the flag
residue (`flagRes`: the point `(2d - 2^h) + i ⌊2^s √(2^h(4d - 2^h))⌋/2^s` and the angle search).
This file counts these steps in the cost model of the project (`value = def`, every arithmetic
operation charged `cN`/`cQ` by operand size):

* `isqrtC`: the integer square root bit by bit (`isqrtC_val`: it is `Nat.sqrt`), at most
  `size(v)` steps of an addition, a multiplication and a comparison (`isqrtC_cost`);
* `flagResC`: the flag residue (`flagResC_val`), with the integer square root and the counted angle
  search `angleIdxC`;
* `gRecC`: the complete record word (`gRecC_val`), and `gRecC_cost`: at most `cGate W⁵` operations,
  `W = K₂ + Kh + b + size Q + 8`;
* `Dense.bitXC`, `Prm.oracleBitXC`: the counted oracle bits with complete records (`bitXC_val`,
  `oracleBitXC_val`), costing the counted bit of the original oracle plus `cGate W⁵`
  (`bitXC_cost_le`, `oracleBitXC_cost_le`). For the equal-register construction this keeps the bound
  `O(2^{4n} (n + p + 1)^8)` per bit.
-/

open scoped Matrix

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Exec Matrix

/-! ### The integer square root -/

section ISqrt

/-- **The bit-by-bit integer square root**: processing the bits `j - 1, …, 0` of the root, a bit
is set when the square of the candidate stays at most `v`. -/
def isqrtAux (v : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | j + 1, r => if (r + 2 ^ j) * (r + 2 ^ j) ≤ v then isqrtAux v j (r + 2 ^ j) else isqrtAux v j r

theorem isqrtAux_eq (v : ℕ) : ∀ (j r : ℕ), r * r ≤ v → v < (r + 2 ^ j) * (r + 2 ^ j) →
    isqrtAux v j r = Nat.sqrt v
  | 0, r, h1, h2 => by
    simp only [isqrtAux]
    simp only [pow_zero] at h2
    exact Nat.eq_sqrt.2 ⟨h1, h2⟩
  | j + 1, r, h1, h2 => by
    unfold isqrtAux
    split_ifs with h
    · refine isqrtAux_eq v j _ h ?_
      have e : r + 2 ^ j + 2 ^ j = r + 2 ^ (j + 1) := by rw [pow_succ]; ring
      rw [e]; exact h2
    · exact isqrtAux_eq v j r h1 (by omega)

/-- The counted square root: at each bit one addition, one multiplication and one comparison. -/
def isqrtAuxC (v : ℕ) : ℕ → ℕ → Cnt ℕ
  | 0, r => ⟨r, 0⟩
  | j + 1, r =>
    if (r + 2 ^ j) * (r + 2 ^ j) ≤ v then
      ⟨(isqrtAuxC v j (r + 2 ^ j)).val, cN r (2 ^ j) + cN (r + 2 ^ j) (r + 2 ^ j) +
        cN ((r + 2 ^ j) * (r + 2 ^ j)) v + (isqrtAuxC v j (r + 2 ^ j)).cost⟩
    else
      ⟨(isqrtAuxC v j r).val, cN r (2 ^ j) + cN (r + 2 ^ j) (r + 2 ^ j) +
        cN ((r + 2 ^ j) * (r + 2 ^ j)) v + (isqrtAuxC v j r).cost⟩

theorem isqrtAuxC_val (v : ℕ) : ∀ j r, (isqrtAuxC v j r).val = isqrtAux v j r
  | 0, r => rfl
  | j + 1, r => by
    unfold isqrtAuxC isqrtAux
    split_ifs
    · exact isqrtAuxC_val v j _
    · exact isqrtAuxC_val v j r

/-- **The counted integer square root**. -/
def isqrtC (v : ℕ) : Cnt ℕ := isqrtAuxC v (Nat.size v) 0

theorem isqrtC_val (v : ℕ) : (isqrtC v).val = Nat.sqrt v := by
  rw [isqrtC, isqrtAuxC_val]
  refine isqrtAux_eq v _ 0 (by simp) ?_
  have h1 := Nat.lt_size_self v
  have h2 := Nat.one_le_two_pow (n := Nat.size v)
  rw [zero_add]
  nlinarith

/-- The bound of one step of the square root of `v`. -/
def isqrtStepB (v : ℕ) : ℕ := 3 * cN (4 * v * v + 2 * v) (4 * v * v + 2 * v)

theorem isqrtAuxC_cost (v : ℕ) : ∀ j r, r * r ≤ v → 2 ^ j ≤ 2 * v + 1 →
    (isqrtAuxC v j r).cost ≤ j * isqrtStepB v
  | 0, r, _, _ => by simp [isqrtAuxC]
  | j + 1, r, hr, hj => by
    have hj' : 2 ^ j ≤ v := by rw [pow_succ] at hj; omega
    have hrv : r ≤ v := le_trans (Nat.le_mul_self r) hr
    have hr' : r + 2 ^ j ≤ 2 * v := by omega
    have hsq : (r + 2 ^ j) * (r + 2 ^ j) ≤ 4 * v * v :=
      calc (r + 2 ^ j) * (r + 2 ^ j) ≤ (2 * v) * (2 * v) := Nat.mul_le_mul hr' hr'
        _ = 4 * v * v := by ring
    have hc : cN r (2 ^ j) + cN (r + 2 ^ j) (r + 2 ^ j) + cN ((r + 2 ^ j) * (r + 2 ^ j)) v ≤
        isqrtStepB v := by
      unfold isqrtStepB
      have k1 : cN r (2 ^ j) ≤ cN (4 * v * v + 2 * v) (4 * v * v + 2 * v) :=
        cN_mono (by nlinarith) (by nlinarith)
      have k2 : cN (r + 2 ^ j) (r + 2 ^ j) ≤ cN (4 * v * v + 2 * v) (4 * v * v + 2 * v) :=
        cN_mono (by omega) (by omega)
      have k3 : cN ((r + 2 ^ j) * (r + 2 ^ j)) v ≤ cN (4 * v * v + 2 * v) (4 * v * v + 2 * v) :=
        cN_mono (by omega) (by nlinarith)
      omega
    unfold isqrtAuxC
    split_ifs with h
    · have := isqrtAuxC_cost v j (r + 2 ^ j) h (by omega)
      simp only
      rw [Nat.add_one_mul]
      omega
    · have := isqrtAuxC_cost v j r hr (by omega)
      simp only
      rw [Nat.add_one_mul]
      omega

theorem isqrtC_cost (v : ℕ) : (isqrtC v).cost ≤ Nat.size v * isqrtStepB v := by
  refine isqrtAuxC_cost v _ 0 (by simp) ?_
  rcases Nat.eq_zero_or_pos v with h | h
  · subst h; simp
  · have h1 : 2 ^ (Nat.size v - 1) ≤ v :=
      Nat.lt_size.1 (by have := Nat.size_pos.2 h; omega)
    have h2 : 2 ^ Nat.size v = 2 * 2 ^ (Nat.size v - 1) := by
      rw [← pow_succ']; congr 1; have := Nat.size_pos.2 h; omega
    omega

end ISqrt

/-! ### The gate fields -/

section GateFields

/-- The counted interval width: the decrement and the bit length of `d - 1` by at most
`size d + 1` halvings and zero tests. -/
def flagHC (d : ℕ) : Cnt ℕ := ⟨flagH d, cN d 1 + 2 * (Nat.size d + 1) * cN d 2⟩

/-- **The counted flag residue**: the zero test; `h`, `H = 2^h`, `2d - H`, `4d - H`,
`m = H (4d - H) 4^s`; the integer square root of `m`; the rational imaginary part; the angle
search at precision `2b + 12`. -/
def flagResC (b d : ℕ) : Cnt ℕ :=
  if d = 0 then ⟨0, cN d 1⟩
  else
    ⟨(angleIdxC (2 * b + 12) b
        ⟨((2 * d - 2 ^ (flagHC d).val : ℕ) : ℚ),
          ((isqrtC (2 ^ (flagHC d).val * (4 * d - 2 ^ (flagHC d).val) * 4 ^ (2 * b + 10))).val :
            ℚ) / 2 ^ (2 * b + 10)⟩).val,
      cN d 1 + (flagHC d).cost + cN 1 (2 ^ flagH d) + 2 * cN d 4 + 2 * cN (4 * d) (2 ^ flagH d) +
        cN (2 ^ flagH d) (4 * d) + cN (2 ^ flagH d * (4 * d - 2 ^ flagH d)) (4 ^ (2 * b + 10)) +
        (isqrtC (2 ^ flagH d * (4 * d - 2 ^ flagH d) * 4 ^ (2 * b + 10))).cost +
        cQ ((Nat.sqrt (2 ^ flagH d * (4 * d - 2 ^ flagH d) * 4 ^ (2 * b + 10)) : ℕ) : ℚ)
          (2 ^ (2 * b + 10)) +
        (angleIdxC (2 * b + 12) b (flagZ (2 * b + 10) d)).cost⟩

theorem flagResC_val (b d : ℕ) : (flagResC b d).val = flagRes b d := by
  unfold flagResC flagRes
  split_ifs with h
  · rfl
  · simp only [flagHC, isqrtC_val, angleIdxC_val]
    rfl

/-- The counted gate fields of a length. -/
def gateFieldsC (Kh b d : ℕ) : Cnt (Fin (Kh + b) → ZMod 2) :=
  ⟨Fin.append (natBits Kh (flagHC d).val) (natBits b (flagResC b d).val),
    (flagHC d).cost + (flagResC b d).cost + natBitsCost Kh (flagH d) + natBitsCost b (flagRes b d)⟩

theorem gateFieldsC_val (Kh b d : ℕ) : (gateFieldsC Kh b d).val = gateFields Kh b d := by
  simp only [gateFieldsC, flagResC_val, gateFields, flagHC]

/-- **The counted complete record word**: the value of the word, the length field of its index,
and the gate fields. -/
def gRecC (K₂ Q B Kh b : ℕ) (w : Fin K₂ → ZMod 2) : Cnt (Fin (K₂ + (Kh + b)) → ZMod 2) :=
  ⟨Fin.append w (gateFieldsC Kh b (dNum K₂ Q B w)).val,
    bitsNatCost K₂ + cN (bitsNat w) B + cN (bitsNat w / B) (Q + 1) +
      (gateFieldsC Kh b (dNum K₂ Q B w)).cost⟩

theorem gRecC_val (K₂ Q B Kh b : ℕ) (w : Fin K₂ → ZMod 2) :
    (gRecC K₂ Q B Kh b w).val = gRec K₂ Q B Kh b w := by
  simp only [gRecC, gateFieldsC_val, gRec]

/-- The counted complete word of a lookup. -/
def gWordC (K₁ K₂ Q B Kh b : ℕ) (w : Fin (K₁ + K₂) → ZMod 2) :
    Cnt (Fin (K₁ + (K₂ + (Kh + b))) → ZMod 2) :=
  ⟨Fin.append (splitL w) (gRecC K₂ Q B Kh b (splitR w)).val, (gRecC K₂ Q B Kh b (splitR w)).cost⟩

theorem gWordC_val (K₁ K₂ Q B Kh b : ℕ) (w : Fin (K₁ + K₂) → ZMod 2) :
    (gWordC K₁ K₂ Q B Kh b w).val = gWord K₁ K₂ Q B Kh b w := by
  simp only [gWordC, gRecC_val, gWord]

end GateFields

/-! ### The cost of the gate fields -/

section GateBound

theorem cN_le_T {x y T : ℕ} (hT : 1 ≤ T) (hx : x < 2 ^ (7 * T)) (hy : y < 2 ^ (7 * T)) :
    cN x y ≤ 900 * T ^ 2 := by
  have h1 := Nat.size_le.2 hx
  have h2 := Nat.size_le.2 hy
  unfold cN
  have : x.size + y.size + 1 ≤ 15 * T := by omega
  calc 4 * (x.size + y.size + 1) ^ 2 ≤ 4 * (15 * T) ^ 2 := by gcongr
    _ = 900 * T ^ 2 := by ring

theorem pow_lt_pow7 {k T : ℕ} (h : k < 7 * T) : 2 ^ k < 2 ^ (7 * T) :=
  Nat.pow_lt_pow_right (by norm_num) h

/-- The flag point is a Gaussian rational with denominators dividing `2^s` and modulus at most
`4d`. -/
theorem flagZ_bd {s d : ℕ} (hd : 1 ≤ d) : Bd (2 ^ s) (4 * d) (flagZ s d) := by
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2 ^ flagH d := ⟨_, rfl⟩
  have hH1 : d ≤ H := hH ▸ le_two_pow_flagH d
  have hH2 : H < 2 * d := hH ▸ two_pow_flagH_lt hd
  set Yn := Nat.sqrt (H * (4 * d - H) * 4 ^ s) with hYn
  have hre : (flagZ s d).re = ((2 * d - H : ℕ) : ℚ) := by rw [flagZ, hH]
  have him : (flagZ s d).im = ((Yn : ℕ) : ℚ) / 2 ^ s := by rw [flagZ, hYn, hH]
  have hX : H * (4 * d - H) ≤ (2 * d) * (2 * d) := by
    zify [show H ≤ 4 * d by omega]
    nlinarith
  have hY : Yn ≤ 2 * d * 2 ^ s := by
    have e : (2 * d) * (2 * d) * 4 ^ s = (2 * d * 2 ^ s) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 s, pow_mul]; ring
    calc Yn ≤ Nat.sqrt ((2 * d) * (2 * d) * 4 ^ s) :=
          Nat.sqrt_le_sqrt (Nat.mul_le_mul_right _ hX)
      _ = 2 * d * 2 ^ s := by rw [e, Nat.sqrt_eq']
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hre]; simp
  · rw [him]
    have e : ((Yn : ℕ) : ℚ) / 2 ^ s = (((Yn : ℤ)) : ℚ) / ((2 ^ s : ℕ) : ℚ) := by push_cast; rfl
    rw [e]; exact den_intDiv_dvd _ _
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : (QC.toC (flagZ s d)).re = ((2 * d - H : ℕ) : ℝ) := by
      rw [show (QC.toC (flagZ s d)).re = (((flagZ s d).re : ℚ) : ℝ) from rfl, hre]; simp
    have h2 : (QC.toC (flagZ s d)).im = (Yn : ℝ) / 2 ^ s := by
      rw [show (QC.toC (flagZ s d)).im = (((flagZ s d).im : ℚ) : ℝ) from rfl, him]; push_cast; ring
    rw [h1, h2, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have k1 : ((2 * d - H : ℕ) : ℝ) ≤ 2 * d := by
      rw [Nat.cast_sub (by omega)]; push_cast; have : (0 : ℝ) ≤ H := by positivity
      linarith
    have k2 : (Yn : ℝ) / 2 ^ s ≤ 2 * d := by
      rw [div_le_iff₀ (by positivity)]; exact_mod_cast hY
    linarith

/-- The size of the numbers of the angle search for the flag point. -/
theorem zof_flag_le {d Q b T : ℕ} (hdQ : d ≤ Q) (hT : Nat.size Q + b + 8 ≤ T) :
    Zof (4 * d * 2 ^ b) (2 ^ (2 * b + 10) * 2 ^ ((2 * b + 12) * b)) ≤ 16 * T ^ 2 := by
  set s := 2 * b + 10 with hs
  set P := (2 * b + 12) * b with hP
  unfold Zof
  have hsz1 : (4 * d * 2 ^ b * (2 ^ s * 2 ^ P)).size ≤ Nat.size Q + 2 + b + s + P := by
    apply Nat.size_le.2
    have h1 : 4 * d < 4 * 2 ^ Nat.size Q := by
      have := lt_of_le_of_lt hdQ (Nat.lt_size_self Q); omega
    have hp : 0 < 2 ^ b * (2 ^ s * 2 ^ P) := by positivity
    calc 4 * d * 2 ^ b * (2 ^ s * 2 ^ P) = (4 * d) * (2 ^ b * (2 ^ s * 2 ^ P)) := by ring
      _ < (4 * 2 ^ Nat.size Q) * (2 ^ b * (2 ^ s * 2 ^ P)) := Nat.mul_lt_mul_of_pos_right h1 hp
      _ = 2 ^ (Nat.size Q + 2 + b + s + P) := by rw [pow_add, pow_add, pow_add, pow_add]; ring
  have hsz2 : (2 ^ s * 2 ^ P).size ≤ s + P + 1 := by
    apply Nat.size_le.2
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hb2 : P ≤ 2 * T ^ 2 := by
    calc P ≤ (2 * T) * T := by rw [hP]; exact Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * T ^ 2 := by ring
  have hT8 : 8 * T ≤ T ^ 2 := by
    calc 8 * T ≤ T * T := Nat.mul_le_mul_right T (by omega)
      _ = T ^ 2 := by ring
  omega

/-- The constant of the gate fields. -/
def cGate : ℕ := Dense.cAngW 16 2 1 + 300000

/-- **The cost of the flag residue**: for a length `d ≤ Q` and `T ≥ size Q + b + 8`, at most
`cGate T⁵` operations. -/
theorem flagResC_cost {b d Q T : ℕ} (hdQ : d ≤ Q) (hT : Nat.size Q + b + 8 ≤ T) :
    (flagResC b d).cost ≤ Dense.cAngW 16 2 1 * T ^ 5 + 200000 * T ^ 3 := by
  have hT1 : 1 ≤ T := by omega
  have hQ : Q < 2 ^ T := lt_of_lt_of_le (Nat.lt_size_self Q)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdT : d < 2 ^ T := lt_of_le_of_lt hdQ hQ
  have h7 : ∀ k, k ≤ 6 * T → 2 ^ k < 2 ^ (7 * T) := fun k hk => pow_lt_pow7 (by omega)
  have hT3 : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right hT1 (by norm_num)
  have hT5 : T ^ 3 ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
  unfold flagResC
  split_ifs with hd0
  · subst hd0
    have : cN 0 1 = 16 := by decide
    simp only [this]
    have : 1 ≤ T ^ 3 := Nat.one_le_pow _ _ hT1
    omega
  · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
    set H := 2 ^ flagH d with hH
    have hH1 : d ≤ H := le_two_pow_flagH d
    have hH2 : H < 2 * d := two_pow_flagH_lt hd
    set s := 2 * b + 10 with hs
    -- every number is below `2^{7T}`
    have hd7 : d < 2 ^ (7 * T) := lt_of_lt_of_le hdT (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2T : 2 ^ T * 2 ^ T = 2 ^ (2 * T) := by rw [← pow_add]; ring_nf
    have h4d : 4 * d < 2 ^ (7 * T) := by
      have : 4 * d < 4 * 2 ^ T := by omega
      have h4 : 4 * 2 ^ T = 2 ^ (T + 2) := by rw [pow_add]; ring
      exact lt_of_lt_of_le (this.trans_eq h4) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hH7 : H < 2 ^ (7 * T) := lt_of_lt_of_le (by omega) h4d.le
    have hX : H * (4 * d - H) < 2 ^ (3 * T) := by
      have e1 : H * (4 * d - H) ≤ (4 * d) * (4 * d) := Nat.mul_le_mul (by omega) (by omega)
      have e2 : (4 * d) * (4 * d) < 2 ^ (T + 2) * 2 ^ (T + 2) := by
        have : 4 * d < 2 ^ (T + 2) := by rw [pow_add]; omega
        exact Nat.mul_lt_mul'' this this
      have e3 : 2 ^ (T + 2) * 2 ^ (T + 2) ≤ 2 ^ (3 * T) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h4s : 4 ^ s < 2 ^ (4 * T) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    set m := H * (4 * d - H) * 4 ^ s with hm
    have hm7 : m < 2 ^ (7 * T) := by
      have : m < 2 ^ (3 * T) * 2 ^ (4 * T) := Nat.mul_lt_mul'' hX h4s
      rw [← pow_add] at this
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hX7 : H * (4 * d - H) < 2 ^ (7 * T) :=
      lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h4s7 : 4 ^ s < 2 ^ (7 * T) :=
      lt_of_lt_of_le h4s (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h17 : 1 < 2 ^ (7 * T) := Nat.one_lt_two_pow (by omega)
    have h47 : 4 < 2 ^ (7 * T) := by
      have : 2 ^ 3 ≤ 2 ^ (7 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    -- the charges
    have c1 : cN d 1 ≤ 900 * T ^ 2 := cN_le_T hT1 hd7 h17
    have c2 : (flagHC d).cost ≤ 900 * T ^ 2 + 2 * (T + 1) * (900 * T ^ 2) := by
      have k1 : cN d 2 ≤ 900 * T ^ 2 := cN_le_T hT1 hd7 (by omega)
      have k2 : Nat.size d + 1 ≤ T + 1 := by have := Nat.size_le.2 hdT; omega
      simp only [flagHC]
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 k2) k1
      omega
    have c3 : cN 1 H ≤ 900 * T ^ 2 := cN_le_T hT1 h17 hH7
    have c4 : cN d 4 ≤ 900 * T ^ 2 := cN_le_T hT1 hd7 h47
    have c5 : cN (4 * d) H ≤ 900 * T ^ 2 := cN_le_T hT1 h4d hH7
    have c6 : cN H (4 * d) ≤ 900 * T ^ 2 := cN_le_T hT1 hH7 h4d
    have c7 : cN (H * (4 * d - H)) (4 ^ s) ≤ 900 * T ^ 2 := cN_le_T hT1 hX7 h4s7
    have c8 : (isqrtC m).cost ≤ 7 * T * (3 * (4 * (33 * T) ^ 2)) := by
      refine (isqrtC_cost m).trans (Nat.mul_le_mul (Nat.size_le.2 hm7) ?_)
      unfold isqrtStepB cN
      have hb : 4 * m * m + 2 * m < 2 ^ (16 * T) := by
        have e1 : 4 * m * m + 2 * m ≤ 8 * (m * m) := by nlinarith
        have e2 : m * m < 2 ^ (7 * T) * 2 ^ (7 * T) := Nat.mul_lt_mul'' hm7 hm7
        have e3 : 8 * (2 ^ (7 * T) * 2 ^ (7 * T)) ≤ 2 ^ (16 * T) := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have := Nat.size_le.2 hb
      have k : (4 * m * m + 2 * m).size + (4 * m * m + 2 * m).size + 1 ≤ 33 * T := by omega
      have := Nat.pow_le_pow_left k 2
      omega
    have c9 : cQ ((Nat.sqrt m : ℕ) : ℚ) (2 ^ s) ≤ 900 * T ^ 2 := by
      have hs1 : szQ ((Nat.sqrt m : ℕ) : ℚ) ≤ 7 * T + 1 := by
        rw [szQ_natCast]
        have := Nat.size_le.2 (lt_of_le_of_lt (Nat.sqrt_le_self m) hm7)
        omega
      have hs2 : szQ ((2 : ℚ) ^ s) ≤ 7 * T + 1 := by
        have e : ((2 : ℚ) ^ s) = ((2 ^ s : ℕ) : ℚ) := by push_cast; ring
        rw [e, szQ_natCast]
        have := Nat.size_le.2 (show 2 ^ s < 2 ^ (7 * T) from h7 s (by omega))
        omega
      unfold cQ
      have k : szQ ((Nat.sqrt m : ℕ) : ℚ) + szQ ((2 : ℚ) ^ s) + 1 ≤ 15 * T := by omega
      have := Nat.pow_le_pow_left k 2
      nlinarith
    have c10 : (angleIdxC (2 * b + 12) b (flagZ s d)).cost ≤ Dense.cAngW 16 2 1 * T ^ 5 := by
      refine (angleIdxC_cost (Dz := 2 ^ s) (Mz := 4 * d) (by omega) (by positivity) (by omega)
        (by have := flagZ_bd (s := s) hd; push_cast at this ⊢; exact this)).trans ?_
      exact Dense.angCost_le_W hT1 (by omega) (by omega) (zof_flag_le hdQ hT)
    -- the total
    simp only
    have hsum : cN d 1 + (flagHC d).cost + cN 1 H + 2 * cN d 4 + 2 * cN (4 * d) H + cN H (4 * d) +
        cN (H * (4 * d - H)) (4 ^ s) + (isqrtC m).cost + cQ ((Nat.sqrt m : ℕ) : ℚ) (2 ^ s) ≤
        200000 * T ^ 3 := by
      have k1 : 2 * (T + 1) * (900 * T ^ 2) = 1800 * T ^ 3 + 1800 * T ^ 2 := by ring
      have k2 : 7 * T * (3 * (4 * (33 * T) ^ 2)) = 91476 * T ^ 3 := by ring
      rw [k1] at c2
      rw [k2] at c8
      linarith only [c1, c2, c3, c4, c5, c6, c7, c8, c9, hT3]
    linarith only [hsum, c10]

/-- **The cost of a complete record word**: at most `cGate T⁵` operations for
`T = K₂ + Kh + b + size Q + size B + 8`. -/
theorem gRecC_cost (K₂ Q B Kh b : ℕ) (w : Fin K₂ → ZMod 2) :
    (gRecC K₂ Q B Kh b w).cost ≤
      cGate * (K₂ + Kh + b + Nat.size Q + Nat.size B + 8) ^ 5 := by
  set T := K₂ + Kh + b + Nat.size Q + Nat.size B + 8 with hT
  have hT1 : 1 ≤ T := by omega
  have hT3 : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right hT1 (by norm_num)
  have hT5 : T ^ 3 ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
  set d := dNum K₂ Q B w with hd
  have hdQ : d ≤ Q := Nat.lt_succ_iff.1 (Nat.mod_lt _ (Nat.succ_pos Q))
  have hf := flagResC_cost (b := b) (T := T) hdQ (by omega)
  have hlt : ∀ k, k ≤ T → 2 ^ k < 2 ^ (7 * T) := fun k hk => pow_lt_pow7 (by omega)
  have hv : bitsNat w < 2 ^ (7 * T) :=
    lt_of_lt_of_le (bitsNat_lt w) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hB : B < 2 ^ (7 * T) := lt_of_lt_of_le (Nat.lt_size_self B)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hQ1 : Q + 1 < 2 ^ (7 * T) := by
    have h1 := Nat.lt_size_self Q
    have h2 : 2 * 2 ^ Nat.size Q ≤ 2 ^ (7 * T) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hdT : d < 2 ^ (7 * T) := lt_of_le_of_lt hdQ (by omega)
  have h17 : 2 < 2 ^ (7 * T) := by
    have : 2 ^ 2 ≤ 2 ^ (7 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have c1 : bitsNatCost K₂ ≤ 2 * T * (900 * T ^ 2) := by
    unfold bitsNatCost
    exact Nat.mul_le_mul (by omega) (cN_le_T hT1 (hlt K₂ (by omega)) h17)
  have c2 : cN (bitsNat w) B ≤ 900 * T ^ 2 := cN_le_T hT1 hv hB
  have c3 : cN (bitsNat w / B) (Q + 1) ≤ 900 * T ^ 2 :=
    cN_le_T hT1 (lt_of_le_of_lt (Nat.div_le_self _ _) hv) hQ1
  have c4 : (flagHC d).cost ≤ 900 * T ^ 2 + 2 * (T + 1) * (900 * T ^ 2) := by
    have k1 : cN d 2 ≤ 900 * T ^ 2 := cN_le_T hT1 hdT h17
    have k0 : cN d 1 ≤ 900 * T ^ 2 := cN_le_T hT1 hdT (by omega)
    have k2 : Nat.size d + 1 ≤ T + 1 := by
      have := Nat.size_le_size hdQ; omega
    simp only [flagHC]
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 k2) k1
    omega
  have c5 : natBitsCost Kh (flagH d) ≤ 2 * T * (900 * T ^ 2) := by
    unfold natBitsCost
    have hh : flagH d < 2 ^ (7 * T) := by
      have := flagH_le (le_of_lt (lt_of_le_of_lt hdQ (Nat.lt_size_self Q)))
      exact lt_of_le_of_lt (le_trans this (Nat.lt_two_pow_self).le) (hlt _ (by omega))
    exact Nat.mul_le_mul (by omega) (cN_le_T hT1 hh h17)
  have c6 : natBitsCost b (flagRes b d) ≤ 2 * T * (900 * T ^ 2) := by
    unfold natBitsCost
    exact Nat.mul_le_mul (by omega)
      (cN_le_T hT1 ((flagRes_lt b d).trans (hlt b (by omega))) h17)
  simp only [gRecC, gateFieldsC]
  rw [← hd]
  have k : 2 * (T + 1) * (900 * T ^ 2) ≤ 3600 * T ^ 3 := by nlinarith
  have k' : 2 * T * (900 * T ^ 2) = 1800 * T ^ 3 := by ring
  unfold cGate
  nlinarith

end GateBound

/-! ### The counted oracle bits with complete records -/

namespace Dense

variable (D e : ℕ) [NeZero D]

/-- The size parameter of the gate fields of the dense oracle. -/
def TG : ℕ := K₂ D e + Kh D e + bF e + Nat.size (Qn D e) + Nat.size (Bn e) + 8

/-- **The counted oracle bit with complete records** at the address `a = (w, (t, r))`: the
counted word of `DenseState.lean` at the register without the gate fields, its complete word, and
the parity with the mask. -/
def bitXC (y : Fin D → QC) (a : CAddr Bool (K₁ D + (K₂ D e + Kx D e)) (RegX D e)) :
    Cnt (ZMod 2) :=
  match a.2.1 with
  | none => ⟨0, 0⟩
  | some t =>
    ⟨dot (gWordC (K₁ D) (K₂ D e) (Qn D e) (Bn e) (Kh D e) (bF e)
        (wordC D e y (totC D y).val t (projReg D e a.2.2)).val).val a.1,
      (totC D y).cost + (wordC D e y (totC D y).val t (projReg D e a.2.2)).cost +
        (gWordC (K₁ D) (K₂ D e) (Qn D e) (Bn e) (Kh D e) (bF e)
          (wordC D e y (totC D y).val t (projReg D e a.2.2)).val).cost +
        2 * (K₁ D + (K₂ D e + Kx D e)) * cN 1 1⟩

/-- **The counted bit is the oracle bit with complete records.** -/
theorem bitXC_val (y : Fin D → QC) (a : CAddr Bool (K₁ D + (K₂ D e + Kx D e)) (RegX D e)) :
    (bitXC D e y a).val = oracleX D e y a := by
  obtain ⟨w, ot, r⟩ := a
  cases ot with
  | none => simp [bitXC, oracleX, tagOracle, wordFn, tagWord, dot]
  | some t =>
    simp only [bitXC, oracleX, tagOracle, wordFn, tagWord, wordsX, Cnt.val_mk, totC_val, wordC_val,
      gWordC_val]

/-- **The cost of a bit with complete records**: the cost of a bit of `DenseState.lean`
(`cDense D W⁵`) plus the gate fields (`cGate TG⁵`) and the longer parity. -/
theorem bitXC_cost_le (y : Fin D → QC) (bi : ℕ) (hy : ∀ x, Bd (2 ^ bi) 2 (y x))
    (a : CAddr Bool (K₁ D + (K₂ D e + Kx D e)) (RegX D e)) :
    (bitXC D e y a).cost ≤ cDense * D * (Nat.clog 2 D + e + bi + 1) ^ 5 +
      cGate * TG D e ^ 5 + 2 * Kx D e * cN 1 1 := by
  obtain ⟨w, ot, r⟩ := a
  cases ot with
  | none => simp [bitXC]
  | some t =>
    have h1 := bitC_cost_le D e y bi hy (0, (some t, projReg D e r))
    have h2 := gRecC_cost (K₂ D e) (Qn D e) (Bn e) (Kh D e) (bF e)
      (splitR (wordC D e y (totC D y).val t (projReg D e r)).val)
    simp only [bitC] at h1
    simp only [bitXC, gWordC]
    rw [← TG] at h2
    have e1 : 2 * (K₁ D + (K₂ D e + Kx D e)) * cN 1 1 =
        2 * (K₁ D + K₂ D e) * cN 1 1 + 2 * Kx D e * cN 1 1 := by ring
    omega

end Dense

namespace Prm

variable (n p : ℕ)

/-- The address of `oracleBit` read off an address of `oracleBitX`: the mask bits of the record
words and the address number (the mask bits of the gate fields are dropped). -/
def projA (a : Fin (widthX n p) → ZMod 2) : Fin (width n p) → ZMod 2 :=
  Fin.append
    (Fin.append (splitL fun i : Fin (K₁ n p + (K₂ n p + Kx n p)) => a (Fin.castAdd _ i))
      (splitL (splitR fun i : Fin (K₁ n p + (K₂ n p + Kx n p)) => a (Fin.castAdd _ i))))
    fun i : Fin (addrW (J n) (2 ^ n) (cRTop n p)) => a (Fin.natAdd _ i)

/-- **The counted oracle bit with complete records**: the counted bit of `BitCost.lean` with the
complete word of the path word. -/
def oracleBitXC (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (a : Fin (widthX n p) → ZMod 2) : Cnt (ZMod 2) :=
  let vC := addrNumC n p (projA n p a)
  let v := vC.val
  let top := vC.cost + cN (2 ^ n) (cRTop n p) +
    cN v (2 ^ n * cRTop n p) + cN (J n + 1) 8 + cN (v / (2 ^ n * cRTop n p)) ((J n + 1) * 8)
  if h : v / (2 ^ n * cRTop n p) < (J n + 1) * 8 then
    let r := pathC n p (J n) (toTopQ n (inQC n p Uin))
      (Enum.equiv.symm ⟨v / (2 ^ n * cRTop n p), h⟩) (v % cRTop n p)
    let g := gWordC (K₁ n p) (K₂ n p) (Q n p) (B n p) (Kh n p) (bF n p) r.val
    ⟨dot g.val fun i : Fin (K₁ n p + (K₂ n p + Kx n p)) => a (Fin.castAdd _ i),
      top + CEnum.dcost (Fin (J n + 1) × Fin 8) (v / (2 ^ n * cRTop n p)) + cN v (cRTop n p) +
        r.cost + 2 * (K₁ n p + K₂ n p) * cN 1 1 + g.cost + 2 * Kx n p * cN 1 1⟩
  else ⟨0, top⟩

theorem projA_num (a : Fin (widthX n p) → ZMod 2) :
    (fun i : Fin (addrW (J n) (2 ^ n) (cRTop n p)) => projA n p a (Fin.natAdd _ i)) =
      fun i => a (Fin.natAdd _ i) := by
  funext i; simp [projA]

/-- **The counted bit is the oracle bit with complete records.** -/
theorem oracleBitXC_val (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (a : Fin (widthX n p) → ZMod 2) : (oracleBitXC n p Uin a).val = oracleBitX n p Uin a := by
  unfold oracleBitXC oracleBitX oracleOutX oracleN WTopX WTop qEval
  dsimp only
  rw [addrNumC_val, projA_num]
  split_ifs with h
  · rw [Cnt.val_mk, gWordC_val, pathC_val]
  · exact Cnt.val_mk _ _

/-- The size parameter of the gate fields of the equal-register construction. -/
def TG : ℕ := K₂ n p + Kh n p + bF n p + Nat.size (Q n p) + Nat.size (B n p) + 8

theorem TG_le : TG n p ≤ 8 * Tb n p := by
  obtain ⟨_, _, hD, _, _, hK₁, hK₂, _, hQ, _⟩ := params_le n p
  have hTb := Tb_ge n p
  have hKh : Kh n p ≤ qQ n p + 1 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hB : Nat.size (B n p) = D n p + 4 := by rw [B, Nat.size_pow]
  unfold TG bF
  unfold qQ at hKh
  omega

/-- **The cost of a bit with complete records**: the cost of a bit of `BitCost.lean` plus
`cGate TG⁵` for the gate fields and the longer parity. -/
theorem oracleBitXC_cost (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (a : Fin (widthX n p) → ZMod 2) :
    (oracleBitXC n p Uin a).cost ≤
      (oracleBitC n p Uin (projA n p a)).cost + cGate * TG n p ^ 5 + 2 * Kx n p * cN 1 1 := by
  unfold oracleBitXC oracleBitC
  dsimp only
  split_ifs with h
  · simp only [gWordC]
    have h2 := gRecC_cost (K₂ n p) (Q n p) (B n p) (Kh n p) (bF n p)
      (splitR (pathC n p (J n) (toTopQ n (inQC n p Uin))
        (Enum.equiv.symm ⟨(addrNumC n p (projA n p a)).val / (2 ^ n * cRTop n p), h⟩)
        ((addrNumC n p (projA n p a)).val % cRTop n p)).val)
    rw [← TG] at h2
    omega
  · omega

/-- The constant of a bit with complete records. -/
def cBitX : ℕ := cBit + cGate * 16000 ^ 5 + 72 * 16000

/-- **The bit cost of the oracle with complete records**: `O(2^{4n} (n + p + 1)^8)` per bit, as
for `oracleBit`. -/
theorem oracleBitXC_cost_le (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ inExp n p)
    (a : Fin (widthX n p) → ZMod 2) :
    (oracleBitXC n p Uin a).cost ≤ cBitX * (2 ^ n) ^ 4 * (n + p + 1) ^ 8 := by
  have h1 := oracleBitXC_cost n p Uin a
  have h2 := oracleBitC_cost_le n p U Uin hU (projA n p a)
  have hTG := TG_le n p
  have hTb : Tb n p = 2000 * (n + p + 1) := rfl
  set t := n + p + 1 with ht
  have ht1 : 1 ≤ t := by omega
  have hN : 1 ≤ (2 ^ n) ^ 4 := Nat.one_le_pow _ _ (Nat.two_pow_pos n)
  have h58 : t ^ 5 ≤ t ^ 8 := Nat.pow_le_pow_right ht1 (by norm_num)
  have h18 : t ≤ t ^ 8 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 8 := Nat.pow_le_pow_right ht1 (by norm_num)
  have hG : cGate * TG n p ^ 5 ≤ cGate * 16000 ^ 5 * t ^ 8 := by
    have : TG n p ^ 5 ≤ (16000 * t) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    calc cGate * TG n p ^ 5 ≤ cGate * (16000 * t) ^ 5 := Nat.mul_le_mul_left _ this
      _ = cGate * 16000 ^ 5 * t ^ 5 := by ring
      _ ≤ cGate * 16000 ^ 5 * t ^ 8 := Nat.mul_le_mul_left _ h58
  have hK : 2 * Kx n p * cN 1 1 ≤ 72 * 16000 * t ^ 8 := by
    have hc : cN 1 1 = 36 := by decide
    have hKx : Kx n p ≤ TG n p := by unfold TG Kx; omega
    rw [hc]
    calc 2 * Kx n p * 36 ≤ 72 * (16000 * t) := by omega
      _ = 72 * 16000 * t := by ring
      _ ≤ 72 * 16000 * t ^ 8 := Nat.mul_le_mul_left _ h18
  have e : cBitX * (2 ^ n) ^ 4 * t ^ 8 = cBit * (2 ^ n) ^ 4 * t ^ 8 +
      cGate * 16000 ^ 5 * t ^ 8 * (2 ^ n) ^ 4 + 72 * 16000 * t ^ 8 * (2 ^ n) ^ 4 := by
    unfold cBitX; ring
  rw [e]
  have k1 : cGate * 16000 ^ 5 * t ^ 8 ≤ cGate * 16000 ^ 5 * t ^ 8 * (2 ^ n) ^ 4 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have k2 : 72 * 16000 * t ^ 8 ≤ 72 * 16000 * t ^ 8 * (2 ^ n) ^ 4 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  omega

end Prm

end LinearQuerySynthesis
