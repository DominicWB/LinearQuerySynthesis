/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Build

/-!
# Block G, the polylogarithmic regime: `Spec_G_regime`

The polylogarithmic regime in Theorem F.1: "for `h, b_λ, log(1/δ)` polylogarithmic in `d` and
polylogarithmic phase-evaluation cost at the chosen precision, the non-Clifford count and workspace
are `Õ(d)` and the classical storage is `Õ(d²)`".

The argument, with `d = k + s` and `L' = log₂(d+1) + log₂(1/ε) + 1 ≥ 1`:

* In the regime, `B_λ = 1 + b_λ + log₂(k+1) + log₂(1/δ)` is at most a polynomial in `L'`; hence so
  are `L = log₂(d+1) + log₂(B_λ+1) + log₂(1/ε)`, the precision `P = c₀(⌈L⌉+1)`, the number of
  Neumann steps `t = c₀(P+1)`, the number of rounds `q = ⌈8√B_λ⌉`, `log₂(1/ξ)`, the kit sizes of
  `MulAddCircuits` and `FlagRotCircuits`, `C_Z`, the phase scratch, `m = ⌈log₂ k⌉` and
  `⌈log₂(d+1)⌉` (polynomially many bits, logarithmically many Neumann terms).
  All of them are dominated by one function `Z`, and `Z ≤ A L'^e` (`pb_Z`).
* Every term of the count `tmplCount` is `(k + s)` times a polynomial in these
  quantities: the factors that are not polylogarithmic are `k`, `s` and `2^m ≤ 2k`, and each term
  has at most one of them (`count_le`: `tmplCount ≤ 130 d Z³`).
* The width `b + 2m + |Work|` is `(k + s)` times a polynomial (`width_le`), the stored data
  `|ColMem|` is `(k + s)²` times a polynomial (`storage_le`).

`PolyB S X f` is the domination `f ≤ A · X^e` on `S` with `A, e` independent of the point; it is
closed under sums, products of nonnegative functions and powers.
-/

namespace LinearQuerySynthesis

namespace Sec6

namespace Col

open Gates

namespace GRegime

/-! ### Polynomial domination -/

section PolyB

variable {ι : Type*} {S : Set ι} {X : ι → ℝ}

/-- `f ≤ A · X^e` on `S`, the constants `A, e` independent of the point. -/
def PolyB (S : Set ι) (X f : ι → ℝ) : Prop :=
  ∃ A : ℝ, ∃ e : ℕ, ∀ i ∈ S, f i ≤ A * X i ^ e

theorem PolyB.of_le {f g : ι → ℝ} (hg : PolyB S X g) (h : ∀ i ∈ S, f i ≤ g i) :
    PolyB S X f := by
  obtain ⟨A, e, hA⟩ := hg
  exact ⟨A, e, fun i hi => (h i hi).trans (hA i hi)⟩

theorem PolyB.monom (a : ℝ) (n : ℕ) : PolyB S X (fun i => a * X i ^ n) :=
  ⟨a, n, fun _ _ => le_rfl⟩

theorem PolyB.const (a : ℝ) : PolyB S X (fun _ => a) :=
  ⟨a, 0, fun _ _ => by rw [pow_zero, mul_one]⟩

theorem PolyB.add (hX : ∀ i ∈ S, 1 ≤ X i) {f g : ι → ℝ} (hf : PolyB S X f)
    (hg : PolyB S X g) : PolyB S X (fun i => f i + g i) := by
  obtain ⟨A, e, hA⟩ := hf
  obtain ⟨B, e', hB⟩ := hg
  refine ⟨|A| + |B|, e + e', fun i hi => ?_⟩
  have hX0 : 0 ≤ X i := zero_le_one.trans (hX i hi)
  have h1 : X i ^ e ≤ X i ^ (e + e') := pow_le_pow_right₀ (hX i hi) (Nat.le_add_right e e')
  have h2 : X i ^ e' ≤ X i ^ (e + e') := pow_le_pow_right₀ (hX i hi) (Nat.le_add_left e' e)
  calc f i + g i ≤ A * X i ^ e + B * X i ^ e' := add_le_add (hA i hi) (hB i hi)
    _ ≤ |A| * X i ^ e + |B| * X i ^ e' :=
        add_le_add (mul_le_mul_of_nonneg_right (le_abs_self A) (pow_nonneg hX0 e))
          (mul_le_mul_of_nonneg_right (le_abs_self B) (pow_nonneg hX0 e'))
    _ ≤ |A| * X i ^ (e + e') + |B| * X i ^ (e + e') :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg A))
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg B))
    _ = (|A| + |B|) * X i ^ (e + e') := by ring

theorem PolyB.mul {f g : ι → ℝ} (hf0 : ∀ i ∈ S, 0 ≤ f i) (hg0 : ∀ i ∈ S, 0 ≤ g i)
    (hf : PolyB S X f) (hg : PolyB S X g) : PolyB S X (fun i => f i * g i) := by
  obtain ⟨A, e, hA⟩ := hf
  obtain ⟨B, e', hB⟩ := hg
  refine ⟨A * B, e + e', fun i hi => ?_⟩
  calc f i * g i ≤ (A * X i ^ e) * (B * X i ^ e') :=
        mul_le_mul (hA i hi) (hB i hi) (hg0 i hi) ((hf0 i hi).trans (hA i hi))
    _ = A * B * X i ^ (e + e') := by ring

theorem PolyB.const_mul {f : ι → ℝ} (hf : PolyB S X f) {a : ℝ} (ha : 0 ≤ a) :
    PolyB S X (fun i => a * f i) := by
  obtain ⟨A, e, hA⟩ := hf
  refine ⟨a * A, e, fun i hi => ?_⟩
  calc a * f i ≤ a * (A * X i ^ e) := mul_le_mul_of_nonneg_left (hA i hi) ha
    _ = a * A * X i ^ e := by ring

theorem PolyB.pow {f : ι → ℝ} (hf0 : ∀ i ∈ S, 0 ≤ f i) (hf : PolyB S X f) (n : ℕ) :
    PolyB S X (fun i => f i ^ n) := by
  induction n with
  | zero => exact (PolyB.const 1).of_le fun i _ => (pow_zero (f i)).le
  | succ n ih =>
    exact (PolyB.mul (fun i hi => pow_nonneg (hf0 i hi) n) hf0 ih hf).of_le
      fun i _ => (pow_succ (f i) n).le

theorem PolyB.exists_nonneg (hX : ∀ i ∈ S, 1 ≤ X i) {f : ι → ℝ} (hf : PolyB S X f) :
    ∃ A : ℝ, ∃ e : ℕ, 0 ≤ A ∧ ∀ i ∈ S, f i ≤ A * X i ^ e := by
  obtain ⟨A, e, hA⟩ := hf
  exact ⟨|A|, e, abs_nonneg A, fun i hi => (hA i hi).trans
    (mul_le_mul_of_nonneg_right (le_abs_self A) (pow_nonneg (zero_le_one.trans (hX i hi)) e))⟩

end PolyB

/-! ### Scalar facts -/

theorem lg_nonneg (k s : ℕ) : 0 ≤ Real.logb 2 ((k + s : ℝ) + 1) :=
  Real.logb_nonneg one_lt_two (le_add_of_nonneg_left (by positivity))

theorem logb_inv_nonneg {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : 0 ≤ Real.logb 2 (1 / ε) :=
  Real.logb_nonneg one_lt_two (one_le_one_div h0 h1)

theorem logb_le_inv_mul {x : ℝ} (hx : 0 ≤ x) : Real.logb 2 x ≤ (Real.log 2)⁻¹ * x := by
  rw [Real.logb, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self hx)
    (inv_nonneg.2 (Real.log_nonneg one_le_two))

theorem clog_le (n : ℕ) : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := by
  have h := Real.natCeil_logb_natCast 2 n
  rw [Nat.cast_ofNat] at h
  rw [← h]
  refine (Nat.ceil_lt_add_one ?_).le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Real.logb_nonneg one_lt_two (by exact_mod_cast hn)

theorem two_pow_clog_le {k : ℕ} (hk : 1 ≤ k) : 2 ^ Nat.clog 2 k ≤ 2 * k := by
  rcases Nat.lt_or_ge 1 k with h | h
  · have h1 := Nat.pow_pred_clog_lt_self one_lt_two h
    have h2 : 0 < Nat.clog 2 k := Nat.clog_pos one_lt_two h
    calc 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k).pred := by
          rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h2]
      _ ≤ 2 * k := by omega
  · obtain rfl : k = 1 := by omega
    simp [Nat.clog_one_right]

/-! ### The three counts as polynomials in `d` and a dominating `Z` -/

/-- **The count**: every term of `tmplCount` has one factor among `k`, `s`,
`2^m ≤ 2k`, `C_Z s`, and otherwise polylogarithmic factors, so `tmplCount ≤ 130 d Z³`. -/
theorem count_le {k s h m P t q mulC rotC phC : ℕ} {d Z : ℝ} (hd : 1 ≤ d) (hZ : 1 ≤ Z)
    (hk : (k : ℝ) ≤ d) (hs : (s : ℝ) ≤ d) (hM : (2 : ℝ) ^ m ≤ 2 * d)
    (hph : (phC : ℝ) ≤ d * Z) (hh : (h : ℝ) ≤ Z) (hE : (mcxC m : ℝ) ≤ Z)
    (hW : 2 * (P : ℝ) + 2 ≤ Z) (ht : (t : ℝ) ≤ Z) (hq : (q : ℝ) ≤ Z) (hmu : (mulC : ℝ) ≤ Z)
    (hrot : (rotC : ℝ) ≤ Z) :
    (tmplCount k s h m P t q mulC rotC phC : ℝ) ≤ 130 * d * Z ^ 3 := by
  obtain ⟨D, rfl⟩ : ∃ D : ℝ, d = |D| := ⟨d, (abs_of_nonneg (by linarith)).symm⟩
  obtain ⟨Y, rfl⟩ : ∃ Y : ℝ, Z = |Y| := ⟨Z, (abs_of_nonneg (by linarith)).symm⟩
  simp only [tmplCount]
  push_cast
  calc _ ≤ 2 * (|D| * (2 * |Y|) + |D| * |Y| + (|Y| * (|D| + 2 * (|Y| * |D|)) + |D|) * |Y|) +
        (2 * (2 * |D| * (2 * |Y| + 2 * |Y|) + 2 * (2 * |D| * (2 * |Y|)) + |D| * |Y| + |Y|) +
            |Y| +
          |Y| * (2 * (2 * (2 * |D| * (2 * |Y| + 2 * |Y|) + 2 * (2 * |D| * (2 * |Y|)) +
                |D| * |Y| + |Y|) + |Y|) + |Y|) +
          2 * |D| * (2 * |Y|)) := by gcongr
    _ ≤ 130 * |D| * |Y| ^ 3 := by
      have p1 : |Y| ≤ |Y| ^ 3 := le_self_pow₀ hZ (by norm_num)
      have p2 : |Y| ^ 2 ≤ |Y| ^ 3 := pow_le_pow_right₀ hZ (by norm_num)
      have p3 : |Y| ^ 3 ≤ |D| * |Y| ^ 3 := le_mul_of_one_le_left (by positivity) hd
      have m1 := mul_le_mul_of_nonneg_left p1 (abs_nonneg D)
      have m2 := mul_le_mul_of_nonneg_left p2 (abs_nonneg D)
      linarith

/-- **The width**: the word registers number `(k + s)` times a polynomial (with `2^m ≤ 2k`), each
of `wl P` bits; the phase words, the ancillas and the kit scratch are polynomial. -/
theorem width_le {b s h m P t wM wR wP : ℕ} {d Z : ℝ} (hd : 1 ≤ d) (hZ : 1 ≤ Z)
    (hs : (s : ℝ) ≤ d) (hM : (2 : ℝ) ^ m ≤ 2 * d) (hb : (b : ℝ) ≤ Z) (hm : (m : ℝ) ≤ Z)
    (hW : 2 * (P : ℝ) + 2 ≤ Z) (hP : (P : ℝ) + 2 ≤ Z) (ht : (t : ℝ) ≤ Z) (hh : (h : ℝ) ≤ Z)
    (hwP : (wP : ℝ) ≤ Z) (hwM : (wM : ℝ) ≤ Z) (hwR : (wR : ℝ) ≤ Z) :
    ((b + 2 * m + Fintype.card (Work s h m P t wM wR wP) : ℕ) : ℝ) ≤ 50 * d * Z ^ 3 := by
  obtain ⟨D, rfl⟩ : ∃ D : ℝ, d = |D| := ⟨d, (abs_of_nonneg (by linarith)).symm⟩
  obtain ⟨Y, rfl⟩ : ∃ Y : ℝ, Z = |Y| := ⟨Z, (abs_of_nonneg (by linarith)).symm⟩
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit, Fintype.card_fun]
  push_cast
  calc _ ≤ |Y| + 2 * |Y| + (1 + (|Y| + 1 + ((|D| + (2 * |D| + (|D| + ((|Y| + 1) * |D| +
        (|Y| * |Y| + ((|Y| + 1) * |D| + (|D| + 4))))))) * (2 * |Y|) +
          (|D| * (2 * |Y|) + (|Y| + (|Y| + |Y|)))))) := by gcongr
    _ ≤ 50 * |D| * |Y| ^ 3 := by
      have p1 : |Y| ≤ |Y| ^ 3 := le_self_pow₀ hZ (by norm_num)
      have p2 : |Y| ^ 2 ≤ |Y| ^ 3 := pow_le_pow_right₀ hZ (by norm_num)
      have p3 : |Y| ^ 3 ≤ |D| * |Y| ^ 3 := le_mul_of_one_le_left (by positivity) hd
      have p4 : (1 : ℝ) ≤ |Y| ^ 3 := one_le_pow₀ hZ
      have m1 := mul_le_mul_of_nonneg_left p1 (abs_nonneg D)
      have m2 := mul_le_mul_of_nonneg_left p2 (abs_nonneg D)
      linarith

/-- **The storage**: the stored arrays `Ā, B̄, C, X, Yᴴ` have `(k + s)²` times a polynomial
entries, each of `2(P + 2)` bits, and the `2^m ≤ 2k` signs. -/
theorem storage_le {k s h m P : ℕ} {d Z : ℝ} (hd : 1 ≤ d) (hZ : 1 ≤ Z)
    (hk : (k : ℝ) ≤ d) (hs : (s : ℝ) ≤ d) (hh : (h : ℝ) ≤ d) (hM : (2 : ℝ) ^ m ≤ 2 * d)
    (hP : (P : ℝ) + 2 ≤ Z) :
    (Fintype.card (ColMem k s h m P) : ℝ) ≤ 16 * d ^ 2 * Z := by
  obtain ⟨D, rfl⟩ : ∃ D : ℝ, d = |D| := ⟨d, (abs_of_nonneg (by linarith)).symm⟩
  obtain ⟨Y, rfl⟩ : ∃ Y : ℝ, Z = |Y| := ⟨Z, (abs_of_nonneg (by linarith)).symm⟩
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_fun]
  push_cast
  calc _ ≤ (2 * |D| * |D| + (2 * |D| * |D| + (|D| * |D| + (|D| * |D| + |D| * |D|)))) *
        (2 * |Y|) + 2 * |D| := by gcongr
    _ ≤ 16 * |D| ^ 2 * |Y| := by
      have p1 : |D| ≤ |D| ^ 2 := le_self_pow₀ hd (by norm_num)
      have p2 : |D| ^ 2 ≤ |D| ^ 2 * |Y| := le_mul_of_one_le_right (by positivity) hZ
      nlinarith

/-! ### The regime as a set of points -/

/-- A point of the regime: the dimensions, the label length and the tolerances. -/
structure Pt where
  /-- The number `k` of columns. -/
  k : ℕ
  /-- The number `s` of auxiliary rows. -/
  s : ℕ
  /-- The label length `b_λ`. -/
  b : ℕ
  /-- The failure probability `δ`. -/
  δ : ℝ
  /-- The operator-norm error `ε`. -/
  ε : ℝ

/-- `L' = log₂(d+1) + log₂(1/ε) + 1`, `d = k + s`. -/
noncomputable def Pt.X (p : Pt) : ℝ :=
  Real.logb 2 ((p.k + p.s : ℝ) + 1) + Real.logb 2 (1 / p.ε) + 1

/-- The regime at a point: `k ≥ 1`, `0 < δ < 1/2`, `0 < ε ≤ 1`, and
`b_λ, log₂(1/δ) ≤ c (log₂(d+1) + 1)^c`. -/
def regS (c : ℕ) : Set Pt :=
  {p | 1 ≤ p.k ∧ 0 < p.δ ∧ p.δ < 1 / 2 ∧ 0 < p.ε ∧ p.ε ≤ 1 ∧
    (p.b : ℝ) ≤ c * (Real.logb 2 ((p.k + p.s : ℝ) + 1) + 1) ^ c ∧
    Real.logb 2 (1 / p.δ) ≤ c * (Real.logb 2 ((p.k + p.s : ℝ) + 1) + 1) ^ c}

/-! ### The dominating function -/

/-- `c (log₂(d+1) + 1)^c`, the regime bound of `h` and `b_λ`. -/
noncomputable def zh (c : ℕ) (p : Pt) : ℝ := c * (Real.logb 2 ((p.k + p.s : ℝ) + 1) + 1) ^ c

/-- `⌈log₂(d+1)⌉`, which bounds `m = ⌈log₂ k⌉`. -/
noncomputable def zcl (p : Pt) : ℝ := (Nat.clog 2 (p.k + p.s + 1) : ℝ)

/-- The working precision `P`. -/
noncomputable def zP (c₀ : ℕ) (p : Pt) : ℝ := (colP c₀ p.k p.s p.b p.δ p.ε : ℝ)

/-- The word length `wl P = 2P + 2`. -/
noncomputable def zW (c₀ : ℕ) (p : Pt) : ℝ := ((wl (colP c₀ p.k p.s p.b p.δ p.ε) : ℕ) : ℝ)

/-- The number of Neumann steps `t`. -/
noncomputable def zt (c₀ : ℕ) (p : Pt) : ℝ := (colT c₀ (colP c₀ p.k p.s p.b p.δ p.ε) : ℝ)

/-- The number of rounds `q`. -/
noncomputable def zq (p : Pt) : ℝ := (colQ p.b p.k p.δ : ℝ)

/-- `log₂(1/ξ)`. -/
noncomputable def zxi (p : Pt) : ℝ := Real.logb 2 (1 / colXi (colQ p.b p.k p.δ) p.ε)

/-- The bound `|c_M| (wl P + 1)^{e_M}` of the multiply–accumulate kit. -/
noncomputable def zmu (cM : ℝ) (eM c₀ : ℕ) (p : Pt) : ℝ := |cM| * (zW c₀ p + 1) ^ eM

/-- The bound `|c_R| (P + log₂(1/ξ) + 1)^{e_R}` of the rotation kit. -/
noncomputable def zrho (cR : ℝ) (eR c₀ : ℕ) (p : Pt) : ℝ := |cR| * (zP c₀ p + zxi p + 1) ^ eR

/-- The regime bound `c L'^c` of `C_Z`. -/
noncomputable def zcz (c : ℕ) (p : Pt) : ℝ := c * p.X ^ c

/-- The bound `3 K_Z (1 + b + ⌈log₂(d+1)⌉ + P)^{c_Z}` of the phase scratch. -/
noncomputable def zwp (KZ cZ c₀ : ℕ) (p : Pt) : ℝ := 3 * (KZ * (1 + p.b + zcl p + zP c₀ p) ^ cZ)

/-- The dominating function: the sum of the bounds above. -/
noncomputable def zZ (cM cR : ℝ) (eM eR c₀ c KZ cZ : ℕ) (p : Pt) : ℝ :=
  1 + zh c p + 2 * zcl p + zW c₀ p + zt c₀ p + zq p + zmu cM eM c₀ p + zrho cR eR c₀ p +
    zcz c p + zwp KZ cZ c₀ p

/-! ### Pointwise facts on the regime -/

section Points

variable {c : ℕ} {p : Pt}

theorem one_le_X (hp : p ∈ regS c) : 1 ≤ p.X := by
  obtain ⟨-, -, -, hε0, hε1, -, -⟩ := hp
  have := lg_nonneg p.k p.s
  have := logb_inv_nonneg hε0 hε1
  unfold Pt.X
  linarith

theorem lg_add_one_le_X (hp : p ∈ regS c) :
    Real.logb 2 ((p.k + p.s : ℝ) + 1) + 1 ≤ p.X := by
  obtain ⟨-, -, -, hε0, hε1, -, -⟩ := hp
  have := logb_inv_nonneg hε0 hε1
  unfold Pt.X
  linarith

theorem logb_inv_le_X (_hp : p ∈ regS c) : Real.logb 2 (1 / p.ε) ≤ p.X := by
  have := lg_nonneg p.k p.s
  unfold Pt.X
  linarith

theorem one_le_Blam' (hp : p ∈ regS c) : 1 ≤ Blam p.b p.k p.δ :=
  one_le_Blam p.b hp.2.1 (by linarith [hp.2.2.1])

theorem colL_nonneg (hp : p ∈ regS c) : 0 ≤ colL p.k p.s p.b p.δ p.ε := by
  have h1 := lg_nonneg p.k p.s
  have h2 : 0 ≤ Real.logb 2 (Blam p.b p.k p.δ + 1) :=
    Real.logb_nonneg one_lt_two (by linarith [one_le_Blam' hp])
  have h3 := logb_inv_nonneg hp.2.2.2.1 hp.2.2.2.2.1
  unfold colL
  linarith

theorem colP_le (c₀ : ℕ) (hp : p ∈ regS c) :
    (colP c₀ p.k p.s p.b p.δ p.ε : ℝ) ≤ c₀ * (colL p.k p.s p.b p.δ p.ε + 2) := by
  have := Nat.ceil_lt_add_one (colL_nonneg hp)
  unfold colP
  push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c₀)

theorem zq_le (hp : p ∈ regS c) : zq p ≤ 8 * Blam p.b p.k p.δ + 1 := by
  have hB := one_le_Blam' hp
  have hs : Real.sqrt (Blam p.b p.k p.δ) ≤ Blam p.b p.k p.δ :=
    (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
  have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 8 * Real.sqrt (Blam p.b p.k p.δ))
  unfold zq colQ
  linarith

theorem zxi_eq (hp : p ∈ regS c) :
    zxi p = Real.logb 2 (2 * (2 * zq p + 1)) + Real.logb 2 (1 / p.ε) := by
  have hε : 1 / p.ε ≠ 0 := (one_div_pos.2 hp.2.2.2.1).ne'
  unfold zxi zq colXi
  rw [one_div_div, div_eq_mul_one_div, Real.logb_mul (by positivity) hε]

theorem zxi_nonneg (hp : p ∈ regS c) : 0 ≤ zxi p := by
  rw [zxi_eq hp]
  have : (0 : ℝ) ≤ zq p := Nat.cast_nonneg _
  exact add_nonneg (Real.logb_nonneg one_lt_two (by linarith))
    (logb_inv_nonneg hp.2.2.2.1 hp.2.2.2.2.1)

theorem zxi_le (hp : p ∈ regS c) :
    zxi p ≤ (Real.log 2)⁻¹ * (2 * (2 * zq p + 1)) + 1 * p.X ^ 1 := by
  rw [zxi_eq hp, pow_one, one_mul]
  have : (0 : ℝ) ≤ zq p := Nat.cast_nonneg _
  exact add_le_add (logb_le_inv_mul (by positivity)) (logb_inv_le_X hp)

theorem zcl_le (hp : p ∈ regS c) : zcl p ≤ 1 * p.X ^ 1 := by
  have h1 := clog_le (p.k + p.s + 1)
  have h2 := lg_add_one_le_X hp
  push_cast at h1
  unfold zcl
  rw [pow_one, one_mul]
  linarith

theorem zh_nonneg (c : ℕ) (p : Pt) : 0 ≤ zh c p :=
  mul_nonneg (Nat.cast_nonneg c) (pow_nonneg (by linarith [lg_nonneg p.k p.s]) c)

theorem zcl_nonneg (p : Pt) : 0 ≤ zcl p := Nat.cast_nonneg _

theorem zP_nonneg (c₀ : ℕ) (p : Pt) : 0 ≤ zP c₀ p := Nat.cast_nonneg _

theorem zW_nonneg (c₀ : ℕ) (p : Pt) : 0 ≤ zW c₀ p := Nat.cast_nonneg _

end Points

/-! ### Polynomial bounds on the regime -/

section Bounds

theorem one_le_X' (c : ℕ) : ∀ p ∈ regS c, 1 ≤ Pt.X p := fun _ hp => one_le_X hp

theorem pb_zh (c : ℕ) : PolyB (regS c) Pt.X (zh c) :=
  (PolyB.monom (c : ℝ) c).of_le fun p hp =>
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [lg_nonneg p.k p.s]) (lg_add_one_le_X hp) c)
      (Nat.cast_nonneg c)

theorem pb_b (c : ℕ) : PolyB (regS c) Pt.X (fun p => (p.b : ℝ)) :=
  (pb_zh c).of_le fun _ hp => hp.2.2.2.2.2.1

theorem pb_ld (c : ℕ) : PolyB (regS c) Pt.X (fun p => Real.logb 2 (1 / p.δ)) :=
  (pb_zh c).of_le fun _ hp => hp.2.2.2.2.2.2

theorem pb_lk (c : ℕ) : PolyB (regS c) Pt.X (fun p => Real.logb 2 ((p.k : ℝ) + 1)) :=
  (PolyB.monom 1 1).of_le fun p hp => by
    have h1 : Real.logb 2 ((p.k : ℝ) + 1) ≤ Real.logb 2 ((p.k + p.s : ℝ) + 1) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity)
        (by linarith [(Nat.cast_nonneg p.s : (0 : ℝ) ≤ p.s)])
    have h2 := lg_add_one_le_X hp
    show _ ≤ 1 * p.X ^ 1
    rw [pow_one, one_mul]
    linarith

theorem pb_Blam (c : ℕ) : PolyB (regS c) Pt.X (fun p => Blam p.b p.k p.δ) :=
  ((((PolyB.const 1).add (one_le_X' c) (pb_b c)).add (one_le_X' c) (pb_lk c)).add
    (one_le_X' c) (pb_ld c)).of_le fun _ _ => le_of_eq rfl

theorem pb_lB (c : ℕ) :
    PolyB (regS c) Pt.X (fun p => Real.logb 2 (Blam p.b p.k p.δ + 1)) :=
  (((pb_Blam c).add (one_le_X' c) (PolyB.const 1)).const_mul
    (inv_nonneg.2 (Real.log_nonneg one_le_two))).of_le fun _ hp =>
      logb_le_inv_mul (by linarith [one_le_Blam' hp])

theorem pb_colL (c : ℕ) : PolyB (regS c) Pt.X (fun p => colL p.k p.s p.b p.δ p.ε) :=
  (((PolyB.monom 1 1).add (one_le_X' c) (pb_lB c)).add (one_le_X' c)
    (PolyB.monom 1 1)).of_le fun p hp => by
    have h1 := lg_add_one_le_X hp
    have h2 := logb_inv_le_X hp
    show colL _ _ _ _ _ ≤ 1 * p.X ^ 1 + Real.logb 2 (Blam p.b p.k p.δ + 1) + 1 * p.X ^ 1
    unfold colL
    rw [pow_one, one_mul]
    linarith

theorem pb_P (c₀ c : ℕ) : PolyB (regS c) Pt.X (zP c₀) :=
  (((pb_colL c).add (one_le_X' c) (PolyB.const 2)).const_mul (Nat.cast_nonneg c₀)).of_le
    fun _ hp => colP_le c₀ hp

theorem pb_W (c₀ c : ℕ) : PolyB (regS c) Pt.X (zW c₀) :=
  (((pb_P c₀ c).const_mul (by norm_num : (0 : ℝ) ≤ 2)).add (one_le_X' c)
    (PolyB.const 2)).of_le fun _ _ => le_of_eq (by unfold zW zP; push_cast; ring)

theorem pb_t (c₀ c : ℕ) : PolyB (regS c) Pt.X (zt c₀) :=
  (((pb_P c₀ c).add (one_le_X' c) (PolyB.const 1)).const_mul (Nat.cast_nonneg c₀)).of_le
    fun _ _ => le_of_eq (by unfold zt zP colT; push_cast; ring)

theorem pb_q (c : ℕ) : PolyB (regS c) Pt.X zq :=
  (((pb_Blam c).const_mul (by norm_num : (0 : ℝ) ≤ 8)).add (one_le_X' c)
    (PolyB.const 1)).of_le fun _ hp => zq_le hp

theorem pb_xi (c : ℕ) : PolyB (regS c) Pt.X zxi :=
  (((((pb_q c).const_mul (by norm_num : (0 : ℝ) ≤ 2)).add (one_le_X' c)
    (PolyB.const 1)).const_mul (by norm_num : (0 : ℝ) ≤ 2)).const_mul
      (inv_nonneg.2 (Real.log_nonneg one_le_two)) |>.add (one_le_X' c)
        (PolyB.monom 1 1)).of_le fun _ hp => zxi_le hp

theorem pb_mu (cM : ℝ) (eM c₀ c : ℕ) : PolyB (regS c) Pt.X (zmu cM eM c₀) :=
  ((((pb_W c₀ c).add (one_le_X' c) (PolyB.const 1)).pow
    (fun p _ => add_nonneg (zW_nonneg c₀ p) zero_le_one) eM).const_mul
      (abs_nonneg cM)).of_le fun _ _ => le_rfl

theorem pb_rho (cR : ℝ) (eR c₀ c : ℕ) : PolyB (regS c) Pt.X (zrho cR eR c₀) :=
  (((((pb_P c₀ c).add (one_le_X' c) (pb_xi c)).add (one_le_X' c) (PolyB.const 1)).pow
    (fun p hp => add_nonneg (add_nonneg (zP_nonneg c₀ p) (zxi_nonneg hp)) zero_le_one)
      eR).const_mul (abs_nonneg cR)).of_le fun _ _ => le_rfl

theorem pb_cz (c : ℕ) : PolyB (regS c) Pt.X (zcz c) :=
  (PolyB.monom (c : ℝ) c).of_le fun _ _ => le_rfl

theorem pb_cl (c : ℕ) : PolyB (regS c) Pt.X zcl :=
  (PolyB.monom 1 1).of_le fun _ hp => zcl_le hp

theorem pb_wp (KZ cZ c₀ c : ℕ) : PolyB (regS c) Pt.X (zwp KZ cZ c₀) :=
  ((((((PolyB.const 1).add (one_le_X' c) (pb_b c)).add (one_le_X' c) (pb_cl c)).add
    (one_le_X' c) (pb_P c₀ c)).pow
      (fun p _ => add_nonneg (add_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _))
        (zcl_nonneg p)) (zP_nonneg c₀ p)) cZ).const_mul (Nat.cast_nonneg KZ)).const_mul
          (by norm_num : (0 : ℝ) ≤ 3) |>.of_le fun _ _ => le_rfl

theorem pb_Z (cM cR : ℝ) (eM eR c₀ c KZ cZ : ℕ) :
    PolyB (regS c) Pt.X (zZ cM cR eM eR c₀ c KZ cZ) := by
  have hX := one_le_X' c
  unfold zZ
  exact (((((((((PolyB.const 1).add hX (pb_zh c)).add hX
    ((pb_cl c).const_mul (by norm_num : (0 : ℝ) ≤ 2))).add hX (pb_W c₀ c)).add hX
      (pb_t c₀ c)).add hX (pb_q c)).add hX (pb_mu cM eM c₀ c)).add hX
        (pb_rho cR eR c₀ c)).add hX (pb_cz c)).add hX (pb_wp KZ cZ c₀ c)

/-- Every summand of `Z` is at most `Z`, and `Z ≥ 1`. -/
theorem Z_ge (cM cR : ℝ) (eM eR c₀ KZ cZ : ℕ) {c : ℕ} {p : Pt} (hp : p ∈ regS c) :
    1 ≤ zZ cM cR eM eR c₀ c KZ cZ p ∧ zh c p ≤ zZ cM cR eM eR c₀ c KZ cZ p ∧
      2 * zcl p ≤ zZ cM cR eM eR c₀ c KZ cZ p ∧ zW c₀ p ≤ zZ cM cR eM eR c₀ c KZ cZ p ∧
      zt c₀ p ≤ zZ cM cR eM eR c₀ c KZ cZ p ∧ zq p ≤ zZ cM cR eM eR c₀ c KZ cZ p ∧
      zmu cM eM c₀ p ≤ zZ cM cR eM eR c₀ c KZ cZ p ∧
      zrho cR eR c₀ p ≤ zZ cM cR eM eR c₀ c KZ cZ p ∧
      zcz c p ≤ zZ cM cR eM eR c₀ c KZ cZ p ∧ zwp KZ cZ c₀ p ≤ zZ cM cR eM eR c₀ c KZ cZ p := by
  have h1 := zh_nonneg c p
  have h2 := zcl_nonneg p
  have h3 := zW_nonneg c₀ p
  have h4 : 0 ≤ zt c₀ p := Nat.cast_nonneg _
  have h5 : 0 ≤ zq p := Nat.cast_nonneg _
  have h6 : 0 ≤ zmu cM eM c₀ p :=
    mul_nonneg (abs_nonneg _) (pow_nonneg (add_nonneg h3 zero_le_one) _)
  have h7 : 0 ≤ zrho cR eR c₀ p :=
    mul_nonneg (abs_nonneg _)
      (pow_nonneg (add_nonneg (add_nonneg (zP_nonneg c₀ p) (zxi_nonneg hp)) zero_le_one) _)
  have h8 : 0 ≤ zcz c p :=
    mul_nonneg (Nat.cast_nonneg c) (pow_nonneg (zero_le_one.trans (one_le_X hp)) c)
  have h9 : 0 ≤ zwp KZ cZ c₀ p := by unfold zwp zcl zP; positivity
  unfold zZ
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

end Bounds

/-- **The regime at fixed `c, K_Z, c_Z`**: the body of `Spec_G_regime`. -/
theorem regime_fixed (cM cR : ℝ) (eM eR c₀ c KZ cZ : ℕ) :
    ∃ (K : ℝ) (e : ℕ), ∀ (k s h b : ℕ), 1 ≤ k → h ≤ s →
      ∀ (δ ε : ℝ), 0 < δ → δ < 1 / 2 → 0 < ε → ε ≤ 1 →
      (h : ℝ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + 1) ^ c →
      (b : ℝ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + 1) ^ c →
      Real.logb 2 (1 / δ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + 1) ^ c →
      ∀ (mulC rotC phC Cz wM wR wP : ℕ),
        (mulC : ℝ) ≤ cM * (((wl (colP c₀ k s b δ ε) : ℕ) : ℝ) + 1) ^ eM →
        (wM : ℝ) ≤ cM * (((wl (colP c₀ k s b δ ε) : ℕ) : ℝ) + 1) ^ eM →
        (rotC : ℝ) ≤ cR * ((colP c₀ k s b δ ε : ℝ) +
          Real.logb 2 (1 / colXi (colQ b k δ) ε) + 1) ^ eR →
        (wR : ℝ) ≤ cR * ((colP c₀ k s b δ ε : ℝ) +
          Real.logb 2 (1 / colXi (colQ b k δ) ε) + 1) ^ eR →
        phC ≤ s * Cz →
        (Cz : ℝ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ c →
        wP ≤ 3 * (KZ * (1 + b + Nat.clog 2 (k + s + 1) + colP c₀ k s b δ ε) ^ cZ) →
        (tmplCount k s h (Nat.clog 2 k) (colP c₀ k s b δ ε) (colT c₀ (colP c₀ k s b δ ε))
            (colQ b k δ) mulC rotC phC : ℝ) ≤ K * (k + s : ℝ) *
          (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ e ∧
        ((b + 2 * Nat.clog 2 k + Fintype.card (Work s h (Nat.clog 2 k) (colP c₀ k s b δ ε)
            (colT c₀ (colP c₀ k s b δ ε)) wM wR wP) : ℕ) : ℝ) ≤ K * (k + s : ℝ) *
          (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ e ∧
        (Fintype.card (ColMem k s h (Nat.clog 2 k) (colP c₀ k s b δ ε)) : ℝ) ≤
          K * (k + s : ℝ) ^ 2 *
          (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ e := by
  obtain ⟨A, e, hA0, hA⟩ := ((pb_Z cM cR eM eR c₀ c KZ cZ).pow
    (fun _ hp => zero_le_one.trans (Z_ge cM cR eM eR c₀ KZ cZ hp).1) 3).exists_nonneg
      (one_le_X' c)
  refine ⟨130 * A, e, ?_⟩
  intro k s h b hk hhs δ ε hδ0 hδ1 hε0 hε1 hh hb hδ mulC rotC phC Cz wM wR wP hmul hwM hrot hwR
    hph hCz hwP
  have hp : (⟨k, s, b, δ, ε⟩ : Pt) ∈ regS c := ⟨hk, hδ0, hδ1, hε0, hε1, hb, hδ⟩
  obtain ⟨hZ1, hZh, hZcl, hZW, hZt, hZq, hZmu, hZrho, hZcz, hZwp⟩ :=
    Z_ge cM cR eM eR c₀ KZ cZ hp
  set Z := zZ cM cR eM eR c₀ c KZ cZ ⟨k, s, b, δ, ε⟩ with hZ
  have hZ3 : Z ^ 3 ≤ A * (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ e :=
    hA _ hp
  have hL0 : 0 ≤ (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ e :=
    pow_nonneg (zero_le_one.trans (one_le_X hp)) e
  -- the dimensions
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd1 : (1 : ℝ) ≤ k + s := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hkd : (k : ℝ) ≤ k + s := le_add_of_nonneg_right (Nat.cast_nonneg s)
  have hsd : (s : ℝ) ≤ k + s := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hhd : (h : ℝ) ≤ k + s := (Nat.cast_le.2 hhs).trans hsd
  have hM : (2 : ℝ) ^ Nat.clog 2 k ≤ 2 * (k + s : ℝ) := by
    have h' : ((2 ^ Nat.clog 2 k : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
      exact_mod_cast two_pow_clog_le hk
    push_cast at h'
    linarith
  -- the polylogarithmic quantities, each at most `Z`
  have hhZ : (h : ℝ) ≤ Z := hh.trans hZh
  have hbZ : (b : ℝ) ≤ Z := hb.trans hZh
  have hcl0 := zcl_nonneg ⟨k, s, b, δ, ε⟩
  have hm : (Nat.clog 2 k : ℝ) ≤ zcl ⟨k, s, b, δ, ε⟩ :=
    Nat.cast_le.2 (Nat.clog_mono_right 2 (show k ≤ k + s + 1 by omega))
  have hmZ : (Nat.clog 2 k : ℝ) ≤ Z := by linarith
  have hEZ : (mcxC (Nat.clog 2 k) : ℝ) ≤ Z := by
    have h' : mcxC (Nat.clog 2 k) ≤ 2 * Nat.clog 2 k := by unfold mcxC; omega
    have h'' : (mcxC (Nat.clog 2 k) : ℝ) ≤ 2 * (Nat.clog 2 k : ℝ) := by exact_mod_cast h'
    linarith
  have hWeq : zW c₀ ⟨k, s, b, δ, ε⟩ = 2 * (colP c₀ k s b δ ε : ℝ) + 2 := by
    unfold zW
    push_cast
    ring
  have hWZ : 2 * (colP c₀ k s b δ ε : ℝ) + 2 ≤ Z := by linarith
  have hP2Z : (colP c₀ k s b δ ε : ℝ) + 2 ≤ Z := by
    linarith [(Nat.cast_nonneg (colP c₀ k s b δ ε) : (0 : ℝ) ≤ _)]
  have htZ : (colT c₀ (colP c₀ k s b δ ε) : ℝ) ≤ Z := hZt
  have hqZ : (colQ b k δ : ℝ) ≤ Z := hZq
  have hmuB : 0 ≤ (((wl (colP c₀ k s b δ ε) : ℕ) : ℝ) + 1) ^ eM := by positivity
  have hmuZ : (mulC : ℝ) ≤ Z :=
    (hmul.trans (mul_le_mul_of_nonneg_right (le_abs_self cM) hmuB)).trans hZmu
  have hwMZ : (wM : ℝ) ≤ Z :=
    (hwM.trans (mul_le_mul_of_nonneg_right (le_abs_self cM) hmuB)).trans hZmu
  have hrhoB : 0 ≤ ((colP c₀ k s b δ ε : ℝ) +
      Real.logb 2 (1 / colXi (colQ b k δ) ε) + 1) ^ eR :=
    pow_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (zxi_nonneg hp)) zero_le_one) eR
  have hrotZ : (rotC : ℝ) ≤ Z :=
    (hrot.trans (mul_le_mul_of_nonneg_right (le_abs_self cR) hrhoB)).trans hZrho
  have hwRZ : (wR : ℝ) ≤ Z :=
    (hwR.trans (mul_le_mul_of_nonneg_right (le_abs_self cR) hrhoB)).trans hZrho
  have hCzZ : (Cz : ℝ) ≤ Z := hCz.trans hZcz
  have hphZ : (phC : ℝ) ≤ (k + s : ℝ) * Z := by
    have h' : (phC : ℝ) ≤ s * Cz := by exact_mod_cast hph
    exact h'.trans (mul_le_mul hsd hCzZ (Nat.cast_nonneg _) (by positivity))
  have hwPZ : (wP : ℝ) ≤ Z := by
    have h' : (wP : ℝ) ≤ 3 * ((KZ : ℝ) * (1 + (b : ℝ) + (Nat.clog 2 (k + s + 1) : ℝ) +
        (colP c₀ k s b δ ε : ℝ)) ^ cZ) := by exact_mod_cast hwP
    exact h'.trans hZwp
  -- the three bounds
  have hc := count_le hd1 hZ1 hkd hsd hM hphZ hhZ hEZ hWZ htZ hqZ hmuZ hrotZ
  have hw := width_le (b := b) hd1 hZ1 hsd hM hbZ hmZ hWZ hP2Z htZ hhZ hwPZ hwMZ hwRZ
  have hs := storage_le hd1 hZ1 hkd hsd hhd hM hP2Z
  have hZZ3 : Z ≤ Z ^ 3 := le_self_pow₀ hZ1 (by norm_num)
  have hdZ3 := mul_le_mul_of_nonneg_left hZ3 (by positivity : (0 : ℝ) ≤ (k + s : ℝ))
  have hd2Z := mul_le_mul_of_nonneg_left (hZZ3.trans hZ3) (sq_nonneg (k + s : ℝ))
  have hAL : 0 ≤ (k + s : ℝ) *
      (A * (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ e) :=
    mul_nonneg (by positivity) (mul_nonneg hA0 hL0)
  have hAL2 : 0 ≤ (k + s : ℝ) ^ 2 *
      (A * (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ e) :=
    mul_nonneg (by positivity) (mul_nonneg hA0 hL0)
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

end GRegime

open GRegime in
/-- **Block G, the polylogarithmic regime**: in the regime, the count,
the width and the stored data of the template are `Õ(d)`, `Õ(d)`, `Õ(d²)`. -/
theorem Spec_G_regime_holds : Spec_G_regime := by
  intro cM cR eM eR c₀
  choose K e hK using regime_fixed cM cR eM eR c₀
  exact ⟨K, e, hK⟩

end Col

end Sec6

end LinearQuerySynthesis
