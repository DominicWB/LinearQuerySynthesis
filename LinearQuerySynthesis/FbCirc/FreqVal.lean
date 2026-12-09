/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.FreqCirc

/-!
# The values of the frequency decoder block

For a round whose state words are in range (`SIn`: coordinates in `[0, M)`, a flag in `{0, 1}`):

* `ind_val`, `p_val`: the degree indicators and the power sums;
* **`newt_val`**: the words `e_j` are the residues of `esymT` of the power sums (Newton's identities,
  `esymT_succ`);
* **`horn_val`**: the Horner words are the residues of `hornT` at the point `a + 1`;
* `ch_val`, `t_val`, `nf_val`, `g_val`, `act_val`, `diff_val`: the polynomial at degree `m₀ - r`,
  the root tests, the not-yet-found products, the first-root indicators, the new flag and the
  differences; `st0_val`, `stl_val`, `sta_val`: the new state words.
-/

namespace LinearQuerySynthesis

namespace FqC

open SLC SLC.WExp Exec FbC

/-- `geZ` at a known value. -/
theorem geZ_eq {G : ℕ → ℤ} {W : ℕ} {e : WExp} {x : ℤ} (he : e.eval G = x) (hx : InRange W x) :
    (geZ W e).eval G = if 0 ≤ x then 1 else 0 := by
  rw [eval_geZ G e (he ▸ hx), he]

/-- `eqW` at known values. -/
theorem eqW_eq {G : ℕ → ℤ} {W : ℕ} {e f : WExp} {x y : ℤ} (he : e.eval G = x) (hf : f.eval G = y)
    (h1 : InRange W (x - y)) (h2 : InRange W (y - x)) :
    (Prm.eqW W e f).eval G = if x = y then 1 else 0 := by
  rw [Prm.eval_eqW (by rw [he, hf]; exact h1) (by rw [he, hf]; exact h2), he, hf]

/-- The not-yet-found products are `0` or `1`. -/
theorem nfP01 (tt : ℕ → ℤ) {n : ℕ} (h : ∀ a < n, tt a = 0 ∨ tt a = 1) :
    ∀ a ≤ n, nfP tt a = 0 ∨ nfP tt a = 1
  | 0, _ => Or.inr rfl
  | a + 1, ha => by
    rcases nfP01 tt h a (by omega) with h1 | h1 <;> rcases h a (by omega) with h2 | h2 <;>
      simp [nfP, h1, h2]

/-- `esymT` depends only on the power sums `p_1, …, p_j`. -/
theorem esymT_congr (P : ℕ) {p q : ℕ → ZMod P} {K : ℕ} (h : ∀ k, 1 ≤ k → k ≤ K → p k = q k) :
    ∀ j ≤ K, esymT P p j = esymT P q j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases j with _ | j
    · rw [esymT_zero, esymT_zero]
    · rw [esymT_succ, esymT_succ]
      congr 2
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [ih i (by omega) (by omega), h (j + 1 - i) (by omega) (by omega)]

/-- `hornT` depends only on the power sums `p_1, …, p_j`. -/
theorem hornT_congr (P : ℕ) {p q : ℕ → ZMod P} {K : ℕ} (h : ∀ k, 1 ≤ k → k ≤ K → p k = q k)
    (x : ZMod P) : ∀ j ≤ K, hornT P p x j = hornT P q x j
  | 0, _ => rfl
  | j + 1, hj => by
    rw [hornT, hornT, hornT_congr P h x j (by omega), esymT_congr P h (j + 1) hj]

/-- A residue in `[0, P)` is `0` in `ℤ/Pℤ` iff it is `0`. -/
theorem zcast_eq_zero {P : ℕ} {x : ℤ} (h0 : 0 ≤ x) (h1 : x < P) : (x : ZMod P) = 0 ↔ x = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨c, rfl⟩
    rcases lt_trichotomy c 0 with hc | hc | hc
    · nlinarith
    · simp [hc]
    · nlinarith
  · rintro rfl; exact dvd_zero _

/-- `(x - n).val = (x.val - n) mod M` in `ℤ`. -/
theorem zval_sub {M : ℕ} [NeZero M] (x : ZMod M) (n : ℕ) :
    (((x - (n : ZMod M)).val : ℕ) : ℤ) = ((x.val : ℤ) - n) % M := by
  have e : x - (n : ZMod M) = (((x.val : ℤ) - n : ℤ) : ZMod M) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [e, ZMod.val_intCast]

theorem zval_sub_one {M : ℕ} [NeZero M] (x : ZMod M) :
    (((x - 1).val : ℕ) : ℤ) = ((x.val : ℤ) - 1) % M := by
  have := zval_sub x 1
  simp only [Nat.cast_one] at this
  exact this

/-- `(-x).val = (-x.val) mod M` in `ℤ`. -/
theorem zval_neg {M : ℕ} [NeZero M] (x : ZMod M) : (((-x).val : ℕ) : ℤ) = (-(x.val : ℤ)) % M := by
  have e : -x = ((-(x.val : ℤ) : ℤ) : ZMod M) := by
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [e, ZMod.val_intCast]

namespace QPar

variable {R : QPar}

/-- The state words read by round `r` are in range. -/
structure SIn (o r : ℕ) (G : ℕ → ℤ) : Prop where
  h0 : 0 ≤ G (R.sb o r) ∧ G (R.sb o r) < R.M
  hl : ∀ l < R.L, 0 ≤ G (R.sb o r + 1 + l) ∧ G (R.sb o r + 1 + l) < R.M
  ha : G (R.sb o r + R.L + 1) = 0 ∨ G (R.sb o r + R.L + 1) = 1

namespace QIn

variable {pz o : ℕ} {G : ℕ → ℤ} (S : R.QIn pz o G)
include S

/-! ### Sizes -/

theorem inRb {x : ℤ} (h1 : -(2 : ℤ) ^ (R.A + 1) ≤ x) (h2 : x ≤ 2 ^ (R.A + 1)) : InRange R.W x := by
  have h3 := S.pow_A_lt
  have h4 : (2 : ℤ) ^ (R.A + 2) = 2 * 2 ^ (R.A + 1) := by ring
  have h5 : (0 : ℤ) < 2 ^ (R.A + 1) := by positivity
  constructor <;> linarith

theorem A_le : (2 : ℤ) ^ R.A ≤ 2 ^ (R.A + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem M_bd : (R.M : ℤ) + R.L + 1 ≤ 2 ^ R.A := by
  have h1 : ((R.L : ℤ) + 2) * R.M ≤ 2 ^ R.A := by exact_mod_cast S.hA1
  have h2 : (1 : ℤ) ≤ R.M := by exact_mod_cast Nat.one_le_two_pow
  nlinarith

theorem LM_bd : ((R.L : ℤ) + 1) * R.M ≤ 2 ^ R.A := by
  have h1 : ((R.L : ℤ) + 2) * R.M ≤ 2 ^ R.A := by exact_mod_cast S.hA1
  have h2 : (1 : ℤ) ≤ R.M := by exact_mod_cast Nat.one_le_two_pow
  nlinarith

theorem P_bd : (2 * (R.L : ℤ) + 2) * R.P * R.P ≤ 2 ^ R.A := by exact_mod_cast S.hA2

theorem PM_bd : (R.P : ℤ) ≤ R.M := by exact_mod_cast S.hPM

/-! ### The first words -/

theorem m0_val : G o = (-G pz) % R.M := by
  have := S.atS (u := 0) (by qomega)
  rw [Nat.add_zero] at this
  rw [this, segE, ite_eq_left rfl, QIn.modM_val]; simp only [eval, zero_sub]

theorem m0_bd : 0 ≤ G o ∧ G o < R.M := by
  rw [S.m0_val]
  have hM : (0 : ℤ) < R.M := by positivity
  exact ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩

theorem coord_val {l : ℕ} (hl : l < R.L) : G (o + 1 + l) = (-G (pz + 1 + l)) % R.M := by
  have := S.atS (u := 1 + l) (by qomega)
  rw [← Nat.add_assoc] at this
  rw [this, segE, ite_eq_right (by omega), ite_eq_left (by omega), QIn.modM_val]
  simp only [eval, zero_sub]; congr 2; rw [Nat.add_assoc]

theorem act0_val : G (o + R.L + 1) = if 1 ≤ G o ∧ G o ≤ R.L then 1 else 0 := by
  have := S.atS (u := R.L + 1) (by qomega)
  rw [← Nat.add_assoc] at this
  have hm := S.m0_bd
  have hA := S.M_bd
  have hA' := S.A_le
  rw [this, segE, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [eval]
  rw [geZ_eq (x := G o - 1) rfl (S.inRb (by omega) (by omega)),
    geZ_eq (x := (R.L : ℤ) - G o) rfl (S.inRb (by omega) (by omega))]
  by_cases h1 : 1 ≤ G o
  · rw [ite_eq_left (by omega : (0 : ℤ) ≤ G o - 1)]
    by_cases h2 : G o ≤ R.L
    · rw [ite_eq_left (by omega : (0 : ℤ) ≤ R.L - G o), ite_eq_left ⟨h1, h2⟩]; ring
    · rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ R.L - G o), mul_zero, ite_eq_right (fun h => h2 h.2)]
  · rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ G o - 1), zero_mul, ite_eq_right (fun h => h1 h.1)]

theorem sIn0 : R.SIn o 0 G := by
  have hm := S.m0_bd
  refine ⟨hm, fun l hl => ?_, ?_⟩
  · show 0 ≤ G (o + 1 + l) ∧ G (o + 1 + l) < R.M
    rw [S.coord_val hl]
    have hM : (0 : ℤ) < R.M := by positivity
    exact ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩
  · show G (o + R.L + 1) = 0 ∨ G (o + R.L + 1) = 1
    rw [S.act0_val]; split_ifs <;> simp


theorem L_bd : (R.L : ℤ) + 2 ≤ 2 ^ R.A := by
  have h1 : ((R.L : ℤ) + 2) * R.M ≤ 2 ^ R.A := by exact_mod_cast S.hA1
  have h2 : (1 : ℤ) ≤ R.M := by exact_mod_cast Nat.one_le_two_pow
  nlinarith

theorem two_A : (2 : ℤ) ^ (R.A + 1) = 2 * 2 ^ R.A := by ring

theorem P1 : (1 : ℤ) ≤ R.P := by have := S.hP; exact_mod_cast (show 1 ≤ R.P by omega)

theorem LP_bd : (R.L : ℤ) * R.P ≤ 2 ^ R.A := by
  have h := S.P_bd
  have h1 := S.P1
  have h0 : (0 : ℤ) ≤ R.L := by positivity
  have h2 : (R.L : ℤ) * R.P ≤ R.L * R.P * R.P := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg h0 (by omega : (0 : ℤ) ≤ R.P))
    linarith
  have h3 : (R.L : ℤ) * R.P * R.P ≤ (2 * R.L + 2) * R.P * R.P := by
    have : (0 : ℤ) ≤ R.P * R.P := by positivity
    nlinarith
  linarith

theorem PP_bd : (R.P : ℤ) * R.P + R.P ≤ 2 ^ R.A := by
  have h := S.P_bd
  have h1 := S.P1
  have : (0 : ℤ) ≤ R.L := by positivity
  nlinarith

end QIn

/-! ### The words of a round -/

/-- `|∑ t_i| ≤ n c` for `|t_i| ≤ c`. -/
theorem sum_abs_le {n : ℕ} {f : ℕ → ℤ} {c : ℤ} (hf : ∀ i < n, |f i| ≤ c) :
    |∑ i ∈ Finset.range n, f i| ≤ n * c := by
  calc |∑ i ∈ Finset.range n, f i| ≤ ∑ i ∈ Finset.range n, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, c := Finset.sum_le_sum fun i hi => hf i (Finset.mem_range.1 hi)
    _ = n * c := by simp

/-- The value of `e_i` (`e_0 = 1`). -/
def eV (R : QPar) (G : ℕ → ℤ) (b i : ℕ) : ℤ := if i = 0 then 1 else G (b + 2 * R.L + 3 * (i - 1) + 2)

/-- The value of the word `p_k`. -/
def pV (R : QPar) (G : ℕ → ℤ) (b k : ℕ) : ℤ := G (b + R.L + (k - 1))

/-- The power sums of a round in `𝔽_P`. -/
def pZ (R : QPar) (G : ℕ → ℤ) (b : ℕ) (k : ℕ) : ZMod R.P := ((R.pV G b k : ℤ) : ZMod R.P)

/-- The value of the Horner word `H_{a,j}` (`H_{a,0} = 1`). -/
def hV (R : QPar) (G : ℕ → ℤ) (b a j : ℕ) : ℤ := if j = 0 then 1 else G (R.hP b a j)

/-- The root tests of a round. -/
def tV (R : QPar) (G : ℕ → ℤ) (b a : ℕ) : ℤ := G (b + R.oCd + a * R.nC + R.L + 1)

theorem eW_eval (G : ℕ → ℤ) (b i : ℕ) : (R.eW b i).eval G = R.eV G b i := by
  unfold eW eV; split_ifs <;> rfl

theorem pW_eval (G : ℕ → ℤ) (b k : ℕ) : (R.pW b k).eval G = R.pV G b k := rfl

namespace QIn

variable {pz o : ℕ} {G : ℕ → ℤ} (S : R.QIn pz o G)
include S

section Round

variable {r : ℕ} (hr : r < R.L) (T : R.SIn o r G)
include hr T

theorem ind_val {j : ℕ} (hj : j < R.L) :
    G (R.rb o r + j) = if G o = ((r + j + 1 : ℕ) : ℤ) then 1 else 0 := by
  have := R.nR_eq
  rw [S.atR hr (by omega), rndE, ite_eq_left hj]
  have hm := S.m0_bd
  have hA := S.M_bd; have hA' := S.two_A; have hL := S.L_bd
  exact eqW_eq rfl rfl (S.inRb (by push_cast; omega) (by push_cast; omega))
    (S.inRb (by push_cast; omega) (by push_cast; omega))

theorem p_val {k : ℕ} (hk : k < R.L) : G (R.rb o r + R.L + k) = G (R.sb o r + 1 + k) % R.P := by
  have := R.nR_eq
  have hl := T.hl k hk
  have hA := S.M_bd
  rw [show R.rb o r + R.L + k = R.rb o r + (R.L + k) by omega, S.atR hr (by omega), rndE,
    ite_eq_right (by omega), ite_eq_left (by omega), show R.L + k - R.L = k by omega,
    S.modP_val _ (by simp only [eval]; omega) (by simp only [eval]; omega)]
  rfl

theorem p_bd {k : ℕ} (hk : 1 ≤ k) (hkL : k ≤ R.L) :
    0 ≤ R.pV G (R.rb o r) k ∧ R.pV G (R.rb o r) k < R.P := by
  unfold pV
  rw [S.p_val hr T (by omega)]
  have hP := S.P1
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

/-- **Newton's identities**: the words `e_j` are the residues of `esymT` of the power sums. -/
theorem newt_val : ∀ j, 1 ≤ j → j ≤ R.L →
    (0 ≤ R.eV G (R.rb o r) j ∧ R.eV G (R.rb o r) j < R.P) ∧
      ((R.eV G (R.rb o r) j : ℤ) : ZMod R.P) = esymT R.P (R.pZ G (R.rb o r)) j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj1 hjL
  have hnR := R.nR_eq
  have hP := S.P1
  have : NeZero R.P := ⟨by have := S.hP; omega⟩
  set b := R.rb o r with hb
  -- the earlier `e_i`
  have he0 : R.eV G b 0 = 1 := by simp [eV]
  have hE : ∀ i < j, (0 ≤ R.eV G b i ∧ R.eV G b i < R.P) ∧
      ((R.eV G b i : ℤ) : ZMod R.P) = esymT R.P (R.pZ G b) i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      rw [he0]
      refine ⟨⟨by norm_num, by have := S.hP; omega⟩, ?_⟩
      rw [esymT_zero]; simp
    · exact ih i hi h0 (by omega)
  -- the word `N_j`
  have hN : G (b + 2 * R.L + 3 * (j - 1)) =
      ∑ i ∈ Finset.range j, (-1 : ℤ) ^ (i + j + 1) * (R.eV G b i * R.pV G b (j - i)) +
        ((j * R.P * R.P : ℕ) : ℤ) := by
    rw [show b + 2 * R.L + 3 * (j - 1) = b + (2 * R.L + 3 * (j - 1)) by omega, hb,
      S.atR hr (by omega), rndE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), show (2 * R.L + 3 * (j - 1) - 2 * R.L) / 3 + 1 = j by omega]
    simp only [newtE, eval]
    rw [eval_sumE, List.map_map, SelC.listSum_range]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, eval, R.eW_eval, R.pW_eval]
  have hPj := S.P_bd
  have hjP : (2 * (j : ℤ)) * R.P * R.P ≤ (2 * R.L + 2) * R.P * R.P := by
    have : (j : ℤ) ≤ R.L := by exact_mod_cast hjL
    have : (0 : ℤ) ≤ R.P * R.P := by positivity
    nlinarith
  have hNb : 0 ≤ G (b + 2 * R.L + 3 * (j - 1)) ∧
      G (b + 2 * R.L + 3 * (j - 1)) < 2 ^ R.A := by
    rw [hN]
    have hs := sum_abs_le (n := j) (f := fun i => (-1 : ℤ) ^ (i + j + 1) *
      (R.eV G b i * R.pV G b (j - i))) (c := R.P * R.P) (fun i hi => by
        obtain ⟨⟨e0, e1⟩, -⟩ := hE i hi
        obtain ⟨p0, p1⟩ := S.p_bd hr T (k := j - i) (by omega) (by omega)
        show |(-1 : ℤ) ^ (i + j + 1) * (R.eV G b i * R.pV G b (j - i))| ≤ _
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_nonneg e0,
          abs_of_nonneg p0]
        exact mul_le_mul e1.le p1.le p0 (by omega))
    rw [abs_le] at hs
    push_cast
    have hP0 : (0 : ℤ) < R.P * R.P := by positivity
    constructor <;> nlinarith
  -- the words `R_j` and `e_j`
  have hRj : G (b + 2 * R.L + 3 * (j - 1) + 1) = G (b + 2 * R.L + 3 * (j - 1)) % R.P := by
    rw [show b + 2 * R.L + 3 * (j - 1) + 1 = R.rb o r + (2 * R.L + 3 * (j - 1) + 1) by omega,
      S.atR hr (by omega), rndE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega),
      show R.rb o r + (2 * R.L + 3 * (j - 1) + 1) - 1 = b + 2 * R.L + 3 * (j - 1) by omega]
    exact S.modP_val _ hNb.1 hNb.2
  have hR0 : 0 ≤ G (b + 2 * R.L + 3 * (j - 1) + 1) ∧ G (b + 2 * R.L + 3 * (j - 1) + 1) < R.P := by
    rw [hRj]; exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hinv : (R.invP j : ℤ) < R.P := by
    have := ZMod.val_lt ((j : ZMod R.P)⁻¹); unfold invP; exact_mod_cast this
  have hinv0 : (0 : ℤ) ≤ R.invP j := by positivity
  have hprod : (R.invP j : ℤ) * G (b + 2 * R.L + 3 * (j - 1) + 1) < 2 ^ R.A := by
    have h1 : (R.invP j : ℤ) * G (b + 2 * R.L + 3 * (j - 1) + 1) ≤ R.P * R.P := by
      nlinarith [hR0.1, hR0.2]
    have := S.PP_bd
    have : (0 : ℤ) < R.P := by omega
    nlinarith
  have hej : R.eV G b j = (R.invP j * G (b + 2 * R.L + 3 * (j - 1) + 1)) % R.P := by
    have e : R.eV G b j = G (R.rb o r + (2 * R.L + 3 * (j - 1) + 2)) := by
      unfold eV; rw [ite_eq_right (by omega)]; congr 1; omega
    rw [e, S.atR hr (by omega), rndE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega),
      show (2 * R.L + 3 * (j - 1) + 2 - 2 * R.L) / 3 + 1 = j by omega,
      show R.rb o r + (2 * R.L + 3 * (j - 1) + 2) - 1 = b + 2 * R.L + 3 * (j - 1) + 1 by omega]
    exact S.modP_val _ (mul_nonneg hinv0 hR0.1) hprod
  refine ⟨⟨by rw [hej]; exact Int.emod_nonneg _ (by omega),
    by rw [hej]; exact Int.emod_lt_of_pos _ (by omega)⟩, ?_⟩
  -- the residue
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hRj hN hej ⊢
  rw [hej, ZMod.intCast_mod, esymT_succ]
  push_cast
  rw [hRj, ZMod.intCast_mod, hN]
  push_cast
  have hinv' : ((R.invP (j' + 1) : ℕ) : ZMod R.P) = ((j' + 1 : ℕ) : ZMod R.P)⁻¹ := by
    unfold invP; rw [ZMod.natCast_zmod_val]
  push_cast at hinv'
  rw [hinv', ZMod.natCast_self, mul_zero, add_zero]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [(hE i hi').2]
  unfold pZ
  rw [show i + (j' + 1) + 1 = (j' + 2) + i by omega, pow_add]
  ring

/-- The word of the label `a` at offset `w` of the round. -/
theorem atC {a w : ℕ} (ha : a < R.s) (hw : w < R.nC) :
    G (R.rb o r + R.oCd + a * R.nC + w) = (R.candE o r a w).eval G := by
  have hnR := R.nR_eq
  have hc := R.cand_lt ha hw
  rw [show R.rb o r + R.oCd + a * R.nC + w = R.rb o r + (R.oCd + a * R.nC + w) by omega,
    S.atR hr (by qomega), rndE, ite_eq_right (by qomega), ite_eq_right (by qomega), ite_eq_right (by qomega),
    ite_eq_left (by qomega), show R.oCd + a * R.nC + w - R.oCd = a * R.nC + w by omega,
    (R.cdiv hw).1, (R.cdiv hw).2]

theorem eV_bd {j : ℕ} (hj : j ≤ R.L) : 0 ≤ R.eV G (R.rb o r) j ∧ R.eV G (R.rb o r) j < R.P := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    have e : R.eV G (R.rb o r) 0 = 1 := ite_eq_left rfl
    rw [e]; exact ⟨by norm_num, by have := S.hP; omega⟩
  · exact (S.newt_val hr T j h hj).1

/-- **Horner's rule**: the words `H_{a,j}` are the residues of `hornT` at the point `a + 1`. -/
theorem horn_val {a : ℕ} (ha : a < R.s) : ∀ j ≤ R.L,
    (0 ≤ R.hV G (R.rb o r) a j ∧ R.hV G (R.rb o r) a j < R.P) ∧
      ((R.hV G (R.rb o r) a j : ℤ) : ZMod R.P) =
        hornT R.P (R.pZ G (R.rb o r)) (((a : ℕ) + 1 : ℕ) : ZMod R.P) j := by
  intro j
  induction j with
  | zero =>
    intro _
    have e : R.hV G (R.rb o r) a 0 = 1 := ite_eq_left rfl
    rw [e, hornT]
    exact ⟨⟨by norm_num, by have := S.hP; omega⟩, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨⟨h0, h1⟩, hz⟩ := ih (by omega)
    have : NeZero R.P := ⟨by have := S.hP; omega⟩
    have hP := S.P1
    obtain ⟨e0, e1⟩ := S.eV_bd hr T (j := j + 1) hj
    have hx : (R.xa a : ℤ) < R.P := by
      unfold xa; exact_mod_cast Nat.mod_lt _ (by have := S.hP; omega)
    have hx0 : (0 : ℤ) ≤ R.xa a := by positivity
    have hpre : (if j = 0 then cst 1 else var (R.hP (R.rb o r) a j)).eval G = R.hV G (R.rb o r) a j := by
      unfold hV; split_ifs <;> rfl
    have hsg : (R.sgnE (R.rb o r) (j + 1)).eval G =
        if (j + 1) % 2 = 0 then R.eV G (R.rb o r) (j + 1) else R.P - R.eV G (R.rb o r) (j + 1) := by
      unfold sgnE; split_ifs <;> simp [eval, R.eW_eval]
    have hsg0 : 0 ≤ (R.sgnE (R.rb o r) (j + 1)).eval G ∧ (R.sgnE (R.rb o r) (j + 1)).eval G ≤ R.P := by
      rw [hsg]; split_ifs <;> omega
    have hval : R.hV G (R.rb o r) a (j + 1) =
        (R.hV G (R.rb o r) a j * R.xa a + (R.sgnE (R.rb o r) (j + 1)).eval G) % R.P := by
      have e : R.hV G (R.rb o r) a (j + 1) = G (R.rb o r + R.oCd + a * R.nC + j) := by
        simp only [hV, ite_eq_right (Nat.succ_ne_zero j)]; rfl
      have hPP := S.PP_bd
      rw [e, S.atC hr T ha (show j < R.nC by qomega), candE, ite_eq_left (by omega)]
      have hm : 0 ≤ R.hV G (R.rb o r) a j * R.xa a + (R.sgnE (R.rb o r) (j + 1)).eval G := by
        have := mul_nonneg h0 hx0; linarith [hsg0.1]
      have hm2 : R.hV G (R.rb o r) a j * R.xa a + (R.sgnE (R.rb o r) (j + 1)).eval G < 2 ^ R.A := by
        have : R.hV G (R.rb o r) a j * R.xa a ≤ (R.P - 1) * (R.P - 1) := by
          apply mul_le_mul (by omega) (by omega) hx0 (by omega)
        nlinarith [hsg0.2]
      rw [S.modP_val _ (by simp only [eval, hpre]; exact hm) (by simp only [eval, hpre]; exact hm2)]
      simp only [eval, hpre]
    refine ⟨⟨by rw [hval]; exact Int.emod_nonneg _ (by omega),
      by rw [hval]; exact Int.emod_lt_of_pos _ (by omega)⟩, ?_⟩
    have hxa : ((R.xa a : ℕ) : ZMod R.P) = (((a : ℕ) + 1 : ℕ) : ZMod R.P) := by
      unfold xa; rw [ZMod.natCast_mod]
    obtain ⟨-, he⟩ := S.newt_val hr T (j + 1) (by omega) hj
    rw [hval, ZMod.intCast_mod, hornT, Int.cast_add, Int.cast_mul, hz, Int.cast_natCast, hxa]
    congr 1
    rw [hsg]
    split_ifs with hev
    · rw [he, Even.neg_one_pow (Nat.even_iff.2 hev), one_mul]
    · rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, zero_sub, he,
        Odd.neg_one_pow (Nat.odd_iff.2 (by omega)), neg_one_mul]

theorem hV_bd {a : ℕ} (ha : a < R.s) {j : ℕ} (hj : j ≤ R.L) :
    0 ≤ R.hV G (R.rb o r) a j ∧ R.hV G (R.rb o r) a j < R.P := (S.horn_val hr T ha j hj).1

/-- **The polynomial at the degree of the round.** -/
theorem ch_val {a : ℕ} (ha : a < R.s) :
    G (R.rb o r + R.oCd + a * R.nC + R.L) =
      ∑ j ∈ Finset.range R.L, (if G o = ((r + j + 1 : ℕ) : ℤ) then 1 else 0) *
        R.hV G (R.rb o r) a (j + 1) := by
  rw [S.atC hr T ha (show R.L < R.nC by qomega), candE, ite_eq_right (lt_irrefl _), ite_eq_left rfl,
    eval_sumE, List.map_map, SelC.listSum_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  simp only [Function.comp_apply, eval]
  rw [S.ind_val hr T hj']
  rfl

theorem ch_bd {a : ℕ} (ha : a < R.s) :
    0 ≤ G (R.rb o r + R.oCd + a * R.nC + R.L) ∧
      G (R.rb o r + R.oCd + a * R.nC + R.L) ≤ R.L * R.P := by
  rw [S.ch_val hr T ha]
  constructor
  · refine Finset.sum_nonneg fun j hj => ?_
    have := (S.hV_bd hr T ha (j := j + 1) (by have := Finset.mem_range.1 hj; omega)).1
    split_ifs <;> simp [this]
  · calc _ ≤ ∑ _j ∈ Finset.range R.L, (R.P : ℤ) := Finset.sum_le_sum fun j hj => by
          have := S.hV_bd hr T ha (j := j + 1) (by have := Finset.mem_range.1 hj; omega)
          split_ifs <;> simp
          omega
      _ = R.L * R.P := by simp

/-- At the degree of an active round, the polynomial word is the residue of `charEval`. -/
theorem ch_act {a : ℕ} (ha : a < R.s) (h1 : r + 1 ≤ G o) (h2 : G o ≤ R.L) :
    G (R.rb o r + R.oCd + a * R.nC + R.L) = R.hV G (R.rb o r) a ((G o).toNat - r) := by
  rw [S.ch_val hr T ha]
  have hm : ((G o).toNat : ℤ) = G o := Int.toNat_of_nonneg (by omega)
  rw [Finset.sum_eq_single ((G o).toNat - r - 1)]
  · rw [ite_eq_left (by push_cast; omega), one_mul]; congr 1; omega
  · intro j _ hne
    rw [ite_eq_right (by push_cast; omega), zero_mul]
  · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn

/-- The root test. -/
theorem t_val {a : ℕ} (ha : a < R.s) :
    R.tV G (R.rb o r) a = if G (R.rb o r + R.oCd + a * R.nC + R.L) = 0 then 1 else 0 := by
  obtain ⟨c0, c1⟩ := S.ch_bd hr T ha
  have hLP := S.LP_bd
  unfold tV
  rw [show R.rb o r + R.oCd + a * R.nC + R.L + 1 = R.rb o r + R.oCd + a * R.nC + (R.L + 1) by omega,
    S.atC hr T ha (show R.L + 1 < R.nC by qomega), candE, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]
  rw [geZ_eq (x := 0 - G (R.rb o r + R.oCd + a * R.nC + R.L)) rfl
    (S.inRb (by have := S.A_le; omega) (by have := S.A_le; omega))]
  split_ifs <;> omega

theorem t01 {a : ℕ} (ha : a < R.s) : R.tV G (R.rb o r) a = 0 ∨ R.tV G (R.rb o r) a = 1 := by
  rw [S.t_val hr T ha]; split_ifs <;> simp

/-- The not-yet-found products. -/
theorem nf_val : ∀ a ≤ R.s, (R.nfW (R.rb o r) a).eval G = nfP (R.tV G (R.rb o r)) a
  | 0, _ => rfl
  | a + 1, ha => by
    have ih := nf_val a (by omega)
    have e : (R.nfW (R.rb o r) (a + 1)).eval G = G (R.rb o r + R.oCd + a * R.nC + (R.L + 2)) := by
      simp only [nfW, ite_eq_right (Nat.succ_ne_zero a), Nat.add_sub_cancel, eval]
      congr 1
    rw [e, S.atC hr T (by omega) (show R.L + 2 < R.nC by qomega), candE, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    simp only [eval]
    rw [ih, nfP]
    rfl

/-- The first-root indicators. -/
theorem g_val {a : ℕ} (ha : a < R.s) :
    G (R.rb o r + R.oCd + a * R.nC + R.L + 3) =
      G (R.sb o r + R.L + 1) * (nfP (R.tV G (R.rb o r)) a * R.tV G (R.rb o r) a) := by
  rw [show R.rb o r + R.oCd + a * R.nC + R.L + 3 = R.rb o r + R.oCd + a * R.nC + (R.L + 3) by omega,
    S.atC hr T ha (show R.L + 3 < R.nC by qomega), candE, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [eval]
  rw [S.nf_val hr T a ha.le]
  rfl

/-- The new flag before the degree test. -/
theorem act_val : G (R.rb o r + R.oAc) =
    G (R.sb o r + R.L + 1) * (1 - nfP (R.tV G (R.rb o r)) R.s) := by
  have hnR := R.nR_eq
  rw [S.atR hr (by qomega), rndE, ite_eq_right (by qomega), ite_eq_right (by qomega), ite_eq_right (by qomega),
    ite_eq_right (by qomega), ite_eq_left rfl]
  simp only [eval]
  rw [S.nf_val hr T R.s le_rfl]

omit T in
theorem diff_val {l : ℕ} (hl : l < R.L) :
    G (R.rb o r + R.oD + l) = G (R.sb o r + 1 + l) -
      ∑ a ∈ Finset.range R.s, G (R.rb o r + R.oCd + a * R.nC + R.L + 3) * (R.ca a l : ℤ) := by
  have hnR := R.nR_eq
  rw [show R.rb o r + R.oD + l = R.rb o r + (R.oD + l) by omega, S.atR hr (by qomega), rndE,
    ite_eq_right (by qomega), ite_eq_right (by qomega), ite_eq_right (by qomega), ite_eq_right (by qomega),
    ite_eq_right (by qomega), ite_eq_left (by qomega), show R.oD + l - R.oD = l by omega]
  simp only [diffE, eval]
  rw [eval_sumE, List.map_map, SelC.listSum_range]
  rfl

theorem st0_val : G (R.sb o (r + 1)) = (G (R.sb o r) - G (R.rb o r + R.oAc)) % R.M := by
  have hnR := R.nR_eq
  rw [show R.sb o (r + 1) = R.rb o r + R.oSt from rfl, S.atR hr (by qomega), rndE,
    ite_eq_right (by qomega), ite_eq_right (by qomega), ite_eq_right (by qomega), ite_eq_right (by qomega),
    ite_eq_right (by qomega), ite_eq_right (by qomega), ite_eq_left rfl, QIn.modM_val]
  rfl

theorem stl_val {l : ℕ} (hl : l < R.L) :
    G (R.sb o (r + 1) + 1 + l) = G (R.rb o r + R.oD + l) % R.M := by
  have hnR := R.nR_eq
  rw [show R.sb o (r + 1) + 1 + l = R.rb o r + (R.oSt + 1 + l) from by
      show R.rb o r + R.oSt + 1 + l = _; omega,
    S.atR hr (by qomega), rndE,
    ite_eq_right (by qomega), ite_eq_right (by qomega), ite_eq_right (by qomega), ite_eq_right (by qomega),
    ite_eq_right (by qomega), ite_eq_right (by qomega), ite_eq_right (by qomega), ite_eq_left (by qomega), QIn.modM_val,
    show R.oSt + 1 + l - R.oSt - 1 = l by omega]
  rfl

theorem sta_val : G (R.sb o (r + 1) + R.L + 1) =
    G (R.rb o r + R.oAc) * (if 0 ≤ G o - ((r + 2 : ℕ) : ℤ) then 1 else 0) := by
  have hnR := R.nR_eq
  have hm := S.m0_bd
  have hA := S.M_bd
  have hL := S.L_bd
  have hA' := S.A_le
  rw [show R.sb o (r + 1) + R.L + 1 = R.rb o r + (R.oSt + R.L + 1) from by
      show R.rb o r + R.oSt + R.L + 1 = _; omega,
    S.atR hr (by qomega), rndE,
    ite_eq_right (by qomega), ite_eq_right (by qomega), ite_eq_right (by qomega), ite_eq_right (by qomega),
    ite_eq_right (by qomega), ite_eq_right (by qomega), ite_eq_right (by qomega), ite_eq_right (by qomega)]
  simp only [eval]
  rw [geZ_eq (x := G o - ((r + 2 : ℕ) : ℤ)) rfl (S.inRb (by push_cast; omega) (by push_cast; omega))]

theorem act01 : G (R.rb o r + R.oAc) = 0 ∨ G (R.rb o r + R.oAc) = 1 := by
  rw [S.act_val hr T]
  rcases T.ha with h | h <;>
    rcases nfP01 (R.tV G (R.rb o r)) (fun a ha => S.t01 hr T ha) R.s le_rfl with h' | h' <;>
    simp [h, h']

/-- The state words of the next round are in range. -/
theorem sIn_succ : R.SIn o (r + 1) G := by
  have hM : (0 : ℤ) < R.M := by positivity
  refine ⟨?_, fun l hl => ?_, ?_⟩
  · rw [S.st0_val hr T]; exact ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩
  · rw [S.stl_val hr T hl]; exact ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩
  · rw [S.sta_val hr T]
    rcases S.act01 hr T with h | h <;> rw [h] <;> split_ifs <;> simp

end Round

/-- The state words of every round are in range. -/
theorem sIn_all : ∀ r ≤ R.L, R.SIn o r G
  | 0, _ => S.sIn0
  | r + 1, hr => S.sIn_succ (by omega) (sIn_all r (by omega))

/-- The word `ok` is `0` for a degree above `L`. -/
theorem ok_big (h : (R.L : ℤ) < G o) : G (o + R.oFin + R.s) = 0 := by
  have hm := S.m0_bd
  have hA := S.M_bd
  have hA' := S.A_le
  rw [S.atF (show R.s < R.s + 1 by omega), finE, ite_eq_right (lt_irrefl _)]
  simp only [eval]
  rw [geZ_eq (x := (R.L : ℤ) - G o) rfl (S.inRb (by omega) (by omega)), ite_eq_right (by omega), zero_mul]

end QIn

instance instNeZeroM : NeZero R.M := ⟨pow_ne_zero _ two_ne_zero⟩

/-- The state words of round `r` represent the model state `st`: the frequency, the flag, and the
multiplicities of the labels found (the sums of the first-root indicators of the rounds before). -/
structure Rep (o r : ℕ) (G : ℕ → ℤ) (st : St R.M R.L R.s) : Prop where
  h0 : G (R.sb o r) = (st.1.1.val : ℤ)
  hl : ∀ l (hl : l < R.L), G (R.sb o r + 1 + l) = ((st.1.2 ⟨l, hl⟩).val : ℤ)
  ha : G (R.sb o r + R.L + 1) = if st.2.2 then 1 else 0
  hact : st.2.2 = true → ((r + 1 : ℕ) : ℤ) ≤ G o
  hc : ∀ i (hi : i < R.s), ∑ r' ∈ Finset.range r, G (R.rb o r' + R.oCd + i * R.nC + R.L + 3) =
    ((st.2.1.count ⟨i, hi⟩ : ℕ) : ℤ)

theorem Rep.sIn {o r : ℕ} {G : ℕ → ℤ} {st : St R.M R.L R.s} (h : R.Rep o r G st) :
    R.SIn o r G := by
  refine ⟨?_, fun l hl => ?_, ?_⟩
  · rw [h.h0]; exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · rw [h.hl l hl]; exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · rw [h.ha]; split_ifs <;> simp

namespace QIn

variable {pz o : ℕ} {G : ℕ → ℤ} (S : R.QIn pz o G)
include S

section Model

variable {m₀ : ℕ} (hm0 : G o = (m₀ : ℤ)) (hmL : m₀ ≤ R.L)
include hm0 hmL

/-- **The root tests** of an active round are the tests `rootB` of the model at degree `m₀ - r`. -/
theorem t_root {r : ℕ} (hr : r < R.L) {st : St R.M R.L R.s} (h : R.Rep o r G st)
    (h1 : r + 1 ≤ m₀) {a : ℕ} (ha : a < R.s) :
    R.tV G (R.rb o r) a = if rootB R.P (m₀ - r) st.1 ⟨a, ha⟩ then 1 else 0 := by
  have T := h.sIn
  have : NeZero R.P := ⟨by have := S.hP; omega⟩
  have hto : (G o).toNat = m₀ := by rw [hm0]; exact Int.toNat_natCast m₀
  rw [S.t_val hr T ha, S.ch_act hr T ha (by rw [hm0]; omega)
    (by rw [hm0]; exact_mod_cast hmL), hto]
  obtain ⟨⟨h0, h1'⟩, hz⟩ := S.horn_val hr T ha (m₀ - r) (by omega)
  have hpz : ∀ k, 1 ≤ k → k ≤ R.L → R.pZ G (R.rb o r) k = psumQ R.P st.1 k := by
    intro k hk1 hk2
    unfold pZ pV psumQ
    rw [dite_eq_left (by omega), S.p_val hr T (by omega), h.hl (k - 1) (by omega), ZMod.intCast_mod,
      Int.cast_natCast]
  rw [hornT_congr R.P hpz (((a : ℕ) + 1 : ℕ) : ZMod R.P) (m₀ - r) (by omega),
    ← charEval_eq_hornT] at hz
  have key : R.hV G (R.rb o r) a (m₀ - r) = 0 ↔ rootB R.P (m₀ - r) st.1 ⟨a, ha⟩ = true := by
    rw [← zcast_eq_zero h0 h1', hz]
    exact ⟨fun h' => decide_eq_true h', fun h' => of_decide_eq_true h'⟩
  by_cases hk : rootB R.P (m₀ - r) st.1 ⟨a, ha⟩ = true
  · rw [ite_eq_left (key.2 hk), ite_eq_left hk]
  · rw [ite_eq_right (fun h' => hk (key.1 h')), ite_eq_right hk]

/-- **One round of the block is one round of the model.** -/
theorem rep_succ {r : ℕ} (hr : r < R.L) {st : St R.M R.L R.s} (h : R.Rep o r G st) :
    R.Rep o (r + 1) G (roundF R.P m₀ r st) := by
  have T := h.sIn
  have hgsum : ∀ i (hi : i < R.s),
      ∑ r' ∈ Finset.range (r + 1), G (R.rb o r' + R.oCd + i * R.nC + R.L + 3) =
        ((st.2.1.count ⟨i, hi⟩ : ℕ) : ℤ) + G (R.rb o r + R.oCd + i * R.nC + R.L + 3) :=
    fun i hi => by rw [Finset.sum_range_succ, h.hc i hi]
  cases hflag : st.2.2 with
  | false =>
    have hrd : roundF R.P m₀ r st = st := by unfold roundF; simp [hflag]
    rw [hrd]
    have ha0 : G (R.sb o r + R.L + 1) = 0 := by rw [h.ha, hflag]; rfl
    have hact : G (R.rb o r + R.oAc) = 0 := by rw [S.act_val hr T, ha0, zero_mul]
    have hg : ∀ a (ha : a < R.s), G (R.rb o r + R.oCd + a * R.nC + R.L + 3) = 0 := fun a ha => by
      rw [S.g_val hr T ha, ha0, zero_mul]
    refine ⟨?_, fun l hl => ?_, ?_, fun hf => by simp [hflag] at hf, fun i hi => ?_⟩
    · rw [S.st0_val hr T, hact, sub_zero, Int.emod_eq_of_lt T.h0.1 T.h0.2, h.h0]
    · rw [S.stl_val hr T hl, S.diff_val hr hl,
        Finset.sum_eq_zero (fun a ha => by rw [hg a (Finset.mem_range.1 ha), zero_mul]), sub_zero,
        Int.emod_eq_of_lt (T.hl l hl).1 (T.hl l hl).2, h.hl l hl]
    · rw [S.sta_val hr T, hact, zero_mul, hflag]; rfl
    · rw [hgsum i hi, hg i hi, add_zero]
  | true =>
    have h1 : r + 1 ≤ m₀ := by
      have := h.hact hflag; rw [hm0] at this; exact_mod_cast this
    have ha1 : G (R.sb o r + R.L + 1) = 1 := by rw [h.ha, hflag]; rfl
    have htt : ∀ a (ha : a < R.s), R.tV G (R.rb o r) a =
        if rootB R.P (m₀ - r) st.1 ⟨a, ha⟩ then 1 else 0 :=
      fun a ha => S.t_root hm0 hmL hr h h1 ha
    obtain ⟨hfr1, hfr2⟩ := first_root (R.tV G (R.rb o r)) (rootB R.P (m₀ - r) st.1) htt
    have hg : ∀ a (ha : a < R.s), G (R.rb o r + R.oCd + a * R.nC + R.L + 3) =
        if (List.finRange R.s).find? (rootB R.P (m₀ - r) st.1) = some ⟨a, ha⟩ then 1 else 0 :=
      fun a ha => by rw [S.g_val hr T ha, ha1, one_mul, hfr1 a ha]
    have hact : G (R.rb o r + R.oAc) =
        if (List.finRange R.s).find? (rootB R.P (m₀ - r) st.1) = none then 0 else 1 := by
      rw [S.act_val hr T, ha1, one_mul, hfr2]; split_ifs <;> simp
    cases hf : (List.finRange R.s).find? (rootB R.P (m₀ - r) st.1) with
    | none =>
      have hrd : roundF R.P m₀ r st = (st.1, st.2.1, false) := by
        unfold roundF; rw [ite_eq_left hflag]; simp only [hf]
      rw [hrd]
      have hg0 : ∀ a (ha : a < R.s), G (R.rb o r + R.oCd + a * R.nC + R.L + 3) = 0 :=
        fun a ha => by rw [hg a ha, hf]; simp
      have hact0 : G (R.rb o r + R.oAc) = 0 := by rw [hact, hf]; rfl
      refine ⟨?_, fun l hl => ?_, ?_, fun hf' => by simp at hf', fun i hi => ?_⟩
      · rw [S.st0_val hr T, hact0, sub_zero, Int.emod_eq_of_lt T.h0.1 T.h0.2, h.h0]
      · rw [S.stl_val hr T hl, S.diff_val hr hl,
          Finset.sum_eq_zero (fun a ha => by rw [hg0 a (Finset.mem_range.1 ha), zero_mul]),
          sub_zero, Int.emod_eq_of_lt (T.hl l hl).1 (T.hl l hl).2, h.hl l hl]
      · rw [S.sta_val hr T, hact0, zero_mul]; rfl
      · rw [hgsum i hi, hg0 i hi, add_zero]
    | some a₀ =>
      have hrd : roundF R.P m₀ r st =
          (st.1 - freqVec R.P a₀, a₀ :: st.2.1, decide (r + 2 ≤ m₀)) := by
        unfold roundF; rw [ite_eq_left hflag]; simp only [hf]
      rw [hrd]
      have hact1 : G (R.rb o r + R.oAc) = 1 := by rw [hact, hf]; rfl
      refine ⟨?_, fun l hl => ?_, ?_, ?_, fun i hi => ?_⟩
      · rw [S.st0_val hr T, hact1, h.h0]
        simp only [Prod.fst_sub, freqVec]
        rw [zval_sub_one]
      · rw [S.stl_val hr T hl, S.diff_val hr hl,
          Finset.sum_eq_single (a₀ : ℕ) (fun b hb hne => by
            rw [hg b (Finset.mem_range.1 hb), hf, ite_eq_right (fun h' => hne (by
              have := Option.some.inj h'; rw [this])), zero_mul])
            (fun h' => absurd (Finset.mem_range.2 a₀.2) h'),
          hg a₀ a₀.2, hf, ite_eq_left rfl, one_mul, h.hl l hl]
        simp only [Prod.snd_sub, Pi.sub_apply, freqVec]
        rw [zval_sub]
        rfl
      · rw [S.sta_val hr T, hact1, one_mul, hm0]
        by_cases hc : r + 2 ≤ m₀
        · rw [ite_eq_left (by push_cast; omega), decide_eq_true hc]; rfl
        · rw [ite_eq_right (by push_cast; omega), decide_eq_false hc]; rfl
      · intro hd; rw [hm0]; have := of_decide_eq_true hd; push_cast; omega
      · rw [hgsum i hi, hg i hi, hf, List.count_cons]
        by_cases hab : a₀ = ⟨i, hi⟩
        · subst hab; simp
        · simp [hab]

/-- The first state represents the start of the model. -/
theorem rep0 (w : Grid R.M R.L) (hw0 : G pz = (w.1.val : ℤ))
    (hwl : ∀ l (hl : l < R.L), G (pz + 1 + l) = ((w.2 ⟨l, hl⟩).val : ℤ)) :
    R.Rep o 0 G (-w, ([] : List (Fin R.s)), decide (1 ≤ m₀)) := by
  refine ⟨?_, fun l hl => ?_, ?_, ?_, fun i hi => by simp⟩
  · show G o = _
    rw [S.m0_val, hw0]
    show _ = ((((-w).1).val : ℕ) : ℤ)
    rw [Prod.fst_neg, zval_neg]
  · show G (o + 1 + l) = _
    rw [S.coord_val hl, hwl l hl, Prod.snd_neg, Pi.neg_apply, zval_neg]
  · show G (o + R.L + 1) = _
    rw [S.act0_val, hm0]
    by_cases h1 : 1 ≤ m₀
    · rw [ite_eq_left ⟨by exact_mod_cast h1, by exact_mod_cast hmL⟩, decide_eq_true h1]; rfl
    · rw [ite_eq_right (fun h' => h1 (by exact_mod_cast h'.1)), decide_eq_false h1]; rfl
  · intro hd; rw [hm0]; have := of_decide_eq_true hd; push_cast; omega

/-- **The rounds of the block are the rounds of the model.** -/
theorem rep_run (w : Grid R.M R.L) (hw0 : G pz = (w.1.val : ℤ))
    (hwl : ∀ l (hl : l < R.L), G (pz + 1 + l) = ((w.2 ⟨l, hl⟩).val : ℤ)) :
    ∀ j ≤ R.L, R.Rep o j G (runF R.P m₀ 0 j (-w, ([] : List (Fin R.s)), decide (1 ≤ m₀)))
  | 0, _ => S.rep0 hm0 hmL w hw0 hwl
  | j + 1, hj => by
    rw [runF, Nat.zero_add]
    exact S.rep_succ hm0 hmL (by omega) (rep_run w hw0 hwl j (by omega))

omit hm0 hmL in
/-- The words `u_i`: the labels found. -/
theorem fin_u {st : St R.M R.L R.s} (h : R.Rep o R.L G st) (hlen : st.2.1.length ≤ R.L)
    {i : ℕ} (hi : i < R.s) :
    G (o + R.oFin + i) = if (⟨i, hi⟩ : Fin R.s) ∈ st.2.1 then 1 else 0 := by
  have hS : (sumE ((List.range R.L).map fun r =>
      var (R.rb o r + R.oCd + i * R.nC + R.L + 3))).eval G = ((st.2.1.count ⟨i, hi⟩ : ℕ) : ℤ) := by
    rw [eval_sumE, List.map_map, SelC.listSum_range, ← h.hc i hi]
    rfl
  have hcnt : st.2.1.count ⟨i, hi⟩ ≤ R.L := (List.count_le_length).trans hlen
  have hL := S.L_bd
  have hA' := S.A_le
  rw [S.atF (show i < R.s + 1 by omega), finE, ite_eq_left hi]
  rw [geZ_eq (x := ((st.2.1.count ⟨i, hi⟩ : ℕ) : ℤ) - 1) (by simp only [eval]; rw [hS])
    (S.inRb (by omega) (by omega))]
  by_cases hmem : (⟨i, hi⟩ : Fin R.s) ∈ st.2.1
  · have := List.count_pos_iff.2 hmem
    rw [ite_eq_left hmem, ite_eq_left (by omega)]
  · have := mt List.count_pos_iff.1 hmem
    rw [ite_eq_right hmem, ite_eq_right (by omega)]

/-- The word `ok`: the frequency left is `0`. -/
theorem fin_ok {st : St R.M R.L R.s} (h : R.Rep o R.L G st) :
    G (o + R.oFin + R.s) = if st.1 = 0 then 1 else 0 := by
  have T := h.sIn
  have hm := S.m0_bd
  have hA := S.M_bd
  have hA' := S.A_le
  have hLM := S.LM_bd
  have hS : (sumE ((List.range (R.L + 1)).map fun c => var (R.sb o R.L + c))).eval G =
      G (R.sb o R.L) + ∑ l ∈ Finset.range R.L, G (R.sb o R.L + 1 + l) := by
    rw [eval_sumE, List.map_map, SelC.listSum_range]
    show ∑ c ∈ Finset.range (R.L + 1), G (R.sb o R.L + c) = _
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1; omega
  have hnn : ∀ l ∈ Finset.range R.L, 0 ≤ G (R.sb o R.L + 1 + l) :=
    fun l hl => (T.hl l (Finset.mem_range.1 hl)).1
  have hsum0 : 0 ≤ ∑ l ∈ Finset.range R.L, G (R.sb o R.L + 1 + l) := Finset.sum_nonneg hnn
  have hsumle : ∑ l ∈ Finset.range R.L, G (R.sb o R.L + 1 + l) ≤ R.L * R.M := by
    calc _ ≤ ∑ _l ∈ Finset.range R.L, (R.M : ℤ) :=
          Finset.sum_le_sum fun l hl => (T.hl l (Finset.mem_range.1 hl)).2.le
      _ = R.L * R.M := by simp
  have hLM' : ((R.L : ℤ) + 1) * R.M = R.L * R.M + R.M := by ring
  have hz : st.1 = 0 ↔ G (R.sb o R.L) + ∑ l ∈ Finset.range R.L, G (R.sb o R.L + 1 + l) ≤ 0 := by
    constructor
    · intro h0
      have e0 : G (R.sb o R.L) = 0 := by rw [h.h0, h0]; simp
      have el : ∀ l ∈ Finset.range R.L, G (R.sb o R.L + 1 + l) = 0 := fun l hl => by
        rw [h.hl l (Finset.mem_range.1 hl), h0]; simp
      rw [e0, Finset.sum_eq_zero el]; simp
    · intro hle
      have e0 : G (R.sb o R.L) = 0 := by linarith [T.h0.1]
      have esum : ∑ l ∈ Finset.range R.L, G (R.sb o R.L + 1 + l) = 0 := by linarith [T.h0.1]
      have el := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 esum
      refine Prod.ext ?_ (funext fun l => ?_)
      · have := h.h0; rw [e0] at this
        exact (ZMod.val_eq_zero _).1 (by exact_mod_cast this.symm)
      · have := h.hl l l.2; rw [el l (Finset.mem_range.2 l.2)] at this
        exact (ZMod.val_eq_zero _).1 (by exact_mod_cast this.symm)
  rw [S.atF (show R.s < R.s + 1 by omega), finE, ite_eq_right (lt_irrefl _)]
  simp only [eval]
  rw [geZ_eq (x := (R.L : ℤ) - G o) rfl (S.inRb (by omega) (by omega)),
    ite_eq_left (by rw [hm0]; exact_mod_cast (show (0 : ℤ) ≤ R.L - m₀ by omega)), one_mul,
    geZ_eq (x := 0 - (sumE ((List.range (R.L + 1)).map fun c => var (R.sb o R.L + c))).eval G) rfl
      (S.inRb (by rw [hS]; linarith [T.h0.2]) (by rw [hS]; linarith [T.h0.1])), hS]
  by_cases hst : st.1 = 0
  · rw [ite_eq_left (by have := hz.1 hst; linarith), ite_eq_left hst]
  · rw [ite_eq_right (fun h' => hst (hz.2 (by linarith))), ite_eq_right hst]

end Model

/-- **The decoder block computes `decodeQ`.** For the grid `w` in the input words, the first word
is the degree `(-w).1`; the word `ok` is `1` iff `decodeQ P (-w)` accepts; and then the words `u_i`
are the memberships of the labels in the decoded multiset. -/
theorem dec_spec (w : Grid R.M R.L) (hw0 : G pz = (w.1.val : ℤ))
    (hwl : ∀ l (hl : l < R.L), G (pz + 1 + l) = ((w.2 ⟨l, hl⟩).val : ℤ)) :
    G o = ((((-w).1).val : ℕ) : ℤ) ∧
    G (o + R.oFin + R.s) = (match decodeQ (s := R.s) R.P (-w) with | some _ => 1 | none => 0) ∧
    ∀ μ, decodeQ (s := R.s) R.P (-w) = some μ → ∀ i (hi : i < R.s),
      G (o + R.oFin + i) = if (⟨i, hi⟩ : Fin R.s) ∈ μ then 1 else 0 := by
  have hG0 : G o = ((((-w).1).val : ℕ) : ℤ) := by
    rw [S.m0_val, hw0, Prod.fst_neg, zval_neg]
  refine ⟨hG0, ?_⟩
  by_cases hmL : ((-w).1).val ≤ R.L
  · have hrep := S.rep_run hG0 hmL w hw0 hwl R.L le_rfl
    have hlen := runF_length (s := R.s) R.P ((-w).1).val R.L 0
      (-w, ([] : List (Fin R.s)), decide (1 ≤ ((-w).1).val))
    simp only [List.length_nil, Nat.zero_add] at hlen
    rw [decodeQ_runF (s := R.s) R.P (-w) hmL]
    refine ⟨?_, fun μ hμ i hi => ?_⟩
    · rw [S.fin_ok hG0 hmL hrep]
      split_ifs <;> rfl
    · split_ifs at hμ with h0
      cases hμ
      rw [S.fin_u hrep hlen hi]
      by_cases hmem : (⟨i, hi⟩ : Fin R.s) ∈ (runF (s := R.s) R.P ((-w).1).val 0 R.L
          (-w, ([] : List (Fin R.s)), decide (1 ≤ ((-w).1).val))).2.1
      · rw [ite_eq_left hmem, ite_eq_left (Multiset.mem_coe.2 hmem)]
      · rw [ite_eq_right hmem, ite_eq_right (fun h' => hmem (Multiset.mem_coe.1 h'))]
  · rw [decodeQ_none (s := R.s) R.P (-w) (by omega)]
    exact ⟨S.ok_big (by rw [hG0]; exact_mod_cast (show R.L < ((-w).1).val by omega)),
      fun μ hμ => by cases hμ⟩

end QIn

end QPar

end FqC

end LinearQuerySynthesis
