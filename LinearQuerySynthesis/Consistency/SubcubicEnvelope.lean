import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Theorem J.1, Eq. (J.1): the envelope of the bound shape and its calculus -/

/-! ## Section definitions (`envelope`, `Poly`, `PolyN`, `PolyC`, `Quad`, ...) -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section

/-- Right-hand side of Eq. (J.1): `K N^{9/4+γ} (1+n+p+r)^c` with `N = 2^n`.
`oracle_synthesis_10-12-26.tex:2737`: "C_γ N^{9/4+γ}(1+n+p+r_δ)^{c_γ}". -/
def envelope (K : ℝ) (c : ℕ) (γ : ℝ) (n p r : ℕ) : ℝ :=
  K*((2:ℝ)^n)^(9/4+γ)*(((1+n+p+r : ℕ):ℝ))^c

/-- Polynomial bound: `f n p r ≤ K (1+n+p+r)^c` for all `n p r`. -/
def Poly (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ (K : ℝ) (c : ℕ), ∀ n p r, f n p r ≤ K*(((1+n+p+r : ℕ):ℝ))^c

/-- `Poly` in the natural numbers. -/
def PolyN (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ (K c : ℕ), ∀ n p r, f n p r ≤ K*(1+n+p+r)^c

/-- Auxiliary specification `PolyC`. -/
def PolyC (f : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop := ∀ C₀, Poly (f C₀)

/-- `N^2 poly(n+p+r)` with `N = 2^n`. -/
def Quad (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ (K : ℝ) (c : ℕ), ∀ n p r, f n p r ≤ K*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^c

/-- Bounded by the envelope of Eq. (J.1). -/
def Enveloped (γ : ℝ) (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ (K : ℝ) (c : ℕ), ∀ n p r, f n p r ≤ envelope K c γ n p r

/-- `Enveloped` with constants depending on `C₀`. -/
def EnvelopedC (γ : ℝ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop := ∀ C₀, Enveloped γ (f C₀)

/-- The common form: `f ≤ K B (1+n+p+r)^c`. -/
def Scaled (B f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ (K : ℝ) (c : ℕ), ∀ n p r, f n p r ≤ K*B n p r*(((1+n+p+r : ℕ):ℝ))^c

theorem one_le_size (n p r : ℕ) : (1:ℝ) ≤ ((1+n+p+r : ℕ):ℝ) := by
  exact_mod_cast (by omega : 1 ≤ 1+n+p+r)

theorem size_pow_nonneg (n p r c : ℕ) : (0:ℝ) ≤ (((1+n+p+r : ℕ):ℝ))^c :=
  pow_nonneg (Nat.cast_nonneg _) _

/-- Larger constants give a larger bound. -/
theorem scale_mono {K K' b : ℝ} {c c' : ℕ} (n p r : ℕ) (hb : 0 ≤ b) (hK' : 0 ≤ K') (hK : K ≤ K')
    (hc : c ≤ c') : K*b*(((1+n+p+r : ℕ):ℝ))^c ≤ K'*b*(((1+n+p+r : ℕ):ℝ))^c' := by
  have h1 : (((1+n+p+r : ℕ):ℝ))^c ≤ (((1+n+p+r : ℕ):ℝ))^c' :=
    pow_le_pow_right₀ (one_le_size n p r) hc
  calc K*b*(((1+n+p+r : ℕ):ℝ))^c ≤ K'*b*(((1+n+p+r : ℕ):ℝ))^c :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hb) (size_pow_nonneg n p r c)
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg hK' hb)

theorem two_pow_rpow_nonneg (n : ℕ) (a : ℝ) : (0:ℝ) ≤ ((2:ℝ)^n)^a :=
  Real.rpow_nonneg (pow_nonneg (by norm_num) _) _

theorem envelope_nonneg {K : ℝ} (c : ℕ) (γ : ℝ) (n p r : ℕ) (hK : 0 ≤ K) :
    0 ≤ envelope K c γ n p r :=
  mul_nonneg (mul_nonneg hK (two_pow_rpow_nonneg n _)) (size_pow_nonneg n p r c)

theorem envelope_mono {K K' : ℝ} {c c' : ℕ} (γ : ℝ) (n p r : ℕ) (hK' : 0 ≤ K') (hK : K ≤ K')
    (hc : c ≤ c') : envelope K c γ n p r ≤ envelope K' c' γ n p r :=
  scale_mono n p r (two_pow_rpow_nonneg n _) hK' hK hc

/-! ### The common form -/

namespace Scaled
variable {B f g : ℕ → ℕ → ℕ → ℝ}

theorem mono (hfg : ∀ n p r, f n p r ≤ g n p r) (hg : Scaled B g) : Scaled B f :=
  let ⟨K,c,h⟩ := hg
  ⟨K,c,fun n p r => (hfg n p r).trans (h n p r)⟩

/-- Any larger constants serve; in particular `K` can be taken nonnegative. -/
theorem raise (hB : ∀ n p r, 0 ≤ B n p r) (hf : Scaled B f) (K₀ : ℝ) (c₀ : ℕ) :
    ∃ (K : ℝ) (c : ℕ), K₀ ≤ K ∧ 0 ≤ K ∧ c₀ ≤ c ∧
      ∀ n p r, f n p r ≤ K*B n p r*(((1+n+p+r : ℕ):ℝ))^c := by
  obtain ⟨K,c,h⟩ := hf
  refine ⟨max (max K K₀) 0,max c c₀,(le_max_right K K₀).trans (le_max_left _ _),le_max_right _ _,
    le_max_right _ _,fun n p r => (h n p r).trans ?_⟩
  exact scale_mono n p r (hB n p r) (le_max_right _ _) ((le_max_left K K₀).trans (le_max_left _ _))
    (le_max_left _ _)

/-- One pair of constants for two bounds. -/
theorem common (hB : ∀ n p r, 0 ≤ B n p r) (hf : Scaled B f) (hg : Scaled B g) :
    ∃ (K : ℝ) (c : ℕ), 0 ≤ K ∧ ∀ n p r, f n p r ≤ K*B n p r*(((1+n+p+r : ℕ):ℝ))^c ∧
      g n p r ≤ K*B n p r*(((1+n+p+r : ℕ):ℝ))^c := by
  obtain ⟨K₁,c₁,-,h0,-,h₁⟩ := raise hB hf 0 0
  obtain ⟨K₂,c₂,k,-,c,h₂⟩ := raise hB hg K₁ c₁
  exact ⟨K₂,c₂,h0.trans k,fun n p r =>
    ⟨(h₁ n p r).trans (scale_mono n p r (hB n p r) (h0.trans k) k c),h₂ n p r⟩⟩

theorem add (hB : ∀ n p r, 0 ≤ B n p r) (hf : Scaled B f) (hg : Scaled B g) :
    Scaled B (fun n p r => f n p r + g n p r) := by
  obtain ⟨K,c,-,h⟩ := common hB hf hg
  refine ⟨K+K,c,fun n p r => ?_⟩
  calc f n p r + g n p r ≤ K*B n p r*(((1+n+p+r : ℕ):ℝ))^c+K*B n p r*(((1+n+p+r : ℕ):ℝ))^c :=
        add_le_add (h n p r).1 (h n p r).2
    _ = _ := by ring

theorem max (hB : ∀ n p r, 0 ≤ B n p r) (hf : Scaled B f) (hg : Scaled B g) :
    Scaled B (fun n p r => max (f n p r) (g n p r)) := by
  obtain ⟨K,c,-,h⟩ := common hB hf hg
  exact ⟨K,c,fun n p r => max_le (h n p r).1 (h n p r).2⟩

/-- Product with a nonnegative polynomial factor. -/
theorem poly_mul (hB : ∀ n p r, 0 ≤ B n p r) {h : ℕ → ℕ → ℕ → ℝ} (hh : Poly h)
    (h0 : ∀ n p r, 0 ≤ h n p r) (hf : Scaled B f) : Scaled B (fun n p r => h n p r*f n p r) := by
  obtain ⟨Kh,ch,hh⟩ := hh
  obtain ⟨K,c,-,K0,-,hf⟩ := raise hB hf 0 0
  refine ⟨Kh*K,ch+c,fun n p r => ?_⟩
  have e0 : 0 ≤ K*B n p r*(((1+n+p+r : ℕ):ℝ))^c :=
    mul_nonneg (mul_nonneg K0 (hB n p r)) (size_pow_nonneg n p r c)
  calc h n p r*f n p r ≤ h n p r*(K*B n p r*(((1+n+p+r : ℕ):ℝ))^c) :=
        mul_le_mul_of_nonneg_left (hf n p r) (h0 n p r)
    _ ≤ (Kh*(((1+n+p+r : ℕ):ℝ))^ch)*(K*B n p r*(((1+n+p+r : ℕ):ℝ))^c) :=
        mul_le_mul_of_nonneg_right (hh n p r) e0
    _ = _ := by ring

/-- Sum over `J` levels of terms bounded by a common `g`, with `J` polynomial. -/
theorem sum (hB : ∀ n p r, 0 ≤ B n p r) {J : ℕ → ℕ → ℕ → ℕ} {f : ℕ → ℕ → ℕ → ℕ → ℝ}
    (hJ : Poly (fun n p r => (J n p r : ℝ))) (hg : Scaled B g)
    (hf : ∀ n p r i, i<J n p r → f n p r i ≤ g n p r) :
    Scaled B (fun n p r => ∑ i ∈ Finset.range (J n p r), f n p r i) := by
  refine (poly_mul hB hJ (fun _ _ _ => Nat.cast_nonneg _) hg).mono fun n p r => ?_
  calc ∑ i ∈ Finset.range (J n p r), f n p r i ≤ ∑ _i ∈ Finset.range (J n p r), g n p r :=
        Finset.sum_le_sum fun i hi => hf n p r i (Finset.mem_range.mp hi)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

/-- Change of the scale `B` up to a constant factor. -/
theorem rebase (hB : ∀ n p r, 0 ≤ B n p r) {B' : ℕ → ℕ → ℕ → ℝ} (M : ℝ)
    (hM : ∀ n p r, B n p r ≤ M*B' n p r) (hf : Scaled B f) : Scaled B' f := by
  obtain ⟨K,c,-,K0,-,h⟩ := raise hB hf 0 0
  refine ⟨K*M,c,fun n p r => (h n p r).trans ?_⟩
  calc K*B n p r*(((1+n+p+r : ℕ):ℝ))^c ≤ K*(M*B' n p r)*(((1+n+p+r : ℕ):ℝ))^c :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM n p r) K0) (size_pow_nonneg n p r c)
    _ = _ := by ring

/-- The scale times a polynomial. -/
theorem scale_mul (hB : ∀ n p r, 0 ≤ B n p r) (hg : Poly g) :
    Scaled B (fun n p r => B n p r*g n p r) := by
  obtain ⟨K,c,h⟩ := hg
  refine ⟨K,c,fun n p r => ?_⟩
  calc B n p r*g n p r ≤ B n p r*(K*(((1+n+p+r : ℕ):ℝ))^c) :=
        mul_le_mul_of_nonneg_left (h n p r) (hB n p r)
    _ = _ := by ring

end Scaled

theorem poly_iff {f : ℕ → ℕ → ℕ → ℝ} : Poly f ↔ Scaled (fun _ _ _ => 1) f := by
  constructor
  · rintro ⟨K,c,h⟩; exact ⟨K,c,fun n p r => by rw [mul_one]; exact h n p r⟩
  · rintro ⟨K,c,h⟩; exact ⟨K,c,fun n p r => by rw [← mul_one K]; exact h n p r⟩

theorem quad_iff {f : ℕ → ℕ → ℕ → ℝ} : Quad f ↔ Scaled (fun n _ _ => ((2:ℝ)^n)^2) f := Iff.rfl

theorem env_iff {γ : ℝ} {f : ℕ → ℕ → ℕ → ℝ} :
    Enveloped γ f ↔ Scaled (fun n _ _ => ((2:ℝ)^n)^(9/4+γ)) f := Iff.rfl

private theorem one_nonneg' : ∀ _n _p _r : ℕ, (0:ℝ) ≤ 1 := fun _ _ _ => zero_le_one
private theorem sq_nonneg' : ∀ n _p _r : ℕ, (0:ℝ) ≤ ((2:ℝ)^n)^2 := fun _ _ _ => sq_nonneg _
private theorem rp_nonneg' (γ : ℝ) : ∀ n _p _r : ℕ, (0:ℝ) ≤ ((2:ℝ)^n)^(9/4+γ) :=
  fun n _ _ => two_pow_rpow_nonneg n _

/-! ### `Poly` -/

namespace Poly
variable {f g : ℕ → ℕ → ℕ → ℝ}

theorem mono (hfg : ∀ n p r, f n p r ≤ g n p r) (hg : Poly g) : Poly f :=
  poly_iff.mpr ((poly_iff.mp hg).mono hfg)

theorem const (a : ℝ) : Poly (fun _ _ _ => a) := ⟨a,0,fun _ _ _ => by rw [pow_zero,mul_one]⟩

theorem size : Poly (fun n p r => (((1+n+p+r : ℕ):ℝ))) := ⟨1,1,fun _ _ _ => by rw [pow_one,one_mul]⟩

theorem var_n : Poly (fun n _ _ => (n:ℝ)) :=
  size.mono fun n p r => show (n:ℝ) ≤ ((1+n+p+r : ℕ):ℝ) by exact_mod_cast (by omega : n ≤ 1+n+p+r)
theorem var_p : Poly (fun _ p _ => (p:ℝ)) :=
  size.mono fun n p r => show (p:ℝ) ≤ ((1+n+p+r : ℕ):ℝ) by exact_mod_cast (by omega : p ≤ 1+n+p+r)
theorem var_r : Poly (fun _ _ r => (r:ℝ)) :=
  size.mono fun n p r => show (r:ℝ) ≤ ((1+n+p+r : ℕ):ℝ) by exact_mod_cast (by omega : r ≤ 1+n+p+r)

theorem raise (hf : Poly f) (K₀ : ℝ) (c₀ : ℕ) : ∃ (K : ℝ) (c : ℕ), K₀ ≤ K ∧ 0 ≤ K ∧ c₀ ≤ c ∧
    ∀ n p r, f n p r ≤ K*(((1+n+p+r : ℕ):ℝ))^c := by
  obtain ⟨K,c,a,b,d,h⟩ := (poly_iff.mp hf).raise one_nonneg' K₀ c₀
  exact ⟨K,c,a,b,d,fun n p r => by simpa only [mul_one] using h n p r⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun n p r => f n p r+g n p r) :=
  poly_iff.mpr ((poly_iff.mp hf).add one_nonneg' (poly_iff.mp hg))

theorem max (hf : Poly f) (hg : Poly g) : Poly (fun n p r => max (f n p r) (g n p r)) :=
  poly_iff.mpr ((poly_iff.mp hf).max one_nonneg' (poly_iff.mp hg))

/-- Products: the left factor nonnegative. -/
theorem mul (hf : Poly f) (hg : Poly g) (hf0 : ∀ n p r, 0 ≤ f n p r) :
    Poly (fun n p r => f n p r*g n p r) :=
  poly_iff.mpr ((poly_iff.mp hg).poly_mul one_nonneg' hf hf0)

theorem pow (hf : Poly f) (hf0 : ∀ n p r, 0 ≤ f n p r) (k : ℕ) :
    Poly (fun n p r => f n p r^k) := by
  induction k with
  | zero => simpa only [pow_zero] using const 1
  | succ k ih => simpa only [pow_succ'] using mul hf ih hf0

theorem sum {J : ℕ → ℕ → ℕ → ℕ} {f : ℕ → ℕ → ℕ → ℕ → ℝ}
    (hJ : Poly (fun n p r => (J n p r : ℝ))) (hg : Poly g)
    (hf : ∀ n p r i, i<J n p r → f n p r i ≤ g n p r) :
    Poly (fun n p r => ∑ i ∈ Finset.range (J n p r), f n p r i) :=
  poly_iff.mpr ((poly_iff.mp hg).sum one_nonneg' hJ hf)

/-- `Poly → Quad`. -/
theorem quad (hf : Poly f) : Quad f :=
  quad_iff.mpr ((poly_iff.mp hf).rebase one_nonneg' 1 fun n _ _ => show (1:ℝ) ≤ 1*((2:ℝ)^n)^2 by
    rw [one_mul]; exact one_le_pow₀ (one_le_pow₀ (by norm_num)))

/-- `Poly → Enveloped` when the exponent `9/4+γ` is nonnegative. -/
theorem env {γ : ℝ} (hγ : 0 ≤ 9/4+γ) (hf : Poly f) : Enveloped γ f :=
  env_iff.mpr ((poly_iff.mp hf).rebase one_nonneg' 1 fun n _ _ => show (1:ℝ) ≤ 1*((2:ℝ)^n)^(9/4+γ) by
    rw [one_mul]; exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) hγ)

end Poly

/-! ### `PolyN` -/

namespace PolyN
variable {f g : ℕ → ℕ → ℕ → ℕ}

theorem real (hf : PolyN f) : Poly (fun n p r => (f n p r : ℝ)) :=
  let ⟨K,c,h⟩ := hf
  ⟨K,c,fun n p r => show ((f n p r : ℕ):ℝ) ≤ (K:ℝ)*(((1+n+p+r : ℕ):ℝ))^c by exact_mod_cast h n p r⟩

theorem mono (hfg : ∀ n p r, f n p r ≤ g n p r) (hg : PolyN g) : PolyN f :=
  let ⟨K,c,h⟩ := hg
  ⟨K,c,fun n p r => (hfg n p r).trans (h n p r)⟩

theorem const (a : ℕ) : PolyN (fun _ _ _ => a) := ⟨a,0,fun _ _ _ => by rw [pow_zero,mul_one]⟩
theorem size : PolyN (fun n p r => 1+n+p+r) := ⟨1,1,fun _ _ _ => by rw [pow_one,one_mul]⟩
theorem var_n : PolyN (fun n _ _ => n) := size.mono fun n p r => show n ≤ 1+n+p+r by omega
theorem var_p : PolyN (fun _ p _ => p) := size.mono fun n p r => show p ≤ 1+n+p+r by omega
theorem var_r : PolyN (fun _ _ r => r) := size.mono fun n p r => show r ≤ 1+n+p+r by omega

private theorem lift {K K' c c' : ℕ} (n p r : ℕ) (hK : K ≤ K') (hc : c ≤ c') :
    K*(1+n+p+r)^c ≤ K'*(1+n+p+r)^c' :=
  Nat.mul_le_mul hK (Nat.pow_le_pow_right (by omega) hc)

theorem common (hf : PolyN f) (hg : PolyN g) : ∃ (K c : ℕ), ∀ n p r,
    f n p r ≤ K*(1+n+p+r)^c ∧ g n p r ≤ K*(1+n+p+r)^c := by
  obtain ⟨K₁,c₁,h₁⟩ := hf
  obtain ⟨K₂,c₂,h₂⟩ := hg
  exact ⟨max K₁ K₂,max c₁ c₂,fun n p r =>
    ⟨(h₁ n p r).trans (lift n p r (le_max_left _ _) (le_max_left _ _)),
     (h₂ n p r).trans (lift n p r (le_max_right _ _) (le_max_right _ _))⟩⟩

theorem add (hf : PolyN f) (hg : PolyN g) : PolyN (fun n p r => f n p r+g n p r) := by
  obtain ⟨K,c,h⟩ := common hf hg
  exact ⟨K+K,c,fun n p r => (Nat.add_le_add (h n p r).1 (h n p r).2).trans_eq (Nat.add_mul ..).symm⟩

theorem max (hf : PolyN f) (hg : PolyN g) : PolyN (fun n p r => max (f n p r) (g n p r)) := by
  obtain ⟨K,c,h⟩ := common hf hg
  exact ⟨K,c,fun n p r => max_le (h n p r).1 (h n p r).2⟩

theorem mul (hf : PolyN f) (hg : PolyN g) : PolyN (fun n p r => f n p r*g n p r) := by
  obtain ⟨K₁,c₁,h₁⟩ := hf
  obtain ⟨K₂,c₂,h₂⟩ := hg
  refine ⟨K₁*K₂,c₁+c₂,fun n p r => (Nat.mul_le_mul (h₁ n p r) (h₂ n p r)).trans_eq ?_⟩
  rw [pow_add]; ring

theorem pow (hf : PolyN f) (k : ℕ) : PolyN (fun n p r => f n p r^k) := by
  induction k with
  | zero => simpa only [pow_zero] using const 1
  | succ k ih => simpa only [pow_succ] using mul ih hf

theorem sum {J : ℕ → ℕ → ℕ → ℕ} {f : ℕ → ℕ → ℕ → ℕ → ℕ} (hJ : PolyN J) (hg : PolyN g)
    (hf : ∀ n p r i, i<J n p r → f n p r i ≤ g n p r) :
    PolyN (fun n p r => ∑ i ∈ Finset.range (J n p r), f n p r i) := by
  refine (mul hJ hg).mono fun n p r => ?_
  calc ∑ i ∈ Finset.range (J n p r), f n p r i ≤ ∑ _i ∈ Finset.range (J n p r), g n p r :=
        Finset.sum_le_sum fun i hi => hf n p r i (Finset.mem_range.mp hi)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,smul_eq_mul]

/-- A uniform bound for an indexed family from a polynomial majorant. -/
theorem uniform {ι : Type} {g : ℕ → ℕ → ℕ → ℕ} {P : ℕ → ℕ → ℕ → ι → Prop}
    {f : ℕ → ℕ → ℕ → ι → ℕ} (hg : PolyN g) (hf : ∀ n p r i, P n p r i → f n p r i ≤ g n p r) :
    ∃ (K c : ℕ), ∀ n p r i, P n p r i → f n p r i ≤ K*(1+n+p+r)^c :=
  let ⟨K,c,h⟩ := hg
  ⟨K,c,fun n p r i hi => (hf n p r i hi).trans (h n p r)⟩

end PolyN

/-! ### `Quad` -/

namespace Quad
variable {f g : ℕ → ℕ → ℕ → ℝ}

theorem mono (hfg : ∀ n p r, f n p r ≤ g n p r) (hg : Quad g) : Quad f :=
  quad_iff.mpr ((quad_iff.mp hg).mono hfg)

theorem add (hf : Quad f) (hg : Quad g) : Quad (fun n p r => f n p r+g n p r) :=
  quad_iff.mpr ((quad_iff.mp hf).add sq_nonneg' (quad_iff.mp hg))

theorem max (hf : Quad f) (hg : Quad g) : Quad (fun n p r => max (f n p r) (g n p r)) :=
  quad_iff.mpr ((quad_iff.mp hf).max sq_nonneg' (quad_iff.mp hg))

theorem poly_mul {h : ℕ → ℕ → ℕ → ℝ} (hh : Poly h) (h0 : ∀ n p r, 0 ≤ h n p r) (hf : Quad f) :
    Quad (fun n p r => h n p r*f n p r) :=
  quad_iff.mpr ((quad_iff.mp hf).poly_mul sq_nonneg' hh h0)

theorem sum {J : ℕ → ℕ → ℕ → ℕ} {f : ℕ → ℕ → ℕ → ℕ → ℝ}
    (hJ : Poly (fun n p r => (J n p r : ℝ))) (hg : Quad g)
    (hf : ∀ n p r i, i<J n p r → f n p r i ≤ g n p r) :
    Quad (fun n p r => ∑ i ∈ Finset.range (J n p r), f n p r i) :=
  quad_iff.mpr ((quad_iff.mp hg).sum sq_nonneg' hJ hf)

/-- `(2^(n+m))^2 poly` is `N^2 poly`. -/
theorem two_pow (m : ℕ) (hg : Poly g) : Quad (fun n p r => ((2:ℝ)^(n+m))^2*g n p r) := by
  refine quad_iff.mpr (((Scaled.scale_mul (B:=fun n _ _ => ((2:ℝ)^(n+m))^2)
    (fun _ _ _ => sq_nonneg _) hg)).rebase (fun _ _ _ => sq_nonneg _) (((2:ℝ)^m)^2) fun n _ _ => ?_)
  exact le_of_eq (show ((2:ℝ)^(n+m))^2 = ((2:ℝ)^m)^2*((2:ℝ)^n)^2 by ring)

/-- `N^2 poly ≤ envelope` (`9/4+γ ≥ 2`). -/
theorem env {γ : ℝ} (hγ : 2 ≤ 9/4+γ) (hf : Quad f) : Enveloped γ f :=
  env_iff.mpr ((quad_iff.mp hf).rebase sq_nonneg' 1 fun n _ _ => show ((2:ℝ)^n)^2 ≤ 1*((2:ℝ)^n)^(9/4+γ) by
    rw [one_mul,← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hγ)

end Quad

/-! ### `Enveloped` -/

namespace Enveloped
variable {γ : ℝ} {f g : ℕ → ℕ → ℕ → ℝ}

theorem mono (hfg : ∀ n p r, f n p r ≤ g n p r) (hg : Enveloped γ g) : Enveloped γ f :=
  env_iff.mpr ((env_iff.mp hg).mono hfg)

/-- Any larger constants serve. -/
theorem raise (hf : Enveloped γ f) (K₀ : ℝ) (c₀ : ℕ) : ∃ (K : ℝ) (c : ℕ), K₀ ≤ K ∧ 0 ≤ K ∧ c₀ ≤ c ∧
    ∀ n p r, f n p r ≤ envelope K c γ n p r :=
  (env_iff.mp hf).raise (rp_nonneg' γ) K₀ c₀

/-- One pair of constants `(K, c)` serving two enveloped bounds simultaneously (used in `count_eval` and `G6.classical_claim_machine`). -/
theorem common (hf : Enveloped γ f) (hg : Enveloped γ g) : ∃ (K : ℝ) (c : ℕ), 0 ≤ K ∧
    ∀ n p r, f n p r ≤ envelope K c γ n p r ∧ g n p r ≤ envelope K c γ n p r :=
  (env_iff.mp hf).common (rp_nonneg' γ) (env_iff.mp hg)

theorem add (hf : Enveloped γ f) (hg : Enveloped γ g) : Enveloped γ (fun n p r => f n p r+g n p r) :=
  env_iff.mpr ((env_iff.mp hf).add (rp_nonneg' γ) (env_iff.mp hg))

theorem max (hf : Enveloped γ f) (hg : Enveloped γ g) : Enveloped γ (fun n p r => max (f n p r) (g n p r)) :=
  env_iff.mpr ((env_iff.mp hf).max (rp_nonneg' γ) (env_iff.mp hg))

theorem poly_mul {h : ℕ → ℕ → ℕ → ℝ} (hh : Poly h) (h0 : ∀ n p r, 0 ≤ h n p r) (hf : Enveloped γ f) :
    Enveloped γ (fun n p r => h n p r*f n p r) :=
  env_iff.mpr ((env_iff.mp hf).poly_mul (rp_nonneg' γ) hh h0)

theorem sum {J : ℕ → ℕ → ℕ → ℕ} {f : ℕ → ℕ → ℕ → ℕ → ℝ}
    (hJ : Poly (fun n p r => (J n p r : ℝ))) (hg : Enveloped γ g)
    (hf : ∀ n p r i, i<J n p r → f n p r i ≤ g n p r) :
    Enveloped γ (fun n p r => ∑ i ∈ Finset.range (J n p r), f n p r i) :=
  env_iff.mpr ((env_iff.mp hg).sum (rp_nonneg' γ) hJ hf)

/-- `(2^(n+m))^a poly ≤ envelope` for every real `a ≤ 9/4+γ`: the form of
`ComplexStageExponent.linked` (`xsize n = 2^(n+2)`, `a = 9/4+γ`). -/
theorem rpow (a : ℝ) (ha : a ≤ 9/4+γ) (m : ℕ) (hg : Poly g) :
    Enveloped γ (fun n p r => ((2:ℝ)^(n+m))^a*g n p r) := by
  refine env_iff.mpr (((Scaled.scale_mul (B:=fun n _ _ => ((2:ℝ)^(n+m))^a)
    (fun n _ _ => two_pow_rpow_nonneg (n+m) a) hg)).rebase (fun n _ _ => two_pow_rpow_nonneg (n+m) a)
    (((2:ℝ)^m)^a) fun n _ _ => ?_)
  have h2 : (0:ℝ) ≤ (2:ℝ)^n := pow_nonneg (by norm_num) _
  have h3 : (0:ℝ) ≤ (2:ℝ)^m := pow_nonneg (by norm_num) _
  show ((2:ℝ)^(n+m))^a ≤ ((2:ℝ)^m)^a*((2:ℝ)^n)^(9/4+γ)
  rw [pow_add,Real.mul_rpow h2 h3,mul_comm (((2:ℝ)^n)^a)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) ha)
    (Real.rpow_nonneg h3 a)

/-- Natural powers: `(2^(n+m))^k poly ≤ envelope` for `k ≤ 9/4+γ`. -/
theorem pow (k m : ℕ) (hk : (k:ℝ) ≤ 9/4+γ) (hg : Poly g) :
    Enveloped γ (fun n p r => ((2:ℝ)^(n+m))^k*g n p r) := by
  refine (rpow (γ:=γ) k hk m hg).mono fun n p r => le_of_eq ?_
  show ((2:ℝ)^(n+m))^k*g n p r = ((2:ℝ)^(n+m))^(k:ℝ)*g n p r
  rw [Real.rpow_natCast]

/-- Auxiliary specification `sq`. -/
theorem sq (hγ : -1/4 ≤ γ) (hg : Poly g) : Enveloped γ (fun n p r => ((2:ℝ)^n)^2*g n p r) :=
  ((Quad.two_pow 0 hg).env (by linarith)).mono fun n p r =>
    show ((2:ℝ)^n)^2*g n p r ≤ ((2:ℝ)^(n+0))^2*g n p r by rw [Nat.add_zero]

end Enveloped

/-! ### Constants depending on `C₀` -/

theorem PolyC.env {γ : ℝ} (hγ : 0 ≤ 9/4+γ) {f : ℕ → ℕ → ℕ → ℕ → ℝ} (hf : PolyC f) : EnvelopedC γ f :=
  fun C₀ => (hf C₀).env hγ

end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile
