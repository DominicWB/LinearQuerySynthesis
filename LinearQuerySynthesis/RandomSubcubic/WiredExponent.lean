import LinearQuerySynthesis.RandomSubcubic.GateExponent
import LinearQuerySynthesis.RandomSubcubic.ComplexWireChain

/-! Transport the rational-rank exponent to the physical product kernel used by
the signed complex screening and feedback circuits, including every copied
input and the final zero wire. One fixed formula serves all widths and sizes. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredExponent
open Exponent Bilinear BilinearEmit GateExponent ComplexWireChain
set_option maxHeartbeats 1500000

def impl (x : ℝ) (f : Fixed x) (C s h w : ℕ) : Kernel where
  k := f.k
  r := f.r
  q := Rational.clear f.formula
  hk := by have := f.side; omega
  hr := (Nat.mul_pos (by have := f.side; omega) (by have := f.side; omega)).trans_le f.dense
  h := h
  C := C
  w := w
  s := s

def coeff {k r} (q : Scheme k r) (C s : ℕ) :=
  11*(6+6*s+BooleanLower.guard k r C+3*q.den+1)+1

theorem width (x : ℝ) (f : Fixed x) (C s h w : ℕ) :
    (impl x f C s h w).W≤coeff (Rational.clear f.formula) C s*(w+h+1) := by
  dsimp [impl,Kernel.W,ComplexWire.width,SignedDivision.width,ExactProduct.divideBits,BooleanLower.bitWidth,coeff]
  ring_nf
  omega

theorem kernel (rankInput : RationalNineQuarters) (γ : ℝ) (hg : 0<γ) :
    ∃ (f : Fixed (9/4+γ)) (C s : ℕ) (B : ℝ), 0<B ∧
      ∀ (d h w : ℕ), 1≤d → f.k^h≤d*f.k →
        let k := impl (9/4+γ) f C s h w
        Certified k ∧ (k.cost:ℝ)≤ B*(d:ℝ)^(9/4+γ)*((w:ℝ)+h+1)^3 := by
  obtain ⟨f,C,m,s,B,hc,hm,hs,hB,core⟩ := exact_at_nine_quarters rankInput γ hg
  let A : ℝ := coeff (Rational.clear f.formula) C s
  let b : ℝ := 2*(f.k:ℝ)^2*A
  have ha : 0≤A := by dsimp [A]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  refine ⟨f,C,s,B+b+1,by linarith,?_⟩
  intro d h w hd pad
  let K := impl (9/4+γ) f C s h w
  let l := cells f.k h
  let x := IndexCost.contiguous f.k h 0
  let y := IndexCost.contiguous f.k h l
  have hx : Smaller x (2*l) := by intro i j; have := xy_lt f.k h i j; dsimp [x,IndexCost.contiguous,l]; omega
  have hy : Smaller y (2*l) := by intro i j; have := xy_lt f.k h i j; dsimp [y,IndexCost.contiguous,l]; omega
  have c := (core d h (2*l) w x y hd pad hx hy).1
  have eq : K.gs=exactList (Rational.clear f.formula) h (2*l) w C s x y :=
    ProductSetup.compiler_value .. 
  change ((exactList _ _ _ _ _ _ _ _).length : ℝ)≤_ at c
  rw [←eq] at c
  let H := (w:ℝ)+h+1
  let D := (d:ℝ)^(9/4+γ)
  have hr : 1≤(d:ℝ) := by exact_mod_cast hd
  have hD : 1≤D := Real.one_le_rpow hr (by positivity)
  have hH : 1≤H := by dsimp [H]; linarith [show (0:ℝ)≤w by positivity,show (0:ℝ)≤h by positivity]
  have hh : H≤H^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hH) (sq_nonneg H), sq_nonneg (H-1)]
  have d2 : (d:ℝ)^2≤D := by
    dsimp [D]
    rw [←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hr
    linarith
  have sizes : (l:ℝ)≤(d:ℝ)^2*(f.k:ℝ)^2 := by
    have m := Nat.mul_le_mul pad pad
    dsimp only [l,cells]; exact_mod_cast (by nlinarith only [m] : f.k^h*f.k^h≤d^2*f.k^2)
  have wcore : (K.W:ℝ) ≤ A*H := by
    dsimp only [K,A,H]
    exact_mod_cast width (9/4+γ) f C s h w
  have copy : (K.p:ℝ) ≤ b*D*H^3 := by
    change ((2*l*K.W:ℕ):ℝ)≤_
    push_cast
    calc
      _ ≤ 2*((d:ℝ)^2*f.k^2)*(A*H) := by gcongr
      _ = b*(d:ℝ)^2*H := by dsimp [b]; ring
      _ ≤ _ := by gcongr
  refine ⟨⟨Rational.certificate_clear _ f.coeffs, m,hc,hm,hs⟩,?_⟩
  change ((K.p+K.gs.length+1:ℕ):ℝ)≤(B+b+1)*D*H^3
  push_cast
  have one : 1≤D*H^3 := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hH)
  change (K.gs.length:ℝ)≤B*D*H^3 at c
  nlinarith only [copy,c,one]

/-- Charging arbitrary repeat counts for each *physical* product: the
right hand side grows with the sum of the multiplicities, not a product of
the recursion depths. Works with nonuniform work widths. -/
theorem ledger {ι : Type*} [Fintype ι] (K : ι → Kernel) (times : ι → ℕ)
    (B U P : ℝ) (caps : ∀ i, (K i).cost≤B*U*P^3) :
    (∑ i : ι, times i*(K i).cost : ℕ) ≤ (∑ i : ι, (times i:ℝ))*B*U*P^3 := by
  push_cast
  calc
    _ ≤ ∑ i, (times i:ℝ)*(B*U*P^3) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (caps i) (Nat.cast_nonneg _)
    _ = _ := by simp [Finset.sum_mul,mul_assoc]

end LinearQuerySynthesis.RandomSubcubic.WiredExponent
