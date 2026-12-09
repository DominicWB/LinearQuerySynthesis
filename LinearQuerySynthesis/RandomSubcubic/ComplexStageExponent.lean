import LinearQuerySynthesis.RandomSubcubic.ComplexStageSchedule
import LinearQuerySynthesis.RandomSubcubic.GateExponent

/-! Transfer the published rational-rank interface all the way to the
*linked* product actually executed by screening and Horner. The quadratic
term counts every input copy added by wiring to previous outputs. Constants
are independent of the level, dimension, precision, confidence, and tape. -/
namespace LinearQuerySynthesis.RandomSubcubic.ComplexStageExponent
open ComplexStageSchedule ComplexStageKernel ComplexWireChain Bilinear BilinearEmit IndexCost Exponent

set_option maxHeartbeats 1600000

def xsize (n : ℕ) := 2^(n+2)
noncomputable def ysize (C₀ n p : ℕ) := 64*U n p*(U n p+G C₀ n)+n+3

theorem linked (extRank : RationalNineQuarters) (γ : ℝ) (hg : 0<γ) :
    ∃ (f : Fixed (9/4+γ)) (C S : ℕ) (B : ℝ),
      0<B ∧ ∀ (C₀ n p i : ℕ), i<PublicDepth.levels n →
      let A := shape C₀ n p i
      let q := Rational.clear f.formula
      let K := A.kernel q f.side (Nat.zero_lt_of_lt (lt_of_lt_of_le
        (Nat.one_lt_pow (by decide : (2:ℕ)≠0) f.side) (by simpa [pow_two] using f.dense))) C S
      Certified K ∧ (K.cost : ℝ) ≤
        2*(f.k*(xsize n):ℕ)^2*(coeff q C S*(ysize C₀ n p):ℕ)+1+
        B*((xsize n:ℕ):ℝ)^(9/4+γ)*((ysize C₀ n p:ℕ):ℝ)^3 := by
  obtain ⟨f,C,m,S,B,hm,hp,hs,Bp,alg⟩ := GateExponent.exact_at_nine_quarters extRank γ hg
  refine ⟨f,C,S,B,Bp,?_⟩
  intro C₀ n p i hi
  let A := shape C₀ n p i
  let q := Rational.clear f.formula
  have rk : 0<f.r := Nat.zero_lt_of_lt (lt_of_lt_of_le (Nat.one_lt_pow (by decide : (2:ℕ)≠0) f.side)
    (by simpa only [pow_two] using f.dense))
  let K := A.kernel q f.side rk C S
  have cert : Certified K := A.valid q f.side rk (Rational.certificate_clear f.formula f.coeffs) ⟨m,hm,hp,hs⟩
  refine ⟨cert,?_⟩
  let h := K.h
  let d := xsize n
  let Y := ysize C₀ n p
  have wd : K.W≤coeff q C S*Y := kernelWidth C₀ n p i hi q f.side rk C S
  obtain ⟨ bounds,_,_,hc ⟩ := ComplexStageSchedule.scheduled C₀ n p i hi
  have pad : K.k^h≤K.k*d := by
    have A' : A.sideCap≤d := hc
    by_cases small : 1<A.sideCap
    · have pr := Nat.pow_pred_clog_lt_self f.side small
      have cp := Nat.clog_pos f.side small
      have eq := Nat.succ_pred_eq_of_pos cp
      change f.k ^ Nat.clog f.k A.sideCap ≤ f.k*d
      conv_lhs => rw [←eq, pow_succ,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (pr.le.trans A')
    · have s1 : A.sideCap=1 := by unfold Shape.sideCap at *;omega
      change f.k^Nat.clog f.k A.sideCap ≤ f.k*d
      rw [s1,Nat.clog_one_right,pow_zero]
      exact Nat.mul_pos (Nat.zero_lt_of_lt f.side) (Nat.two_pow_pos _)
  have hk : 2≤f.k := f.side
  have hh : h ≤ n+2 := Nat.clog_le_of_le_pow (hc.trans (Nat.pow_le_pow_left hk _))
  have hu : 1≤U n p := (by omega : 1≤128+n).trans (cap ..)
  have hw : K.w ≤ 64*U n p*(U n p+G C₀ n) := (bounds.width hu).1
  have hy : K.w+h+1 ≤ Y := by dsimp only [Y,ysize];omega
  let L := cells f.k h
  let r0 := contiguous f.k h 0
  let r1 := contiguous f.k h L
  have s0 : Smaller r0 (2*L) := by intro i j; have := xy_lt f.k h i j; unfold r0 contiguous;dsimp [L] at *;omega
  have s1 : Smaller r1 (2*L) := by intro i j; have := xy_lt f.k h i j; unfold r1 contiguous;dsimp [L] at *;omega
  have gp := (alg d h (2*L) K.w r0 r1 (Nat.two_pow_pos n.succ.succ) (by rw [Nat.mul_comm d];exact pad) s0 s1).1
  have eqg : K.gs = GateExponent.exactList q h (2*L) K.w C S r0 r1 := ProductSetup.compiler_value ..
  have gl : (K.gs.length:ℝ) ≤ B*(d:ℝ)^(9/4+γ)*(Y:ℝ)^3 := by
    rw [eqg]
    refine gp.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 3) (by positivity))
    exact_mod_cast hy
  have input : K.p ≤ 2*(f.k*d)^2*(coeff q C S*Y) := by
    change 2*(K.k^h*K.k^h)*K.W ≤ _
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul pad pad)) wd
  have inp : (K.p:ℝ) ≤ (2*((f.k*d:ℕ):ℝ)^2*((coeff q C S*Y:ℕ):ℝ)) := by exact_mod_cast input
  change ((K.p+K.gs.length+1 : ℕ):ℝ) ≤ _
  simp only [Nat.cast_add,Nat.cast_one]
  change (K.p:ℝ)+K.gs.length+1≤2*((f.k*d:ℕ):ℝ)^2*((coeff q C S*Y:ℕ):ℝ)+1+B*(d:ℝ)^(9/4+γ)*(Y:ℝ)^3
  exact (show (K.p:ℝ)+K.gs.length+1≤2*((f.k*d:ℕ):ℝ)^2*((coeff q C S*Y:ℕ):ℝ)+1+B*(d:ℝ)^(9/4+γ)*(Y:ℝ)^3 by linarith)

end LinearQuerySynthesis.RandomSubcubic.ComplexStageExponent
