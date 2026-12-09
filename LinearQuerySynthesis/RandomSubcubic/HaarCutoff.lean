import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The net and moment cutoff for the randomised basis

Use the explicit dyadic block fraction c=1/32768. Given the spherical
coordinate law and a pair of nets detecting a large block, finite
subadditivity gives the Haar tail exp(-q/1024). The moment order is exactly
t=3 ceil(log₂(s+1)). The exponential beats the polynomial at a proved
absolute cutoff. This module does not assume that the finite word walk is
a design; transfer of the Haar trace moment to that walk is a separate input.
-/

namespace LinearQuerySynthesis.RandomSubcubic.HaarCutoff
open MeasureTheory Filter
open scoped Topology

/-- A convenient admissible dyadic c. The numerical cutoff below is a proof
bound, not a proposed practical terminal dimension. -/
def blockDim (q : ℕ) := q / 32768
def order (s : ℕ) := 3 * Nat.clog 2 (s + 1)

theorem net_prefactor {s q : ℕ} (small : 32768 * s ≤ q) (hq : 2 ≤ q) :
    (9 : ℝ) ^ (4*s) * ((255:ℝ)/256) ^ (q-1) ≤ Real.exp (-(q:ℝ)/1024) := by
  have hn : (9:ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8:ℝ)]
  have ht : (255:ℝ)/256 ≤ Real.exp (-1/256) := by
    linarith [Real.add_one_le_exp (-1/256:ℝ)]
  have hsR : (32768:ℝ) * s ≤ q := by exact_mod_cast small
  have hqR : (2:ℝ) ≤ q := by exact_mod_cast hq
  calc
    _ ≤ (Real.exp 8) ^ (4*s) * (Real.exp (-1/256)) ^ (q-1) := by gcongr
    _ = Real.exp ((4*s:ℕ) * 8 + (q-1:ℕ) * (-1/256 : ℝ)) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_sub (by omega : 1 ≤ q)]
      push_cast
      linarith

/-- A large norm is detected by at least one pair of net points. No
independence between pair events or measurability of the individual
covering events is needed for this finite union bound. -/
theorem net_union_raw {Ω U V : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    [Fintype U] [Fintype V] (bad : Set Ω) (hit : U × V → Set Ω)
    {s : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hu : Fintype.card U ≤ 9 ^ (2*s)) (hv : Fintype.card V ≤ 9 ^ (2*s))
    (detect : bad ⊆ ⋃ uv, hit uv)
    (coordinate : ∀ uv, μ.real (hit uv) ≤ b) :
    μ.real bad ≤ (9:ℝ)^(4*s)*b := by
  have n : Fintype.card (U × V) ≤ 9 ^ (4*s) := calc
    _ = Fintype.card U * Fintype.card V := Fintype.card_prod _ _
    _ ≤ 9^(2*s) * 9^(2*s) := Nat.mul_le_mul hu hv
    _ = _ := by rw [← Nat.pow_add]; congr 1; omega
  calc
    _ ≤ μ.real (⋃ uv, hit uv) := measureReal_mono detect
    _ ≤ ∑ uv, μ.real (hit uv) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : U × V, b := Finset.sum_le_sum (fun uv _ => coordinate uv)
    _ = (Fintype.card (U × V):ℝ) * b := by simp
    _ ≤ (9:ℝ)^(4*s) * b := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast n) hb

theorem net_union {Ω U V : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    [Fintype U] [Fintype V] (bad : Set Ω) (hit : U × V → Set Ω)
    {q s : ℕ} (hq : 2 ≤ q) (small : 32768*s ≤ q)
    (hu : Fintype.card U ≤ 9 ^ (2*s)) (hv : Fintype.card V ≤ 9 ^ (2*s))
    (detect : bad ⊆ ⋃ uv, hit uv)
    (coordinate : ∀ uv, μ.real (hit uv) ≤ ((255:ℝ)/256) ^ (q-1)) :
    μ.real bad ≤ Real.exp (-(q:ℝ)/1024) := by
  exact (net_union_raw μ bad hit (by positivity) hu hv detect coordinate).trans (net_prefactor small hq)

/-- The logarithmic order controls both tails: enough moments to suppress
(s+1)/4^t, yet 16^t is only a fixed polynomial in s. -/
theorem order_bounds {s : ℕ} (hs : 1 ≤ s) :
    16*(s+1) ≤ 4 ^ order s ∧ 16 ^ order s ≤ (2*(s+1))^12 := by
  let k := Nat.clog 2 (s+1)
  have hlow : s+1 ≤ 2 ^ k := Nat.le_pow_clog (by decide) _
  have hk : 0 < k := Nat.clog_pos (by decide) (by omega)
  have htwo : 2 ≤ 2 ^ k := by
    calc
      _ = 2 ^ 1 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hk
  have hhigh : 2 ^ k ≤ 2 * (s+1) := by
    have h := Nat.pow_pred_clog_lt_self (b:=2) (by decide) (x:=s+1) (by omega)
    change 2 ^ k.pred < s+1 at h
    calc
      _ = 2 ^ k.pred * 2 := by rw [← Nat.pow_succ, Nat.succ_pred_eq_of_pos hk]
      _ ≤ (s+1)*2 := Nat.mul_le_mul_right _ h.le
      _ = _ := Nat.mul_comm ..
  constructor
  · calc
      _ ≤ 16 * 2 ^ k := Nat.mul_le_mul_left _ hlow
      _ ≤ (2 ^ k) ^ 6 := by
        calc
          16 * 2^k ≤ 2^5 * 2^k := by omega
          _ ≤ (2^k)^5 * 2^k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left htwo _)
          _ = _ := (Nat.pow_succ ..).symm
      _ = 4 ^ order s := by
        change (2 ^ k)^6 = (2 ^ 2) ^ (3*k)
        simp only [← Nat.pow_mul]; congr 1; omega
  · calc
      _ = (2 ^ k)^12 := by
        change (2 ^ 4) ^ (3*k) = (2 ^ k)^12
        simp only [← Nat.pow_mul]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_left hhigh _

/-- For q above an absolute threshold all admissible positive s give
16^t·s·exp(-q/1024)<1/16. The cutoff does not depend on s or the target. -/
theorem eventual_moment_tail :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ s : ℕ, 1 ≤ s → s ≤ q →
      (16:ℝ)^order s * s * Real.exp (-(q:ℝ)/1024) < 1/16 := by
  have lim : Tendsto (fun q : ℕ => ((q:ℝ)/1024)^13 * Real.exp (-((q:ℝ)/1024))) atTop (𝓝 0) := by
    apply (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 13).comp
    simpa only [div_eq_inv_mul] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (show (0:ℝ)<1024⁻¹ by norm_num)
  have ev := (tendsto_order.mp lim).2 (1/(16 * 4^12 * 1024^13))
    (by positivity)
  obtain ⟨q₀,hq₀⟩ := Filter.eventually_atTop.mp ev
  refine ⟨q₀,fun q hq s hs hsq => ?_⟩
  have hh := hq₀ q hq
  have hsr : (s:ℝ) ≤ q := by exact_mod_cast hsq
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast (hs.trans hsq)
  have hpow : (16:ℝ)^order s ≤ (2*((s:ℝ)+1))^12 := by exact_mod_cast (order_bounds hs).2
  calc
    _ ≤ ((4*(q:ℝ))^12 * q) * Real.exp (-(q:ℝ)/1024) := by
      have hbase : 2*((s:ℝ)+1) ≤ 4*q := by linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hpow.trans (pow_le_pow_left₀ (by positivity) hbase _)) hsr (by positivity) (by positivity)) (by positivity)
    _ = (4^12 * 1024^13) * (((q:ℝ)/1024)^13 * Real.exp (-((q:ℝ)/1024))) := by rw [neg_div]; ring
    _ < _ := by
      have := (lt_div_iff₀ (show (0:ℝ)<16*4^12*1024^13 by positivity)).mp hh
      linarith

noncomputable def twirlTolerance (s t : ℕ) : ℝ := 1 / ((64:ℝ)*s)^t

/-- Scalar conclusion of the trace moment transfer and Markov step, with an
absolute cutoff. The design term ξ·s^t is included exactly. -/
theorem design_cutoff :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ s : ℕ, 1 ≤ s → s ≤ q →
      let t := order s
      (16:ℝ)^t * (s * (1/64^t + Real.exp (-(q:ℝ)/1024)) +
        twirlTolerance s t * (s:ℝ)^t) < 1/4 := by
  obtain ⟨q₀,hq₀⟩ := eventual_moment_tail
  refine ⟨q₀,fun q hq s hs hsq => ?_⟩
  dsimp only
  let t := order s
  have spos : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have e1 : twirlTolerance s t * (s:ℝ)^t = 1/64^t := by
    unfold twirlTolerance
    rw [mul_pow]; field_simp
  have first : ((s:ℝ)+1) / 4^t ≤ 1/16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    simpa only [one_mul, mul_comm] using (show (16:ℝ) * (s+1) ≤ 4 ^ t by exact_mod_cast (order_bounds hs).1)
  have identity : (16:ℝ)^t / 64^t = 1 / 4^t := by
    rw [← div_pow]; norm_num; simp only [one_div, inv_pow]
  have h := hq₀ q hq s hs hsq
  change (16:ℝ)^t * s * Real.exp (-(q:ℝ)/1024) < _ at h
  change (16:ℝ)^t * (_ + twirlTolerance s t * (s:ℝ)^t) < _
  rw [e1]
  calc
    _ = ((s:ℝ)+1) * ((16:ℝ)^t / 64^t) + (16:ℝ)^t * s * Real.exp (-(q:ℝ)/1024) := by ring
    _ = ((s:ℝ)+1) / 4^t + (16:ℝ)^t * s * Real.exp (-(q:ℝ)/1024) := by rw [identity]; ring
    _ < _ := by linarith

end LinearQuerySynthesis.RandomSubcubic.HaarCutoff
