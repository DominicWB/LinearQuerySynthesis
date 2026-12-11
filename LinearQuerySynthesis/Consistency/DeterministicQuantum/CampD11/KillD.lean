import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampD11.Defs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements

/-!
# Standalone check, (proved): the schoolbook field product

The field facts behind `fmulL` (Appendix H.5, “Decoding at the requested depth”, "Using a polynomial basis and
schoolbook reduction, a field product costs $\mathcal{O}(m^2)$ Boolean gates"):

* `GFB.e_mul_e_shift`, `GFB.rt_shift`: in the polynomial basis `e_u e_v` depends only on `u + v`
  (`e_u = X^u`; the carry-less product of `2^u`, `2^v` is `2^{u+v}`), so the multiplication table is a
  reduction table `rd (u + v) h`;
* `GFB.rt_comm`: the table is symmetric (squaring is linear);
* `DecC.DPar.rd_eq_rdF` (together with `GFB.rdF_add` and the `FOK` table identification): under `D.FOK n`, `D.rd` agrees with `GFB.rdF` and gives `D.rd (u + v) h = D.rt u v h` for `u, v < m`;
* **`GFB.bz_mul_school`**: bit `h` of `a b` is `⊕_{d < 2m-1} rd(d, h) · ⊕_{u + v = d} a_u b_v`, the
  schoolbook product (the `2m - 1` coefficient sums) followed by the reduction, which is exactly what the
  gates of `fmulL` compute.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace GFB

open GF2 Finset Polynomial

variable {n : ℕ}

/-- The basis vector `e_u` is the bit vector `2^u`. -/
theorem e_val {u : ℕ} (hu : u < fieldDeg n) : (e n u).val = 2 ^ u := by
  unfold e
  exact GF.ofNat'_val_of_lt (by rw [deg_modulus]; exact Nat.pow_lt_pow_right (by norm_num) hu)

theorem toPoly_two_pow (u : ℕ) : toPoly (2 ^ u) = X ^ u := by
  have h : 2 ^ u = 1 <<< u := by rw [Nat.shiftLeft_eq, one_mul]
  rw [h, toPoly_shiftLeft, toPoly_one, mul_one]

/-- The carry-less product of two powers of two. -/
theorem pmul_two_pow (u v : ℕ) : pmul (2 ^ u) (2 ^ v) = 2 ^ (u + v) := by
  apply toPoly_injective
  rw [toPoly_pmul, toPoly_two_pow, toPoly_two_pow, toPoly_two_pow, pow_add]

/-- **The polynomial basis**: `e_u e_v` depends only on `u + v`. -/
theorem e_mul_e_shift {u v u' v' : ℕ} (hu : u < fieldDeg n) (hv : v < fieldDeg n)
    (hu' : u' < fieldDeg n) (hv' : v' < fieldDeg n) (huv : u + v = u' + v') :
    e n u * e n v = e n u' * e n v' := by
  apply GF.ext
  rw [GF.mul_val, GF.mul_val, e_val hu, e_val hv, e_val hu', e_val hv', pmul_two_pow, pmul_two_pow,
    huv]

/-- The multiplication table depends only on `u + v`. -/
theorem rt_shift {u v u' v' : ℕ} (hu : u < fieldDeg n) (hv : v < fieldDeg n)
    (hu' : u' < fieldDeg n) (hv' : v' < fieldDeg n) (huv : u + v = u' + v') (h : ℕ) :
    rt n u v h = rt n u' v' h := by
  unfold rt
  rw [e_mul_e_shift hu hv hu' hv' huv]

/-- The multiplication table is symmetric. -/
theorem rt_comm (u v h : ℕ) : rt n u v h = rt n v u h := by
  unfold rt
  rw [mul_comm]

variable (n) in
/-- The reduction table: bit `h` of `X^d mod f` for `d ≤ 2m - 2`, read off the multiplication table. -/
def rdF (d h : ℕ) : ℤ := rt n (min d (fieldDeg n - 1)) (d - min d (fieldDeg n - 1)) h

theorem rdF_add {u v : ℕ} (hu : u < fieldDeg n) (hv : v < fieldDeg n) (h : ℕ) :
    rdF n (u + v) h = rt n u v h := by
  unfold rdF
  exact rt_shift (by omega) (by omega) hu hv (by omega) h

/-- **The schoolbook field product**: bit `h` of `a b` is the reduction (`rdF`) of the `2m - 1`
coefficient sums `⊕_{u + v = d} a_u b_v`. -/
theorem bz_mul_school (a b : Fld n) (h : ℕ) :
    bz n (a * b) h = (∑ d ∈ range (2 * fieldDeg n - 1), rdF n d h *
      ∑ u ∈ (range (fieldDeg n)).filter (fun u => u ≤ d ∧ d - u < fieldDeg n),
        bz n a u * bz n b (d - u)) % 2 := by
  rw [bz_mul]
  congr 1
  simp_rw [Finset.mul_sum]
  symm
  rw [Finset.sum_comm' (t' := range (fieldDeg n))
    (s' := fun u => (range (2 * fieldDeg n - 1)).filter (fun d => u ≤ d ∧ d - u < fieldDeg n)) (by
      intro d u; simp only [mem_filter, mem_range]; omega)]
  refine sum_congr rfl fun u hu => ?_
  have hu' := mem_range.1 hu
  refine Finset.sum_nbij' (fun d => d - u) (fun v => u + v) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_filter, mem_range] at hd
    simp only [mem_range]
    omega
  · intro v hv
    have := mem_range.1 hv
    simp only [mem_filter, mem_range]
    omega
  · intro d hd
    simp only [mem_filter, mem_range] at hd
    omega
  · intro v _
    simp
  · intro d hd
    simp only [mem_filter, mem_range] at hd
    have e := rdF_add (n := n) hu' (show d - u < fieldDeg n by omega) h
    rw [Nat.add_sub_cancel' (by omega : u ≤ d)] at e
    rw [e]
    ring

end GFB

namespace DecC.DPar

variable {D : DPar} {n : ℕ}


/-- Under `FOK`, the reduction table of `fmulL` is `GFB.rdF`. -/
theorem rd_eq_rdF (hD : D.FOK n) (d h : ℕ) : D.rd d h = GFB.rdF n d h := by
  unfold rd GFB.rdF
  rw [hD.hrt, hD.hm]

end DecC.DPar

end Refined

end LinearQuerySynthesis
