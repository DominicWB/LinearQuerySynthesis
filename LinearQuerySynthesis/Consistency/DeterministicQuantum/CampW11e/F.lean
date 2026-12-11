import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11e.Cnt
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampD11.KillD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadField

/-!
# Finite-field gadget gate counts and algebraic correctness (`fmulL`, `faddMulL`, `fsqL`)

Proves the Boolean gate-count bound for `fmulL` and algebraic correctness of the schoolbook `GF(2^m)` gadgets:

* `YC.fmulL_length` (at most `4 m²` gates; Appendix H.5, “Decoding at the requested depth”, "a field product costs
  $\mathcal{O}(m^2)$ Boolean gates"), from the sharper `YC.FG.fmulL_length_le` in `CampW11e/Cnt.lean`;
  the companion gate bounds in `CampW11f/Cost.lean` are `len_fsqL` (`≤ m + 1` gates for one bit of a
  square) and `len_faddMulL` (`≤ 4 m² + m` gates for `c + a * b`, given hypothesis `FMulCnt`);
* `DecC.DPar.bcH_fmulL_val`, `bcH_faddMulL_val`, `bc1_fsqL_val`: the Boolean blocks compute bit `h` of
  `a * b`, `c + a * b`, and `a²`, combining the gate-level evaluations (`YC.bcH_fmulL_eval`,
  `bcH_faddMulL_eval`, `bc1_fsqL_eval`) with `fmulS_bz` (`GFB.bz_mul_school`,
  `rd_eq_rdF`) and characteristic-`2` squaring linearity (`sum_sum_symm_diag`;
  unrestricted bit index in `bc1_fsqL_val_all`).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace YC

open SLC XC

namespace FG

/-- `m² + (m-1)² + m max(1, 2m-2) ≤ 4 m²`. -/
theorem bound_le (m : ℕ) : m ^ 2 + (m - 1) ^ 2 + m * max 1 (2 * m - 2) ≤ 4 * m ^ 2 := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp
  · have h1 : max 1 (2 * m - 2) ≤ 2 * m := max_le (by omega) (by omega)
    have h2 : (m - 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (Nat.sub_le m 1) 2
    have h3 := Nat.mul_le_mul_left m h1
    nlinarith

/-- A bit of a field element on a wire. -/
theorem bitZ_bz {n : ℕ} (x : Fld n) (h : ℕ) : bitZ (GFB.bz n x h) 0 = ((GFB.bz n x h : ℤ) : ZMod 2) := by
  unfold bitZ; rw [pow_zero, Int.ediv_one, GFB.bz_mod]

theorem cast_emod_two (z : ℤ) : ((z % 2 : ℤ) : ZMod 2) = (z : ZMod 2) := by
  have := ZMod.intCast_mod z 2
  push_cast at this
  exact this

/-- The wire value of a bit `z ∈ {0, 1}`. -/
theorem val_eq_of_cast {z : ℤ} {x : ZMod 2} (hz : z = 0 ∨ z = 1) (h : x = (z : ZMod 2)) :
    ((x.val : ℕ) : ℤ) = z := by
  subst h; rcases hz with rfl | rfl <;> rfl

/-- **The cross terms of a symmetric table cancel over `𝔽₂`**:
`∑_{u,v < M} x_u x_v r_{uv} = ∑_{u < M} x_u r_{uu}`. -/
theorem sum_sum_symm_diag (x : ℕ → ZMod 2) (r : ℕ → ℕ → ZMod 2) (hr : ∀ u v, r u v = r v u) :
    ∀ M, ∑ u ∈ Finset.range M, ∑ v ∈ Finset.range M, x u * x v * r u v =
      ∑ u ∈ Finset.range M, x u * r u u
  | 0 => by simp
  | M + 1 => by
    have e1 : ∀ y : ZMod 2, y + y = 0 := by decide
    have e2 : ∀ y : ZMod 2, y * y = y := by decide
    have h1 : ∑ u ∈ Finset.range (M + 1), ∑ v ∈ Finset.range (M + 1), x u * x v * r u v =
        (∑ u ∈ Finset.range M, ∑ v ∈ Finset.range M, x u * x v * r u v) +
          (∑ u ∈ Finset.range M, x u * x M * r u M) + (∑ v ∈ Finset.range M, x M * x v * r M v) +
          x M * x M * r M M := by
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
      ring
    have h2 : ∑ u ∈ Finset.range M, x u * x M * r u M = ∑ v ∈ Finset.range M, x M * x v * r M v :=
      Finset.sum_congr rfl fun u _ => by rw [hr u M]; ring
    rw [h1, h2, sum_sum_symm_diag x r hr M, Finset.sum_range_succ, e2 (x M)]
    linear_combination e1 (∑ v ∈ Finset.range M, x M * x v * r M v)

end FG

/--
 **A field product costs `O(m²)` Boolean gates** (Appendix H.5, “Decoding at the requested depth”:
"Using a polynomial basis and schoolbook reduction, a field product costs $\mathcal{O}(m^2)$ Boolean
gates"): `m²` products, `m² - 2m + 1` sums for the coefficients, at most `m (2m - 1)` for the reduction.
-/
theorem fmulL_length (m : ℕ) (rd : ℕ → ℕ → ℤ) (a b : ℕ → ℕ) (k : ℕ) :
    ((fmulL m rd a b).run k).1.length ≤ 4 * m ^ 2 := by
  exact le_trans (FG.fmulL_length_le m rd a b k) (FG.bound_le m)


end YC

namespace DecC

namespace DPar

open SLC YC

variable {D : DPar} {n : ℕ}

/-- **The schoolbook value is the field product**: under `FOK`, with the bits `x u`, `y v` of `a`, `b`,
`fmulS` is bit `h` of `a b` (`GFB.bz_mul_school`, `rd_eq_rdF`). -/
theorem fmulS_bz (hD : D.FOK n) {x y : ℕ → ZMod 2} {a b : Fld n}
    (ha : ∀ u < D.m, x u = ((GFB.bz n a u : ℤ) : ZMod 2))
    (hb : ∀ v < D.m, y v = ((GFB.bz n b v : ℤ) : ZMod 2)) (h : ℕ) :
    fmulS D.m D.rd x y h = ((GFB.bz n (a * b) h : ℤ) : ZMod 2) := by
  rw [GFB.bz_mul_school, FG.cast_emod_two, ← hD.hm]
  push_cast
  unfold fmulS
  rw [FG.list_sum_filter_range (fun d => D.rd d h = 1)]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hcf : (((List.range D.m).filter fun u => decide (u ≤ d ∧ d - u < D.m)).map
        fun u => x u * y (d - u)).sum =
      ∑ u ∈ (Finset.range D.m).filter (fun u => u ≤ d ∧ d - u < D.m),
        ((GFB.bz n a u : ℤ) : ZMod 2) * ((GFB.bz n b (d - u) : ℤ) : ZMod 2) := by
    rw [FG.list_sum_filter_range (fun u => u ≤ d ∧ d - u < D.m), Finset.sum_filter]
    refine Finset.sum_congr rfl fun u hu => ?_
    split_ifs with hp
    · rw [ha u (Finset.mem_range.1 hu), hb _ hp.2]
    · rfl
  rw [rd_eq_rdF hD]
  rcases GFB.rt01 (n := n) (min d (fieldDeg n - 1)) (d - min d (fieldDeg n - 1)) h with e | e
  · have e' : GFB.rdF n d h = 0 := e
    rw [e', ite_eq_right (by norm_num)]
    simp
  · have e' : GFB.rdF n d h = 1 := e
    rw [e', ite_eq_left rfl, hcf]
    simp

/--
 **The schoolbook block is the field product** (the products of `ivBD`, `nrBD`):
under `FOK` (the multiplication table is the field's) and the bits of `a`, `b` at `pa`, `pb`, output `h`
of the shared block is bit `h` of `a b`. Proof: `fmulL`'s gates compute `⊕_d rd d h ⊕_{u+v=d} a_u b_v`;
`GFB.bz_mul_school` with `rd (u+v) h = rt u v h` (`GFB.rt_shift`, proved).
-/
theorem bcH_fmulL_val (hD : D.FOK n) {G : ℕ → ℤ} {pa pb : ℕ → ℕ} {a b : Fld n}
    (ha : ∀ u < D.m, G (pa u) = GFB.bz n a u) (hb : ∀ v < D.m, G (pb v) = GFB.bz n b v) {h : ℕ}
    (hh : h < D.m) :
    (bcH (varsA D.m pa ++ varsA D.m pb) (fmulL D.m D.rd id (D.m + ·)) h).eval G = GFB.bz n (a * b) h := by
  rw [bcH_fmulL_eval D.m D.rd pa pb G hh]
  refine FG.val_eq_of_cast (GFB.bz01 _ _) (fmulS_bz hD (fun u hu => ?_) (fun v hv => ?_) h)
  · rw [ha u hu, FG.bitZ_bz]
  · rw [hb v hv, FG.bitZ_bz]

/--  The block of `elBD` is bit `h` of `c + a b`. -/
theorem bcH_faddMulL_val (hD : D.FOK n) {G : ℕ → ℤ} {pc pa pb : ℕ → ℕ} {a b c : Fld n}
    (hc : ∀ v < D.m, G (pc v) = GFB.bz n c v)
    (ha : ∀ u < D.m, G (pa u) = GFB.bz n a u) (hb : ∀ v < D.m, G (pb v) = GFB.bz n b v) {h : ℕ}
    (hh : h < D.m) :
    (bcH (varsA D.m pc ++ varsA D.m pa ++ varsA D.m pb) (faddMulL D.m D.rd id (D.m + ·) (2 * D.m + ·)) h).eval G =
      GFB.bz n (c + a * b) h := by
  rw [bcH_faddMulL_eval D.m D.rd pc pa pb G hh]
  refine FG.val_eq_of_cast (GFB.bz01 _ _) ?_
  rw [fmulS_bz hD (a := a) (b := b) (fun u hu => by rw [ha u hu, FG.bitZ_bz])
    (fun v hv => by rw [hb v hv, FG.bitZ_bz]) h, hc h hh, FG.bitZ_bz, GFB.bz_add, FG.cast_emod_two,
    Int.cast_add]

/-- **Stronger form of `bc1_fsqL_val`: every output bit `h`** (no `h < m`; for `h ≥ m` both sides are
`0`): the block of a square is bit `h` of `a²`. -/
theorem bc1_fsqL_val_all (hD : D.FOK n) {G : ℕ → ℤ} {pa : ℕ → ℕ} {a : Fld n}
    (ha : ∀ u < D.m, G (pa u) = GFB.bz n a u) (h : ℕ) :
    (bc1 (varsA D.m pa) (fsqL D.m D.rt id h)).eval G = GFB.bz n (a * a) h := by
  rw [bc1_fsqL_eval D.m D.rt pa G h]
  refine FG.val_eq_of_cast (GFB.bz01 _ _) ?_
  rw [GFB.bz_mul, FG.cast_emod_two, ← hD.hm]
  push_cast
  have hd := FG.sum_sum_symm_diag (fun u => ((GFB.bz n a u : ℤ) : ZMod 2))
    (fun u v => ((GFB.rt n u v h : ℤ) : ZMod 2)) (fun u v => by rw [GFB.rt_comm]) D.m
  beta_reduce at hd
  rw [hd, FG.list_sum_filter_range (fun u => D.rt u u h = 1)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := Finset.mem_range.1 hu
  rw [ha u hu', FG.bitZ_bz, hD.hrt]
  rcases GFB.rt01 (n := n) u u h with e | e
  · rw [e, ite_eq_right (by norm_num)]; simp
  · rw [e, ite_eq_left rfl]; simp

/--
 The block of a square (`ivBD`, `sBD`) is bit `h` of `a²` (squaring is linear:
`GFB.rt_comm`, proved; the cross terms cancel in pairs).
-/
theorem bc1_fsqL_val (hD : D.FOK n) {G : ℕ → ℤ} {pa : ℕ → ℕ} {a : Fld n}
    (ha : ∀ u < D.m, G (pa u) = GFB.bz n a u) {h : ℕ} (hh : h < D.m) :
    (bc1 (varsA D.m pa) (fsqL D.m D.rt id h)).eval G = GFB.bz n (a * a) h := by
  have _hh := hh
  exact bc1_fsqL_val_all hD ha h

end DPar

end DecC

end Refined

end LinearQuerySynthesis
