import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.ProgB

set_option autoImplicit false

/-! Supporting definitions and lemmas (`natAbs01`, `descB_fits`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP Bilinear BilinearEmit

theorem natAbs01 {v : ℤ} {Z : ℕ} (hv : v = 0 ∨ v = 1) (hZ : 1 < 2 ^ Z) : v.natAbs < 2 ^ Z := by
  rcases hv with rfl | rfl
  · simp only [Int.natAbs_zero]; omega
  · simp only [Int.natAbs_one]; exact hZ

set_option maxHeartbeats 1000000 in
theorem descB_fits (k r h aT : ℕ) (e2 e3 e4 e5 e6 e7 e8 : ℤ) (m : Mem) (Z : ℕ) (lev xx oa ob base : ℕ) (hk : 0 < k) (hr : 0 < r)
    (h5 : m.buf[(↑m.buf.length - 5 : ℤ).toNat]?.getD 0 = (lev : ℤ))
    (h4 : m.buf[(↑m.buf.length - 4 : ℤ).toNat]?.getD 0 = (xx : ℤ))
    (h3 : m.buf[(↑m.buf.length - 3 : ℤ).toNat]?.getD 0 = (oa : ℤ))
    (h2 : m.buf[(↑m.buf.length - 2 : ℤ).toNat]?.getD 0 = (ob : ℤ))
    (h1 : m.buf[m.buf.length - 1]?.getD 0 = (base : ℤ))
    (hT : HeapAt m aT (pf (levPairs k r h))) (hL5 : 5 ≤ m.buf.length) (hLZ : m.buf.length + 5 < 2 ^ Z)
    (hHZ : m.heap.length < 2 ^ Z) (B0 : ℕ) (hst : lev ≤ h ∧ base + xx ≤ B0)
    (hcap : B0 + count k r h + h + 2 < 2 ^ Z) (hrZ : 3 * r + 2 < 2 ^ Z) :
    (descB r).Fits Z [(h : ℤ), (aT : ℤ), e2, e3, e4, e5, e6, e7, e8] m := by
  have hTl := hT.1
  simp only [pf_length, levPairs, List.length_map, List.length_range] at hTl
  have hZ0 : Z ≠ 0 := by rintro rfl; simp at hLZ
  have h1Z : 1 < 2 ^ Z := by omega
  by_cases c1 : lev < h
  · obtain ⟨t1, t2⟩ := lev_read (H := h - lev - 1) hT (by omega)
    rw [List.getD_eq_getElem?_getD] at t1 t2
    set H := h - lev - 1 with hHdef
    have hH2 : (h : ℤ) - ((lev : ℤ) + 1) = (H : ℤ) := by omega
    have a1 : ((aT : ℤ) + (((H : ℕ) : ℤ) + ((H : ℕ) : ℤ))).toNat = aT + 2 * H := by omega
    have a2 : ((aT : ℤ) + (((H : ℕ) : ℤ) + ((H : ℕ) : ℤ)) + 1).toNat = aT + (2 * H + 1) := by omega
    have eC : ((k : ℤ) ^ H * (k : ℤ) ^ H) = ((cells k H : ℕ) : ℤ) := by push_cast [cells]; ring
    have q1 := count_le (k := k) hr (show H + 1 ≤ h by omega)
    have q2 : 2 * r * cells k H + r * count k r H + cells k (H + 1) = count k r (H + 1) := by simp [count]
    have q3 := cells_le_count (k := k) (r := r) H
    have q4 := count_le (k := k) hr (show H ≤ h by omega)
    have z1 : (0 : ℤ) ≤ 2 * (r : ℤ) * ((cells k H : ℕ) : ℤ) := by positivity
    have z2 : 2 * (r : ℤ) * ((cells k H : ℕ) : ℤ) + (r : ℤ) * ((count k r H : ℕ) : ℤ) ≤ ((count k r h : ℕ) : ℤ) := by
      have : 2 * r * cells k H + r * count k r H ≤ count k r h := by omega
      exact_mod_cast this
    have z3 : (0 : ℤ) ≤ (r : ℤ) * ((count k r H : ℕ) : ℤ) := by positivity
    have z4 : ((cells k H : ℕ) : ℤ) ≤ ((count k r h : ℕ) : ℤ) := by exact_mod_cast q3.trans q4
    have hcnt : 0 < count k r H := count_pos hk H
    have hcnt' : (0 : ℤ) < ((count k r H : ℕ) : ℤ) := by exact_mod_cast hcnt
    simp [descB, LProg.Fits, LProg.run, Atom.ev, outsP, h5, h4, h3, h2, h1, hH2, a1, a2, t1, t2, c1, eC]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      hZ0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, natAbs01 (by split_ifs <;> simp) h1Z, natAbs01 (by split_ifs <;> simp) h1Z, natAbs01 (by split_ifs <;> simp) h1Z,
      natAbs01 (by split_ifs <;> simp) h1Z, ?_⟩
    split_ifs with hcond
    · obtain ⟨d1, d2⟩ := hcond
      set y := (xx : ℤ) - 2 * (r : ℤ) * ((cells k H : ℕ) : ℤ) with hy
      have y0 : 0 ≤ y := by omega
      have yr : y < (r : ℤ) * ((count k r H : ℕ) : ℤ) := by omega
      set t := y / ((count k r H : ℕ) : ℤ) with ht
      have t0 : 0 ≤ t := Int.ediv_nonneg y0 hcnt'.le
      have tr : t < (r : ℤ) := Int.ediv_lt_of_lt_mul hcnt' (by linarith)
      have tc : t * ((count k r H : ℕ) : ℤ) ≤ y := Int.ediv_mul_le y hcnt'.ne'
      have m0 : 0 ≤ y % ((count k r H : ℕ) : ℤ) := Int.emod_nonneg _ hcnt'.ne'
      have m1 : y % ((count k r H : ℕ) : ℤ) < ((count k r H : ℕ) : ℤ) := Int.emod_lt_of_pos _ hcnt'
      have hc0 : 0 ≤ ((cells k H : ℕ) : ℤ) := by positivity
      have tt : (t + t) * ((cells k H : ℕ) : ℤ) + ((cells k H : ℕ) : ℤ) ≤ 2 * (r : ℤ) * ((cells k H : ℕ) : ℤ) := by
        have h2t : 2 * t + 1 ≤ 2 * (r : ℤ) := by omega
        calc (t + t) * ((cells k H : ℕ) : ℤ) + ((cells k H : ℕ) : ℤ) = (2 * t + 1) * ((cells k H : ℕ) : ℤ) := by ring
          _ ≤ (2 * (r : ℤ)) * ((cells k H : ℕ) : ℤ) := mul_le_mul_of_nonneg_right h2t hc0
          _ = 2 * (r : ℤ) * ((cells k H : ℕ) : ℤ) := by ring
      have tt0 : 0 ≤ (t + t) * ((cells k H : ℕ) : ℤ) := by positivity
      have tc0 : 0 ≤ t * ((count k r H : ℕ) : ℤ) := by positivity
      have ty : t ≤ y := (le_mul_of_one_le_right t0 (by omega)).trans tc
      have htt : y / ((count k r H : ℕ) : ℤ) = t := rfl
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega⟩
    · refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · obtain ⟨t1, t2⟩ := lev_read (H := 0) hT (by omega)
    rw [List.getD_eq_getElem?_getD] at t1 t2
    have hH0 : max ((h : ℤ) - ((lev : ℤ) + 1)) 0 = 0 := by omega
    simp at t1 t2
    have hc0 : count k r 0 = 1 := rfl
    simp [descB, LProg.Fits, LProg.run, Atom.ev, outsP, h5, h4, h3, h2, h1, c1, hH0, t1, t2, hc0]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, hZ0, by omega, by omega, by omega,
      natAbs01 (by split_ifs <;> simp) h1Z, natAbs01 (by split_ifs <;> simp) h1Z, by omega, by omega, by omega, by omega,
      by omega⟩

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis
