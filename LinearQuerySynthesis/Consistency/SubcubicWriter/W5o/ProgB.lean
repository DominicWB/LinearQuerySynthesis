import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.ProgA

set_option autoImplicit false

/-!
`descB k r`: one descent step over `[h, aT, x, b, 2h, aT + 2h, k^h, cells k h, j]`, reading the last state
(five cells) back from the output and the level table at `aT`, writing the next state (`dstep`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP Bilinear BilinearEmit

/-- A descent state as five numbers. -/
def st5 (s : ℕ × ℕ × ℕ × ℕ × ℕ) : List ℤ := [(s.1 : ℤ), (s.2.1 : ℤ), (s.2.2.1 : ℤ), (s.2.2.2.1 : ℤ), (s.2.2.2.2 : ℤ)]

@[simp] theorem app_monus' (a b : ℤ) : IBC.Op.monus.app a b = max (a - b) 0 := rfl

/-- One descent step. -/
def descB (r : ℕ) : LProg :=
  .blen <|
  .bind .sub (.var 9) (.lit 5) <| .bget (.var 10) <|
  .bind .sub (.var 9) (.lit 4) <| .bget (.var 12) <|
  .bind .sub (.var 9) (.lit 3) <| .bget (.var 14) <|
  .bind .sub (.var 9) (.lit 2) <| .bget (.var 16) <|
  .bind .sub (.var 9) (.lit 1) <| .bget (.var 18) <|
  .bind .lt (.var 11) (.var 0) <|
  .bind .add (.var 11) (.lit 1) <|
  .bind .monus (.var 0) (.var 21) <|
  .bind .add (.var 22) (.var 22) <|
  .bind .add (.var 1) (.var 23) <|
  .hget (.var 24) <|
  .bind .add (.var 24) (.lit 1) <|
  .hget (.var 26) <|
  .bind .mul (.var 25) (.var 25) <|
  .bind .mul (.lit (2 * r)) (.var 28) <|
  .bind .mul (.lit r) (.var 27) <|
  .bind .add (.var 29) (.var 30) <|
  .bind .le (.var 29) (.var 13) <|
  .bind .lt (.var 13) (.var 31) <|
  .bind .mul (.var 20) (.var 32) <|
  .bind .mul (.var 34) (.var 33) <|
  .ite (.var 35)
    (.bind .sub (.var 13) (.var 29) <| .bind .div (.var 36) (.var 27) <| .bind .mod (.var 36) (.var 27) <|
      .bind .add (.var 37) (.var 37) <| .bind .mul (.var 39) (.var 28) <| .bind .add (.var 19) (.var 40) <|
      .bind .add (.var 41) (.var 28) <| .bind .mul (.var 37) (.var 27) <| .bind .add (.var 19) (.var 29) <|
      .bind .add (.var 44) (.var 43) <|
      outsP [.var 21, .var 38, .var 41, .var 42, .var 45])
    (outsP [.var 11, .var 13, .var 15, .var 17, .var 19])

/-- The heap reads of the level table. -/
theorem lev_read {m : Mem} {aT k r h H : ℕ} (hT : HeapAt m aT (pf (levPairs k r h))) (hH : H ≤ h) :
    m.heap.getD (aT + 2 * H) 0 = ((k ^ H : ℕ) : ℤ) ∧ m.heap.getD (aT + (2 * H + 1)) 0 = ((count k r H : ℕ) : ℤ) := by
  have g := pf_getD (levPairs k r h) H (by simp [levPairs]; omega)
  have hl : (pf (levPairs k r h)).length = 2 * (h + 1) := by simp [pf_length, levPairs]
  refine ⟨?_, ?_⟩
  · rw [hT.2 _ (by rw [hl]; omega), g.1]; simp [levPairs, List.getD_eq_getElem?_getD, show H < h + 1 by omega]
  · rw [hT.2 _ (by rw [hl]; omega), g.2]; simp [levPairs, List.getD_eq_getElem?_getD, show H < h + 1 by omega]

set_option maxHeartbeats 1000000 in
theorem descB_run (k r h aT : ℕ) (e2 e3 e4 e5 e6 e7 e8 : ℤ) (m : Mem) (lev xx oa ob base : ℕ)
    (h5 : m.buf[(↑m.buf.length - 5 : ℤ).toNat]?.getD 0 = (lev : ℤ))
    (h4 : m.buf[(↑m.buf.length - 4 : ℤ).toNat]?.getD 0 = (xx : ℤ))
    (h3 : m.buf[(↑m.buf.length - 3 : ℤ).toNat]?.getD 0 = (oa : ℤ))
    (h2 : m.buf[(↑m.buf.length - 2 : ℤ).toNat]?.getD 0 = (ob : ℤ))
    (h1 : m.buf[m.buf.length - 1]?.getD 0 = (base : ℤ))
    (hT : HeapAt m aT (pf (levPairs k r h))) :
    ((descB r).run [(h : ℤ), (aT : ℤ), e2, e3, e4, e5, e6, e7, e8] m).buf = m.buf ++ st5 (dstep (k := k) (r := r) h (lev, xx, oa, ob, base)) := by
  obtain ⟨t1, t2⟩ := lev_read (H := h - lev - 1) hT (by omega)
  have hH : max ((h : ℤ) - ((lev : ℤ) + 1)) 0 = ((h - lev - 1 : ℕ) : ℤ) := by omega
  have a1 : ((aT : ℤ) + (((h - lev - 1 : ℕ) : ℤ) + ((h - lev - 1 : ℕ) : ℤ))).toNat = aT + 2 * (h - lev - 1) := by
    omega
  have a2 : ((aT : ℤ) + (((h - lev - 1 : ℕ) : ℤ) + ((h - lev - 1 : ℕ) : ℤ)) + 1).toNat =
      aT + (2 * (h - lev - 1) + 1) := by omega
  rw [List.getD_eq_getElem?_getD] at t1 t2
  set H := h - lev - 1 with hHdef
  have hF : ((2 * r * (k ^ H * k ^ H) : ℕ) : ℤ) = 2 * (r : ℤ) * ((k : ℤ) ^ H * (k : ℤ) ^ H) := by push_cast; ring
  have hFr : ((2 * r * (k ^ H * k ^ H) + r * count k r H : ℕ) : ℤ) =
      2 * (r : ℤ) * ((k : ℤ) ^ H * (k : ℤ) ^ H) + (r : ℤ) * ((count k r H : ℕ) : ℤ) := by push_cast; ring
  by_cases hc : lev < h ∧ 2 * r * cells k H ≤ xx ∧ xx < 2 * r * cells k H + r * count k r H
  · obtain ⟨c1, c2, c3⟩ := hc
    unfold cells at c2 c3
    have z2 : 2 * (r : ℤ) * ((k : ℤ) ^ H * (k : ℤ) ^ H) ≤ (xx : ℤ) := by rw [← hF]; exact_mod_cast c2
    have z3 : (xx : ℤ) < 2 * (r : ℤ) * ((k : ℤ) ^ H * (k : ℤ) ^ H) + (r : ℤ) * ((count k r H : ℕ) : ℤ) := by
      rw [← hFr]; exact_mod_cast c3
    have hsub : (xx : ℤ) - 2 * (r : ℤ) * ((k : ℤ) ^ H * (k : ℤ) ^ H) = ((xx - 2 * r * (k ^ H * k ^ H) : ℕ) : ℤ) := by
      rw [Nat.cast_sub c2]; push_cast; ring
    have hdstep : dstep (k := k) (r := r) h (lev, xx, oa, ob, base) =
        (lev + 1, (xx - 2 * r * cells k H) % count k r H,
          leftBase k H base ((xx - 2 * r * cells k H) / count k r H),
          rightBase k H base ((xx - 2 * r * cells k H) / count k r H),
          childBase k r H base ((xx - 2 * r * cells k H) / count k r H)) := by
      simp only [dstep]
      rw [← hHdef]
      split_ifs with hh
      · rfl
      · exact absurd ⟨c1, by unfold cells; exact c2, by unfold cells; exact c3⟩ hh
    rw [hdstep]
    have hH2 : (h : ℤ) - ((lev : ℤ) + 1) = (H : ℤ) := by omega
    simp [descB, LProg.run, Atom.ev, outsP, h5, h4, h3, h2, h1, hH2, a1, a2, t1, t2, z2, z3, c1, hsub,
      st5, leftBase, rightBase, childBase, cells]
    exact ⟨Or.inl (by ring), by ring⟩
  · have hdstep : dstep (k := k) (r := r) h (lev, xx, oa, ob, base) = (lev, xx, oa, ob, base) := by
      simp only [dstep]
      rw [← hHdef]
      simp [hc]
    rw [hdstep]
    have hz : ¬ ((xx : ℤ) < 2 * (r : ℤ) * ((k : ℤ) ^ H * (k : ℤ) ^ H) + (r : ℤ) * ((count k r H : ℕ) : ℤ) ∧
        2 * (r : ℤ) * ((k : ℤ) ^ H * (k : ℤ) ^ H) ≤ (xx : ℤ) ∧ lev < h) := by
      rintro ⟨z3, z2, c1⟩
      apply hc
      refine ⟨c1, ?_, ?_⟩
      · unfold cells; rw [← hF] at z2; exact_mod_cast z2
      · unfold cells; rw [← hFr] at z3; exact_mod_cast z3
    simp [descB, LProg.run, Atom.ev, outsP, h5, h4, h3, h2, h1, hH, a1, a2, t1, t2, hz, st5]

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis
