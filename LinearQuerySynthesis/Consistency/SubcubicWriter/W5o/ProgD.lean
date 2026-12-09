import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.ProgC

set_option autoImplicit false

/-!
`desc_twin`: over `[h, aT, x, b]` with the level table at `aT`, the twin `descP r` writes the descent
states `dS 0, dS 1, …, dS h` of line `x` (five numbers each).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP Bilinear BilinearEmit

/-- The descent states of line `x`. -/
def dS (k r h x b : ℕ) (j : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (dstep (k := k) (r := r) h)^[j] (0, x, 0, cells k h, b)

theorem dstep_inv (k r h B0 : ℕ) (lev xx oa ob base : ℕ) (hst : lev ≤ h ∧ base + xx ≤ B0) :
    (dstep (k := k) (r := r) h (lev, xx, oa, ob, base)).1 ≤ h ∧
      (dstep (k := k) (r := r) h (lev, xx, oa, ob, base)).2.2.2.2 +
        (dstep (k := k) (r := r) h (lev, xx, oa, ob, base)).2.1 ≤ B0 := by
  simp only [dstep]
  split_ifs with hc
  · simp only [childBase]
    have := Nat.div_add_mod (xx - 2 * r * cells k (h - lev - 1)) (count k r (h - lev - 1))
    refine ⟨by omega, ?_⟩
    rw [Nat.mul_comm ((xx - 2 * r * cells k (h - lev - 1)) / count k r (h - lev - 1))]
    have := hc.2.1
    omega
  · exact hst

theorem dS_inv (k r h x b : ℕ) (hb : cells k h ≤ b) : ∀ j, (dS k r h x b j).1 ≤ h ∧
    (dS k r h x b j).2.2.2.2 + (dS k r h x b j).2.1 ≤ b + x
  | 0 => by simp [dS]
  | j + 1 => by
    have ih := dS_inv k r h x b hb j
    rw [dS, Function.iterate_succ_apply', ← dS]
    generalize dS k r h x b j = st at ih ⊢
    obtain ⟨lev, xx, oa, ob, base⟩ := st
    exact dstep_inv k r h (b + x) lev xx oa ob base ih

theorem dstep_inv2 (k r h B0 : ℕ) (lev xx oa ob base : ℕ) (hst : lev ≤ h ∧ base + xx ≤ B0 ∧ oa ≤ B0 ∧ ob ≤ B0) :
    (dstep (k := k) (r := r) h (lev, xx, oa, ob, base)).2.2.1 ≤ B0 ∧
      (dstep (k := k) (r := r) h (lev, xx, oa, ob, base)).2.2.2.1 ≤ B0 := by
  simp only [dstep]
  split_ifs with hc
  · simp only [leftBase, rightBase]
    obtain ⟨c1, c2, c3⟩ := hc
    set H := h - lev - 1
    have hcnt : 0 < count k r H := by
      rcases Nat.eq_zero_or_pos (count k r H) with h0 | h0
      · rw [h0] at c3; simp at c3; omega
      · exact h0
    have ht : (xx - 2 * r * cells k H) / count k r H < r := by
      rw [Nat.div_lt_iff_lt_mul hcnt]; omega
    have h2 : (2 * ((xx - 2 * r * cells k H) / count k r H) + 1) * cells k H ≤ 2 * r * cells k H := by
      have : 2 * ((xx - 2 * r * cells k H) / count k r H) + 1 ≤ 2 * r := by omega
      calc (2 * ((xx - 2 * r * cells k H) / count k r H) + 1) * cells k H ≤ (2 * r) * cells k H :=
            Nat.mul_le_mul_right _ this
        _ = 2 * r * cells k H := by ring
    constructor <;> nlinarith [hst.2.1]
  · exact ⟨hst.2.2.1, hst.2.2.2⟩

theorem dS_inv2 (k r h x b : ℕ) (hb : cells k h ≤ b) : ∀ j, (dS k r h x b j).1 ≤ h ∧
    (dS k r h x b j).2.2.2.2 + (dS k r h x b j).2.1 ≤ b + x ∧ (dS k r h x b j).2.2.1 ≤ b + x ∧
      (dS k r h x b j).2.2.2.1 ≤ b + x
  | 0 => by simp [dS]; omega
  | j + 1 => by
    have ih := dS_inv2 k r h x b hb j
    rw [dS, Function.iterate_succ_apply', ← dS]
    generalize dS k r h x b j = st at ih ⊢
    obtain ⟨lev, xx, oa, ob, base⟩ := st
    have a := dstep_inv k r h (b + x) lev xx oa ob base ⟨ih.1, ih.2.1⟩
    have c := dstep_inv2 k r h (b + x) lev xx oa ob base ih
    exact ⟨a.1, a.2, c.1, c.2⟩

/-- **The descent of one line** over `[h, aT, x, b]`. -/
def descP (r : ℕ) : LProg :=
  .bind .add (.var 0) (.var 0) <| .bind .add (.var 1) (.var 4) <| .hget (.var 5) <| .bind .mul (.var 6) (.var 6) <|
  .seq (outsP [.lit 0, .var 2, .lit 0, .var 7, .var 3]) (.loop (.var 0) (descB r))

/-- The fit width of the descent. -/
def descBw (k r h x b : ℕ) : ℕ := (b + x + count k r h + h + 3 * r + 4).size + 2 * r + 6

theorem last5 (P : List ℤ) (s : ℕ × ℕ × ℕ × ℕ × ℕ) :
    (P ++ st5 s)[((↑(P ++ st5 s).length : ℤ) - 5).toNat]?.getD 0 = (s.1 : ℤ) ∧
    (P ++ st5 s)[((↑(P ++ st5 s).length : ℤ) - 4).toNat]?.getD 0 = (s.2.1 : ℤ) ∧
    (P ++ st5 s)[((↑(P ++ st5 s).length : ℤ) - 3).toNat]?.getD 0 = (s.2.2.1 : ℤ) ∧
    (P ++ st5 s)[((↑(P ++ st5 s).length : ℤ) - 2).toNat]?.getD 0 = (s.2.2.2.1 : ℤ) ∧
    (P ++ st5 s)[(P ++ st5 s).length - 1]?.getD 0 = (s.2.2.2.2 : ℤ) := by
  have hl : (P ++ st5 s).length = P.length + 5 := by simp [st5]
  rw [hl]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_right (by omega), show (((P.length + 5 : ℕ) : ℤ) - 5).toNat - P.length = 0 by omega]
    simp [st5]
  · rw [List.getElem?_append_right (by omega), show (((P.length + 5 : ℕ) : ℤ) - 4).toNat - P.length = 1 by omega]
    simp [st5]
  · rw [List.getElem?_append_right (by omega), show (((P.length + 5 : ℕ) : ℤ) - 3).toNat - P.length = 2 by omega]
    simp [st5]
  · rw [List.getElem?_append_right (by omega), show (((P.length + 5 : ℕ) : ℤ) - 2).toNat - P.length = 3 by omega]
    simp [st5]
  · rw [List.getElem?_append_right (by omega), show P.length + 5 - 1 - P.length = 4 by omega]
    simp [st5]

theorem flat_succ (f : ℕ → List ℤ) (i : ℕ) :
    (List.range (i + 1)).flatMap f = (List.range i).flatMap f ++ f i := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem descB_twin (k r h aT x b : ℕ) (hk : 0 < k) (hr : 0 < r) (hb : cells k h ≤ b) :
    IsTwin (descB r) (8 + 1)
      (fun ys m => ∃ (i : ℕ) (e4 e5 e6 e7 : ℤ) (pfx : List ℤ),
        ys = [(h : ℤ), (aT : ℤ), (x : ℤ), (b : ℤ), e4, e5, e6, e7, (i : ℤ)] ∧ i < h ∧
        m.buf = pfx ++ (List.range (i + 1)).flatMap (fun j => st5 (dS k r h x b j)) ∧
        HeapAt m aT (pf (levPairs k r h)))
      (fun ys _ => st5 (dS k r h x b ((ys.getD 8 0).toNat + 1))) (fun _ => 60) (fun _ => descBw k r h x b) := by
  have hcapZ : ∀ Z, descBw k r h x b ≤ Z → b + x + count k r h + h + 3 * r + 4 < 2 ^ Z := fun Z hZ =>
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by unfold descBw at hZ; omega))
  refine TW5.ofFits (by simp [descB, LProg.WS, Atom.WS, outsP]) ?_ ?_ ?_ ?_
  · rintro ys m - ⟨i, e4, e5, e6, e7, pfx, rfl, hi, hbuf, hT⟩
    rw [flat_succ, ← List.append_assoc] at hbuf
    obtain ⟨l1, l2, l3, l4, l5⟩ := last5 (pfx ++ (List.range i).flatMap (fun j => st5 (dS k r h x b j)))
      (dS k r h x b i)
    rw [← hbuf] at l1 l2 l3 l4 l5
    rw [descB_run k r h aT (x : ℤ) (b : ℤ) e4 e5 e6 e7 (i : ℤ) m _ _ _ _ _ l1 l2 l3 l4 l5 hT]
    simp only [List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, dS, Function.iterate_succ_apply']
  · rintro ys m - -
    simp only [descB, LProg.work, outsP]
    split_ifs <;> simp
  · rintro Z ys m - ⟨i, e4, e5, e6, e7, pfx, rfl, hi, hbuf, hT⟩ hB _ hM h1 _
    have hZ := hcapZ Z hB
    rw [flat_succ, ← List.append_assoc] at hbuf
    obtain ⟨l1, l2, l3, l4, l5⟩ := last5 (pfx ++ (List.range i).flatMap (fun j => st5 (dS k r h x b j)))
      (dS k r h x b i)
    rw [← hbuf] at l1 l2 l3 l4 l5
    have hL5 : 5 ≤ m.buf.length := by rw [hbuf]; simp [st5]; omega
    have hinv := dS_inv k r h x b hb i
    exact descB_fits k r h aT (x : ℤ) (b : ℤ) e4 e5 e6 e7 (i : ℤ) m Z _ _ _ _ _ hk hr l1 l2 l3 l4 l5 hT hL5
      (by omega) hM.2.2.2 (b + x) hinv (by omega) (by omega)
  · intro _
    simp [descB, LProg.lmax, Atom.lmax, outsP, descBw]
    omega

/-- The descent states of one line, flattened. -/
def descOut (k r h x b : ℕ) : List ℤ := (List.range (h + 1)).flatMap fun j => st5 (dS k r h x b j)

set_option maxHeartbeats 1000000 in
/-- **The descent of one line.** -/
theorem desc_twin (k r h aT x b : ℕ) (hk : 0 < k) (hr : 0 < r) (hb : cells k h ≤ b) :
    IsTwin (descP r) 4 (fun xs m => xs = [(h : ℤ), (aT : ℤ), (x : ℤ), (b : ℤ)] ∧ HeapAt m aT (pf (levPairs k r h)))
      (fun _ _ => descOut k r h x b) (fun _ => 62 * h + 20) (fun _ => descBw k r h x b) := by
  have hcapZ : ∀ Z, descBw k r h x b ≤ Z → b + x + count k r h + h + 3 * r + 4 < 2 ^ Z := fun Z hZ =>
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by unfold descBw at hZ; omega))
  have hb' := descB_twin k r h aT x b hk hr hb
  -- the loop, at depth 8
  have hl := TW5.loop (k := 8) (.var 0) (by simp [Atom.WS]) hb'
    (pre := fun xs m => ∃ (e4 e5 e6 : ℤ), xs = [(h : ℤ), (aT : ℤ), (x : ℤ), (b : ℤ), e4, e5, e6,
      ((cells k h : ℕ) : ℤ)] ∧ (∃ pfx, m.buf = pfx ++ st5 (dS k r h x b 0)) ∧ HeapAt m aT (pf (levPairs k r h)))
    (out := fun _ _ => (List.range h).flatMap fun j => st5 (dS k r h x b (j + 1)))
    (W := fun _ => 62 * h + 2) (B := fun _ => descBw k r h x b)
    (fun _ _ i m' => (∃ pfx, m'.buf = pfx ++ (List.range (i + 1)).flatMap (fun j => st5 (dS k r h x b j))) ∧
      HeapAt m' aT (pf (levPairs k r h)))
    (fun _ i => st5 (dS k r h x b (i + 1)))
    (by
      rintro xs m - ⟨e4, e5, e6, -, ⟨pfx, hbuf⟩, hT⟩
      exact ⟨⟨pfx, by simp [hbuf]⟩, hT⟩)
    (by
      rintro xs m i m' - ⟨e4, e5, e6, rfl, -, -⟩ hi ⟨⟨pfx, hbuf⟩, hT⟩
      simp only [Atom.ev, List.getD_cons_zero, Int.toNat_natCast] at hi
      have hpre : ∃ (i' : ℕ) (e4' e5' e6' e7' : ℤ) (pfx' : List ℤ),
          [(h : ℤ), (aT : ℤ), (x : ℤ), (b : ℤ), e4, e5, e6, ((cells k h : ℕ) : ℤ)] ++ [(i : ℤ)] =
            [(h : ℤ), (aT : ℤ), (x : ℤ), (b : ℤ), e4', e5', e6', e7', (i' : ℤ)] ∧ i' < h ∧
          m'.buf = pfx' ++ (List.range (i' + 1)).flatMap (fun j => st5 (dS k r h x b j)) ∧
          HeapAt m' aT (pf (levPairs k r h)) := ⟨i, e4, e5, e6, _, pfx, rfl, hi, hbuf, hT⟩
      refine ⟨hpre, by simp, ⟨pfx, ?_⟩, TW5.heapAt_run hT _ _⟩
      rw [hb'.run _ _ (by simp) hpre, hbuf, flat_succ (fun j => st5 (dS k r h x b j)) (i + 1)]
      simp)
    (by rintro xs m - ⟨e4, e5, e6, rfl, -, -⟩; simp [Atom.ev])
    (by
      rintro xs m - ⟨e4, e5, e6, rfl, -, -⟩
      simp [Atom.ev]
      ring_nf; omega)
    (fun _ _ _ _ _ _ => le_refl _) rfl
  -- the first state, then the loop
  have hs := TW5.seq (k := 8) (isTwin_outs (pre := fun _ _ => True) (B := fun _ => descBw k r h x b)
      [.lit 0, .var 2, .lit 0, .var 7, .var 3]
      (by simp [Atom.WS]) (by
        intro xs Z hZ a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [Atom.Lit]))
    hl (pre := fun xs m => ∃ (e4 e5 e6 : ℤ), xs = [(h : ℤ), (aT : ℤ), (x : ℤ), (b : ℤ), e4, e5, e6,
      ((cells k h : ℕ) : ℤ)] ∧ HeapAt m aT (pf (levPairs k r h)))
    (out := fun _ _ => descOut k r h x b)
    (by
      rintro xs m - ⟨e4, e5, e6, rfl, hT⟩
      refine ⟨trivial, e4, e5, e6, rfl, ⟨m.buf, ?_⟩, TW5.heapAt_run hT _ _⟩
      rw [(isTwin_outs (k := 8) (pre := fun _ _ => True) (B := fun _ => descBw k r h x b)
        [.lit 0, .var 2, .lit 0, .var 7, .var 3] (by simp [Atom.WS]) (by
        intro xs Z hZ a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [Atom.Lit])).run _ _ (by simp) trivial]
      simp [st5, dS, Atom.ev])
    (by
      rintro xs m - ⟨e4, e5, e6, rfl, -⟩
      simp [descOut, List.range_succ_eq_map, List.flatMap_map, st5, dS, Atom.ev])
  have hTl : ∀ m, HeapAt m aT (pf (levPairs k r h)) → aT + 2 * (h + 1) ≤ m.heap.length := fun m hT => by
    have := hT.1; simpa [pf_length, levPairs] using this
  have hcc : cells k h ≤ count k r h := cells_le_count h
  have hch := count_ge hk hr h
  have h7 := TW5.bind (k := 7) .mul (.var 6) (.var 6) (by simp [Atom.WS]) (by simp [Atom.WS]) hs
    (pre := fun xs m => ∃ (e4 e5 : ℤ), xs = [(h : ℤ), (aT : ℤ), (x : ℤ), (b : ℤ), e4, e5, ((k ^ h : ℕ) : ℤ)] ∧
      HeapAt m aT (pf (levPairs k r h)))
    (out := fun _ _ => descOut k r h x b) (W := fun _ => 62 * h + 13) (B := fun _ => descBw k r h x b)
    (by
      rintro xs m - ⟨e4, e5, rfl, hT⟩
      refine ⟨e4, e5, ((k ^ h : ℕ) : ℤ), ?_, hT⟩
      simp [Atom.ev, cells])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by simp; omega) (fun _ _ _ _ => by simp)
    (by
      rintro Z xs m - ⟨e4, e5, rfl, -⟩ hB _ _ _ _
      have := hcapZ Z hB
      simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, app_mul']
      rw [show ((k ^ h : ℕ) : ℤ) * ((k ^ h : ℕ) : ℤ) = ((cells k h : ℕ) : ℤ) by push_cast [cells]; ring,
        Int.natAbs_natCast]
      omega)
  have h6 := TW5.hget (k := 6) (.var 5) (by simp [Atom.WS]) h7
    (pre := fun xs m => ∃ (e4 : ℤ), xs = [(h : ℤ), (aT : ℤ), (x : ℤ), (b : ℤ), e4, ((aT + 2 * h : ℕ) : ℤ)] ∧
      HeapAt m aT (pf (levPairs k r h)))
    (out := fun _ _ => descOut k r h x b) (W := fun _ => 62 * h + 15) (B := fun _ => descBw k r h x b)
    (by
      rintro xs m - ⟨e4, rfl, hT⟩
      refine ⟨e4, ((aT + 2 * h : ℕ) : ℤ), ?_, hT⟩
      have := (lev_read (H := h) hT le_rfl).1
      simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, this]
      rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro xs m - ⟨e4, rfl, hT⟩
      have := hTl m hT
      simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
      omega)
  have h5 := TW5.bind (k := 5) .add (.var 1) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS]) h6
    (pre := fun xs m => xs = [(h : ℤ), (aT : ℤ), (x : ℤ), (b : ℤ), ((2 * h : ℕ) : ℤ)] ∧
      HeapAt m aT (pf (levPairs k r h)))
    (out := fun _ _ => descOut k r h x b) (W := fun _ => 62 * h + 16) (B := fun _ => descBw k r h x b)
    (by
      rintro xs m - ⟨rfl, hT⟩
      refine ⟨((2 * h : ℕ) : ℤ), ?_, hT⟩
      simp [Atom.ev])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z xs m - ⟨rfl, hT⟩ _ _ hM _ _
      have := hTl m hT
      have := hM.2.2.2
      simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, app_add']
      omega)
  have h4 := TW5.bind (k := 4) .add (.var 0) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) h5
    (pre := fun xs m => xs = [(h : ℤ), (aT : ℤ), (x : ℤ), (b : ℤ)] ∧ HeapAt m aT (pf (levPairs k r h)))
    (out := fun _ _ => descOut k r h x b) (W := fun _ => 62 * h + 20) (B := fun _ => descBw k r h x b)
    (by
      rintro xs m - ⟨rfl, hT⟩
      refine ⟨?_, hT⟩
      simp [Atom.ev]; ring)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z xs m - ⟨rfl, -⟩ hB _ _ _ _
      have := hcapZ Z hB
      simp only [Atom.ev, List.getD_cons_zero, app_add']
      omega)
  exact h4

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis
