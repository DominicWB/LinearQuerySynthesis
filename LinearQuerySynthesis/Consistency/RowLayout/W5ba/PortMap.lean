import LinearQuerySynthesis.Consistency.RowLayout.W5ba.Progs
set_option autoImplicit false

/-!
`portMapP = loop len pmBody` (`Progs.lean`): at index `i` it reads `t = heap[a + i]` and writes
`rb + min (fe + min t n1) n2 = port rb n2 (port fe n1 t)`, with `min x n = x - (x ∸ n)` (8 binds and a
read, work 11 per entry, 13 with the loop). Every intermediate value is at most `t` or
`rb + n2 + fe + n1`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowTwin

namespace W5ba

open IBC IBC.LP

/-- `(range |l|).flatMap (fun i => [g l[i]]) = encL (l.map g)`. -/
theorem flatMap_range_map (g : ℕ → ℕ) (l : List ℕ) :
    (List.range l.length).flatMap (fun i : ℕ => [((g (l.getD i 0) : ℕ) : ℤ)]) = encL (l.map g) := by
  have h := flatMap_range_getD (encL (l.map g))
  have hl : (encL (l.map g)).length = l.length := by simp [encL]
  rw [hl] at h
  rw [← h]
  apply List.flatMap_congr
  intro i hi
  rw [List.mem_range] at hi
  simp [encL, List.getD_eq_getElem?_getD, hi]

/-- The body at `[rb, n2, fe, n1, a, len, i]`. -/
theorem pmBody_twin (rb n2 fe n1 a : ℕ) (l : List ℕ) :
    IsTwin pmBody 7
      (fun ys m => ∃ i : ℕ, ys = [(rb : ℤ), (n2 : ℤ), (fe : ℤ), (n1 : ℤ), (a : ℤ), (l.length : ℤ), (i : ℤ)] ∧
        i < l.length ∧ HeapAt m a (encL l))
      (fun ys _ => [((WiredProduct.port rb n2 (WiredProduct.port fe n1 (l.getD (ys.getD 6 0).toNat 0)) : ℕ) : ℤ)])
      (fun _ => 11) (fun _ => (rb + n2 + fe + n1 + 1).size) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [pmBody, LProg.WS, Atom.WS]
  · rintro ys m - ⟨i, rfl, hi, hH⟩
    have e := TW5.heapAt_encL hH hi
    simp only [pmBody, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, TW5.toNat_cast_add, e, Int.toNat_natCast, WiredProduct.port]
    simp only [List.append_cancel_left_eq, List.cons.injEq, and_true]
    push_cast
    omega
  · rintro ys m - ⟨i, rfl, hi, hH⟩
    simp [pmBody, LProg.work]
  · rintro Z ys m - ⟨i, rfl, hi, hH⟩ hB hE hM h1 -
    have e := TW5.heapAt_encL hH hi
    have hlt := TW5.heapAt_encL_lt hH hi
    have hZ := hM.2.2.2
    have ht : ((l.getD i 0 : ℕ) : ℤ).natAbs < 2 ^ Z := by rw [← e]; exact getD_lt_of hM.2.1 _
    rw [Int.natAbs_natCast] at ht
    have hsz : rb + n2 + fe + n1 + 1 < 2 ^ Z :=
      lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) hB)
    have F : pmBody.Fits Z [(rb : ℤ), (n2 : ℤ), (fe : ℤ), (n1 : ℤ), (a : ℤ), (l.length : ℤ), (i : ℤ)] m := by
      simp only [pmBody, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, TW5.toNat_cast_add, e]
      refine ⟨by omega, hlt, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    refine ⟨F, memB_run _ _ m ?_ hE hM F⟩
    simp [pmBody, LProg.Lit, Atom.Lit]

/-- **(3), with explicit constants**: work `13 |l| + 2`, width `(rb + n2 + fe + n1 + 1).size`. -/
theorem portMap_twinC (rb n2 fe n1 : ℕ) (l : List ℕ) (a : ℕ) :
    IsTwin portMapP 6 (fun xs m => xs = [(rb : ℤ), (n2 : ℤ), (fe : ℤ), (n1 : ℤ), (a : ℤ), (l.length : ℤ)] ∧
        HeapAt m a (encL l))
      (fun _ _ => encL (l.map fun t => WiredProduct.port rb n2 (WiredProduct.port fe n1 t)))
      (fun _ => 13 * l.length + 2) (fun _ => (rb + n2 + fe + n1 + 1).size) := by
  have hL := IsTwin.loop
    (pre := fun xs m => xs = [(rb : ℤ), (n2 : ℤ), (fe : ℤ), (n1 : ℤ), (a : ℤ), (l.length : ℤ)] ∧
      HeapAt m a (encL l))
    (pmBody_twin rb n2 fe n1 a l) (.var 5) (show 5 < 6 by omega) (fun _ => l.length) (fun _ => 11)
    (fun xs m _ hp => by rw [hp.1]; simp [Atom.ev])
    (fun xs m i _ hp hi => ⟨i, by rw [hp.1]; rfl, hi, hp.2⟩)
    (fun xs m i _ hp _ => ⟨hp.1, TW5.heapAt_run hp.2 _ _⟩)
    (fun _ _ _ _ _ _ => le_refl _) (fun _ => (rb + n2 + fe + n1 + 1).size) (fun _ _ _ _ _ _ => le_refl _)
  refine hL.mono (fun _ _ _ h => h) (fun xs m _ hp => ?_) ?_ (fun _ => le_refl _)
  · rw [hp.1]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    exact flatMap_range_map (fun t => WiredProduct.port rb n2 (WiredProduct.port fe n1 t)) l
  · intro _
    show 2 + l.length * (11 + 2) ≤ 13 * l.length + 2
    omega

end W5ba

open IBC IBC.LP

/--  **(3)**, the interface statement (RowSubJ), with `T = portMapP`, `c = 13`. -/
theorem portMap_twin_W5ba : ∃ (T : LProg) (c : ℕ), ∀ (rb n2 fe n1 : ℕ) (l : List ℕ) (a : ℕ),
    IsTwin T 6 (fun xs m => xs = [(rb : ℤ), (n2 : ℤ), (fe : ℤ), (n1 : ℤ), (a : ℤ), (l.length : ℤ)] ∧
        HeapAt m a (encL l))
      (fun _ _ => encL (l.map fun t => WiredProduct.port rb n2 (WiredProduct.port fe n1 t)))
      (fun _ => c * (l.length + 1)) (fun _ => (rb + n2 + fe + n1 + 1).size + c) := by
  refine ⟨W5ba.portMapP, 13, fun rb n2 fe n1 l a => ?_⟩
  refine (W5ba.portMap_twinC rb n2 fe n1 l a).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) ?_ ?_
  · intro _
    show 13 * l.length + 2 ≤ 13 * (l.length + 1)
    omega
  · intro _
    show (rb + n2 + fe + n1 + 1).size ≤ (rb + n2 + fe + n1 + 1).size + 13
    omega

end RowTwin

end RandomSubcubic

end LinearQuerySynthesis

