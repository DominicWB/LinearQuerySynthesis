import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.Transpose

set_option autoImplicit false

/-! # Output port of a kernel product (`portOf_twin'`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

/-- Leaf at depth 10 (`base n W kh a c aT i j t`): `port base n x` for the entry `x` of the table at
`aT` at `(i, j, t)` (stride `kh`). -/
def pofLeaf : LProg :=
  .bind .mul (.var 7) (.var 3) (.bind .add (.var 10) (.var 8) (.bind .mul (.var 11) (.var 2)
    (.bind .add (.var 12) (.var 9) (.bind .add (.var 6) (.var 13) (.hget (.var 14)
      (.bind .monus (.var 15) (.var 1) (.bind .sub (.var 15) (.var 16) (.bind .add (.var 0) (.var 17)
        (.out (.var 18))))))))))

def pofP : LProg := .loop (.var 4) (.loop (.var 5) (.loop (.var 2) pofLeaf))

theorem port_vals (base n X : ℕ) : max ((X : ℤ) - n) 0 = ((X - n : ℕ) : ℤ) ∧
    (X : ℤ) - ((X - n : ℕ) : ℤ) = ((min X n : ℕ) : ℤ) ∧
    (base : ℤ) + ((min X n : ℕ) : ℤ) = ((WiredProduct.port base n X : ℕ) : ℤ) := by
  refine ⟨by omega, by omega, by simp [WiredProduct.port]⟩

theorem portOf_prog (base n W kh a c : ℕ) (P : Port kh kh) (aT : ℕ) (ha : a ≤ kh) (hc : c ≤ kh) :
    IsTwin pofP 7 (fun xs m => xs = [(base : ℤ), (n : ℤ), (W : ℤ), (kh : ℤ), (a : ℤ), (c : ℤ), (aT : ℤ)] ∧
        HeapAt m aT (encPort W P))
      (fun _ _ => (List.range a).flatMap fun i => (List.range c).flatMap fun j => (List.range W).flatMap fun t =>
        [((WiredProduct.port base n (ppad P 0 i j t) : ℕ) : ℤ)])
      (fun _ => 24 * ((a + 1) * (c + 1) * (W + 1))) (fun _ => (base + n).size) := by
  let pre : List ℤ → Mem → Prop := fun xs m =>
    xs = [(base : ℤ), (n : ℤ), (W : ℤ), (kh : ℤ), (a : ℤ), (c : ℤ), (aT : ℤ)] ∧ HeapAt m aT (encPort W P)
  have hS : TW5.Stable pre := fun _ _ Q env h => ⟨h.1, TW5.heapAt_run h.2 Q env⟩
  have hleaf : IsTwin pofLeaf 10 (LP3 7 pre (fun xs => TW5.px xs 4) (fun xs => TW5.px xs 5) (fun xs => TW5.px xs 2))
      (fun ws _ => [(fun (_ : List ℤ) (i j t : ℕ) => ((WiredProduct.port base n (ppad P 0 i j t) : ℕ) : ℤ))
        (ws.take 7) (TW5.px ws 7) (TW5.px ws (7 + 1)) (TW5.px ws (7 + 2))]) (fun _ => 12)
      (fun ws => (fun _ => (base + n).size) (ws.take 7)) := by
    refine TW5.ofFits (by simp [pofLeaf, LProg.WS, Atom.WS]) ?_ ?_ ?_
      (by intro; simp [pofLeaf, LProg.lmax, Atom.lmax])
    · rintro ys m - ⟨zs, t, -, rfl, ⟨ws, j, -, rfl, ⟨xs, i, -, rfl, ⟨rfl, hH⟩, hi⟩, hj⟩, ht⟩
      simp only [TW5.px, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
        List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast] at hi hj ht ⊢
      obtain ⟨e1, e2, e3⟩ := port_vals base n (ppad P 0 i j t)
      simp only [pofLeaf, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, tr_heap hH (by omega : i < kh) (by omega : j < kh) ht, e1, e2, e3]
    · rintro ys m - -
      simp [pofLeaf, LProg.work]
    · rintro Z ys m - ⟨zs, t, -, rfl, ⟨ws, j, -, rfl, ⟨xs, i, -, rfl, ⟨rfl, hH⟩, hi⟩, hj⟩, ht⟩ hB - hM h1 -
      simp only [TW5.px, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
        List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast] at hi hj ht hB
      have hL : aT + kh * kh * W ≤ m.heap.length := by have := hH.1; rwa [encPort_length] at this
      obtain ⟨b1, b2, b3, b4, b5⟩ := idx_bounds (by omega : i < kh) (by omega : j < kh) ht hL hM.2.2.2
      have b6 := idx3_lt (by omega : i < kh) (by omega : j < kh) ht
      have hx := getD_lt_of hM.2.1 (aT + ((i * kh + j) * W + t))
      have hr := tr_heap hH (by omega : i < kh) (by omega : j < kh) ht
      rw [show ((aT : ℤ) + (((i : ℤ) * kh + j) * W + t)).toNat = aT + ((i * kh + j) * W + t) by
        rw [show ((aT : ℤ) + (((i : ℤ) * kh + j) * W + t)) = ((aT + ((i * kh + j) * W + t) : ℕ) : ℤ) by
          push_cast; ring, Int.toNat_natCast]] at hr
      rw [hr, Int.natAbs_natCast] at hx
      have hbn := lt_of_size_le hB
      obtain ⟨e1, e2, e3⟩ := port_vals base n (ppad P 0 i j t)
      simp only [pofLeaf, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, tr_heap hH (by omega : i < kh) (by omega : j < kh) ht,
        e1, e2, e3]
      simp only [← Nat.cast_mul, ← Nat.cast_add, Int.natAbs_natCast, Int.toNat_natCast]
      refine ⟨b1, b2, b3, b4, b5, by omega, by omega, by omega, ?_, by omega⟩
      simp only [WiredProduct.port]
      omega
  have h := tab3 (k := 7) hS (.var 4) (.var 5) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp [Atom.WS]) (fun xs => TW5.px xs 4) (fun xs => TW5.px xs 5) (fun xs => TW5.px xs 2)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => (px_take (by omega)).symm) (fun _ _ _ _ => (px_take (by omega)).symm)
    (fun (_ : List ℤ) (i j t : ℕ) => ((WiredProduct.port base n (ppad P 0 i j t) : ℕ) : ℤ)) 12
    (fun _ => (base + n).size) hleaf
  refine TW5.weaken h (fun _ _ _ hp => hp) ?_ ?_ (fun _ _ _ _ => le_refl _)
  · rintro xs m - ⟨rfl, -⟩
    simp only [TW5.px, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
  · rintro xs m - ⟨rfl, -⟩
    simp only [TW5.px, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    exact le_rfl

theorem portOf_eq (K : Kernel) (a c base : ℕ) (ha : a ≤ K.k ^ K.h) (hc : c ≤ K.k ^ K.h) :
    encPort K.W (portOf K base ha hc) = (List.range a).flatMap fun i => (List.range c).flatMap fun j =>
      (List.range K.W).flatMap fun t =>
        [((WiredProduct.port base (K.p + K.gs.length) (ppad (kOut K) 0 i j t) : ℕ) : ℤ)] := by
  rw [encPort_eq, encL_flatMap]
  refine List.flatMap_congr fun i hi => ?_
  rw [encL_flatMap]
  refine List.flatMap_congr fun j hj => ?_
  rw [encL_map]
  refine List.flatMap_congr fun t _ => ?_
  rw [List.mem_range] at hi hj
  simp [ppad, hi, hj, (by omega : i < K.k ^ K.h), (by omega : j < K.k ^ K.h), portOf, kOut]

theorem portOf_twin' : ∃ (T : LProg) (C : ℕ), ∀ (K : Kernel) (a c base : ℕ) (ha : a ≤ K.k ^ K.h)
    (hc : c ≤ K.k ^ K.h) (aT : ℕ),
    IsTwin T 7 (fun xs m => xs = [(base : ℤ), ((K.p + K.gs.length : ℕ) : ℤ), (K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ),
          (a : ℤ), (c : ℤ), (aT : ℤ)] ∧ HeapAt m aT (encPort K.W (kOut K)))
      (fun _ _ => encPort K.W (portOf K base ha hc))
      (fun _ => C * ((a + 1) * (c + 1) * (K.W + 1)))
      (fun _ => (base + K.cost).size + C) := by
  refine ⟨pofP, 24, fun K a c base ha hc aT => ?_⟩
  refine (portOf_prog base (K.p + K.gs.length) K.W (K.k ^ K.h) a c (kOut K) aT ha hc).mono
    (fun _ _ _ h => h) (fun _ _ _ _ => (portOf_eq K a c base ha hc).symm) (fun _ => le_refl _) (fun _ => ?_)
  have : base + (K.p + K.gs.length) ≤ base + K.cost := by simp only [Kernel.cost]; omega
  exact (Nat.size_le_size this).trans (Nat.le_add_right _ _)

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
