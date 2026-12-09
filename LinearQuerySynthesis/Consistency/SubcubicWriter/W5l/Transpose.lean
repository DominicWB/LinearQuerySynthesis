import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.Tab3

set_option autoImplicit false

/-! # Transposed-port twin (`transpose_twin'`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

/-- Leaf at depth 7 (`W a b aA i j t`): entry `(j, i, t)` of the table at `aA` (stride `b`). -/
def trLeaf : LProg :=
  .bind .mul (.var 5) (.var 2) (.bind .add (.var 7) (.var 4) (.bind .mul (.var 8) (.var 0)
    (.bind .add (.var 9) (.var 6) (.bind .add (.var 3) (.var 10) (.hget (.var 11) (.out (.var 12)))))))

def trP : LProg := .loop (.var 2) (.loop (.var 1) (.loop (.var 0) trLeaf))

theorem tr_heap {a b W aA i j t : ℕ} {A : Port a b} {m : Mem} (hH : HeapAt m aA (encPort W A)) (hj : j < a)
    (hi : i < b) (ht : t < W) :
    m.heap.getD ((aA : ℤ) + (((j : ℤ) * b + i) * W + t)).toNat 0 = ((ppad A 0 j i t : ℕ) : ℤ) := by
  rw [show ((aA : ℤ) + (((j : ℤ) * b + i) * W + t)) = ((aA + ((j * b + i) * W + t) : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast]
  exact heap_encPort hH hj hi ht

theorem transpose_prog (W a b : ℕ) (A : Port a b) (aA : ℕ) :
    IsTwin trP 4 (fun xs m => xs = [(W : ℤ), (a : ℤ), (b : ℤ), (aA : ℤ)] ∧ HeapAt m aA (encPort W A))
      (fun _ _ => encPort W (fun (i : Fin b) (j : Fin a) (t : ℕ) => A j i t))
      (fun _ => 21 * ((a + 1) * (b + 1) * (W + 1))) (fun _ => 0) := by
  let pre : List ℤ → Mem → Prop := fun xs m => xs = [(W : ℤ), (a : ℤ), (b : ℤ), (aA : ℤ)] ∧
    HeapAt m aA (encPort W A)
  have hS : TW5.Stable pre := fun _ _ P env h => ⟨h.1, TW5.heapAt_run h.2 P env⟩
  have hleaf : IsTwin trLeaf 7 (LP3 4 pre (fun xs => TW5.px xs 2) (fun xs => TW5.px xs 1) (fun xs => TW5.px xs 0))
      (fun ws _ => [(fun (_ : List ℤ) (i j t : ℕ) => ((ppad A 0 j i t : ℕ) : ℤ)) (ws.take 4) (TW5.px ws 4)
        (TW5.px ws (4 + 1)) (TW5.px ws (4 + 2))]) (fun _ => 9) (fun ws => (fun _ => 0) (ws.take 4)) := by
    refine TW5.ofFits (by simp [trLeaf, LProg.WS, Atom.WS]) ?_ ?_ ?_
      (by intro; simp [trLeaf, LProg.lmax, Atom.lmax])
    · rintro ys m - ⟨zs, t, -, rfl, ⟨ws, j, -, rfl, ⟨xs, i, -, rfl, ⟨rfl, hH⟩, hi⟩, hj⟩, ht⟩
      simp only [TW5.px, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
        List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast] at hi hj ht ⊢
      simp only [trLeaf, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, tr_heap hH hj hi ht]
    · rintro ys m - -
      simp [trLeaf, LProg.work]
    · rintro Z ys m - ⟨zs, t, -, rfl, ⟨ws, j, -, rfl, ⟨xs, i, -, rfl, ⟨rfl, hH⟩, hi⟩, hj⟩, ht⟩ - - hM h1 -
      simp only [TW5.px, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
        List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast] at hi hj ht
      have hL : aA + a * b * W ≤ m.heap.length := by have := hH.1; rwa [encPort_length] at this
      obtain ⟨b1, b2, b3, b4, b5⟩ := idx_bounds hj hi ht hL hM.2.2.2
      have b6 := idx3_lt hj hi ht
      simp only [trLeaf, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero]
      simp only [← Nat.cast_mul, ← Nat.cast_add, Int.natAbs_natCast, Int.toNat_natCast]
      refine ⟨b1, b2, b3, b4, b5, by omega, by omega⟩
  have h := tab3 (k := 4) hS (.var 2) (.var 1) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp [Atom.WS]) (fun xs => TW5.px xs 2) (fun xs => TW5.px xs 1) (fun xs => TW5.px xs 0)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => (px_take (by omega)).symm) (fun _ _ _ _ => (px_take (by omega)).symm)
    (fun (_ : List ℤ) (i j t : ℕ) => ((ppad A 0 j i t : ℕ) : ℤ)) 9 (fun _ => 0) hleaf
  refine TW5.weaken h (fun _ _ _ hp => hp) ?_ ?_ (fun _ _ _ _ => le_refl _)
  · rintro xs m - ⟨rfl, -⟩
    simp only [TW5.px, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    rw [encPort_eq, encL_flatMap]
    refine List.flatMap_congr fun i hi => ?_
    rw [encL_flatMap]
    refine List.flatMap_congr fun j hj => ?_
    rw [encL_map]
    refine List.flatMap_congr fun t _ => ?_
    rw [List.mem_range] at hi hj
    simp [ppad, hi, hj]
  · rintro xs m - ⟨rfl, -⟩
    simp only [TW5.px, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    exact le_of_eq (by ring)

theorem transpose_twin' : ∃ (T : LProg) (C : ℕ), ∀ (W a b : ℕ) (A : Port a b) (aA : ℕ),
    IsTwin T 4 (fun xs m => xs = [(W : ℤ), (a : ℤ), (b : ℤ), (aA : ℤ)] ∧ HeapAt m aA (encPort W A))
      (fun _ _ => encPort W (fun (i : Fin b) (j : Fin a) (t : ℕ) => A j i t))
      (fun _ => C * ((a + 1) * (b + 1) * (W + 1))) (fun _ => C) :=
  ⟨trP, 21, fun W a b A aA => (transpose_prog W a b A aA).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => Nat.zero_le _)⟩

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
