import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.MuxPins

set_option autoImplicit false

/-! # Diagonal words of a port (`diag_twin'`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

theorem diagPins_eq {s : ℕ} (P : Port (s + s) (s + s)) (W V : ℕ) (hW : 1 ≤ W) {i : ℕ} (hi : i < s) :
    WiredScreen.diagPins P W V i = (List.range V).map fun t => ppad P 0 i i (min t (W - 1)) := by
  have hj : (finSumFinEquiv (Sum.inl (⟨i, hi⟩ : Fin s) : Fin s ⊕ Fin s) : Fin (s + s)) = ⟨i, by omega⟩ := rfl
  simp only [WiredScreen.diagPins, hi, dite_true, hj]
  have hp : ∀ t, ppad P 0 i i t = P ⟨i, by omega⟩ ⟨i, by omega⟩ t := fun t => ppad_lt (by omega) (by omega)
  simp only [hp]
  apply List.ext_getElem (by simp [WiredScreen.resize_length])
  intro t h1 h2
  simp only [List.length_map, List.length_range] at h2
  simp only [WiredScreen.resize, WiredScreen.wordPins, SLC.topW, List.length_map, List.length_range',
    List.getElem_map, List.getElem_range]
  split_ifs with hV
  · simp [List.getElem_take, (by omega : min t (W - 1) = t)]
  · by_cases ht : t < W
    · rw [List.getElem_append_left (by simp; omega)]
      simp [(by omega : min t (W - 1) = t)]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, (by omega : min t (W - 1) = W - 1),
        (by omega : W - 1 < W)]

/-- Leaf at depth 8 (`s W V z₀ z₁ aP i t`): entry `(i, i, min t (W - 1))` of the table at `aP`. -/
def diagLeaf : LProg :=
  .bind .add (.var 0) (.var 0) (.bind .mul (.var 6) (.var 8) (.bind .add (.var 9) (.var 6)
    (.bind .mul (.var 10) (.var 1) (.bind .sub (.var 1) (.lit 1) (.bind .monus (.var 7) (.var 12)
      (.bind .sub (.var 7) (.var 13) (.bind .add (.var 11) (.var 14) (.bind .add (.var 5) (.var 15)
        (.hget (.var 16) (.out (.var 17)))))))))))

def diagP : LProg := .seq (.loop (.var 0) (.loop (.var 2) diagLeaf)) (.seq (.out (.var 3)) (.out (.var 4)))

theorem diag_prog (s W V z₀ z₁ : ℕ) (P : Port (s + s) (s + s)) (aP : ℕ) (hW : 1 ≤ W) :
    IsTwin diagP 6 (PE [(s : ℤ), (W : ℤ), (V : ℤ), (z₀ : ℤ), (z₁ : ℤ), (aP : ℤ)]
        (fun m => HeapAt m aP (encPort W P)))
      (fun _ _ => encL (srcTab s (WiredScreen.diagPins P W V) z₀ z₁))
      (fun _ => (14 + 8) * ((s + 1) * (V + 1)) + (2 + 2)) (fun _ => max 1 (max 0 0)) := by
  let pre := PE [(s : ℤ), (W : ℤ), (V : ℤ), (z₀ : ℤ), (z₁ : ℤ), (aP : ℤ)] (fun m => HeapAt m aP (encPort W P))
  have hS : TW5.Stable pre := PE_stable MS_heapAt
  have hleaf : IsTwin diagLeaf 8 (LP2 6 pre (fun xs => TW5.px xs 0) (fun xs => TW5.px xs 2))
      (fun ws _ => [(fun (_ : List ℤ) (i t : ℕ) => ((ppad P 0 i i (min t (W - 1)) : ℕ) : ℤ)) (ws.take 6)
        (TW5.px ws 6) (TW5.px ws (6 + 1))]) (fun _ => 14) (fun ws => (fun _ => 1) (ws.take 6)) := by
    refine TW5.ofFits (by simp [diagLeaf, LProg.WS, Atom.WS]) ?_ ?_ ?_
      (by intro; simp [diagLeaf, LProg.lmax, Atom.lmax])
    · rintro ys m - ⟨zs, t, -, rfl, ⟨xs, i, -, rfl, ⟨rfl, hH⟩, hi⟩, ht⟩
      simp only [TW5.px, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
        List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast] at hi ht ⊢
      have hm : max ((t : ℤ) - ((W : ℤ) - 1)) 0 = ((t - (W - 1) : ℕ) : ℤ) := by omega
      have hm2 : (t : ℤ) - ((t - (W - 1) : ℕ) : ℤ) = ((min t (W - 1) : ℕ) : ℤ) := by omega
      have hr := heap_encPort hH (by omega : i < s + s) (by omega : i < s + s) (by omega : min t (W - 1) < W)
      simp only [diagLeaf, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, hm, hm2]
      simp only [← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast, hr]
    · rintro ys m - -
      simp [diagLeaf, LProg.work]
    · rintro Z ys m - ⟨zs, t, -, rfl, ⟨xs, i, -, rfl, ⟨rfl, hH⟩, hi⟩, ht⟩ - hE hM h1 -
      simp only [TW5.px, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
        List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast] at hi ht
      have hW' : W < 2 ^ Z := by simpa using hE (W : ℤ) (by simp)
      have hV' : V < 2 ^ Z := by simpa using hE (V : ℤ) (by simp)
      have hm : max ((t : ℤ) - ((W : ℤ) - 1)) 0 = ((t - (W - 1) : ℕ) : ℤ) := by omega
      have hm2 : (t : ℤ) - ((t - (W - 1) : ℕ) : ℤ) = ((min t (W - 1) : ℕ) : ℤ) := by omega
      have hL : aP + (s + s) * (s + s) * W ≤ m.heap.length := by have := hH.1; rwa [encPort_length] at this
      obtain ⟨b1, b2, b3, b4, b5⟩ := idx_bounds (by omega : i < s + s) (by omega : i < s + s)
        (by omega : min t (W - 1) < W) hL hM.2.2.2
      have b6 := idx3_lt (by omega : i < s + s) (by omega : i < s + s) (by omega : min t (W - 1) < W)
      have hss : s + s ≤ (s + s) * (s + s) * W := by
        have : s + s ≤ (s + s) * (s + s) := Nat.le_mul_of_pos_left _ (by omega)
        exact this.trans (Nat.le_mul_of_pos_right _ hW)
      simp only [diagLeaf, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, hm, hm2]
      have e1 : (W : ℤ) - 1 = ((W - 1 : ℕ) : ℤ) := by omega
      simp only [e1, ← Nat.cast_mul, ← Nat.cast_add, Int.natAbs_natCast, Int.toNat_natCast]
      have hHl := hM.2.2.2
      refine ⟨by omega, b1, b2, b3, by omega, by omega, by omega, b4, b5, by omega, by omega⟩
  have h := tab2 (k := 6) hS (.var 0) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (fun xs => TW5.px xs 0) (fun xs => TW5.px xs 2) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => (px_take (by omega)).symm)
    (fun (_ : List ℤ) (i t : ℕ) => ((ppad P 0 i i (min t (W - 1)) : ℕ) : ℤ)) 14 (fun _ => 1) hleaf
  have h2 := seqE (k := 6) (L := [(s : ℤ), (W : ℤ), (V : ℤ), (z₀ : ℤ), (z₁ : ℤ), (aP : ℤ)]) MS_heapAt
    (out_E (Q := fun m => HeapAt m aP (encPort W P)) (by simp) 3 (by omega))
    (out_E (Q := fun m => HeapAt m aP (encPort W P)) (by simp) 4 (by omega))
  have h1 : IsTwin (.loop (.var 0) (.loop (.var 2) diagLeaf)) 6 pre
      (fun _ _ => (List.range s).flatMap fun i => encL (WiredScreen.diagPins P W V i))
      (fun _ => (14 + 8) * ((s + 1) * (V + 1))) (fun _ => 1) := by
    refine TW5.weaken h (fun _ _ _ h => h) ?_ ?_ (fun _ _ _ _ => le_rfl)
    · rintro xs m - ⟨rfl, -⟩
      simp only [TW5.px, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
      refine List.flatMap_congr fun i hi => ?_
      rw [diagPins_eq P W V hW (List.mem_range.1 hi), encL_map]
    · rintro xs m - ⟨rfl, -⟩
      simp only [TW5.px, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, le_refl]
  refine (seqE (k := 6) MS_heapAt h1 h2).mono (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => le_rfl)
    (fun _ => le_rfl)
  rw [srcTab, encL, List.map_append, ← encL, ← encL, encL_flatMap]
  rfl

theorem diag_twin' : ∃ (T : LProg) (C : ℕ), ∀ (s W V z₀ z₁ : ℕ) (P : Port (s + s) (s + s)) (aP : ℕ), 1 ≤ W →
    IsTwin T 6 (fun xs m => xs = [(s : ℤ), (W : ℤ), (V : ℤ), (z₀ : ℤ), (z₁ : ℤ), (aP : ℤ)] ∧
        HeapAt m aP (encPort W P))
      (fun _ _ => encL (srcTab s (WiredScreen.diagPins P W V) z₀ z₁))
      (fun _ => C * ((s + 1) * (V + 1))) (fun _ => C) :=
  ⟨diagP, 26, fun s W V z₀ z₁ P aP hW => (diag_prog s W V z₀ z₁ P aP hW).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ => by nlinarith) (fun _ => by simp)⟩

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
