import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cAligned

set_option autoImplicit false

/-! Supporting definitions and lemmas (`LA`, `encAP_length`, `qw_le`, `callA_twin`, `cellA_twin`, `aligned_core`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5 ComplexFeedbackInput

section Twin

variable (e f V z d w a : ℕ) (P : ArrayPins d) (hw : ∀ i j k, (P i j k).length = w) (Bc : ℕ)
  (hBc : (e + f + V).size + 3 ≤ Bc) (hv : ∀ Z, Bc ≤ Z → 8 * (2 * d * d + e + f + V) + 8 ≤ 2 ^ Z)

/-- The parameters of the word loop. -/
def LA : List ℤ := [(e : ℤ), (f : ℤ), (V : ℤ), (z : ℤ), (d : ℤ), (w : ℤ), (a : ℤ), (d : ℤ) * d, (d : ℤ) * d + d * d]

include hw in
theorem encAP_length : (encAP P).length = (d * d + d * d) * w := by
  rw [encAP_eq]
  exact length_range_flatMap _ _ w (fun q hq => by simp [encL, extQ_length P w hw q hq])

include hw in
theorem qw_le {m : Mem} (hA : HeapAt m a (encAP P)) (q : ℕ) (hq : q < d * d + d * d) :
    a + q * w + w ≤ m.heap.length := by
  have h1 := hA.1
  rw [encAP_length d w P hw] at h1
  have : (q + 1) * w ≤ (d * d + d * d) * w := Nat.mul_le_mul_right _ hq
  rw [Nat.succ_mul] at this
  omega

include hw hBc in
theorem callA_twin : IsTwin (gridP.call 6 12 [av 0, av 1, av 2, av 3, av 11, av 5]) 12
    (fun ys m => (∃ q : ℕ, q < d * d + d * d ∧ ys = LA e f V z d w a ++ [(q : ℤ), (q : ℤ) * w, (a : ℤ) + (q : ℤ) * w]) ∧
      HeapAt m a (encAP P))
    (fun ys _ => encL (WiredGridRound.output e f V z (extQ P (px ys 9)))) (fun _ => 8 + V * 12) (fun _ => Bc) := by
  refine weaken (call grid_twin_u [av 0, av 1, av 2, av 3, av 11, av 5] rfl (by simp [Atom.WS]) _ ?_)
    (fun _ _ _ h => h) ?_ ?_ ?_
  · intro ys m _ hp
    obtain ⟨⟨q, hq, rfl⟩, hA⟩ := hp
    refine ⟨e, f, V, z, a + q * w, extQ P q, ?_, ?_⟩
    · simp [argVals, LA, Atom.ev, extQ_length P w hw q hq]
    · rw [encAP_eq] at hA
      exact heapAt_range (d * d + d * d) (fun q => encL (extQ P q)) w
        (fun x hx => by simp [encL, extQ_length P w hw x hx]) a q hq hA
  · intro ys m _ hp
    obtain ⟨⟨q, hq, rfl⟩, hA⟩ := hp
    have e4 : ((a : ℤ) + (q : ℤ) * w).toNat = a + q * w := by
      rw [show ((a : ℤ) + (q : ℤ) * w) = ((a + q * w : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    have hH : HeapAt m (a + q * w) (encL (extQ P q)) := by
      rw [encAP_eq] at hA
      exact heapAt_range (d * d + d * d) (fun q => encL (extQ P q)) w
        (fun x hx => by simp [encL, extQ_length P w hw x hx]) a q hq hA
    have hr := readWord_eq hH
    rw [extQ_length P w hw q hq] at hr
    simp [argVals, LA, Atom.ev, px, e4, hr]
  · intro ys m _ hp
    obtain ⟨⟨q, _, rfl⟩, -⟩ := hp
    simp [argVals, LA, Atom.ev, px]
  · intro ys m _ hp
    obtain ⟨⟨q, _, rfl⟩, -⟩ := hp
    have hs : (e + f + V).size ≤ Bc := by omega
    simp [argVals, LA, Atom.ev, px, argsLmax, Atom.lmax]
    omega

include hw hBc in
theorem cellA_twin : IsTwin cellA 10
    (fun ys m => (∃ q : ℕ, q < d * d + d * d ∧ ys = LA e f V z d w a ++ [(q : ℤ)]) ∧ HeapAt m a (encAP P))
    (fun ys _ => encL (WiredGridRound.output e f V z (extQ P (px ys 9)))) (fun _ => 1 + (1 + (8 + V * 12)))
    (fun _ => Bc) := by
  have h11 : IsTwin (.bind .add (av 6) (av 10) (gridP.call 6 12 [av 0, av 1, av 2, av 3, av 11, av 5])) 11
      (fun ys m => (∃ q : ℕ, q < d * d + d * d ∧ ys = LA e f V z d w a ++ [(q : ℤ), (q : ℤ) * w]) ∧
        HeapAt m a (encAP P))
      (fun ys _ => encL (WiredGridRound.output e f V z (extQ P (px ys 9)))) (fun _ => 1 + (8 + V * 12))
      (fun _ => Bc) := by
    refine bind .add (av 6) (av 10) (by show 6 < 11; omega) (by show 10 < 11; omega)
      (callA_twin e f V z d w a P hw Bc hBc) ?_ ?_ (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _) ?_
    · intro ys m _ hp
      obtain ⟨⟨q, hq, rfl⟩, hA⟩ := hp
      exact ⟨⟨q, hq, by simp [LA, Atom.ev, Op.app]⟩, hA⟩
    · intro ys m _ hp
      obtain ⟨⟨q, hq, rfl⟩, hA⟩ := hp
      simp [LA, px]
    · intro Z ys m _ hp _ _ hM _ _
      obtain ⟨⟨q, hq, rfl⟩, hA⟩ := hp
      have := qw_le d w a P hw hA q hq
      have hh := hM.2.2.2
      simp only [LA, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      rw [show ((a : ℤ) + (q : ℤ) * w) = ((a + q * w : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      omega
  refine bind .mul (av 9) (av 5) (by show 9 < 10; omega) (by show 5 < 10; omega) h11 ?_ ?_
    (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _) ?_
  · intro ys m _ hp
    obtain ⟨⟨q, hq, rfl⟩, hA⟩ := hp
    exact ⟨⟨q, hq, by simp [LA, Atom.ev, Op.app]⟩, hA⟩
  · intro ys m _ hp
    obtain ⟨⟨q, hq, rfl⟩, hA⟩ := hp
    simp [LA, px]
  · intro Z ys m _ hp _ _ hM _ _
    obtain ⟨⟨q, hq, rfl⟩, hA⟩ := hp
    have := qw_le d w a P hw hA q hq
    have hh := hM.2.2.2
    simp only [LA, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    rw [show ((q : ℤ) * w) = ((q * w : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    omega

include hw hBc hv in
theorem aligned_core : IsTwin alignedP 7
    (fun xs m => xs = [(e : ℤ), (f : ℤ), (V : ℤ), (z : ℤ), (d : ℤ), (w : ℤ), (a : ℤ)] ∧ HeapAt m a (encAP P))
    (fun _ _ => encAP (aligned e f V z P)) (fun _ => 1 + (1 + (2 + (d * d + d * d) * (12 + V * 12))))
    (fun _ => Bc) := by
  have e8 : ((Atom.var 8).ev (LA e f V z d w a)).toNat = d * d + d * d := by
    simp only [LA, Atom.ev, List.getD_cons_succ, List.getD_cons_zero]
    rw [show ((d : ℤ) * d + d * d) = ((d * d + d * d : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hS : Stable (fun xs m => xs = LA e f V z d w a ∧ HeapAt m a (encAP P)) :=
    fun _ _ P' env hp => ⟨hp.1, heapAt_run hp.2 P' env⟩
  have h9 : IsTwin (.loop (av 8) cellA) 9 (fun xs m => xs = LA e f V z d w a ∧ HeapAt m a (encAP P))
      (fun _ _ => encAP (aligned e f V z P)) (fun _ => 2 + (d * d + d * d) * (12 + V * 12)) (fun _ => Bc) := by
    refine weaken (loopS (B := fun _ => Bc) (av 8) (by show 8 < 9; omega) rfl hS
      (cellA_twin e f V z d w a P hw Bc hBc) ?_ (fun _ _ _ _ _ _ => le_refl _)) (fun _ _ _ h => h) ?_ ?_
      (fun _ _ _ _ => le_refl _)
    · intro xs m i _ hp hi
      obtain ⟨rfl, hA⟩ := hp
      rw [e8] at hi
      exact ⟨⟨i, hi, rfl⟩, hA⟩
    · intro xs m _ hp
      obtain ⟨rfl, -⟩ := hp
      rw [e8, encAP_aligned]
      apply List.flatMap_congr
      intro q _
      simp [LA, px]
    · intro xs m _ hp
      obtain ⟨rfl, -⟩ := hp
      rw [e8, Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring_nf
      omega
  have h8 : IsTwin (.bind .add (av 7) (av 7) (.loop (av 8) cellA)) 8
      (fun xs m => xs = [(e : ℤ), (f : ℤ), (V : ℤ), (z : ℤ), (d : ℤ), (w : ℤ), (a : ℤ), (d : ℤ) * d] ∧
        HeapAt m a (encAP P))
      (fun _ _ => encAP (aligned e f V z P)) (fun _ => 1 + (2 + (d * d + d * d) * (12 + V * 12)))
      (fun _ => Bc) := by
    refine bind .add (av 7) (av 7) (by show 7 < 8; omega) (by show 7 < 8; omega) h9 ?_ (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _) ?_
    · intro xs m _ hp
      obtain ⟨rfl, hA⟩ := hp
      exact ⟨by simp [LA, Atom.ev, Op.app], hA⟩
    · intro Z xs m _ hp hB _ _ _ _
      obtain ⟨rfl, -⟩ := hp
      have := hv Z hB
      simp only [Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]
      rw [show ((d : ℤ) * d + d * d) = ((d * d + d * d : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      have : 2 * d * d = d * d + d * d := by ring
      omega
  refine bind .mul (av 4) (av 4) (by show 4 < 7; omega) (by show 4 < 7; omega) h8 ?_ (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _) ?_
  · intro xs m _ hp
    obtain ⟨rfl, hA⟩ := hp
    exact ⟨by simp [Atom.ev, Op.app], hA⟩
  · intro Z xs m _ hp hB _ _ _ _
    obtain ⟨rfl, -⟩ := hp
    have := hv Z hB
    simp only [Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]
    rw [show ((d : ℤ) * d) = ((d * d : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    have : 2 * d * d = d * d + d * d := by ring
    omega

end Twin

/-- **The aligned input array, explicit twin (`aligned_twin_explicit`)**: work
`4 + 2 d d (12 + 12 V)`, width bound `(2 d d + e + f + V).size + 3`. -/
theorem aligned_twin_explicit (e f V z d w : ℕ) (P : ArrayPins d) (a : ℕ) (hw : ∀ i j k, (P i j k).length = w) :
    IsTwin alignedP 7 (fun xs m => xs = [(e : ℤ), (f : ℤ), (V : ℤ), (z : ℤ), (d : ℤ), (w : ℤ), (a : ℤ)] ∧
        HeapAt m a (encAP P))
      (fun _ _ => encAP (aligned e f V z P)) (fun _ => 1 + (1 + (2 + (d * d + d * d) * (12 + V * 12))))
      (fun _ => (2 * d * d + e + f + V).size + 3) :=
  aligned_core e f V z d w a P hw _ (by have := Nat.size_le_size (by omega : e + f + V ≤ 2 * d * d + e + f + V); omega)
    (fun Z hZ => pow_bound _ 3 Z (le_refl _) hZ)

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
