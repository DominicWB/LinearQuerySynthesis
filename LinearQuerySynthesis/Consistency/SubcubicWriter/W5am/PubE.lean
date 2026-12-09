import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.KeptValues
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.PubD

set_option autoImplicit false

/-!
# The published record reader

`pubBodyP` / `pubBodyArgs` / `PubHeap` / `hm_pubHeap`: assembly program, parameter list, and heap
predicate for `RecordTerminalRead.published d a Q B K₁ K₂ base z o q₁ q₂ w p` from the flat index pins
`Idx.P d a w`, job pins (`flat (wa a) 3 (p k)`, `k ≤ d`), and powers-of-two table.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KeptTwin

open IBC IBC.LP SLC TwinRC TW5 ConnTwin RecordTerminalRead WExp

/-- Weaker constant bounds, the targets given first. -/
theorem wk {k : ℕ} {T : LProg} {pre : List ℤ → Mem → Prop} {v : List ℤ} {w b : ℕ} (w' b' : ℕ)
    (h : IsTwin T k pre (fun _ _ => v) (fun _ => w) (fun _ => b)) (hw : w ≤ w') (hb : b ≤ b') :
    IsTwin T k pre (fun _ _ => v) (fun _ => w') (fun _ => b') :=
  weakC h (fun _ _ _ hp => hp) rfl hw hb

theorem pow_h_le (d : ℕ) (hd : 1 ≤ d) : 2 ^ Idx.h d ≤ 2 * (d + 1) := by
  have e : Idx.h d = d.size := clog_eq_size d
  rw [e]
  have h1 : 2 ^ (d.size - 1) ≤ d := by
    have := (Nat.lt_size (m := d.size - 1) (n := d)).mp (by have := Nat.size_pos.mpr (show 0 < d by omega); omega)
    exact this
  have h2 : 0 < d.size := Nat.size_pos.mpr (by omega)
  calc 2 ^ d.size = 2 * 2 ^ (d.size - 1) := by rw [← pow_succ']; congr 1; omega
    _ ≤ 2 * (d + 1) := by omega

theorem h_pos (d : ℕ) (hd : 1 ≤ d) : 1 ≤ Idx.h d := by
  rw [show Idx.h d = d.size from clog_eq_size d]; exact Nat.size_pos.mpr (by omega)

/-- The bounds of the parts against `Y = (d + 1) (wa a + w + 1)^3`. -/
theorem Y_bounds (d a w h : ℕ) (hd : 1 ≤ d) (hh : h ≤ iw a) (hp : 2 ^ h ≤ 2 * (d + 1)) :
    let Y := (d + 1) * (wa a + w + 1) ^ 3
    (d + 1) * (iw a + 1) ^ 2 ≤ Y ∧ (d + 1) * (iw a + 1) ^ 3 ≤ Y ∧ (d + 1) * (wa a + 1) ^ 2 ≤ Y ∧
      (wa a + 1) ^ 3 ≤ Y ∧ (d + 1) * (wa a + 1) ^ 3 ≤ Y ∧ (2 ^ h + 1) * (w + h + 1) ≤ 3 * Y ∧
      h + 1 ≤ Y ∧ w + 1 ≤ Y ∧ (d + 3) * iw a ≤ 3 * Y ∧ w * 2 ^ h ≤ 2 * Y ∧ 1 ≤ Y := by
  intro Y
  have hIW : iw a ≤ wa a := by simp only [iw, wa]; omega
  have hb : 1 ≤ wa a + w + 1 := by omega
  have c3 : wa a + w + 1 ≤ (wa a + w + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have c2 : (wa a + w + 1) ^ 2 ≤ (wa a + w + 1) ^ 3 := Nat.pow_le_pow_right hb (by omega)
  have i2 : (iw a + 1) ^ 2 ≤ (wa a + w + 1) ^ 3 := le_trans (Nat.pow_le_pow_left (by omega) 2) c2
  have i3 : (iw a + 1) ^ 3 ≤ (wa a + w + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have w2 : (wa a + 1) ^ 2 ≤ (wa a + w + 1) ^ 3 := le_trans (Nat.pow_le_pow_left (by omega) 2) c2
  have w3 : (wa a + 1) ^ 3 ≤ (wa a + w + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hY0 : (wa a + w + 1) ^ 3 ≤ Y := Nat.le_mul_of_pos_left _ (by omega)
  have hYd : d + 1 ≤ Y := Nat.le_mul_of_pos_right _ (by positivity)
  have hwh : w + h + 1 ≤ (wa a + w + 1) ^ 3 := le_trans (by omega) c3
  refine ⟨Nat.mul_le_mul_left _ i2, Nat.mul_le_mul_left _ i3, Nat.mul_le_mul_left _ w2, le_trans w3 hY0,
    Nat.mul_le_mul_left _ w3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (2 ^ h + 1) * (w + h + 1) ≤ (3 * (d + 1)) * (wa a + w + 1) ^ 3 := Nat.mul_le_mul (by omega) hwh
      _ = 3 * Y := by ring
  · exact le_trans (by omega) (le_trans c3 hY0)
  · exact le_trans (by omega) (le_trans c3 hY0)
  · calc (d + 3) * iw a ≤ (3 * (d + 1)) * (wa a + w + 1) ^ 3 := Nat.mul_le_mul (by omega) (le_trans (by omega) c3)
      _ = 3 * Y := by ring
  · calc w * 2 ^ h ≤ (wa a + w + 1) ^ 3 * (2 * (d + 1)) := Nat.mul_le_mul (le_trans (by omega) c3) hp
      _ = 2 * Y := by ring
  · exact le_trans (by omega) hYd

theorem fb_eq (z w : ℕ) : (List.range w).map (fun i => z + 0 * i) = List.replicate w z := by
  apply List.ext_getElem <;> simp

/-- The body of the reader (27 parameters, see `pubBodyArgs`): the six parts in order. -/
def pubBodyP (T1 T3 T4 TS : LProg) : LProg :=
  .seq (T1.call 5 27 [av 0, av 1, av 2, av 6, av 11]) <|
  .seq (outs [al 2, av 9, av 18]) <|
  .seq (T3.call 8 27 [av 0, av 1, av 2, av 3, av 15, av 16, av 21, av 12]) <|
  .seq (T4.call 16 27 [al 1, av 0, av 1, av 2, av 3, av 4, av 5, av 21, av 7, av 8, av 22, av 19, av 14, av 13,
    av 15, av 16]) <|
  .seq (T4.call 16 27 [al 0, av 0, av 1, av 2, av 3, av 4, av 5, av 21, av 7, av 8, av 23, av 20, av 14, av 13,
    av 15, av 16]) <|
  TS.call 5 27 [av 24, av 17, av 26, av 25, al 2]

/-- The parameters of the body. -/
def pubBodyArgs (d a Q B K₁ K₂ base z o q₁ q₂ aP aJ aPow : ℕ) (w : ℕ → List ℕ) (p : ℕ → ℕ → List ℕ)
    (aI0 aI2 aC aF : ℕ) : List ℤ :=
  [(d : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), (K₁ : ℤ), (K₂ : ℤ), (base : ℤ), (z : ℤ), (o : ℤ), (q₁ : ℤ), (q₂ : ℤ),
    (aP : ℤ), (aJ : ℤ), (aPow : ℤ), ((Idx.h d : ℕ) : ℤ), ((2 ^ a : ℕ) : ℤ), ((2 ^ (5 * a) : ℕ) : ℤ),
    ((K₁ + K₂ : ℕ) : ℤ), ((Idx.enable d a Q base : ℕ) : ℤ), (aI0 : ℤ), (aI2 : ℤ), ((bL d a Q base w : ℕ) : ℤ),
    ((bM d a Q B base w p : ℕ) : ℤ),
    ((bM d a Q B base w p + (tL d a Q B K₁ K₂ base z o w p).code.length : ℕ) : ℤ),
    ((bS d a Q B K₁ K₂ base z o w p : ℕ) : ℤ), (aC : ℤ), (aF : ℤ)]

/-- The heap of the body. -/
def PubHeap (d a Q B K₁ K₂ base z o q₂ aP aJ aPow nPow : ℕ) (w : ℕ → List ℕ) (p : ℕ → ℕ → List ℕ)
    (aI0 aI2 aC aF : ℕ) (m : Mem) : Prop :=
  HeapAt m aP (encL (Idx.P d a w)) ∧
    HeapAt m aJ (TermTwin.encWords (d + 1) (fun k => RecordTerminalBatch.flat (wa a) 3 (p k))) ∧
    HeapAt m aPow (encL ((List.range nPow).map (2 ^ ·))) ∧
    HeapAt m aI0 (encL (Idx.idword d a Q base 0)) ∧ HeapAt m aI2 (encL (Idx.idword d a Q base 2)) ∧
    HeapAt m aC ([(⟨nP d a Q base w, (tL d a Q B K₁ K₂ base z o w p).out⟩ : SelectArray.Candidate),
      ⟨q₂, (tR d a Q B K₁ K₂ base z o w p).out⟩].flatMap GateTwin.encCand) ∧
    HeapAt m aF (encL (List.replicate (K₁ + K₂) z))

theorem hm_pubHeap (d a Q B K₁ K₂ base z o q₂ aP aJ aPow nPow : ℕ) (w : ℕ → List ℕ) (p : ℕ → ℕ → List ℕ)
    (aI0 aI2 aC aF : ℕ) : HM (PubHeap d a Q B K₁ K₂ base z o q₂ aP aJ aPow nPow w p aI0 aI2 aC aF) :=
  fun _ _ ht h => ⟨heapAt_mono ht h.1, heapAt_mono ht h.2.1, heapAt_mono ht h.2.2.1, heapAt_mono ht h.2.2.2.1,
    heapAt_mono ht h.2.2.2.2.1, heapAt_mono ht h.2.2.2.2.2.1, heapAt_mono ht h.2.2.2.2.2.2⟩




end KeptTwin

end RandomSubcubic

end LinearQuerySynthesis

