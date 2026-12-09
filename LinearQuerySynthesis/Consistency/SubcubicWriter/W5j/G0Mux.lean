import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Reloc
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Mux

set_option autoImplicit false

/-! Supporting definitions and lemmas (`muxB`, `muxP`, `muxW_twin`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GateTwin

open IBC IBC.LP SLC TwinRC








/-! ## Multiplexers -/


/-- One bit (`j` at level 5) over `[k, c, ax, ay, |xs|]`. -/
def muxB : LProg :=
  .bind .add (.var 2) (.var 5) <| .hget (.var 6) <| .bind .add (.var 3) (.var 5) <| .hget (.var 8) <|
  .bind .mul (.lit 3) (.var 5) <| .bind .add (.var 0) (.var 10) <| .bind .add (.var 11) (.lit 1) <|
  TW5.outs [.lit 3, .var 7, .var 9, .lit 2, .var 1, .var 11, .lit 3, .var 9, .var 12]

def muxP : LProg := .loop (.var 4) muxB

theorem muxW_twin : ∃ (T : LProg) (C : ℕ), ∀ (k c : ℕ) (xs ys : List ℕ) (ax ay : ℕ),
    xs.length = ys.length →
    IsTwin T 5 (fun xs' m => xs' = [(k : ℤ), (c : ℤ), (ax : ℤ), (ay : ℤ), (xs.length : ℤ)] ∧
        HeapAt m ax (encL xs) ∧ HeapAt m ay (encL ys))
      (fun _ _ => encGtL (muxW k c xs ys))
      (fun _ => C * (xs.length + 1)) (fun _ => (k + 3 * xs.length).size + C) := by
  refine ⟨muxP, 32, fun k c xs ys ax ay hxy => ?_⟩
  let f : ℕ → List ℤ := fun j => encGtL (muxW (k + 3 * j) c [xs.getD j 0] [ys.getD j 0])
  have hb : IsTwin muxB 6 (fun ys' m => ∃ (xs' : List ℤ) (j : ℕ), ys' = xs' ++ [(j : ℤ)] ∧ xs'.length = 5 ∧
      j < xs.length ∧ (xs' = [(k : ℤ), (c : ℤ), (ax : ℤ), (ay : ℤ), (xs.length : ℤ)] ∧
        HeapAt m ax (encL xs) ∧ HeapAt m ay (encL ys)))
      (fun ys' _ => f (ys'.getD 5 0).toNat) (fun _ => 27) (fun _ => (k + 3 * xs.length).size + 32) := by
    refine TW5.ofFits (by simp [muxB, TW5.outs, LProg.WS, Atom.WS]) ?_ ?_ ?_
      (fun _ => by simp [muxB, TW5.outs, LProg.lmax, Atom.lmax])
    all_goals
      first
      | (rintro ys' m - ⟨xs', j, rfl, -, hj, rfl, hX, hY⟩)
      | (rintro Z ys' m - ⟨xs', j, rfl, -, hj, rfl, hX, hY⟩ hB - hM h1 -)
    all_goals
      have hx := TW5.heapAt_encL hX hj
      have hxl := TW5.heapAt_encL_lt hX hj
      have hy := TW5.heapAt_encL hY (by omega : j < ys.length)
      have hyl := TW5.heapAt_encL_lt hY (by omega : j < ys.length)
    · simp only [List.getD_eq_getElem?_getD] at hx hy
      simp [muxB, LProg.run, Atom.ev, Op.app, TW5.outs_run, hx, hy, f, muxW, encGtL, encGt]
    · simp [muxB, LProg.work, Atom.ev, Op.app, TW5.outs_work]
    · have hc := lt_of_size_le hB
      simp only [muxB, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, TW5.toNat_cast_add]
      refine ⟨by have := hM.2.2.2; omega, hxl, by have := hM.2.2.2; omega, hyl, by omega, by omega, by omega,
        TW5.outs_fits _ _ _ (by simp; omega)⟩
  have hl := loopF (stable_heap2 _ ax ay _ _) xs.length (.var 4) (by simp [Atom.WS]) rfl
    (by rintro xs' m - ⟨rfl, -⟩; simp [Atom.ev]) f 27 _ hb
  refine TW5.weaken hl (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => by omega)
    (fun _ _ _ _ => le_refl _)
  rw [muxW_flat k c xs ys hxy, encGtL_flatMap]







end GateTwin

end RandomSubcubic

end LinearQuerySynthesis
