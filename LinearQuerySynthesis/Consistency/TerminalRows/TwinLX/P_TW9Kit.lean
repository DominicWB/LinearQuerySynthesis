import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue2
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.Iface
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
set_option autoImplicit false

/-!
* `isTwin_of`: a twin from its run, work and fits facts (the bit bound of the result from `memB_run`).
* `getD_flatMap_w`, `length_flatMap_w`: lists of constant-width blocks.
* `HeapAt.read`, `HeapAt.mono'`: cells of a list on the heap; the heap only grows.
* `toNat` of a sum of casts.
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW9

open IBC IBC.LP Elem SLC

/-- **A twin from its facts**: the bit bound of the final memory from `memB_run`. -/
theorem isTwin_of {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (hws : T.WS k)
    (hrun : ∀ xs m, xs.length = k → pre xs m → (T.run xs m).buf = m.buf ++ out xs m)
    (hwork : ∀ xs m, xs.length = k → pre xs m → T.work xs m ≤ W xs)
    (hfits : ∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m →
      m.buf.length + W xs < 2 ^ Z → m.heap.length + W xs < 2 ^ Z → T.Fits Z xs m)
    (hlit : ∀ xs, T.lmax ≤ B xs) : IsTwin T k pre out W B := by
  exact _root_.LinearQuerySynthesis.IBC.LP.TW5.ofFits hws hrun hwork hfits hlit

export _root_.LinearQuerySynthesis.TwinRC (getD_flatMap_w)

export _root_.LinearQuerySynthesis.TwinRC (length_flatMap_w)

/-- **A cell of a list on the heap.** -/
theorem HeapAt.read : type_of% @_root_.LinearQuerySynthesis.TwinRC.HeapAt.read :=
  @_root_.LinearQuerySynthesis.TwinRC.HeapAt.read

/-- **Heap facts survive heap growth.** -/
theorem HeapAt.mono' : type_of% @_root_.LinearQuerySynthesis.TwinRC.HeapAt.mono :=
  @_root_.LinearQuerySynthesis.TwinRC.HeapAt.mono

theorem HeapAt.run' : type_of% @_root_.LinearQuerySynthesis.IBC.LP.TW5.heapAt_run :=
  @_root_.LinearQuerySynthesis.IBC.LP.TW5.heapAt_run

theorem getD_encL (l : List ℕ) {i : ℕ} (hi : i < l.length) : (encL l).getD i 0 = ((l.getD i 0 : ℕ) : ℤ) := by
  simp [encL, List.getD_eq_getElem?_getD, hi]

theorem length_encL (l : List ℕ) : (encL l).length = l.length := by simp [encL]


end TW9

end TwinLX

end LinearQuerySynthesis
