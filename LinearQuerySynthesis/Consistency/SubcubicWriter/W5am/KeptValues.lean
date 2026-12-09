import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.PubVal

namespace LinearQuerySynthesis.RandomSubcubic.KeptTwin
open SLC IBC IBC.LP TwinRC RecordTerminalRead
theorem clog_eq_size (x : ℕ) : Nat.clog 2 (x + 1) = x.size := by
  apply le_antisymm (Nat.clog_le_of_le_pow (Nat.lt_size_self x))
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h1 : 2 ^ (x.size - 1) ≤ x := by
      have := (Nat.lt_size (m := x.size - 1) (n := x)).mp (by
        have := Nat.size_pos.mpr hx; omega)
      exact this
    have h2 : x.size - 1 < Nat.clog 2 (x + 1) :=
      (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num)).2 (by omega)
    have h3 : 0 < x.size := Nat.size_pos.mpr hx
    show x.size ≤ Nat.clog 2 (x + 1)
    omega

abbrev iw (a : ℕ) : ℕ := (a + 2) * 40 + 2

def lG (d a Q : ℕ) : ℕ := (RecordTerminalIndex.gates d a Q).length

theorem P_len (d a : ℕ) (w : ℕ → List ℕ) : (Idx.P d a w).length = (d + 3) * iw a := by
  show (List.ofFn _).length = _
  rw [List.length_ofFn]; rfl

abbrev wa (a : ℕ) : ℕ := (5 * a + 3) * 200 + 4

theorem idword_len (d a Q base j : ℕ) (hh : Idx.h d ≤ iw a) :
    (Idx.idword d a Q base j).length = Idx.h d := by
  simp only [Idx.idword, Idx.refs, List.length_take, List.length_map, RecordTerminalIndex.regs]
  rw [RowTwin.FRR.wout_length]; exact Nat.min_eq_left hh

end LinearQuerySynthesis.RandomSubcubic.KeptTwin
