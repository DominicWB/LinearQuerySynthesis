import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19PassC
set_option autoImplicit false

/-!
`dispC_run`, `dispC_fits`: on an environment of `22` levels (the token fields at `13, 15, 17, 19`, the
count at `21`, `nIn` at `0`, the register table address at `8`), the dispatch writes `emC` with the
operands resolved through the table on the heap.
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW19

open IBC IBC.LP Elem SLC Refined Refined.LX
open TW9 (V)


theorem ev_V (env : List ℤ) (i : ℕ) : (V i).ev env = env.getD i 0 := rfl

theorem ev_I (env : List ℤ) (z : ℤ) : (I z).ev env = z := rfl

theorem rvC_fitsE (l : List ℤ) {E : List ℤ} (hd : E.length = 22) (d : ℕ) (hdl : 22 + l.length = d) (o : ℕ)
    (ho : o < 22) (m : Mem) (Z : ℕ)
    (hZ : 1 ≤ Z) (hB : m.buf.length + 1 < 2 ^ Z) (hH : m.heap.length < 2 ^ Z)
    (hoa : (E.getD o 0).natAbs < 2 ^ Z) (hc0 : 0 ≤ E.getD 21 0) (hc : (E.getD 21 0).natAbs < 2 ^ Z)
    (hb0 : 0 ≤ E.getD 8 0)
    (hr : 0 ≤ E.getD o 0 → E.getD 0 0 ≤ E.getD o 0 → E.getD 8 0 + (E.getD o 0 - E.getD 0 0) < (m.heap.length : ℤ)) :
    (rvC d o).Fits Z (E ++ l) m := by
  have hdl' : (E ++ l).length = d := by simp [hd]; omega
  refine rvC_fits d o hdl' (by omega) (by omega) m Z hZ hB hH ?_ ?_ ?_ ?_ ?_ <;>
    simp only [getD_app_lt hd ho, getD_app_lt hd (show 21 < 22 by norm_num),
      getD_app_lt hd (show 8 < 22 by norm_num), getD_app_lt hd (show 0 < 22 by norm_num)]
  · exact hoa
  · exact hc0
  · exact hc
  · exact hb0
  · exact hr

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
/-- **The dispatch writes the instruction of the token.** -/
theorem dispC_run (E : List ℤ) (hd : E.length = 22) (m : Mem) :
    dispC.run E m = ⟨m.buf ++ emC (Rlk (E.getD 0 0) m.heap (E.getD 8 0)) (E.getD 21 0)
      (E.getD 13 0, E.getD 15 0, E.getD 17 0, E.getD 19 0), m.heap⟩ := by
  obtain ⟨ty, e13⟩ : ∃ x, E.getD 13 0 = x := ⟨_, rfl⟩
  rw [e13]
  rcases (show ty = 1 ∨ ty = 2 ∨ ty = 3 ∨ ty = 4 ∨ ty = 5 ∨ ty = 7 ∨ ty = 8 ∨
      (ty ≠ 1 ∧ ty ≠ 2 ∧ ty ≠ 3 ∧ ty ≠ 4 ∧ ty ≠ 5 ∧ ty ≠ 7 ∧ ty ≠ 8) by omega)
    with h | h | h | h | h | h | h | ⟨h1, h2, h3, h4, h5, h7, h8⟩
  all_goals first
    | (subst h
       simp (disch := first | omega | simp only [List.length_append, hd, List.length_cons, List.length_nil])
         only [dispC, binC, LProg.run, ev_V, ev_I, Op.app, List.append_assoc, List.cons_append,
         List.nil_append, getD_app_lt hd, getD_app_ge hd, List.getD_cons_zero, List.getD_cons_succ, e13,
         rvC_run, List.length_append, hd, List.length_cons, List.length_nil, ↓reduceIte, ne_eq,
         one_ne_zero, not_false_eq_true, not_true_eq_false]
       simp [emC])
    | (simp (disch := omega) only [dispC, LProg.run, ev_V, ev_I, Op.app, List.append_assoc, List.cons_append,
         List.nil_append, getD_app_lt hd, getD_app_ge hd, List.getD_cons_zero, List.getD_cons_succ, e13,
         h1, h2, h3, h4, h5, h7, h8, ↓reduceIte, ne_eq, not_true_eq_false]
       simp [emC, h1, h2, h3, h4, h5, h7, h8])

attribute [local irreducible] rvC in
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
/-- **The dispatch fits**, when the token reads only the variables below `B`, all in the table. -/
theorem dispC_fits (E : List ℤ) (hd : E.length = 22) (m : Mem) (Z : ℕ) (hZ : 1 ≤ Z) {B : ℤ}
    (hB : m.buf.length + 4 < 2 ^ Z) (hH : m.heap.length < 2 ^ Z)
    (hty : TokOK B (E.getD 13 0, E.getD 15 0, E.getD 17 0, E.getD 19 0))
    (h15 : (E.getD 15 0).natAbs < 2 ^ Z) (h17 : (E.getD 17 0).natAbs < 2 ^ Z)
    (h19 : (E.getD 19 0).natAbs < 2 ^ Z)
    (hc0 : 0 ≤ E.getD 21 0) (hc : (E.getD 21 0).natAbs < 2 ^ Z) (hb0 : 0 ≤ E.getD 8 0)
    (hr : ∀ o, 0 ≤ o → E.getD 0 0 ≤ o → o < B → E.getD 8 0 + (o - E.getD 0 0) < (m.heap.length : ℤ)) :
    dispC.Fits Z E m := by
  obtain ⟨ty, e13⟩ : ∃ x, E.getD 13 0 = x := ⟨_, rfl⟩
  rw [e13] at hty
  have hBl : ∀ l : List ℤ, l.length ≤ 3 → (m.buf ++ l).length + 1 < 2 ^ Z := fun l hl => by
    rw [List.length_append]; omega
  simp only [TokOK] at hty
  rcases hty with h | ⟨h, ha, hb⟩ | ⟨h, ha⟩ | ⟨h, ha, hb, hc'⟩
  · subst h
    simp (disch := first | omega | simp only [List.length_append, hd, List.length_cons, List.length_nil])
      only [dispC, binC, LProg.Fits, LProg.run, ev_V, ev_I, Op.app, List.append_assoc, List.cons_append,
        List.nil_append, getD_app_lt hd, getD_app_ge hd, List.getD_cons_zero, List.getD_cons_succ, e13,
        rvC_run, List.length_append, hd, List.length_cons, List.length_nil, ↓reduceIte, ne_eq, one_ne_zero,
        not_false_eq_true, not_true_eq_false]
    repeat' apply And.intro
    all_goals first
      | exact natAbs01_lt hZ (by simp)
      | omega
  all_goals (rcases h with rfl | rfl | rfl)
  all_goals
    simp (disch := first | omega | simp only [List.length_append, hd, List.length_cons, List.length_nil])
      only [dispC, binC, LProg.Fits, LProg.run, ev_V, ev_I, Op.app, List.append_assoc, List.cons_append,
        List.nil_append, getD_app_lt hd, getD_app_ge hd, List.getD_cons_zero, List.getD_cons_succ, e13,
        rvC_run, List.length_append, hd, List.length_cons, List.length_nil, ↓reduceIte, ne_eq, one_ne_zero,
        not_false_eq_true, not_true_eq_false]
    repeat' apply And.intro
  all_goals first
    | exact natAbs01_lt hZ (by simp)
    | omega
    | trivial
    | exact rvC_fitsE _ hd _ (by simp) 15 (by norm_num) _ Z hZ (hBl _ (by simp)) hH h15 hc0 hc hb0
        (fun h0 h1 => hr _ h0 h1 ha)
    | exact rvC_fitsE _ hd _ (by simp) 17 (by norm_num) _ Z hZ (hBl _ (by simp)) hH h17 hc0 hc hb0
        (fun h0 h1 => hr _ h0 h1 hb)
    | exact rvC_fitsE _ hd _ (by simp) 19 (by norm_num) _ Z hZ (hBl _ (by simp)) hH h19 hc0 hc hb0
        (fun h0 h1 => hr _ h0 h1 hc')

end TW19

end TwinLX

end LinearQuerySynthesis
