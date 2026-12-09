import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW19Prog
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Rv

set_option autoImplicit false

/-!
* `sloopT`, `loopT`: loops of a body over fixed parameters (`sloopTwin`, `loopTwin`, copied:
 a body that reads back what the loop wrote, a body whose output depends only on the counter).
* `getD_app_lt`, `getD_app_at`: cells of an environment extended by a list.
* `rvAt_run`, `rvAt_work`, `rvAt_fits`: the operand sub-program writes `rvF`.
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW19

open IBC IBC.LP Elem SLC Refined Refined.LX
open TW9 (V isTwin_of natAbs_lt')




/-! ### Environments -/





theorem ite01_lt {Z : ℕ} (hZ : 1 ≤ Z) (p : Prop) [Decidable p] : (if p then (1 : ℤ) else 0).natAbs < 2 ^ Z := by
  have : 2 ≤ 2 ^ Z := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  split_ifs <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega



/-! ### The operand -/



section Rv

variable (b : Bool) {d io ic inn ib : ℕ} {env : List ℤ} (hd : env.length = d) (h1 : io < d) (h2 : ic < d)
  (h3 : inn < d) (h4 : ib < d) (m : Mem)
include hd h1 h2 h3 h4


set_option linter.unusedSimpArgs false in
omit h2 h4 in
theorem rvAt_work : (rvAt b d io ic inn ib).work env m ≤ 10 := by
  obtain ⟨o, eo⟩ : ∃ o, env.getD io 0 = o := ⟨_, rfl⟩
  obtain ⟨nn, en⟩ : ∃ nn, env.getD inn 0 = nn := ⟨_, rfl⟩
  by_cases ho : o < 0
  · cases b <;> simp only [rvAt, LProg.work, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_app_lt hd h1, getD_app_lt hd h3, getD_app_at0 hd, getD_app_at hd, List.getD_cons_zero, List.getD_cons_succ, ite_true, ite_false, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, eq_self_iff_true, Bool.false_eq_true, ↓reduceIte, eo, en, ho] <;> omega
  · by_cases hn : o < nn
    · cases b <;> simp only [rvAt, LProg.work, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_app_lt hd h1, getD_app_lt hd h3, getD_app_at0 hd, getD_app_at hd, List.getD_cons_zero, List.getD_cons_succ, ite_true, ite_false, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, eq_self_iff_true, Bool.false_eq_true, ↓reduceIte, eo, en, ho, hn] <;> omega
    · cases b <;> simp only [rvAt, LProg.work, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_app_lt hd h1, getD_app_lt hd h3, getD_app_at0 hd, getD_app_at hd, List.getD_cons_zero, List.getD_cons_succ, ite_true, ite_false, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, eq_self_iff_true, Bool.false_eq_true, ↓reduceIte, eo, en, ho, hn] <;> omega


end Rv

end TW19

end TwinLX

end LinearQuerySynthesis
