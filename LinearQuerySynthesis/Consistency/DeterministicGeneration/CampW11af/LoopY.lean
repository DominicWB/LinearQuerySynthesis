import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.C.REIte
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false

/-!
# The machine steps of the program nodes of the Boolean-block compiler

The shared loop, let, and branch step lemmas (`IBC.F1bW1l.TwoW.loopP_specV` in `W12c/ToolV.lean`,
`IBC.F1bW1l.TwoW.let_pre` in `W12c/C/RELet.lean`, and `IBC.F1bW1l.TwoW.ite_pre` in `W12c/C/REIte.lean`) for the compile state `CSY` with the cache: `preY` (the chunks of a
loop), `loopPY_spec` (the loop `Y.loopP` over a body meeting the chunk specification; the cost without a counted
let-compile), `letY_pre`, `iteY_pre`. Every step here writes registers only, so the cache representation
(`RelY.cache`, a predicate on the arrays) is kept (`RelY.keepR`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GY

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ} {CR : CRep}

/-! ## The chunks of a loop -/

/--  The concatenation of the first `u` chunks (`pre` for entries with blocks). -/
def preY (ch : ℕ → List YC.YE) (u : ℕ) : List YC.YE := ((List.range u).map ch).flatten


theorem preY_succ (ch : ℕ → List YC.YE) (u : ℕ) : preY ch (u + 1) = preY ch u ++ ch u := by
  simp [preY, List.range_succ]

theorem preY_prefix (ch : ℕ → List YC.YE) {u : ℕ} : ∀ M, u ≤ M → ∃ R, preY ch M = preY ch u ++ R
  | 0, h => ⟨[], by rw [show u = 0 by omega]; simp⟩
  | M + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | h'
    · obtain ⟨R, hR⟩ := preY_prefix ch (u := u) M (by omega)
      exact ⟨R ++ ch M, by rw [preY_succ, hR, List.append_assoc]⟩
    · exact ⟨[], by rw [h']; simp⟩

theorem fitY_pre {ch : ℕ → List YC.YE} {y : CSY} {u M : ℕ} (h : u ≤ M) (hf : FitY F (y.next F (preY ch M))) :
    FitY F (y.next F (preY ch u)) := by
  obtain ⟨R, hR⟩ := preY_prefix ch M h
  rw [hR, CSY.next_append] at hf
  obtain ⟨a, b, c⟩ := CSY.next_mono F (y.next F (preY ch u)) R
  exact FitY.mono hf a b c

theorem okY_chunk {ch : ℕ → List YC.YE} {y : CSY} {u M : ℕ} (h : u < M) (hok : YC.YLetsOK (preY ch M) y.t) :
    YC.YLetsOK (ch u) (y.next F (preY ch u)).t := by
  obtain ⟨R, hR⟩ := preY_prefix ch M (show u + 1 ≤ M by omega)
  rw [hR, preY_succ, List.append_assoc] at hok
  have := (yletsOK_append (yletsOK_append hok).2).1
  simpa using this

theorem bcY_chunk {W : ℕ} {ch : ℕ → List YC.YE} {u M : ℕ} (h : u < M) (hb : BcW W (preY ch M)) : BcW W (ch u) := by
  obtain ⟨R, hR⟩ := preY_prefix ch M (show u + 1 ≤ M by omega)
  rw [hR, preY_succ, List.append_assoc] at hb
  exact (bcW_append (bcW_append hb).2).1

/-- **The gates and instructions of the prefix are the sums over the chunks.** -/
theorem gsY_pre (ch : ℕ → List YC.YE) (y : CSY) : ∀ n,
    (y.gs F (preY ch n)).length = ∑ u ∈ Finset.range n, ((y.next F (preY ch u)).gs F (ch u)).length ∧
    (y.ins (preY ch n)).length = ∑ u ∈ Finset.range n, ((y.next F (preY ch u)).ins (ch u)).length
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨i1, i2⟩ := gsY_pre ch y n
    rw [preY_succ, CSY.gs_append, CSY.ins_append, Finset.sum_range_succ, Finset.sum_range_succ,
      List.length_append, List.length_append, i1, i2]
    exact ⟨rfl, rfl⟩

/-!  ## The let step and the branch test (the private `let_pre`, `ite_pre`, for `RelY`) -/


/-- The machine comparison of a template comparison on natural numbers. -/
theorem cmpY_app : type_of% @_root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.cmp_app :=
  @_root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.cmp_app


end GY

end D11G

end IBC

end LinearQuerySynthesis
