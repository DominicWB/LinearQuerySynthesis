import LinearQuerySynthesis.Consistency.Candidates.W3i.TwinDefs
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinDefs
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W5q.AngGen

set_option autoImplicit false

/-!
* `withLast`, `iterP` (iteration with the state in the last heap cell), `iterP_spec`, `iterP_fits`,
 `iterP_tab`, `loopOut_spec`, `loopOut_fits`;
* `powTabP` (the powers `2^0, …, 2^K` on the heap), `PowTab`;
* `sqrtP` (`Nat.sqrt` bit by bit), `itS_sqrt`, `sqrt_spec`, `sqrt_fits`;
* `withLast_*_d`, `stage`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5q

open Exec Gen










section WithLast

variable {env : List ℤ} {body : LProg} {m : Mem} {h : List ℤ} {x : ℤ}




end WithLast

/-! ### Iteration with the state in the last heap cell -/







section Iter

variable {env : List ℤ} {body : LProg} {K : ℕ} {G : ℕ → ℤ → ℤ} {I : ℕ → ℤ → Prop}
  {Q : List ℤ → Prop} {Wb : ℕ}












end Iter


section LoopOut

variable {env : List ℤ} {body : LProg} {K : ℕ} {Q : List ℤ → Prop} {F : ℕ → List ℤ} {Wo : ℕ}





end LoopOut

/-! ### The square root, bit by bit -/





theorem sqI_pos {N : ℤ} {B i : ℕ} {r : ℤ} (h : sqI N B i r) : 0 ≤ r := h.1




/-! ### Helpers -/








theorem len_lt {Z : ℕ} {l : List ℤ} (h : l.length < 2 ^ Z) : (l.length : ℤ) < 2 ^ Z := by exact_mod_cast h









section PowTab

variable {env : List ℤ} {aK : Atom} {K : ℕ}









end PowTab




section Sqrt

variable {env : List ℤ} {aN aB aT : Atom} {N B a T : ℕ}








end Sqrt

/-! ### Gadgets at a given depth -/

section Depth

variable {env : List ℤ} {d : ℕ}

theorem withLast_run_d {body : LProg} {m : Mem} {h : List ℤ} {x : ℤ} (hd : env.length = d) (hm : m.heap = h ++ [x]) :
    (withLast d body).run env m = body.run (env ++ [(h.length : ℤ) + 1, (h.length : ℤ), x]) m := by
  subst hd; exact withLast_run hm

theorem withLast_work_d {body : LProg} {m : Mem} {h : List ℤ} {x : ℤ} (hd : env.length = d) (hm : m.heap = h ++ [x]) :
    (withLast d body).work env m = 4 + body.work (env ++ [(h.length : ℤ) + 1, (h.length : ℤ), x]) m := by
  subst hd; exact withLast_work hm

theorem withLast_fits_d {Z : ℕ} {body : LProg} {m : Mem} {h : List ℤ} {x : ℤ} (hd : env.length = d)
    (hm : m.heap = h ++ [x]) (hZ : h.length < 2 ^ Z)
    (hb : body.Fits Z (env ++ [(h.length : ℤ) + 1, (h.length : ℤ), x]) m) : (withLast d body).Fits Z env m := by
  subst hd; exact withLast_fits hm hZ hb

end Depth

/-- **A stage**: a gadget `P` that keeps the output and ends the heap in `v`, followed by `withLast`. -/
theorem stage {E : List ℤ} {d : ℕ} (hd : E.length = d) {P body : LProg} {m : Mem} {Q : List ℤ → Prop}
    (hQ : HMono Q) (hq : Q m.heap) {v : ℤ} {W : ℕ} (h1 : (P.run E m).buf = m.buf)
    (h2 : ∃ h', (P.run E m).heap = h' ++ [v]) (h3 : P.work E m ≤ W) :
    ∃ (m' : Mem) (l : ℕ), m'.buf = m.buf ∧ Q m'.heap ∧ m'.heap.length = l + 1 ∧ l + 1 ≤ m.heap.length + W ∧
      (LProg.seq P (withLast d body)).run E m = body.run (E ++ [(l : ℤ) + 1, (l : ℤ), v]) m' ∧
      (LProg.seq P (withLast d body)).work E m ≤ W + 4 + body.work (E ++ [(l : ℤ) + 1, (l : ℤ), v]) m' ∧
      ∀ Z, P.Fits Z E m → m.heap.length + W < 2 ^ Z → body.Fits Z (E ++ [(l : ℤ) + 1, (l : ℤ), v]) m' →
        (LProg.seq P (withLast d body)).Fits Z E m := by
  obtain ⟨h', hh⟩ := h2
  have hl := run_hlen_work P E m
  rw [hh] at hl
  simp only [List.length_append, List.length_singleton] at hl
  refine ⟨P.run E m, h'.length, h1, ?_, by rw [hh]; simp, by omega, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := run_hprefix P E m
    rw [ht]; exact hQ _ _ hq
  · show (withLast d body).run E (P.run E m) = _
    exact withLast_run_d hd hh
  · show P.work E m + (withLast d body).work E (P.run E m) ≤ _
    rw [withLast_work_d hd hh]
    omega
  · intro Z hf hZ hb
    exact ⟨hf, withLast_fits_d hd hh (by omega) hb⟩

end W5q

end LP

end IBC

end LinearQuerySynthesis
