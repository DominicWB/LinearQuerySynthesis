import LinearQuerySynthesis.Consistency.UniformQGen.W3i.LPMem
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.QOutDefs
import LinearQuerySynthesis.Consistency.Candidates.W3i.TwinDefs
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinDefs

set_option autoImplicit false

/-!
* `LProg.subst σ`: every variable `i` replaced by the atom `σ i`. `LProg.call P k d args`: `P`, written
  over `k` parameters (levels `0, …, k - 1`), placed at depth `d` of a caller with the parameters
  `args` (its own level `k + j` becomes the caller's level `d + j`). `run_call`, `work_call`,
  `fits_call`: the call runs, works and fits as `P` on the values of `args`.
* `IsTwin T k pre out W B`: started with `k` parameters `xs` and a memory `m` with `pre xs m`, `T` appends
  `out xs m` to the output, works at most `W xs`, and fits at every width `Z ≥ B xs` at which the
  parameters and the memory fit with room for `W xs` more entries.
* `HeapAt m a l`: the list `l` sits in the heap at address `a` (inputs of a twin).
* `encG`, `encC`, `encN`: the fixed-width encodings of gates, circuits and entries.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen

/-! ### Substitution and calls -/



section Subst

variable {σ : ℕ → Atom} {env vals : List ℤ}






end Subst






section Call

variable {k d : ℕ} {args : List Atom} {env : List ℤ}




end Call



theorem depth_subst (σ : ℕ → Atom) : ∀ P : LProg, (P.subst σ).depth = P.depth
  | .skip => rfl
  | .seq p q => by simp only [LProg.subst, LProg.depth, depth_subst σ p, depth_subst σ q]
  | .out _ => rfl
  | .push _ => rfl
  | .bind _ _ _ body => by simp only [LProg.subst, LProg.depth, depth_subst σ body]
  | .loop _ body => by simp only [LProg.subst, LProg.depth, depth_subst σ body]
  | .ite _ p q => by simp only [LProg.subst, LProg.depth, depth_subst σ p, depth_subst σ q]
  | .hget _ body => by simp only [LProg.subst, LProg.depth, depth_subst σ body]
  | .count p body => by simp only [LProg.subst, LProg.depth, depth_subst σ p, depth_subst σ body]
  | .hlen body => by simp only [LProg.subst, LProg.depth, depth_subst σ body]
  | .blen body => by simp only [LProg.subst, LProg.depth, depth_subst σ body]
  | .bget _ body => by simp only [LProg.subst, LProg.depth, depth_subst σ body]





/-! ### Encodings -/

open Refined.RS.GenA2 Elem



/-- **An entry at width `K + 3`**: a gate `encG e` padded with `K` zeros; a lookup of tag `t` into
`tgt` as `[4, tg t, |tgt|]` followed by `tgt` padded with zeros to `K` numbers. -/
def encN {T : Type} (tg : T → ℤ) (K : ℕ) : NOp T → List ℤ
  | .g e => encG e ++ List.replicate K 0
  | .look t tgt => [4, tg t, (tgt.length : ℤ)] ++ tgt.map (fun x : ℕ => (x : ℤ)) ++
      List.replicate (K - tgt.length) 0

/-- **A list of entries** at width `K + 3`. -/
def encNL {T : Type} (tg : T → ℤ) (K : ℕ) (l : List (NOp T)) : List ℤ := l.flatMap (encN tg K)



/-- **A coefficient table** `[a₀, b₀, a₁, b₁, …]`. -/
def encAB {E : ℕ} (ab : Fin E → ℤ × ℤ) : List ℤ := (List.finRange E).flatMap fun j => [(ab j).1, (ab j).2]

/-- **The coefficients of the terminal** (`cfE`): `[a, b]`, then the Givens pairs. -/
def encCF (cf : (ℤ × ℤ) × List (ℤ × ℤ)) : List ℤ := [cf.1.1, cf.1.2] ++ cf.2.flatMap fun q => [q.1, q.2]

end LP

end IBC

end LinearQuerySynthesis

