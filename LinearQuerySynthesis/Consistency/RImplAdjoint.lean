import LinearQuerySynthesis

/-!
# Appendix H.4 circuits: the reverse of every implemented word circuit is implemented

* `Refined.RImp.RImpl.isUnitary`, `RImpl.adj'`: `RImpl.adj` without its hypothesis `c.IsUnitary`, which
  `RImpl E Ed e c` implies. States no manuscript item; it makes the sentence of
  `docs/FORMALISATION.md` on reversed circuits a theorem as written.
-/

open scoped Matrix

namespace LinearQuerySynthesis

namespace Refined

namespace RImp

open Matrix SLC Elem GradG GridQ

variable {X : Type*} [Fintype X] [DecidableEq X] {E : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
  {T : Type*} {K : ℕ}

/-- **An implemented word circuit has unitary gates**: `g · rJ = rJ · M` with `g` unitary and
`rJ` an isometry forces `Mᴴ M = 1`. -/
theorem RImpl.isUnitary {Ed : Enc Y X} {e : List (EOp T K (Xg X E))} {c : WCirc T K Y}
    (h : RImpl E Ed e c) : c.IsUnitary := by
  induction h with
  | @gate g M h =>
    show M ∈ unitaryGroup Y ℂ
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have hg : (g.eval)ᴴ * g.eval = 1 := by
      rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.1 (ECirc.eval_mem_unitaryGroup g)
    have hJ : (rJ E Ed)ᴴ * rJ E Ed = 1 := rJ_isometry Ed
    calc Mᴴ * M = Mᴴ * ((rJ E Ed)ᴴ * rJ E Ed) * M := by rw [hJ, Matrix.mul_one]
      _ = (rJ E Ed * M)ᴴ * (rJ E Ed * M) := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (g.eval * rJ E Ed)ᴴ * (g.eval * rJ E Ed) := by rw [h]
      _ = (rJ E Ed)ᴴ * ((g.eval)ᴴ * g.eval) * rJ E Ed := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hg, Matrix.mul_one, hJ]
  | look _ => trivial
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

/-- **The reversed operations implement the reversed circuit**, with no further hypothesis. -/
theorem RImpl.adj' {Ed : Enc Y X} {e : List (EOp T K (Xg X E))} {c : WCirc T K Y}
    (h : RImpl E Ed e c) : RImpl E Ed (EOps.adj e) c.adj :=
  h.adj h.isUnitary

end RImp

end Refined

end LinearQuerySynthesis
