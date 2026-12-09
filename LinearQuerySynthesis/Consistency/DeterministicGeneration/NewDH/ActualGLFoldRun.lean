import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11b.GadRun

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open SLC Refined

def foldPrefix {α β : Type} (f : α→β→YC.Bld α) (v : α) (l : List β) (k i : ℕ) :
    List Gt × α := ((l.take i).foldlM f v).run k

theorem foldPrefix_zero {α β : Type} (f : α→β→YC.Bld α) (v : α) (l : List β) (k : ℕ) :
    foldPrefix f v l k 0 = ([],v) := by simp [foldPrefix,YC.run_pure]

theorem foldPrefix_end {α β : Type} (f : α→β→YC.Bld α) (v : α) (l : List β) (k : ℕ) :
    foldPrefix f v l k l.length = (l.foldlM f v).run k := by simp [foldPrefix]

theorem foldPrefix_succ {α β : Type} (f : α→β→YC.Bld α) (v : α) (l : List β) (k i : ℕ) (hi : i<l.length) :
    let prev := foldPrefix f v l k i
    let next := (f prev.2 l[i]).run (k+prev.1.length)
    foldPrefix f v l k (i+1) = (prev.1++next.1,next.2) := by
  simp only [foldPrefix]
  rw [←List.take_concat_get' l i hi,List.foldlM_append,YC.run_bind]
  simp

theorem foldPrefix_le {α β : Type} (f : α→β→YC.Bld α) (v : α) (l : List β) (k i : ℕ) :
    (foldPrefix f v l k i).1.length ≤ ((l.foldlM f v).run k).1.length := by
  conv => rhs; rw [←List.take_append_drop i l]
  rw [List.foldlM_append,YC.run_bind]
  change _ ≤ List.length ((_ : List Gt) ++ _)
  rw [List.length_append]
  exact Nat.le_add_right _ _

end LinearQuerySynthesis.IBC.D11G.GLM
