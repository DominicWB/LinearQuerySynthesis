import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11b.GadRun
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open SLC Refined Refined.YGen

theorem mapRun_append {α : Type} (b : ℕ→YC.Bld α) (xs ys : List ℕ) (k : ℕ) :
    let l := (xs.mapM b).run k
    let r := (ys.mapM b).run (k+l.1.length)
    ((xs++ys).mapM b).run k = (l.1++r.1,l.2++r.2) := by
  simp [List.mapM_append]

theorem iterOps_append {α : Type} (b : ℕ→YC.Bld α) (o : ℕ→ℕ→ℕ) (xs ys : List ℕ) (k : ℕ) :
    glIterOps b o (xs++ys) k = glIterOps b o xs k + glIterOps b o ys (k+((xs.mapM b).run k).1.length) := by
  induction xs generalizing k with
  | nil => simp [glIterOps]
  | cons a as ih =>
    simp only [List.cons_append,glIterOps,YC.run_mapM_cons,List.length_append,ih,Nat.add_assoc]

theorem iterOk_append {α : Type} (b : ℕ→YC.Bld α) (o : ℕ→ℕ→Prop) (xs ys : List ℕ) (k : ℕ) :
    glIterOk b o (xs++ys) k ↔ glIterOk b o xs k ∧ glIterOk b o ys (k+((xs.mapM b).run k).1.length) := by
  induction xs generalizing k with
  | nil => simp [glIterOk]
  | cons a as ih =>
    simp only [List.cons_append,glIterOk,YC.run_mapM_cons,List.length_append,ih,Nat.add_assoc,and_assoc]

def mapPrefix {α : Type} (b : ℕ→YC.Bld α) (k u : ℕ) := ((List.range u).mapM b).run k

theorem mapPrefix_zero {α : Type} (b : ℕ→YC.Bld α) (k : ℕ) : mapPrefix b k 0=([],[]) := by simp [mapPrefix]

theorem mapPrefix_succ {α : Type} (b : ℕ→YC.Bld α) (k u : ℕ) :
    let a := mapPrefix b k u
    let cell := (b u).run (k+a.1.length)
    mapPrefix b k (u+1) = (a.1++cell.1, a.2++[cell.2]) := by
  simp only [mapPrefix,List.range_succ,mapRun_append,YC.run_mapM_cons,List.mapM_nil,YC.run_pure,List.append_nil]

theorem mapPrefix_length {α : Type} (b : ℕ→YC.Bld α) (k u : ℕ) : (mapPrefix b k u).2.length=u := by
  induction u with
  | zero=>simp [mapPrefix_zero]
  | succ u ih=>simp [mapPrefix_succ,ih]

theorem mapPrefix_mono {α : Type} (b : ℕ→YC.Bld α) (k : ℕ) {u M : ℕ} (h : u≤M) :
    (mapPrefix b k u).1.length ≤ (mapPrefix b k M).1.length := by
  induction h with
  | refl=>rfl
  | step h ih=>rw [mapPrefix_succ,List.length_append]; omega

theorem iterOk_at {α : Type} (b : ℕ→YC.Bld α) (o : ℕ→ℕ→Prop) (k : ℕ) {u M : ℕ} (h : u<M)
    (ok : glIterOk b o (List.range M) k) : o u (k+(mapPrefix b k u).1.length) := by
  induction M with
  | zero => omega
  | succ M ih =>
    rw [List.range_succ,iterOk_append] at ok
    by_cases e : u=M
    · subst u; exact ok.2.1
    · exact ih (by omega) ok.1

theorem iterOps_range {α : Type} (b : ℕ→YC.Bld α) (o : ℕ→ℕ→ℕ) (k M : ℕ) :
    glIterOps b o (List.range M) k = ∑ u ∈ Finset.range M, (o u (k+(mapPrefix b k u).1.length)+1) := by
  induction M with
  | zero=>simp [glIterOps]
  | succ M ih=>rw [List.range_succ,iterOps_append,Finset.sum_range_succ,ih]; simp [glIterOps,mapPrefix]

end LinearQuerySynthesis.IBC.D11G.GLM
