import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11b.GadRun
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFoldRun

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open SLC Refined Refined.YGen

theorem foldOps_append (b : List ℕ→ℕ→YC.Bld (List ℕ)) (o : List ℕ→ℕ→ℕ→ℕ) (xs ys acc : List ℕ) (k : ℕ) :
    let r := (xs.foldlM b acc).run k
    glFoldOps b o (xs++ys) acc k = glFoldOps b o xs acc k + glFoldOps b o ys r.2 (k+r.1.length) := by
  induction xs generalizing acc k with
  | nil=>simp [glFoldOps]
  | cons a as ih=>simp only [List.cons_append,glFoldOps,YC.run_foldlM_cons,List.length_append,ih,Nat.add_assoc]

theorem foldOk_append (b : List ℕ→ℕ→YC.Bld (List ℕ)) (o : List ℕ→ℕ→ℕ→Prop) (xs ys acc : List ℕ) (k : ℕ) :
    let r := (xs.foldlM b acc).run k
    glFoldOk b o (xs++ys) acc k ↔ glFoldOk b o xs acc k ∧ glFoldOk b o ys r.2 (k+r.1.length) := by
  induction xs generalizing acc k with
  | nil=>simp [glFoldOk]
  | cons a as ih=>simp only [List.cons_append,glFoldOk,YC.run_foldlM_cons,List.length_append,ih,Nat.add_assoc,and_assoc]

def foldAt (b : List ℕ→ℕ→YC.Bld (List ℕ)) (acc : List ℕ) (k i : ℕ) :
    List Gt × List ℕ := ((List.range i).foldlM b acc).run k

theorem foldAt_zero (b : List ℕ→ℕ→YC.Bld (List ℕ)) (acc : List ℕ) (k : ℕ) :
    foldAt b acc k 0=([],acc) := by simp [foldAt]

theorem foldAt_succ (b : List ℕ→ℕ→YC.Bld (List ℕ)) (acc : List ℕ) (k i : ℕ) :
    let pre := foldAt b acc k i
    let new := (b pre.2 i).run (k+pre.1.length)
    foldAt b acc k (i+1) = (pre.1++new.1,new.2) := by
  simp [foldAt,List.range_succ,List.foldlM_append]

theorem foldAt_mono (b : List ℕ→ℕ→YC.Bld (List ℕ)) (acc : List ℕ) (k : ℕ) {u M : ℕ} (h : u≤M) :
    (foldAt b acc k u).1.length ≤ (foldAt b acc k M).1.length := by
  induction h with
  | refl=>rfl
  | step h ih=>rw [foldAt_succ,List.length_append]; omega

theorem foldAt_fit (b : List ℕ→ℕ→YC.Bld (List ℕ)) (acc : List ℕ) (k M Z u : ℕ) (hu : u<M)
    (hk : k+(foldAt b acc k M).1.length<2^Z) :
    let prev := foldAt b acc k u
    k+prev.1.length+((b prev.2 u).run (k+prev.1.length)).1.length<2^Z := by
  have h:=foldAt_mono b acc k (u:=u+1) (M:=M) hu
  rw [foldAt_succ,List.length_append] at h; dsimp only; omega

theorem foldOk_range (b : List ℕ→ℕ→YC.Bld (List ℕ)) (o : List ℕ→ℕ→ℕ→Prop) (acc : List ℕ) (k : ℕ) {u M : ℕ}
    (h : u<M) (ok : glFoldOk b o (List.range M) acc k) :
    let prev := foldAt b acc k u
    o prev.2 u (k+prev.1.length) := by
  induction M with
  | zero=>omega
  | succ M ih=>
    rw [List.range_succ] at ok
    have ok := (foldOk_append b o (List.range M) [M] acc k).mp ok
    by_cases e : u=M
    · subst u; exact ok.2.1
    · exact ih (by omega) ok.1

theorem foldOps_range (b : List ℕ→ℕ→YC.Bld (List ℕ)) (o : List ℕ→ℕ→ℕ→ℕ) (acc : List ℕ) (k M : ℕ) :
    glFoldOps b o (List.range M) acc k = ∑ u ∈ Finset.range M,
      (o (foldAt b acc k u).2 u (k+(foldAt b acc k u).1.length)+1) := by
  induction M with
  | zero=>simp [glFoldOps]
  | succ M ih=>rw [List.range_succ,foldOps_append,Finset.sum_range_succ,ih]; simp [glFoldOps,foldAt]

end LinearQuerySynthesis.IBC.D11G.GLM
