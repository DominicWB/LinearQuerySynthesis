import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAddLoop
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

theorem add_zip {s : St} {A B Z : ℕ} {xs ys : List ℕ}
    (x : LStore s A 0 (xs.take (min xs.length ys.length))) (y : LStore s B 0 (ys.take (min xs.length ys.length)))
    (xz : ∀ a∈xs,a<2^Z) (yz : ∀ b∈ys,b<2^Z) :
    (∀ u (h : u<(xs.zip ys).length), s.arr A u=(xs.zip ys)[u].1 ∧ (xs.zip ys)[u].1<2^Z) ∧
    (∀ u (h : u<(xs.zip ys).length), s.arr B u=(xs.zip ys)[u].2 ∧ (xs.zip ys)[u].2<2^Z) := by
  constructor
  · intro u h; simp only [List.length_zip] at h
    have st := x u (by simp only [List.length_take]; omega)
    simp only [Nat.zero_add,List.getElem_take] at st
    simp only [List.getElem_zip]
    exact ⟨st,xz _ (List.getElem_mem ..)⟩
  · intro u h; simp only [List.length_zip] at h
    have st := y u (by simp only [List.length_take]; omega)
    simp only [Nat.zero_add,List.getElem_take] at st
    simp only [List.getElem_zip]
    exact ⟨st,yz _ (List.getElem_mem ..)⟩

end LinearQuerySynthesis.IBC.D11G.GLM
