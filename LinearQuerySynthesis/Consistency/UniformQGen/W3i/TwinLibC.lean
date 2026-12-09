import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLibB
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinLibC

set_option autoImplicit false

/-! Proofs of `revRows_twin`, `adjC_twin` and `adjNL_twin` of `TwinIface.lean`, under the same names. -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen Refined.RS.GenA2 Elem



section OutIter

variable {g : ℕ → Mem → Mem} {f : ℕ → ℤ} {H : List ℤ} {K : ℕ}




end OutIter



/-! ### One row -/



section Inner

variable {E : List ℤ} {b : ℤ}


theorem rowInner_work (env : List ℤ) (m : Mem) : rowInner.work env m = 6 := rfl


end Inner




section Row

variable {a s j q : ℕ} {L : ℤ} {r : List ℤ} {m : Mem}








end Row


/-! ### Rows of a fixed stride, backwards -/







/-- **The adjoint of heap-held numbered entries** (`EOps.adj`, through `num_adj`). -/
theorem adjNL_twin {T : Type} (tg : T → ℤ) (K : ℕ) (os : List (NOp T)) (a : ℕ) (hK : ∀ o ∈ os, nopTlen o ≤ K) :
    IsTwin adjNLP 3 (fun xs m => xs = [(a : ℤ), (os.length : ℤ), (K : ℤ)] ∧ HeapAt m a (encNL tg K os))
      (fun _ _ => encNL tg K (nopAdjL os)) (fun _ => os.length * (8 * K + 36) + K + 6) (fun _ => 2) := by
  have hR := revRows_twin (os.map (encN tg K)) (K + 3) a (by omega) (by
    intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨o, ho, rfl⟩ := hr
    exact length_encN tg K o (hK o ho))
  have hC := hR.callT (d := 4) (args := [.var 0, .var 1, .var 3]) rfl
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [Atom.WS])
    (fun ys m => ys = [(a : ℤ), (os.length : ℤ), (K : ℤ), ((K + 3 : ℕ) : ℤ)] ∧ HeapAt m a (encNL tg K os))
    (fun ys m _ hp => by
      obtain ⟨rfl, hH⟩ := hp
      refine ⟨by simp [argVals, Atom.ev], ?_⟩
      rwa [← encNL_eq])
    (fun _ => os.length * (8 * (K + 3) + 12) + 4) (fun _ => 2)
    (fun _ _ _ _ => by simp only [List.length_map]; omega)
    (fun Z ys m _ _ h => ⟨h, by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> trivial⟩)
  have hB := hC.bind (k := 3) .add (a := .var 2) (b := .lit 3) (show 2 < 3 by omega) trivial
    (pre := fun xs m => xs = [(a : ℤ), (os.length : ℤ), (K : ℤ)] ∧ HeapAt m a (encNL tg K os))
    (fun xs m _ hp => by
      obtain ⟨rfl, hH⟩ := hp
      refine ⟨?_, hH⟩
      simp [Atom.ev, Op.app])
    (fun _ => os.length * (8 * K + 36) + K + 6) (fun _ => 2)
    (fun _ _ _ _ => by nlinarith)
    (fun Z xs m _ hp hBZ _ _ h1 _ => by
      obtain ⟨rfl, _⟩ := hp
      refine ⟨?_, hBZ⟩
      simp only [Atom.ev, Op.app, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some]
      omega)
  exact hB.mono (fun _ _ _ h => h) (fun _ _ _ _ => (encNL_adjL tg K os).symm) (fun _ => le_refl _)
    (fun _ => le_refl _)

end LP

end IBC

end LinearQuerySynthesis

