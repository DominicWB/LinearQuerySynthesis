import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.NumsP

set_option autoImplicit false

/-! `loopAff_twin`: on a natural environment `V`, the loop over `u < V[c]` writing `V[a] + u`. -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TN

open Exec Gen

theorem flatMap_single'' {α : Type} (l : List α) (f : α → ℤ) : l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- The body: `V[a] + u`, written. -/
def affB (a k : ℕ) : LProg := letsP [(.add, .var a, .var k)] (.out (.var (k + 1)))

theorem affB_twin (V : List ℕ) (a : ℕ) (ha : a < V.length) (u B : ℕ) (hu : V.getD a 0 + u < 2 ^ B)
    (hW : ∀ x ∈ V, x < 2 ^ B) :
    IsTwin (affB a V.length) (V.length + 1)
      (fun ys _ => ys = V.map (fun x : ℕ => (x : ℤ)) ++ [(u : ℤ)])
      (fun _ _ => [((V.getD a 0 + u : ℕ) : ℤ)]) (fun _ => 3) (fun _ => B) := by
  have e : nLets [(.add, .var a, .var V.length)] (V ++ [u]) = V ++ [u, V.getD a 0 + u] := by
    simp only [nLets, nOp, aN]
    rw [List.getD_append _ _ _ _ ha, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    simp
  have hO := outG_twin ((nLets [(.add, .var a, .var V.length)] (V ++ [u])).map (fun x : ℕ => (x : ℤ)))
    (show V.length + 1 < V.length + 1 + 1 by omega)
  have ht := tbl_twin [(.add, .var a, .var V.length)] (V ++ [u]) (by simp) (by simp [stpOK, opOK, aOK])
    ⟨show a < V.length + 1 by omega, show V.length < V.length + 1 by omega, trivial⟩ hO 3 B le_rfl
    (Nat.zero_le _)
    (by
      rw [e]
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx | hx
      · exact hW x hx
      · rw [hx]; omega
      · rw [hx]; exact hu)
  refine TW5.weaken ht (fun _ _ _ hp => by rw [hp]; simp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  rw [e, getD_map_cast, List.getD_append_right _ _ _ _ (by omega)]
  simp

/-- **The loop over `u < V[c]` writing `V[a] + u`.** -/
theorem loopAff_twin (V : List ℕ) (a c : ℕ) (ha : a < V.length) (hc : c < V.length) (B : ℕ)
    (hW : ∀ x ∈ V, x < 2 ^ B) (hac : V.getD a 0 + V.getD c 0 < 2 ^ B) :
    IsTwin (.loop (.var c) (affB a V.length)) V.length (fun xs _ => xs = V.map (fun x : ℕ => (x : ℤ)))
      (fun _ _ => ((List.range (V.getD c 0)).map (fun u => V.getD a 0 + u)).map (fun x : ℕ => (x : ℤ)))
      (fun _ => 2 + V.getD c 0 * (3 + 2)) (fun _ => B) := by
  have hl := loopG_twin (c := .var c) (body := affB a V.length) (V.map (fun x : ℕ => (x : ℤ))) (by simp)
    (V.getD c 0) (getD_map_cast _ _) (by simp only [Atom.WS]; exact hc) rfl (fun u => [((V.getD a 0 + u : ℕ) : ℤ)])
    (by simp [affB, letsP, LProg.WS, Atom.WS]; omega)
    (fun u hu => affB_twin V a ha u B (by omega) hW) _ B le_rfl le_rfl
  refine TW5.weaken hl (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  rw [flatMap_single'', List.map_map]
  rfl

end TN

end LP

end IBC

end LinearQuerySynthesis

