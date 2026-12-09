import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib
import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.Iface
import LinearQuerySynthesis.Consistency.TerminalRows.W5ae.Kit

set_option autoImplicit false

/-! # A kit for twins with fixed parameters -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5aeK

/-!  ### Preconditions that survive heap growth -/


theorem stableH_run {P : Mem → Prop} (hS : StableH P) (Q : LProg) (env : List ℤ) {m : Mem} (h : P m) :
    P (Q.run env m) := by
  obtain ⟨t, ht⟩ := run_hprefix Q env m
  exact hS m _ h ⟨t, ht.symm⟩





/-! ### Combinators with fixed parameters -/


/-- **Concatenation** under a parameter predicate and a stable precondition. -/
theorem seqP {T₁ T₂ : LProg} {k : ℕ} {P : List ℤ → Prop} {Q : Mem → Prop} (hQ : StableH Q)
    {v₁ v₂ : List ℤ} {w₁ w₂ : ℕ} {B : List ℤ → ℕ}
    (h₁ : IsTwin T₁ k (fun xs m => P xs ∧ Q m) (fun _ _ => v₁) (fun _ => w₁) B)
    (h₂ : IsTwin T₂ k (fun xs m => P xs ∧ Q m) (fun _ _ => v₂) (fun _ => w₂) B) :
    IsTwin (.seq T₁ T₂) k (fun xs m => P xs ∧ Q m) (fun _ _ => v₁ ++ v₂) (fun _ => w₁ + w₂) B :=
  h₁.seq h₂ fun xs _ _ hp => ⟨hp.1, stableH_run hQ T₁ xs hp.2⟩








/-- **A branch on a value known in advance** (fixed parameters). -/
theorem ite_K {p q : LProg} {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop} {u₁ u₂ u : List ℤ}
    {W₁ W₂ B : ℕ} {c : Atom} (hc : c.WS k)
    (hp : IsTwin p k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u₁) (fun _ => W₁) (fun _ => B))
    (hq : IsTwin q k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u₂) (fun _ => W₂) (fun _ => B))
    (hu : (if c.ev xs₀ ≠ 0 then u₁ else u₂) = u) :
    IsTwin (.ite c p q) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 1 + max W₁ W₂)
      (fun _ => B) := by
  have hp' := mono_K hp (le_max_left W₁ W₂) (le_refl B)
  have hq' := mono_K hq (le_max_right W₁ W₂) (le_refl B)
  refine (hp'.ite hq' hc).mono (fun _ _ _ h => h) ?_ (fun _ => le_refl _) (fun _ => le_refl _)
  rintro xs m _ ⟨rfl, _⟩
  exact hu

/-! ### Lengths -/




theorem heapAt_encL_take {m : Mem} {a : ℕ} {l : List ℕ} (h : HeapAt m a (encL l)) (r : ℕ) :
    HeapAt m a (encL (l.take r)) := by
  have e : encL l = encL (l.take r) ++ encL (l.drop r) := by
    simp only [encL, ← List.map_append, List.take_append_drop]
  rw [e] at h
  exact TW5.heapAt_take h

end W5aeK

end LP

end IBC

end LinearQuerySynthesis
