import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinLibC
set_option autoImplicit false

/-!
Proof of `adjNLU_twin` of `TwinIface.lean`, under the same name. The program `adjNLUP` makes two
passes over `encNLU tg os` (on the heap at `a`, `n` cells): pass 1 pushes the start offsets of the
entries (`idxL`), stepping `⌊n / 3⌋` times (an entry has at least three cells); pass 2 reads the offsets
backwards and outputs each entry with its first cell by `adjTag`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen Refined.RS.GenA2 Elem





section InnerJ

variable {E : List ℤ} {b : ℤ}


end InnerJ



section OutIterL

variable {g : ℕ → Mem → Mem} {f : ℕ → List ℤ} {H : List ℤ} {K : ℕ}


end OutIterL

/-! ### Offsets of the entries -/

section Sem

variable {T : Type} (tg : T → ℤ) (os : List (NOp T))


theorem encNLU_append (l₁ l₂ : List (NOp T)) : encNLU tg (l₁ ++ l₂) = encNLU tg l₁ ++ encNLU tg l₂ := by
  simp [encNLU, List.flatMap_append]



variable {b H0 : List ℤ} {a Z : ℕ}






end Sem



end LP

end IBC

end LinearQuerySynthesis

