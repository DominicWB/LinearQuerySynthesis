import LinearQuerySynthesis.RandomSubcubic.RecursiveCircuit

/-! # Theorem J.1 in elementary gates: standalone check of the fixed matrix of the undo gate -/

/-!
## Factorization of the randomised wrap gate into at most `length i` embedded single elementary gates

`RecursiveCircuit.next` adds to the deterministic stage `stageC` exactly one fixed gate,
`ctrl fun w => embed (inStage b) (GateBank.matrix C length i w)ᴴ` (`RecursiveBuffer.wrap`), between two
lookups of the undo word. `wrap_gate_factor`: for every word `w` this matrix is the product, in
reverse order, of the adjoints of the embedded PHYSICAL one-letter gates of the decoded word, and
there are at most `length i` of them (`ScheduledBank.stage_bounds`: `length i ≤ maxSteps C₀ n =
C₀ · 4^12 · 27 · (n+1)^15`). So the new part of the circuit is `length i` word-controlled embedded
`H`, `T`, `T†`, CNOT per level: a polynomial count, with nothing to synthesise approximately.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1
open Matrix OracleRecords RecursiveBuffer

variable {X Y α : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [Fintype Y] in
theorem embed_one (E : Matrix Y X ℂ) : embed E (1 : Matrix X X ℂ) = 1 := by
  simp [embed]

theorem embed_mul {E : Matrix Y X ℂ} (he : Eᴴ * E = 1) (V₁ V₂ : Matrix X X ℂ) :
    embed E (V₁ * V₂) = embed E V₁ * embed E V₂ := by
  unfold embed
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ E, he]
  abel

/-- The embedded word is the word of the embedded letters. -/
theorem embed_eval {E : Matrix Y X ℂ} (he : Eᴴ * E = 1) (gate : α → Matrix X X ℂ) (w : List α) :
    embed E (UndoBasis.eval gate w) = UndoBasis.eval (fun x => embed E (gate x)) w := by
  induction w with
  | nil => exact embed_one E
  | cons x w ih => rw [UndoBasis.eval, embed_mul he, ih]; rfl

/-- **The undo gate of level `i+1` at the word `w`** is a product of at most `length i` embedded
adjoint elementary gates, in reverse order. -/
theorem wrap_gate_factor {C : Config} (length : ℕ → ℕ) (i : ℕ) (w : Code C)
    {E : Matrix Y (Fin (dim C (i+1))) ℂ} (he : Eᴴ * E = 1) :
    embed E (GateBank.matrix C length i w)ᴴ =
        UndoBasis.eval (fun x => embed E (GateRows.physical (GateBank.loc C i) x)ᴴ)
          (GateBank.gates C length i w).reverse ∧
      (GateBank.gates C length i w).reverse.length ≤ length i := by
  constructor
  · rw [GateBank.matrix, ← UndoBasis.eval_reverse_adjoint, embed_eval he]
  · rw [List.length_reverse]
    exact GateFields.decode_length _ _ _

end LinearQuerySynthesis.RandomSubcubic.ElemJ1
