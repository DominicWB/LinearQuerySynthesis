import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.PrmVal
set_option autoImplicit false
set_option maxRecDepth 100000

/-!
On the scalar table `W12 n p` (`prmP`), `numsT` writes the ten numbers of `numsE`, the data wires
`0, …, n - 1`, the number of address wires and the address wires: the word buffer and the address
fields `card (WL J) + u`, then the history `(v / gW) sE + K₁ + v % gW` (`NumsVal.lean`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TN

open Exec Gen

/-! ### Writing on a fixed environment -/

theorem seqF {P Q : LProg} {k : ℕ} {V OP OQ : List ℤ} {WP WQ BP BQ : ℕ}
    (hP : IsTwin P k (fun xs _ => xs = V) (fun _ _ => OP) (fun _ => WP) (fun _ => BP))
    (hQ : IsTwin Q k (fun xs _ => xs = V) (fun _ _ => OQ) (fun _ => WQ) (fun _ => BQ)) (B : ℕ)
    (hB : BP ≤ B ∧ BQ ≤ B) :
    IsTwin (.seq P Q) k (fun xs _ => xs = V) (fun _ _ => OP ++ OQ) (fun _ => WP + WQ) (fun _ => B) :=
  TW5.weaken (TW5.seq hP hQ (pre := fun xs _ => xs = V) (out := fun _ _ => OP ++ OQ)
    (fun _ _ _ hp => ⟨hp, hp⟩) (fun _ _ _ _ => rfl)) (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => max_le hB.1 hB.2)

/-- Write the values at the levels `js`, then run `T`. -/
def outsP : List ℕ → LProg → LProg
  | [], T => T
  | j :: js, T => .seq (.out (.var j)) (outsP js T)

theorem outsP_twin {k : ℕ} (V : List ℤ) : ∀ (js : List ℕ), (∀ j ∈ js, j < k) → ∀ {T : LProg} {O : List ℤ}
    {WT : ℕ} (B : ℕ), IsTwin T k (fun xs _ => xs = V) (fun _ _ => O) (fun _ => WT) (fun _ => B) →
    IsTwin (outsP js T) k (fun xs _ => xs = V) (fun _ _ => js.map (fun j => V.getD j 0) ++ O)
      (fun _ => 2 * js.length + WT) (fun _ => B)
  | [], _, _, _, _, _, hT => by simpa [outsP] using hT
  | j :: js, hj, T, O, WT, B, hT => by
    have h1 := outG_twin V (hj j (by simp))
    have h2 := outsP_twin V js (fun i hi => hj i (by simp [hi])) B hT
    have h3 := seqF h1 h2 B ⟨Nat.zero_le _, le_rfl⟩
    refine TW5.weaken h3 (fun _ _ _ hp => hp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => ?_)
      (fun _ _ _ _ => le_rfl)
    simp only [List.length_cons]
    omega


section Vals

variable (n p : ℕ)




end Vals



section Vals2

variable (n p : ℕ)


end Vals2


end TN

end LP

end IBC

end LinearQuerySynthesis
