import LinearQuerySynthesis.Consistency.TerminalRows.W5n.G3SubDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W5q.AngTop
set_option autoImplicit false

/-!
* `colD_eq`, `tag₁_eq`, `tag₂_eq`: unfolding the package enumeration (`Enum.card` of products, sums,
  `Fin`, `Bool`, `Fin K → ZMod 2`; `Enum.equiv` of a product is `equiv b + card β · equiv a`).
* `angle_twin`: the list program `IBC.LP.W5q.angT` (files `AngGen`, `AngMath`, `AngStep`, `AngTop`):
  a table of `2^0, …, 2^{prec+1}` on the heap, then per `K < n` the pair `[2^prec, 0]`, `[-2^prec, 0]` or
  the integer half-angle chain `C' = Nat.sqrt ((2^prec + C) 2^prec / 2)`, `S' = S 2^prec / (2 C')`
  (`Nat.sqrt` bit by bit, `qsqrt` and `rndQ` exactly, `halfAngle_hQ`), equal to `AngC.rre prec K`,
  `AngC.rim prec K` (`rre_eq`, `rim_eq`). Stronger form `IBC.LP.W5q.angle_twin_explicit`: work
  `100 (n + 1)^2 (prec + 1)` (one power of `prec + 1` less), width bound `2 prec + 4`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

open IBC IBC.LP

/-- **`colD` in closed form**: `|TW d₀ K₁ K₂ Q| = 4 d₀ 2^K₁ 2^K₂ 2^K₁ Q`. -/
theorem colD_eq (C : OracleRecords.Config) :
    RecordTerminalLeaf.colD C = C.d₀ * 2 * 2 * (2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q) := by
  rfl

/-- **The first terminal tag number** is `0`. -/
theorem tag₁_eq (C : OracleRecords.Config) : RecordTerminalLeaf.tag₁ C = 0 := by
  simp [RecordTerminalLeaf.tag₁, OracleRecords.recordTag]

/-- **The second terminal tag number** is `1`. -/
theorem tag₂_eq (C : OracleRecords.Config) : RecordTerminalLeaf.tag₂ C = 1 := by
  simp [RecordTerminalLeaf.tag₂, OracleRecords.recordTag]

/-- **The angle constants** `rre prec K, rim prec K` for `K < n`, in this order. -/
theorem angle_twin : ∃ (T : LProg) (C : ℕ), ∀ (prec n : ℕ),
    IsTwin T 2 (fun xs _ => xs = [(prec : ℤ), (n : ℤ)])
      (fun _ _ => (List.range n).flatMap fun K => [AngC.rre prec K, AngC.rim prec K])
      (fun _ => C * (n + 1) ^ 2 * (prec + 1) ^ 2) (fun _ => C * (prec + 1)) := by
  refine ⟨W5q.angT, 100, fun prec n => (W5q.angle_twin_explicit prec n).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ => ?_) (fun _ => by omega)⟩
  have h : prec + 1 ≤ (prec + 1) ^ 2 := by nlinarith
  exact Nat.mul_le_mul_left _ h

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis

