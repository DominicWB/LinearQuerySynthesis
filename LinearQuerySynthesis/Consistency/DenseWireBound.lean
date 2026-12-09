import LinearQuerySynthesis.Elem.DenseMain

/-!
# Corollary D.2: NEGATIVE result on the wire count of the elementary dense-state circuit

* `Elem.card_wires_ge`, `Elem.no_linear_wire_bound`: the wire type of `Elem.circE` has at least
  `162 K₂³` wires and admits no bound `c · K₂`. This negative result applies specifically to `Elem.circE`;
  a separate linear-width two-query elementary circuit (`Elem.cor42_elementary_linear` and
  `MinorCov.cor42_elementary_linear_ibc` in `MinorCov/DenseLinIBCGen.lean`) achieves `≤ 610 K₂` wires under `Elem.RzSynth`.
-/

/-!
## The wires of the elementary dense circuit `circE` are cubic, not linear

This file does NOT prove the wanted statement (one two-query elementary circuit with `O(log D + e)`
wires). It proves that the wanted bound is false for the existing circuit `Elem.circE`, so that
the fix needs a new circuit and not a sharper count:

* **`card_wires_ge`**: `162 K₂³ ≤ card (CW (WD D e) (KD D e) Unit)`: the work wires of the offset
  subtraction alone (`subG = 2 + 6 (3K₂ + 4)² (3K₂ + 3q + 30)`, one wire per Boolean gate of the
  compiled let-program) are cubic in `K₂ = 2⌈log₂ D⌉ + 5e + 22`.
* **`no_linear_wire_bound`**: there is no constant `c` with at most `c K₂` wires for all `D, e`.

With `Elem.card_wires_le` (`≤ 4000 K₂³`) the wire count of `circE` is `Θ(K₂³)`.
-/

set_option synthInstance.maxSize 4096

namespace LinearQuerySynthesis

namespace Elem

open _root_.LinearQuerySynthesis.Dense Exec

/-- The work wires of the offset subtraction are cubic. -/
theorem subG_ge (D e : ℕ) : 162 * K₂ D e ^ 3 ≤ subG D e := by
  unfold subG subWd
  have h1 : (3 * K₂ D e) ^ 2 ≤ (3 * K₂ D e + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : 3 * K₂ D e ≤ 3 * K₂ D e + 3 * q D e + 30 := by omega
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left 6 h1) h2
  have e1 : 6 * (3 * K₂ D e) ^ 2 * (3 * K₂ D e) = 162 * K₂ D e ^ 3 := by ring
  omega

/-- **The wires of `circE` are at least cubic**: `162 K₂³ ≤ card`. -/
theorem card_wires_ge (D e : ℕ) : 162 * K₂ D e ^ 3 ≤ Fintype.card (CW (WD D e) (KD D e) Unit) := by
  have h := Fintype.card_le_of_injective
    (fun g : Fin (subG D e) =>
      (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr g))))) : CW (WD D e) (KD D e) Unit))
    (fun a b h => by simpa using h)
  rw [Fintype.card_fin] at h
  exact (subG_ge D e).trans h

/-- **No linear wire bound holds for `circE`**: the clause `O(log D + log(1/η))` qubits of
Corollary D.2 is false for the wires of this circuit. -/
theorem no_linear_wire_bound :
    ¬ ∃ c : ℕ, ∀ D e : ℕ, Fintype.card (CW (WD D e) (KD D e) Unit) ≤ c * K₂ D e := by
  rintro ⟨c, h⟩
  have h1 := (card_wires_ge 1 c).trans (h 1 c)
  have hK : c < K₂ 1 c := by unfold K₂ q bP; omega
  have h2 : c * K₂ 1 c < K₂ 1 c * K₂ 1 c := Nat.mul_lt_mul_of_pos_right hK (by omega)
  have h3 : K₂ 1 c * K₂ 1 c ≤ K₂ 1 c ^ 3 := by
    have : K₂ 1 c ^ 3 = K₂ 1 c * K₂ 1 c * K₂ 1 c := by ring
    rw [this]
    exact Nat.le_mul_of_pos_right _ (by omega)
  omega

end Elem

end LinearQuerySynthesis
