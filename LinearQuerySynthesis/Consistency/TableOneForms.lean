/-
The counts of `Refined.RS.refined_wire_sharp_channel` in the variables of
Table 1 at ARBITRARY accuracy: with `λ = 1 + p + ⌈log₂(n + 2)⌉` (Appendix H.4 of the manuscript; `λ = Θ(log(n/ε))`
for `p = ⌈log₂(1/ε)⌉`),

* gates (one traversal)  `≤ 2^62 ((n + 1)² + ⌈log₂ λ⌉) λ`   -- Table 1: O([n² + log log(n/ε)] log(n/ε))
* qubits (one traversal) `≤ 2^44 (n + 1)² λ`                -- Table 1: O(n² log(n/ε))
* gates (three calls)    `≤ 2^64 ((n + 1)² + ⌈log₂ λ⌉) λ`
* qubits (three calls)   `≤ 2^46 (n + 1)² λ`

To be placed beside `sharp_channel_fixed` in `Refined/LinW.lean` (section `Fixed`). Proved from
`Prm.J_le`, `L_le_clog` and `rCh_le_clog`.
-/
import LinearQuerySynthesis.Refined.LinW

/-!
# Table 1: gate and qubit counts of the refined wire route at arbitrary accuracy

* `Refined.RS.sharp_channel_table`: the counts of `refined_wire_sharp_channel` in the variables of
  Table 1, with `λ = 1 + p + ⌈log₂(n+2)⌉` (Appendix H.4): gates `≤ 2^62 ((n+1)² + ⌈log₂ λ⌉) λ` and qubits
  `≤ 2^44 (n+1)² λ` for one traversal, `2^64` and `2^46` for three calls.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

section Table

variable (n p : ℕ)

/-- **The scale of the Appendix H gate and qubit bounds in the table variables**:
`(J + 1)((n + 1) L + b) ≤ 3420 (n + 1)² λ`, `λ = 1 + p + ⌈log₂(n + 2)⌉`. -/
theorem B_table : (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) ≤
    3420 * ((n + 1) ^ 2 * (1 + p + Nat.clog 2 (n + 2))) := by
  have hL := L_le_clog n p
  have hJ := Prm.J_le n
  obtain ⟨c, hcd⟩ : ∃ c, Nat.clog 2 (n + 2) = c := ⟨_, rfl⟩
  rw [hcd] at hL ⊢
  have h2 : n + p + 1 ≤ (n + 1) * (1 + p + c) := by
    have : (n + 1) * (1 + p + c) = n * p + n * c + n + 1 + p + c := by ring
    omega
  obtain ⟨lam, hl⟩ : ∃ lam, 1 + p + c = lam := ⟨_, rfl⟩
  rw [hl] at h2 ⊢
  have h1 : (n + 1) * Prm.L n p ≤ (n + 1) * (18 * lam) := Nat.mul_le_mul_left _ (by omega)
  calc (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))
      ≤ (180 * (n + 1)) * ((n + 1) * (18 * lam) + (n + 1) * lam) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ = 3420 * ((n + 1) ^ 2 * lam) := by ring

/-- **The coefficient-rotation term of Eq. (H.31) in the table variables**:
`r_ch ⌈log₂(L + 1)⌉ ≤ 125 λ (⌈log₂ λ⌉ + 5)`. -/
theorem R_table : rCh n p * Nat.clog 2 (Prm.L n p + 1) ≤
    125 * ((1 + p + Nat.clog 2 (n + 2)) * (Nat.clog 2 (1 + p + Nat.clog 2 (n + 2)) + 5)) := by
  have hL := L_le_clog n p
  have hr := rCh_le_clog n p
  obtain ⟨lam, hl⟩ : ∃ lam, 1 + p + Nat.clog 2 (n + 2) = lam := ⟨_, rfl⟩
  rw [hl]
  have h1 : rCh n p ≤ 125 * lam := by omega
  have h2 : Nat.clog 2 (Prm.L n p + 1) ≤ Nat.clog 2 lam + 5 := by
    apply Nat.clog_le_of_le_pow
    have h := Nat.le_pow_clog (show 1 < 2 by norm_num) lam
    rw [pow_add]
    norm_num
    omega
  calc rCh n p * Nat.clog 2 (Prm.L n p + 1) ≤ (125 * lam) * (Nat.clog 2 lam + 5) :=
        Nat.mul_le_mul h1 h2
    _ = 125 * (lam * (Nat.clog 2 lam + 5)) := by ring

/-- **The counts of `refined_wire_sharp_channel` in the variables of Table 1, at arbitrary
accuracy**: with `λ = 1 + p + ⌈log₂(n + 2)⌉`, the circuit and its three-call circuit have
`O((n² + log λ) λ)` elementary gates and `O(n² λ)` qubits, with absolute constants. -/
theorem sharp_channel_table :
    2 ^ 50 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
        5484 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ≤
      2 ^ 62 * (((n + 1) ^ 2 + Nat.clog 2 (1 + p + Nat.clog 2 (n + 2))) *
        (1 + p + Nat.clog 2 (n + 2))) ∧
    2 ^ 32 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ≤
      2 ^ 44 * ((n + 1) ^ 2 * (1 + p + Nat.clog 2 (n + 2))) ∧
    2 ^ 52 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
        16452 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ≤
      2 ^ 64 * (((n + 1) ^ 2 + Nat.clog 2 (1 + p + Nat.clog 2 (n + 2))) *
        (1 + p + Nat.clog 2 (n + 2))) ∧
    2 ^ 34 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ≤
      2 ^ 46 * ((n + 1) ^ 2 * (1 + p + Nat.clog 2 (n + 2))) := by
  have hB := B_table n p
  have hR := R_table n p
  obtain ⟨lam, hl⟩ : ∃ lam, 1 + p + Nat.clog 2 (n + 2) = lam := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B, (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) = B := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, rCh n p * Nat.clog 2 (Prm.L n p + 1) = R := ⟨_, rfl⟩
  rw [hl] at hB hR ⊢
  rw [hBd] at hB ⊢
  rw [hRd] at hR ⊢
  obtain ⟨M, hM⟩ : ∃ M, (n + 1) ^ 2 * lam = M := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, lam * Nat.clog 2 lam = Q := ⟨_, rfl⟩
  have hlM : lam ≤ M := by
    rw [← hM]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hR' : R ≤ 125 * Q + 625 * lam := by
    have e : 125 * (lam * (Nat.clog 2 lam + 5)) = 125 * (lam * Nat.clog 2 lam) + 625 * lam := by
      ring
    rw [e, hQ] at hR
    exact hR
  have e1 : ((n + 1) ^ 2 + Nat.clog 2 lam) * lam = M + Q := by rw [← hM, ← hQ]; ring
  rw [hM] at hB
  rw [e1, hM]
  norm_num
  refine ⟨by omega, by omega, by omega, by omega⟩

end Table

end RS

end Refined

end LinearQuerySynthesis
