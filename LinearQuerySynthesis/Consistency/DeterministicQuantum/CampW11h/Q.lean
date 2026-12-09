import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampD11.DefsW
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10h.A2
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements

/-!
Proved from stronger forms (explicit constant, every `n`, also `n = 0`, every input, no admissibility):

* **`WireD.gates1_H26_K`**: `|gates1 n p (rCh n p) U_in| ≤ 2 K₀ (N³ b² + N² (L + 1) b²)`,
 `K₀ = 32 · 11182² · 1800000 + 2`;
* **`WireD.circQ_H26_K`**: `|circQ n p| ≤ 2 K₀ (N³ b² + N² (L + 1) b²)`.

Method: combines `WireM.gates1_table_any`, `WireQ.circQ_table_K`, and `WireD.SA2_le_H26` (`|·| ≤ K₀ S_{A.2}`;
the word compiler emits at most `32 W²` gates per node whatever the values, with `O(N² (N + p))` program
sizes: the dense chain has `415552 N³` nodes, the retained-degree inputs
`J (3 e_* + 7 L m + 1) + 2 N²`, the permutation program `J (2N+5)(3N+7K₁+8) + …`, at `W_h ≤ 11182 b`), and
`WireD.SA2_le_H26` (proved in the interface module: `S_{A.2} = N² (N + p) b² ≤ 2 (N³ b² + N² (L + 1) b²)` since
`p ≤ 2 (L + 1)`).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined


/-!  ## Eq. (H.26), first two terms -/

namespace WireD

open SLC SLC.WExp XC Exec Bin WireB

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

/-- **STRONGER FORM of `gates1_H26` (explicit constant, every `n`, every input)**: the first stage at `rCh`
has at most `2 K₀ (N³ b² + N² (L + 1) b²)` gates, `K₀ = 32 · 11182² · 1800000 + 2`. -/
theorem gates1_H26_K (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    (WireM.gates1 n p (RS.rCh n p) Uin).length ≤
      2 * (32 * 11182 ^ 2 * 1800000 + 2) *
        ((2 ^ n) ^ 3 * (n + p + 1) ^ 2 + (2 ^ n) ^ 2 * (Prm.L n p + 1) * (n + p + 1) ^ 2) := by
  calc (WireM.gates1 n p (RS.rCh n p) Uin).length ≤ (32 * 11182 ^ 2 * 1800000 + 2) * IBC.SA2 n p :=
        WireM.gates1_table_any n p Uin
    _ ≤ (32 * 11182 ^ 2 * 1800000 + 2) * (2 * ((2 ^ n) ^ 3 * (n + p + 1) ^ 2 +
          (2 ^ n) ^ 2 * (Prm.L n p + 1) * (n + p + 1) ^ 2)) :=
        Nat.mul_le_mul_left _ (SA2_le_H26 n p)
    _ = _ := by ring

/-- **STRONGER FORM of `circQ_H26` (explicit constant, every `n`)**: the permutation stage has at most
`2 K₀ (N³ b² + N² (L + 1) b²)` gates. -/
theorem circQ_H26_K (n p : ℕ) :
    (WireQ.circQ n p).length ≤
      2 * (32 * 11182 ^ 2 * 1800000 + 2) *
        ((2 ^ n) ^ 3 * (n + p + 1) ^ 2 + (2 ^ n) ^ 2 * (Prm.L n p + 1) * (n + p + 1) ^ 2) := by
  calc (WireQ.circQ n p).length ≤ (32 * 11182 ^ 2 * 1800000 + 2) * IBC.SA2 n p :=
        WireQ.circQ_table_K n p
    _ ≤ (32 * 11182 ^ 2 * 1800000 + 2) * (2 * ((2 ^ n) ^ 3 * (n + p + 1) ^ 2 +
          (2 ^ n) ^ 2 * (Prm.L n p + 1) * (n + p + 1) ^ 2)) :=
        Nat.mul_le_mul_left _ (SA2_le_H26 n p)
    _ = _ := by ring

/--
 **The first stage within the first two terms of Eq. (H.26)** (dense chain
`N³ b²`, `chain_size`; the retained degrees `J L m b² + N L m b² ≤ C N² (L + 1) b²`, `adP_size_le`,
`history_sum_le`; `oracle_synthesis_10-12-26.tex:2645`, "the first term is dense matrix arithmetic, the
second allows for all retained degrees"), for every input (the count is the word compiler's,
`XC.xwcirc_length`); proved from `WireM.gates1_table_any` and `SA2_le_H26` (see also `gates1_table_all` in `W12h/C2All.lean`).
-/
theorem gates1_H26 : ∃ K : ℕ, ∀ (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
    1 ≤ n →
      (WireM.gates1 n p (RS.rCh n p) Uin).length ≤
        K * ((2 ^ n) ^ 3 * (n + p + 1) ^ 2 + (2 ^ n) ^ 2 * (Prm.L n p + 1) * (n + p + 1) ^ 2) := by
  exact ⟨_, fun n p Uin _ => gates1_H26_K n p Uin⟩

/--
 **The permutation stage within the first two terms of Eq. (H.26)**:
`progQ_size` (`J (2N+5)(3N+7K₁+8)` nodes, `J ≤ C n ≤ C N`) at the word length `Wq = O(b)`; the address
width `K₁ = ⌈log₂(2(L+1)N + L)⌉` brings `J N K₁ b² ≤ C (N³ + N² (L+1)) b²` (so not the first term alone
for `log L > N`). Proved from `WireQ.circQ_table_K` and `SA2_le_H26` (see also `circQ_table_all` in `W12h/C2All.lean`).
-/
theorem circQ_H26 : ∃ K : ℕ, ∀ n p : ℕ, 1 ≤ n →
    (WireQ.circQ n p).length ≤
      K * ((2 ^ n) ^ 3 * (n + p + 1) ^ 2 + (2 ^ n) ^ 2 * (Prm.L n p + 1) * (n + p + 1) ^ 2) := by
  exact ⟨_, fun n p _ => circQ_H26_K n p⟩

end WireD

end Refined

end LinearQuerySynthesis
