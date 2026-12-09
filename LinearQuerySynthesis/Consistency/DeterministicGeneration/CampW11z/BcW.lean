import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.AllInDW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements

/-!
# BCW: the row stage blocks fit its word length

Unconditional block-fit bounds: `dP_LevD_allIn` (every entry of the decoder fits every `W ≥ L + m + 4`),
`progRD_bc_lt` (every block of `progRD` at any precision `r` reads bits below `WWrS` and has FEWER than
`WWrS` outputs; no admissibility, no input); `srd_bcW` follows.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace W11z

open SLC Refined Refined.XC Refined.YC Refined.Bin

/--  **The width conditions of `LevD_allInW` from `XL < 2^{W-1}`**. -/
theorem widths_of_XL {D : DecC.DPar} (hX : D.XL < 2 ^ (D.W - 1)) (hEu : ∀ u < D.L, D.eu u ≤ D.es) :
    1 < D.W ∧ D.bS < D.W ∧ D.es ≤ D.W ∧ ∀ u < D.L, D.eu u < D.W := by
  have hXL : D.XL = D.s * 2 ^ (D.L + 1) + 2 ^ D.es + D.L * D.m + D.L + D.m + 4 := rfl
  have hX4 : 4 ≤ D.XL := by rw [hXL]; exact Nat.le_add_left _ _
  have hA : D.s * 2 ^ (D.L + 1) + D.L ≤ D.XL := by
    rw [hXL]; generalize D.s * 2 ^ (D.L + 1) = A; generalize 2 ^ D.es = B; omega
  have hB : 2 ^ D.es ≤ D.XL := by
    rw [hXL]; generalize D.s * 2 ^ (D.L + 1) = A; generalize 2 ^ D.es = B; omega
  have h1 : 1 < D.W := by
    by_contra hc
    have e : D.W - 1 = 0 := by omega
    rw [e, pow_zero] at hX
    omega
  have hb : D.bS < D.W := by
    have := Nat.size_le.2 (lt_of_le_of_lt hA hX)
    show Nat.size (D.s * 2 ^ (D.L + 1) + D.L) < D.W
    omega
  have hes : D.es < D.W - 1 := by
    by_contra hc
    have := Nat.pow_le_pow_right (show 2 > 0 by norm_num) (not_lt.1 hc)
    exact lt_irrefl _ (lt_of_le_of_lt (this.trans hB) hX)
  exact ⟨h1, hb, by omega, fun u hu => lt_of_le_of_lt (hEu u hu) (by omega)⟩

/-- **Stronger form: the decoder of level `i + 1` fits every word length `W ≥ L + m + 4`**: every entry of
`(AddrR.dP n p W i).LevD pg o` reads bits below `W` and a block has fewer than `W` outputs, for every
valuation, grid offset and output offset. -/
theorem dP_LevD_allIn {n p W i : ℕ} (hi : i < Prm.J n) (hW : Prm.L n p + fieldDeg n + 4 ≤ W)
    (pg o : ℕ) (v : ℕ → ℤ) : ∀ y ∈ (AddrR.dP n p W i).LevD pg o, y.AllIn W v ∧ y.Pre v := by
  have hXL := AddrR.XL_le (n := n) (p := p) hi W
  have hX : (AddrR.dP n p W i).XL < 2 ^ ((AddrR.dP n p W i).W - 1) := by
    show (AddrR.dP n p W i).XL < 2 ^ (W - 1)
    have : 2 ^ (Prm.L n p + fieldDeg n + 3) ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hEu : ∀ u < (AddrR.dP n p W i).L, (AddrR.dP n p W i).eu u ≤ (AddrR.dP n p W i).es :=
    fun u hu => Bin.eu_le_estar (by omega) (by show u + 1 ≤ Prm.L n p; exact hu)
  obtain ⟨h1, hb, he, hu⟩ := widths_of_XL hX hEu
  exact DecC.DPar.LevD_allInW h1 hb he hu v

/-- The blocks of the level blocks `blksWD` sit in the decoders of the levels below. -/
theorem blksWD_bc (n p r W : ℕ) : ∀ (k : ℕ) (args : List (ℕ × ℕ)) (gs : List Gt) (os : List ℕ),
    YE.bc args gs os ∈ WireRD.blksWD n p r W k →
      ∃ i < k, YE.bc args gs os ∈ (AddrR.dP n p W i).LevD (WireR.gB n p r i) (WireR.oDe n p r i)
  | 0, _, _, _, h => by simp [WireRD.blksWD] at h
  | k + 1, args, gs, os, h => by
    rw [WireRD.blksWD, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i, hi, hm⟩ := blksWD_bc n p r W k args gs os h
      exact ⟨i, by omega, hm⟩
    · refine ⟨k, by omega, ?_⟩
      simp only [WireRD.blkWD, List.mem_append, List.mem_map] at h
      rcases h with ⟨a, -, ha⟩ | h | ⟨a, -, ha⟩
      · exact absurd ha (by simp)
      · exact h
      · exact absurd ha (by simp)

/-- **Stronger form of the target: every block of the row stage reads bits below `WWrS` and has fewer than
`WWrS` outputs**, at every precision `r` (no admissibility, no input). -/
theorem progRD_bc_lt (n p r : ℕ) (args : List (ℕ × ℕ)) (gs : List Gt) (os : List ℕ)
    (h : YE.bc args gs os ∈ WireRD.progRD n p r) :
    (∀ a ∈ args, a.2 < WireRS.WWrS n p r) ∧ os.length < WireRS.WWrS n p r := by
  have hbig : 2 * WireR.Aqw n p r + 13 < WireRS.WWrS n p r - 1 := by
    have h1 : WireR.tDw n p r * 32 + 2 * Prm.J n + 4 * OW.jW n + 64 ≤ WireRS.WWrS n p r := by
      unfold WireRS.WWrS WireR.WWr; omega
    have h3 : WireR.tDw n p r = 2 * WireR.Aqw n p r + 2 := rfl
    omega
  have hA : Prm.L n p + fieldDeg n ≤ WireR.Aqw n p r := by unfold WireR.Aqw; omega
  simp only [WireRD.progRD, List.mem_append, List.mem_map, List.mem_singleton] at h
  rcases h with ⟨a, -, ha⟩ | h | h
  · exact absurd ha (by simp)
  · obtain ⟨i, hi, hm⟩ := blksWD_bc n p r (WireRS.WWrS n p r) (Prm.J n) args gs os h
    exact (dP_LevD_allIn hi (by omega) _ _ (fun _ => 0) _ hm).1
  · exact absurd h (by simp)

/-- **The row stage's blocks fit its word length** (`IBC.W11z.srd_bcW`, used by `NewDH/InputsRow.lean:43`). -/
theorem srd_bcW : ∀ n p (Uin : UM n p), AddrP.AdmW n p Uin →
    D11G.BcW (D11G.SRD.W n p Uin) (D11G.SRD.prog n p Uin) :=
  fun n p _ _ args gs os h => (progRD_bc_lt n p (RS.rCh n p) args gs os h).2.le

end W11z

end IBC

end LinearQuerySynthesis

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

end D11G

end IBC

end LinearQuerySynthesis
