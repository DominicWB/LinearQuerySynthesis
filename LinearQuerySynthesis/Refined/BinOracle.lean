/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.BinMain
import LinearQuerySynthesis.CleanBit

/-!
# The refined oracle bit: discarded and clean workspace with the same Boolean oracle

The refined construction is moved to binary addresses exactly as the construction of Theorem A.1
(`OracleBit.lean`, `CleanBit.lean`): an address is the mask (the word buffer of the compiled
circuit) followed by the little-endian digits of `v = r + c_R (u + 2^n τ)`, where `τ = 8 j + k` is
the lookup site `(j, k)`, `u` the data index and `r` the number of the register value. The
register value is numbered level by level (`cRB`): the encoder registers of a stage, with its
phase register, come first and the child's number is the remainder. The phase registers are
therefore part of the address itself; nothing is copied into an address buffer.

* `PrmB.cRTop`, `PrmB.WTop`, `PrmB.width`, `PrmB.oracleOut`;
* **`PrmB.oracleBit`**: the refined Boolean oracle of an input matrix `Uin` of dyadic entries
  `(a + b i)/2^{800(n+p+1)}`, on every binary address: at active sites with `u < 2^n` and `r < cRTop`,
  the parity of the word `WTop n p (PrmB.qEval n p (Prm.inQC n p Uin)) t r` (for `t : Fin (Prm.J n + 1) × Fin 8`) under the mask (`PrmB.oracleBit_apply`), and `0` at
  the idle tag (`oracleN_idle`) and outside the numbered range (the `else 0` branch of `oracleN`). The
  column and terminal words come from the mathematical evaluator specification `PrmB.qEval` (paired with
  `AddrM.oracleCircR` in `Refined/AddrMainR.lean:158`; binary erasure records enter separately via `PrmB.RR` / `PrmB.RR_good`)
  and the record words of the flagged preparations `Prm.famF`.
* **`refined_synthesis_bit`**: one oracle circuit on `PrmB.width n p`-bit addresses, at most
  `4680 n + 106` queries, whose channel with the oracle `PrmB.oracleBit n p Uin` (workspace
  discarded) is within diamond norm `2^{-p}` of `ρ ↦ U ρ U†` for every unitary `U` and every
  dyadic input `Uin` within `2^{-800(n+p+1)}` entrywise of that target `U`.
* **`refined_synthesis_bit_clean`**: one oracle circuit on the same addresses with two extra
  qubits and at most `3 (4680 n + 106)` queries such that, with **the same** oracle
  `PrmB.oracleBit n p Uin`, it maps `ψ ⊗ |w₀⟩` to `(U ψ) ⊗ |w₀⟩` within `2^{-p}` in operator norm,
  and its joint channel on data and workspace is within diamond norm `2^{-p}` of
  `ρ ↦ (U ρ U†) ⊗ |w₀⟩⟨w₀|`.
* `refined_synthesis_bit_round`, `refined_synthesis_bit_clean_round`: the entrywise rounding of
  any unitary is an admissible input.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix Exec

namespace PrmB

variable (n p : ℕ)

/-- The number of register values of the refined level-`J` circuit. -/
def cRTop : ℕ :=
  cRB (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p) (Prm.d₀ n) (Prm.s n) (Prm.J n)

/-- The word function of the refined level-`J` circuit: the word of every lookup site and
register number, for every evaluator output. -/
noncomputable def WTop :
    Tree n p → Fin (Prm.J n + 1) × Fin 8 → ℕ → Fin (Prm.K₁ n p + Prm.KW n p) → ZMod 2 :=
  WB (Prm.J n) (Prm.famF n p) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.d₀ n) (Prm.ok n p).hd0
    (Prm.s n) (RR n p) (Prm.J n)

/-- The address width `K₁ + KW + ⌈log₂((8(J+1)+1) 2^n c_R)⌉` of the refined oracle. -/
abbrev width : ℕ := Prm.K₁ n p + Prm.KW n p + addrW (Prm.J n) (2 ^ n) (cRTop n p)

/-- The oracle bit of an evaluator output `o` at the binary address `a`. -/
noncomputable def oracleOut (o : Tree n p) (a : Fin (width n p) → ZMod 2) : ZMod 2 :=
  oracleN (Prm.J n) (Prm.K₁ n p + Prm.KW n p) (2 ^ n) (cRTop n p) (WTop n p o) a

/-- **The refined oracle bit**: the Boolean oracle of the refined construction for the input
matrix `Uin`, at the binary address `a`. The evaluator is `PrmB.qEval`, the words are `WTop`, and
the bit is read off by `oracleN`. -/
noncomputable def oracleBit (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (width n p) → ZMod 2) : ZMod 2 :=
  oracleOut n p (qEval n p (Prm.inQC n p Uin)) a

/-- The binary address with mask `mask` and number `v`. -/
def addrOf (mask v : ℕ) : Fin (width n p) → ZMod 2 :=
  Fin.append (natBits (Prm.K₁ n p + Prm.KW n p) mask) (natBits (addrW (Prm.J n) (2 ^ n) (cRTop n p)) v)

/-- The number of the lookup site `t`, the data index `u` and the register number `r`. -/
def addrNum (t : Fin (Prm.J n + 1) × Fin 8) (u r : ℕ) : ℕ :=
  r + cRTop n p * (u + 2 ^ n * tagIdx (Prm.J n) (some t))

/-- **What the refined oracle bit is**: at the address with mask `mask`, lookup site `t`, data
index `u < 2^n` and register number `r < c_R`, the bit is the parity of the binary word of `mask`
with the word `WTop n p (qEval n p (Prm.inQC n p Uin)) t r`. -/
theorem oracleBit_apply (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (mask : ℕ) (t : Fin (Prm.J n + 1) × Fin 8) {u r : ℕ} (hu : u < 2 ^ n) (hr : r < cRTop n p) :
    oracleBit n p Uin (addrOf n p mask (addrNum n p t u r)) =
      dot (WTop n p (qEval n p (Prm.inQC n p Uin)) t r) (natBits _ mask) :=
  oracleN_apply _ _ t hu hr

end PrmB

section Main

theorem refined_chain_top (n p : ℕ) :
    LevelSpecG (Prm.J n) (Prm.L n p) (Prm.K₁ n p) (Prm.KW n p) (Prm.J n) (2 ^ n)
      ((1 / 2 : ℝ) ^ (p + 1) / 8) (PrmB.w n p) (PrmB.Tree n p) (PrmB.GoodTop n p) (PrmB.cRTop n p)
      (PrmB.WTop n p) := by
  have h := Prm.ok n p
  have hν : 0 ≤ Prm.ν n p := by
    show 0 ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith [h.hδ, h.hτ₀]
  have hchain := levelSpecG_chain (J := Prm.J n) (L := Prm.L n p) (K₁ := Prm.K₁ n p)
    (KW := Prm.KW n p) (Prm.famF n p) (𝔽 := Fld n) (nR := fieldDeg n) (d₀ := Prm.d₀ n)
    (s := Prm.s n) h.hd0 h.hd0' (Nmax := 2 ^ n) h.hDmax (PrmB.Kf n)
    (fun i hi => PrmB.Kf_valid n hi) h.hL1 h.hη hν h.hK h.hK' (Prm.two_Q_le n p)
    (PrmB.RR n p) (fun i hi t => PrmB.RR_good n p hi t) (Prm.J n) le_rfl
  exact (hchain.mono h.hacc le_rfl).reindex (Prm.topEquiv n).symm

theorem n_le_K₁ (n p : ℕ) : n ≤ Prm.K₁ n p := by
  have h := Prm.ok n p
  have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) h.hK'
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1

/-- **The refined construction with its oracle bit** (discarded workspace). For every `n` and `p`
there is one oracle circuit `C` on `PrmB.width n p`-bit binary addresses (fixed gates, at most
`4680 n + 106` Boolean queries), a splitting of its register into the data register `Fin (2^n)`
and the workspace, and a clean workspace state `w₀`, such that for **every** unitary `U` on `n`
qubits and **every** input matrix `Uin` of dyadic entries `(a + b i)/2^{800(n+p+1)}` within
`2^{-800(n+p+1)}` of those of `U`, the channel of `C[PrmB.oracleBit n p Uin]` is within diamond
norm `2^{-p}` of `ρ ↦ U ρ U†`. The address width is at most
`K₁ + KW + ⌈log₂(8(J+1)+1)⌉ + n + w`. -/
theorem refined_synthesis_bit (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (PrmB.width n p + 1 - n)))
      (eR : ((Fin (PrmB.width n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (PrmB.width n p + 1 - n)))
      (C : OCirc (Fin (PrmB.width n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      PrmB.width n p ≤ Prm.K₁ n p + Prm.KW n p + Nat.clog 2 (8 * (Prm.J n + 1) + 1) + n +
        PrmB.w n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  have h := Prm.ok n p
  have hle : (1 / 2 : ℝ) ^ (p + 1) / 8 ≤ (1 / 2 : ℝ) ^ p / 4 := by
    rw [pow_succ]
    have : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
    nlinarith
  have hJ' := (refined_chain_top n p).mono hle le_rfl
  have hm : n ≤ Prm.K₁ n p + Prm.KW n p + addrW (Prm.J n) (2 ^ n) (PrmB.cRTop n p) + 1 := by
    have := n_le_K₁ n p; omega
  obtain ⟨w₀, eR, C, hCU, hCq, hcR, hC⟩ := topBit_of_levelSpecG hJ' hm
  have hW : addrW (Prm.J n) (2 ^ n) (PrmB.cRTop n p) ≤
      Nat.clog 2 (8 * (Prm.J n + 1) + 1) + n + PrmB.w n p := by
    have e1 := addrW_le (J := Prm.J n) (m := n) hcR
    rw [Nat.mul_comm (Prm.J n + 1) 8] at e1
    exact e1
  refine ⟨w₀, eR, C, hCU, hCq.le.trans (by have := h.hJ; omega), by
    show Prm.K₁ n p + Prm.KW n p + addrW (Prm.J n) (2 ^ n) (PrmB.cRTop n p) ≤ _
    omega, fun U Uin hU' => ?_⟩
  have hf := hC U (PrmB.qEval n p (Prm.inQC n p Uin))
    (PrmB.qEval_goodTop n p U (Prm.inQC n p Uin) hU')
  have e : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e] at hf
  exact hf

/-- **The refined construction with its oracle bit, clean workspace**. One oracle circuit on
`PrmB.width n p`-bit addresses with two extra qubits and at most `3 (4680 n + 106)` queries such
that, for every unitary `U` and every dyadic input `Uin` within `2^{-800(n+p+1)}` entrywise of that target `U`, with **the same** oracle
`PrmB.oracleBit n p Uin` as in `refined_synthesis_bit`:

* the circuit maps `ψ ⊗ |w₀⟩` to `(U ψ) ⊗ |w₀⟩` within `2^{-p}` in operator norm, and
* the joint channel on data and workspace is within diamond norm `2^{-p}` of
  `ρ ↦ (U ρ U†) ⊗ |w₀⟩⟨w₀|`.

The clean guarantee comes from the cleaning construction (`topBitClean_of_levelSpecG`:
attenuation by `1/2` with two Hadamard ancillas and one round of amplification). -/
theorem refined_synthesis_bit_clean (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (PrmB.width n p + 3 - n)))
      (eR : ((Fin (PrmB.width n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (PrmB.width n p + 3 - n)))
      (C : OCirc (Fin (PrmB.width n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  have h := Prm.ok n p
  have hm : n ≤ Prm.K₁ n p + Prm.KW n p + addrW (Prm.J n) (2 ^ n) (PrmB.cRTop n p) + 3 := by
    have := n_le_K₁ n p; omega
  obtain ⟨w₀, eR, C, hCU, hCq, hcR, hC⟩ := topBitClean_of_levelSpecG (refined_chain_top n p) hm
  refine ⟨w₀, eR, C, hCU, hCq.le.trans (by have := h.hJ; omega), fun U Uin hU' => ?_⟩
  have hf : ‖(C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
        basisEmb (fun u => (u, w₀)) -
      basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ (p + 1) / 8) :=
    hC U (PrmB.qEval n p (Prm.inQC n p Uin)) (PrmB.qEval_goodTop n p U (Prm.inQC n p Uin) hU')
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
  have hα : (1 / 2 : ℝ) ^ (p + 1) / 8 ≤ (1 / 2 : ℝ) ^ p / 8 := by
    rw [pow_succ]; nlinarith
  have hs2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinj : Function.Injective fun u : Fin (2 ^ n) => (u, w₀) := fun u u' h => by
    simpa using h
  refine ⟨hf.trans ?_, ?_⟩
  · calc 2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ (p + 1) / 8) = Real.sqrt 2 / 8 * (1 / 2) ^ p := by
          rw [pow_succ]; ring
      _ ≤ 1 * (1 / 2) ^ p := by gcongr; linarith
      _ = (1 / 2) ^ p := one_mul _
  · have hV1 : ‖(C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
        basisEmb (fun u => (u, w₀))‖ ≤ 1 :=
      norm_le_one_of_isometry (isometry_mul_basisEmb (WCirc.submatrix_equiv_mem_unitaryGroup
        (OCirc.eval_mem_unitaryGroup _ hCU) eR.symm) hinj)
    have hV2 : ‖basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ 1 :=
      norm_mul_le_of_norm_le_one (norm_le_one_of_isometry (basisEmb_isometry hinj))
        (norm_le_one_of_mem_unitaryGroup U.2)
    exact global_cleaning_channel hV1 hV2 hp0 hf hα

/-- **The rounded input works** for the refined oracle bit (discarded workspace). -/
theorem refined_synthesis_bit_round (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (PrmB.width n p + 1 - n)))
      (eR : ((Fin (PrmB.width n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (PrmB.width n p + 1 - n)))
      (C : OCirc (Fin (PrmB.width n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
        Channels.HasDiscardedWorkspaceError
          ((C.eval (PrmB.oracleBit n p fun i j =>
              DyC.round ((U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j))).submatrix
            eR.symm eR.symm * basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, _, hC⟩ := refined_synthesis_bit n p
  exact ⟨w₀, eR, C, hCU, hCq, fun U => hC U _ fun i j => DyC.norm_round_sub _⟩

/-- **The rounded input works with clean workspace** for the refined oracle bit. -/
theorem refined_synthesis_bit_clean_round (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (PrmB.width n p + 3 - n)))
      (eR : ((Fin (PrmB.width n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (PrmB.width n p + 3 - n)))
      (C : OCirc (Fin (PrmB.width n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
        ‖(C.eval (PrmB.oracleBit n p fun i j =>
              DyC.round ((U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j))).submatrix
              eR.symm eR.symm * basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (PrmB.oracleBit n p fun i j =>
              DyC.round ((U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j))).submatrix
              eR.symm eR.symm * basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hC⟩ := refined_synthesis_bit_clean n p
  exact ⟨w₀, eR, C, hCU, hCq, fun U => hC U _ fun i j => DyC.norm_round_sub _⟩

end Main

end Bin

end Refined

end LinearQuerySynthesis
