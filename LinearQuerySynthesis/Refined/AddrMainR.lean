/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrMainC
import LinearQuerySynthesis.Refined.RowStageR

set_option autoImplicit false

/-!
# The raw-address circuit of the refined oracle, at every address

The circuit `AddrM.oracleCircC` (first, terminal and column stages) followed by the erasure stage
`AddrR.circR` (word length `W_R`), whose input words are read from the words of the first stage,
and a final `XOR` of the output bits.

* `AddrM.oracleCircR`; **`oracleCircR_eval`**: its output is the sum of the parities of the four
  stages;
* **`oracleCircR_bit`**: for every admissible Gaussian-dyadic input matrix `U_in` (within
  `2^{-800(n+p+1)}` of a unitary) the circuit computes `PrmB.oracleBit n p U_in` at **every**
  address: the addresses that are not lookup sites, the sites of level `0`, and the column,
  erasure and permutation sites of every level `1 ≤ l ≤ J`;
* `oracleCircR_gates`: the number of gates, in terms of the word lengths and the sizes of the four
  word programs.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrM

open SLC XC Exec Bin AddrP

section Sources

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

/-- **Every input word of the erasure stage reads a variable of the first stage.** -/
theorem srcR_lt {q : ℕ} (hq : q < AddrR.nIn n p) :
    AddrR.srcR n p q < AddrP.nIn n p + (AddrP.prog n p (AddrP.Mtop n p Uin)).length := by
  have hc := AddrC.chain_le (n := n) (p := p)
  have hoV : AddrP.oV n p + AddrP.AN n p < AddrP.oA n p := by unfold AddrP.oA; omega
  have hKM : AddrR.KMr n p ≤ AddrP.nIn n p := by
    show Prm.K₁ n p + Prm.KW n p ≤ AddrP.KM n p + AddrP.AN n p; unfold AddrP.KM; omega
  have hFD := AddrP.FD_eq n p
  have hdg : ∀ f, f < AddrP.FD n p → AddrP.dg n p f < AddrP.oV n p := fun f hf => AddrP.dg_lt n p hf
  have hlen := AddrM.prog_len n p Uin
  unfold AddrR.srcR
  split_ifs with h1 h2 h3 h4
  · omega
  · omega
  · have := hdg (AddrP.fU n p + 2) (by omega); omega
  · have := hdg (AddrP.fU n p + 1) (by omega); omega
  · have hnB : 0 < AddrR.nB n p := by unfold AddrR.nB; omega
    have hiJ : (q - (AddrR.KMr n p + 3)) / AddrR.nB n p < Prm.J n := by
      have : q - (AddrR.KMr n p + 3) < AddrR.nB n p * Prm.J n := by
        unfold AddrR.nIn AddrR.iB at hq; rw [Nat.mul_comm]; omega
      exact Nat.div_lt_of_lt_mul this
    have hj : ∀ j, j < Prm.L n p * fieldDeg n + 16 →
        AddrP.dg n p (AddrP.lbase n p ((q - (AddrR.KMr n p + 3)) / AddrR.nB n p + 1) + j) <
          AddrP.oV n p := fun j hj => hdg _ (AddrC.dg_enc hiJ hj)
    unfold AddrR.srcL
    split_ifs
    · have := hj 2 (by omega); omega
    · have := hj 5 (by omega); omega
    · have := hj 12 (by omega); omega
    · have := hj 13 (by omega); omega
    · have := hj (AddrP.gq n p ((q - (AddrR.KMr n p + 3)) % AddrR.nB n p - 4))
        (AddrP.gq_lt n p _)
      omega

end Sources

section Row

variable (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))

/-- The first wire after the column stage. -/
noncomputable abbrev base4 : ℕ := base3 n p Uin + (AddrC.circC n p).length + 1

/-- The renumbering of the erasure stage. -/
noncomputable def relR : ℕ → ℕ :=
  relocS (srcW n p Uin (AddrR.srcR n p) (AddrR.WR n p)) (AddrR.nIn n p * AddrR.WR n p)
    (base4 n p Uin)

/-- The output wire of the erasure stage (word circuit). -/
noncomputable def outR2 : ℕ := (AddrR.outWR n p (AddrR.outR n p)).headD 0

/-- **The raw-address circuit of the refined oracle**: the first, terminal, column and erasure
stages, with the dyadic input matrix hard-wired. -/
noncomputable def oracleCircR : BCirc (PrmB.width n p) where
  gates := (oracleCircC n p Uin).gates ++
    ((AddrR.circR n p).map (Gt.reloc (relR n p Uin)) ++
      [Gt.xor (oracleCircC n p Uin).out (relR n p Uin (outR2 n p))])
  out := base4 n p Uin + (AddrR.circR n p).length

end Row

section RowCorrect

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

theorem circC_len : PrmB.width n p + (oracleCircC n p Uin).gates.length = base4 n p Uin := by
  have := circT_len (n := n) (p := p) (Uin := Uin)
  simp only [oracleCircC, List.length_append, List.length_map, List.length_singleton]
  unfold base4; omega

/-- **The output of the circuit** is the sum of the parities of the four stages. -/
theorem oracleCircR_eval (hA : Adm n p Uin) :
    (oracleCircR n p Uin).eval a =
      (oracleCircC n p Uin).eval a + ((AddrR.GR n p Uin a (AddrR.outR n p) : ℤ) : ZMod 2) := by
  obtain ⟨t1, t2, t3, -⟩ := AddrR.stage_circuitR a hA
  have hWR : 1 ≤ AddrR.WR n p := by have := AddrR.WR_ge n p; omega
  set wC : ℕ → ZMod 2 := run (fun t => if h : t < PrmB.width n p then a ⟨t, h⟩ else 0)
    (PrmB.width n p) (oracleCircC n p Uin).gates with hwC
  have hwC1 : ∀ t < base2 n p Uin, wC t = w1run n p Uin a t := by
    intro t ht
    rw [hwC]
    show run _ _ (((oracleCirc n p Uin).gates ++ _) ++ _) t = _
    rw [List.append_assoc, run_append, run_lt _ _ _ (by unfold base2 at ht; omega)]
    rfl
  have hcomp := compose_C1' a hA t1 (AddrR.GR n p Uin a) (AddrR.srcR n p)
    (fun k hk => srcR_lt hk) (fun k hk => AddrR.GR_inp a hk) wC (base4 n p Uin)
    (by unfold base4 base3; omega) hwC1
  have hout2 : AddrR.outR n p < AddrR.nIn n p + (AddrR.progR n p).length := by
    rw [AddrR.progR_length]; omega
  have hmem : outR2 n p < AddrR.nIn n p * AddrR.WR n p + (AddrR.circR n p).length := by
    obtain ⟨hlen, -⟩ := t2 _ hout2
    have hne : AddrR.outWR n p (AddrR.outR n p) ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; omega
    have := t3 _ hout2 (outR2 n p) (by
      unfold outR2
      cases h : AddrR.outWR n p (AddrR.outR n p) with
      | nil => exact absurd h hne
      | cons x xs => simp)
    exact this
  have hCout : (oracleCircC n p Uin).out < base4 n p Uin := by
    show base3 n p Uin + (AddrC.circC n p).length < _
    unfold base4; omega
  unfold BCirc.eval oracleCircR
  simp only []
  rw [run_append, circC_len, ← hwC, run_append, List.length_map]
  show run (run wC (base4 n p Uin) ((AddrR.circR n p).map (Gt.reloc (relR n p Uin))))
    (base4 n p Uin + (AddrR.circR n p).length) _ (base4 n p Uin + (AddrR.circR n p).length) = _
  rw [run_cons_self]
  simp only [Gt.val]
  rw [run_lt _ _ _ hCout]
  congr 1
  · unfold relR
    rw [hcomp _ hmem]
    exact AddrP.bit_of_holds (t2 _ hout2) hWR

/-- **The raw-address circuit computes the refined oracle bit at every address.** For every
admissible input matrix `U_in` and every address `a` (mask bits and register number), the circuit
`oracleCircR n p U_in` outputs `PrmB.oracleBit n p U_in a`. -/
theorem oracleCircR_bit (hA : Adm n p Uin) :
    (oracleCircR n p Uin).eval a = PrmB.oracleBit n p Uin a := by
  rw [oracleCircR_eval a hA]
  by_cases hrow : 8 ≤ τv n p a ∧ τv n p a < (Prm.J n + 1) * 8 ∧
      (τv n p a % 8 = 2 ∨ τv n p a % 8 = 3)
  · -- the erasure sites
    obtain ⟨h1, h2, h3⟩ := hrow
    obtain ⟨hj, hk⟩ := digits_of_tag a h2
    obtain ⟨i, hi⟩ : ∃ i, τv n p a / 8 = i + 1 := ⟨τv n p a / 8 - 1, by omega⟩
    have hcz : ¬ (τv n p a < (Prm.J n + 1) * 8 ∧ 1 ≤ jdv n p a ∧
        (kdv n p a = 0 ∨ kdv n p a = 1 ∨ kdv n p a = 4 ∨ kdv n p a = 5)) := by
      rintro ⟨-, -, h⟩
      rw [hk] at h
      omega
    rw [oracleCircC_eval a hA, oracleCircT_eval a hA,
      c1_kind a hA (by rw [hk]; omega) (by rw [hk]; omega),
      AddrT.term_zero a hA (by omega), AddrC.col_zero a hA hcz, Int.cast_zero, zero_add, zero_add,
      zero_add]
    have hc : (⟨τv n p a % 8, Nat.mod_lt _ (by norm_num)⟩ : Fin 8) = 2 ∨
        (⟨τv n p a % 8, Nat.mod_lt _ (by norm_num)⟩ : Fin 8) = 3 := by
      rcases h3 with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    exact (AddrR.row_bit a hA (i := i) (by omega) hc
      (by show τv n p a = 8 * (i + 1) + τv n p a % 8; omega)).symm
  · -- the other sites
    have hz : ¬ (τv n p a < (Prm.J n + 1) * 8 ∧ 1 ≤ jdv n p a ∧
        (kdv n p a = 2 ∨ kdv n p a = 3)) := by
      rintro ⟨h1, h2, h3⟩
      obtain ⟨hj, hk⟩ := digits_of_tag a h1
      rw [hj] at h2
      rw [hk] at h3
      exact hrow ⟨by omega, h1, h3⟩
    rw [AddrR.row_zero a hA hz, Int.cast_zero, add_zero]
    exact oracleCircC_bit a hA hrow

/-- The number of gates of the raw-address circuit. -/
theorem oracleCircR_gates (hA : Adm n p Uin) :
    (oracleCircR n p Uin).gates.length ≤
      2 + 32 * PrmB.Wh n p ^ 2 * xletsSize (prog n p (Mtop n p Uin)) +
        (2 + 32 * AddrT.WT n p ^ 2 * xletsSize (AddrT.progT n p)) + 1 +
        (2 + 32 * AddrC.WC n p ^ 2 * xletsSize (AddrC.progC n p)) + 1 +
        (2 + 32 * AddrR.WR n p ^ 2 * xletsSize (AddrR.progR n p)) + 1 := by
  have h1 := oracleCircC_gates hA
  obtain ⟨a'⟩ : Nonempty (Fin (PrmB.width n p) → ZMod 2) := ⟨fun _ => 0⟩
  have h2 := (AddrR.stage_circuitR a' hA).2.2.2
  simp only [oracleCircR, List.length_append, List.length_map, List.length_singleton]
  omega

end RowCorrect

end AddrM

/-- **The refined Boolean oracle as one explicit circuit.** For every `n`, `p` and every admissible
Gaussian-dyadic input matrix `U_in`, the circuit `AddrM.oracleCircR n p U_in` (the matrix
hard-wired as constants of the first stage) computes the refined oracle bit at every address:
`eval C a = PrmB.oracleBit n p U_in a` for every bit string `a`. -/
theorem refined_oracle_circuit (n p : ℕ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hA : AddrP.Adm n p Uin) (a : Fin (Bin.PrmB.width n p) → ZMod 2) :
    (AddrM.oracleCircR n p Uin).eval a = Bin.PrmB.oracleBit n p Uin a :=
  AddrM.oracleCircR_bit a hA

end Refined

end LinearQuerySynthesis
