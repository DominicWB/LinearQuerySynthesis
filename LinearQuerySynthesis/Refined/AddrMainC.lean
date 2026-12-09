/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrMainT
import LinearQuerySynthesis.Refined.ColStageR

set_option autoImplicit false

/-!
# The raw-address circuit with the terminal and the column stages

The circuit `AddrM.oracleCircT` (first stage and terminal stage) followed by the column stage
`AddrC.circC` (word length `W_C`), whose input words are read from the words of the first stage,
and a final `XOR` of the output bits.

* `compose_C1'`: a stage read from the first stage may be appended after further gates;
* `AddrM.oracleCircC`; **`oracleCircC_eval`**: its output is the sum of the parities of the three
  stages;
* **`oracleCircC_bit`**: it computes `PrmB.oracleBit` at **every address that is not an erasure
  site** `(l, 2)`, `(l, 3)` of a level `1 ≤ l ≤ J`: the addresses that are not lookup sites, the
  sites of level `0`, and the column and permutation sites of every level.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrM

open SLC XC Exec Bin AddrP

section C1

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- **A stage read from the first stage, after further gates.** A word circuit whose input word
`k` is the value of variable `srcV k` of the first stage, appended at a base above the first stage
to wires that agree with those of the first stage below its end, holds on wire `relocS t` the value
of wire `t` of its word circuit. -/
theorem compose_C1' (hA : Adm n p Uin) {W nIn₂ : ℕ} {gs : List Gt} (hwf : WF (nIn₂ * W) gs)
    (F : ℕ → ℤ) (srcV : ℕ → ℕ)
    (hsrcV : ∀ k < nIn₂, srcV k < nIn n p + (prog n p (Mtop n p Uin)).length)
    (hF : ∀ k < nIn₂, F k = G n p Uin a (srcV k)) (w : ℕ → ZMod 2) (base : ℕ)
    (hbase : base2 n p Uin ≤ base) (hw : ∀ t < base2 n p Uin, w t = w1run n p Uin a t) :
    ∀ t < nIn₂ * W + gs.length,
      run w base (gs.map (Gt.reloc (relocS (srcW n p Uin srcV W) (nIn₂ * W) base)))
          (relocS (srcW n p Uin srcV W) (nIn₂ * W) base t) =
        run (inBits W nIn₂ F) (nIn₂ * W) gs t := by
  have hW1 := Wh_pos (n := n) (p := p)
  have hkey : ∀ t < nIn₂ * W, w (srcW n p Uin srcV W t) = inBits W nIn₂ F t ∧
      srcW n p Uin srcV W t < base := by
    intro t ht
    have hW : 0 < W := by
      rcases Nat.eq_zero_or_pos W with h | h
      · rw [h, Nat.mul_zero] at ht; omega
      · exact h
    have hk : t / W < nIn₂ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
    have hb : min (t % W) (PrmB.Wh n p - 1) < PrmB.Wh n p := by omega
    obtain ⟨h1, h2⟩ := c1_bit a hA (hsrcV _ hk) hb
    refine ⟨?_, lt_of_lt_of_le (by unfold srcW; exact h2) hbase⟩
    rw [hw _ (by unfold srcW; exact h2)]
    unfold srcW
    have hbits : inBits W nIn₂ F t =
        (((F (t / W) % 2 ^ W).toNat / 2 ^ (t % W) % 2 : ℕ) : ZMod 2) := by
      unfold inBits; rw [ite_eq_left ht]
    rw [hbits, hF _ hk, bit_ext hW1 (G_range a hA (hsrcV _ hk)) (Nat.mod_lt _ hW), ← h1,
      ZMod.natCast_zmod_val]
  exact run_compose hwf w base (srcW n p Uin srcV W) (fun t ht => (hkey t ht).2) F
    (fun t ht => (hkey t ht).1)

end C1

section Column

variable (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))

/-- The first wire after the terminal stage. -/
noncomputable abbrev base3 : ℕ := base2 n p Uin + (AddrT.circT n p).length + 1

/-- The renumbering of the column stage. -/
noncomputable def relC : ℕ → ℕ :=
  relocS (srcW n p Uin (AddrC.srcC n p) (AddrC.WC n p)) (AddrC.nC n p * AddrC.WC n p) (base3 n p Uin)

/-- The output wire of the column stage (word circuit). -/
noncomputable def outC2 : ℕ := (AddrC.outWC n p (AddrC.outC n p)).headD 0

/-- **The raw-address circuit with the terminal and the column stages.** -/
noncomputable def oracleCircC : BCirc (PrmB.width n p) where
  gates := (oracleCircT n p Uin).gates ++
    ((AddrC.circC n p).map (Gt.reloc (relC n p Uin)) ++
      [Gt.xor (oracleCircT n p Uin).out (relC n p Uin (outC2 n p))])
  out := base3 n p Uin + (AddrC.circC n p).length

end Column

section ColumnCorrect

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

theorem circT_len : PrmB.width n p + (oracleCircT n p Uin).gates.length = base3 n p Uin := by
  simp only [oracleCircT, List.length_append, List.length_map, List.length_singleton]
  unfold base3 base2; omega

/-- **The output of the circuit** is the sum of the parities of the three stages. -/
theorem oracleCircC_eval (hA : Adm n p Uin) :
    (oracleCircC n p Uin).eval a =
      (oracleCircT n p Uin).eval a + ((AddrC.GC n p Uin a (AddrC.outC n p) : ℤ) : ZMod 2) := by
  obtain ⟨t1, t2, t3, -⟩ := AddrC.stage_circuitC a hA
  have hWC : 1 ≤ AddrC.WC n p := by have := AddrC.WC_ge n p; omega
  set wT : ℕ → ZMod 2 := run (fun t => if h : t < PrmB.width n p then a ⟨t, h⟩ else 0)
    (PrmB.width n p) (oracleCircT n p Uin).gates with hwT
  have hwT1 : ∀ t < base2 n p Uin, wT t = w1run n p Uin a t := by
    intro t ht
    rw [hwT]
    show run _ _ ((oracleCirc n p Uin).gates ++ _) t = _
    rw [run_append, run_lt _ _ _ (by unfold base2 at ht; omega)]
    rfl
  have hcomp := compose_C1' a hA t1 (AddrC.GC n p Uin a) (AddrC.srcC n p)
    (fun k hk => AddrC.srcC_lt hk) (fun k hk => AddrC.GC_inp a hk) wT (base3 n p Uin)
    (by unfold base3; omega) hwT1
  have hout2 : AddrC.outC n p < AddrC.nC n p + (AddrC.progC n p).length := by
    rw [AddrC.progC_length]; omega
  have hmem : outC2 n p < AddrC.nC n p * AddrC.WC n p + (AddrC.circC n p).length := by
    obtain ⟨hlen, -⟩ := t2 _ hout2
    have hne : AddrC.outWC n p (AddrC.outC n p) ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; omega
    have := t3 _ hout2 (outC2 n p) (by
      unfold outC2
      cases h : AddrC.outWC n p (AddrC.outC n p) with
      | nil => exact absurd h hne
      | cons x xs => simp)
    exact this
  have hTout : (oracleCircT n p Uin).out < base3 n p Uin := by
    show base2 n p Uin + (AddrT.circT n p).length < _
    unfold base3; omega
  unfold BCirc.eval oracleCircC
  simp only []
  rw [run_append, circT_len, ← hwT, run_append, List.length_map]
  show run (run wT (base3 n p Uin) ((AddrC.circC n p).map (Gt.reloc (relC n p Uin))))
    (base3 n p Uin + (AddrC.circC n p).length) _ (base3 n p Uin + (AddrC.circC n p).length) = _
  rw [run_cons_self]
  simp only [Gt.val]
  rw [run_lt _ _ _ hTout]
  congr 1
  · unfold relC
    rw [hcomp _ hmem]
    exact AddrP.bit_of_holds (t2 _ hout2) hWC

/-- At the tags whose kind digit is not `6` or `7` the first stage outputs `0`. -/
theorem c1_kind (hA : Adm n p Uin) (h6 : kdv n p a ≠ 6) (h7 : kdv n p a ≠ 7) :
    G n p Uin a (outPos n p) = 0 := by
  rw [out_eq a hA]
  have hsum : ∑ i ∈ Finset.range (Prm.J n), (if (jdv n p a : ℤ) = (i + 1 : ℕ) then (1 : ℤ) else 0) *
      ((if (kdv n p a : ℤ) = 6 then 1 else 0) * G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 3)) +
        (if (kdv n p a : ℤ) = 7 then 1 else 0) *
          G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 4))) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [ite_eq_right (show ¬ ((kdv n p a : ℤ) = 6) by omega),
        ite_eq_right (show ¬ ((kdv n p a : ℤ) = 7) by omega)]
      ring
  rw [hsum, mul_zero]

/-- **The circuit with the terminal and the column stages computes the refined oracle bit** at
every address that is not an erasure site `(l, 2)`, `(l, 3)` of a level `1 ≤ l ≤ J`. -/
theorem oracleCircC_bit (hA : Adm n p Uin)
    (hcase : ¬ (8 ≤ τv n p a ∧ τv n p a < (Prm.J n + 1) * 8 ∧
      (τv n p a % 8 = 2 ∨ τv n p a % 8 = 3))) :
    (oracleCircC n p Uin).eval a = PrmB.oracleBit n p Uin a := by
  rw [oracleCircC_eval a hA]
  by_cases hcol : 8 ≤ τv n p a ∧ τv n p a < (Prm.J n + 1) * 8 ∧
      (τv n p a % 8 = 0 ∨ τv n p a % 8 = 1 ∨ τv n p a % 8 = 4 ∨ τv n p a % 8 = 5)
  · -- the column sites
    obtain ⟨h1, h2, h3⟩ := hcol
    obtain ⟨hj, hk⟩ := digits_of_tag a h2
    obtain ⟨i, hi⟩ : ∃ i, τv n p a / 8 = i + 1 := ⟨τv n p a / 8 - 1, by omega⟩
    rw [oracleCircT_eval a hA, c1_kind a hA (by rw [hk]; omega) (by rw [hk]; omega),
      AddrT.term_zero a hA (by omega), Int.cast_zero, zero_add, zero_add]
    have hc : (⟨τv n p a % 8, Nat.mod_lt _ (by norm_num)⟩ : Fin 8) = 0 ∨
        (⟨τv n p a % 8, Nat.mod_lt _ (by norm_num)⟩ : Fin 8) = 1 ∨
        (⟨τv n p a % 8, Nat.mod_lt _ (by norm_num)⟩ : Fin 8) = 4 ∨
        (⟨τv n p a % 8, Nat.mod_lt _ (by norm_num)⟩ : Fin 8) = 5 := by
      rcases h3 with h | h | h | h
      · left; exact Fin.ext h
      · right; left; exact Fin.ext h
      · right; right; left; exact Fin.ext h
      · right; right; right; exact Fin.ext h
    exact (AddrC.col_bit a hA (i := i) (by omega) hc
      (by show τv n p a = 8 * (i + 1) + τv n p a % 8; omega)).symm
  · -- the other sites
    have hz : ¬ (τv n p a < (Prm.J n + 1) * 8 ∧ 1 ≤ jdv n p a ∧
        (kdv n p a = 0 ∨ kdv n p a = 1 ∨ kdv n p a = 4 ∨ kdv n p a = 5)) := by
      rintro ⟨h1, h2, h3⟩
      obtain ⟨hj, hk⟩ := digits_of_tag a h1
      rw [hj] at h2
      rw [hk] at h3
      exact hcol ⟨by omega, h1, h3⟩
    rw [AddrC.col_zero a hA hz, Int.cast_zero, add_zero]
    apply oracleCircT_bit a hA
    omega

/-- The number of gates of the circuit with the terminal and the column stages. -/
theorem oracleCircC_gates (hA : Adm n p Uin) :
    (oracleCircC n p Uin).gates.length ≤
      2 + 32 * PrmB.Wh n p ^ 2 * xletsSize (prog n p (Mtop n p Uin)) +
        (2 + 32 * AddrT.WT n p ^ 2 * xletsSize (AddrT.progT n p)) + 1 +
        (2 + 32 * AddrC.WC n p ^ 2 * xletsSize (AddrC.progC n p)) + 1 := by
  have h1 := oracleCircT_gates hA
  obtain ⟨a'⟩ : Nonempty (Fin (PrmB.width n p) → ZMod 2) := ⟨fun _ => 0⟩
  have h2 := (AddrC.stage_circuitC a' hA).2.2.2
  simp only [oracleCircC, List.length_append, List.length_map, List.length_singleton]
  omega

end ColumnCorrect

end AddrM

end Refined

end LinearQuerySynthesis
