/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ChainProg

set_option autoImplicit false

/-!
# The sizes of the programs of the levels

* `selProg_size`: the program of the one-pass selection and the row permutation has size at most
  `200 (d + 1)³` for `d = k + s` and `s ≤ d`. Each of the `d` scan steps has `4s + 2` sums of
  length `s` and `8s² + 4` entries of constant size.
* `lvP_size`: the program of one level has size at most
  `604 (d + 1)³ + 38 s (2 + L m + e_*)`; the adapter copies are wires.
* **`chain_size`**: the chain of the levels `i, …, 1` has size at most the sum of these bounds over
  its levels, and its circuit at most `2 + 32 W²` times that many gates (`chain_gates`).
-/

namespace LinearQuerySynthesis

namespace Refined

open scoped Matrix.Norms.L2Operator

open SLC XC Exec CholE

namespace SelC

section Sizes

variable (k s e bs b W B : ℕ)

theorem sumE_size_le {t : ℕ → WExp} {c : ℕ} (h : ∀ l, (t l).size ≤ c) (n : ℕ) :
    (ChildC.sumE t n).size ≤ 1 + n * (c + 1) := by
  rw [ChildC.size_sumE]
  have : ∑ l ∈ Finset.range n, ((t l).size + 1) ≤ ∑ _l ∈ Finset.range n, (c + 1) :=
    Finset.sum_le_sum fun l _ => by have := h l; omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  omega

theorem yEnt_size (p : ℕ) : (yEnt k s e bs p).size = 5 := by
  unfold yEnt yE; split_ifs <;> rfl

theorem r0Ent_size (p : ℕ) : (r0Ent s b p).size ≤ 1 := by
  unfold r0Ent; split_ifs <;> simp [XE.size, WExp.size]

theorem pairE_size (u a j t : ℕ) : (pairE k s B u a j t).size ≤ 4 := by
  unfold pairE; split_ifs <;> simp [XE.size, WExp.size]

/-- The size bound of a slot of a scan step. -/
def slotB (s q : ℕ) : ℕ := if q < 4 * s + 2 then 4 * s + 1 else 5

theorem slotE_size (u q : ℕ) : (slotE k s bs b W B u q).size ≤ slotB s q := by
  unfold slotE slotB
  split_ifs <;> first
    | omega
    | (simp only [XE.size]; rw [ChildC.size_sumE_three _ (fun _ => rfl)])
    | (simp [XE.size, WExp.size]; done)
    | (have := pairE_size k s B u ((q - (4 * s + 6)) / 8 / s) ((q - (4 * s + 6)) / 8 % s)
        ((q - (4 * s + 6)) % 8); omega)

theorem cntE_size (u t : ℕ) : (cntE k s W u t).size ≤ 9 := by
  unfold cntE; split_ifs <;> simp [XE.size, WExp.size]

theorem indEnt_size (q : ℕ) : (indEnt k s W q).size = 9 := by
  unfold indEnt; rfl

theorem outEnt_size (q : ℕ) : (outEnt k s q).size ≤ 1 + (k + s) * 2 := by
  unfold outEnt
  split_ifs
  · exact sumE_size_le (c := 1) (fun _ => le_rfl) _
  · exact sumE_size_le (c := 1) (fun _ => le_rfl) _

theorem sum_mod_range (g : ℕ → ℕ) (n : ℕ) : ∀ d : ℕ,
    ∑ p ∈ Finset.range (d * n), g (p % n) = d * ∑ q ∈ Finset.range n, g q
  | 0 => by simp
  | d + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, sum_mod_range g n d, Nat.succ_mul]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_range] at hq
    rw [Nat.add_comm (d * n) q, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

theorem slotB_sum : ∑ q ∈ Finset.range (SS s), slotB s q = (4 * s + 2) * (4 * s + 1) +
    (8 * (s * s) + 4) * 5 := by
  rw [show SS s = (4 * s + 2) + (8 * (s * s) + 4) by unfold SS; ring, Finset.sum_range_add]
  congr 1
  · rw [Finset.sum_congr rfl fun q hq => (show slotB s q = 4 * s + 1 by
      rw [Finset.mem_range] at hq; unfold slotB; rw [ite_eq_left hq])]
    simp [Nat.mul_comm]
  · rw [Finset.sum_congr rfl fun q _ => (show slotB s (4 * s + 2 + q) = 5 by
      unfold slotB; rw [ite_eq_right (by omega)])]
    simp

/-- **The size of the selection program** is cubic: at most `200 (d + 1)³` for `s ≤ d`. -/
theorem selProg_size (hs : s ≤ k + s) :
    xletsSize (selProg k s e bs b W B) ≤ 200 * (k + s + 1) ^ 3 := by
  unfold selProg
  simp only [xletsSize_append, xletsSize_ofFn]
  set d := k + s with hd
  have h1 : ∑ p : Fin (2 * (d * s)), (yEnt k s e bs p).size = 10 * (d * s) := by
    simp only [yEnt_size, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have h2 : ∑ p : Fin (2 * (s * s)), (r0Ent s b p).size ≤ 2 * (s * s) := by
    calc _ ≤ ∑ _p : Fin (2 * (s * s)), 1 := Finset.sum_le_sum fun p _ => r0Ent_size s b p
      _ = _ := by simp
  have h3 : ∑ p : Fin (d * SS s), (stepEnt k s bs b W B p).size ≤
      d * ((4 * s + 2) * (4 * s + 1) + (8 * (s * s) + 4) * 5) := by
    calc _ ≤ ∑ p : Fin (d * SS s), slotB s (p % SS s) :=
          Finset.sum_le_sum fun p _ => slotE_size k s bs b W B _ _
      _ = ∑ p ∈ Finset.range (d * SS s), slotB s (p % SS s) :=
          Fin.sum_univ_eq_sum_range (fun p => slotB s (p % SS s)) _
      _ = _ := by rw [sum_mod_range, slotB_sum]
  have h4 : ∑ p : Fin (5 * d), (cntEnt k s W p).size ≤ 9 * (5 * d) := by
    calc _ ≤ ∑ _p : Fin (5 * d), 9 := Finset.sum_le_sum fun p _ => cntE_size k s W _ _
      _ = _ := by simp [Nat.mul_comm]
  have h5 : ∑ p : Fin (d * d), (indEnt k s W p).size = 9 * (d * d) := by
    simp only [indEnt_size, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have h6 : ∑ p : Fin (2 * (d * d)), (outEnt k s p).size ≤ 2 * (d * d) * (1 + d * 2) := by
    calc _ ≤ ∑ _p : Fin (2 * (d * d)), (1 + d * 2) :=
          Finset.sum_le_sum fun p _ => outEnt_size k s _
      _ = _ := by simp [Nat.mul_comm]
  have hsd : s ≤ d := hs
  have hc1 : d * s ≤ (d + 1) ^ 3 := by
    calc d * s ≤ (d + 1) * (d + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (d + 1) * (d + 1) * (d + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (d + 1) ^ 3 := by ring
  have hc2 : s * s ≤ (d + 1) ^ 3 := le_trans (Nat.mul_le_mul_right _ hsd) hc1
  have hc3 : d * (s * s) ≤ (d + 1) ^ 3 := by
    calc d * (s * s) ≤ (d + 1) * ((d + 1) * (d + 1)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = (d + 1) ^ 3 := by ring
  have hc4 : d ≤ (d + 1) ^ 3 := by
    calc d ≤ d + 1 := by omega
      _ ≤ (d + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hc5 : d * d ≤ (d + 1) ^ 3 := by
    calc d * d ≤ (d + 1) * (d + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (d + 1) * (d + 1) * (d + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (d + 1) ^ 3 := by ring
  have hc6 : d * d * d ≤ (d + 1) ^ 3 := by
    calc d * d * d ≤ (d + 1) * (d + 1) * (d + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = (d + 1) ^ 3 := by ring
  have hds : d * s ≤ d * d := Nat.mul_le_mul_left _ hsd
  have hdss : d * (s * s) = d * s * s := by ring
  have e3 : d * ((4 * s + 2) * (4 * s + 1) + (8 * (s * s) + 4) * 5) =
      56 * (d * (s * s)) + 12 * (d * s) + 22 * d := by ring
  have e6 : 2 * (d * d) * (1 + d * 2) = 2 * (d * d) + 4 * (d * d * d) := by ring
  omega

end Sizes

end SelC

namespace LevelC

variable {𝔽 : Type*} [Field 𝔽]

theorem adEnt_size (k s nZ p : ℕ) : (adEnt k s nZ p).size = 0 := by
  unfold adEnt; split_ifs <;> rfl

/-- **The size of the program of one level**: at most `604 (d + 1)³ + 38 s (2 + L m + e_*)`. -/
theorem lvP_size (k s L m t e W : ℕ) (Kc : Bin.Code 𝔽 s m) :
    xletsSize (lvP k s L m t e W Kc) ≤
      604 * (k + s + 1) ^ 3 + 38 * s * (1 + L * m + estar L + 1) := by
  unfold lvP lvProg
  rw [xletsSize_append, xletsSize_append, xletsSize_map_shift, xletsSize_map_shift,
    xletsSize_ofFn]
  have h1 := SelC.selProg_size k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) W
    (SelC.selB k s) (by omega)
  have h2 := StageC.stProg_size (k := k) (s := s) (nZ := 1 + L * m) (K := estar L)
    (q := phaseBits s (estar L) t) (a := PhaseC.codeCoef (L := L) Kc)
    (wr := PhaseC.rootRe (phaseBits s (estar L) t) (estar L))
    (wi := PhaseC.rootIm (phaseBits s (estar L) t) (estar L)) (e := e) (f := cholBits k s t)
    (b := stepBits k s t) (w := W)
  simp only [adEnt_size, Finset.sum_const_zero]
  unfold selPL stPL
  omega

end LevelC

namespace ChainC

variable {𝔽 : Type*} [Field 𝔽]

/-- **The size of the chain**: at most the sum over its levels of the bound of `lvP_size`. -/
theorem chain_size (L m d₀ W Dτ : ℕ) (s : ℕ → ℕ) (Kf : (s : ℕ) → Bin.Code 𝔽 s m) (eS : ℕ → ℕ)
    (i : ℕ) :
    xletsSize (chP L m d₀ W Dτ s Kf eS i) ≤
      ∑ l ∈ Finset.range i, (604 * (dimR d₀ s (l + 1) + 1) ^ 3 +
        38 * s (l + 1) * (1 + L * m + estar L + 1)) := by
  rw [chP_size]
  exact Finset.sum_le_sum fun l _ => LevelC.lvP_size _ _ _ _ _ _ _ _

/-- **The gates of the circuit of the chain**: under the hypotheses of `chain_circuit`, at most
`2 + 32 W² ∑_l (604 (d_{l+1} + 1)³ + 38 s_{l+1} (2 + L m + e_*))`. -/
theorem chain_gates [DecidableEq 𝔽] {L m d₀ W Dτ : ℕ} {s : ℕ → ℕ} {Kf : (s : ℕ) → Bin.Code 𝔽 s m}
    {eS : ℕ → ℕ} {τ₀ : ℝ} (hτ₀ : τ₀ = (1 / 2 : ℝ) ^ Dτ) (hτ1 : τ₀ ≤ 1 / 16)
    (zs : ℕ → BGrid L m) (i : ℕ)
    (hstep : ∀ l < i + 1, 256 ≤ dimR d₀ s (l + 1) ∧ s (l + 1) = dimR d₀ s (l + 1) / 128)
    (heS : ∀ l < i + 1, eS l = stepBits (dimR d₀ s l) (s (l + 1)) (Dτ + 5 * (l + 1)))
    (hW : ∀ l < i + 1, LvW L m d₀ W Dτ s eS l) (U : Mat d₀ s (i + 1))
    (hden : ∀ x y, DenC (2 ^ eS (i + 1)) (U x y))
    (Uc : Matrix (Fin (dimR d₀ s (i + 1))) (Fin (dimR d₀ s (i + 1))) ℂ)
    (hUc : Uc ∈ Matrix.unitaryGroup (Fin (dimR d₀ s (i + 1))) ℂ)
    (hUe : ‖cm U - Uc‖ ≤ τ₀ * (1 / 17) ^ (i + 1)) :
    (chCirc L m d₀ W Dτ s Kf eS (i + 1)).length ≤ 2 + 32 * W ^ 2 *
      ∑ l ∈ Finset.range (i + 1), (604 * (dimR d₀ s (l + 1) + 1) ^ 3 +
        38 * s (l + 1) * (1 + L * m + estar L + 1)) :=
  (chain_circuit hτ₀ hτ1 zs i hstep heS hW U hden Uc hUc hUe).2.1.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (chain_size L m d₀ W Dτ s Kf eS (i + 1))) _)

end ChainC

end Refined

end LinearQuerySynthesis
