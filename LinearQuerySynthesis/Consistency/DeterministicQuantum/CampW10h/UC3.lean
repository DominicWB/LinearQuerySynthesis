import LinearQuerySynthesis.Consistency.Generation.Camp.W12h.UC3
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements

/-! Supporting definitions and lemmas (`sum_range_mul_mod`, `gSz`, `adEnt_size`, `sum_gSz`, `adP_size_eq`). -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace UC3

open SLC SLC.WExp XC Exec Bin ChainC

/-! ### Sums over blocks -/

/-- A sum over `J` blocks of length `k` of a function of the position in the block. -/
theorem sum_range_mul_mod (g : ℕ → ℕ) (k : ℕ) :
    ∀ J, ∑ q ∈ Finset.range (J * k), g (q % k) = J * ∑ t ∈ Finset.range k, g t
  | 0 => by simp
  | J + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul_mod g k J, Nat.succ_mul]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

export _root_.LinearQuerySynthesis.Refined.UC3W12h (sum_range_mul_div)

/-! ### The inputs of the chain of the first stage -/

section AdP

variable (n p r : ℕ)

/-- The size of the entry of grid word `t` of a level: a bit field of `e_*` bits (`t = 0`) or of
`e_{u+1}` bits, `u = ⌊(t - 1)/m⌋`. -/
def gSz (t : ℕ) : ℕ :=
  if t = 0 then 3 * estar (Prm.L n p) + 1
  else 3 * eu (Prm.L n p) ((t - 1) / fieldDeg n + 1) + 1

theorem adEnt_size (M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) (q : ℕ) :
    (WireP.adEnt n p r M q).size =
      if q < Prm.J n * WireP.nZ n p then gSz n p (q % WireP.nZ n p) else 1 := by
  unfold WireP.adEnt
  split_ifs with h
  · show (WireP.gwE n p r _ _).size = _
    unfold WireP.gwE gSz
    split_ifs <;> exact WireM.fldE_size _ _
  · rfl

/-- **The grid words of one level**: their sizes sum to `3 e_* + 1 + 3 m Σ_{u<L} e_{u+1} + L m`
(three times the grid register `bgridBits L m`, plus one per word). -/
theorem sum_gSz : ∑ t ∈ Finset.range (WireP.nZ n p), gSz n p t =
    3 * estar (Prm.L n p) + 1 +
      (3 * (fieldDeg n * ∑ u ∈ Finset.range (Prm.L n p), eu (Prm.L n p) (u + 1)) +
        Prm.L n p * fieldDeg n) := by
  have hm : 0 < fieldDeg n := by unfold fieldDeg; omega
  have hnZ : WireP.nZ n p = Prm.L n p * fieldDeg n + 1 := by
    have : WireP.nZ n p = 1 + Prm.L n p * fieldDeg n := rfl
    omega
  rw [hnZ, Finset.sum_range_succ']
  have e1 : ∀ i ∈ Finset.range (Prm.L n p * fieldDeg n), gSz n p (i + 1) =
      3 * eu (Prm.L n p) (i / fieldDeg n + 1) + 1 := fun i _ => by
    rw [gSz, ite_eq_right (show ¬ (i + 1 = 0) by omega), Nat.add_sub_cancel]
  have e3 : ∑ i ∈ Finset.range (Prm.L n p * fieldDeg n), eu (Prm.L n p) (i / fieldDeg n + 1) =
      fieldDeg n * ∑ u ∈ Finset.range (Prm.L n p), eu (Prm.L n p) (u + 1) :=
    sum_range_mul_div (fun u => eu (Prm.L n p) (u + 1)) hm (Prm.L n p)
  have e2 : gSz n p 0 = 3 * estar (Prm.L n p) + 1 := by unfold gSz; simp
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum, e3, Finset.sum_const,
    Finset.card_range, smul_eq_mul, Nat.mul_one, e2]
  ring

/-- **The exact size of the inputs of the chain**: `J` levels of grid words and the `2 N²` words of
the top matrix (one constant each). -/
theorem adP_size_eq (M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) :
    xletsSize (WireP.adP n p r M) =
      Prm.J n * ∑ t ∈ Finset.range (WireP.nZ n p), gSz n p t + 2 * (2 ^ n * 2 ^ n) := by
  have hnCh : AddrP.nCh n p = Prm.J n * WireP.nZ n p + 2 * (2 ^ n * 2 ^ n) := by
    show inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (Prm.J n) = _
    unfold inCh
    rw [Prm.dimR_top]
  have h1 : xletsSize (WireP.adP n p r M) =
      ∑ q ∈ Finset.range (AddrP.nCh n p), (WireP.adEnt n p r M q).size := by
    unfold WireP.adP
    rw [xletsSize_ofFn]
    exact Fin.sum_univ_eq_sum_range (fun q => (WireP.adEnt n p r M q).size) _
  have h2 : ∀ q ∈ Finset.range (Prm.J n * WireP.nZ n p), (WireP.adEnt n p r M q).size =
      gSz n p (q % WireP.nZ n p) := fun q hq => by
    rw [adEnt_size, ite_eq_left (Finset.mem_range.1 hq)]
  have h3 : ∀ q ∈ Finset.range (2 * (2 ^ n * 2 ^ n)),
      (WireP.adEnt n p r M (Prm.J n * WireP.nZ n p + q)).size = 1 := fun q _ => by
    rw [adEnt_size,
      ite_eq_right (show ¬ (Prm.J n * WireP.nZ n p + q < Prm.J n * WireP.nZ n p) by omega)]
  rw [h1, hnCh, Finset.sum_range_add, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3,
    sum_range_mul_mod (gSz n p) (WireP.nZ n p) (Prm.J n), Finset.sum_const, Finset.card_range,
    smul_eq_mul, Nat.mul_one]

export _root_.LinearQuerySynthesis.Refined.UC3W12h (adP_size_le)

end AdP

/-! ### Arithmetic -/

export _root_.LinearQuerySynthesis.Refined.UC3W12h (arith_prog)

export _root_.LinearQuerySynthesis.Refined.UC3W12h (arith_permQ)

export _root_.LinearQuerySynthesis.Refined.UC3W12h (table_of)

/-! ### The permutation stage -/


export _root_.LinearQuerySynthesis.Refined.UC3W12h (progQ_size_table)

/-! ### The first stage -/


export _root_.LinearQuerySynthesis.Refined.UC3W12h (prog_size_table)

end UC3

end Refined

end LinearQuerySynthesis
