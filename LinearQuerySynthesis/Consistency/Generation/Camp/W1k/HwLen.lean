import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Refined.GenCostB
import LinearQuerySynthesis.Refined.ChainWord
import LinearQuerySynthesis.Gen.LenBound

set_option autoImplicit false

/-!
# Sharp entry-count bounds for the first-stage chain of `WireM.oracleCircW`

Refines the coarse chain-length bound `Gen.PrmC.chainLen_le` (`Refined/GenCostA1.lean`, `2¹¹ N³ T⁴`) to `O(N³ + poly(n + p) N)`:

* `lvLen_sharp`: bounds a single level of the chain by `65 (d + 1)³ + (1 + L m) + 3 s (e_* + 1)`;
* `chainLen_sharp`: sums over all `J` levels (`PrmB.sum_cube_le`) to bound `(AddrP.chainP n p).length`
  by `46096 N³ + (J + 1)² (1 + L m) + 3 (e_* + 1) N`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Bin

/-! ### The chain of the first stage -/

section Chain

variable (n p : ℕ)

/-- **One level of the chain**: at most `65 (d + 1)³ + (1 + L m) + 3 s (e_* + 1)` entries, `d` the
dimension after the level and `s` its eliminated indices. -/
theorem lvLen_sharp (i : ℕ) :
    PrmC.lvLen n p i ≤ 65 * (dimR (Prm.d₀ n) (Prm.s n) (i + 1) + 1) ^ 3 +
      (1 + Prm.L n p * fieldDeg n) + 3 * Prm.s n (i + 1) * (estar (Prm.L n p) + 1) := by
  have e : dimR (Prm.d₀ n) (Prm.s n) (i + 1) = dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) := rfl
  rw [e]
  unfold PrmC.lvLen
  simp only [Prm.dimL]
  generalize dimR (Prm.d₀ n) (Prm.s n) i = k
  generalize Prm.s n (i + 1) = s
  generalize estar (Prm.L n p) = K
  generalize Prm.L n p * fieldDeg n = Lm
  have h1 : SelC.oO k s + 2 * ((k + s) * (k + s)) - StageC.nW k s ≤ SelC.oO k s + 2 * ((k + s) * (k + s)) :=
    Nat.sub_le _ _
  have h2 : ChildC.oF k s + 2 * (k * k) - ChildC.nI k s ≤ ChildC.oF k s + 2 * (k * k) := Nat.sub_le _ _
  have h3 : SelC.oO k s + 2 * ((k + s) * (k + s)) + StageC.nIn0 k s (1 + Lm) +
      (PhaseC.nPh s K + ChildC.nI k s + (ChildC.oF k s + 2 * (k * k))) ≤
      65 * (k + s + 1) ^ 3 + (1 + Lm) + 3 * s * (K + 1) := by
    simp only [SelC.oO, SelC.oI, SelC.oC, SelC.oS, SelC.oR0, SelC.oY, SelC.SS, StageC.nW, StageC.nIn0,
      PhaseC.nPh, ChildC.nI, ChildC.oF, ChildC.oZ, ChildC.oG, ChildC.oC, ChildC.oP, CholC.nIn, CholC.nEnt,
      CholC.bc]
    nlinarith [Nat.zero_le (k * s), Nat.zero_le (k * k * s), Nat.zero_le (k * s * s), Nat.zero_le (k * k * k),
      Nat.zero_le (s * s * s), Nat.zero_le (k * k), Nat.zero_le (s * s), Nat.zero_le (s * K)]
  omega

/-- **The chain of the first stage has `O(N³ + poly(n + p) N)` entries.** -/
theorem chainLen_sharp :
    (AddrP.chainP n p).length ≤ 46096 * (2 ^ n) ^ 3 +
      (Prm.J n + 1) * (Prm.J n + 1) * (1 + Prm.L n p * fieldDeg n) +
      3 * (estar (Prm.L n p) + 1) * 2 ^ n := by
  have h := Prm.ok n p
  have hpos : ∀ l, 1 ≤ dimR (Prm.d₀ n) (Prm.s n) l := dimR_pos (Prm.s n) h.hd0
  have hterm : ∀ l ∈ Finset.range (Prm.J n),
      PrmC.lvLen n p l + ChainC.inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) l ≤
        536 * dimR (Prm.d₀ n) (Prm.s n) (l + 1) ^ 3 + (Prm.J n + 1) * (1 + Prm.L n p * fieldDeg n) +
          3 * (estar (Prm.L n p) + 1) * Prm.s n (l + 1) := by
    intro l hl
    have hlJ : l < Prm.J n := Finset.mem_range.mp hl
    have h1 := lvLen_sharp n p l
    have hdl : dimR (Prm.d₀ n) (Prm.s n) (l + 1) = dimR (Prm.d₀ n) (Prm.s n) l + Prm.s n (l + 1) := rfl
    have hd1 := hpos (l + 1)
    have a1 : l * (1 + Prm.L n p * fieldDeg n) ≤ Prm.J n * (1 + Prm.L n p * fieldDeg n) :=
      Nat.mul_le_mul_right _ hlJ.le
    unfold ChainC.inCh
    generalize dimR (Prm.d₀ n) (Prm.s n) (l + 1) = d at h1 hdl hd1 ⊢
    generalize dimR (Prm.d₀ n) (Prm.s n) l = k at hdl ⊢
    generalize Prm.s n (l + 1) = s at h1 hdl ⊢
    generalize Prm.J n = J at a1 ⊢
    generalize 1 + Prm.L n p * fieldDeg n = B at h1 a1 ⊢
    generalize estar (Prm.L n p) = K at h1 ⊢
    subst hdl
    have h8 : (k + s + 1) ^ 3 ≤ 8 * (k + s) ^ 3 := by
      calc (k + s + 1) ^ 3 ≤ (2 * (k + s)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 8 * (k + s) ^ 3 := by ring
    have h2 : k * k ≤ (k + s) ^ 3 := by
      calc k * k ≤ (k + s) * (k + s) := Nat.mul_le_mul (by omega) (by omega)
        _ = (k + s) ^ 2 := by ring
        _ ≤ (k + s) ^ 3 := Nat.pow_le_pow_right hd1 (by norm_num)
    have e1 : 3 * s * (K + 1) = 3 * (K + 1) * s := by ring
    have e2 : (J + 1) * B = J * B + B := by ring
    omega
  unfold AddrP.chainP
  rw [PrmC.chP_length_eq n p (Prm.J n)]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    smul_eq_mul, ← Finset.mul_sum]
  have hc := PrmB.sum_cube_le n (Prm.J n) le_rfl
  have hs := PrmB.sum_s_eq n (Prm.J n)
  have htop : dimR (Prm.d₀ n) (Prm.s n) (Prm.J n) = 2 ^ n := Prm.dimR_top n
  rw [htop] at hc hs
  have e4 : ∑ l ∈ Finset.range (Prm.J n), dimR (Prm.d₀ n) (Prm.s n) (l + 1) ^ 3 ≤ 86 * (2 ^ n) ^ 3 := by
    omega
  have e3 : ∑ l ∈ Finset.range (Prm.J n), Prm.s n (l + 1) ≤ 2 ^ n := by omega
  have m1 := Nat.mul_le_mul_left 536 e4
  have m2 := Nat.mul_le_mul_left (3 * (estar (Prm.L n p) + 1)) e3
  have m3 : Prm.J n * ((Prm.J n + 1) * (1 + Prm.L n p * fieldDeg n)) ≤
      (Prm.J n + 1) * (Prm.J n + 1) * (1 + Prm.L n p * fieldDeg n) := by
    calc Prm.J n * ((Prm.J n + 1) * (1 + Prm.L n p * fieldDeg n)) ≤
          (Prm.J n + 1) * ((Prm.J n + 1) * (1 + Prm.L n p * fieldDeg n)) := Nat.mul_le_mul_right _ (by omega)
      _ = (Prm.J n + 1) * (Prm.J n + 1) * (1 + Prm.L n p * fieldDeg n) := by ring
  omega

end Chain

end W1k

end IBC

end LinearQuerySynthesis

