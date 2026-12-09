/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.CoefGates
import LinearQuerySynthesis.Refined.PhaseGradient
import LinearQuerySynthesis.Elem.Perm

/-!
# The phase-gradient Fourier transform in elementary gates (Appendix H.4)

The binary Fourier transform on `k` data wires as a list of `H`, `T`, `T†` and CNOT gates: for each
Hadamard, one controlled modular addition into the most significant bits of a shared `E`-qubit
reference register (`Refined.Gradient.qftG`). On the ideal phase-gradient reference `|g_E⟩` the
circuit is exact; no rotation is synthesised.

* `numW_range'_sum`, `val_getD_numW`, `numW_range'_numL`, **`top_update`**: numbers and bits; adding
  `n·2^s` changes only the bits from `s` on, which receive `(⌊v/2^s⌋ + n) mod 2^k`.
* **The adder as two Boolean circuits** (inputs: the `m + 1` top bits `g` of the reference, the
  control `c`, the `m` data bits `d`): `fwdG m` (`6m + 7` gates) computes `(g + c·d) mod 2^{m+1}`
  (`fwdG_spec`), `invG m` (`7m + 8` gates) computes `(s + (2^{m+1} - 1 - c·d) + 1) mod 2^{m+1}`
  (`invG_spec`), and `sub_back`: the inverse recovers `g`.
* **The wires** `Xg X E = X ⊕ Fin (9E + 1)`: the data wires `X`, the reference (`0, …, E - 1`), the
  copy wires (`E, …, 2E - 1`) and the gate wires of the adders. `gEnc E`: the data and the reference
  value `y ∈ ZMod 2^E` on the wires, the copy and gate wires clean.
* `addRC E w l`: the controlled addition for the Hadamard on `w` with the later wires `l`, the
  permutation circuit `Elem.permRC` of the two adders on the top `|l| + 1` reference wires;
  **`addRC_perm`**: on the codes it translates the reference by `Gradient.qftAddend E w l x`, and
  `addRC_mul`: it is `Gradient.addM` through `gEnc`.
* `qftW E l` (the Hadamard on `w` after the transform of `l` and the addition), **`qftW_mul`**: it is
  `Gradient.qftG E l` through `gEnc`; `refJ E`: the data with the reference in `|g_E⟩` (an isometry,
  `refJ_isometry`); **`qftW_mul_refJ`**: `qftW E l · refJ = refJ · fourL l` for `|l| ≤ E`;
  `qftWS`, **`qftWS_mul_refJ`**: with the bit reversal, the transform `fourS l` with the output in
  order.
* Counts: `length_addRC_le` (`1083 m + 1235` gates for `m` later wires), `length_qftW_le`
  (`618 k (k + 1)` gates on `k` wires), `length_qftWS_le`; the workspace has `9E + 1` wires.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace GradG

open Matrix SLC Elem CoefG

/-! ### Numbers and bits -/

theorem numW_range'_sum (w : ℕ → ZMod 2) : ∀ (n s : ℕ),
    numW w (List.range' s n) = ∑ i ∈ Finset.range n, (w (s + i)).val * 2 ^ i
  | 0, s => by simp [numW]
  | n + 1, s => by
    rw [List.range'_succ, numW, numW_range'_sum w n (s + 1), Finset.sum_range_succ']
    simp only [add_zero, pow_zero, mul_one, pow_succ]
    rw [Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show s + 1 + i = s + (i + 1) by ring]
    ring

/-- **The bits of the number on a list of wires** are the wires. -/
theorem val_getD_numW (w : ℕ → ZMod 2) : ∀ (ws : List ℕ) (j : ℕ), j < ws.length →
    (w (ws.getD j 0)).val = numW w ws / 2 ^ j % 2
  | [], j, h => absurd h (by simp)
  | a :: as, 0, _ => by
    have := ZMod.val_lt (w a)
    simp only [List.getD_cons_zero, numW, pow_zero, Nat.div_one]
    omega
  | a :: as, j + 1, h => by
    have := ZMod.val_lt (w a)
    rw [List.getD_cons_succ, val_getD_numW w as j (by simpa using h), numW, pow_succ',
      ← Nat.div_div_eq_div_mul]
    congr 2
    omega

/-- The number held by the wires `L` (first wire lowest) read through positions. -/
theorem numW_range'_numL {X : Type*} (x : St X) (f : ℕ → ZMod 2) (d : X) :
    ∀ (L : List X) (s : ℕ), (∀ j < L.length, f (s + j) = x (L.getD j d)) →
      numW f (List.range' s L.length) = numL L x
  | [], s, _ => by simp [numW, numL]
  | v :: L, s, h => by
    rw [List.length_cons, List.range'_succ, numW, numL]
    have h0 := h 0 (by simp)
    simp only [add_zero, List.getD_cons_zero] at h0
    rw [h0, numW_range'_numL x f d L (s + 1) fun j hj => by
      have := h (j + 1) (by simp; omega)
      rw [show s + (j + 1) = s + 1 + j by ring, List.getD_cons_succ] at this
      exact this]

/-- **Updating the top bits.** For `v < 2^(s + k)` and `V = (v + n 2^s) mod 2^(s + k)`, the low
`s` bits of `V` are those of `v`, and its top `k` bits hold `(⌊v/2^s⌋ + n) mod 2^k`. -/
theorem top_update {s k v n : ℕ} :
    (∀ j < s, (v + n * 2 ^ s) % 2 ^ (s + k) / 2 ^ j % 2 = v / 2 ^ j % 2) ∧
      ∀ i, (v + n * 2 ^ s) % 2 ^ (s + k) / 2 ^ (s + i) % 2 = (v / 2 ^ s + n) % 2 ^ k / 2 ^ i % 2 := by
  have hs : 0 < 2 ^ s := Nat.two_pow_pos s
  have hV : (v + n * 2 ^ s) % 2 ^ (s + k) = v % 2 ^ s + 2 ^ s * ((v / 2 ^ s + n) % 2 ^ k) := by
    rw [pow_add, Nat.mod_mul, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hs]
  rw [hV]
  constructor
  · intro j hj
    have h1 : (v % 2 ^ s + 2 ^ s * ((v / 2 ^ s + n) % 2 ^ k)) % 2 ^ s = v % 2 ^ s := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have key : ∀ x : ℕ, x % 2 ^ s / 2 ^ j % 2 = x / 2 ^ j % 2 := by
      intro x
      have hd : 2 ^ j * 2 ∣ 2 ^ s := by
        rw [← pow_succ]; exact Nat.pow_dvd_pow 2 (by omega)
      rw [← Nat.mod_mul_right_div_self (x % 2 ^ s), Nat.mod_mod_of_dvd _ hd,
        Nat.mod_mul_right_div_self]
    rw [← key (v % 2 ^ s + 2 ^ s * ((v / 2 ^ s + n) % 2 ^ k)), h1, key v]
  · intro i
    rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hs,
      Nat.div_eq_of_lt (Nat.mod_lt _ hs), zero_add]


theorem mod_of_add_mul {s t c n : ℕ} (hs : s < 2 ^ n) (h : s + 2 ^ n * c = t) : s = t % 2 ^ n := by
  rw [← h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

/-- Subtracting the addend again recovers the input. -/
theorem sub_back {M g n : ℕ} (hg : g < M) (hn : n < M) :
    ((g + n) % M + (M - 1 - n) + 1) % M = g := by
  rcases Nat.lt_or_ge (g + n) M with h | h
  · rw [Nat.mod_eq_of_lt h, show g + n + (M - 1 - n) + 1 = g + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hg]
  · have e : (g + n) % M = g + n - M := by
      rw [show g + n = (g + n - M) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [e, show g + n - M + (M - 1 - n) + 1 = g by omega, Nat.mod_eq_of_lt hg]

/-! ### The controlled modular adder as two Boolean circuits

The inputs: the `m + 1` bits `g` of the register on `0, …, m`, the control `c` on `m + 1`, and the
`m` data bits `d` on `m + 2, …, 2m + 1`. -/

/-- The addend on `m + 1` bits: `c ∧ d_j`, then a zero top bit (wires `2m + 2, …, 3m + 2`). -/
def nG (m : ℕ) : List Gt := (List.range m).map (fun j => Gt.and (m + 1) (m + 2 + j)) ++ [Gt.const 0]

/-- **The forward circuit**: `(g + c·d) mod 2^{m+1}`. -/
def fwdG (m : ℕ) : List Gt :=
  nG m ++ Gt.const 0 :: addW (3 * m + 4) (List.range' 0 (m + 1)) (List.range' (2 * m + 2) (m + 1))
    (3 * m + 3)

/-- The outputs of the forward circuit. -/
def fwdOut (m : ℕ) : List ℕ :=
  addSum (3 * m + 4) (List.range' 0 (m + 1)) (List.range' (2 * m + 2) (m + 1)) (3 * m + 3)

/-- **The inverse circuit**: `(s - c·d) mod 2^{m+1}`, as `s + ¬n + 1`. -/
def invG (m : ℕ) : List Gt :=
  nG m ++ notW (3 * m + 3) (List.range' (2 * m + 2) (m + 1)) ++
    Gt.const 1 :: addW (4 * m + 5) (List.range' 0 (m + 1)) (List.range' (3 * m + 3) (m + 1))
      (4 * m + 4)

/-- The outputs of the inverse circuit. -/
def invOut (m : ℕ) : List ℕ :=
  addSum (4 * m + 5) (List.range' 0 (m + 1)) (List.range' (3 * m + 3) (m + 1)) (4 * m + 4)

theorem length_nG (m : ℕ) : (nG m).length = m + 1 := by simp [nG]

theorem nG_getElem {m j : ℕ} (hj : j < (nG m).length) :
    (nG m)[j] = if j < m then Gt.and (m + 1) (m + 2 + j) else Gt.const 0 := by
  have e : nG m = (List.range m).map (fun j => Gt.and (m + 1) (m + 2 + j)) ++ [Gt.const 0] := rfl
  rw [List.getElem_of_eq e]
  have hj' : j < m + 1 := by rw [length_nG] at hj; exact hj
  split_ifs with h
  · rw [List.getElem_append_left (by simpa using h), List.getElem_map, List.getElem_range]
  · rw [List.getElem_append_right (by simp; omega)]
    obtain rfl : j = m := by omega
    simp

theorem length_fwdG (m : ℕ) : (fwdG m).length = 6 * m + 7 := by
  rw [fwdG, List.length_append, length_nG, List.length_cons, addW_length _ _ _ _ (by simp)]
  simp; ring

theorem length_invG (m : ℕ) : (invG m).length = 7 * m + 8 := by
  rw [invG, List.length_append, List.length_append, length_nG, notW_length, List.length_cons,
    addW_length _ _ _ _ (by simp)]
  simp; ring

theorem length_fwdOut (m : ℕ) : (fwdOut m).length = m + 1 := by
  rw [fwdOut, addSum_length _ _ _ _ (by simp)]; simp

theorem length_invOut (m : ℕ) : (invOut m).length = m + 1 := by
  rw [invOut, addSum_length _ _ _ _ (by simp)]; simp

theorem nG_WF (m : ℕ) : WF (2 * m + 2) (nG m) := by
  intro j hj
  have hj' : j < m + 1 := by rwa [length_nG] at hj
  rw [nG_getElem]
  split_ifs with h
  · show m + 1 < 2 * m + 2 + j ∧ m + 2 + j < 2 * m + 2 + j
    omega
  · trivial

theorem below_range' (k n s : ℕ) (h : s + n ≤ k) : Below k (List.range' s n) := by
  intro i hi
  rw [List.mem_range'] at hi
  omega

theorem fwdG_WF (m : ℕ) : WF (2 * m + 2) (fwdG m) := by
  rw [fwdG]
  refine WF_append (nG_WF m) ?_
  rw [length_nG, show Gt.const 0 :: addW (3 * m + 4) (List.range' 0 (m + 1))
    (List.range' (2 * m + 2) (m + 1)) (3 * m + 3) = [Gt.const 0] ++ addW (3 * m + 4)
    (List.range' 0 (m + 1)) (List.range' (2 * m + 2) (m + 1)) (3 * m + 3) from rfl]
  refine WF_append ?_ ?_
  · intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    trivial
  · rw [List.length_singleton, show 2 * m + 2 + (m + 1) + 1 = 3 * m + 4 by ring]
    exact addW_WF _ _ _ _ (below_range' _ _ _ (by omega)) (below_range' _ _ _ (by omega))
      (by omega)

theorem invG_WF (m : ℕ) : WF (2 * m + 2) (invG m) := by
  rw [invG]
  refine WF_append (WF_append (nG_WF m) ?_) ?_
  · rw [length_nG, show 2 * m + 2 + (m + 1) = 3 * m + 3 by ring]
    exact notW_WF _ _ (below_range' _ _ _ (by omega))
  · rw [List.length_append, length_nG, notW_length, List.length_range',
      show Gt.const 1 :: addW (4 * m + 5) (List.range' 0 (m + 1)) (List.range' (3 * m + 3) (m + 1))
        (4 * m + 4) = [Gt.const 1] ++ addW (4 * m + 5) (List.range' 0 (m + 1))
        (List.range' (3 * m + 3) (m + 1)) (4 * m + 4) from rfl]
    refine WF_append ?_ ?_
    · intro j hj
      simp only [List.length_singleton] at hj
      obtain rfl : j = 0 := by omega
      trivial
    · rw [List.length_singleton, show 2 * m + 2 + (m + 1 + (m + 1)) + 1 = 4 * m + 5 by ring]
      exact addW_WF _ _ _ _ (below_range' _ _ _ (by omega)) (below_range' _ _ _ (by omega))
        (by omega)

/-- **The addend**: the bits `c ∧ d_j`, then zero, so the number is `c · d`. -/
theorem nG_spec (w : ℕ → ZMod 2) (m : ℕ) :
    numW (run w (2 * m + 2) (nG m)) (List.range' (2 * m + 2) (m + 1)) =
      (w (m + 1)).val * numW w (List.range' (m + 2) m) := by
  set W := run w (2 * m + 2) (nG m) with hW
  have hlow : ∀ i, i < 2 * m + 2 → W i = w i := fun i hi => run_lt w _ _ hi
  have hgate : ∀ j < m, W (2 * m + 2 + j) = w (m + 1) * w (m + 2 + j) := by
    intro j hj
    have := run_spec w (2 * m + 2) (nG m) (nG_WF m) j (by rw [length_nG]; omega)
    rw [← hW] at this
    rw [this, nG_getElem, ite_eq_left hj]
    simp only [Gt.val]
    rw [hlow _ (by omega), hlow _ (by omega)]
  have htop : W (2 * m + 2 + m) = 0 := by
    have := run_spec w (2 * m + 2) (nG m) (nG_WF m) m (by rw [length_nG]; omega)
    rw [← hW] at this
    rw [this, nG_getElem, ite_eq_right (by omega)]
    rfl
  rw [numW_range'_sum, numW_range'_sum, Finset.sum_range_succ, htop, Finset.mul_sum]
  simp only [ZMod.val_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [hgate j hj]
  have e : ∀ a b : ZMod 2, (a * b).val = a.val * b.val := by decide
  rw [e]; ring

/-- **The forward circuit computes `(g + c·d) mod 2^{m+1}`.** -/
theorem fwdG_spec (w : ℕ → ZMod 2) (m : ℕ) :
    numW (run w (2 * m + 2) (fwdG m)) (fwdOut m) =
      (numW w (List.range' 0 (m + 1)) + (w (m + 1)).val * numW w (List.range' (m + 2) m)) %
        2 ^ (m + 1) := by
  set W1 := run w (2 * m + 2) (nG m) with hW1
  set W2 := run W1 (3 * m + 3) [Gt.const 0] with hW2
  have hrun : run w (2 * m + 2) (fwdG m) = run W2 (3 * m + 4) (addW (3 * m + 4)
      (List.range' 0 (m + 1)) (List.range' (2 * m + 2) (m + 1)) (3 * m + 3)) := by
    rw [fwdG, run_append, length_nG, show 2 * m + 2 + (m + 1) = 3 * m + 3 by ring,
      show Gt.const 0 :: addW (3 * m + 4) (List.range' 0 (m + 1)) (List.range' (2 * m + 2) (m + 1))
        (3 * m + 3) = [Gt.const 0] ++ addW (3 * m + 4) (List.range' 0 (m + 1))
        (List.range' (2 * m + 2) (m + 1)) (3 * m + 3) from rfl, run_append]
    rfl
  have hadd := addW_spec W2 (3 * m + 4) (List.range' 0 (m + 1)) (List.range' (2 * m + 2) (m + 1))
    (3 * m + 3) (by simp) (below_range' _ _ _ (by omega)) (below_range' _ _ _ (by omega))
    (by omega)
  have hc : W2 (3 * m + 3) = 0 := by rw [hW2, run_cons_self]; rfl
  have hg : numW W2 (List.range' 0 (m + 1)) = numW w (List.range' 0 (m + 1)) := by
    rw [hW2, numW_run _ _ (below_range' _ _ _ (by omega)), hW1,
      numW_run _ _ (below_range' _ _ _ (by omega))]
  have hn : numW W2 (List.range' (2 * m + 2) (m + 1)) =
      (w (m + 1)).val * numW w (List.range' (m + 2) m) := by
    rw [hW2, numW_run _ _ (below_range' _ _ _ (by omega)), hW1, nG_spec]
  rw [hc, hg, hn, ZMod.val_zero, add_zero, List.length_range'] at hadd
  rw [hrun, fwdOut]
  refine mod_of_add_mul ?_ hadd
  have := numW_lt (run W2 (3 * m + 4) (addW (3 * m + 4) (List.range' 0 (m + 1))
    (List.range' (2 * m + 2) (m + 1)) (3 * m + 3))) (addSum (3 * m + 4) (List.range' 0 (m + 1))
    (List.range' (2 * m + 2) (m + 1)) (3 * m + 3))
  rwa [addSum_length _ _ _ _ (by simp), List.length_range'] at this

/-- **The inverse circuit computes `(s + (2^{m+1} - 1 - c·d) + 1) mod 2^{m+1}`.** -/
theorem invG_spec (w : ℕ → ZMod 2) (m : ℕ) :
    numW (run w (2 * m + 2) (invG m)) (invOut m) =
      (numW w (List.range' 0 (m + 1)) +
        (2 ^ (m + 1) - 1 - (w (m + 1)).val * numW w (List.range' (m + 2) m)) + 1) % 2 ^ (m + 1) := by
  set W1 := run w (2 * m + 2) (nG m) with hW1
  set W2 := run W1 (3 * m + 3) (notW (3 * m + 3) (List.range' (2 * m + 2) (m + 1))) with hW2
  set W3 := run W2 (4 * m + 4) [Gt.const 1] with hW3
  have hrun : run w (2 * m + 2) (invG m) = run W3 (4 * m + 5) (addW (4 * m + 5)
      (List.range' 0 (m + 1)) (List.range' (3 * m + 3) (m + 1)) (4 * m + 4)) := by
    rw [invG, run_append, run_append, List.length_append, length_nG, notW_length, List.length_range',
      show 2 * m + 2 + (m + 1) = 3 * m + 3 by ring,
      show 2 * m + 2 + (m + 1 + (m + 1)) = 4 * m + 4 by ring,
      show Gt.const 1 :: addW (4 * m + 5) (List.range' 0 (m + 1)) (List.range' (3 * m + 3) (m + 1))
        (4 * m + 4) = [Gt.const 1] ++ addW (4 * m + 5) (List.range' 0 (m + 1))
        (List.range' (3 * m + 3) (m + 1)) (4 * m + 4) from rfl, run_append]
    rfl
  have hadd := addW_spec W3 (4 * m + 5) (List.range' 0 (m + 1)) (List.range' (3 * m + 3) (m + 1))
    (4 * m + 4) (by simp) (below_range' _ _ _ (by omega)) (below_range' _ _ _ (by omega))
    (by omega)
  have hc : W3 (4 * m + 4) = 1 := by rw [hW3, run_cons_self]; rfl
  have hg : numW W3 (List.range' 0 (m + 1)) = numW w (List.range' 0 (m + 1)) := by
    rw [hW3, numW_run _ _ (below_range' _ _ _ (by omega)), hW2,
      numW_run _ _ (below_range' _ _ _ (by omega)), hW1,
      numW_run _ _ (below_range' _ _ _ (by omega))]
  have hnot := notW_spec W1 (3 * m + 3) (List.range' (2 * m + 2) (m + 1))
    (below_range' _ _ _ (by omega))
  rw [← hW2, List.length_range', hW1, nG_spec] at hnot
  have hn : numW W3 (List.range' (3 * m + 3) (m + 1)) =
      2 ^ (m + 1) - 1 - (w (m + 1)).val * numW w (List.range' (m + 2) m) := by
    rw [hW3, numW_run _ _ (below_range' _ _ _ (by omega))]
    omega
  rw [hc, hg, hn, List.length_range'] at hadd
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rw [h1] at hadd
  rw [hrun, invOut]
  refine mod_of_add_mul ?_ hadd
  have := numW_lt (run W3 (4 * m + 5) (addW (4 * m + 5) (List.range' 0 (m + 1))
    (List.range' (3 * m + 3) (m + 1)) (4 * m + 4))) (addSum (4 * m + 5) (List.range' 0 (m + 1))
    (List.range' (3 * m + 3) (m + 1)) (4 * m + 4))
  rwa [addSum_length _ _ _ _ (by simp), List.length_range'] at this


theorem addSum_lt : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), ∀ i ∈ addSum k as bs c,
    i < k + 5 * as.length
  | k, a :: as, b :: bs, c, i, hi => by
    simp only [addSum, List.mem_cons] at hi
    rcases hi with h | h
    · simp only [List.length_cons]; omega
    · have := addSum_lt (k + 5) as bs (k + 4) i h
      simp only [List.length_cons]; omega
  | k, [], _, c, i, hi => by simp [addSum] at hi
  | k, _ :: _, [], c, i, hi => by simp [addSum] at hi

theorem fwdOut_lt (m j : ℕ) (hj : j < m + 1) : (fwdOut m).getD j 0 < 2 * m + 2 + (fwdG m).length := by
  rw [length_fwdG]
  have hm : (fwdOut m).getD j 0 ∈ fwdOut m := by
    rw [List.getD_eq_getElem _ _ (by rw [length_fwdOut]; exact hj)]
    exact List.getElem_mem _
  have := addSum_lt _ _ _ _ _ hm
  simp only [List.length_range'] at this
  omega

theorem invOut_lt (m j : ℕ) (hj : j < m + 1) : (invOut m).getD j 0 < 2 * m + 2 + (invG m).length := by
  rw [length_invG]
  have hm : (invOut m).getD j 0 ∈ invOut m := by
    rw [List.getD_eq_getElem _ _ (by rw [length_invOut]; exact hj)]
    exact List.getElem_mem _
  have := addSum_lt _ _ _ _ _ hm
  simp only [List.length_range'] at this
  omega

/-! ### Wires of the transforms -/

/-- The workspace of the transforms on an `E`-qubit reference: the reference (`0, …, E - 1`), the
copy wires (`E, …, 2E - 1`) and the gate wires of the adders (`2E, …, 9E`). -/
def gW (E : ℕ) : ℕ := 9 * E + 1

/-- **The wires of the transforms**: the system wires `X` and the workspace. -/
abbrev Xg (X : Type*) (E : ℕ) := X ⊕ Fin (gW E)

variable {X : Type*} [Fintype X] [DecidableEq X] {E : ℕ}

/-- Workspace wire `i`. -/
def wsW (E : ℕ) (i : ℕ) : Xg X E := .inr ⟨i % gW E, Nat.mod_lt _ (by unfold gW; omega)⟩

theorem wsW_lt {i : ℕ} (h : i < gW E) : (wsW E i : Xg X E) = .inr ⟨i, h⟩ := by
  rw [wsW]; congr 2; exact Nat.mod_eq_of_lt h

/-- **The positions of the forward circuit** for the Hadamard on `w` with the later wires `l`
(`m = |l|`): the top `m + 1` reference wires, the control `w`, the data `l` reversed (lowest bit
first), the gate wires. -/
def posF (E : ℕ) (w : X) (l : List X) (n : ℕ) : Xg X E :=
  if n < l.length + 1 then wsW E (E - (l.length + 1) + n)
  else if n = l.length + 1 then .inl w
  else if n < 2 * l.length + 2 then .inl (l.reverse.getD (n - (l.length + 2)) w)
  else wsW E (2 * E + (n - (2 * l.length + 2)))

/-- The positions of the inverse circuit: the copy wires in place of the reference. -/
def posI (E : ℕ) (w : X) (l : List X) (n : ℕ) : Xg X E :=
  if n < l.length + 1 then wsW E (E + n) else posF E w l n

/-- The top `|l| + 1` reference wires. -/
def inW (l : List X) (h : l.length + 1 ≤ E) : Fin (l.length + 1) ↪ Xg X E :=
  ⟨fun i => .inr ⟨E - (l.length + 1) + i, by unfold gW; omega⟩, by
    intro i j e; simp only [Sum.inr.injEq, Fin.mk.injEq] at e; exact Fin.ext (by omega)⟩

/-- The copy wires. -/
def outW (l : List X) (h : l.length + 1 ≤ E) : Fin (l.length + 1) ↪ Xg X E :=
  ⟨fun i => .inr ⟨E + i, by unfold gW; omega⟩, by
    intro i j e; simp only [Sum.inr.injEq, Fin.mk.injEq] at e; exact Fin.ext (by omega)⟩

theorem inW_apply (l : List X) (h : l.length + 1 ≤ E) (j : Fin (l.length + 1)) :
    inW l h j = .inr ⟨E - (l.length + 1) + j, by unfold gW; omega⟩ := rfl

theorem outW_apply (l : List X) (h : l.length + 1 ≤ E) (j : Fin (l.length + 1)) :
    outW l h j = .inr ⟨E + j, by unfold gW; omega⟩ := rfl

/-- **The controlled modular addition** into the top `|l| + 1` bits of the reference, for the
Hadamard on `w`: the permutation circuit of the forward and inverse adders. -/
def addRC (E : ℕ) (w : X) (l : List X) : RCirc (Xg X E) :=
  if h : l.length + 1 ≤ E then
    permRC (inW l h) (outW l h) (posF E w l) (2 * l.length + 2) (fwdG l.length)
      (fun j => (fwdOut l.length).getD j 0) (posI E w l) (2 * l.length + 2) (invG l.length)
      (fun j => (invOut l.length).getD j 0)
  else []

/-- The reference register holds the bits of `y`; the copy and gate wires are clean. -/
def refSt (E : ℕ) (y : ZMod (2 ^ E)) : St (Fin (gW E)) := fun j =>
  if (j : ℕ) < E then zbit y.val j else 0

theorem sum_zbit (v : ℕ) : ∀ n, ∑ i ∈ Finset.range n, (zbit v i).val * 2 ^ i = v % 2 ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_zbit v n, zbit_val, Nat.mod_pow_succ]
    ring

/-- **The encoding of the data and the reference** on the wires, the copy and gate wires clean. -/
def gEnc (E : ℕ) : Enc (St X × ZMod (2 ^ E)) (Xg X E) where
  enc q := Sum.elim q.1 (refSt E q.2)
  dec z := (z ∘ Sum.inl, ((∑ i ∈ Finset.range E, (z (wsW E i)).val * 2 ^ i : ℕ) : ZMod (2 ^ E)))
  dec_enc q := by
    obtain ⟨x, y⟩ := q
    have h : ∀ i ∈ Finset.range E, (Sum.elim x (refSt E y) (wsW E i)).val * 2 ^ i =
        (zbit y.val i).val * 2 ^ i := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [wsW_lt (by unfold gW; omega)]
      simp only [Sum.elim_inr, refSt]
      rw [ite_eq_left hi]
    simp only [Sum.elim_comp_inl, Prod.mk.injEq, true_and]
    rw [Finset.sum_congr rfl h, sum_zbit, Nat.mod_eq_of_lt (ZMod.val_lt y), ZMod.natCast_zmod_val]

theorem gEnc_inl (x : St X) (y : ZMod (2 ^ E)) (v : X) : (gEnc E).enc (x, y) (.inl v) = x v := rfl

theorem gEnc_ref (x : St X) (y : ZMod (2 ^ E)) {j : ℕ} (hj : j < E) :
    (gEnc E).enc (x, y) (wsW E j) = zbit y.val j := by
  rw [wsW_lt (by unfold gW; omega)]
  show refSt E y ⟨j, _⟩ = _
  rw [refSt, ite_eq_left hj]

theorem gEnc_ge (x : St X) (y : ZMod (2 ^ E)) {j : ℕ} (hj : E ≤ j) (hj' : j < gW E) :
    (gEnc E).enc (x, y) (.inr ⟨j, hj'⟩) = 0 := by
  show refSt E y ⟨j, _⟩ = _
  rw [refSt, ite_eq_right (by simp only; omega)]

theorem zbit_div (v s i : ℕ) : zbit (v / 2 ^ s) i = zbit v (s + i) := by
  unfold zbit
  rw [Nat.div_div_eq_div_mul, ← pow_add]

/-! ### The positions -/

section Pos

variable (E) {w : X} {l : List X}

theorem posF_ref {n : ℕ} (hn : n < l.length + 1) : posF E w l n = wsW E (E - (l.length + 1) + n) :=
  ite_eq_left hn

theorem posF_c : posF E w l (l.length + 1) = .inl w := by
  rw [posF, ite_eq_right (by omega), ite_eq_left rfl]

theorem posF_d {j : ℕ} (hj : j < l.length) :
    posF E w l (l.length + 2 + j) = .inl (l.reverse.getD j w) := by
  rw [posF, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 2; omega

theorem posF_gate {n : ℕ} (hn : 2 * l.length + 2 ≤ n) :
    posF E w l n = wsW E (2 * E + (n - (2 * l.length + 2))) := by
  rw [posF, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem posI_copy {n : ℕ} (hn : n < l.length + 1) : posI E w l n = wsW E (E + n) := ite_eq_left hn

theorem posI_ge {n : ℕ} (hn : l.length + 1 ≤ n) : posI E w l n = posF E w l n :=
  ite_eq_right (by omega)

end Pos


/-! ### The adder on the codes -/

section Adder

variable {w : X} {l : List X}

theorem enc_posF_lo (h : l.length + 1 ≤ E) (x : St X) (y : ZMod (2 ^ E)) :
    numW (fun i => (gEnc E).enc (x, y) (posF E w l i)) (List.range' 0 (l.length + 1)) =
      y.val / 2 ^ (E - (l.length + 1)) := by
  rw [numW_range'_zbit _ (l.length + 1) 0 (y.val / 2 ^ (E - (l.length + 1))) (fun i hi => by
    rw [zero_add, posF_ref E hi, gEnc_ref x y (by omega), zbit_div])]
  refine Nat.mod_eq_of_lt ?_
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_sub_cancel' h]
  exact ZMod.val_lt y

theorem enc_posF_c (x : St X) (y : ZMod (2 ^ E)) :
    (gEnc E).enc (x, y) (posF E w l (l.length + 1)) = x w := by
  rw [posF_c, gEnc_inl]

theorem enc_posF_hi (x : St X) (y : ZMod (2 ^ E)) :
    numW (fun i => (gEnc E).enc (x, y) (posF E w l i)) (List.range' (l.length + 2) l.length) =
      numH l x := by
  have := numW_range'_numL x (fun i => (gEnc E).enc (x, y) (posF E w l i)) w l.reverse
    (l.length + 2) (fun j hj => by
      rw [List.length_reverse] at hj
      rw [posF_d E hj, gEnc_inl])
  rw [List.length_reverse] at this
  rw [this, numH_eq_numL_reverse]

/-- The sum written by the forward circuit at a code. -/
noncomputable def sumF (E : ℕ) (w : X) (l : List X) (x : St X) (y : ZMod (2 ^ E)) : ℕ :=
  (y.val / 2 ^ (E - (l.length + 1)) + (x w).val * numH l x) % 2 ^ (l.length + 1)

theorem outsF_eq (h : l.length + 1 ≤ E) (x : St X) (y : ZMod (2 ^ E)) (j : Fin (l.length + 1)) :
    outs (posF E w l) (2 * l.length + 2) (fwdG l.length) (fun j => (fwdOut l.length).getD j 0)
      ((gEnc E).enc (x, y)) j = zbit (sumF E w l x y) j := by
  apply ZMod.val_injective
  rw [zbit_val, outs, val_getD_numW _ _ _ (by rw [length_fwdOut]; exact j.2), fwdG_spec,
    enc_posF_lo h, enc_posF_c, enc_posF_hi]
  rfl

/-- A left inverse of the forward positions. -/
def backF (E : ℕ) (w : X) (l : List X) : Xg X E → ℕ
  | .inr j => if (j : ℕ) < E then j - (E - (l.length + 1)) else j - 2 * E + (2 * l.length + 2)
  | .inl v => if v = w then l.length + 1 else l.length + 2 + l.reverse.idxOf v

/-- A left inverse of the inverse positions. -/
def backI (E : ℕ) (w : X) (l : List X) : Xg X E → ℕ
  | .inr j => if (j : ℕ) < 2 * E then j - E else j - 2 * E + (2 * l.length + 2)
  | .inl v => backF E w l (.inl v)

theorem getD_rev_ne (hw : w ∉ l) {j : ℕ} (hj : j < l.length) : l.reverse.getD j w ≠ w := by
  intro e
  apply hw
  rw [← e, List.getD_eq_getElem _ _ (by simpa using hj)]
  exact List.mem_reverse.1 (List.getElem_mem _)

theorem idxOf_getD_rev (hl : l.Nodup) {j : ℕ} (hj : j < l.length) :
    l.reverse.idxOf (l.reverse.getD j w) = j := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  have := List.get_idxOf (List.nodup_reverse.2 hl) ⟨j, by simpa using hj⟩
  simpa using this

theorem backF_posF (hw : w ∉ l) (hl : l.Nodup) (h : l.length + 1 ≤ E) {n : ℕ}
    (hn : n < 2 * l.length + 2 + (fwdG l.length).length) : backF E w l (posF E w l n) = n := by
  rw [length_fwdG] at hn
  rcases Nat.lt_or_ge n (l.length + 1) with h1 | h1
  · rw [posF_ref E h1, wsW_lt (by unfold gW; omega), backF, ite_eq_left (by simp only; omega)]
    simp only; omega
  · rcases Nat.lt_or_ge n (2 * l.length + 2) with h2 | h2
    · rcases Nat.eq_or_lt_of_le h1 with h3 | h3
      · subst h3; rw [posF_c, backF, ite_eq_left rfl]
      · obtain ⟨j, rfl⟩ : ∃ j, n = l.length + 2 + j := ⟨n - (l.length + 2), by omega⟩
        rw [posF_d E (by omega), backF, ite_eq_right (getD_rev_ne hw (by omega)),
          idxOf_getD_rev hl (by omega)]
    · rw [posF_gate E h2, wsW_lt (by unfold gW; omega), backF, ite_eq_right (by simp only; omega)]
      simp only; omega

theorem backI_posI (hw : w ∉ l) (hl : l.Nodup) (h : l.length + 1 ≤ E) {n : ℕ}
    (hn : n < 2 * l.length + 2 + (invG l.length).length) : backI E w l (posI E w l n) = n := by
  rw [length_invG] at hn
  rcases Nat.lt_or_ge n (l.length + 1) with h1 | h1
  · rw [posI_copy E h1, wsW_lt (by unfold gW; omega), backI, ite_eq_left (by simp only; omega)]
    simp only; omega
  · rw [posI_ge E h1]
    rcases Nat.lt_or_ge n (2 * l.length + 2) with h2 | h2
    · rcases Nat.eq_or_lt_of_le h1 with h3 | h3
      · subst h3; rw [posF_c, backI, backF, ite_eq_left rfl]
      · obtain ⟨j, rfl⟩ : ∃ j, n = l.length + 2 + j := ⟨n - (l.length + 2), by omega⟩
        rw [posF_d E (by omega), backI, backF, ite_eq_right (getD_rev_ne hw (by omega)),
          idxOf_getD_rev hl (by omega)]
    · rw [posF_gate E h2, wsW_lt (by unfold gW; omega), backI, ite_eq_right (by simp only; omega)]
      simp only; omega

/-- A position of the forward circuit is a top reference wire, a system wire, or a gate wire. -/
theorem posF_cases (h : l.length + 1 ≤ E) {n : ℕ}
    (hn : n < 2 * l.length + 2 + (fwdG l.length).length) :
    (∃ j : Fin (gW E), posF E w l n = .inr j ∧ (j : ℕ) < E) ∨ (∃ v, posF E w l n = .inl v) ∨
      (∃ j : Fin (gW E), posF E w l n = .inr j ∧ 2 * E ≤ (j : ℕ) ∧ 2 * l.length + 2 ≤ n) := by
  rw [length_fwdG] at hn
  rcases Nat.lt_or_ge n (l.length + 1) with h1 | h1
  · left
    rw [posF_ref E h1, wsW_lt (by unfold gW; omega)]
    exact ⟨_, rfl, by simp only; omega⟩
  · rcases Nat.lt_or_ge n (2 * l.length + 2) with h2 | h2
    · right; left
      rw [posF, ite_eq_right (by omega)]
      split_ifs <;> exact ⟨_, rfl⟩
    · right; right
      rw [posF_gate E h2, wsW_lt (by unfold gW; omega)]
      exact ⟨_, rfl, by simp only; omega, h2⟩

/-- A position of the inverse circuit is a copy wire, a system wire, or a gate wire. -/
theorem posI_cases (h : l.length + 1 ≤ E) {n : ℕ}
    (hn : n < 2 * l.length + 2 + (invG l.length).length) :
    (∃ j : Fin (gW E), posI E w l n = .inr j ∧ E ≤ (j : ℕ) ∧ (j : ℕ) < 2 * E) ∨
      (∃ v, posI E w l n = .inl v) ∨
      (∃ j : Fin (gW E), posI E w l n = .inr j ∧ 2 * E ≤ (j : ℕ) ∧ 2 * l.length + 2 ≤ n) := by
  rw [length_invG] at hn
  rcases Nat.lt_or_ge n (l.length + 1) with h1 | h1
  · left
    rw [posI_copy E h1, wsW_lt (by unfold gW; omega)]
    exact ⟨_, rfl, by simp only; omega, by simp only; omega⟩
  · rw [posI_ge E h1]
    rcases Nat.lt_or_ge n (2 * l.length + 2) with h2 | h2
    · right; left
      rw [posF, ite_eq_right (by omega)]
      split_ifs <;> exact ⟨_, rfl⟩
    · right; right
      rw [posF_gate E h2, wsW_lt (by unfold gW; omega)]
      exact ⟨_, rfl, by simp only; omega, h2⟩

theorem enc_gate (x : St X) (y : ZMod (2 ^ E)) (j : Fin (gW E)) (hj : E ≤ (j : ℕ)) :
    (gEnc E).enc (x, y) (.inr j) = 0 := gEnc_ge x y hj j.2

/-- **The adder on the codes**: the top `|l| + 1` bits of the reference receive
`x_w · numH l x`, that is, the reference is translated by `qftAddend`. -/
theorem addRC_perm (hw : w ∉ l) (hl : l.Nodup) (h : l.length + 1 ≤ E) (x : St X)
    (y : ZMod (2 ^ E)) :
    RCirc.perm (addRC E w l) ((gEnc E).enc (x, y)) =
      (gEnc E).enc (x, y + Gradient.qftAddend E w l x) := by
  set z := (gEnc E).enc (x, y) with hz
  have hinjF : InjBelow (posF E w l) (2 * l.length + 2 + (fwdG l.length).length) :=
    fun i j hi hj e => by
      rw [← backF_posF hw hl h hi, ← backF_posF hw hl h hj, e]
  have hinjI : InjBelow (posI E w l) (2 * l.length + 2 + (invG l.length).length) :=
    fun i j hi hj e => by
      rw [← backI_posI hw hl h hi, ← backI_posI hw hl h hj, e]
  have hdisj : ∀ j j', (inW l h : Fin _ ↪ Xg X E) j ≠ outW l h j' := by
    intro j j' e
    rw [inW_apply, outW_apply] at e
    simp only [Sum.inr.injEq, Fin.mk.injEq] at e
    omega
  have houtF : ∀ j : Fin (l.length + 1),
      (fwdOut l.length).getD j 0 < 2 * l.length + 2 + (fwdG l.length).length :=
    fun j => fwdOut_lt _ _ j.2
  have houtI : ∀ j : Fin (l.length + 1),
      (invOut l.length).getD j 0 < 2 * l.length + 2 + (invG l.length).length :=
    fun j => invOut_lt _ _ j.2
  have htgtF : ∀ (j : Fin (l.length + 1)) n, n < 2 * l.length + 2 + (fwdG l.length).length →
      posF E w l n ≠ outW l h j := by
    intro j n hn e
    rcases posF_cases h hn with ⟨j', e', hj'⟩ | ⟨v, e'⟩ | ⟨j', e', hj', -⟩ <;> rw [e', outW_apply] at e
    · simp only [Sum.inr.injEq] at e; rw [e] at hj'; simp only at hj'; omega
    · simp at e
    · simp only [Sum.inr.injEq] at e; rw [e] at hj'; simp only at hj'; omega
  have htgtI : ∀ (j : Fin (l.length + 1)) n, n < 2 * l.length + 2 + (invG l.length).length →
      posI E w l n ≠ inW l h j := by
    intro j n hn e
    rcases posI_cases h hn with ⟨j', e', hj', -⟩ | ⟨v, e'⟩ | ⟨j', e', hj', -⟩ <;> rw [e', inW_apply] at e
    · simp only [Sum.inr.injEq] at e; rw [e] at hj'; simp only at hj'; omega
    · simp at e
    · simp only [Sum.inr.injEq] at e; rw [e] at hj'; simp only at hj'; omega
  have hworkI : ∀ (j : Fin (l.length + 1)) n, 2 * l.length + 2 ≤ n →
      n < 2 * l.length + 2 + (invG l.length).length → posI E w l n ≠ outW l h j := by
    intro j n hn1 hn e
    rw [posI_ge E (by omega), posF_gate E hn1, wsW_lt (by rw [length_invG] at hn; unfold gW; omega),
      outW_apply] at e
    simp only [Sum.inr.injEq, Fin.mk.injEq] at e
    omega
  have hcleanF : Clean (posF E w l) (2 * l.length + 2) (fwdG l.length).length z := by
    intro n hn1 hn2
    rw [posF_gate E hn1, wsW_lt (by rw [length_fwdG] at hn2; unfold gW; omega), hz]
    exact enc_gate x y _ (by simp only; omega)
  have hcleanI : Clean (posI E w l) (2 * l.length + 2) (invG l.length).length z := by
    intro n hn1 hn2
    rw [posI_ge E (by omega), posF_gate E hn1,
      wsW_lt (by rw [length_invG] at hn2; unfold gW; omega), hz]
    exact enc_gate x y _ (by simp only; omega)
  have hout0 : ∀ j, z (outW l h j) = 0 := fun j => by
    rw [outW_apply]; exact enc_gate x y _ (by simp only; omega)
  -- the forward outputs
  set F := outs (posF E w l) (2 * l.length + 2) (fwdG l.length)
    (fun j => (fwdOut l.length).getD j 0) z with hF
  have hFv : ∀ j, F j = zbit (sumF E w l x y) j := fun j => outsF_eq h x y j
  set S := sumF E w l x y with hS
  have hSlt : S < 2 ^ (l.length + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  set g := y.val / 2 ^ (E - (l.length + 1)) with hg
  have hglt : g < 2 ^ (l.length + 1) := by
    rw [hg, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_sub_cancel' h]
    exact ZMod.val_lt y
  have hnlt : (x w).val * numH l x < 2 ^ (l.length + 1) := by
    have h1 := numH_lt x l
    have h2 : (x w).val ≤ 1 := by have := ZMod.val_lt (x w); omega
    have h3 : (x w).val * numH l x ≤ numH l x := by nlinarith
    have h4 : 2 ^ l.length < 2 ^ (l.length + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  -- the inverse recovers the input
  have hinv : ∀ j, outs (posI E w l) (2 * l.length + 2) (invG l.length)
      (fun j => (invOut l.length).getD j 0) ((wireLens (outW l h)).set z F) j = z (inW l h j) := by
    intro j
    set z' := (wireLens (outW l h)).set z F with hz'
    have hlo : numW (fun i => z' (posI E w l i)) (List.range' 0 (l.length + 1)) = S := by
      rw [numW_range'_zbit _ (l.length + 1) 0 S (fun i hi => by
        rw [zero_add, posI_copy E hi, wsW_lt (by unfold gW; omega)]
        have : (Sum.inr ⟨E + i, by unfold gW; omega⟩ : Xg X E) = outW l h ⟨i, hi⟩ := rfl
        rw [this, hz', wireLens_set_tgt, hFv]), Nat.mod_eq_of_lt hSlt]
    have hoff : ∀ v : X, z' (.inl v) = x v := fun v => by
      rw [hz', wireLens_set_of_not (fun j e => by rw [outW_apply] at e; simp at e)]
      rfl
    have hc : z' (posI E w l (l.length + 1)) = x w := by
      rw [posI_ge E le_rfl, posF_c, hoff]
    have hhi : numW (fun i => z' (posI E w l i)) (List.range' (l.length + 2) l.length) =
        numH l x := by
      have := numW_range'_numL x (fun i => z' (posI E w l i)) w l.reverse (l.length + 2)
        (fun j hj => by
          rw [List.length_reverse] at hj
          rw [posI_ge E (by omega), posF_d E hj, hoff])
      rw [List.length_reverse] at this
      rw [this, numH_eq_numL_reverse]
    apply ZMod.val_injective
    rw [outs, val_getD_numW _ _ _ (by rw [length_invOut]; exact j.2), invG_spec, hlo, hc, hhi,
      hS, sumF, sub_back hglt hnlt]
    have : (inW l h j : Xg X E) = wsW E (E - (l.length + 1) + j) := by
      rw [wsW_lt (by unfold gW; omega)]; rfl
    rw [this, hz, gEnc_ref x y (by omega), zbit_val, hg, Nat.div_div_eq_div_mul, ← pow_add]
  -- the new reference value
  set s := E - (l.length + 1) with hs
  have hE : E = s + (l.length + 1) := by omega
  have hval : (y + Gradient.qftAddend E w l x).val =
      (y.val + (x w).val * numH l x * 2 ^ s) % 2 ^ (s + (l.length + 1)) := by
    rw [ZMod.val_add, Gradient.qftAddend, ZMod.val_natCast, ← hs, Nat.add_mod_mod, ← hE]
  -- the permutation
  rw [addRC, dite_eq_left h, permRC_spec hdisj hinjF (fwdG_WF _) houtF htgtF hinjI
    (invG_WF _) houtI htgtI hworkI hcleanF hcleanI hout0 hinv, ← hF]
  funext v
  rcases v with u | j
  · rw [wireLens_set_of_not (fun k e => by rw [inW_apply] at e; simp at e), hz, gEnc_inl, gEnc_inl]
  · by_cases hj : ∃ i, inW l h i = .inr j
    · obtain ⟨i, hi⟩ := hj
      rw [← hi, wireLens_set_tgt, hFv]
      have hi' : (inW l h i : Xg X E) = wsW E (s + i) := by
        rw [wsW_lt (by unfold gW; omega)]; rfl
      rw [hi', gEnc_ref x _ (by omega)]
      apply ZMod.val_injective
      rw [zbit_val, zbit_val, hval, (top_update (s := s) (k := l.length + 1)).2 i, hS, sumF, hs]
    · push Not at hj
      rw [wireLens_set_of_not hj, hz]
      rcases Nat.lt_or_ge (j : ℕ) s with h1 | h1
      · have hj' : (Sum.inr j : Xg X E) = wsW E j := by rw [wsW_lt j.2]
        rw [hj', gEnc_ref x _ (by omega), gEnc_ref x _ (by omega)]
        apply ZMod.val_injective
        rw [zbit_val, zbit_val, hval, (top_update (s := s) (k := l.length + 1)).1 j h1]
      · rcases Nat.lt_or_ge (j : ℕ) E with h2 | h2
        · exfalso
          apply hj ⟨(j : ℕ) - s, by omega⟩
          rw [inW_apply]
          congr 2
          simp only
          omega
        · rw [enc_gate x y j h2, enc_gate x _ j h2]

end Adder


/-! ### The Fourier transform on the codes -/

section Fourier

/-- Translation of the reference by `a x`. -/
def addPerm (a : St X → ZMod (2 ^ E)) : Equiv.Perm (St X × ZMod (2 ^ E)) where
  toFun q := (q.1, q.2 + a q.1)
  invFun q := (q.1, q.2 - a q.1)
  left_inv q := by simp
  right_inv q := by simp

theorem addM_eq (a : St X → ZMod (2 ^ E)) : Gradient.addM a = permMat (addPerm a) := by
  ext p q
  simp only [Gradient.addM, permMat, of_apply, addPerm, Equiv.coe_fn_mk, Prod.ext_iff]

/-- **The controlled addition on the codes** is `Gradient.addM`. -/
theorem addRC_mul {w : X} {l : List X} (hw : w ∉ l) (hl : l.Nodup) (h : l.length + 1 ≤ E) :
    (RCirc.lower (addRC E w l)).eval * (gEnc E).emb =
      (gEnc E).emb * Gradient.addM (Gradient.qftAddend E w l) := by
  rw [RCirc.eval_lower, Enc.emb, permMat_mul_basisEmb, addM_eq, basisEmb_mul_permMat]
  congr 1
  funext q
  exact addRC_perm hw hl h q.1 q.2

omit [Fintype X] [DecidableEq X] in
theorem kron_one_mul_basisEmb_map {S Y B : Type*} [Fintype S] [DecidableEq S] [Fintype Y]
    [DecidableEq Y] [Fintype B] [DecidableEq B] (M : Matrix S S ℂ) (f : Y → B) :
    (M ⊗ₖ (1 : Matrix B B ℂ)) * basisEmb (fun q : S × Y => (q.1, f q.2)) =
      basisEmb (fun q : S × Y => (q.1, f q.2)) * (M ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext ⟨a, b⟩ ⟨x, y⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (x, f y),
    Finset.sum_eq_single (a, y)]
  · by_cases hb : b = f y <;> simp [basisEmb, kroneckerMap_apply, hb]
  · rintro ⟨x', y'⟩ _ hq
    by_cases hb : b = f y'
    · by_cases hx : a = x'
      · subst hx
        have hy : y' ≠ y := fun e => hq (by rw [e])
        simp [basisEmb, kroneckerMap_apply, hy]
      · simp [basisEmb, hx]
    · simp [basisEmb, hb]
  · simp
  · rintro ⟨a', b'⟩ _ hq
    by_cases e : (a', b') = (x, f y)
    · exact absurd e hq
    · simp [basisEmb, e]
  · simp

theorem gEnc_eq : ((gEnc E).enc : St X × ZMod (2 ^ E) → St (Xg X E)) =
    fun q => (sumSt X (Fin (gW E))).symm (q.1, refSt E q.2) := by
  funext q
  rfl

/-- **A Hadamard on a data wire** acts on the data, the reference untouched. -/
theorem hData_mul (w : X) :
    (EG.H (.inl w) : EG (Xg X E)).mat * (gEnc E).emb =
      (gEnc E).emb * (onWire w matH ⊗ₖ (1 : Matrix (ZMod (2 ^ E)) (ZMod (2 ^ E)) ℂ)) := by
  have e1 : (EG.H (.inl w) : EG (Xg X E)) = (EG.H w).map Sum.inl := rfl
  rw [e1, EG.mat_map_inl, Enc.emb, gEnc_eq, submatrix_equiv_mul_basisEmb]
  simp only [EG.mat]
  rw [kron_one_mul_basisEmb_map, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_id_id, basisEmb_submatrix_equiv]

/-- **The Fourier transform on the wires `l` from the reference**: the transform of the later
wires, the controlled addition into the reference, the Hadamard (`Gradient.qftG`). -/
def qftW (E : ℕ) : List X → ECirc (Xg X E)
  | [] => []
  | w :: l => qftW E l ++ RCirc.lower (addRC E w l) ++ [EG.H (.inl w)]

/-- **The transform on the codes** is `Gradient.qftG`. -/
theorem qftW_mul : ∀ {l : List X}, l.Nodup → l.length ≤ E →
    (qftW E l).eval * (gEnc E).emb = (gEnc E).emb * Gradient.qftG E l
  | [], _, _ => by
    simp only [qftW, ECirc.eval_nil, Matrix.one_mul, Gradient.qftG, Matrix.mul_one]
  | w :: l, hnd, hlen => by
    have hw : w ∉ l := (List.nodup_cons.1 hnd).1
    have hl : l.Nodup := (List.nodup_cons.1 hnd).2
    have hlen' : l.length + 1 ≤ E := by simpa using hlen
    have ih := qftW_mul hl (by omega)
    simp only [qftW, ECirc.eval_append, ECirc.eval_singleton, Gradient.qftG]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ih, ← Matrix.mul_assoc _ (gEnc E).emb,
      addRC_mul hw hl hlen', Matrix.mul_assoc, ← Matrix.mul_assoc _ (gEnc E).emb, hData_mul,
      Matrix.mul_assoc]

/-- **The data with the ideal reference**: the reference in `|g_E⟩`, the copy and gate wires
clean. -/
noncomputable def refJ (E : ℕ) : Matrix (St (Xg X E)) (St X) ℂ :=
  (gEnc E).emb * Gradient.refPort (Gradient.gradState E)

theorem refJ_isometry : (refJ (X := X) E)ᴴ * refJ (X := X) E = 1 := by
  rw [refJ, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((gEnc E).emb)ᴴ,
    (gEnc E).emb_isometry, Matrix.one_mul]
  exact Gradient.refPort_isometry (Gradient.gradState_norm E)

/-- **The phase-gradient Fourier transform is exact on the ideal reference**: the elementary
circuit `qftW E l` implements the binary Fourier transform `fourL l` (output bit-reversed) and
returns the reference. -/
theorem qftW_mul_refJ {l : List X} (hnd : l.Nodup) (hlen : l.length ≤ E) :
    (qftW E l).eval * refJ E = refJ E * fourL l := by
  rw [refJ, ← Matrix.mul_assoc, qftW_mul hnd hlen, Matrix.mul_assoc,
    Gradient.qftG_mul_refPort hnd hlen, ← Matrix.mul_assoc]

/-- The transform with the output in order: the bit reversal after `qftW`. -/
def qftWS (E : ℕ) (l : List X) : ECirc (Xg X E) :=
  qftW E l ++ RCirc.lower (RCirc.relabel Sum.inl (revRC l))

omit [Fintype X] [DecidableEq X] in
theorem permMat_prodCongr_refl {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]
    [DecidableEq Y] (σ : Equiv.Perm S) :
    permMat (Equiv.prodCongr σ (Equiv.refl Y)) = permMat σ ⊗ₖ (1 : Matrix Y Y ℂ) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [permMat, of_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map, Prod.mk.injEq,
    kroneckerMap_apply, Matrix.one_apply]
  by_cases h1 : a = σ a' <;> by_cases h2 : b = b' <;> simp [h1, h2]

/-- **The transform with the output in order is exact on the ideal reference.** -/
theorem qftWS_mul_refJ {l : List X} (hnd : l.Nodup) (hlen : l.length ≤ E) :
    (qftWS E l).eval * refJ E = refJ E * fourS l := by
  have hP : permMat (RCirc.perm (RCirc.relabel (Sum.inl : X → Xg X E) (revRC l))) * (gEnc E).emb =
      (gEnc E).emb * permMat (Equiv.prodCongr (RCirc.perm (revRC l)) (Equiv.refl (ZMod (2 ^ E)))) := by
    rw [Enc.emb, permMat_mul_basisEmb, basisEmb_mul_permMat]
    congr 1
    funext q
    exact RCirc.perm_relabel_inl (revRC l) q.1 (refSt E q.2)
  rw [qftWS, ECirc.eval_append, RCirc.eval_lower, fourS_eq hnd, Matrix.mul_assoc,
    qftW_mul_refJ hnd hlen, ← Matrix.mul_assoc, refJ, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (gEnc E).emb, hP,
    Matrix.mul_assoc, permMat_prodCongr_refl, ← Matrix.mul_assoc (permMat _ ⊗ₖ _),
    Gradient.kron_one_mul_refPort]
  simp only [Matrix.mul_assoc]

/-! ### Counts -/

theorem length_addRC_le (w : X) (l : List X) :
    (RCirc.lower (addRC E w l)).length ≤ 1083 * l.length + 1235 := by
  rw [addRC]
  split_ifs with h
  · have h1 := RCirc.length_lower_le (permRC (inW l h) (outW l h) (posF E w l)
      (2 * l.length + 2) (fwdG l.length) (fun j => (fwdOut l.length).getD j 0) (posI E w l)
      (2 * l.length + 2) (invG l.length) (fun j => (invOut l.length).getD j 0))
    have h2 := length_permRC_le (inW l h) (outW l h) (posF E w l)
      (2 * l.length + 2) (fwdG l.length) (fun j => (fwdOut l.length).getD j 0) (posI E w l)
      (2 * l.length + 2) (invG l.length) (fun j => (invOut l.length).getD j 0)
    rw [length_fwdG, length_invG] at h2
    omega
  · simp [RCirc.lower]

/-- **`qftW` uses at most `618 k (k + 1)` elementary gates** on `k` wires. -/
theorem length_qftW_le : ∀ l : List X, (qftW E l).length ≤ 618 * l.length * (l.length + 1)
  | [] => by simp [qftW]
  | w :: l => by
    have ih := length_qftW_le l
    have h := length_addRC_le (E := E) w l
    simp only [qftW, List.length_append, List.length_cons, List.length_nil]
    nlinarith [ih, h]

theorem length_qftWS_le (l : List X) :
    (qftWS E l).length ≤ 618 * l.length * (l.length + 1) + 57 * l.length * l.length := by
  have h1 := length_qftW_le (E := E) l
  have h2 := RCirc.length_lower_le (RCirc.relabel (Sum.inl : X → Xg X E) (revRC l))
  have h3 := length_revRC_le l
  have h4 : (RCirc.relabel (Sum.inl : X → Xg X E) (revRC l)).length = (revRC l).length := by
    simp [RCirc.relabel]
  rw [h4] at h2
  simp only [qftWS, List.length_append]
  nlinarith

end Fourier

end GradG

end Refined

end LinearQuerySynthesis
