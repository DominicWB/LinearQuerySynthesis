/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.Gadgets
import LinearQuerySynthesis.Refined.ArithCirc
import LinearQuerySynthesis.Elem.AmpEG
import LinearQuerySynthesis.SLWord
import LinearQuerySynthesis.Elem.DenseUAlg

/-!
# The coefficient-selected rotation in elementary gates (Appendix H.4)

The gadget of `Refined.Gadget` (a uniform register, a failure bit, the comparison with the threshold
of the branch, and one amplification round) as a list of `H`, `T`, `T†` and CNOT gates on wires.
The coefficients are read from record wires; no rotation angle is synthesised.

* `zbit`, `numW_range'_zbit`: the bits of a number on consecutive wires.
* **The comparator** `cmpG r`: a straight-line Boolean circuit of `9r + 11` gates on the branch bit
  `β`, the `r`-bit integer `u` and the `r + 1`-bit magnitudes `|a|`, `|b|`; **`cmpG_spec`**: its
  output wire is `[thr(β) ≤ u]`, the threshold `|a|` in branch zero and `|b|` in branch one.
* **The wires** `Wg X r = X ⊕ Fin (10r + 13)`: system wires `X`, among them the record wires
  `cw : Fin (2r + 5) ↪ X` (the bits of `|a|` and `|b|`, their signs, and the target), and the
  workspace (the branch bit, the integer, the failure bit, and the comparator's gate wires, which the
  zero tests reuse).
* **The circuit**: `hW` (Hadamards on the uniform register), `selW` (the signs by `X CZ X` and `CZ`,
  and `-iP` in branch one: `XZ = -iσ_y`, `S†` with `CZ` for `σ_z`, `S†` for a scalar phase),
  `flipC` (the comparator by Bennett's construction into the failure bit), `vW = hW · flipC · selW ·
  hW`, the reflections `refl0W`, `refl1W` (phase oracles of the zero test) and the round
  `roundW = vW · refl1W · vW† · refl0W · vW`. **`length_roundW_le`**: at most `2666r + 4396`
  elementary gates.
* **A system register** `Sys`: an encoding of records `ρ` and the target bit in the system wires
  with the coefficients `a ρ`, `b ρ` on the record wires. `encE`: the gadget's register
  `R × Sp r (ZMod 2)` on the wires, the comparator's wires clean.
* **Exactness on the codes**: `hW_mul` (the Hadamard layer is the uniform preparation `Qh`, a
  unitary with uniform zero column, `Qh_uniform`), `selW_mul` (the selection `Gadget.selM`),
  `flipC_mul` (the comparison `Gadget.flipM`), `refl0W_mul`, `refl1W_mul`, **`vW_mul`** (`V` is
  `Gadget.coefV`) and **`roundW_mul`** (the round is `oaaRound (coefV …) J₀ J₀` for every record).
* **`roundW_impl`**: on the clean workspace (`cleanE`) the round implements `⊕_ρ D_ρ`,
  `D_ρ = c_ρ I - i s_ρ P`, to `8·2^{-r}` whenever `|a ρ|, |b ρ| ≤ 2^r` and `a ρ / 2^r`, `b ρ / 2^r`
  are within `2^{-r}` of `c_ρ`, `s_ρ`; **`roundW_adj_impl`**: the reversed circuit has the same
  error against `⊕_ρ D_ρ†`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace CoefG

open Matrix SLC Elem

/-! ### Bits of a number on wires -/

/-- Bit `i` of `m`, in `ZMod 2`. -/
def zbit (m i : ℕ) : ZMod 2 := ((m / 2 ^ i % 2 : ℕ) : ZMod 2)

theorem zbit_val (m i : ℕ) : (zbit m i).val = m / 2 ^ i % 2 := by
  rw [zbit, ZMod.val_natCast, Nat.mod_mod]

theorem zbit_succ (m i : ℕ) : zbit m (i + 1) = zbit (m / 2) i := by
  unfold zbit
  rw [Nat.div_div_eq_div_mul, pow_succ', mul_comm]

/-- **The number on wires holding the bits of `m`** is `m mod 2^n`. -/
theorem numW_range'_zbit (w : ℕ → ZMod 2) : ∀ (n s m : ℕ), (∀ i < n, w (s + i) = zbit m i) →
    numW w (List.range' s n) = m % 2 ^ n
  | 0, s, m, _ => by simp [numW, Nat.mod_one]
  | n + 1, s, m, h => by
    rw [List.range'_succ, numW]
    have h0 : w s = zbit m 0 := by simpa using h 0 (by omega)
    have ih := numW_range'_zbit w n (s + 1) (m / 2) (fun i hi => by
      have := h (i + 1) (by omega)
      rw [show s + (i + 1) = s + 1 + i by ring] at this
      rw [this, zbit_succ])
    rw [ih, h0, zbit_val, pow_zero, Nat.div_one, pow_succ', Nat.mod_mul]

/-! ### The comparator -/

/-- The integer `u` on the wires `1, …, r`. -/
def uIn (r : ℕ) : List ℕ := List.range' 1 r

/-- `|a|` on the wires `r + 1, …, 2r + 1`. -/
def aIn (r : ℕ) : List ℕ := List.range' (r + 1) (r + 1)

/-- `|b|` on the wires `2r + 2, …, 3r + 2`. -/
def bIn (r : ℕ) : List ℕ := List.range' (2 * r + 2) (r + 1)

/-- The number of inputs of the comparator (the branch bit is wire `0`). -/
def kC (r : ℕ) : ℕ := 3 * r + 3

/-- The first wire of the threshold multiplexer. -/
def kM (r : ℕ) : ℕ := kC r + 1

/-- The threshold wires: `|b|` in branch one, `|a|` in branch zero. -/
def thrW (r : ℕ) : List ℕ := muxOut (kM r) (bIn r) (aIn r)

/-- The first wire of the comparison. -/
def kL (r : ℕ) : ℕ := kM r + 3 * (r + 1)

/-- **The comparator**: a zero top bit for `u` (wire `3r + 3`), the threshold of the branch, and
the comparison `[thr ≤ u]` of two `r + 1`-bit words. -/
def cmpG (r : ℕ) : List Gt :=
  Gt.const 0 :: (muxW (kM r) 0 (bIn r) (aIn r) ++ leW (kL r) (thrW r) (uIn r ++ [kC r]))

/-- The output wire of the comparator. -/
def cmpOut (r : ℕ) : ℕ := leOut (kL r) (thrW r) (uIn r ++ [kC r])

theorem length_bIn (r : ℕ) : (bIn r).length = r + 1 := List.length_range'

theorem length_aIn (r : ℕ) : (aIn r).length = r + 1 := List.length_range'

theorem length_thrW (r : ℕ) : (thrW r).length = r + 1 := by
  rw [thrW, XC.muxOut_length _ _ _ (by rw [length_bIn, length_aIn]), length_bIn]

theorem length_uIn_ext (r : ℕ) : (uIn r ++ [kC r]).length = r + 1 := by
  simp [uIn]

theorem length_muxC (r : ℕ) : (muxW (kM r) 0 (bIn r) (aIn r)).length = 3 * (r + 1) := by
  rw [muxW_length _ _ _ _ (by rw [length_bIn, length_aIn]), length_bIn]

theorem length_leC (r : ℕ) : (leW (kL r) (thrW r) (uIn r ++ [kC r])).length = 6 * (r + 1) + 1 := by
  rw [leW_length _ _ _ (by rw [length_thrW, length_uIn_ext]), length_thrW]

/-- **The size of the comparator**: `9r + 11` gates. -/
theorem length_cmpG (r : ℕ) : (cmpG r).length = 9 * r + 11 := by
  rw [cmpG, List.length_cons, List.length_append, length_muxC, length_leC]
  ring

theorem leW_WF {k : ℕ} {as bs : List ℕ} (hl : as.length = bs.length) (ha : Below k as)
    (hb : Below k bs) : WF k (leW k as bs) := by
  rw [leW]
  refine WF_append (notW_WF k as ha) ?_
  rw [notW_length]
  rw [show Gt.const 1 :: addW (k + as.length + 1) bs (List.range' k as.length) (k + as.length) =
    [Gt.const 1] ++ addW (k + as.length + 1) bs (List.range' k as.length) (k + as.length) from rfl]
  refine WF_append ?_ ?_
  · intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    trivial
  · rw [List.length_singleton]
    exact addW_WF _ _ _ _ (hb.mono (by omega)) ((below_range' k as.length).mono (by omega))
      (by omega)

theorem below_uIn_ext (r : ℕ) : Below (kL r) (uIn r ++ [kC r]) := by
  intro i hi
  simp only [uIn, List.mem_append, List.mem_range', List.mem_singleton, kL, kM, kC] at hi ⊢
  omega

theorem below_thrW (r : ℕ) : Below (kL r) (thrW r) := by
  intro i hi
  have := XC.muxOut_bound (kM r) (bIn r) (aIn r) i hi
  rw [length_bIn] at this
  simp only [kL]
  omega

theorem cmpG_WF (r : ℕ) : WF (kC r) (cmpG r) := by
  rw [cmpG, show Gt.const 0 :: (muxW (kM r) 0 (bIn r) (aIn r) ++ leW (kL r) (thrW r)
    (uIn r ++ [kC r])) = [Gt.const 0] ++ (muxW (kM r) 0 (bIn r) (aIn r) ++ leW (kL r) (thrW r)
    (uIn r ++ [kC r])) from rfl]
  refine WF_append ?_ ?_
  · intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    trivial
  · rw [List.length_singleton]
    refine WF_append ?_ ?_
    · refine XC.muxW_WF _ _ _ _ (by rw [length_bIn, length_aIn]) ?_ ?_ (by omega)
      · intro i hi
        simp only [bIn, List.mem_range'] at hi
        simp only [kC]; omega
      · intro i hi
        simp only [aIn, List.mem_range'] at hi
        simp only [kC]; omega
    · rw [length_muxC]
      exact leW_WF (by rw [length_thrW, length_uIn_ext]) (below_thrW r) (below_uIn_ext r)

/-- The output wire is a wire of the comparator. -/
theorem cmpOut_lt (r : ℕ) : cmpOut r < kC r + (cmpG r).length := by
  rw [length_cmpG, cmpOut, leOut, length_thrW]
  rcases addCarry_mem (kL r + (r + 1) + 1) (uIn r ++ [kC r]) (List.range' (kL r) (r + 1))
      (kL r + (r + 1)) with h | h
  · rw [h]; simp only [kL, kM, kC]; omega
  · rw [addW_length _ _ _ _ (by rw [length_uIn_ext, List.length_range']), length_uIn_ext] at h
    simp only [kL, kM, kC] at h ⊢
    omega

/-- **The comparator is correct**: its output is `[thr ≤ u]`, the threshold `|b|` when the branch
bit is one and `|a|` otherwise. -/
theorem cmpG_spec (r : ℕ) (w : ℕ → ZMod 2) :
    (run w (kC r) (cmpG r) (cmpOut r)).val =
      if (if w 0 = 1 then numW w (bIn r) else numW w (aIn r)) ≤ numW w (uIn r) then 1 else 0 := by
  set w1 := Function.update w (kC r) ((Gt.const 0).val w) with hw1
  have hrun : run w (kC r) (cmpG r) = run (run w1 (kM r) (muxW (kM r) 0 (bIn r) (aIn r))) (kL r)
      (leW (kL r) (thrW r) (uIn r ++ [kC r])) := by
    rw [cmpG, run_cons, run_append, length_muxC]
    rfl
  set w2 := run w1 (kM r) (muxW (kM r) 0 (bIn r) (aIn r)) with hw2
  have hw1lt : ∀ i, i < kC r → w1 i = w i := fun i hi => by
    rw [hw1, Function.update_of_ne (by omega)]
  have hbelowB : Below (kM r) (bIn r) := by
    intro i hi; simp only [bIn, List.mem_range'] at hi; simp only [kM, kC]; omega
  have hbelowA : Below (kM r) (aIn r) := by
    intro i hi; simp only [aIn, List.mem_range'] at hi; simp only [kM, kC]; omega
  have hmux := muxW_spec w1 (kM r) 0 (bIn r) (aIn r) (by rw [length_bIn, length_aIn]) hbelowB
    hbelowA (by unfold kM; omega)
  rw [← hw2] at hmux
  have hle := leW_spec w2 (kL r) (thrW r) (uIn r ++ [kC r])
    (by rw [length_thrW, length_uIn_ext]) (below_thrW r) (below_uIn_ext r)
  rw [hrun, cmpOut, hle, thrW, hmux]
  -- the inputs, read after the first gates
  have h0 : w1 0 = w 0 := hw1lt 0 (by simp [kC])
  have hB : numW w1 (bIn r) = numW w (bIn r) := numW_congr fun i hi => hw1lt i (by
    simp only [bIn, List.mem_range'] at hi; simp only [kC]; omega)
  have hA : numW w1 (aIn r) = numW w (aIn r) := numW_congr fun i hi => hw1lt i (by
    simp only [aIn, List.mem_range'] at hi; simp only [kC]; omega)
  have hU : numW w2 (uIn r ++ [kC r]) = numW w (uIn r) := by
    rw [hw2, numW_run w1 _ (fun i hi => by
      simp only [uIn, List.mem_append, List.mem_range', List.mem_singleton, kM, kC] at hi ⊢
      omega), numW_append, numW]
    have hk : w1 (kC r) = 0 := by rw [hw1, Function.update_self]; rfl
    rw [hk, numW_congr (fun i hi => hw1lt i (by
      simp only [uIn, List.mem_range'] at hi; simp only [kC]; omega)), numW]
    simp
  rw [h0, hB, hA, hU]


/-! ### Wires of the gadget -/

/-- The number of workspace wires: the branch bit and the integer (`r + 1` wires), the failure bit,
and the `9r + 11` gate wires of the comparator, which the zero tests reuse; the last one is the
target of the reflections. -/
def nW (r : ℕ) : ℕ := 10 * r + 13

/-- **The wires of the gadget**: the system wires `X` and the workspace. -/
abbrev Wg (X : Type*) (r : ℕ) := X ⊕ Fin (nW r)

/-- Record index: bit `i` of `|a|`. -/
def iA {r : ℕ} (i : Fin (r + 1)) : Fin (2 * r + 5) := ⟨i, by omega⟩

/-- Record index: bit `i` of `|b|`. -/
def iB {r : ℕ} (i : Fin (r + 1)) : Fin (2 * r + 5) := ⟨r + 1 + i, by omega⟩

/-- Record index: the sign of `a`. -/
def iSa (r : ℕ) : Fin (2 * r + 5) := ⟨2 * r + 2, by omega⟩

/-- Record index: the sign of `b`. -/
def iSb (r : ℕ) : Fin (2 * r + 5) := ⟨2 * r + 3, by omega⟩

/-- Record index: the target qubit. -/
def iT (r : ℕ) : Fin (2 * r + 5) := ⟨2 * r + 4, by omega⟩

variable {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}

/-- Workspace wire `i ≤ r`: the branch bit (`i = 0`) and bit `i - 1` of the integer. -/
def wU (i : Fin (r + 1)) : Wg X r := .inr ⟨i, by unfold nW; omega⟩

/-- The branch bit. -/
def wβ : Wg X r := wU 0

/-- The failure bit. -/
def wF : Wg X r := .inr ⟨r + 1, by unfold nW; omega⟩

/-- The target of the reflections. -/
def wR : Wg X r := .inr ⟨nW r - 1, by unfold nW; omega⟩

/-- The sign wires and the target on the system wires. -/
def wSa (cw : Fin (2 * r + 5) ↪ X) : Wg X r := .inl (cw (iSa r))

def wSb (cw : Fin (2 * r + 5) ↪ X) : Wg X r := .inl (cw (iSb r))

def wT (cw : Fin (2 * r + 5) ↪ X) : Wg X r := .inl (cw (iT r))

/-- **The wires of the comparator**: its inputs `β, u` on the workspace, `|a|, |b|` on the record
wires, its gate wires on the workspace after the failure bit. -/
def cmpPos (cw : Fin (2 * r + 5) ↪ X) (n : ℕ) : Wg X r :=
  if h : n ≤ r then .inr ⟨n, by unfold nW; omega⟩
  else if h' : n ≤ 3 * r + 2 then .inl (cw ⟨n - (r + 1), by omega⟩)
  else .inr ⟨(n - (2 * r + 1)) % nW r, Nat.mod_lt _ (by unfold nW; omega)⟩

/-- **The wires of the zero tests**: the branch bit, the integer and the failure bit, then gate
wires (the comparator's). -/
def ztPos (n : ℕ) : Wg X r := .inr ⟨n % nW r, Nat.mod_lt _ (by unfold nW; omega)⟩

theorem cmpPos_le {cw : Fin (2 * r + 5) ↪ X} {n : ℕ} (h : n ≤ r) :
    cmpPos cw n = .inr ⟨n, by unfold nW; omega⟩ := dite_eq_left h

theorem cmpPos_mid {cw : Fin (2 * r + 5) ↪ X} {n : ℕ} (h1 : r < n) (h2 : n ≤ 3 * r + 2) :
    cmpPos cw n = .inl (cw ⟨n - (r + 1), by omega⟩) := by
  rw [cmpPos, dite_eq_right (by omega), dite_eq_left h2]

theorem cmpPos_hi {cw : Fin (2 * r + 5) ↪ X} {n : ℕ} (h1 : 3 * r + 2 < n) (h2 : n < 12 * r + 14) :
    cmpPos cw n = .inr ⟨n - (2 * r + 1), by unfold nW; omega⟩ := by
  rw [cmpPos, dite_eq_right (by omega), dite_eq_right (by omega)]
  congr 2
  exact Nat.mod_eq_of_lt (by unfold nW; omega)

theorem ztPos_lt {n : ℕ} (h : n < nW r) : (ztPos n : Wg X r) = .inr ⟨n, h⟩ := by
  rw [ztPos]; congr 2; exact Nat.mod_eq_of_lt h

theorem kC_add_length (r : ℕ) : kC r + (cmpG r).length = 12 * r + 14 := by
  rw [length_cmpG, kC]; ring

theorem cmpPos_injBelow (cw : Fin (2 * r + 5) ↪ X) :
    InjBelow (cmpPos cw) (kC r + (cmpG r).length) := by
  rw [kC_add_length]
  intro i j hi hj h
  by_cases hi1 : i ≤ r <;> by_cases hj1 : j ≤ r
  · rw [cmpPos_le hi1, cmpPos_le hj1] at h
    simpa using h
  · by_cases hj2 : j ≤ 3 * r + 2
    · rw [cmpPos_le hi1, cmpPos_mid (by omega) hj2] at h; simp at h
    · rw [cmpPos_le hi1, cmpPos_hi (by omega) hj] at h
      simp only [Sum.inr.injEq, Fin.mk.injEq] at h; omega
  · by_cases hi2 : i ≤ 3 * r + 2
    · rw [cmpPos_le hj1, cmpPos_mid (by omega) hi2] at h; simp at h
    · rw [cmpPos_le hj1, cmpPos_hi (by omega) hi] at h
      simp only [Sum.inr.injEq, Fin.mk.injEq] at h; omega
  · by_cases hi2 : i ≤ 3 * r + 2 <;> by_cases hj2 : j ≤ 3 * r + 2
    · rw [cmpPos_mid (by omega) hi2, cmpPos_mid (by omega) hj2] at h
      have := cw.injective (Sum.inl_injective h)
      simp only [Fin.mk.injEq] at this; omega
    · rw [cmpPos_mid (by omega) hi2, cmpPos_hi (by omega) hj] at h; simp at h
    · rw [cmpPos_hi (by omega) hi, cmpPos_mid (by omega) hj2] at h; simp at h
    · rw [cmpPos_hi (by omega) hi, cmpPos_hi (by omega) hj] at h
      simp only [Sum.inr.injEq, Fin.mk.injEq] at h; omega

theorem cmpPos_ne_wF (cw : Fin (2 * r + 5) ↪ X) {n : ℕ} (hn : n < kC r + (cmpG r).length) :
    cmpPos cw n ≠ wF := by
  rw [kC_add_length] at hn
  by_cases h1 : n ≤ r
  · rw [cmpPos_le h1, wF]; simp only [ne_eq, Sum.inr.injEq, Fin.mk.injEq]; omega
  · by_cases h2 : n ≤ 3 * r + 2
    · rw [cmpPos_mid (by omega) h2, wF]; simp
    · rw [cmpPos_hi (by omega) hn, wF]; simp only [ne_eq, Sum.inr.injEq, Fin.mk.injEq]; omega

/-- The zero tests read `r + 2` inputs and write at most `2r + 6` gate wires. -/
theorem ztPos_injBelow : InjBelow (ztPos (X := X) (r := r)) (3 * r + 8) := by
  intro i j hi hj h
  rw [ztPos_lt (by unfold nW; omega), ztPos_lt (by unfold nW; omega)] at h
  simpa using h

theorem ztPos_ne_wR {n : ℕ} (hn : n < 3 * r + 8) : (ztPos n : Wg X r) ≠ wR := by
  rw [ztPos_lt (by unfold nW; omega), wR]
  simp only [ne_eq, Sum.inr.injEq, Fin.mk.injEq]
  unfold nW; omega

/-! ### The circuit -/

/-- `CZ = H_t · CNOT · H_t`. -/
def czW {W : Type*} (c t : W) : ECirc W := [EG.H t, EG.CNOT c t, EG.H t]

/-- `S† = T†T†`. -/
def sdgW {W : Type*} (i : W) : ECirc W := [EG.Tdg i, EG.Tdg i]

/-- **The Hermitian unitaries of the rotations**: `σ_y`, `σ_z`, and `I` for a scalar phase. -/
inductive PK where
  | y
  | z
  | ph

/-- `σ_y = [[0, -i], [i, 0]]`, written `σ_y |t⟩ = i (-1)^t |t + 1⟩`. -/
noncomputable def sigY : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun t' t => if t' = t + 1 then Complex.I * sgn t else 0

/-- `σ_z = diag(1, -1)`. -/
noncomputable def sigZ : Matrix (ZMod 2) (ZMod 2) ℂ := diagonal sgn

/-- The matrix of a rotation kind. -/
noncomputable def PK.mat : PK → Matrix (ZMod 2) (ZMod 2) ℂ
  | .y => sigY
  | .z => sigZ
  | .ph => 1

/-- `-iP` in branch one: `XZ = -iσ_y`, `S†` with `CZ` for `σ_z`, and `S†` for a phase. -/
def tailW (cw : Fin (2 * r + 5) ↪ X) : PK → ECirc (Wg X r)
  | .y => czW wβ (wT cw) ++ [EG.CNOT wβ (wT cw)]
  | .z => sdgW wβ ++ czW wβ (wT cw)
  | .ph => sdgW wβ

/-- The signs of the coefficients: the sign of `ĉ` in branch zero (`X_β CZ X_β`), the sign of `ŝ`
in branch one. -/
def selHead (cw : Fin (2 * r + 5) ↪ X) : ECirc (Wg X r) :=
  xW wβ ++ czW wβ (wSa cw) ++ xW wβ ++ czW wβ (wSb cw)

/-- **The selection**: the signs, then `-iP` in branch one. -/
def selW (cw : Fin (2 * r + 5) ↪ X) (k : PK) : ECirc (Wg X r) := selHead cw ++ tailW cw k

/-- **The uniform preparation**: Hadamards on the branch bit and the integer. -/
def hW : ECirc (Wg X r) := hLayer (List.ofFn fun i : Fin (r + 1) => (wU i : Wg X r))

/-- **The comparison**: the comparator's output added to the failure bit (Bennett). -/
def flipC (cw : Fin (2 * r + 5) ↪ X) : ECirc (Wg X r) :=
  RCirc.lower (bennett (cmpPos cw) (kC r) (cmpG r) [(cmpOut r, wF)])

/-- **The coefficient-selected rotation** `V = Q† · flip · select · Q` (with `Q = Q†`). -/
def vW (cw : Fin (2 * r + 5) ↪ X) (k : PK) : ECirc (Wg X r) :=
  hW ++ selW cw k ++ flipC cw ++ hW

/-- **The reflection about the clean workspace** `I - 2P₀`: the phase of the zero test of the
branch bit, the integer and the failure bit. -/
noncomputable def refl0W : ECirc (Wg X r) :=
  phaseC ztPos (r + 2) (ztG (r + 2) (r + 2)) (r + 2 + 2 * (r + 2)) wR

/-- **The negated reflection** `-(I - 2P₀)`. -/
noncomputable def refl1W : ECirc (Wg X r) :=
  phaseC ztPos (r + 2) (ztG (r + 2) (r + 2) ++ [Gt.not (r + 2 + 2 * (r + 2))])
    (r + 2 + (2 * (r + 2) + 1)) wR

/-- **One amplification round** `W = -V(I - 2P₀)V†(I - 2P₀)V`, the sign on the second
reflection. -/
noncomputable def roundW (cw : Fin (2 * r + 5) ↪ X) (k : PK) : ECirc (Wg X r) :=
  vW cw k ++ refl0W ++ ECirc.adj (vW cw k) ++ refl1W ++ vW cw k

/-! ### Gate counts -/

theorem length_tailW_le (cw : Fin (2 * r + 5) ↪ X) (k : PK) : (tailW cw k).length ≤ 5 := by
  cases k <;> simp [tailW, czW, sdgW]

theorem length_selW_le (cw : Fin (2 * r + 5) ↪ X) (k : PK) : (selW cw k).length ≤ 23 := by
  have := length_tailW_le cw k
  simp only [selW, selHead, List.length_append, length_xW, czW, List.length_cons, List.length_nil]
  omega

theorem length_flipC_le (cw : Fin (2 * r + 5) ↪ X) : (flipC cw).length ≤ 684 * r + 855 := by
  have h1 := RCirc.length_lower_le (bennett (cmpPos cw) (kC r) (cmpG r) [(cmpOut r, wF)])
  have h2 := length_bennett_le (cmpPos cw) (kC r) (cmpG r) [(cmpOut r, wF)]
  rw [length_cmpG, List.length_singleton] at h2
  rw [flipC]; omega

theorem length_hW : (hW : ECirc (Wg X r)).length = r + 1 := by
  simp [hW]

/-- **`V` uses at most `686r + 880` elementary gates.** -/
theorem length_vW_le (cw : Fin (2 * r + 5) ↪ X) (k : PK) : (vW cw k).length ≤ 686 * r + 880 := by
  have h1 := length_selW_le cw k
  have h2 := length_flipC_le cw
  simp only [vW, List.length_append, length_hW]
  omega

theorem length_refl0W_le : (refl0W : ECirc (Wg X r)).length ≤ 304 * r + 802 := by
  have h := length_phaseC_le (ztPos (X := X) (r := r)) (r + 2) (ztG (r + 2) (r + 2))
    (r + 2 + 2 * (r + 2)) wR
  rw [length_ztG] at h
  exact h.trans_eq (by ring)

theorem length_refl1W_le : (refl1W : ECirc (Wg X r)).length ≤ 304 * r + 954 := by
  have h := length_phaseC_le (ztPos (X := X) (r := r))
    (r + 2) (ztG (r + 2) (r + 2) ++ [Gt.not (r + 2 + 2 * (r + 2))]) (r + 2 + (2 * (r + 2) + 1)) wR
  rw [List.length_append, length_ztG, List.length_singleton] at h
  exact h.trans_eq (by ring)

/-- **One amplification round uses at most `2666r + 4396` elementary gates**, on `nW r = 10r + 13`
workspace wires. -/
theorem length_roundW_le (cw : Fin (2 * r + 5) ↪ X) (k : PK) :
    (roundW cw k).length ≤ 2666 * r + 4396 := by
  have h1 := length_vW_le cw k
  have h2 := length_refl0W_le (X := X) (r := r)
  have h3 := length_refl1W_le (X := X) (r := r)
  simp only [roundW, List.length_append, ECirc.length_adj]
  omega


/-! ### The registers of the gadget on the wires -/

/-- The bits of `Gadget` (`Fin 2`) as wire values (`ZMod 2`). -/
def fz : Fin 2 ≃ ZMod 2 := Equiv.refl _

@[simp] theorem fz_zero : fz 0 = 0 := rfl

@[simp] theorem fz_one : fz 1 = 1 := rfl

theorem fz_add (a b : Fin 2) : fz (a + b) = fz a + fz b := by revert a b; decide

theorem fz_eq_zero_iff (a : Fin 2) : fz a = 0 ↔ a = 0 := by revert a; decide

/-- **The uniform register as bits**: the branch bit, then the binary digits of the integer. -/
def ue (r : ℕ) : Gadget.Unif r ≃ (Fin (r + 1) → ZMod 2) :=
  (Equiv.prodCongr fz (bitsEquiv r)).trans (Fin.consEquiv fun _ => ZMod 2)

theorem ue_zero (r : ℕ) (u : Gadget.Unif r) : ue r u 0 = fz u.1 := by
  rw [ue, Equiv.trans_apply, Fin.consEquiv_apply, Fin.cons_zero]
  rfl

theorem ue_succ (r : ℕ) (u : Gadget.Unif r) (i : Fin r) : ue r u i.succ = zbit u.2 i := by
  rw [ue, Equiv.trans_apply, Fin.consEquiv_apply, Fin.cons_succ]
  apply ZMod.val_injective
  rw [zbit_val]
  exact finFunctionFinEquiv_symm_apply_val (m := 2) (n := r) u.2 i

theorem ue_u0 (r : ℕ) : ue r (Gadget.u0 r) = 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [ue_zero]; rfl
  · rw [ue_succ]; simp [Gadget.u0, zbit]

/-- The workspace: the uniform register on the wires `0, …, r`, the failure bit on `r + 1`, the
gate wires clean. -/
def wsSt (u : Gadget.Unif r) (f : Fin 2) : St (Fin (nW r)) := fun j =>
  if h : (j : ℕ) < r + 1 then ue r u ⟨j, h⟩ else if (j : ℕ) = r + 1 then fz f else 0

/-- **A system register for the gadget**: an encoding of records `ρ ∈ R` and the target bit in the
system wires, the coefficients `a ρ`, `b ρ` stored on the record wires `cw` (magnitude bits and
sign), the target on its wire. -/
structure Sys (r : ℕ) (cw : Fin (2 * r + 5) ↪ X) (R : Type*) where
  /-- The encoding of the records and the target. -/
  E : Enc (R × ZMod 2) X
  /-- The cosine numerator. -/
  a : R → ℤ
  /-- The sine numerator. -/
  b : R → ℤ
  tgt : ∀ ρ t, E.enc (ρ, t) = Function.update (E.enc (ρ, 0)) (cw (iT r)) t
  abit : ∀ ρ t (i : Fin (r + 1)), E.enc (ρ, t) (cw (iA i)) = zbit (a ρ).natAbs i
  bbit : ∀ ρ t (i : Fin (r + 1)), E.enc (ρ, t) (cw (iB i)) = zbit (b ρ).natAbs i
  asgn : ∀ ρ t, E.enc (ρ, t) (cw (iSa r)) = if a ρ < 0 then 1 else 0
  bsgn : ∀ ρ t, E.enc (ρ, t) (cw (iSb r)) = if b ρ < 0 then 1 else 0
  alt : ∀ ρ, (a ρ).natAbs < 2 ^ (r + 1)
  blt : ∀ ρ, (b ρ).natAbs < 2 ^ (r + 1)

variable {cw : Fin (2 * r + 5) ↪ X} {R : Type*}

/-- **The code of a state of the gadget**: the record and target on the system wires, the uniform
register and the failure bit on the workspace, every gate wire clean. -/
def encB (S : Sys r cw R) (q : R × Gadget.Sp r (ZMod 2)) : St (Wg X r) :=
  Sum.elim (S.E.enc (q.1, q.2.2.2)) (wsSt q.2.1 q.2.2.1)

/-- The decoding. -/
def decB (S : Sys r cw R) (x : St (Wg X r)) : R × Gadget.Sp r (ZMod 2) :=
  ((S.E.dec (x ∘ Sum.inl)).1,
    ((ue r).symm fun i => x (wU i), fz.symm (x wF), (S.E.dec (x ∘ Sum.inl)).2))

theorem encB_inl (S : Sys r cw R) (q : R × Gadget.Sp r (ZMod 2)) (y : X) :
    encB S q (.inl y) = S.E.enc (q.1, q.2.2.2) y := rfl

theorem encB_wU (S : Sys r cw R) (q : R × Gadget.Sp r (ZMod 2)) (i : Fin (r + 1)) :
    encB S q (wU i) = ue r q.2.1 i := by
  simp only [encB, wU, Sum.elim_inr, wsSt]
  rw [dite_eq_left i.2]

theorem encB_wβ (S : Sys r cw R) (q : R × Gadget.Sp r (ZMod 2)) :
    encB S q wβ = fz q.2.1.1 := by
  rw [wβ, encB_wU, ue_zero]

theorem encB_wF (S : Sys r cw R) (q : R × Gadget.Sp r (ZMod 2)) :
    encB S q wF = fz q.2.2.1 := by
  simp only [encB, wF, Sum.elim_inr, wsSt]
  rw [dite_eq_right (by omega)]
  simp

theorem encB_inr_gt (S : Sys r cw R) (q : R × Gadget.Sp r (ZMod 2)) (j : Fin (nW r))
    (hj : r + 1 < (j : ℕ)) : encB S q (.inr j) = 0 := by
  simp only [encB, Sum.elim_inr, wsSt]
  rw [dite_eq_right (by omega), ite_eq_right (by omega)]

theorem encB_wT (S : Sys r cw R) (q : R × Gadget.Sp r (ZMod 2)) : encB S q (wT cw) = q.2.2.2 := by
  rw [wT, encB_inl, S.tgt, Function.update_self]

theorem encB_wSa (S : Sys r cw R) (q : R × Gadget.Sp r (ZMod 2)) :
    encB S q (wSa cw) = if S.a q.1 < 0 then 1 else 0 := by
  rw [wSa, encB_inl, S.asgn]

theorem encB_wSb (S : Sys r cw R) (q : R × Gadget.Sp r (ZMod 2)) :
    encB S q (wSb cw) = if S.b q.1 < 0 then 1 else 0 := by
  rw [wSb, encB_inl, S.bsgn]

theorem decB_encB (S : Sys r cw R) (q : R × Gadget.Sp r (ZMod 2)) : decB S (encB S q) = q := by
  obtain ⟨ρ, u, f, t⟩ := q
  have h1 : (encB S (ρ, u, f, t)) ∘ Sum.inl = S.E.enc (ρ, t) := rfl
  have h2 : (fun i => encB S (ρ, u, f, t) (wU i)) = ue r u := funext fun i => encB_wU S _ i
  simp only [decB, h1, S.E.dec_enc, h2, Equiv.symm_apply_apply, encB_wF]

/-- **The encoding of the gadget's register on the wires.** -/
def encE (S : Sys r cw R) : Enc (R × Gadget.Sp r (ZMod 2)) (Wg X r) :=
  ⟨encB S, decB S, decB_encB S⟩

theorem encE_emb (S : Sys r cw R) : (encE S).emb = basisEmb (encB S) := rfl

/-! ### The Hadamard layer is the uniform preparation -/

/-- **The Hadamard transform on the uniform register.** -/
noncomputable def Qh (r : ℕ) : Matrix (Gadget.Unif r) (Gadget.Unif r) ℂ :=
  Matrix.of fun p q => ∏ i : Fin (r + 1), matH (ue r p i) (ue r q i)

theorem Qh_eq (r : ℕ) : Qh r = (hadamard (r + 1)).submatrix (ue r) (ue r) := by
  ext p q
  simp [Qh, hadamard_apply_prod]

theorem Qh_mem_unitaryGroup (r : ℕ) : Qh r ∈ unitaryGroup (Gadget.Unif r) ℂ := by
  rw [Qh_eq]
  exact Gadget.submatrix_equiv_mem_unitaryGroup (hadamard_mem_unitaryGroup _) _

theorem Qh_conjTranspose (r : ℕ) : (Qh r)ᴴ = Qh r := by
  rw [Qh_eq, conjTranspose_submatrix, hadamard_conjTranspose]

/-- **The zero column of `Q` is uniform.** -/
theorem Qh_uniform (r : ℕ) (u : Gadget.Unif r) :
    star (Qh r u (Gadget.u0 r)) * Qh r u (Gadget.u0 r) = 1 / 2 ^ (r + 1) := by
  have h : Qh r u (Gadget.u0 r) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (r + 1) := by
    simp only [Qh, of_apply, ue_u0, Pi.zero_apply, matH, mul_zero]
    simp [sgn]
  rw [h, star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_pow, sqrt_two_inv_sq,
    div_pow, one_pow]

theorem prepM_Qh_conjTranspose (r : ℕ) {T : Type*} [Fintype T] [DecidableEq T] :
    (Gadget.prepM (T := T) r (Qh r))ᴴ = Gadget.prepM r (Qh r) := by
  rw [Gadget.prepM_eq, conjTranspose_kronecker, Qh_conjTranspose, conjTranspose_one]

theorem mem_ofFn_wU (w : Wg X r) :
    w ∈ List.ofFn (fun i : Fin (r + 1) => (wU i : Wg X r)) ↔
      ∃ j : Fin (nW r), w = .inr j ∧ (j : ℕ) < r + 1 := by
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl, i.2⟩
  · rintro ⟨j, rfl, hj⟩
    exact ⟨⟨j, hj⟩, rfl⟩

/-- **The wires off the Hadamard layer** determine the record, the target and the failure bit. -/
theorem agree_iff (S : Sys r cw R) (x : St (Wg X r)) (q : R × Gadget.Sp r (ZMod 2)) :
    (∀ w, w ∉ List.ofFn (fun i : Fin (r + 1) => (wU i : Wg X r)) → x w = encB S q w) ↔
      x = encB S (decB S x) ∧ (decB S x).1 = q.1 ∧ (decB S x).2.2 = q.2.2 := by
  constructor
  · intro h
    have hinl : x ∘ Sum.inl = S.E.enc (q.1, q.2.2.2) := funext fun y => by
      have := h (.inl y) (by rw [mem_ofFn_wU]; rintro ⟨j, hj, -⟩; cases hj)
      simpa [encB_inl] using this
    have hdec : S.E.dec (x ∘ Sum.inl) = (q.1, q.2.2.2) := by rw [hinl, S.E.dec_enc]
    have hF : x wF = fz q.2.2.1 := by
      rw [h wF (by
        rw [mem_ofFn_wU]; rintro ⟨j, hj, hj'⟩
        simp only [wF, Sum.inr.injEq] at hj; subst hj; simp at hj'), encB_wF]
    refine ⟨?_, ?_, ?_⟩
    · funext w
      rcases w with y | j
      · rw [encB_inl]
        simp only [decB, hdec]
        exact (congrFun hinl y)
      · by_cases hj : (j : ℕ) < r + 1
        · have e1 : (Sum.inr j : Wg X r) = wU ⟨j, hj⟩ := rfl
          rw [e1, encB_wU]
          simp only [decB, Equiv.apply_symm_apply]
        · by_cases hj' : (j : ℕ) = r + 1
          · have e1 : (Sum.inr j : Wg X r) = wF := by
              simp only [wF, Sum.inr.injEq]; exact Fin.ext hj'
            rw [e1, encB_wF]
            simp only [decB, Equiv.apply_symm_apply]
          · rw [encB_inr_gt S _ j (by omega), h (.inr j) (by
              rw [mem_ofFn_wU]; rintro ⟨j', hj1, hj2⟩
              simp only [Sum.inr.injEq] at hj1; subst hj1; exact hj hj2), encB_inr_gt S _ j
              (by omega)]
    · simp [decB, hdec]
    · simp only [decB, hdec, hF, Equiv.symm_apply_apply]
  · rintro ⟨hx, h1, h2⟩ w hw
    rw [hx]
    rcases w with y | j
    · rw [encB_inl, encB_inl, h1, h2]
    · have hj : r + 1 ≤ (j : ℕ) := by
        by_contra hj
        exact hw ((mem_ofFn_wU _).2 ⟨j, rfl, by omega⟩)
      by_cases hj' : (j : ℕ) = r + 1
      · have e1 : (Sum.inr j : Wg X r) = wF := by
          simp only [wF, Sum.inr.injEq]; exact Fin.ext hj'
        rw [e1, encB_wF, encB_wF, h2]
      · rw [encB_inr_gt S _ j (by omega), encB_inr_gt S _ j (by omega)]

variable [Fintype R] [DecidableEq R]

/-- **The Hadamard layer prepares the uniform register**: `hW ∘ enc = enc ∘ (I ⊗ Q)`, `Q` the
Hadamard transform `Qh`. -/
theorem hW_mul (S : Sys r cw R) :
    (hW : ECirc (Wg X r)).eval * (encE S).emb =
      (encE S).emb * ctrl (fun _ : R => Gadget.prepM r (Qh r)) := by
  have hnd : (List.ofFn fun i : Fin (r + 1) => (wU i : Wg X r)).Nodup := by
    rw [List.nodup_ofFn]
    intro i j h
    simpa [wU, Fin.ext_iff] using h
  ext x q
  rw [encE_emb, mul_basisEmb_apply, basisEmb_mul_apply_of_leftInv (decB_encB S), hW, eval_hLayer,
    prodWires_apply _ _ hnd]
  by_cases hag : ∀ w, w ∉ List.ofFn (fun i : Fin (r + 1) => (wU i : Wg X r)) → x w = encB S q w
  · rw [ite_eq_left hag]
    obtain ⟨hx, h1, h2⟩ := (agree_iff S x q).1 hag
    rw [ite_eq_left hx, ctrl_apply, ite_eq_left h1, Gadget.prepM, of_apply, ite_eq_left h2, Qh, of_apply,
      List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Function.comp_apply]
    rw [encB_wU]
    congr 1
    have : (fun i => x (wU i)) = ue r (decB S x).2.1 := by
      simp only [decB, Equiv.apply_symm_apply]
    exact (congrFun this i)
  · rw [ite_eq_right hag]
    split_ifs with hx
    · rw [ctrl_apply]
      split_ifs with h1
      · rw [Gadget.prepM, of_apply,
          ite_eq_right (fun h2 => hag ((agree_iff S x q).2 ⟨hx, h1, h2⟩))]
      · rfl
    · rfl


/-! ### The gates of the selection as matrices -/

/-- `CZ = H_t · CNOT · H_t` is the diagonal of `(-1)^{x_c x_t}`. -/
theorem eval_czW {W : Type*} [DecidableEq W] [Fintype W] {c t : W} (h : c ≠ t) :
    (czW c t).eval = diagonal fun x => sgn (x c * x t) := by
  have key : ∀ q : ZMod 2, matH * (if q = 0 then 1 else matX) * matH =
      diagonal fun b => sgn (q * b) := by
    intro q
    rw [← matH_sgn_matH q]
    calc matH * (matH * diagonal (fun c => sgn (q * c)) * matH) * matH
        = (matH * matH) * diagonal (fun c => sgn (q * c)) * (matH * matH) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal (fun c => sgn (q * c)) := by
          rw [matH_mul_matH, Matrix.one_mul, Matrix.mul_one]
  simp only [czW, ECirc.eval_cons, ECirc.eval_nil, Matrix.one_mul, EG.mat]
  rw [cnotPerm, dite_eq_right h, permMat_flipW, onWire, ctrlW_mul, ctrlW_mul, diagonal_eq_ctrlW t]
  congr 1
  funext ρ
  rw [key]
  congr 1
  funext b
  rw [split_symm_apply_self, split_symm_apply_ne h]

/-- The phase of `S† = T†T†`. -/
noncomputable def sdgPh (b : ZMod 2) : ℂ := star (tph b) * star (tph b)

theorem sdgPh_zero : sdgPh 0 = 1 := by simp [sdgPh, tph]

theorem sdgPh_one : sdgPh 1 = -Complex.I := by
  have h0 : (1 : ZMod 2).val = 1 := by decide
  have h1 : tph 1 = ω := by rw [tph, h0, pow_one]
  rw [sdgPh, h1, ← star_mul', ← sq, ω_sq, Complex.star_def, Complex.conj_I]

theorem eval_sdgW {W : Type*} [DecidableEq W] [Fintype W] (i : W) :
    (sdgW i).eval = diagonal fun x => sdgPh (x i) := by
  simp only [sdgW, ECirc.eval_cons, ECirc.eval_nil, Matrix.one_mul, EG.mat_Tdg,
    diagonal_mul_diagonal]
  rfl

theorem wSa_ne_wβ (cw : Fin (2 * r + 5) ↪ X) : (wSa cw : Wg X r) ≠ wβ := by
  simp [wSa, wβ, wU]

theorem wβ_ne_wSa (cw : Fin (2 * r + 5) ↪ X) : (wβ : Wg X r) ≠ wSa cw := (wSa_ne_wβ cw).symm

theorem wβ_ne_wSb (cw : Fin (2 * r + 5) ↪ X) : (wβ : Wg X r) ≠ wSb cw := by
  simp [wSb, wβ, wU]

theorem wβ_ne_wT (cw : Fin (2 * r + 5) ↪ X) : (wβ : Wg X r) ≠ wT cw := by
  simp [wT, wβ, wU]

theorem xPerm_mul_self {W : Type*} [DecidableEq W] [Fintype W] (i : W) :
    xPerm i * xPerm i = 1 := RCirc.RG.perm_mul_self (RG.X i)

/-- **The signs**: `sgn(ĉ)` in branch zero, `sgn(ŝ)` in branch one. -/
theorem eval_selHead (cw : Fin (2 * r + 5) ↪ X) :
    (selHead cw : ECirc (Wg X r)).eval =
      diagonal fun x => sgn (x wβ * x (wSb cw)) * sgn ((x wβ + 1) * x (wSa cw)) := by
  simp only [selHead, ECirc.eval_append, eval_xW, eval_czW (wβ_ne_wSa cw),
    eval_czW (wβ_ne_wSb cw)]
  rw [permMat_diagonal_permMat' _ (xPerm_mul_self _), diagonal_mul_diagonal]
  congr 1

/-! ### The selection on the codes -/

/-- The sign `sgn(a)` as the phase of a sign bit. -/
theorem sgnZ_eq (a : ℤ) : Gadget.sgnZ a = sgn (if a < 0 then 1 else 0) := by
  unfold Gadget.sgnZ sgn
  split_ifs <;> simp_all

/-- **The signs at a code**, by branch. -/
theorem head_val (β : Fin 2) (a b : ℤ) :
    sgn (fz β * (if b < 0 then 1 else 0)) * sgn ((fz β + 1) * (if a < 0 then 1 else 0)) =
      if β = 0 then Gadget.sgnZ a else Gadget.sgnZ b := by
  rw [sgnZ_eq, sgnZ_eq]
  have e : (1 + 1 : ZMod 2) = 0 := rfl
  fin_cases β
  · simp [sgn]
  · simp [sgn, e]

theorem ctrl_diagonal {Γ κ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype κ] [DecidableEq κ]
    (d : Γ → κ → ℂ) : ctrl (fun z => diagonal (d z)) = diagonal fun q => d q.1 q.2 := by
  ext ⟨z, k⟩ ⟨z', k'⟩
  simp only [ctrl_apply, diagonal_apply, Prod.mk.injEq]
  by_cases h1 : z = z' <;> by_cases h2 : k = k' <;> simp [h1, h2]

/-- The selection of a diagonal `P` is diagonal. -/
theorem selM_diagonal (a b : ℤ) (p : ZMod 2 → ℂ) :
    Gadget.selM (T := ZMod 2) r a b (diagonal p) = diagonal fun s =>
      if s.1.1 = 0 then Gadget.sgnZ a else -Complex.I * Gadget.sgnZ b * p s.2.2 := by
  ext ⟨u', f', t'⟩ ⟨u, f, t⟩
  by_cases h1 : u' = u
  · subst h1
    by_cases h2 : f' = f
    · subst h2
      by_cases h3 : t' = t
      · subst h3
        by_cases h4 : u'.1 = 0
        · simp [Gadget.selM, Gadget.branchOp, h4]
        · simp [Gadget.selM, Gadget.branchOp, h4]
      · by_cases h4 : u'.1 = 0
        · simp [Gadget.selM, Gadget.branchOp, h4, h3]
        · simp [Gadget.selM, Gadget.branchOp, h4, h3]
    · simp [Gadget.selM, h2]
  · simp [Gadget.selM, h1]

theorem sigZ_eq : sigZ = diagonal sgn := rfl

theorem one_eq_diagonal : (1 : Matrix (ZMod 2) (ZMod 2) ℂ) = diagonal fun _ => 1 := diagonal_one.symm

theorem encB_val (S : Sys r cw R) (ρ : R) (β : Fin 2) (u : Fin (2 ^ r)) (f : Fin 2) (t : ZMod 2) :
    encB S (ρ, (β, u), f, t) wβ = fz β ∧ encB S (ρ, (β, u), f, t) (wT cw) = t ∧
      encB S (ρ, (β, u), f, t) (wSa cw) = (if S.a ρ < 0 then 1 else 0) ∧
      encB S (ρ, (β, u), f, t) (wSb cw) = (if S.b ρ < 0 then 1 else 0) :=
  ⟨encB_wβ S _, encB_wT S _, encB_wSa S _, encB_wSb S _⟩

/-- **The selection with `σ_z`.** -/
theorem selW_mul_z (S : Sys r cw R) :
    (selW cw .z).eval * (encE S).emb =
      (encE S).emb * ctrl (fun ρ => Gadget.selM r (S.a ρ) (S.b ρ) (PK.mat .z)) := by
  simp only [selW, tailW, ECirc.eval_append, eval_selHead, eval_sdgW, eval_czW (wβ_ne_wT cw),
    diagonal_mul_diagonal]
  rw [encE_emb, diagonal_mul_basisEmb, PK.mat, sigZ_eq]
  simp only [selM_diagonal]
  rw [ctrl_diagonal]
  congr 2
  funext ⟨ρ, ⟨β, u⟩, f, t⟩
  obtain ⟨h1, h2, h3, h4⟩ := encB_val S ρ β u f t
  rw [h1, h2, h3, h4]
  rw [show ∀ x y z w : ℂ, x * y * (z * w) = (z * w) * (y * x) from fun _ _ _ _ => by ring,
    head_val]
  have hb : β = 0 ∨ β = 1 := by fin_cases β <;> simp
  rcases hb with rfl | rfl
  · simp only [fz_zero, zero_mul, sdgPh_zero, ite_true]
    simp [sgn]
  · simp only [fz_one, one_mul, sdgPh_one, one_ne_zero, ite_false]
    ring

/-- **The selection with a scalar phase.** -/
theorem selW_mul_ph (S : Sys r cw R) :
    (selW cw .ph).eval * (encE S).emb =
      (encE S).emb * ctrl (fun ρ => Gadget.selM r (S.a ρ) (S.b ρ) (PK.mat .ph)) := by
  simp only [selW, tailW, ECirc.eval_append, eval_selHead, eval_sdgW, diagonal_mul_diagonal]
  rw [encE_emb, diagonal_mul_basisEmb, PK.mat, one_eq_diagonal]
  simp only [selM_diagonal]
  rw [ctrl_diagonal]
  congr 2
  funext ⟨ρ, ⟨β, u⟩, f, t⟩
  obtain ⟨h1, h2, h3, h4⟩ := encB_val S ρ β u f t
  rw [h1, h3, h4]
  rw [show ∀ y z w : ℂ, y * (z * w) = (z * w) * y from fun _ _ _ => by ring, head_val]
  have hb : β = 0 ∨ β = 1 := by fin_cases β <;> simp
  rcases hb with rfl | rfl
  · simp only [fz_zero, sdgPh_zero, ite_true, mul_one]
  · simp only [fz_one, sdgPh_one, one_ne_zero, ite_false]
    ring


/-! ### The selection with `σ_y` -/

/-- The flip of the target in branch one. -/
def tflip (r : ℕ) : Equiv.Perm (Gadget.Sp r (ZMod 2)) where
  toFun s := (s.1, s.2.1, s.2.2 + fz s.1.1)
  invFun s := (s.1, s.2.1, s.2.2 + fz s.1.1)
  left_inv s := by
    obtain ⟨u, f, t⟩ := s
    simp only [Prod.mk.injEq, true_and]
    generalize fz u.1 = c; revert c t; decide
  right_inv s := by
    obtain ⟨u, f, t⟩ := s
    simp only [Prod.mk.injEq, true_and]
    generalize fz u.1 = c; revert c t; decide

theorem sigY_eq : sigY = permMat (Equiv.addRight (1 : ZMod 2)) * diagonal fun t => Complex.I * sgn t := by
  ext t' t
  simp only [sigY, of_apply, permMat, mul_diagonal, Equiv.coe_addRight]
  by_cases h : t' = t + 1 <;> simp [h]

/-- **The selection of `σ_y`**: `XZ = -iσ_y` in branch one. -/
theorem selM_sigY (a b : ℤ) :
    Gadget.selM r a b sigY = permMat (tflip r) * diagonal fun s =>
      if s.1.1 = 0 then Gadget.sgnZ a else Gadget.sgnZ b * sgn s.2.2 := by
  ext ⟨u', f', t'⟩ ⟨u, f, t⟩
  simp only [Gadget.selM, of_apply, Gadget.branchOp, mul_diagonal, permMat, tflip,
    Equiv.coe_fn_mk, Prod.mk.injEq]
  by_cases h1 : u' = u
  · subst h1
    by_cases h2 : f' = f
    · subst h2
      by_cases h4 : u'.1 = 0
      · by_cases h3 : t' = t
        · subst h3; simp [h4]
        · simp [h4, h3]
      · have ho : fz u'.1 = 1 := by
          have : u'.1 = 1 := by revert h4; generalize u'.1 = c; revert c; decide
          rw [this]; rfl
        simp only [h4, ho, ite_false, true_and, Matrix.smul_apply, sigY, of_apply, smul_eq_mul]
        by_cases h3 : t' = t + 1
        · simp only [h3, ite_true, one_mul]
          linear_combination (-(Gadget.sgnZ b * sgn t)) * Complex.I_mul_I
        · simp [h3]
    · simp [h2]
  · simp [h1]

theorem ctrl_permMat {Γ κ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype κ] [DecidableEq κ]
    (σ : Equiv.Perm κ) :
    ctrl (fun _ : Γ => permMat σ) = permMat (Equiv.prodCongr (Equiv.refl Γ) σ) := by
  ext ⟨z, k⟩ ⟨z', k'⟩
  simp only [ctrl_apply, permMat, of_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map,
    Prod.mk.injEq]
  by_cases h : z = z' <;> simp [h]

theorem encB_tflip (S : Sys r cw R) (q : R × Gadget.Sp r (ZMod 2)) :
    cnotPerm wβ (wT cw) (encB S q) = encB S (q.1, tflip r q.2) := by
  rw [cnotPerm_apply (wβ_ne_wT cw)]
  funext w
  by_cases hw : w = wT cw
  · subst hw
    rw [Function.update_self, encB_wT, encB_wT, encB_wβ]
    rfl
  · rw [Function.update_of_ne hw]
    rcases w with y | j
    · have hy : y ≠ cw (iT r) := fun h => hw (by rw [h]; rfl)
      show S.E.enc (q.1, q.2.2.2) y = S.E.enc (q.1, q.2.2.2 + fz q.2.1.1) y
      rw [S.tgt q.1 q.2.2.2, S.tgt q.1 (q.2.2.2 + fz q.2.1.1), Function.update_of_ne hy,
        Function.update_of_ne hy]
    · rfl

theorem eval_selW_y (cw : Fin (2 * r + 5) ↪ X) :
    (selW cw .y : ECirc (Wg X r)).eval = permMat (cnotPerm wβ (wT cw)) * diagonal fun x =>
      sgn (x wβ * x (wT cw)) * (sgn (x wβ * x (wSb cw)) * sgn ((x wβ + 1) * x (wSa cw))) := by
  simp only [selW, tailW, ECirc.eval_append, eval_selHead, eval_czW (wβ_ne_wT cw),
    ECirc.eval_singleton, EG.mat]
  rw [Matrix.mul_assoc, diagonal_mul_diagonal]

/-- **The selection with `σ_y`.** -/
theorem selW_mul_y (S : Sys r cw R) :
    (selW cw .y).eval * (encE S).emb =
      (encE S).emb * ctrl (fun ρ => Gadget.selM r (S.a ρ) (S.b ρ) (PK.mat .y)) := by
  rw [eval_selW_y, encE_emb, Matrix.mul_assoc, diagonal_mul_basisEmb, ← Matrix.mul_assoc,
    permMat_mul_basisEmb]
  simp only [encB_tflip]
  rw [show (fun q : R × Gadget.Sp r (ZMod 2) => encB S (q.1, tflip r q.2)) =
      fun q => encB S (Equiv.prodCongr (Equiv.refl R) (tflip r) q) from rfl,
    ← basisEmb_mul_permMat, Matrix.mul_assoc, PK.mat]
  simp only [selM_sigY]
  rw [← ctrl_mul_ctrl, ctrl_permMat, ctrl_diagonal]
  congr 3
  funext ⟨ρ, ⟨β, u⟩, f, t⟩
  obtain ⟨h1, h2, h3, h4⟩ := encB_val S ρ β u f t
  rw [h1, h2, h3, h4, mul_comm, head_val]
  have hb : β = 0 ∨ β = 1 := by fin_cases β <;> simp
  rcases hb with rfl | rfl
  · simp [sgn]
  · simp

/-- **The selection**, for each kind. -/
theorem selW_mul (S : Sys r cw R) (k : PK) :
    (selW cw k).eval * (encE S).emb =
      (encE S).emb * ctrl (fun ρ => Gadget.selM r (S.a ρ) (S.b ρ) (PK.mat k)) := by
  cases k
  · exact selW_mul_y S
  · exact selW_mul_z S
  · exact selW_mul_ph S

/-! ### The comparison on the codes -/

/-- **The comparator on a code** computes the failure bit `failB`. -/
theorem cmp_run (S : Sys r cw R) (q : R × Gadget.Sp r (ZMod 2)) :
    run (fun i => encB S q (cmpPos cw i)) (kC r) (cmpG r) (cmpOut r) =
      fz (Gadget.failB r (S.a q.1) (S.b q.1) q.2.1) := by
  apply ZMod.val_injective
  rw [cmpG_spec]
  have h0 : encB S q (cmpPos cw 0) = fz q.2.1.1 := by
    rw [cmpPos_le (by omega)]
    exact encB_wβ S q
  have hU : numW (fun i => encB S q (cmpPos cw i)) (uIn r) = (q.2.1.2 : ℕ) := by
    rw [uIn, numW_range'_zbit _ r 1 q.2.1.2 (fun i hi => by
      rw [cmpPos_le (by omega)]
      have : (Sum.inr ⟨1 + i, by unfold nW; omega⟩ : Wg X r) = wU (Fin.succ ⟨i, hi⟩) := by
        simp only [wU, Fin.succ_mk, Sum.inr.injEq, Fin.mk.injEq]; omega
      rw [this, encB_wU, ue_succ]), Nat.mod_eq_of_lt q.2.1.2.2]
  have hA : numW (fun i => encB S q (cmpPos cw i)) (aIn r) = (S.a q.1).natAbs := by
    rw [aIn, numW_range'_zbit _ (r + 1) (r + 1) (S.a q.1).natAbs (fun i hi => by
      rw [cmpPos_mid (by omega) (by omega), encB_inl]
      have : (⟨r + 1 + i - (r + 1), by omega⟩ : Fin (2 * r + 5)) = iA ⟨i, hi⟩ := by
        simp only [iA, Fin.mk.injEq]; omega
      rw [this, S.abit]), Nat.mod_eq_of_lt (S.alt q.1)]
  have hB : numW (fun i => encB S q (cmpPos cw i)) (bIn r) = (S.b q.1).natAbs := by
    rw [bIn, numW_range'_zbit _ (r + 1) (2 * r + 2) (S.b q.1).natAbs (fun i hi => by
      rw [cmpPos_mid (by omega) (by omega), encB_inl]
      have : (⟨2 * r + 2 + i - (r + 1), by omega⟩ : Fin (2 * r + 5)) = iB ⟨i, hi⟩ := by
        simp only [iB, Fin.mk.injEq]; omega
      rw [this, S.bbit]), Nat.mod_eq_of_lt (S.blt q.1)]
  rw [h0, hU, hA, hB]
  obtain ⟨⟨β, u⟩, f, t⟩ := q.2
  simp only [Gadget.failB, Gadget.thrB]
  have hb : β = 0 ∨ β = 1 := by fin_cases β <;> simp
  rcases hb with rfl | rfl
  · simp only [fz_zero, zero_ne_one, ite_false, ite_true]
    split_ifs <;> rfl
  · simp only [fz_one, ite_true, one_ne_zero, ite_false]
    split_ifs <;> rfl


/-- The comparison on the register: `flipFun` of `Gadget`, for each record. -/
def flipR (S : Sys r cw R) : Equiv.Perm (R × Gadget.Sp r (ZMod 2)) where
  toFun q := (q.1, Gadget.flipFun (S.a q.1) (S.b q.1) q.2)
  invFun q := (q.1, Gadget.flipFun (S.a q.1) (S.b q.1) q.2)
  left_inv q := by simp [Gadget.flipFun_flipFun]
  right_inv q := by simp [Gadget.flipFun_flipFun]

theorem encB_flip (S : Sys r cw R) (q : R × Gadget.Sp r (ZMod 2)) :
    RCirc.perm (bennett (cmpPos cw) (kC r) (cmpG r) [(cmpOut r, wF)]) (encB S q) =
      encB S (flipR S q) := by
  have hnd : ([(cmpOut r, (wF : Wg X r))].map Prod.snd).Nodup := by simp
  have hout : ∀ o ∈ [(cmpOut r, (wF : Wg X r))], o.1 < kC r + (cmpG r).length := by
    simp [cmpOut_lt]
  have htgt : ∀ o ∈ [(cmpOut r, (wF : Wg X r))], ∀ n, n < kC r + (cmpG r).length →
      cmpPos cw n ≠ o.2 := by
    simp only [List.mem_singleton, forall_eq]
    exact fun n hn => cmpPos_ne_wF cw hn
  have hcl : Clean (cmpPos cw) (kC r) (cmpG r).length (encB S q) := by
    intro n h1 h2
    rw [kC_add_length] at h2
    rw [cmpPos_hi (by simp only [kC] at h1; omega) h2]
    exact encB_inr_gt S q _ (by simp only [kC] at h1 ⊢; omega)
  obtain ⟨hA, hB⟩ := bennett_spec (cmpPos_injBelow cw) (cmpG_WF r) hnd hout htgt hcl
  funext w
  by_cases hw : w = wF
  · subst hw
    rw [hA (cmpOut r, wF) (List.mem_singleton_self _), cmp_run, encB_wF, encB_wF]
    simp only [flipR, Equiv.coe_fn_mk, Gadget.flipFun]
    rw [fz_add]
  · rw [hB w (by simpa using Ne.symm hw)]
    rcases w with y | j
    · rfl
    · have hj : (j : ℕ) ≠ r + 1 := fun h => hw (by simp only [wF, Sum.inr.injEq]; exact Fin.ext h)
      simp only [encB, Sum.elim_inr, wsSt, flipR, Equiv.coe_fn_mk, Gadget.flipFun]
      split_ifs <;> rfl

theorem ctrl_flipM (S : Sys r cw R) :
    ctrl (fun ρ => Gadget.flipM (T := ZMod 2) r (S.a ρ) (S.b ρ)) = permMat (flipR S) := by
  ext ⟨ρ', s'⟩ ⟨ρ, s⟩
  simp only [ctrl_apply, Gadget.flipM_apply, permMat, of_apply, flipR, Equiv.coe_fn_mk,
    Prod.mk.injEq]
  by_cases h : ρ' = ρ
  · subst h; simp
  · simp [h]

/-- **The comparison flips the failure bit by `failB`.** -/
theorem flipC_mul (S : Sys r cw R) :
    (flipC cw).eval * (encE S).emb =
      (encE S).emb * ctrl (fun ρ => Gadget.flipM r (S.a ρ) (S.b ρ)) := by
  rw [flipC, RCirc.eval_lower, encE_emb, permMat_mul_basisEmb]
  simp only [encB_flip]
  rw [show (fun q => encB S (flipR S q)) = fun q => encB S ((flipR S) q) from rfl,
    ← basisEmb_mul_permMat, ctrl_flipM]

/-! ### The reflections on the codes -/

theorem ztPos_wU (i : Fin (r + 1)) : (ztPos (i : ℕ) : Wg X r) = wU i := by
  rw [ztPos_lt (by unfold nW; omega)]; rfl

theorem ztPos_wF : (ztPos (r + 1) : Wg X r) = wF := by
  rw [ztPos_lt (by unfold nW; omega)]; rfl

/-- **The zero test of the workspace**: the branch bit, the integer and the failure bit are zero
exactly on the clean port. -/
theorem zt_iff (S : Sys r cw R) (q : R × Gadget.Sp r (ZMod 2)) :
    (∀ j < r + 2, encB S q (ztPos j) = 0) ↔ q.2.1 = Gadget.u0 r ∧ q.2.2.1 = 0 := by
  constructor
  · intro h
    refine ⟨(ue r).injective ?_, ?_⟩
    · rw [ue_u0]
      funext i
      have := h i (by omega)
      rwa [ztPos_wU, encB_wU] at this
    · have := h (r + 1) (by omega)
      rwa [ztPos_wF, encB_wF, fz_eq_zero_iff] at this
  · rintro ⟨h1, h2⟩ j hj
    by_cases hj' : j < r + 1
    · have := ztPos_wU (X := X) ⟨j, hj'⟩
      simp only at this
      rw [this, encB_wU, h1, ue_u0]; rfl
    · obtain rfl : j = r + 1 := by omega
      rw [ztPos_wF, encB_wF, h2]; rfl

theorem port_mul_conjTranspose {T : Type*} [Fintype T] [DecidableEq T] :
    Gadget.port (T := T) r * (Gadget.port (T := T) r)ᴴ =
      diagonal fun p : Gadget.Sp r T => if p.1 = Gadget.u0 r ∧ p.2.1 = 0 then 1 else 0 := by
  ext p p'
  rw [Matrix.mul_apply, Finset.sum_eq_single p.2.2]
  · simp only [Gadget.port, of_apply, conjTranspose_apply, diagonal_apply]
    by_cases h : p.1 = Gadget.u0 r ∧ p.2.1 = 0
    · by_cases hp : p = p'
      · subst hp; simp [h]
      · have : ¬ (p'.1 = Gadget.u0 r ∧ p'.2.1 = 0 ∧ p'.2.2 = p.2.2) := by
          rintro ⟨h1, h2, h3⟩
          exact hp (Prod.ext (h.1.trans h1.symm) (Prod.ext (h.2.trans h2.symm) h3.symm))
        simp [h, hp, this]
    · simp [h]
  · intro t _ ht
    simp [Gadget.port, Ne.symm ht]
  · simp

/-- **The reflection about the clean port** is a diagonal of signs. -/
theorem refl_eq {T : Type*} [Fintype T] [DecidableEq T] :
    (1 : Matrix (Gadget.Sp r T) (Gadget.Sp r T) ℂ) - (2 : ℂ) • (Gadget.port r * (Gadget.port r)ᴴ) =
      diagonal fun p : Gadget.Sp r T => sgn (if p.1 = Gadget.u0 r ∧ p.2.1 = 0 then 1 else 0) := by
  rw [port_mul_conjTranspose]
  ext p p'
  by_cases hp : p = p'
  · subst hp
    by_cases h : p.1 = Gadget.u0 r ∧ p.2.1 = 0
    · simp [h, sgn]; norm_num
    · simp [h, sgn]
  · simp [hp]

theorem zt_clean (S : Sys r cw R) (q : R × Gadget.Sp r (ZMod 2)) {m : ℕ}
    (hm : r + 2 + m ≤ nW r) : Clean (ztPos (X := X) (r := r)) (r + 2) m (encB S q) := by
  intro n h1 h2
  rw [ztPos_lt (by omega)]
  exact encB_inr_gt S q _ (by show r + 1 < n; omega)

theorem encB_wR (S : Sys r cw R) (q : R × Gadget.Sp r (ZMod 2)) : encB S q wR = 0 :=
  encB_inr_gt S q _ (by show r + 1 < nW r - 1; unfold nW; omega)

/-- **The reflection about the clean workspace on the codes**: `I - 2P₀`. -/
theorem refl0W_mul (S : Sys r cw R) :
    (refl0W : ECirc (Wg X r)).eval * (encE S).emb = (encE S).emb * ctrl (fun _ : R =>
      (1 : Matrix (Gadget.Sp r (ZMod 2)) (Gadget.Sp r (ZMod 2)) ℂ) -
        (2 : ℂ) • (Gadget.port r * (Gadget.port r)ᴴ)) := by
  have hl : (ztG (r + 2) (r + 2)).length = 2 * (r + 2) + 1 := length_ztG _ _
  rw [refl0W, encE_emb, phaseC_mul_basisEmb (ztPos_injBelow.mono (by rw [hl]; omega))
    (ztG_WF _ _) (by rw [hl]; omega) (fun n hn => ztPos_ne_wR (by rw [hl] at hn; omega)) (encB S)
    (fun q => zt_clean S q (by rw [hl]; unfold nW; omega)) (fun q => encB_wR S q)]
  congr 1
  rw [refl_eq, ctrl_diagonal]
  congr 1
  funext q
  rw [run_ztG _ _ _ le_rfl]
  by_cases h : q.2.1 = Gadget.u0 r ∧ q.2.2.1 = 0
  · rw [ite_eq_left ((zt_iff S q).2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((zt_iff S q).1 h')), ite_eq_right h]

/-- **The negated reflection on the codes**: `-(I - 2P₀)`. -/
theorem refl1W_mul (S : Sys r cw R) :
    (refl1W : ECirc (Wg X r)).eval * (encE S).emb = (encE S).emb * ctrl (fun _ : R =>
      -((1 : Matrix (Gadget.Sp r (ZMod 2)) (Gadget.Sp r (ZMod 2)) ℂ) -
        (2 : ℂ) • (Gadget.port r * (Gadget.port r)ᴴ))) := by
  have hl : (ztG (r + 2) (r + 2) ++ [Gt.not (r + 2 + 2 * (r + 2))]).length = 2 * (r + 2) + 2 := by
    rw [List.length_append, length_ztG]; rfl
  have hwf : WF (r + 2) (ztG (r + 2) (r + 2) ++ [Gt.not (r + 2 + 2 * (r + 2))]) := by
    refine WF_append (ztG_WF _ _) ?_
    intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    show r + 2 + 2 * (r + 2) < r + 2 + (ztG (r + 2) (r + 2)).length + 0
    rw [length_ztG]; omega
  have hrun : ∀ q, run (fun i => encB S q (ztPos i)) (r + 2)
      (ztG (r + 2) (r + 2) ++ [Gt.not (r + 2 + 2 * (r + 2))]) (r + 2 + (2 * (r + 2) + 1)) =
      1 + if (∀ j < r + 2, encB S q (ztPos j) = 0) then 1 else 0 := by
    intro q
    have e : r + 2 + (2 * (r + 2) + 1) = r + 2 + (ztG (r + 2) (r + 2)).length := by
      rw [length_ztG]
    rw [e, show ztG (r + 2) (r + 2) ++ [Gt.not (r + 2 + 2 * (r + 2))] =
      ztG (r + 2) (r + 2) ++ Gt.not (r + 2 + 2 * (r + 2)) :: [] from rfl, run_get]
    simp only [Gt.val]
    rw [run_ztG _ _ _ le_rfl]
  rw [refl1W, encE_emb, phaseC_mul_basisEmb (ztPos_injBelow.mono (by rw [hl]; omega))
    hwf (by rw [hl]; omega) (fun n hn => ztPos_ne_wR (by rw [hl] at hn; omega)) (encB S)
    (fun q => zt_clean S q (by rw [hl]; unfold nW; omega)) (fun q => encB_wR S q)]
  congr 1
  rw [refl_eq, diagonal_neg, ctrl_diagonal]
  congr 1
  funext q
  rw [hrun, sgn_add]
  have hs : sgn 1 = -1 := by simp [sgn]
  rw [hs]
  by_cases h : q.2.1 = Gadget.u0 r ∧ q.2.2.1 = 0
  · rw [ite_eq_left ((zt_iff S q).2 h), ite_eq_left h]; simp
  · rw [ite_eq_right (fun h' => h ((zt_iff S q).1 h')), ite_eq_right h]; simp

/-! ### The rotation and its amplification round on the codes -/

omit [Fintype R] [DecidableEq R] in
theorem intertwine4 {Z Q : Type*} [Fintype Z] [Fintype Q] {A₁ A₂ A₃ A₄ : Matrix Z Z ℂ}
    {E : Matrix Z Q ℂ} {B₁ B₂ B₃ B₄ : Matrix Q Q ℂ} (h₁ : A₁ * E = E * B₁) (h₂ : A₂ * E = E * B₂)
    (h₃ : A₃ * E = E * B₃) (h₄ : A₄ * E = E * B₄) :
    A₄ * (A₃ * (A₂ * A₁)) * E = E * (B₄ * B₃ * B₂ * B₁) := by
  simp only [Matrix.mul_assoc]
  rw [h₁, ← Matrix.mul_assoc A₂, h₂, Matrix.mul_assoc E, ← Matrix.mul_assoc A₃, h₃,
    Matrix.mul_assoc E, ← Matrix.mul_assoc A₄, h₄, Matrix.mul_assoc E]

theorem sum_zmod2 (f : ZMod 2 → ℂ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

theorem sigY_00 : sigY 0 0 = 0 := by
  rw [sigY, of_apply, ite_eq_right (by decide)]

theorem sigY_11 : sigY 1 1 = 0 := by
  rw [sigY, of_apply, ite_eq_right (by decide)]

theorem sigY_01 : sigY 0 1 = -Complex.I := by
  rw [sigY, of_apply, ite_eq_left (by decide)]
  simp [sgn]

theorem sigY_10 : sigY 1 0 = Complex.I := by
  rw [sigY, of_apply, ite_eq_left (by decide)]
  simp [sgn]

/-- `σ_y` is Hermitian. -/
theorem sigY_conjTranspose : sigYᴴ = sigY := by
  ext t' t
  rw [conjTranspose_apply]
  rcases zmod2_cases t with rfl | rfl <;> rcases zmod2_cases t' with rfl | rfl <;>
    simp [sigY_00, sigY_11, sigY_01, sigY_10]

theorem sigY_mul_self : sigY * sigY = 1 := by
  ext t' t
  rw [Matrix.mul_apply, sum_zmod2]
  rcases zmod2_cases t with rfl | rfl <;> rcases zmod2_cases t' with rfl | rfl <;>
    simp [sigY_00, sigY_11, sigY_01, sigY_10]

theorem PK.mat_conjTranspose (k : PK) : (PK.mat k)ᴴ = PK.mat k := by
  cases k
  · exact sigY_conjTranspose
  · rw [PK.mat, sigZ, diagonal_conjTranspose]
    congr 1; funext t; simp [sgn]; split_ifs <;> simp
  · exact conjTranspose_one

theorem PK.mat_mem (k : PK) : PK.mat k ∈ unitaryGroup (ZMod 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, PK.mat_conjTranspose]
  cases k
  · exact sigY_mul_self
  · rw [PK.mat, sigZ, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext t; rw [← sgn_add, show t + t = 0 by revert t; decide]; simp [sgn]
  · exact Matrix.one_mul 1

/-- **The coefficient-selected rotation on the codes**: `V = Q† · flip · select · Q`. -/
theorem vW_mul (S : Sys r cw R) (k : PK) :
    (vW cw k).eval * (encE S).emb =
      (encE S).emb * ctrl (fun ρ => Gadget.coefV r (Qh r) (S.a ρ) (S.b ρ) (PK.mat k)) := by
  simp only [vW, ECirc.eval_append]
  rw [intertwine4 (hW_mul S) (selW_mul S k) (flipC_mul S) (hW_mul S)]
  congr 1
  simp only [ctrl_mul_ctrl, Gadget.coefV, prepM_Qh_conjTranspose, Matrix.mul_assoc]

theorem ctrl_coefV_mem (S : Sys r cw R) (k : PK) :
    ctrl (fun ρ => Gadget.coefV r (Qh r) (S.a ρ) (S.b ρ) (PK.mat k)) ∈
      unitaryGroup (R × Gadget.Sp r (ZMod 2)) ℂ :=
  ctrl_mem_unitaryGroup fun _ =>
    Gadget.coefV_mem_unitaryGroup (Qh_mem_unitaryGroup r) _ _ (PK.mat_mem k)

/-- **One amplification round on the codes**: `roundW ∘ enc = enc ∘ (⊕_ρ oaaRound(coefV))`. -/
theorem roundW_mul (S : Sys r cw R) (k : PK) :
    (roundW cw k).eval * (encE S).emb = (encE S).emb * ctrl (fun ρ =>
      oaaRound (Gadget.coefV r (Qh r) (S.a ρ) (S.b ρ) (PK.mat k)) (Gadget.port r)
        (Gadget.port r)) := by
  have hV := vW_mul S k
  have hA : (ECirc.adj (vW cw k)).eval * (encE S).emb = (encE S).emb *
      (ctrl fun ρ => Gadget.coefV r (Qh r) (S.a ρ) (S.b ρ) (PK.mat k))ᴴ := by
    rw [ECirc.eval_adj]
    exact intertwine_adj (ECirc.eval_mem_unitaryGroup _) (ctrl_coefV_mem S k) hV
  have h5 := intertwine5 hV (refl0W_mul S) hA (refl1W_mul S) hV
  simp only [roundW, ECirc.eval_append]
  simp only [Matrix.mul_assoc] at h5 ⊢
  rw [h5]
  congr 1
  rw [ctrl_conjTranspose]
  simp only [ctrl_mul_ctrl]
  congr 1
  funext ρ
  simp only [oaaRound, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]


/-! ### The clean-input error -/

/-- **The clean encoding**: the records and the target on the system wires, the whole workspace
clean. -/
def cleanE (S : Sys r cw R) : Enc (R × ZMod 2) (Wg X r) where
  enc p := encB S (p.1, Gadget.u0 r, 0, p.2)
  dec x := ((decB S x).1, (decB S x).2.2.2)
  dec_enc p := by rw [decB_encB]

theorem port_eq_basisEmb {T : Type*} [Fintype T] [DecidableEq T] :
    Gadget.port (T := T) r = basisEmb fun t => (Gadget.u0 r, (0 : Fin 2), t) := by
  ext p t
  simp only [Gadget.port, basisEmb, of_apply, Prod.ext_iff]

omit [Fintype R] in
theorem ctrl_basisEmb {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (f : κ' → κ) :
    ctrl (fun _ : R => (basisEmb f : Matrix κ κ' ℂ)) = basisEmb fun q : R × κ' => (q.1, f q.2) := by
  ext ⟨z, k⟩ ⟨z', k'⟩
  simp only [ctrl_apply, basisEmb, of_apply, Prod.mk.injEq]
  by_cases h : z = z' <;> simp [h]

theorem cleanE_emb (S : Sys r cw R) :
    (cleanE S).emb = (encE S).emb * ctrl (fun _ : R => Gadget.port (T := ZMod 2) r) := by
  rw [port_eq_basisEmb, ctrl_basisEmb, encE_emb, basisEmb_mul_basisEmb]
  rfl

/-- **The coefficient-selected rotation in elementary gates** (Appendix H.4): one amplification
round `roundW` of the gadget, on the clean workspace and for every record `ρ` whose coefficients
`a ρ / 2^r`, `b ρ / 2^r` (magnitudes at most `2^r`) are within `2^{-r}` of the cosine and sine of
`D_ρ = c_ρ I - i s_ρ P`, implements `⊕_ρ D_ρ` to `8·2^{-r}`, on every coherent superposition of
records. -/
theorem roundW_impl (S : Sys r cw R) (k : PK) {c s : R → ℝ}
    (ha : ∀ ρ, (S.a ρ).natAbs ≤ 2 ^ r) (hb : ∀ ρ, (S.b ρ).natAbs ≤ 2 ^ r)
    (hcs : ∀ ρ, c ρ ^ 2 + s ρ ^ 2 = 1)
    (hc : ∀ ρ, |(S.a ρ : ℝ) / 2 ^ r - c ρ| ≤ 1 / 2 ^ r)
    (hs : ∀ ρ, |(S.b ρ : ℝ) / 2 ^ r - s ρ| ≤ 1 / 2 ^ r) :
    Impl (cleanE S) (roundW cw k).eval (ctrl fun ρ => Gadget.rotD (c ρ) (s ρ) (PK.mat k))
      (8 * (1 / 2 ^ r)) := by
  unfold Impl
  rw [cleanE_emb, ← Matrix.mul_assoc, roundW_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_sub, norm_isometry_mul (encE S).emb_isometry]
  exact Gadget.ctrl_clean_error _ _ _ (by positivity) fun ρ =>
    Gadget.coefRot_clean_error (Qh_mem_unitaryGroup r) (Qh_uniform r) (ha ρ) (hb ρ) (PK.mat_mem k)
      (PK.mat_conjTranspose k) (hcs ρ) (hc ρ) (hs ρ)

/-- **The inverse round** has the same clean-input error against `⊕_ρ D_ρ†`. -/
theorem roundW_adj_impl (S : Sys r cw R) (k : PK) {c s : R → ℝ}
    (ha : ∀ ρ, (S.a ρ).natAbs ≤ 2 ^ r) (hb : ∀ ρ, (S.b ρ).natAbs ≤ 2 ^ r)
    (hcs : ∀ ρ, c ρ ^ 2 + s ρ ^ 2 = 1)
    (hc : ∀ ρ, |(S.a ρ : ℝ) / 2 ^ r - c ρ| ≤ 1 / 2 ^ r)
    (hs : ∀ ρ, |(S.b ρ : ℝ) / 2 ^ r - s ρ| ≤ 1 / 2 ^ r) :
    Impl (cleanE S) (ECirc.adj (roundW cw k)).eval
      (ctrl fun ρ => (Gadget.rotD (c ρ) (s ρ) (PK.mat k))ᴴ) (8 * (1 / 2 ^ r)) := by
  have hW : ∀ ρ, oaaRound (Gadget.coefV r (Qh r) (S.a ρ) (S.b ρ) (PK.mat k)) (Gadget.port r)
      (Gadget.port r) ∈ unitaryGroup (Gadget.Sp r (ZMod 2)) ℂ := fun ρ =>
    oaaRound_mem_unitaryGroup
      (Gadget.coefV_mem_unitaryGroup (Qh_mem_unitaryGroup r) _ _ (PK.mat_mem k))
      Gadget.port_isometry Gadget.port_isometry
  have hA : (ECirc.adj (roundW cw k)).eval * (encE S).emb = (encE S).emb *
      (ctrl fun ρ => oaaRound (Gadget.coefV r (Qh r) (S.a ρ) (S.b ρ) (PK.mat k)) (Gadget.port r)
        (Gadget.port r))ᴴ := by
    rw [ECirc.eval_adj]
    exact intertwine_adj (ECirc.eval_mem_unitaryGroup _) (ctrl_mem_unitaryGroup hW) (roundW_mul S k)
  unfold Impl
  rw [cleanE_emb, ← Matrix.mul_assoc, hA, ctrl_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_sub, norm_isometry_mul (encE S).emb_isometry]
  refine Gadget.ctrl_clean_error _ _ _ (by positivity) fun ρ => ?_
  rw [Gadget.clean_error_adjoint (hW ρ) _
    (Gadget.rotD_mem_unitaryGroup (hcs ρ) (PK.mat_mem k) (PK.mat_conjTranspose k))]
  exact Gadget.coefRot_clean_error (Qh_mem_unitaryGroup r) (Qh_uniform r) (ha ρ) (hb ρ)
    (PK.mat_mem k) (PK.mat_conjTranspose k) (hcs ρ) (hc ρ) (hs ρ)

/-- **The resources of one round**: at most `2666r + 4396` elementary gates (`H`, `T`, `T†`, CNOT)
on the system wires and `nW r = 10r + 13` workspace wires. -/
theorem roundW_resources (cw : Fin (2 * r + 5) ↪ X) (k : PK) :
    (roundW cw k).length ≤ 2666 * r + 4396 ∧ Fintype.card (Fin (nW r)) = 10 * r + 13 :=
  ⟨length_roundW_le cw k, by rw [Fintype.card_fin, nW]⟩

end CoefG

end Refined

end LinearQuerySynthesis
