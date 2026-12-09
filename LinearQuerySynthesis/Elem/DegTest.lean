/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.EncPerm

/-!
# The exact degree test of the encoder

`gate₄` subtracts `degIn w = (-w₀) mod 2^k` from the degree register (modulo `L + 1`) when
`degIn w ≤ L`, and flips the degree flag otherwise (`degPerm`). It is a permutation of the bits of
the common grid coordinate, the degree register and the flag, built with the permutation circuit
of `Elem/WordPerm.lean` from one let-program with a sign: `σ = -1` computes `degPerm`, `σ = 1` its
inverse.

* `dtProg`, **`dtProg_spec`**: the program, its range condition, and its outputs: the new degree
  `(m + σ [d ≤ L] d) mod (L + 1)` and the new flag.
* `degLeaf`, `boolLeaf`, `dzEnc`: the degree register and the flag in binary.
* `dtC`, **`dtC_impl`**: `permMat degPerm` exactly; `length_dtC_le`.
* `dtPart`, **`gate₄_impl`**: on the encoder registers, exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### Helpers -/

theorem letsOK_nil (t : ℕ) : LetsOK [] t := fun j hj => absurd hj (by simp)

theorem letsOK_cons {e : WExp} {es : List WExp} {t : ℕ} (h1 : e.VarsLt t)
    (h2 : LetsOK es (t + 1)) : LetsOK (e :: es) t := by
  intro j hj
  cases j with
  | zero => simpa using h1
  | succ j =>
    have := h2 j (by simp at hj; omega)
    simp only [List.getElem_cons_succ]
    rwa [show t + (j + 1) = t + 1 + j by omega]

/-- Floor division of a value in `[-2^c, 0)` by `2^c`. -/
theorem ediv_pow_neg_one {v : ℤ} {c : ℕ} (h0 : -2 ^ c ≤ v) (h1 : v < 0) : v / 2 ^ c = -1 := by
  have hp : (0 : ℤ) < 2 ^ c := by positivity
  have a1 := Int.ediv_mul_le v hp.ne'
  have a2 := Int.lt_ediv_add_one_mul_self v hp
  have hq1 : v / 2 ^ c < 0 := by
    rcases lt_or_ge (v / 2 ^ c) 0 with h | h
    · exact h
    · nlinarith
  have hq2 : -2 < v / 2 ^ c := by
    rcases lt_or_ge (-2) (v / 2 ^ c) with h | h
    · exact h
    · nlinarith
  omega

/-- A value in `[0, n)` congruent to `b` modulo `n` is `b mod n`. -/
theorem eq_emod_of_cong {a b n : ℤ} (c : ℤ) (h : a = b + c * n) (h0 : 0 ≤ a) (h1 : a < n) :
    a = b % n := by
  rw [← Int.emod_eq_of_lt h0 h1, h, Int.add_mul_emod_self_right]

/-! ### The degree-test program -/

section Prog

variable (k mb L : ℕ)

theorem inRange_dt_iff {x : ℤ} :
    InRange (k + mb + 4) x ↔ -(4 * 2 ^ (k + mb + 1)) ≤ x ∧ x < 4 * 2 ^ (k + mb + 1) := by
  have : (2 : ℤ) ^ (k + mb + 4 - 1) = 4 * 2 ^ (k + mb + 1) := by
    rw [show k + mb + 4 - 1 = k + mb + 1 + 2 by omega, pow_add]; ring
  rw [InRange, this]

/-- **The degree-test program** on the bits of the common grid coordinate `z` (variables
`0, …, k - 1`), the degree `m` (`k, …, k + mb - 1`) and the flag `f` (`k + mb`); with
`n = k + mb + 1`, variable `n` is `z`, `n + 1` is `m`, `n + 2` is `d = (-z) mod 2^k`, `n + 3` is
`[d > L]`, `n + 4` is `m + σ [d ≤ L] d`, `n + 5` and `n + 6` its wraps below `0` and above `L`,
`n + 7` the new degree and `n + 8` the new flag. -/
def dtProg (σ : ℤ) : List WExp :=
  [binExp k 0, binExp mb k,
    .sub (.sub (.cst (2 ^ k)) (.var (k + mb + 1)))
      (.mul (.cst (2 ^ k)) (.sar (.sub (.cst (2 ^ k)) (.var (k + mb + 1))) k)),
    .sub (.cst 0) (.sar (.sub (.cst L) (.var (k + mb + 3))) (k + mb + 1)),
    .add (.var (k + mb + 2))
      (.mul (.cst σ) (.mul (.sub (.cst 1) (.var (k + mb + 4))) (.var (k + mb + 3)))),
    .sub (.cst 0) (.sar (.var (k + mb + 5)) (k + mb + 1)),
    .add (.cst 1) (.sar (.sub (.var (k + mb + 5)) (.cst (L + 1))) (k + mb + 1)),
    .add (.var (k + mb + 5))
      (.mul (.cst (L + 1)) (.sub (.var (k + mb + 6)) (.var (k + mb + 7)))),
    .sub (.add (.var (k + mb)) (.var (k + mb + 4)))
      (.mul (.mul (.cst 2) (.var (k + mb))) (.var (k + mb + 4)))]

theorem dtProg_ok (σ : ℤ) : LetsOK (dtProg k mb L σ) (k + mb + 1) := by
  refine letsOK_cons (binExp_varsLt (by omega)) (letsOK_cons (binExp_varsLt (by omega))
    (letsOK_cons ?_ (letsOK_cons ?_ (letsOK_cons ?_ (letsOK_cons ?_ (letsOK_cons ?_
      (letsOK_cons ?_ (letsOK_cons ?_ (letsOK_nil _)))))))))
  all_goals simp only [WExp.VarsLt, true_and, and_true]
  all_goals omega

theorem letsSize_dtProg (σ : ℤ) : letsSize (dtProg k mb L σ) = 3 * k + 3 * mb + 38 := by
  simp only [letsSize, dtProg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    WExp.size, binExp_size]
  ring

/-- The outputs: the grid bits are inputs, the degree bits are bits of variable `n + 7`, the flag
is variable `n + 8`. -/
def dtO (q : Fin (k + mb + 1)) : ℕ × ℕ :=
  if (q : ℕ) < k then ((q : ℕ), 0)
  else if (q : ℕ) < k + mb then (k + mb + 8, (q : ℕ) - k) else (k + mb + 9, 0)

/-- **The degree-test program is in range and computes the new degree and the new flag.** -/
theorem dtProg_spec {σ : ℤ} (hσ : σ = -1 ∨ σ = 1) {v : ℕ → ℤ} {z r : ℕ} {fb : ℤ}
    (hz : z < 2 ^ k) (hr : r ≤ L) (hL : L + 1 ≤ 2 ^ mb) (h01 : ∀ j, 0 ≤ v j ∧ v j ≤ 1)
    (hzb : ∀ j : Fin k, v (0 + j) = ((natBits k z j).val : ℤ))
    (hrb : ∀ i : Fin mb, v (k + i) = ((natBits mb r i).val : ℤ))
    (hfb : v (k + mb) = fb) :
    LetsIn (k + mb + 4) (dtProg k mb L σ) v (k + mb + 1) ∧
      letsEval (dtProg k mb L σ) v (k + mb + 1) (k + mb + 8) =
        ((r : ℤ) + σ * (if (2 ^ k - z) % 2 ^ k ≤ L then (((2 ^ k - z) % 2 ^ k : ℕ) : ℤ) else 0))
          % ((L : ℤ) + 1) ∧
      letsEval (dtProg k mb L σ) v (k + mb + 1) (k + mb + 9) =
        if (2 ^ k - z) % 2 ^ k ≤ L then fb else 1 - fb := by
  set D := (2 ^ k - z) % 2 ^ k with hDdef
  set F := letsEval (dtProg k mb L σ) v (k + mb + 1) with hF
  have hok := dtProg_ok k mb L σ
  have hlen : (dtProg k mb L σ).length = 9 := rfl
  have hlt : ∀ u < k + mb + 1, F u = v u := fun u hu => letsEval_lt _ _ _ hu
  have hfix : ∀ j (hj : j < 9), F (k + mb + 1 + j) =
      ((dtProg k mb L σ)[j]'(by rw [hlen]; exact hj)).eval F :=
    fun j hj => letsEval_fix _ _ _ hok j _
  -- powers of two
  have hpk : (0 : ℤ) < 2 ^ k := by positivity
  have hBk : (2 : ℤ) ^ k ≤ 2 ^ (k + mb + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hBm : (2 : ℤ) * 2 ^ mb ≤ 2 ^ (k + mb + 1) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hLm : (L : ℤ) + 1 ≤ 2 ^ mb := by exact_mod_cast hL
  have hzk : (z : ℤ) < 2 ^ k := by exact_mod_cast hz
  have hDk : D < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hDk' : (D : ℤ) < 2 ^ k := by exact_mod_cast hDk
  have hrL : (r : ℤ) ≤ L := by exact_mod_cast hr
  have hf01 : 0 ≤ fb ∧ fb ≤ 1 := hfb ▸ h01 (k + mb)
  -- the common values
  have ef : F (k + mb) = fb := by rw [hlt (k + mb) (by omega)]; exact hfb
  have e0 : F (k + mb + 1) = z := by
    have h := hfix 0 (by omega)
    simp only [add_zero] at h
    rw [h]
    exact binExp_eval hz fun j => by rw [hlt (0 + j) (by have := j.2; omega)]; exact hzb j
  have e1 : F (k + mb + 2) = r := by
    have h := hfix 1 (by omega)
    rw [show k + mb + 1 + 1 = k + mb + 2 by omega] at h
    rw [h]
    exact binExp_eval (by omega) fun i => by rw [hlt (k + i) (by have := i.2; omega)]; exact hrb i
  have hq : ((2 : ℤ) ^ k - z) / 2 ^ k = if z = 0 then 1 else 0 := by
    split_ifs with h0
    · rw [h0, Nat.cast_zero, sub_zero, Int.ediv_self hpk.ne']
    · exact Int.ediv_eq_zero_of_lt (by linarith) (by
        have : (0 : ℤ) < z := by exact_mod_cast Nat.pos_of_ne_zero h0
        linarith)
  have hD' : ((D : ℕ) : ℤ) = 2 ^ k - z - 2 ^ k * (if z = 0 then 1 else 0) := by
    split_ifs with h0
    · rw [hDdef, h0, Nat.sub_zero, Nat.mod_self]; simp
    · have : 2 ^ k - z < 2 ^ k := by omega
      rw [hDdef, Nat.mod_eq_of_lt this, Nat.cast_sub hz.le]; push_cast; ring
  have e2 : F (k + mb + 3) = D := by
    have h := hfix 2 (by omega)
    rw [show k + mb + 1 + 2 = k + mb + 3 by omega] at h
    rw [h]
    show 2 ^ k - F (k + mb + 1) - 2 ^ k * ((2 ^ k - F (k + mb + 1)) / 2 ^ k) = _
    rw [e0, hq, hD']
  have hdD : ((L : ℤ) - D) / 2 ^ (k + mb + 1) = if D ≤ L then 0 else -1 := by
    split_ifs with hDL
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
    · exact ediv_pow_neg_one (by omega) (by omega)
  have e3 : F (k + mb + 4) = if D ≤ L then 0 else 1 := by
    have h := hfix 3 (by omega)
    rw [show k + mb + 1 + 3 = k + mb + 4 by omega] at h
    rw [h]
    show 0 - (L - F (k + mb + 3)) / 2 ^ (k + mb + 1) = _
    rw [e2, hdD]
    split_ifs <;> simp
  have e4 : F (k + mb + 5) = r + σ * ((1 - F (k + mb + 4)) * D) := by
    have h := hfix 4 (by omega)
    rw [show k + mb + 1 + 4 = k + mb + 5 by omega] at h
    rw [h]
    show F (k + mb + 2) + σ * ((1 - F (k + mb + 4)) * F (k + mb + 3)) = _
    rw [e1, e2]
  have e5 : F (k + mb + 6) = 0 - F (k + mb + 5) / 2 ^ (k + mb + 1) := by
    have h := hfix 5 (by omega)
    rw [show k + mb + 1 + 5 = k + mb + 6 by omega] at h
    exact h
  have e6 : F (k + mb + 7) = 1 + (F (k + mb + 5) - (L + 1)) / 2 ^ (k + mb + 1) := by
    have h := hfix 6 (by omega)
    rw [show k + mb + 1 + 6 = k + mb + 7 by omega] at h
    exact h
  have e7 : F (k + mb + 8) = F (k + mb + 5) + (L + 1) * (F (k + mb + 6) - F (k + mb + 7)) := by
    have h := hfix 7 (by omega)
    rw [show k + mb + 1 + 7 = k + mb + 8 by omega] at h
    exact h
  have e8 : F (k + mb + 9) = F (k + mb) + F (k + mb + 4) - 2 * F (k + mb) * F (k + mb + 4) := by
    have h := hfix 8 (by omega)
    rw [show k + mb + 1 + 8 = k + mb + 9 by omega] at h
    exact h
  -- the first four expressions are in range
  have a0 : ((dtProg k mb L σ)[0]'(by rw [hlen]; omega)).AllIn (k + mb + 4) F :=
    WExp.allIn_congr (binExp_varsLt (by omega : 0 + k ≤ k + mb + 1)) (fun u hu => (hlt u hu).symm)
      (binExp_allIn (by omega) hz h01 hzb)
  have a1 : ((dtProg k mb L σ)[1]'(by rw [hlen]; omega)).AllIn (k + mb + 4) F :=
    WExp.allIn_congr (binExp_varsLt (by omega : k + mb ≤ k + mb + 1)) (fun u hu => (hlt u hu).symm)
      (binExp_allIn (by omega) (by omega) h01 hrb)
  have a2 : ((dtProg k mb L σ)[2]'(by rw [hlen]; omega)).AllIn (k + mb + 4) F := by
    simp only [dtProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn, WExp.eval,
      inRange_dt_iff, e0, hq]
    split_ifs <;> omega
  have a3 : ((dtProg k mb L σ)[3]'(by rw [hlen]; omega)).AllIn (k + mb + 4) F := by
    simp only [dtProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn, WExp.eval,
      inRange_dt_iff, e2, hdD]
    split_ifs <;> omega
  -- the cases
  have hM : (1 - F (k + mb + 4)) * D = if D ≤ L then (D : ℤ) else 0 := by
    rw [e3]; split_ifs <;> simp
  have key : (∀ j (hj : j < 9), 4 ≤ j →
      ((dtProg k mb L σ)[j]'(by rw [hlen]; exact hj)).AllIn (k + mb + 4) F) ∧
      0 ≤ F (k + mb + 8) ∧ F (k + mb + 8) < L + 1 := by
    have hN : (D ≤ L ∧ F (k + mb + 4) = 0) ∨ (¬ D ≤ L ∧ F (k + mb + 4) = 1) := by
      rw [e3]; by_cases h : D ≤ L
      · exact Or.inl ⟨h, ite_eq_left h⟩
      · exact Or.inr ⟨h, ite_eq_right h⟩
    have h5r : -(L : ℤ) ≤ F (k + mb + 5) ∧ F (k + mb + 5) ≤ 2 * L := by
      rw [e4]
      rcases hσ with h | h <;> rcases hN with ⟨hDL, hN⟩ | ⟨hDL, hN⟩ <;> rw [h, hN] <;> omega
    have hd5 : (F (k + mb + 5) < 0 ∧ F (k + mb + 5) / 2 ^ (k + mb + 1) = -1) ∨
        (0 ≤ F (k + mb + 5) ∧ F (k + mb + 5) / 2 ^ (k + mb + 1) = 0) := by
      rcases lt_or_ge (F (k + mb + 5)) 0 with h | h
      · exact Or.inl ⟨h, ediv_pow_neg_one (by omega) h⟩
      · exact Or.inr ⟨h, Int.ediv_eq_zero_of_lt h (by omega)⟩
    have hd6 : (F (k + mb + 5) < L + 1 ∧
          (F (k + mb + 5) - (L + 1)) / 2 ^ (k + mb + 1) = -1) ∨
        (L + 1 ≤ F (k + mb + 5) ∧ (F (k + mb + 5) - (L + 1)) / 2 ^ (k + mb + 1) = 0) := by
      rcases lt_or_ge (F (k + mb + 5)) (L + 1) with h | h
      · exact Or.inl ⟨h, ediv_pow_neg_one (by omega) (by omega)⟩
      · exact Or.inr ⟨h, Int.ediv_eq_zero_of_lt (by omega) (by omega)⟩
    rcases hσ with hσ | hσ <;> rcases hN with ⟨hDL, hN⟩ | ⟨hDL, hN⟩ <;>
      rcases hd5 with ⟨h5, hd5⟩ | ⟨h5, hd5⟩ <;> rcases hd6 with ⟨h6, hd6⟩ | ⟨h6, hd6⟩
    all_goals
      have hwl : F (k + mb + 6) = 0 - F (k + mb + 5) / 2 ^ (k + mb + 1) := e5
      have hwh : F (k + mb + 7) = 1 + (F (k + mb + 5) - (L + 1)) / 2 ^ (k + mb + 1) := e6
      rw [hd5] at hwl
      rw [hd6] at hwh
      have h4 : F (k + mb + 5) = r + σ * ((1 - F (k + mb + 4)) * D) := e4
      rw [hσ, hN] at h4
      have h8 : F (k + mb + 8) = F (k + mb + 5) + (L + 1) * (F (k + mb + 6) - F (k + mb + 7)) :=
        e7
      rw [hwl, hwh] at h8
      refine ⟨fun j hj h4j => ?_, by omega, by omega⟩
      interval_cases j
      all_goals simp only [dtProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn,
        WExp.eval, inRange_dt_iff, hσ, hN, hwl, hwh, ef, hd5, hd6]
      all_goals omega
  obtain ⟨hkey, h8a, h8b⟩ := key
  refine ⟨LetsIn_of_fix _ _ _ _ hok fun j hj => ?_, ?_, ?_⟩
  · rw [hlen] at hj
    by_cases h4 : 4 ≤ j
    · exact hkey j hj h4
    · interval_cases j
      · exact a0
      · exact a1
      · exact a2
      · exact a3
  · rw [← hM, ← e4]
    exact eq_emod_of_cong (F (k + mb + 6) - F (k + mb + 7)) (by rw [e7]; ring) h8a h8b
  · rw [e8, ef, e3]
    split_ifs <;> ring

end Prog

/-! ### The registers of the degree test -/

section Circuit

variable (k L mb : ℕ) (hmb : L + 1 ≤ 2 ^ mb) {κ Wκ : Type*} [Fintype κ] [DecidableEq κ]
  [Fintype Wκ] [DecidableEq Wκ]

/-- The degree register in binary. -/
def degLeaf : NumEnc (Fin (L + 1)) (Fin mb) := NumEnc.leaf (Fin (L + 1)) mb hmb (Nat.succ_pos L)

/-- The flag in binary. -/
def boolLeaf : NumEnc Bool (Fin 1) := NumEnc.leaf Bool 1 (by decide) (by decide)

theorem boolLeaf_val (f : Bool) : ((boolLeaf.E.enc f) 0).val = f.toNat := by
  cases f <;> rfl

/-- The part of the degree test: the grid, the degree and output index, the flag. -/
abbrev DZ (κ : Type*) := (Grid (2 ^ k) L × (Fin (L + 1) × κ)) × Bool

/-- Its wires. -/
abbrev DZW (Wκ : Type*) := ((Fin k ⊕ (Fin L × Fin k)) ⊕ (Fin mb ⊕ Wκ)) ⊕ Fin 1

/-- The part of the degree test in binary. -/
def dzEnc (Nκ : NumEnc κ Wκ) : NumEnc (DZ k L κ) (DZW k L mb Wκ) :=
  NumEnc.prod (NumEnc.prod (gridEnc k L) (NumEnc.prod (degLeaf L mb hmb) Nκ)) boolLeaf

/-- The number of work wires of the degree test. -/
def dtG : ℕ := 2 + 6 * (k + mb + 4) ^ 2 * (3 * k + 3 * mb + 38)

theorem dtG_pos : 0 < dtG k mb := by unfold dtG; omega

/-- The ancillas of the degree test: copies, padding, work. -/
abbrev DtA := Fin (k + mb + 1) ⊕ ((Fin (k + mb + 1) × Fin (k + mb + 4 - 1)) ⊕ Fin (dtG k mb))

/-- The wires of the degree-test circuit. -/
abbrev DtW (Wκ : Type*) := DZW k L mb Wκ ⊕ DtA k mb

/-- The bits read and written: the common grid coordinate, the degree, the flag. -/
def dtInF (q : Fin (k + mb + 1)) : DtW k L mb Wκ :=
  if h : (q : ℕ) < k then Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨q, h⟩)))
  else if h' : (q : ℕ) < k + mb then Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨q - k, by omega⟩)))
  else Sum.inl (Sum.inr 0)

omit [Fintype Wκ] [DecidableEq Wκ] in
theorem dtInF_inj : Function.Injective (dtInF k L mb (Wκ := Wκ)) := by
  intro q q' h
  have := q.2
  have := q'.2
  unfold dtInF at h
  split_ifs at h <;> simp at h <;> ext <;> omega

/-- The bits read and written. -/
def dtIn : Fin (k + mb + 1) ↪ DtW k L mb Wκ := ⟨dtInF k L mb, dtInF_inj k L mb⟩

/-- The copy wires. -/
def dtOut : Fin (k + mb + 1) ↪ DtW k L mb Wκ :=
  ⟨fun j => Sum.inr (Sum.inl j), fun a b h => by simpa using h⟩

/-- The padding wires. -/
def dtPad : Fin (k + mb + 1) × Fin (k + mb + 4 - 1) → DtW k L mb Wκ :=
  fun p => Sum.inr (Sum.inr (Sum.inl p))

/-- The work wires. -/
def dtWork : Fin (dtG k mb) → DtW k L mb Wκ := fun g => Sum.inr (Sum.inr (Sum.inr g))

/-- **The degree-test circuit.** -/
def dtRC : RCirc (DtW k L mb Wκ) :=
  wordPermRC (k + mb + 4) (dtIn k L mb) (dtOut k L mb) (dtPad k L mb) (dtWork k L mb)
    (dtWork k L mb ⟨0, dtG_pos k mb⟩) (dtProg k mb L (-1)) (dtProg k mb L 1) (dtO k mb) (dtO k mb)

/-- The degree-test circuit in elementary gates. -/
def dtC : ECirc (DtW k L mb Wκ) := RCirc.lower (dtRC k L mb)

/-- The code of the part with clean ancillas. -/
abbrev dtEnc (Nκ : NumEnc κ Wκ) := ((dzEnc k L mb hmb Nκ).addClean (DtA k mb)).E

variable {k L mb}

omit [Fintype Wκ] [DecidableEq Wκ] in
theorem dtIn_lo {q : Fin (k + mb + 1)} (h : (q : ℕ) < k) :
    dtIn k L mb (Wκ := Wκ) q = Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨q, h⟩))) := by
  show dtInF k L mb q = _
  rw [dtInF, dite_eq_left h]

omit [Fintype Wκ] [DecidableEq Wκ] in
theorem dtIn_mid {q : Fin (k + mb + 1)} (h1 : ¬ (q : ℕ) < k) (h2 : (q : ℕ) < k + mb) :
    dtIn k L mb (Wκ := Wκ) q = Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨q - k, by omega⟩))) := by
  show dtInF k L mb q = _
  rw [dtInF, dite_eq_right h1, dite_eq_left h2]

omit [Fintype Wκ] [DecidableEq Wκ] in
theorem dtIn_hi {q : Fin (k + mb + 1)} (h1 : ¬ (q : ℕ) < k) (h2 : ¬ (q : ℕ) < k + mb) :
    dtIn k L mb (Wκ := Wκ) q = Sum.inl (Sum.inr 0) := by
  show dtInF k L mb q = _
  rw [dtInF, dite_eq_right h1, dite_eq_right h2]

variable (Nκ : NumEnc κ Wκ)

omit [Fintype κ] [DecidableEq κ] [DecidableEq Wκ] in
theorem dt_bits_lo (y : DZ k L κ) {u : ℕ} (hu : u < k) :
    bitsZ (fun i => (dtEnc k L mb hmb Nκ).enc y (dtIn k L mb i)) u =
      ((natBits k y.1.1.1.val ⟨u, hu⟩).val : ℤ) := by
  have h1 : u < k + mb + 1 := by omega
  rw [bitsZ, dite_eq_left h1]
  show (((dtEnc k L mb hmb Nκ).enc y (dtIn k L mb ⟨u, h1⟩)).val : ℤ) = _
  rw [dtIn_lo (show ((⟨u, h1⟩ : Fin (k + mb + 1)) : ℕ) < k from hu)]
  show (((zLeaf k).E.enc y.1.1.1 ⟨u, hu⟩).val : ℤ) = _
  rw [zLeaf_enc]

omit [Fintype κ] [DecidableEq κ] [DecidableEq Wκ] in
theorem dt_bits_mid (y : DZ k L κ) {u : ℕ} (hu1 : k ≤ u) (hu2 : u < k + mb) :
    bitsZ (fun i => (dtEnc k L mb hmb Nκ).enc y (dtIn k L mb i)) u =
      ((natBits mb y.1.2.1.val ⟨u - k, by omega⟩).val : ℤ) := by
  have h1 : u < k + mb + 1 := by omega
  rw [bitsZ, dite_eq_left h1]
  show (((dtEnc k L mb hmb Nκ).enc y (dtIn k L mb ⟨u, h1⟩)).val : ℤ) = _
  rw [dtIn_mid (show ¬ ((⟨u, h1⟩ : Fin (k + mb + 1)) : ℕ) < k by simp; omega)
    (show ((⟨u, h1⟩ : Fin (k + mb + 1)) : ℕ) < k + mb from hu2)]
  rfl

omit [Fintype κ] [DecidableEq κ] [DecidableEq Wκ] in
theorem dt_bits_hi (y : DZ k L κ) :
    bitsZ (fun i => (dtEnc k L mb hmb Nκ).enc y (dtIn k L mb i)) (k + mb) = (y.2.toNat : ℤ) := by
  have h1 : k + mb < k + mb + 1 := by omega
  rw [bitsZ, dite_eq_left h1]
  show (((dtEnc k L mb hmb Nκ).enc y (dtIn k L mb ⟨k + mb, h1⟩)).val : ℤ) = _
  rw [dtIn_hi (show ¬ ((⟨k + mb, h1⟩ : Fin (k + mb + 1)) : ℕ) < k by simp)
    (show ¬ ((⟨k + mb, h1⟩ : Fin (k + mb + 1)) : ℕ) < k + mb by simp)]
  show (((boolLeaf.E.enc y.2) 0).val : ℤ) = _
  rw [boolLeaf_val]

theorem degIn_eq (w : Grid (2 ^ k) L) : degIn w = (2 ^ k - w.1.val) % 2 ^ k := ZMod.neg_val' w.1

omit [Fintype κ] [DecidableEq κ] [DecidableEq Wκ] in
/-- **The degree-test program computes the bits of `y'` from the bits of `y`**, for `y'` with the
grid and output index of `y`, the degree `(m + σ [d ≤ L] d) mod (L + 1)` and the flag flipped when
`d > L`. -/
theorem dtBits {σ : ℤ} (hσ : σ = -1 ∨ σ = 1) (y y' : DZ k L κ) (hg : y'.1.1 = y.1.1)
    (hr' : ((y'.1.2.1 : ℕ) : ℤ) = (((y.1.2.1 : ℕ) : ℤ) +
      σ * (if degIn y.1.1 ≤ L then (degIn y.1.1 : ℤ) else 0)) % ((L : ℤ) + 1))
    (hf' : y'.2 = if degIn y.1.1 ≤ L then y.2 else !y.2) :
    ProgBits (k + mb + 4) (dtProg k mb L σ) (dtO k mb)
      (fun i => (dtEnc k L mb hmb Nκ).enc y (dtIn k L mb i))
      (fun i => (dtEnc k L mb hmb Nκ).enc y' (dtIn k L mb i)) := by
  set b := fun i => (dtEnc k L mb hmb Nκ).enc y (dtIn k L mb i) with hb
  rw [degIn_eq] at hr' hf'
  have hz := ZMod.val_lt y.1.1.1
  have hrL : (y.1.2.1 : ℕ) ≤ L := Nat.lt_succ_iff.1 y.1.2.1.isLt
  have hzb : ∀ j : Fin k, bitsZ b (0 + j) = ((natBits k y.1.1.1.val j).val : ℤ) := fun j => by
    rw [zero_add]; exact dt_bits_lo hmb Nκ y j.2
  have hrb : ∀ i : Fin mb, bitsZ b (k + i) = ((natBits mb y.1.2.1.val i).val : ℤ) := fun i => by
    rw [dt_bits_mid hmb Nκ y (by omega) (by have := i.2; omega)]
    congr 3
    ext; simp
  obtain ⟨hLets, h8, h9⟩ := dtProg_spec k mb L hσ hz hrL hmb (bitsZ_bounds b) hzb hrb
    (dt_bits_hi hmb Nκ y)
  have hlen : (dtProg k mb L σ).length = 9 := rfl
  refine ⟨hLets, fun q => ?_⟩
  have hq := q.2
  by_cases h1 : (q : ℕ) < k
  · have hO : dtO k mb q = ((q : ℕ), 0) := by rw [dtO, ite_eq_left h1]
    rw [hO]
    have hv : letsEval (dtProg k mb L σ) (bitsZ b) (k + mb + 1) q =
        ((natBits k y.1.1.1.val ⟨q, h1⟩).val : ℤ) := by
      rw [letsEval_lt _ _ _ (by omega), dt_bits_lo hmb Nκ y h1]
    refine ⟨by rw [hlen]; omega, by omega, by rw [hv]; positivity, ?_⟩
    rw [hv, Int.toNat_natCast, pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (ZMod.val_lt _)]
    show _ = ((dtEnc k L mb hmb Nκ).enc y' (dtIn k L mb q)).val
    rw [dtIn_lo h1]
    show _ = ((zLeaf k).E.enc y'.1.1.1 ⟨q, h1⟩).val
    rw [zLeaf_enc, hg]
  by_cases h2 : (q : ℕ) < k + mb
  · have hO : dtO k mb q = (k + mb + 8, (q : ℕ) - k) := by
      rw [dtO, ite_eq_right h1, ite_eq_left h2]
    rw [hO, h8, ← hr']
    refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
    rw [Int.toNat_natCast]
    show _ = ((dtEnc k L mb hmb Nκ).enc y' (dtIn k L mb q)).val
    rw [dtIn_mid h1 h2]
    show _ = (natBits mb y'.1.2.1.val ⟨(q : ℕ) - k, by omega⟩).val
    rw [natBits_apply, Nat.mod_eq_of_lt (lt_of_lt_of_le y'.1.2.1.isLt hmb)]
  · have hO : dtO k mb q = (k + mb + 9, 0) := by
      rw [dtO, ite_eq_right h1, ite_eq_right h2]
    have hf : letsEval (dtProg k mb L σ) (bitsZ b) (k + mb + 1) (k + mb + 9) = (y'.2.toNat : ℤ) := by
      rw [h9, hf']
      split_ifs
      · rfl
      · cases y.2 <;> rfl
    rw [hO, hf]
    refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
    rw [Int.toNat_natCast, pow_zero, Nat.div_one]
    show _ = ((dtEnc k L mb hmb Nκ).enc y' (dtIn k L mb q)).val
    rw [dtIn_hi h1 h2]
    show _ = ((boolLeaf.E.enc y'.2) 0).val
    rw [boolLeaf_val]
    cases y'.2 <;> rfl

/-! ### The degree test as a permutation -/

omit [Fintype κ] [DecidableEq κ] in
theorem degPerm_spec (p : DZ k L κ) :
    (degPerm p).1.1 = p.1.1 ∧ (degPerm p).1.2.2 = p.1.2.2 ∧
      (((degPerm p).1.2.1 : ℕ) : ℤ) = (((p.1.2.1 : ℕ) : ℤ) +
        (-1) * (if degIn p.1.1 ≤ L then (degIn p.1.1 : ℤ) else 0)) % ((L : ℤ) + 1) ∧
      (degPerm p).2 = if degIn p.1.1 ≤ L then p.2 else !p.2 := by
  obtain ⟨⟨w, ⟨r, a⟩⟩, f⟩ := p
  by_cases h : degIn w ≤ L
  · have e : degPerm ((w, (r, a)), f) = ((w, (r - ⟨degIn w, Nat.lt_succ_of_le h⟩, a)), f) := by
      simp [degPerm, h]
    rw [e]
    refine ⟨rfl, rfl, ?_, by simp [h]⟩
    simp only [h, ite_true]
    have hlt := (r - ⟨degIn w, Nat.lt_succ_of_le h⟩).isLt
    by_cases hdr : degIn w ≤ r.val
    · have hv : ((r - ⟨degIn w, Nat.lt_succ_of_le h⟩ : Fin (L + 1)) : ℕ) = r.val - degIn w :=
        Fin.coe_sub_iff_le.2 hdr
      refine eq_emod_of_cong 0 ?_ (by positivity) (by exact_mod_cast hlt)
      rw [hv, Nat.cast_sub hdr]; ring
    · have hv : ((r - ⟨degIn w, Nat.lt_succ_of_le h⟩ : Fin (L + 1)) : ℕ) =
          L + 1 + r.val - degIn w :=
        Fin.coe_sub_iff_lt.2 (by show r.val < degIn w; omega)
      refine eq_emod_of_cong 1 ?_ (by positivity) (by exact_mod_cast hlt)
      rw [hv, Nat.cast_sub (by omega)]; push_cast; ring
  · have e : degPerm ((w, (r, a)), f) = ((w, (r, a)), !f) := by simp [degPerm, h]
    rw [e]
    refine ⟨rfl, rfl, ?_, by simp [h]⟩
    simp only [h, ite_false, mul_zero, add_zero]
    exact (Int.emod_eq_of_lt (by positivity) (by have := r.isLt; omega)).symm

omit [Fintype κ] [DecidableEq κ] in
theorem degPerm_symm_spec (p : DZ k L κ) :
    (degPerm.symm p).1.1 = p.1.1 ∧ (degPerm.symm p).1.2.2 = p.1.2.2 ∧
      (((degPerm.symm p).1.2.1 : ℕ) : ℤ) = (((p.1.2.1 : ℕ) : ℤ) +
        1 * (if degIn p.1.1 ≤ L then (degIn p.1.1 : ℤ) else 0)) % ((L : ℤ) + 1) ∧
      (degPerm.symm p).2 = if degIn p.1.1 ≤ L then p.2 else !p.2 := by
  obtain ⟨⟨w, ⟨r, a⟩⟩, f⟩ := p
  by_cases h : degIn w ≤ L
  · have e : degPerm.symm ((w, (r, a)), f) =
        ((w, (r + ⟨degIn w, Nat.lt_succ_of_le h⟩, a)), f) := by
      simp [degPerm, h]
    rw [e]
    refine ⟨rfl, rfl, ?_, by simp [h]⟩
    simp only [h, ite_true, one_mul]
    rw [Fin.val_add, Int.natCast_emod]
    push_cast
    rfl
  · have e : degPerm.symm ((w, (r, a)), f) = ((w, (r, a)), !f) := by simp [degPerm, h]
    rw [e]
    refine ⟨rfl, rfl, ?_, by simp [h]⟩
    simp only [h, ite_false, mul_zero, add_zero]
    exact (Int.emod_eq_of_lt (by positivity) (by have := r.isLt; omega)).symm

/-- **The degree-test circuit implements `degPerm` exactly.** -/
theorem dtC_impl : Impl (dtEnc k L mb hmb Nκ) (ECirc.eval (dtC k L mb (Wκ := Wκ)))
    (permMat (degPerm (M := 2 ^ k) (L := L) (κ := κ))) 0 := by
  have hr : ∀ a : DtA k mb, Sum.elim (dtOut k L mb (Wκ := Wκ))
      (Sum.elim (dtPad k L mb) (dtWork k L mb)) a = Sum.inr a := by
    rintro (a | a | a) <;> rfl
  have hl : ∀ q, ∃ g, dtIn k L mb (Wκ := Wκ) q = Sum.inl g := fun q => by
    by_cases h1 : (q : ℕ) < k
    · exact ⟨_, dtIn_lo h1⟩
    · by_cases h2 : (q : ℕ) < k + mb
      · exact ⟨_, dtIn_mid h1 h2⟩
      · exact ⟨_, dtIn_hi h1 h2⟩
  have hinj : Function.Injective (Sum.elim (dtIn k L mb (Wκ := Wκ))
      (Sum.elim (dtOut k L mb) (Sum.elim (dtPad k L mb) (dtWork k L mb)))) := by
    rintro (i | a) (i' | a') h
    · simp only [Sum.elim_inl] at h; rw [(dtIn k L mb).injective h]
    · simp only [Sum.elim_inl, Sum.elim_inr, hr] at h
      obtain ⟨g, hg⟩ := hl i
      rw [hg] at h; exact absurd h (by simp)
    · simp only [Sum.elim_inl, Sum.elim_inr, hr] at h
      obtain ⟨g, hg⟩ := hl i'
      rw [hg] at h; exact absurd h (by simp)
    · simp only [Sum.elim_inr, hr, Sum.inr.injEq] at h; rw [h]
  have hG : ∀ σ : ℤ, 2 + 6 * (k + mb + 4) ^ 2 * letsSize (dtProg k mb L σ) ≤ dtG k mb :=
    fun σ => by rw [letsSize_dtProg]; rfl
  unfold dtC dtRC
  refine Impl.of_wordPerm (by omega) hinj (dtProg_ok k mb L _) (dtProg_ok k mb L _) (hG _) (hG _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun y w hw => ?_)
    (fun y => ?_) (fun y => ?_)
  · obtain ⟨g1, g2, -, -⟩ := degPerm_spec y
    rcases w with (((g | t) | b) | a)
    · rcases g with j | ⟨c, j⟩
      · exact absurd (dtIn_lo (q := ⟨j, by omega⟩) (Wκ := Wκ) (L := L) j.2) (hw _)
      · show (gridEnc k L).E.enc (degPerm y).1.1 (Sum.inr (c, j)) =
          (gridEnc k L).E.enc y.1.1 (Sum.inr (c, j))
        rw [g1]
    · rcases t with i | t
      · refine absurd ?_ (hw ⟨k + i, by omega⟩)
        rw [dtIn_mid (by simp) (by simp)]
        congr 4
        ext; simp
      · show Nκ.E.enc (degPerm y).1.2.2 t = Nκ.E.enc y.1.2.2 t
        rw [g2]
    · refine absurd ?_ (hw ⟨k + mb, by omega⟩)
      rw [dtIn_hi (by simp) (by simp), Subsingleton.elim b 0]
    · rfl
  · obtain ⟨g1, -, g3, g4⟩ := degPerm_spec y
    exact dtBits hmb Nκ (Or.inl rfl) y (degPerm y) g1 g3 g4
  · obtain ⟨g1, -, g3, g4⟩ := degPerm_symm_spec (degPerm y)
    have hd : degIn (degPerm y).1.1 = degIn y.1.1 := by rw [(degPerm_spec y).1]
    have := dtBits hmb Nκ (Or.inr rfl) (degPerm y) (degPerm.symm (degPerm y)) g1 g3 g4
    rwa [Equiv.symm_apply_apply] at this

include hmb in
theorem length_dtC_le :
    (dtC k L mb (Wκ := Wκ)).length ≤ 19 * (8 * dtG k mb + 5 * (k + mb + 1)) := by
  have hP := dtProg_spec k mb L (σ := -1) (Or.inl rfl) (v := fun _ => 0) (z := 0) (r := 0)
    (fb := 0) (Nat.two_pow_pos k) (Nat.zero_le _) hmb (fun _ => ⟨le_rfl, zero_le_one⟩)
    (fun j => by simp [natBits_apply]) (fun i => by simp [natBits_apply]) rfl
  have hQ := dtProg_spec k mb L (σ := 1) (Or.inr rfl) (v := fun _ => 0) (z := 0) (r := 0)
    (fb := 0) (Nat.two_pow_pos k) (Nat.zero_le _) hmb (fun _ => ⟨le_rfl, zero_le_one⟩)
    (fun j => by simp [natBits_apply]) (fun i => by simp [natBits_apply]) rfl
  have hin : ∀ i < k + mb + 1, InRange (k + mb + 4) ((fun _ => (0 : ℤ)) i) := fun i _ =>
    ⟨by simp, by positivity⟩
  have h3 := (letCirc_spec (by omega) (dtProg_ok k mb L (-1)) _ hin hP.1).2.2
  have h4 := (letCirc_spec (by omega) (dtProg_ok k mb L 1) _ hin hQ.1).2.2
  rw [letsSize_dtProg] at h3 h4
  have h1 := RCirc.length_lower_le (dtRC k L mb (Wκ := Wκ))
  have h2 : (dtRC k L mb (Wκ := Wκ)).length ≤
      4 * (wcirc (k + mb + 4) (k + mb + 1) (letsProg (k + mb + 1) (dtProg k mb L (-1)))).length +
        4 * (wcirc (k + mb + 4) (k + mb + 1) (letsProg (k + mb + 1) (dtProg k mb L 1))).length +
        5 * (k + mb + 1) :=
    length_wordPermRC_le _ _ _ _ _ _ _ _ _ _
  have h3' : (wcirc (k + mb + 4) (k + mb + 1) (letsProg (k + mb + 1)
      (dtProg k mb L (-1)))).length ≤ dtG k mb := h3
  have h4' : (wcirc (k + mb + 4) (k + mb + 1) (letsProg (k + mb + 1)
      (dtProg k mb L 1))).length ≤ dtG k mb := h4
  rw [dtC]
  omega

end Circuit

/-! ### `gate₄` on the encoder registers -/

section Gate

variable (k L mb s : ℕ) {κ Wc Wr : Type*} [Fintype κ] [DecidableEq κ] [Fintype Wc]
  [DecidableEq Wc] [Fintype Wr] [DecidableEq Wr]
variable {WI Wκ WC WR P : Type*} [Fintype WI] [DecidableEq WI] [Fintype Wκ] [DecidableEq Wκ]
  [Fintype WC] [DecidableEq WC] [Fintype WR] [DecidableEq WR] [Fintype P] [DecidableEq P]

/-- The encoder registers as the part of the degree test and the rest. -/
def eqDeg' : EncReg (2 ^ k) L s κ Wc Wr ≃
    DZ k L κ × (((κ ⊕ Fin s) ⊕ Fin L) × (Wc × Wr)) :=
  eqDeg.trans (Equiv.punitProd _)

omit [Fintype κ] [DecidableEq κ] [Fintype Wc] [DecidableEq Wc] [Fintype Wr] [DecidableEq Wr] in
theorem eqDeg'_apply (y : EncReg (2 ^ k) L s κ Wc Wr) :
    eqDeg' k L s y = ((y.2.1.1, y.2.2.2), (y.1, (y.2.1.2, y.2.2.1))) := rfl

/-- **The wires of the degree test in the encoder wires**: the grid, the degree and output index,
the flag, and the pool wires `pa`. -/
def dtPart (pa : DtA k mb ↪ P) :
    DtW k L mb Wκ ↪ EncW k L WI (Fin mb ⊕ Wκ) WC WR (Fin 1) ⊕ P where
  toFun w := match w with
    | Sum.inl (Sum.inl (Sum.inl g)) => Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl g))))
    | Sum.inl (Sum.inl (Sum.inr t)) => Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr t))))
    | Sum.inl (Sum.inr b) => Sum.inl (Sum.inr (Sum.inr (Sum.inr b)))
    | Sum.inr a => Sum.inr (pa a)
  inj' w w' h := by
    rcases w with (((g | t) | b) | a) <;> rcases w' with (((g' | t') | b') | a') <;>
      simp at h <;> rw [h]

variable {k L mb s}

omit [Fintype κ] [DecidableEq κ] [Fintype Wc] [DecidableEq Wc] [Fintype Wr] [DecidableEq Wr]
  [DecidableEq WI] [DecidableEq Wκ] [DecidableEq WC] [DecidableEq WR] [DecidableEq P] in
theorem dtPart_codes (hmb : L + 1 ≤ 2 ^ mb) (NI : NumEnc ((κ ⊕ Fin s) ⊕ Fin L) WI)
    (Nκ : NumEnc κ Wκ) (NC : NumEnc Wc WC) (NR : NumEnc Wr WR) (pa : DtA k mb ↪ P) :
    ∀ y w, (encRegFull k L s NI (NumEnc.prod (degLeaf L mb hmb) Nκ) NC NR boolLeaf P).E.enc y
        (dtPart k L mb pa w) = (dtEnc k L mb hmb Nκ).enc (eqDeg' k L s y).1 w := by
  intro y w
  rcases w with (((g | t) | b) | a)
  · rfl
  · rfl
  · rfl
  · rfl

omit [Fintype κ] [DecidableEq κ] [Fintype Wc] [DecidableEq Wc] [Fintype Wr] [DecidableEq Wr]
  [DecidableEq WI] [DecidableEq Wκ] [DecidableEq WC] [DecidableEq WR] [DecidableEq P] in
theorem dtPart_rest (hmb : L + 1 ≤ 2 ^ mb) (NI : NumEnc ((κ ⊕ Fin s) ⊕ Fin L) WI)
    (Nκ : NumEnc κ Wκ) (NC : NumEnc Wc WC) (NR : NumEnc Wr WR) (pa : DtA k mb ↪ P) :
    ∀ y y', (eqDeg' k L s y).2 = (eqDeg' k L s y').2 → ∀ w, w ∉ Set.range (dtPart k L mb pa) →
      (encRegFull k L s NI (NumEnc.prod (degLeaf L mb hmb) Nκ) NC NR boolLeaf P).E.enc y w =
        (encRegFull k L s NI (NumEnc.prod (degLeaf L mb hmb) Nκ) NC NR boolLeaf P).E.enc y' w := by
  intro y y' h w hw
  simp only [eqDeg'_apply, Prod.mk.injEq] at h
  obtain ⟨hI, hC, hR⟩ := h
  rcases w with ((i | (((g | t) | c) | (r | b))) | p)
  · show NI.E.enc y.1 i = NI.E.enc y'.1 i
    rw [hI]
  · exact absurd ⟨Sum.inl (Sum.inl (Sum.inl g)), rfl⟩ hw
  · exact absurd ⟨Sum.inl (Sum.inl (Sum.inr t)), rfl⟩ hw
  · show NC.E.enc y.2.1.2 c = NC.E.enc y'.2.1.2 c
    rw [hC]
  · show NR.E.enc y.2.2.1 r = NR.E.enc y'.2.2.1 r
    rw [hR]
  · exact absurd ⟨Sum.inl (Sum.inr b), rfl⟩ hw
  · rfl

/-- **`gate₄`, the exact degree test**, exactly, by the degree-test circuit on the common grid
coordinate, the degree register, the flag and pool wires `pa`, for the degree register and the
flag in binary. -/
theorem gate₄_impl (hmb : L + 1 ≤ 2 ^ mb) (NI : NumEnc ((κ ⊕ Fin s) ⊕ Fin L) WI)
    (Nκ : NumEnc κ Wκ) (NC : NumEnc Wc WC) (NR : NumEnc Wr WR) (pa : DtA k mb ↪ P)
    (y₀ : EncReg (2 ^ k) L s κ Wc Wr) :
    Impl (encRegFull k L s NI (NumEnc.prod (degLeaf L mb hmb) Nκ) NC NR boolLeaf P).E
      (ECirc.eval ((dtC k L mb (Wκ := Wκ)).map (dtPart k L mb pa)))
      (gate₄ (M := 2 ^ k) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr)) 0 := by
  rw [gate₄, regGate_unit_eq]
  exact Impl.sub (eqDeg' k L s) (dtPart k L mb pa) (eqDeg' k L s y₀).1 (eqDeg' k L s y₀).2
    (dtPart_codes hmb NI Nκ NC NR pa) (dtPart_rest hmb NI Nκ NC NR pa) (dtC_impl hmb Nκ)

end Gate

end Elem

end LinearQuerySynthesis
