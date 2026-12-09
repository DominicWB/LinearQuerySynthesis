import LinearQuerySynthesis.Consistency.LinCorL
import LinearQuerySynthesis.DenseCircuit
import LinearQuerySynthesis.Combined.BitEvaluation
import LinearQuerySynthesis.RandomSubcubic.EvaluateBit
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-!
# Raw-wire Boolean circuit for the linear-width dense state preparation (Corollary D.2)

Constructs a fixed-size straight-line Boolean circuit (`SLC.Gt`) evaluating the exact Boolean
oracle `wordFn (Elem.gDL y)` queried by the linear-width preparation circuit
`Elem.cor42_elementary_linear` directly on its raw query wires
`Fin (KD D e) ⊕ (Unit ⊕ WDL D e)` (no intermediate decoding), and bounds its indexed bit-cost
evaluation via `Refined.BitEval.evalBits`.
-/

namespace LinearQuerySynthesis

namespace MinorCov

open Matrix SLC Exec Elem
open _root_.LinearQuerySynthesis.Dense

/-! ### 1. Constant-length straight-line Boolean gadgets -/

section Gadgets

theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

theorem mod_two_pow_succ (c n : ℕ) :
    c % 2 ^ (n + 1) = c % 2 + 2 * ((c / 2) % 2 ^ n) := by
  have h1 := Nat.div_add_mod c 2
  have h2 := Nat.div_add_mod (c / 2) (2 ^ n)
  have h3 : c % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h4 : (c / 2) % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have h5 : c = 2 ^ (n + 1) * (c / 2 / 2 ^ n) + (c % 2 + 2 * ((c / 2) % 2 ^ n)) := by
    rw [pow_succ', mul_assoc]; omega
  have hlt : c % 2 + 2 * ((c / 2) % 2 ^ n) < 2 ^ (n + 1) := by
    rw [pow_succ']; omega
  conv_lhs => rw [h5]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Wire values read as a little-endian `n`-bit natural number starting at `base`. -/
def wireNum (w : ℕ → ZMod 2) (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (w base).val + 2 * wireNum w (base + 1) n

theorem wireNum_lt (w : ℕ → ZMod 2) (base : ℕ) : ∀ n, wireNum w base n < 2 ^ n
  | 0 => by simp [wireNum]
  | n + 1 => by
    have h1 : (w base).val < 2 := ZMod.val_lt _
    have h2 := wireNum_lt w (base + 1) n
    simp only [wireNum, pow_succ]
    omega

theorem wireNum_congr {w w' : ℕ → ZMod 2} {base n : ℕ}
    (h : ∀ j < n, w (base + j) = w' (base + j)) : wireNum w base n = wireNum w' base n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    simp only [wireNum]
    have h0 : w base = w' base := by simpa using h 0 (Nat.zero_lt_succ n)
    rw [h0, ih (fun j hj => by
      have := h (j + 1) (Nat.succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)]

theorem wireNum_eq_bitsNat {n : ℕ} (w : ℕ → ZMod 2) (base : ℕ) :
    wireNum w base n = bitsNat (fun j : Fin n => w (base + j.val)) := by
  induction n generalizing base with
  | zero =>
    symm
    rw [bitsNat_eq_sum]
    simp [wireNum]
  | succ n ih =>
    rw [wireNum, ih (base + 1), bitsNat_eq_sum, bitsNat_eq_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, pow_zero, mul_one, Fin.val_succ]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : base + (j.val + 1) = base + 1 + j.val := by omega
    rw [he, pow_succ]; ring

/-- Exact parity value of `n` wires against the `n` low bits of `c`. -/
def parVal (w : ℕ → ZMod 2) (base : ℕ) : ℕ → ℕ → ZMod 2
  | 0, _ => 0
  | n + 1, c => w base * ((c % 2 : ℕ) : ZMod 2) + parVal w (base + 1) n (c / 2)

theorem parVal_congr {w w' : ℕ → ZMod 2} {base n c : ℕ}
    (h : ∀ j < n, w (base + j) = w' (base + j)) : parVal w base n c = parVal w' base n c := by
  induction n generalizing base c with
  | zero => rfl
  | succ n ih =>
    simp only [parVal]
    have h0 : w base = w' base := by simpa using h 0 (Nat.zero_lt_succ n)
    rw [h0, ih (fun j hj => by
      have := h (j + 1) (Nat.succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)]

theorem parVal_eq_dot {n : ℕ} (w : ℕ → ZMod 2) (base c : ℕ) :
    parVal w base n c = dot (natBits n c) (fun j : Fin n => w (base + j.val)) := by
  induction n generalizing base c with
  | zero => simp [parVal, dot]
  | succ n ih =>
    rw [parVal, ih (base + 1) (c / 2), dot, dot, Fin.sum_univ_succ]
    congr 1
    · rw [Fin.val_zero, add_zero, mul_comm]
      congr 1
      apply ZMod.val_injective
      rw [natBits_apply, Fin.val_zero, pow_zero, Nat.div_one]
      have h2 : c % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have : (c % 2 ^ (n + 1)) % 2 = c % 2 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (Nat.succ_ne_zero n))]
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt h2]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have he : base + 1 + j.val = base + (j.val + 1) := by omega
      rw [he]
      congr 1
      apply ZMod.val_injective
      have hd : (c / 2) % 2 ^ n = (c % 2 ^ (n + 1)) / 2 := by
        rw [mod_two_pow_succ]
        have : c % 2 < 2 := Nat.mod_lt _ (by norm_num)
        omega
      rw [natBits_apply, natBits_apply, Fin.val_succ, hd, Nat.div_div_eq_div_mul, pow_succ', pow_succ']

/-- Parity of `n` wires against the `n` low bits of `c`, accumulated onto `acc`. -/
def parGtLoop (z0 z1 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List SLC.Gt
  | _, _, 0, _, _ => []
  | base, acc, n + 1, c, k =>
      Gt.and base (if c % 2 = 1 then z1 else z0) ::
      Gt.xor acc k ::
      parGtLoop z0 z1 (base + 1) (k + 1) n (c / 2) (k + 2)

/-- Parity of `n` wires against the `n` low bits of `c`: always `2 * n + 1` gates. -/
def parGt (z0 z1 base n c k : ℕ) : List SLC.Gt :=
  Gt.const 0 :: parGtLoop z0 z1 base k n c (k + 1)

theorem parGtLoop_length (z0 z1 base acc n c k : ℕ) :
    (parGtLoop z0 z1 base acc n c k).length = 2 * n := by
  induction n generalizing base acc c k with
  | zero => rfl
  | succ n ih => simp [parGtLoop, ih]; omega

theorem parGt_length (z0 z1 base n c k : ℕ) :
    (parGt z0 z1 base n c k).length = 2 * n + 1 := by
  simp [parGt, parGtLoop_length]

theorem parGtLoop_wf (z0 z1 base acc n c k : ℕ)
    (hz0 : z0 < k) (hz1 : z1 < k) (hb : base + n ≤ k) (ha : acc < k) :
    SLC.WF k (parGtLoop z0 z1 base acc n c k) := by
  induction n generalizing base acc c k with
  | zero => intro j hj; simp [parGtLoop] at hj
  | succ n ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [parGtLoop, List.getElem_cons_zero, add_zero, Gt.Reads]
      split_ifs <;> omega
    | succ j =>
      cases j with
      | zero =>
        simp only [parGtLoop, List.getElem_cons_succ, List.getElem_cons_zero, Gt.Reads]
        omega
      | succ j =>
        simp only [parGtLoop, List.getElem_cons_succ]
        have hih := ih (base + 1) (k + 1) (c / 2) (k + 2) (by omega) (by omega) (by omega) (by omega) j
          (by simp [parGtLoop] at hj; omega)
        have he : k + 2 + j = k + (j + 2) := by omega
        rw [← he]
        exact hih

theorem parGt_wf (z0 z1 base n c k : ℕ) (hz0 : z0 < k) (hz1 : z1 < k) (hb : base + n ≤ k) :
    SLC.WF k (parGt z0 z1 base n c k) := by
  intro j hj
  cases j with
  | zero => simp [parGt, Gt.Reads]
  | succ j =>
    simp only [parGt, List.getElem_cons_succ]
    have h := parGtLoop_wf z0 z1 base k n c (k + 1) (by omega) (by omega) (by omega) (by omega) j
      (by simp [parGt] at hj; omega)
    have he : k + 1 + j = k + (j + 1) := by omega
    rw [← he]; exact h

theorem parGtLoop_eval (w : ℕ → ZMod 2) (z0 z1 base acc n c k : ℕ)
    (hz0 : z0 < k) (hz1 : z1 < k) (hw0 : w z0 = 0) (hw1 : w z1 = 1)
    (hb : base + n ≤ k) (ha : acc < k) :
    SLC.run w k (parGtLoop z0 z1 base acc n c k) (if n = 0 then acc else k + 2 * n - 1) =
      w acc + parVal w base n c := by
  induction n generalizing w base acc c k with
  | zero => simp [parGtLoop, parVal, SLC.run]
  | succ n ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, parGtLoop, SLC.run_cons, Gt.val]
    set w1 := Function.update w k (w base * w (if c % 2 = 1 then z1 else z0))
    set w2 := Function.update w1 (k + 1) (w1 acc + w1 k)
    have hbit : w (if c % 2 = 1 then z1 else z0) = ((c % 2 : ℕ) : ZMod 2) := by
      rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h, hw0, hw1]
    have hw2z0 : w2 z0 = 0 := by
      simp [w2, w1, Function.update_of_ne (by omega : z0 ≠ k + 1),
        Function.update_of_ne (by omega : z0 ≠ k), hw0]
    have hw2z1 : w2 z1 = 1 := by
      simp [w2, w1, Function.update_of_ne (by omega : z1 ≠ k + 1),
        Function.update_of_ne (by omega : z1 ≠ k), hw1]
    have hw2k1 : w2 (k + 1) = w acc + w base * ((c % 2 : ℕ) : ZMod 2) := by
      simp [w2, w1, Function.update_self, Function.update_of_ne (by omega : acc ≠ k), hbit]
    have hih := ih w2 (base + 1) (k + 1) (c / 2) (k + 2)
      (by omega) (by omega) hw2z0 hw2z1 (by omega) (by omega)
    have hidx : (if n = 0 then k + 1 else k + 2 + 2 * n - 1) = k + 2 * (n + 1) - 1 := by
      split_ifs <;> omega
    rw [hidx] at hih
    have hpar : parVal w2 (base + 1) n (c / 2) = parVal w (base + 1) n (c / 2) :=
      parVal_congr fun j hj => by
        simp [w2, w1, Function.update_of_ne (by omega : base + 1 + j ≠ k + 1),
          Function.update_of_ne (by omega : base + 1 + j ≠ k)]
    rw [hih, hw2k1, hpar, parVal, add_assoc]

theorem parGt_eval (w : ℕ → ZMod 2) (z0 z1 base n c k : ℕ)
    (hz0 : z0 < k) (hz1 : z1 < k) (hw0 : w z0 = 0) (hw1 : w z1 = 1) (hb : base + n ≤ k) :
    SLC.run w k (parGt z0 z1 base n c k) (k + 2 * n) = parVal w base n c := by
  simp only [parGt, SLC.run_cons, Gt.val]
  set w1 := Function.update w k (0 : ZMod 2)
  have hw1z0 : w1 z0 = 0 := by simp [w1, Function.update_of_ne (by omega : z0 ≠ k), hw0]
  have hw1z1 : w1 z1 = 1 := by simp [w1, Function.update_of_ne (by omega : z1 ≠ k), hw1]
  have h := parGtLoop_eval w1 z0 z1 base k n c (k + 1)
    (by omega) (by omega) hw1z0 hw1z1 (by omega) (by omega)
  have hidx : (if n = 0 then k else k + 1 + 2 * n - 1) = k + 2 * n := by split_ifs <;> omega
  rw [hidx] at h
  have hk0 : w1 k = 0 := by simp [w1]
  have hpar : parVal w1 base n c = parVal w base n c :=
    parVal_congr fun j hj => by simp [w1, Function.update_of_ne (by omega : base + j ≠ k)]
  rw [h, hk0, zero_add, hpar]

/-- Equality test `[wireNum w base n = c % 2^n]` accumulated into `acc` via AND. -/
def eqGtLoop (z0 z1 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List SLC.Gt
  | _, _, 0, _, _ => []
  | base, acc, n + 1, c, k =>
      Gt.xor base (if c % 2 = 1 then z0 else z1) ::
      Gt.and acc k ::
      eqGtLoop z0 z1 (base + 1) (k + 1) n (c / 2) (k + 2)

/-- Equality test `[wireNum w base n = c % 2^n]`: always `2 * n + 1` gates. -/
def eqGt (z0 z1 base n c k : ℕ) : List SLC.Gt :=
  Gt.const 1 :: eqGtLoop z0 z1 base k n c (k + 1)

theorem eqGtLoop_length (z0 z1 base acc n c k : ℕ) :
    (eqGtLoop z0 z1 base acc n c k).length = 2 * n := by
  induction n generalizing base acc c k with
  | zero => rfl
  | succ n ih => simp [eqGtLoop, ih]; omega

theorem eqGt_length (z0 z1 base n c k : ℕ) :
    (eqGt z0 z1 base n c k).length = 2 * n + 1 := by
  simp [eqGt, eqGtLoop_length]

theorem eqGtLoop_wf (z0 z1 base acc n c k : ℕ)
    (hz0 : z0 < k) (hz1 : z1 < k) (hb : base + n ≤ k) (ha : acc < k) :
    SLC.WF k (eqGtLoop z0 z1 base acc n c k) := by
  induction n generalizing base acc c k with
  | zero => intro j hj; simp [eqGtLoop] at hj
  | succ n ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [eqGtLoop, List.getElem_cons_zero, add_zero, Gt.Reads]
      split_ifs <;> omega
    | succ j =>
      cases j with
      | zero =>
        simp only [eqGtLoop, List.getElem_cons_succ, List.getElem_cons_zero, Gt.Reads]
        omega
      | succ j =>
        simp only [eqGtLoop, List.getElem_cons_succ]
        have hih := ih (base + 1) (k + 1) (c / 2) (k + 2) (by omega) (by omega) (by omega) (by omega) j
          (by simp [eqGtLoop] at hj; omega)
        have he : k + 2 + j = k + (j + 2) := by omega
        rw [← he]; exact hih

theorem eqGt_wf (z0 z1 base n c k : ℕ) (hz0 : z0 < k) (hz1 : z1 < k) (hb : base + n ≤ k) :
    SLC.WF k (eqGt z0 z1 base n c k) := by
  intro j hj
  cases j with
  | zero => simp [eqGt, Gt.Reads]
  | succ j =>
    simp only [eqGt, List.getElem_cons_succ]
    have h := eqGtLoop_wf z0 z1 base k n c (k + 1) (by omega) (by omega) (by omega) (by omega) j
      (by simp [eqGt] at hj; omega)
    have he : k + 1 + j = k + (j + 1) := by omega
    rw [← he]; exact h

theorem eqGtLoop_eval (w : ℕ → ZMod 2) (z0 z1 base acc n c k : ℕ)
    (hz0 : z0 < k) (hz1 : z1 < k) (hw0 : w z0 = 0) (hw1 : w z1 = 1)
    (hb : base + n ≤ k) (ha : acc < k) :
    SLC.run w k (eqGtLoop z0 z1 base acc n c k) (if n = 0 then acc else k + 2 * n - 1) =
      if w acc = 1 ∧ wireNum w base n = c % 2 ^ n then 1 else 0 := by
  induction n generalizing w base acc c k with
  | zero =>
    simp only [eqGtLoop, SLC.run, ↓reduceIte, wireNum, pow_zero, Nat.mod_one, and_true]
    rcases zmod2_eq_zero_or_one (w acc) with h | h <;> simp [h]
  | succ n ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, eqGtLoop, SLC.run_cons, Gt.val]
    set w1 := Function.update w k (w base + w (if c % 2 = 1 then z0 else z1))
    set w2 := Function.update w1 (k + 1) (w1 acc * w1 k)
    have hw2z0 : w2 z0 = 0 := by
      simp [w2, w1, Function.update_of_ne (by omega : z0 ≠ k + 1),
        Function.update_of_ne (by omega : z0 ≠ k), hw0]
    have hw2z1 : w2 z1 = 1 := by
      simp [w2, w1, Function.update_of_ne (by omega : z1 ≠ k + 1),
        Function.update_of_ne (by omega : z1 ≠ k), hw1]
    have hbit : w base + w (if c % 2 = 1 then z0 else z1) =
        if (w base).val = c % 2 then 1 else 0 := by
      rcases zmod2_eq_zero_or_one (w base) with hx | hx <;>
        rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
        (simp only [hx, hc, hw0, hw1, zero_ne_one, ↓reduceIte]; decide)
    have hw2k1 : w2 (k + 1) = if w acc = 1 ∧ (w base).val = c % 2 then 1 else 0 := by
      have ha' : w1 acc = w acc := Function.update_of_ne (by omega : acc ≠ k) _ _
      have hk' : w1 k = w base + w (if c % 2 = 1 then z0 else z1) := Function.update_self _ _ _
      have hupd : w2 (k + 1) = w1 acc * w1 k := Function.update_self _ _ _
      rw [hupd, ha', hk', hbit]
      rcases zmod2_eq_zero_or_one (w acc) with hacc | hacc <;>
        by_cases hvb : (w base).val = c % 2 <;> simp [hacc, hvb]
    have hih := ih w2 (base + 1) (k + 1) (c / 2) (k + 2)
      (by omega) (by omega) hw2z0 hw2z1 (by omega) (by omega)
    have hidx : (if n = 0 then k + 1 else k + 2 + 2 * n - 1) = k + 2 * (n + 1) - 1 := by
      split_ifs <;> omega
    rw [hidx] at hih
    have hwn : wireNum w2 (base + 1) n = wireNum w (base + 1) n :=
      wireNum_congr fun j hj => by
        simp [w2, w1, Function.update_of_ne (by omega : base + 1 + j ≠ k + 1),
          Function.update_of_ne (by omega : base + 1 + j ≠ k)]
    rw [hih, hwn, hw2k1]
    have hdiv := mod_two_pow_succ c n
    have hvb : (w base).val < 2 := ZMod.val_lt _
    have hcm : c % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hiff : ((if w acc = 1 ∧ (w base).val = c % 2 then (1 : ZMod 2) else 0) = 1 ∧
        wireNum w (base + 1) n = (c / 2) % 2 ^ n) ↔
        (w acc = 1 ∧ wireNum w base (n + 1) = c % 2 ^ (n + 1)) := by
      rw [wireNum, hdiv]
      by_cases h1 : w acc = 1 ∧ (w base).val = c % 2
      · rw [ite_eq_left h1]
        simp only [true_and]
        constructor
        · intro h2; exact ⟨h1.1, by omega⟩
        · intro ⟨_, h2⟩; omega
      · rw [ite_eq_right h1]
        simp only [zero_ne_one, false_and, false_iff]
        intro ⟨h2, h3⟩; exact h1 ⟨h2, by omega⟩
    by_cases hA : (if w acc = 1 ∧ (w base).val = c % 2 then (1 : ZMod 2) else 0) = 1 ∧
        wireNum w (base + 1) n = (c / 2) % 2 ^ n
    · rw [ite_eq_left hA, ite_eq_left (hiff.1 hA)]
    · rw [ite_eq_right hA, ite_eq_right (fun h => hA (hiff.2 h))]

theorem eqGt_eval (w : ℕ → ZMod 2) (z0 z1 base n c k : ℕ)
    (hz0 : z0 < k) (hz1 : z1 < k) (hw0 : w z0 = 0) (hw1 : w z1 = 1) (hb : base + n ≤ k) :
    SLC.run w k (eqGt z0 z1 base n c k) (k + 2 * n) =
      if wireNum w base n = c % 2 ^ n then 1 else 0 := by
  simp only [eqGt, SLC.run_cons, Gt.val]
  set w1 := Function.update w k (1 : ZMod 2)
  have hw1z0 : w1 z0 = 0 := by simp [w1, Function.update_of_ne (by omega : z0 ≠ k), hw0]
  have hw1z1 : w1 z1 = 1 := by simp [w1, Function.update_of_ne (by omega : z1 ≠ k), hw1]
  have h := eqGtLoop_eval w1 z0 z1 base k n c (k + 1)
    (by omega) (by omega) hw1z0 hw1z1 (by omega) (by omega)
  have hidx : (if n = 0 then k else k + 1 + 2 * n - 1) = k + 2 * n := by split_ifs <;> omega
  rw [hidx] at h
  have hk1 : w1 k = 1 := by simp [w1]
  have hwn : wireNum w1 base n = wireNum w base n :=
    wireNum_congr fun j hj => by simp [w1, Function.update_of_ne (by omega : base + j ≠ k)]
  rw [h, hk1, hwn]
  simp

/-- Strict comparison `[wireNum w base n < c % 2^n ∨ (wireNum w base n = c % 2^n ∧ w acc = 1)]`. -/
def ltGtLoop (z0 z1 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List SLC.Gt
  | _, _, 0, _, _ => []
  | base, acc, n + 1, c, k =>
      let sel := if c % 2 = 1 then z1 else z0
      Gt.xor base z1 ::
      Gt.xor acc sel ::
      Gt.and (if c % 2 = 1 then base else k) (k + 1) ::
      Gt.xor (k + 2) sel ::
      ltGtLoop z0 z1 (base + 1) (k + 3) n (c / 2) (k + 4)

/-- Strict comparison `[wireNum w base n < c]` for any `c ≤ 2^n`: always `4 * n + 2` gates. -/
def ltGt (z0 z1 base n c k : ℕ) : List SLC.Gt :=
  Gt.const 0 ::
  (ltGtLoop z0 z1 base k n c (k + 1) ++
   [Gt.xor (k + 4 * n) (if 2 ^ n ≤ c then z1 else z0)])

theorem ltGtLoop_length (z0 z1 base acc n c k : ℕ) :
    (ltGtLoop z0 z1 base acc n c k).length = 4 * n := by
  induction n generalizing base acc c k with
  | zero => rfl
  | succ n ih => simp [ltGtLoop, ih]; omega

theorem ltGt_length (z0 z1 base n c k : ℕ) :
    (ltGt z0 z1 base n c k).length = 4 * n + 2 := by
  simp [ltGt, ltGtLoop_length]

theorem ltGtLoop_wf (z0 z1 base acc n c k : ℕ)
    (hz0 : z0 < k) (hz1 : z1 < k) (hb : base + n ≤ k) (ha : acc < k) :
    SLC.WF k (ltGtLoop z0 z1 base acc n c k) := by
  induction n generalizing base acc c k with
  | zero => intro j hj; simp [ltGtLoop] at hj
  | succ n ih =>
    intro j hj
    cases j with
    | zero => simp only [ltGtLoop, List.getElem_cons_zero, add_zero, Gt.Reads]; omega
    | succ j =>
      cases j with
      | zero =>
        simp only [ltGtLoop, List.getElem_cons_succ, List.getElem_cons_zero, Gt.Reads]
        split_ifs <;> omega
      | succ j =>
        cases j with
        | zero =>
          simp only [ltGtLoop, List.getElem_cons_succ, List.getElem_cons_zero, Gt.Reads]
          split_ifs <;> omega
        | succ j =>
          cases j with
          | zero =>
            simp only [ltGtLoop, List.getElem_cons_succ, List.getElem_cons_zero, Gt.Reads]
            split_ifs <;> omega
          | succ j =>
            simp only [ltGtLoop, List.getElem_cons_succ]
            have hih := ih (base + 1) (k + 3) (c / 2) (k + 4)
              (by omega) (by omega) (by omega) (by omega) j (by simp [ltGtLoop] at hj; omega)
            have he : k + 4 + j = k + (j + 4) := by omega
            rw [← he]; exact hih

theorem wf_append {k : ℕ} {gs hs : List SLC.Gt}
    (hg : SLC.WF k gs) (hh : SLC.WF (k + gs.length) hs) : SLC.WF k (gs ++ hs) := by
  intro j hj
  rw [List.length_append] at hj
  by_cases h : j < gs.length
  · rw [List.getElem_append_left h]; exact hg j h
  · rw [List.getElem_append_right (by omega)]
    have := hh (j - gs.length) (by omega)
    have he : k + gs.length + (j - gs.length) = k + j := by omega
    rw [he] at this; exact this

theorem ltGt_wf (z0 z1 base n c k : ℕ) (hz0 : z0 < k) (hz1 : z1 < k) (hb : base + n ≤ k) :
    SLC.WF k (ltGt z0 z1 base n c k) := by
  intro j hj
  cases j with
  | zero => simp [ltGt, Gt.Reads]
  | succ j =>
    simp only [ltGt, List.getElem_cons_succ]
    have hA : SLC.WF (k + 1) (ltGtLoop z0 z1 base k n c (k + 1) ++
        [Gt.xor (k + 4 * n) (if 2 ^ n ≤ c then z1 else z0)]) := by
      refine wf_append (ltGtLoop_wf z0 z1 base k n c (k + 1) (by omega) (by omega) (by omega) (by omega)) ?_
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [List.getElem_cons_zero, add_zero, ltGtLoop_length, Gt.Reads]
      split_ifs <;> omega
    have := hA j (by simp only [ltGt, List.length_cons, List.length_append] at hj ⊢; omega)
    have he : k + 1 + j = k + (j + 1) := by omega
    rw [← he]; exact this

theorem ltGtLoop_eval (w : ℕ → ZMod 2) (z0 z1 base acc n c k : ℕ)
    (hz0 : z0 < k) (hz1 : z1 < k) (hw0 : w z0 = 0) (hw1 : w z1 = 1)
    (hb : base + n ≤ k) (ha : acc < k) :
    SLC.run w k (ltGtLoop z0 z1 base acc n c k) (if n = 0 then acc else k + 4 * n - 1) =
      if wireNum w base n < c % 2 ^ n ∨ (wireNum w base n = c % 2 ^ n ∧ w acc = 1) then 1 else 0 := by
  induction n generalizing w base acc c k with
  | zero =>
    simp only [ltGtLoop, SLC.run, ↓reduceIte, wireNum, pow_zero, Nat.mod_one, lt_self_iff_false,
      true_and, false_or]
    rcases zmod2_eq_zero_or_one (w acc) with h | h <;> simp [h]
  | succ n ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, ltGtLoop, SLC.run_cons, Gt.val]
    set sel := if c % 2 = 1 then z1 else z0
    set w1 := Function.update w k (w base + w z1)
    set w2 := Function.update w1 (k + 1) (w1 acc + w1 sel)
    set w3 := Function.update w2 (k + 2) (w2 (if c % 2 = 1 then base else k) * w2 (k + 1))
    set w4 := Function.update w3 (k + 3) (w3 (k + 2) + w3 sel)
    have hsel_lt : sel < k := by dsimp [sel]; split_ifs <;> omega
    have hw4z0 : w4 z0 = 0 := by
      simp [w4, w3, w2, w1,
        Function.update_of_ne (by omega : z0 ≠ k + 3),
        Function.update_of_ne (by omega : z0 ≠ k + 2),
        Function.update_of_ne (by omega : z0 ≠ k + 1),
        Function.update_of_ne (by omega : z0 ≠ k), hw0]
    have hw4z1 : w4 z1 = 1 := by
      simp [w4, w3, w2, w1,
        Function.update_of_ne (by omega : z1 ≠ k + 3),
        Function.update_of_ne (by omega : z1 ≠ k + 2),
        Function.update_of_ne (by omega : z1 ≠ k + 1),
        Function.update_of_ne (by omega : z1 ≠ k), hw1]
    have hw1s : w1 sel = w sel := Function.update_of_ne (by omega : sel ≠ k) _ _
    have hw1a : w1 acc = w acc := Function.update_of_ne (by omega : acc ≠ k) _ _
    have hw2k : w2 k = w base + 1 := by
      simp [w2, w1, Function.update_self, hw1]
    have hw2b : w2 base = w base := by
      simp [w2, w1, Function.update_of_ne (by omega : base ≠ k + 1),
        Function.update_of_ne (by omega : base ≠ k)]
    have hw3s : w3 sel = w sel := by
      simp [w3, w2, w1, Function.update_of_ne (by omega : sel ≠ k + 2),
        Function.update_of_ne (by omega : sel ≠ k + 1),
        Function.update_of_ne (by omega : sel ≠ k)]
    have hw4k3 : w4 (k + 3) =
        if (w base).val < c % 2 ∨ ((w base).val = c % 2 ∧ w acc = 1) then 1 else 0 := by
      have h4s : w4 (k + 3) = w3 (k + 2) + w3 sel := Function.update_self _ _ _
      have h3s : w3 (k + 2) = w2 (if c % 2 = 1 then base else k) * w2 (k + 1) := Function.update_self _ _ _
      have h2s : w2 (k + 1) = w1 acc + w1 sel := Function.update_self _ _ _
      rw [h4s, h3s, hw3s, h2s, hw1a, hw1s]
      rcases zmod2_eq_zero_or_one (w base) with hx | hx <;>
        rcases zmod2_eq_zero_or_one (w acc) with ha' | ha' <;>
        rcases Nat.mod_two_eq_zero_or_one c with hc | hc
      all_goals
        simp only [sel, hc, hw2k, hw2b, hx, ha', hw0, hw1, zero_ne_one, ↓reduceIte]
        decide
    have hih := ih w4 (base + 1) (k + 3) (c / 2) (k + 4)
      (by omega) (by omega) hw4z0 hw4z1 (by omega) (by omega)
    have hidx : (if n = 0 then k + 3 else k + 4 + 4 * n - 1) = k + 4 * (n + 1) - 1 := by
      split_ifs <;> omega
    rw [hidx] at hih
    have hwn : wireNum w4 (base + 1) n = wireNum w (base + 1) n :=
      wireNum_congr fun j hj => by
        simp [w4, w3, w2, w1,
          Function.update_of_ne (by omega : base + 1 + j ≠ k + 3),
          Function.update_of_ne (by omega : base + 1 + j ≠ k + 2),
          Function.update_of_ne (by omega : base + 1 + j ≠ k + 1),
          Function.update_of_ne (by omega : base + 1 + j ≠ k)]
    rw [hih, hwn, hw4k3]
    have hdiv := mod_two_pow_succ c n
    have hvb : (w base).val < 2 := ZMod.val_lt _
    have hcm : c % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hiff : (wireNum w (base + 1) n < (c / 2) % 2 ^ n ∨
        (wireNum w (base + 1) n = (c / 2) % 2 ^ n ∧
          (if (w base).val < c % 2 ∨ ((w base).val = c % 2 ∧ w acc = 1) then (1 : ZMod 2) else 0) = 1)) ↔
        (wireNum w base (n + 1) < c % 2 ^ (n + 1) ∨
          (wireNum w base (n + 1) = c % 2 ^ (n + 1) ∧ w acc = 1)) := by
      rw [wireNum, hdiv]
      by_cases h1 : (w base).val < c % 2 ∨ ((w base).val = c % 2 ∧ w acc = 1)
      · simp only [h1, ↓reduceIte, and_true]
        constructor
        · intro h2; rcases h2 with h2 | h2
          · left; omega
          · rcases h1 with h1 | ⟨h1a, h1b⟩
            · left; omega
            · right; exact ⟨by omega, h1b⟩
        · intro h2; rcases h2 with h2 | ⟨h2a, _⟩
          · by_cases hlt : wireNum w (base + 1) n < (c / 2) % 2 ^ n
            · left; exact hlt
            · right; omega
          · right; omega
      · simp only [h1, ↓reduceIte, zero_ne_one, and_false, or_false]
        push Not at h1
        constructor
        · intro h2; left; omega
        · intro h2; rcases h2 with h2 | ⟨h2a, h2b⟩
          · omega
          · exfalso; exact h1.2 (by omega) h2b
    by_cases hA : wireNum w (base + 1) n < (c / 2) % 2 ^ n ∨
        (wireNum w (base + 1) n = (c / 2) % 2 ^ n ∧
          (if (w base).val < c % 2 ∨ ((w base).val = c % 2 ∧ w acc = 1) then (1 : ZMod 2) else 0) = 1)
    · rw [ite_eq_left hA, ite_eq_left (hiff.1 hA)]
    · rw [ite_eq_right hA, ite_eq_right (fun h => hA (hiff.2 h))]

theorem ltGt_eval (w : ℕ → ZMod 2) (z0 z1 base n c k : ℕ)
    (hz0 : z0 < k) (hz1 : z1 < k) (hw0 : w z0 = 0) (hw1 : w z1 = 1) (hb : base + n ≤ k)
    (hc : c ≤ 2 ^ n) :
    SLC.run w k (ltGt z0 z1 base n c k) (k + 4 * n + 1) =
      if wireNum w base n < c then 1 else 0 := by
  simp only [ltGt, SLC.run_cons, SLC.run_append, ltGtLoop_length, Gt.val]
  set w1 := Function.update w k (0 : ZMod 2)
  set w2 := SLC.run w1 (k + 1) (ltGtLoop z0 z1 base k n c (k + 1))
  have hw1z0 : w1 z0 = 0 := by simp [w1, Function.update_of_ne (by omega : z0 ≠ k), hw0]
  have hw1z1 : w1 z1 = 1 := by simp [w1, Function.update_of_ne (by omega : z1 ≠ k), hw1]
  have hL := ltGtLoop_eval w1 z0 z1 base k n c (k + 1)
    (by omega) (by omega) hw1z0 hw1z1 (by omega) (by omega)
  have hidx : (if n = 0 then k else k + 1 + 4 * n - 1) = k + 4 * n := by split_ifs <;> omega
  rw [hidx] at hL
  have hk0 : w1 k = 0 := by simp [w1]
  have hwn : wireNum w1 base n = wireNum w base n :=
    wireNum_congr fun j hj => by simp [w1, Function.update_of_ne (by omega : base + j ≠ k)]
  have hw2k : w2 (k + 4 * n) = if wireNum w base n < c % 2 ^ n then 1 else 0 := by
    change SLC.run w1 (k + 1) (ltGtLoop z0 z1 base k n c (k + 1)) (k + 4 * n) = _
    rw [hL, hk0, hwn]
    simp
  have hw2z0 : w2 z0 = 0 := by dsimp only [w2]; rw [SLC.run_lt _ _ _ (by omega)]; exact hw1z0
  have hw2z1 : w2 z1 = 1 := by dsimp only [w2]; rw [SLC.run_lt _ _ _ (by omega)]; exact hw1z1
  have hpos : k + 1 + 4 * n = k + 4 * n + 1 := by omega
  change SLC.run w2 (k + 1 + 4 * n) [Gt.xor (k + 4 * n) (if 2 ^ n ≤ c then z1 else z0)]
      (k + 4 * n + 1) = _
  rw [hpos, SLC.run_cons_self]
  simp only [Gt.val, hw2k]
  rcases lt_or_eq_of_le hc with hlt | rfl
  · have hnot : ¬ 2 ^ n ≤ c := by omega
    simp only [hnot, ↓reduceIte, hw2z0, add_zero, Nat.mod_eq_of_lt hlt]
  · have hlt' : wireNum w base n < 2 ^ n := wireNum_lt w base n
    simp [hw2z1, hlt']

end Gadgets

/-! ### 2. Raw wire layout of `WDL D e` and extraction lemmas -/

section RawLayout

variable (D e : ℕ) [NeZero D]

/-- The unused wires of `WDL D e` (label target, record, pad, flag, pool), kept in the raw query
vector so every query wire of `CW (WDL D e) (KD D e) Unit` appears once. -/
abbrev RestWL : Type :=
  (Fin (K₁ D) ⊕ (Fin (K₂ D e + Kx D e) ⊕ Fin (K₁ D))) ⊕ (Fin 1 ⊕ PoolDL D e)

/-- Number of unused wires in `RestWL D e`. -/
def nRestWL : ℕ := K₁ D + (K₂ D e + Kx D e) + K₁ D + 1 + 600 * K₂ D e

omit [NeZero D] in
theorem card_restWL : Fintype.card (RestWL D e) = nRestWL D e := by
  simp only [RestWL, PoolDL, nRestWL, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Canonical positions of mask, tag, label-word, and offset wires in the raw query vector. -/
abbrev posMaskL : ℕ := 0
abbrev posTagL : ℕ := KD D e
abbrev posLabL : ℕ := KD D e + 1
abbrev posOffL : ℕ := KD D e + 1 + K₁ D

/-- Total number of raw query wires `Fin (KD D e) ⊕ (Unit ⊕ WDL D e)` of the linear circuit. -/
abbrev nRawL : ℕ := KD D e + 1 + K₁ D + q D e + nRestWL D e

omit [NeZero D] in
theorem nRawL_le : nRawL D e ≤ 610 * K₂ D e := by
  have hKh := Kh_le_q (D := D) (e := e)
  unfold nRawL nRestWL KD Kx K₂ K₁ q bP bF at *
  omega

/-- Bijection between `Fin (nRawL D e)` and the query wires `Fin (KD D e) ⊕ (Unit ⊕ WDL D e)`. -/
noncomputable def rawWireEquivL : Fin (nRawL D e) ≃ Fin (KD D e) ⊕ (Unit ⊕ WDL D e) :=
  let eSplit : WDL D e ≃ (Fin (K₁ D) ⊕ Fin (q D e)) ⊕ RestWL D e :=
    { toFun := fun
        | .inl (.inl (.inl t)) => .inr (.inl (.inl t))
        | .inl (.inl (.inr (.inl l))) => .inl (.inl l)
        | .inl (.inl (.inr (.inr (.inl r)))) => .inr (.inl (.inr (.inl r)))
        | .inl (.inl (.inr (.inr (.inr p)))) => .inr (.inl (.inr (.inr p)))
        | .inl (.inr (.inl o)) => .inl (.inr o)
        | .inl (.inr (.inr f)) => .inr (.inr (.inl f))
        | .inr pool => .inr (.inr (.inr pool))
      invFun := fun
        | .inl (.inl l) => .inl (.inl (.inr (.inl l)))
        | .inl (.inr o) => .inl (.inr (.inl o))
        | .inr (.inl (.inl t)) => .inl (.inl (.inl t))
        | .inr (.inl (.inr (.inl r))) => .inl (.inl (.inr (.inr (.inl r))))
        | .inr (.inl (.inr (.inr p))) => .inl (.inl (.inr (.inr (.inr p))))
        | .inr (.inr (.inl f)) => .inl (.inr (.inr f))
        | .inr (.inr (.inr pool)) => .inr pool
      left_inv := fun w => by rcases w with ((t | (l | (r | p))) | (o | f)) | pool <;> rfl
      right_inv := fun w => by rcases w with (l | o) | ((t | (r | p)) | (f | pool)) <;> rfl }
  let eRest : Fin (nRestWL D e) ≃ RestWL D e :=
    (Equiv.cast (congrArg Fin (card_restWL D e).symm)).trans (Fintype.equivFin (RestWL D e)).symm
  let e1 : Fin (nRawL D e) ≃
      ((((Fin (KD D e) ⊕ Unit) ⊕ Fin (K₁ D)) ⊕ Fin (q D e)) ⊕ Fin (nRestWL D e)) :=
    (finSumFinEquiv.symm).trans <|
      Equiv.sumCongr
        ((finSumFinEquiv.symm).trans <|
          Equiv.sumCongr
            ((finSumFinEquiv.symm).trans <|
              Equiv.sumCongr
                ((finSumFinEquiv.symm).trans <|
                  Equiv.sumCongr (Equiv.refl _) (Equiv.equivPUnit (Fin 1)))
                (Equiv.refl _))
            (Equiv.refl _))
        (Equiv.refl _)
  let e2 : ((((Fin (KD D e) ⊕ Unit) ⊕ Fin (K₁ D)) ⊕ Fin (q D e)) ⊕ Fin (nRestWL D e)) ≃
      Fin (KD D e) ⊕ (Unit ⊕ ((Fin (K₁ D) ⊕ Fin (q D e)) ⊕ RestWL D e)) :=
    { toFun := fun
        | .inl (.inl (.inl (.inl m))) => .inl m
        | .inl (.inl (.inl (.inr u))) => .inr (.inl u)
        | .inl (.inl (.inr l)) => .inr (.inr (.inl (.inl l)))
        | .inl (.inr o) => .inr (.inr (.inl (.inr o)))
        | .inr r => .inr (.inr (.inr (eRest r)))
      invFun := fun
        | .inl m => .inl (.inl (.inl (.inl m)))
        | .inr (.inl u) => .inl (.inl (.inl (.inr u)))
        | .inr (.inr (.inl (.inl l))) => .inl (.inl (.inr l))
        | .inr (.inr (.inl (.inr o))) => .inl (.inr o)
        | .inr (.inr (.inr r)) => .inr (eRest.symm r)
      left_inv := fun x => by rcases x with (((m | u) | l) | o) | r <;> simp
      right_inv := fun x => by rcases x with m | (u | ((l | o) | r)) <;> simp }
  e1.trans (e2.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) eSplit.symm)))

/-- **Raw wire vector** of a query input `(m, (tag, w))` to `wordFn (gDL y)`: a pure coordinate
reordering of the physical query wires of `CW (WDL D e) (KD D e) Unit`. -/
noncomputable def rawBitsL (p : (Fin (KD D e) → ZMod 2) × (St Unit × St (WDL D e)))
    (i : Fin (nRawL D e)) : ZMod 2 :=
  match rawWireEquivL D e i with
  | .inl j => p.1 j
  | .inr (.inl u) => p.2.1 u
  | .inr (.inr w) => p.2.2 w

/-- Flat memory initialized with `rawBitsL D e p` at wires `0, …, nRawL D e - 1` and `0` above. -/
noncomputable def rawMemL (p : (Fin (KD D e) → ZMod 2) × (St Unit × St (WDL D e))) (i : ℕ) : ZMod 2 :=
  if h : i < nRawL D e then rawBitsL D e p ⟨i, h⟩ else 0

variable {D e}

omit [NeZero D] in
theorem rawBitsL_mask (p : (Fin (KD D e) → ZMod 2) × (St Unit × St (WDL D e)))
    (j : Fin (KD D e)) :
    rawMemL D e p j.val = p.1 j := by
  have hj : j.val < nRawL D e := by unfold nRawL; omega
  have hj1 : j.val < KD D e + 1 + K₁ D + q D e := by omega
  have hj2 : j.val < KD D e + 1 + K₁ D := by omega
  have hj3 : j.val < KD D e + 1 := by omega
  have h1 : (⟨j.val, hj⟩ : Fin (nRawL D e)) =
      Fin.castAdd (nRestWL D e) (Fin.castAdd (q D e) (Fin.castAdd (K₁ D) (Fin.castAdd 1 j))) := by
    ext; simp
  simp only [rawMemL, hj, ↓reduceDIte, rawBitsL, h1, rawWireEquivL, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
  rfl

omit [NeZero D] in
theorem rawBitsL_tag (p : (Fin (KD D e) → ZMod 2) × (St Unit × St (WDL D e))) :
    rawMemL D e p (posTagL D e) = p.2.1 () := by
  have ht : KD D e < nRawL D e := by unfold nRawL; omega
  have h1 : (⟨KD D e, ht⟩ : Fin (nRawL D e)) =
      Fin.castAdd (nRestWL D e) (Fin.castAdd (q D e)
        (Fin.castAdd (K₁ D) (Fin.natAdd (KD D e) (0 : Fin 1)))) := by
    ext; simp
  simp only [posTagL, rawMemL, ht, ↓reduceDIte, rawBitsL, h1, rawWireEquivL, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr]
  rfl

omit [NeZero D] in
theorem rawBitsL_lab (p : (Fin (KD D e) → ZMod 2) × (St Unit × St (WDL D e))) (j : Fin (K₁ D)) :
    rawMemL D e p (posLabL D e + j.val) = p.2.2 (Sum.inl (Sum.inl (Sum.inr (Sum.inl j)))) := by
  have hl : KD D e + 1 + j.val < nRawL D e := by unfold nRawL; omega
  have h1 : (⟨KD D e + 1 + j.val, hl⟩ : Fin (nRawL D e)) =
      Fin.castAdd (nRestWL D e) (Fin.castAdd (q D e) (Fin.natAdd (KD D e + 1) j)) := by
    ext; simp
  simp only [posLabL, rawMemL, hl, ↓reduceDIte, rawBitsL, h1, rawWireEquivL, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
  rfl

omit [NeZero D] in
theorem rawBitsL_off (p : (Fin (KD D e) → ZMod 2) × (St Unit × St (WDL D e))) (j : Fin (q D e)) :
    rawMemL D e p (posOffL D e + j.val) = p.2.2 (Sum.inl (Sum.inr (Sum.inl j))) := by
  have ho : KD D e + 1 + K₁ D + j.val < nRawL D e := by unfold nRawL; omega
  have h1 : (⟨KD D e + 1 + K₁ D + j.val, ho⟩ : Fin (nRawL D e)) =
      Fin.castAdd (nRestWL D e) (Fin.natAdd (KD D e + 1 + K₁ D) j) := by
    ext; simp
  simp only [posOffL, rawMemL, ho, ↓reduceDIte, rawBitsL, h1, rawWireEquivL, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
  rfl

/-- `wordLeaf` decoding is the identity on wires. -/
theorem wordLeaf_dec (K : ℕ) (w : Fin K → ZMod 2) : (wordLeaf K).E.dec w = w := by
  conv_lhs => rw [← wordLeaf_enc K w]
  exact (wordLeaf K).E.dec_enc w

/-- Raw-wire decoding of the label word in `dgEnc`. -/
theorem dgEnc_dec_lab (w : St (WDL D e)) :
    ((dgEnc D e (PoolDL D e)).dec w).1.2.1 =
      fun j => w (Sum.inl (Sum.inl (Sum.inr (Sum.inl j)))) :=
  wordLeaf_dec (K₁ D) (fun j => w (Sum.inl (Sum.inl (Sum.inr (Sum.inl j)))))

/-- Raw-wire decoding of the offset in `dgEnc`. -/
theorem dgEnc_dec_off (w : St (WDL D e)) :
    (((dgEnc D e (PoolDL D e)).dec w).2.1 : ℕ) =
      bitsNat (fun j : Fin (q D e) => w (Sum.inl (Sum.inr (Sum.inl j)))) := by
  have hlt : bitsNat (fun j : Fin (q D e) => w (Sum.inl (Sum.inr (Sum.inl j)))) < 2 ^ q D e :=
    bitsNat_lt _
  change (bitsNat (fun j : Fin (q D e) => w (Sum.inl (Sum.inr (Sum.inl j)))) % Qn D e) = _
  exact Nat.mod_eq_of_lt hlt

end RawLayout

/-! ### 3. Flat, constant-length straight-line circuit for the dense oracle -/

section CoreCircuit

variable (D e : ℕ)

/-- Number of gates per label row in `denseCircCore`. -/
def denseStepLen : ℕ :=
  8 * q D e + 4 * K₁ D + 2 * K₂ D e + 2 * Kh D e + 2 * bF e + 19

/-- Total number of gates of `denseCircCore` (completely independent of the target vector `y`). -/
def denseCircLen : ℕ := 5 + D * denseStepLen D e + 8

/-- Offset within one row iteration to the wire holding `pRec(x) = dot(w₂(x), m)`. -/
def pRecOff : ℕ :=
  (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 +
  (2 * K₁ D + 1) + (2 * K₂ D e + 1) + (2 * Kh D e + 1) + (2 * bF e + 1) + 1

/-- Wire offsets of `(newAcc1, newAcc2, newHit)` relative to row start `k`. -/
def newAcc1Off : ℕ := pRecOff D e + 3
def newHitOff : ℕ := pRecOff D e + 4 + (2 * K₁ D + 1)
def newAcc2Off : ℕ := pRecOff D e + 4 + (2 * K₁ D + 1) + 2

/-- One row `(x, lo, hi, rIdx, h, m)` of the dense straight-line circuit. -/
def denseRowGates (posMask posLab posOff z0 z1 : ℕ)
    (x lo hi rIdx h m acc1 acc2 hit k : ℕ) : List SLC.Gt :=
  let gLtLo := ltGt z0 z1 posOff (q D e) lo k
  let wLtLo := k + 4 * q D e + 1
  let k1 := k + 4 * q D e + 2
  let gGeLo := [Gt.xor wLtLo z1]
  let wGeLo := k1
  let k2 := k1 + 1
  let gLtHi := ltGt z0 z1 posOff (q D e) hi k2
  let wLtHi := k2 + 4 * q D e + 1
  let k3 := k2 + 4 * q D e + 2
  let gSel1 := [Gt.and wGeLo wLtHi]
  let wSel1 := k3
  let k4 := k3 + 1
  let gPLab := parGt z0 z1 posMask (K₁ D) x k4
  let wPLab := k4 + 2 * K₁ D
  let k5 := k4 + 2 * K₁ D + 1
  let gPR := parGt z0 z1 (posMask + K₁ D) (K₂ D e) rIdx k5
  let wPR := k5 + 2 * K₂ D e
  let k6 := k5 + 2 * K₂ D e + 1
  let gPH := parGt z0 z1 (posMask + K₁ D + K₂ D e) (Kh D e) h k6
  let wPH := k6 + 2 * Kh D e
  let k7 := k6 + 2 * Kh D e + 1
  let gPM := parGt z0 z1 (posMask + K₁ D + K₂ D e + Kh D e) (bF e) m k7
  let wPM := k7 + 2 * bF e
  let k8 := k7 + 2 * bF e + 1
  let gCombine :=
    [ Gt.xor wPR wPH,
      Gt.xor k8 wPM,
      Gt.xor wPLab (k8 + 1),
      Gt.and wSel1 (k8 + 2),
      Gt.xor acc1 (k8 + 3) ]
  let wPRec := k8 + 1
  let k9 := k8 + 5
  let gEqL := eqGt z0 z1 posLab (K₁ D) x k9
  let wEqL := k9 + 2 * K₁ D
  let k10 := k9 + 2 * K₁ D + 1
  let gTail :=
    [ Gt.xor hit wEqL,
      Gt.and wEqL wPRec,
      Gt.xor acc2 (k10 + 1) ]
  gLtLo ++ gGeLo ++ gLtHi ++ gSel1 ++ gPLab ++ gPR ++ gPH ++ gPM ++ gCombine ++ gEqL ++ gTail

theorem denseRowGates_length (posMask posLab posOff z0 z1 x lo hi rIdx h m acc1 acc2 hit k : ℕ) :
    (denseRowGates D e posMask posLab posOff z0 z1 x lo hi rIdx h m acc1 acc2 hit k).length =
      denseStepLen D e := by
  simp only [denseRowGates, List.length_append, List.length_cons, List.length_nil,
    ltGt_length, parGt_length, eqGt_length, denseStepLen]
  omega

/-- Loop over rows, updating `(acc1, acc2, hit, k)`. -/
def denseLoopGates (posMask posLab posOff z0 z1 : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → List SLC.Gt
  | [], _, _, _, _ => []
  | (x, lo, hi, rIdx, h, m) :: rs, acc1, acc2, hit, k =>
      denseRowGates D e posMask posLab posOff z0 z1 x lo hi rIdx h m acc1 acc2 hit k ++
      denseLoopGates posMask posLab posOff z0 z1 rs
        (k + newAcc1Off D e) (k + newAcc2Off D e) (k + newHitOff D e) (k + denseStepLen D e)

theorem denseLoopGates_length (posMask posLab posOff z0 z1 : ℕ)
    (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (acc1 acc2 hit k : ℕ) :
    (denseLoopGates D e posMask posLab posOff z0 z1 rows acc1 acc2 hit k).length =
      rows.length * denseStepLen D e := by
  induction rows generalizing acc1 acc2 hit k with
  | nil => simp [denseLoopGates]
  | cons r rs ih =>
    rcases r with ⟨x, lo, hi, rIdx, h, m⟩
    simp only [denseLoopGates, List.length_append, denseRowGates_length, ih, List.length_cons,
      Nat.succ_mul]
    omega

/-- Final accumulator wire indices after `m` rows starting at `k0 = nIn + 5`. -/
def finalAcc1 (nIn m : ℕ) : ℕ :=
  if m = 0 then nIn + 2 else nIn + 5 + (m - 1) * denseStepLen D e + newAcc1Off D e
def finalAcc2 (nIn m : ℕ) : ℕ :=
  if m = 0 then nIn + 3 else nIn + 5 + (m - 1) * denseStepLen D e + newAcc2Off D e
def finalHit (nIn m : ℕ) : ℕ :=
  if m = 0 then nIn + 4 else nIn + 5 + (m - 1) * denseStepLen D e + newHitOff D e

/-- Epilogue combining `acc1`, `acc2`, `hit`, `pRec(0)`, `vd`, and the tag bit `posTag`. -/
def denseEpilogueGates (nIn posTag : ℕ) (vd : Bool) (m : ℕ) : List SLC.Gt :=
  let z0 := nIn
  let z1 := nIn + 1
  let kEnd := nIn + 5 + m * denseStepLen D e
  let wAcc1 := finalAcc1 D e nIn m
  let wAcc2 := finalAcc2 D e nIn m
  let wHit := finalHit D e nIn m
  let wPRec0 := if m = 0 then z0 else nIn + 5 + pRecOff D e
  [ Gt.xor wHit z1,
    Gt.and kEnd wPRec0,
    Gt.xor wAcc2 (kEnd + 1),
    Gt.and wAcc1 (if vd then z1 else z0),
    Gt.xor posTag z1,
    Gt.and (kEnd + 4) (kEnd + 3),
    Gt.and posTag (kEnd + 2),
    Gt.xor (kEnd + 5) (kEnd + 6) ]

/-- **Parameterized flat straight-line circuit** for the dense state oracle, reading raw wires
at offsets `(posMask, posTag, posLab, posOff)` inside `0 .. nIn - 1`. -/
def denseCircCore (nIn posMask posTag posLab posOff : ℕ) (vd : Bool)
    (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : List SLC.Gt :=
  let z0 := nIn
  let z1 := nIn + 1
  [Gt.const 0, Gt.const 1, Gt.const 0, Gt.const 0, Gt.const 0] ++
  denseLoopGates D e posMask posLab posOff z0 z1 rows (nIn + 2) (nIn + 3) (nIn + 4) (nIn + 5) ++
  denseEpilogueGates D e nIn posTag vd rows.length

theorem denseCircCore_length (nIn posMask posTag posLab posOff : ℕ) (vd : Bool)
    (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :
    (denseCircCore D e nIn posMask posTag posLab posOff vd rows).length =
      5 + rows.length * denseStepLen D e + 8 := by
  simp only [denseCircCore, denseEpilogueGates, List.length_append, List.length_cons,
    List.length_nil, denseLoopGates_length]

/-- Exact integer record index `k + B * (d + (Q + 1) * lo)` for label `x`. -/
def recIdxOf (lo d k : ℕ) : ℕ := k + Bn e * (d + (Qn D e + 1) * lo)

/-- Row data `(x, lo, hi, recIdx, flagH d, flagRes d)` for a supplied vector `y : Fin D → QC`. -/
def denseRows [NeZero D] (y : Fin D → QC) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.finRange D).map fun x =>
    let lx := lo D e y x
    let dx := (recs D e y).len x
    let kx := (recs D e y).ph x
    (x.val, lx, lx + dx, recIdxOf D e lx dx kx, flagH dx, flagRes (bF e) dx)

theorem denseRows_length [NeZero D] (y : Fin D → QC) : (denseRows D e y).length = D := by
  simp [denseRows]

/-- **The flat raw-wire Boolean circuit for `Elem.cor42_elementary_linear`**. -/
def denseCircL [NeZero D] (y : Fin D → QC) : List SLC.Gt :=
  denseCircCore D e (nRawL D e) posMaskL (posTagL D e) (posLabL D e) (posOffL D e)
    (valid D e y) (denseRows D e y)

theorem denseCircL_length [NeZero D] (y : Fin D → QC) :
    (denseCircL D e y).length = denseCircLen D e := by
  simp [denseCircL, denseCircCore_length, denseRows_length, denseCircLen]

/-! ### 4. Well-formedness and semantic correctness of `denseCircCore` -/

theorem wf_eq_base {k k' : ℕ} {gs : List SLC.Gt} (hk : k = k') (h : SLC.WF k gs) :
    SLC.WF k' gs := hk ▸ h

theorem denseRowGates_wf (posMask posLab posOff z0 z1 x lo hi rIdx h m acc1 acc2 hit k : ℕ)
    (hz0 : z0 < k) (hz1 : z1 < k) (hm : posMask + KD D e ≤ k) (hl : posLab + K₁ D ≤ k)
    (ho : posOff + q D e ≤ k) (ha1 : acc1 < k) (ha2 : acc2 < k) (hh : hit < k) :
    SLC.WF k (denseRowGates D e posMask posLab posOff z0 z1 x lo hi rIdx h m acc1 acc2 hit k) := by
  have hKD : KD D e = K₁ D + (K₂ D e + (Kh D e + bF e)) := rfl
  unfold denseRowGates
  repeat' apply wf_append
  · exact ltGt_wf z0 z1 posOff (q D e) lo k hz0 hz1 ho
  · intro j hj; have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simp [ltGt_length, Gt.Reads]; omega
  · simp only [List.length_append, List.length_cons, List.length_nil, ltGt_length]
    exact wf_eq_base (by omega)
      (ltGt_wf z0 z1 posOff (q D e) hi _ (by omega) (by omega) (by omega))
  · intro j hj; have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simp [List.length_append, ltGt_length, Gt.Reads]; omega
  · simp only [List.length_append, List.length_cons, List.length_nil, ltGt_length]
    exact wf_eq_base (by omega)
      (parGt_wf z0 z1 posMask (K₁ D) x _ (by omega) (by omega) (by omega))
  · simp only [List.length_append, List.length_cons, List.length_nil, ltGt_length, parGt_length]
    exact wf_eq_base (by omega)
      (parGt_wf z0 z1 (posMask + K₁ D) (K₂ D e) rIdx _ (by omega) (by omega) (by omega))
  · simp only [List.length_append, List.length_cons, List.length_nil, ltGt_length, parGt_length]
    exact wf_eq_base (by omega)
      (parGt_wf z0 z1 (posMask + K₁ D + K₂ D e) (Kh D e) h _ (by omega) (by omega) (by omega))
  · simp only [List.length_append, List.length_cons, List.length_nil, ltGt_length, parGt_length]
    exact wf_eq_base (by omega)
      (parGt_wf z0 z1 (posMask + K₁ D + K₂ D e + Kh D e) (bF e) m _
        (by omega) (by omega) (by omega))
  · intro j hj
    simp only [List.length_append, List.length_cons, List.length_nil, ltGt_length, parGt_length] at hj ⊢
    rcases j with _ | _ | _ | _ | _ | j
    · simp [Gt.Reads]; omega
    · simp [Gt.Reads]; omega
    · simp [Gt.Reads]; omega
    · simp [Gt.Reads]; omega
    · simp [Gt.Reads]; omega
    · omega
  · simp only [List.length_append, List.length_cons, List.length_nil, ltGt_length, parGt_length]
    exact wf_eq_base (by omega)
      (eqGt_wf z0 z1 posLab (K₁ D) x _ (by omega) (by omega) (by omega))
  · intro j hj
    simp only [List.length_append, List.length_cons, List.length_nil, ltGt_length, parGt_length,
      eqGt_length] at hj ⊢
    rcases j with _ | _ | _ | j
    · simp [Gt.Reads]; omega
    · simp [Gt.Reads]; omega
    · simp [Gt.Reads]; omega
    · omega

theorem denseLoopGates_wf (posMask posLab posOff z0 z1 : ℕ)
    (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (acc1 acc2 hit k : ℕ)
    (hz0 : z0 < k) (hz1 : z1 < k) (hm : posMask + KD D e ≤ k) (hl : posLab + K₁ D ≤ k)
    (ho : posOff + q D e ≤ k) (ha1 : acc1 < k) (ha2 : acc2 < k) (hh : hit < k) :
    SLC.WF k (denseLoopGates D e posMask posLab posOff z0 z1 rows acc1 acc2 hit k) := by
  induction rows generalizing acc1 acc2 hit k with
  | nil => intro j hj; simp [denseLoopGates] at hj
  | cons r rs ih =>
    rcases r with ⟨x, lo, hi, rIdx, h, m⟩
    unfold denseLoopGates
    refine wf_append
      (denseRowGates_wf D e posMask posLab posOff z0 z1 x lo hi rIdx h m acc1 acc2 hit k
        hz0 hz1 hm hl ho ha1 ha2 hh) ?_
    rw [denseRowGates_length]
    exact ih _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by unfold newAcc1Off pRecOff denseStepLen; omega)
      (by unfold newAcc2Off pRecOff denseStepLen; omega)
      (by unfold newHitOff pRecOff denseStepLen; omega)

theorem denseCircCore_wf (nIn posMask posTag posLab posOff : ℕ) (vd : Bool)
    (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hm : posMask + KD D e ≤ nIn) (ht : posTag < nIn) (hl : posLab + K₁ D ≤ nIn)
    (ho : posOff + q D e ≤ nIn) :
    SLC.WF nIn (denseCircCore D e nIn posMask posTag posLab posOff vd rows) := by
  unfold denseCircCore
  refine wf_append (wf_append ?_ ?_) ?_
  · intro j hj
    rcases j with _ | _ | _ | _ | _ | j
    · simp [Gt.Reads]
    · simp [Gt.Reads]
    · simp [Gt.Reads]
    · simp [Gt.Reads]
    · simp [Gt.Reads]
    · simp at hj; omega
  · simp only [List.length_cons, List.length_nil]
    exact denseLoopGates_wf D e posMask posLab posOff nIn (nIn + 1) rows
      (nIn + 2) (nIn + 3) (nIn + 4) (nIn + 5)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · simp only [List.length_append, List.length_cons, List.length_nil, denseLoopGates_length]
    intro j hj
    unfold denseEpilogueGates at hj ⊢
    have hA1 : finalAcc1 D e nIn rows.length < nIn + 5 + rows.length * denseStepLen D e := by
      unfold finalAcc1 newAcc1Off pRecOff denseStepLen
      rcases rows.length with _ | m
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_mul]; omega
    have hA2 : finalAcc2 D e nIn rows.length < nIn + 5 + rows.length * denseStepLen D e := by
      unfold finalAcc2 newAcc2Off pRecOff denseStepLen
      rcases rows.length with _ | m
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_mul]; omega
    have hHt : finalHit D e nIn rows.length < nIn + 5 + rows.length * denseStepLen D e := by
      unfold finalHit newHitOff pRecOff denseStepLen
      rcases rows.length with _ | m
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_mul]; omega
    have hP0 : (if rows.length = 0 then nIn else nIn + 5 + pRecOff D e) <
        nIn + 5 + rows.length * denseStepLen D e := by
      unfold pRecOff denseStepLen
      rcases rows.length with _ | m
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_mul]; omega
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
    · simp only [List.getElem_cons_zero, add_zero, Gt.Reads]; omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, Gt.Reads]; omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, Gt.Reads]; omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, Gt.Reads]
      split_ifs <;> omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, Gt.Reads]; omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, Gt.Reads]; omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, Gt.Reads]; omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, Gt.Reads]; omega
    · simp at hj; omega

theorem denseCircL_wf [NeZero D] (y : Fin D → QC) :
    SLC.WF (nRawL D e) (denseCircL D e y) :=
  denseCircCore_wf D e (nRawL D e) posMaskL (posTagL D e) (posLabL D e) (posOffL D e)
    (valid D e y) (denseRows D e y)
    (by unfold posMaskL nRawL; omega)
    (by unfold posTagL nRawL; omega)
    (by unfold posLabL nRawL; omega)
    (by unfold posOffL nRawL; omega)

/-- Record+gate-field parity of a row `(rIdx, h, m)` against mask wires at `posMask`. -/
def rowPRec (w : ℕ → ZMod 2) (posMask rIdx h m : ℕ) : ZMod 2 :=
  parVal w (posMask + K₁ D) (K₂ D e) rIdx +
  parVal w (posMask + K₁ D + K₂ D e) (Kh D e) h +
  parVal w (posMask + K₁ D + K₂ D e + Kh D e) (bF e) m

theorem rowPRec_congr {w w' : ℕ → ZMod 2} {posMask rIdx h m : ℕ}
    (hw : ∀ j < KD D e, w (posMask + j) = w' (posMask + j)) :
    rowPRec D e w posMask rIdx h m = rowPRec D e w' posMask rIdx h m := by
  have hKD : KD D e = K₁ D + (K₂ D e + (Kh D e + bF e)) := rfl
  unfold rowPRec
  congr 1
  · congr 1
    · exact parVal_congr fun j hj => by
        have := hw (K₁ D + j) (by omega)
        simpa [Nat.add_assoc] using this
    · exact parVal_congr fun j hj => by
        have := hw (K₁ D + K₂ D e + j) (by omega)
        simpa [Nat.add_assoc] using this
  · exact parVal_congr fun j hj => by
      have := hw (K₁ D + K₂ D e + Kh D e + j) (by omega)
      simpa [Nat.add_assoc] using this

/-- Helper: step across an appended block without unfolding the block definitions. -/
theorem run_append_step {w w1 : ℕ → ZMod 2} {k k' : ℕ} {gs hs : List SLC.Gt}
    (hw : SLC.run w k gs = w1) (hk : k + gs.length = k') :
    SLC.run w k (gs ++ hs) = SLC.run w1 k' hs := by
  rw [SLC.run_append, hw, hk]

/-- Semantic evaluation of one row `denseRowGates`: returns the updated `(acc1, acc2, hit)` and
the computed `pRec` wire. -/
theorem denseRowGates_eval (w : ℕ → ZMod 2) (posMask posLab posOff z0 z1 : ℕ)
    (x lo hi rIdx h m acc1 acc2 hit k : ℕ)
    (hz0 : z0 < k) (hz1 : z1 < k) (hw0 : w z0 = 0) (hw1 : w z1 = 1)
    (hm : posMask + KD D e ≤ k) (hl : posLab + K₁ D ≤ k) (ho : posOff + q D e ≤ k)
    (ha1 : acc1 < k) (ha2 : acc2 < k) (hh : hit < k)
    (hlo : lo ≤ 2 ^ q D e) (hhi : hi ≤ 2 ^ q D e) :
    let w' := SLC.run w k
      (denseRowGates D e posMask posLab posOff z0 z1 x lo hi rIdx h m acc1 acc2 hit k)
    let pRec := rowPRec D e w posMask rIdx h m
    let pLab := parVal w posMask (K₁ D) x
    let off := wireNum w posOff (q D e)
    let lb := wireNum w posLab (K₁ D)
    w' (k + pRecOff D e) = pRec ∧
    w' (k + newAcc1Off D e) = w acc1 + (if lo ≤ off ∧ off < hi then 1 else 0) * (pLab + pRec) ∧
    w' (k + newHitOff D e) = w hit + (if lb = x % 2 ^ K₁ D then 1 else 0) ∧
    w' (k + newAcc2Off D e) = w acc2 + (if lb = x % 2 ^ K₁ D then 1 else 0) * pRec := by
  have hKD : KD D e = K₁ D + (K₂ D e + (Kh D e + bF e)) := rfl
  dsimp only [denseRowGates]
  set g1 := ltGt z0 z1 posOff (q D e) lo k
  set k1 := k + 4 * q D e + 2
  set g2 := [Gt.xor (k + 4 * q D e + 1) z1]
  set k2 := k1 + 1
  set g3 := ltGt z0 z1 posOff (q D e) hi k2
  set k3 := k2 + 4 * q D e + 2
  set g4 := [Gt.and k1 (k2 + 4 * q D e + 1)]
  set k4 := k3 + 1
  set g5 := parGt z0 z1 posMask (K₁ D) x k4
  set k5 := k4 + 2 * K₁ D + 1
  set g6 := parGt z0 z1 (posMask + K₁ D) (K₂ D e) rIdx k5
  set k6 := k5 + 2 * K₂ D e + 1
  set g7 := parGt z0 z1 (posMask + K₁ D + K₂ D e) (Kh D e) h k6
  set k7 := k6 + 2 * Kh D e + 1
  set g8 := parGt z0 z1 (posMask + K₁ D + K₂ D e + Kh D e) (bF e) m k7
  set k8 := k7 + 2 * bF e + 1
  set g9 := [Gt.xor (k5 + 2 * K₂ D e) (k6 + 2 * Kh D e),
             Gt.xor k8 (k7 + 2 * bF e),
             Gt.xor (k4 + 2 * K₁ D) (k8 + 1),
             Gt.and k3 (k8 + 2),
             Gt.xor acc1 (k8 + 3)]
  set k9 := k8 + 5
  set g10 := eqGt z0 z1 posLab (K₁ D) x k9
  set k10 := k9 + 2 * K₁ D + 1
  set g11 := [Gt.xor hit (k9 + 2 * K₁ D),
              Gt.and (k9 + 2 * K₁ D) (k8 + 1),
              Gt.xor acc2 (k10 + 1)]
  have l1 : g1.length = 4 * q D e + 2 := ltGt_length ..
  have l2 : g2.length = 1 := rfl
  have l3 : g3.length = 4 * q D e + 2 := ltGt_length ..
  have l4 : g4.length = 1 := rfl
  have l5 : g5.length = 2 * K₁ D + 1 := parGt_length ..
  have l6 : g6.length = 2 * K₂ D e + 1 := parGt_length ..
  have l7 : g7.length = 2 * Kh D e + 1 := parGt_length ..
  have l8 : g8.length = 2 * bF e + 1 := parGt_length ..
  have l9 : g9.length = 5 := rfl
  have l10 : g10.length = 2 * K₁ D + 1 := eqGt_length ..
  set w1 := SLC.run w k g1
  set w2 := SLC.run w1 k1 g2
  set w3 := SLC.run w2 k2 g3
  set w4 := SLC.run w3 k3 g4
  set w5 := SLC.run w4 k4 g5
  set w6 := SLC.run w5 k5 g6
  set w7 := SLC.run w6 k6 g7
  set w8 := SLC.run w7 k7 g8
  set w9 := SLC.run w8 k8 g9
  set w10 := SLC.run w9 k9 g10
  set w11 := SLC.run w10 k10 g11
  -- Chain `run_append` step-by-step (O(1) kernel work, zero `whnf` blowup)
  have h12 : SLC.run w k (g1 ++ g2) = w2 := run_append_step rfl (by rw [l1]; omega)
  have h13 : SLC.run w k (g1 ++ g2 ++ g3) = w3 :=
    run_append_step h12 (by rw [List.length_append, l1, l2]; omega)
  have h14 : SLC.run w k (g1 ++ g2 ++ g3 ++ g4) = w4 :=
    run_append_step h13 (by simp only [List.length_append, l1, l2, l3]; omega)
  have h15 : SLC.run w k (g1 ++ g2 ++ g3 ++ g4 ++ g5) = w5 :=
    run_append_step h14 (by simp only [List.length_append, l1, l2, l3, l4]; omega)
  have h16 : SLC.run w k (g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6) = w6 :=
    run_append_step h15 (by simp only [List.length_append, l1, l2, l3, l4, l5]; omega)
  have h17 : SLC.run w k (g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7) = w7 :=
    run_append_step h16 (by simp only [List.length_append, l1, l2, l3, l4, l5, l6]; omega)
  have h18 : SLC.run w k (g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8) = w8 :=
    run_append_step h17 (by simp only [List.length_append, l1, l2, l3, l4, l5, l6, l7]; omega)
  have h19 : SLC.run w k (g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9) = w9 :=
    run_append_step h18 (by simp only [List.length_append, l1, l2, l3, l4, l5, l6, l7, l8]; omega)
  have h110 : SLC.run w k (g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10) = w10 :=
    run_append_step h19 (by simp only [List.length_append, l1, l2, l3, l4, l5, l6, l7, l8, l9]; omega)
  have hrun : SLC.run w k
      (g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11) = w11 :=
    run_append_step h110 (by simp only [List.length_append, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10]; omega)
  -- Preserve wires < k
  have hlt1 : ∀ i < k, w1 i = w i := fun i hi' => SLC.run_lt _ _ _ hi'
  have hlt2 : ∀ i < k, w2 i = w i := fun i hi' => (SLC.run_lt _ _ _ (by omega)).trans (hlt1 i hi')
  have hlt3 : ∀ i < k, w3 i = w i := fun i hi' => (SLC.run_lt _ _ _ (by omega)).trans (hlt2 i hi')
  have hlt4 : ∀ i < k, w4 i = w i := fun i hi' => (SLC.run_lt _ _ _ (by omega)).trans (hlt3 i hi')
  have hlt5 : ∀ i < k, w5 i = w i := fun i hi' => (SLC.run_lt _ _ _ (by omega)).trans (hlt4 i hi')
  have hlt6 : ∀ i < k, w6 i = w i := fun i hi' => (SLC.run_lt _ _ _ (by omega)).trans (hlt5 i hi')
  have hlt7 : ∀ i < k, w7 i = w i := fun i hi' => (SLC.run_lt _ _ _ (by omega)).trans (hlt6 i hi')
  have hlt8 : ∀ i < k, w8 i = w i := fun i hi' => (SLC.run_lt _ _ _ (by omega)).trans (hlt7 i hi')
  have hlt9 : ∀ i < k, w9 i = w i := fun i hi' => (SLC.run_lt _ _ _ (by omega)).trans (hlt8 i hi')
  have hlt10 : ∀ i < k, w10 i = w i := fun i hi' => (SLC.run_lt _ _ _ (by omega)).trans (hlt9 i hi')
  -- Evaluate each stage
  have v1 : w1 (k + 4 * q D e + 1) = if wireNum w posOff (q D e) < lo then 1 else 0 :=
    ltGt_eval w z0 z1 posOff (q D e) lo k hz0 hz1 hw0 hw1 ho hlo
  have v2 : w2 k1 = if lo ≤ wireNum w posOff (q D e) then 1 else 0 := by
    simp only [w2, g2, SLC.run_cons_self, Gt.val, v1, hlt1 z1 hz1, hw1]
    split_ifs <;> first | omega | decide
  have v3 : w3 (k2 + 4 * q D e + 1) = if wireNum w posOff (q D e) < hi then 1 else 0 := by
    have h' := ltGt_eval w2 z0 z1 posOff (q D e) hi k2 (by omega) (by omega)
      (by rw [hlt2 z0 hz0, hw0]) (by rw [hlt2 z1 hz1, hw1]) (by omega) hhi
    rw [wireNum_congr fun j hj => hlt2 (posOff + j) (by omega)] at h'
    exact h'
  have v4 : w4 k3 = if lo ≤ wireNum w posOff (q D e) ∧ wireNum w posOff (q D e) < hi then 1 else 0 := by
    have h2' : w3 k1 = w2 k1 := SLC.run_lt _ _ _ (by omega)
    simp only [w4, g4, SLC.run_cons_self, Gt.val, h2', v2, v3]
    split_ifs <;> first | omega | decide
  have v5 : w5 (k4 + 2 * K₁ D) = parVal w posMask (K₁ D) x := by
    have h' := parGt_eval w4 z0 z1 posMask (K₁ D) x k4 (by omega) (by omega)
      (by rw [hlt4 z0 hz0, hw0]) (by rw [hlt4 z1 hz1, hw1]) (by omega)
    exact h'.trans (parVal_congr fun j hj => hlt4 (posMask + j) (by omega))
  have v6 : w6 (k5 + 2 * K₂ D e) = parVal w (posMask + K₁ D) (K₂ D e) rIdx := by
    have h' := parGt_eval w5 z0 z1 (posMask + K₁ D) (K₂ D e) rIdx k5 (by omega) (by omega)
      (by rw [hlt5 z0 hz0, hw0]) (by rw [hlt5 z1 hz1, hw1]) (by omega)
    exact h'.trans (parVal_congr fun j hj => hlt5 (posMask + K₁ D + j) (by omega))
  have v7 : w7 (k6 + 2 * Kh D e) = parVal w (posMask + K₁ D + K₂ D e) (Kh D e) h := by
    have h' := parGt_eval w6 z0 z1 (posMask + K₁ D + K₂ D e) (Kh D e) h k6 (by omega) (by omega)
      (by rw [hlt6 z0 hz0, hw0]) (by rw [hlt6 z1 hz1, hw1]) (by omega)
    exact h'.trans (parVal_congr fun j hj => hlt6 (posMask + K₁ D + K₂ D e + j) (by omega))
  have v8 : w8 (k7 + 2 * bF e) = parVal w (posMask + K₁ D + K₂ D e + Kh D e) (bF e) m := by
    have h' := parGt_eval w7 z0 z1 (posMask + K₁ D + K₂ D e + Kh D e) (bF e) m k7
      (by omega) (by omega)
      (by rw [hlt7 z0 hz0, hw0]) (by rw [hlt7 z1 hz1, hw1]) (by omega)
    exact h'.trans (parVal_congr fun j hj => hlt7 (posMask + K₁ D + K₂ D e + Kh D e + j) (by omega))
  have w8_k3 : w8 k3 = w4 k3 :=
    (SLC.run_lt _ _ _ (by omega)).trans <|
      (SLC.run_lt _ _ _ (by omega)).trans <|
        (SLC.run_lt _ _ _ (by omega)).trans (SLC.run_lt _ _ _ (by omega))
  have w8_pLab : w8 (k4 + 2 * K₁ D) = w5 (k4 + 2 * K₁ D) :=
    (SLC.run_lt _ _ _ (by omega)).trans <|
      (SLC.run_lt _ _ _ (by omega)).trans (SLC.run_lt _ _ _ (by omega))
  have w8_pR : w8 (k5 + 2 * K₂ D e) = w6 (k5 + 2 * K₂ D e) :=
    (SLC.run_lt _ _ _ (by omega)).trans (SLC.run_lt _ _ _ (by omega))
  have w8_pH : w8 (k6 + 2 * Kh D e) = w7 (k6 + 2 * Kh D e) := SLC.run_lt _ _ _ (by omega)
  -- Evaluate g9 (5 gates) using `SLC.run_cons` step by step
  set u0 := Function.update w8 k8 (w8 (k5 + 2 * K₂ D e) + w8 (k6 + 2 * Kh D e))
  set u1 := Function.update u0 (k8 + 1) (u0 k8 + u0 (k7 + 2 * bF e))
  set u2 := Function.update u1 (k8 + 2) (u1 (k4 + 2 * K₁ D) + u1 (k8 + 1))
  set u3 := Function.update u2 (k8 + 3) (u2 k3 * u2 (k8 + 2))
  set u4 := Function.update u3 (k8 + 4) (u3 acc1 + u3 (k8 + 3))
  have hw9_eq : w9 = u4 := rfl
  have hu0_k8 : u0 k8 = parVal w (posMask + K₁ D) (K₂ D e) rIdx +
      parVal w (posMask + K₁ D + K₂ D e) (Kh D e) h := by
    rw [show u0 k8 = _ from Function.update_self _ _ _, w8_pR, w8_pH, v6, v7]
  have hu1_k81 : u1 (k8 + 1) = rowPRec D e w posMask rIdx h m := by
    rw [show u1 (k8 + 1) = _ from Function.update_self _ _ _, hu0_k8]
    rw [show u0 (k7 + 2 * bF e) = w8 (k7 + 2 * bF e) from Function.update_of_ne (by omega) _ _, v8]
    rfl
  have hu2_k82 : u2 (k8 + 2) = parVal w posMask (K₁ D) x + rowPRec D e w posMask rIdx h m := by
    rw [show u2 (k8 + 2) = _ from Function.update_self _ _ _, hu1_k81]
    rw [show u1 (k4 + 2 * K₁ D) = u0 (k4 + 2 * K₁ D) from Function.update_of_ne (by omega) _ _,
        show u0 (k4 + 2 * K₁ D) = w8 (k4 + 2 * K₁ D) from Function.update_of_ne (by omega) _ _,
        w8_pLab, v5]
  have hu3_k83 : u3 (k8 + 3) =
      (if lo ≤ wireNum w posOff (q D e) ∧ wireNum w posOff (q D e) < hi then 1 else 0) *
      (parVal w posMask (K₁ D) x + rowPRec D e w posMask rIdx h m) := by
    rw [show u3 (k8 + 3) = _ from Function.update_self _ _ _, hu2_k82]
    rw [show u2 k3 = u1 k3 from Function.update_of_ne (by omega) _ _,
        show u1 k3 = u0 k3 from Function.update_of_ne (by omega) _ _,
        show u0 k3 = w8 k3 from Function.update_of_ne (by omega) _ _, w8_k3, v4]
  have v9_1 : w9 (k8 + 1) = rowPRec D e w posMask rIdx h m := by
    rw [hw9_eq,
        show u4 (k8 + 1) = u3 (k8 + 1) from Function.update_of_ne (by omega) _ _,
        show u3 (k8 + 1) = u2 (k8 + 1) from Function.update_of_ne (by omega) _ _,
        show u2 (k8 + 1) = u1 (k8 + 1) from Function.update_of_ne (by omega) _ _, hu1_k81]
  have v9_4 : w9 (k8 + 4) = w acc1 +
      (if lo ≤ wireNum w posOff (q D e) ∧ wireNum w posOff (q D e) < hi then 1 else 0) *
      (parVal w posMask (K₁ D) x + rowPRec D e w posMask rIdx h m) := by
    rw [hw9_eq, show u4 (k8 + 4) = u3 acc1 + u3 (k8 + 3) from Function.update_self _ _ _, hu3_k83]
    rw [show u3 acc1 = u2 acc1 from Function.update_of_ne (by omega) _ _,
        show u2 acc1 = u1 acc1 from Function.update_of_ne (by omega) _ _,
        show u1 acc1 = u0 acc1 from Function.update_of_ne (by omega) _ _,
        show u0 acc1 = w8 acc1 from Function.update_of_ne (by omega) _ _, hlt8 acc1 ha1]
  -- Evaluate g10 (eqL)
  have v10 : w10 (k9 + 2 * K₁ D) = if wireNum w posLab (K₁ D) = x % 2 ^ K₁ D then 1 else 0 := by
    have h' := eqGt_eval w9 z0 z1 posLab (K₁ D) x k9 (by omega) (by omega)
      (by rw [hlt9 z0 hz0, hw0]) (by rw [hlt9 z1 hz1, hw1]) (by omega)
    rw [wireNum_congr fun j hj => hlt9 (posLab + j) (by omega)] at h'
    exact h'
  -- Evaluate g11 (3 gates)
  have w10_pRec : w10 (k8 + 1) = rowPRec D e w posMask rIdx h m := by
    dsimp only [w10]; rw [SLC.run_lt _ _ _ (by omega), v9_1]
  have w10_acc1 : w10 (k8 + 4) = w9 (k8 + 4) := by
    dsimp only [w10]; exact SLC.run_lt _ _ _ (by omega)
  set t0 := Function.update w10 k10 (w10 hit + w10 (k9 + 2 * K₁ D))
  set t1 := Function.update t0 (k10 + 1) (t0 (k9 + 2 * K₁ D) * t0 (k8 + 1))
  set t2 := Function.update t1 (k10 + 2) (t1 acc2 + t1 (k10 + 1))
  have hw11_eq : w11 = t2 := rfl
  have ePRec : k + pRecOff D e = k8 + 1 := by unfold pRecOff; omega
  have eAcc1 : k + newAcc1Off D e = k8 + 4 := by unfold newAcc1Off pRecOff; omega
  have eHit : k + newHitOff D e = k10 := by unfold newHitOff pRecOff; omega
  have eAcc2 : k + newAcc2Off D e = k10 + 2 := by unfold newAcc2Off pRecOff; omega
  rw [hrun]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ePRec, show w11 (k8 + 1) = w10 (k8 + 1) from SLC.run_lt _ _ _ (by omega), w10_pRec]
  · rw [eAcc1, show w11 (k8 + 4) = w10 (k8 + 4) from SLC.run_lt _ _ _ (by omega), w10_acc1, v9_4]
  · rw [eHit, hw11_eq,
        show t2 k10 = t1 k10 from Function.update_of_ne (by omega) _ _,
        show t1 k10 = t0 k10 from Function.update_of_ne (by omega) _ _,
        show t0 k10 = w10 hit + w10 (k9 + 2 * K₁ D) from Function.update_self _ _ _,
        hlt10 hit hh, v10]
  · rw [eAcc2, hw11_eq,
        show t2 (k10 + 2) = t1 acc2 + t1 (k10 + 1) from Function.update_self _ _ _,
        show t1 acc2 = t0 acc2 from Function.update_of_ne (by omega) _ _,
        show t0 acc2 = w10 acc2 from Function.update_of_ne (by omega) _ _,
        hlt10 acc2 ha2,
        show t1 (k10 + 1) = t0 (k9 + 2 * K₁ D) * t0 (k8 + 1) from Function.update_self _ _ _,
        show t0 (k9 + 2 * K₁ D) = w10 (k9 + 2 * K₁ D) from Function.update_of_ne (by omega) _ _,
        show t0 (k8 + 1) = w10 (k8 + 1) from Function.update_of_ne (by omega) _ _,
        v10, w10_pRec]

/-- Loop induction for `denseLoopGates`: computes the exact XOR sums across all rows. -/
theorem denseLoopGates_eval (w : ℕ → ZMod 2) (posMask posLab posOff z0 z1 : ℕ)
    (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (acc1 acc2 hit k : ℕ)
    (hz0 : z0 < k) (hz1 : z1 < k) (hw0 : w z0 = 0) (hw1 : w z1 = 1)
    (hm : posMask + KD D e ≤ k) (hl : posLab + K₁ D ≤ k) (ho : posOff + q D e ≤ k)
    (ha1 : acc1 < k) (ha2 : acc2 < k) (hh : hit < k)
    (hbounds : ∀ r ∈ rows, r.2.1 ≤ 2 ^ q D e ∧ r.2.2.1 ≤ 2 ^ q D e) :
    let w' := SLC.run w k (denseLoopGates D e posMask posLab posOff z0 z1 rows acc1 acc2 hit k)
    let off := wireNum w posOff (q D e)
    let lb := wireNum w posLab (K₁ D)
    let wA1 := if rows.length = 0 then acc1
      else k + (rows.length - 1) * denseStepLen D e + newAcc1Off D e
    let wA2 := if rows.length = 0 then acc2
      else k + (rows.length - 1) * denseStepLen D e + newAcc2Off D e
    let wHt := if rows.length = 0 then hit
      else k + (rows.length - 1) * denseStepLen D e + newHitOff D e
    w' wA1 = w acc1 + (rows.map fun r =>
        (if r.2.1 ≤ off ∧ off < r.2.2.1 then (1 : ZMod 2) else 0) *
          (parVal w posMask (K₁ D) r.1 + rowPRec D e w posMask r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2)).sum ∧
    w' wHt = w hit + (rows.map fun r => if lb = r.1 % 2 ^ K₁ D then (1 : ZMod 2) else 0).sum ∧
    w' wA2 = w acc2 + (rows.map fun r =>
        (if lb = r.1 % 2 ^ K₁ D then (1 : ZMod 2) else 0) *
          rowPRec D e w posMask r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2).sum ∧
    (∀ r rs, rows = r :: rs → w' (k + pRecOff D e) =
        rowPRec D e w posMask r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2) := by
  induction rows generalizing w acc1 acc2 hit k with
  | nil => simp [denseLoopGates, SLC.run]
  | cons r rs ih =>
    rcases r with ⟨x, lo, hi, rIdx, h, m⟩
    have hbr := hbounds _ List.mem_cons_self
    have hstep := denseRowGates_eval D e w posMask posLab posOff z0 z1 x lo hi rIdx h m
      acc1 acc2 hit k hz0 hz1 hw0 hw1 hm hl ho ha1 ha2 hh hbr.1 hbr.2
    set w1 := SLC.run w k (denseRowGates D e posMask posLab posOff z0 z1 x lo hi rIdx h m
      acc1 acc2 hit k)
    have hlt1 : ∀ i < k, w1 i = w i := fun i hi' => SLC.run_lt _ _ _ hi'
    have hk' : k + (denseRowGates D e posMask posLab posOff z0 z1 x lo hi rIdx h m
        acc1 acc2 hit k).length = k + denseStepLen D e := by rw [denseRowGates_length]
    have hKD : KD D e = K₁ D + (K₂ D e + (Kh D e + bF e)) := rfl
    have hrec1 : ∀ rIdx' h' m', rowPRec D e w1 posMask rIdx' h' m' =
        rowPRec D e w posMask rIdx' h' m' := fun rIdx' h' m' =>
      rowPRec_congr D e fun j hj => hlt1 (posMask + j) (by omega)
    have hih := ih w1 (k + newAcc1Off D e) (k + newAcc2Off D e) (k + newHitOff D e)
      (k + denseStepLen D e) (by omega) (by omega)
      (by rw [hlt1 z0 hz0, hw0]) (by rw [hlt1 z1 hz1, hw1])
      (by omega) (by omega) (by omega)
      (by unfold newAcc1Off pRecOff denseStepLen; omega)
      (by unfold newAcc2Off pRecOff denseStepLen; omega)
      (by unfold newHitOff pRecOff denseStepLen; omega)
      (fun r' hr' => hbounds r' (List.mem_cons_of_mem _ hr'))
    have hoff1 : wireNum w1 posOff (q D e) = wireNum w posOff (q D e) :=
      wireNum_congr fun j hj => hlt1 (posOff + j) (by omega)
    have hlb1 : wireNum w1 posLab (K₁ D) = wireNum w posLab (K₁ D) :=
      wireNum_congr fun j hj => hlt1 (posLab + j) (by omega)
    simp only [denseLoopGates, SLC.run_append, hk', List.length_cons, Nat.succ_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel, List.map_cons, List.sum_cons]
    have hidx1 : (if rs.length = 0 then k + newAcc1Off D e
        else k + denseStepLen D e + (rs.length - 1) * denseStepLen D e + newAcc1Off D e) =
        k + rs.length * denseStepLen D e + newAcc1Off D e := by
      cases rs with
      | nil => simp
      | cons _ ts => simp [List.length_cons, Nat.succ_mul]; omega
    have hidx2 : (if rs.length = 0 then k + newAcc2Off D e
        else k + denseStepLen D e + (rs.length - 1) * denseStepLen D e + newAcc2Off D e) =
        k + rs.length * denseStepLen D e + newAcc2Off D e := by
      cases rs with
      | nil => simp
      | cons _ ts => simp [List.length_cons, Nat.succ_mul]; omega
    have hidxH : (if rs.length = 0 then k + newHitOff D e
        else k + denseStepLen D e + (rs.length - 1) * denseStepLen D e + newHitOff D e) =
        k + rs.length * denseStepLen D e + newHitOff D e := by
      cases rs with
      | nil => simp
      | cons _ ts => simp [List.length_cons, Nat.succ_mul]; omega
    obtain ⟨ih1, ihH, ih2, _⟩ := hih
    rw [hidx1, hoff1] at ih1
    rw [hidxH, hlb1] at ihH
    rw [hidx2, hlb1] at ih2
    have hmap1 : (rs.map fun r' =>
        (if r'.2.1 ≤ wireNum w posOff (q D e) ∧ wireNum w posOff (q D e) < r'.2.2.1 then (1 : ZMod 2) else 0) *
          (parVal w1 posMask (K₁ D) r'.1 + rowPRec D e w1 posMask r'.2.2.2.1 r'.2.2.2.2.1 r'.2.2.2.2.2)) =
        (rs.map fun r' =>
        (if r'.2.1 ≤ wireNum w posOff (q D e) ∧ wireNum w posOff (q D e) < r'.2.2.1 then (1 : ZMod 2) else 0) *
          (parVal w posMask (K₁ D) r'.1 + rowPRec D e w posMask r'.2.2.2.1 r'.2.2.2.2.1 r'.2.2.2.2.2)) := by
      refine List.map_congr_left fun r' _ => ?_
      rw [parVal_congr (fun j hj => hlt1 (posMask + j) (by omega)), hrec1]
    have hmap2 : (rs.map fun r' =>
        (if wireNum w posLab (K₁ D) = r'.1 % 2 ^ K₁ D then (1 : ZMod 2) else 0) *
          rowPRec D e w1 posMask r'.2.2.2.1 r'.2.2.2.2.1 r'.2.2.2.2.2) =
        (rs.map fun r' =>
        (if wireNum w posLab (K₁ D) = r'.1 % 2 ^ K₁ D then (1 : ZMod 2) else 0) *
          rowPRec D e w posMask r'.2.2.2.1 r'.2.2.2.2.1 r'.2.2.2.2.2) :=
      List.map_congr_left fun r' _ => by rw [hrec1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ih1, hstep.2.1, hmap1, add_assoc]
    · rw [ihH, hstep.2.2.1, add_assoc]
    · rw [ih2, hstep.2.2.2, hmap2, add_assoc]
    · intro r0 rs0 heq
      have hr0 : r0 = (x, lo, hi, rIdx, h, m) := (List.cons.inj heq).1.symm
      rw [hr0]
      rw [SLC.run_lt _ _ _ (by unfold pRecOff denseStepLen; omega)]
      exact hstep.1

/-- Semantic evaluation of `denseCircCore` on arbitrary raw wires `w`. -/
theorem denseCircCore_eval (w : ℕ → ZMod 2) (nIn posMask posTag posLab posOff : ℕ)
    (vd : Bool) (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (hrows : rows ≠ [])
    (hm : posMask + KD D e ≤ nIn) (ht : posTag < nIn) (hl : posLab + K₁ D ≤ nIn)
    (ho : posOff + q D e ≤ nIn)
    (hbounds : ∀ r ∈ rows, r.2.1 ≤ 2 ^ q D e ∧ r.2.2.1 ≤ 2 ^ q D e) :
    let off := wireNum w posOff (q D e)
    let lb := wireNum w posLab (K₁ D)
    let p1 := if vd then (rows.map fun r =>
        (if r.2.1 ≤ off ∧ off < r.2.2.1 then (1 : ZMod 2) else 0) *
          (parVal w posMask (K₁ D) r.1 + rowPRec D e w posMask r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2)).sum
      else 0
    let hitSum := (rows.map fun r => if lb = r.1 % 2 ^ K₁ D then (1 : ZMod 2) else 0).sum
    let r0 := rows.getD 0 default
    let p2 := (rows.map fun r =>
        (if lb = r.1 % 2 ^ K₁ D then (1 : ZMod 2) else 0) *
          rowPRec D e w posMask r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2).sum +
      (hitSum + 1) * rowPRec D e w posMask r0.2.2.2.1 r0.2.2.2.2.1 r0.2.2.2.2.2
    SLC.run w nIn (denseCircCore D e nIn posMask posTag posLab posOff vd rows)
        (nIn + 5 + rows.length * denseStepLen D e + 7) =
      if w posTag = 1 then p2 else p1 := by
  obtain ⟨r0, rs, rfl⟩ := List.exists_cons_of_ne_nil hrows
  set pro := ([Gt.const 0, Gt.const 1, Gt.const 0, Gt.const 0, Gt.const 0] : List SLC.Gt)
  set w0 := SLC.run w nIn pro
  have hw0_lt : ∀ i < nIn, w0 i = w i := fun i hi => SLC.run_lt _ _ _ hi
  have hz0 : w0 nIn = 0 := SLC.run_cons_self w nIn (Gt.const 0) _
  have hz1 : w0 (nIn + 1) = 1 := SLC.run_cons_self _ (nIn + 1) (Gt.const 1) _
  have ha1 : w0 (nIn + 2) = 0 := SLC.run_cons_self _ (nIn + 2) (Gt.const 0) _
  have ha2 : w0 (nIn + 3) = 0 := SLC.run_cons_self _ (nIn + 3) (Gt.const 0) _
  have hht : w0 (nIn + 4) = 0 := SLC.run_cons_self _ (nIn + 4) (Gt.const 0) _
  have hloop := denseLoopGates_eval D e w0 posMask posLab posOff nIn (nIn + 1)
    (r0 :: rs) (nIn + 2) (nIn + 3) (nIn + 4) (nIn + 5)
    (by omega) (by omega) hz0 hz1 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hbounds
  set gLoop := denseLoopGates D e posMask posLab posOff nIn (nIn + 1) (r0 :: rs)
    (nIn + 2) (nIn + 3) (nIn + 4) (nIn + 5)
  set w1 := SLC.run w0 (nIn + 5) gLoop
  have hKD : KD D e = K₁ D + (K₂ D e + (Kh D e + bF e)) := rfl
  have hrec0 : ∀ rIdx' h' m', rowPRec D e w0 posMask rIdx' h' m' =
      rowPRec D e w posMask rIdx' h' m' := fun rIdx' h' m' =>
    rowPRec_congr D e fun j hj => hw0_lt (posMask + j) (by omega)
  have hoff0 : wireNum w0 posOff (q D e) = wireNum w posOff (q D e) :=
    wireNum_congr fun j hj => hw0_lt (posOff + j) (by omega)
  have hlb0 : wireNum w0 posLab (K₁ D) = wireNum w posLab (K₁ D) :=
    wireNum_congr fun j hj => hw0_lt (posLab + j) (by omega)
  obtain ⟨hv1, hvH, hv2, hvP0⟩ := hloop
  have hm1 : ((r0 :: rs).map fun r =>
      (if r.2.1 ≤ wireNum w0 posOff (q D e) ∧ wireNum w0 posOff (q D e) < r.2.2.1 then (1 : ZMod 2) else 0) *
        (parVal w0 posMask (K₁ D) r.1 + rowPRec D e w0 posMask r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2)) =
      ((r0 :: rs).map fun r =>
      (if r.2.1 ≤ wireNum w posOff (q D e) ∧ wireNum w posOff (q D e) < r.2.2.1 then (1 : ZMod 2) else 0) *
        (parVal w posMask (K₁ D) r.1 + rowPRec D e w posMask r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2)) :=
    List.map_congr_left fun r _ => by
      rw [hoff0, parVal_congr (fun j hj => hw0_lt (posMask + j) (by omega)), hrec0]
  have hm2 : ((r0 :: rs).map fun r =>
      (if wireNum w0 posLab (K₁ D) = r.1 % 2 ^ K₁ D then (1 : ZMod 2) else 0) *
        rowPRec D e w0 posMask r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2) =
      ((r0 :: rs).map fun r =>
      (if wireNum w posLab (K₁ D) = r.1 % 2 ^ K₁ D then (1 : ZMod 2) else 0) *
        rowPRec D e w posMask r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2) :=
    List.map_congr_left fun r _ => by rw [hlb0, hrec0]
  have hw1_A1 : w1 (finalAcc1 D e nIn (r0 :: rs).length) =
      ((r0 :: rs).map fun r =>
        (if r.2.1 ≤ wireNum w posOff (q D e) ∧ wireNum w posOff (q D e) < r.2.2.1 then (1 : ZMod 2) else 0) *
          (parVal w posMask (K₁ D) r.1 + rowPRec D e w posMask r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2)).sum := by
    dsimp only [w1, gLoop, finalAcc1]
    simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hv1 ⊢
    exact hv1.trans (by rw [ha1, zero_add, hm1])
  have hw1_Ht : w1 (finalHit D e nIn (r0 :: rs).length) =
      ((r0 :: rs).map fun r => if wireNum w posLab (K₁ D) = r.1 % 2 ^ K₁ D then (1 : ZMod 2) else 0).sum := by
    dsimp only [w1, gLoop, finalHit]
    simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hvH ⊢
    exact hvH.trans (by rw [hht, zero_add, hlb0])
  have hw1_A2 : w1 (finalAcc2 D e nIn (r0 :: rs).length) =
      ((r0 :: rs).map fun r =>
        (if wireNum w posLab (K₁ D) = r.1 % 2 ^ K₁ D then (1 : ZMod 2) else 0) *
          rowPRec D e w posMask r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2).sum := by
    dsimp only [w1, gLoop, finalAcc2]
    simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hv2 ⊢
    exact hv2.trans (by rw [ha2, zero_add, hm2])
  have hw1_P0 : w1 (nIn + 5 + pRecOff D e) =
      rowPRec D e w posMask r0.2.2.2.1 r0.2.2.2.2.1 r0.2.2.2.2.2 := by
    dsimp only [w1, gLoop]
    exact (hvP0 r0 rs rfl).trans (hrec0 _ _ _)
  have hw1_z0 : w1 nIn = 0 := (SLC.run_lt _ _ _ (by omega)).trans hz0
  have hw1_z1 : w1 (nIn + 1) = 1 := (SLC.run_lt _ _ _ (by omega)).trans hz1
  have hw1_tag : w1 posTag = w posTag := (SLC.run_lt _ _ _ (by omega)).trans (hw0_lt posTag ht)
  set kE := nIn + 5 + (r0 :: rs).length * denseStepLen D e
  have hA1_lt : finalAcc1 D e nIn (r0 :: rs).length < kE := by
    dsimp only [kE]
    unfold finalAcc1 newAcc1Off pRecOff denseStepLen
    simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_mul]
    omega
  have hA2_lt : finalAcc2 D e nIn (r0 :: rs).length < kE := by
    dsimp only [kE]
    unfold finalAcc2 newAcc2Off pRecOff denseStepLen
    simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_mul]
    omega
  have hHt_lt : finalHit D e nIn (r0 :: rs).length < kE := by
    dsimp only [kE]
    unfold finalHit newHitOff pRecOff denseStepLen
    simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_mul]
    omega
  have hP0_lt : nIn + 5 + pRecOff D e < kE := by
    dsimp only [kE]
    unfold pRecOff denseStepLen
    simp only [List.length_cons, Nat.succ_mul]; omega
  -- Step across pro ++ gLoop ++ epilogue cleanly without whnf
  have hpro_loop : SLC.run w nIn (pro ++ gLoop) = w1 := run_append_step rfl rfl
  have hfull : SLC.run w nIn (denseCircCore D e nIn posMask posTag posLab posOff vd (r0 :: rs)) =
      SLC.run w1 kE (denseEpilogueGates D e nIn posTag vd (r0 :: rs).length) :=
    run_append_step hpro_loop (by
      rw [List.length_append, show pro.length = 5 from rfl,
          show gLoop.length = (r0 :: rs).length * denseStepLen D e from denseLoopGates_length ..]
      dsimp only [kE]; omega)
  rw [hfull]
  -- Evaluate the 8-gate epilogue step by step
  set e0 := Function.update w1 kE (w1 (finalHit D e nIn (r0 :: rs).length) + w1 (nIn + 1))
  set e1 := Function.update e0 (kE + 1) (e0 kE * e0 (nIn + 5 + pRecOff D e))
  set e2 := Function.update e1 (kE + 2) (e1 (finalAcc2 D e nIn (r0 :: rs).length) + e1 (kE + 1))
  set e3 := Function.update e2 (kE + 3) (e2 (finalAcc1 D e nIn (r0 :: rs).length) * e2 (if vd then nIn + 1 else nIn))
  set e4 := Function.update e3 (kE + 4) (e3 posTag + e3 (nIn + 1))
  set e5 := Function.update e4 (kE + 5) (e4 (kE + 4) * e4 (kE + 3))
  set e6 := Function.update e5 (kE + 6) (e5 posTag * e5 (kE + 2))
  set e7 := Function.update e6 (kE + 7) (e6 (kE + 5) + e6 (kE + 6))
  have he_eq : SLC.run w1 kE (denseEpilogueGates D e nIn posTag vd (r0 :: rs).length) = e7 := by
    simp only [denseEpilogueGates, List.length_cons, Nat.succ_ne_zero, ↓reduceIte,
      SLC.run_cons, SLC.run_nil, Gt.val]
    rfl
  rw [he_eq]
  have he0 : e0 kE = w1 (finalHit D e nIn (r0 :: rs).length) + 1 := by
    rw [show e0 kE = _ from Function.update_self _ _ _, hw1_z1]
  have he1 : e1 (kE + 1) = (w1 (finalHit D e nIn (r0 :: rs).length) + 1) * w1 (nIn + 5 + pRecOff D e) := by
    rw [show e1 (kE + 1) = _ from Function.update_self _ _ _, he0,
        show e0 (nIn + 5 + pRecOff D e) = w1 (nIn + 5 + pRecOff D e) from Function.update_of_ne (by omega) _ _]
  have he2 : e2 (kE + 2) = w1 (finalAcc2 D e nIn (r0 :: rs).length) +
      (w1 (finalHit D e nIn (r0 :: rs).length) + 1) * w1 (nIn + 5 + pRecOff D e) := by
    rw [show e2 (kE + 2) = _ from Function.update_self _ _ _, he1,
        show e1 (finalAcc2 D e nIn (r0 :: rs).length) = e0 _ from Function.update_of_ne (by omega) _ _,
        show e0 (finalAcc2 D e nIn (r0 :: rs).length) = w1 _ from Function.update_of_ne (by omega) _ _]
  have hvd_w1 : w1 (if vd then nIn + 1 else nIn) = if vd then 1 else 0 := by
    cases vd <;> simp [hw1_z0, hw1_z1]
  have hvd_lt : (if vd then nIn + 1 else nIn) < kE := by
    cases vd <;> simp [kE] <;> omega
  have he3 : e3 (kE + 3) = w1 (finalAcc1 D e nIn (r0 :: rs).length) * (if vd then 1 else 0) := by
    rw [show e3 (kE + 3) = _ from Function.update_self _ _ _,
        show e2 (finalAcc1 D e nIn (r0 :: rs).length) = e1 _ from Function.update_of_ne (by omega) _ _,
        show e1 (finalAcc1 D e nIn (r0 :: rs).length) = e0 _ from Function.update_of_ne (by omega) _ _,
        show e0 (finalAcc1 D e nIn (r0 :: rs).length) = w1 _ from Function.update_of_ne (by omega) _ _,
        show e2 (if vd then nIn + 1 else nIn) = e1 _ from Function.update_of_ne (by omega) _ _,
        show e1 (if vd then nIn + 1 else nIn) = e0 _ from Function.update_of_ne (by omega) _ _,
        show e0 (if vd then nIn + 1 else nIn) = w1 _ from Function.update_of_ne (by omega) _ _,
        hvd_w1]
  have he4 : e4 (kE + 4) = w posTag + 1 := by
    rw [show e4 (kE + 4) = _ from Function.update_self _ _ _,
        show e3 posTag = e2 posTag from Function.update_of_ne (by omega) _ _,
        show e2 posTag = e1 posTag from Function.update_of_ne (by omega) _ _,
        show e1 posTag = e0 posTag from Function.update_of_ne (by omega) _ _,
        show e0 posTag = w1 posTag from Function.update_of_ne (by omega) _ _,
        show e3 (nIn + 1) = e2 (nIn + 1) from Function.update_of_ne (by omega) _ _,
        show e2 (nIn + 1) = e1 (nIn + 1) from Function.update_of_ne (by omega) _ _,
        show e1 (nIn + 1) = e0 (nIn + 1) from Function.update_of_ne (by omega) _ _,
        show e0 (nIn + 1) = w1 (nIn + 1) from Function.update_of_ne (by omega) _ _,
        hw1_tag, hw1_z1]
  have he5 : e5 (kE + 5) = (w posTag + 1) * (w1 (finalAcc1 D e nIn (r0 :: rs).length) * (if vd then 1 else 0)) := by
    rw [show e5 (kE + 5) = _ from Function.update_self _ _ _, he4,
        show e4 (kE + 3) = e3 (kE + 3) from Function.update_of_ne (by omega) _ _, he3]
  have he6 : e6 (kE + 6) = w posTag * (w1 (finalAcc2 D e nIn (r0 :: rs).length) +
      (w1 (finalHit D e nIn (r0 :: rs).length) + 1) * w1 (nIn + 5 + pRecOff D e)) := by
    rw [show e6 (kE + 6) = _ from Function.update_self _ _ _,
        show e5 posTag = e4 posTag from Function.update_of_ne (by omega) _ _,
        show e4 posTag = e3 posTag from Function.update_of_ne (by omega) _ _,
        show e3 posTag = e2 posTag from Function.update_of_ne (by omega) _ _,
        show e2 posTag = e1 posTag from Function.update_of_ne (by omega) _ _,
        show e1 posTag = e0 posTag from Function.update_of_ne (by omega) _ _,
        show e0 posTag = w1 posTag from Function.update_of_ne (by omega) _ _, hw1_tag,
        show e5 (kE + 2) = e4 (kE + 2) from Function.update_of_ne (by omega) _ _,
        show e4 (kE + 2) = e3 (kE + 2) from Function.update_of_ne (by omega) _ _,
        show e3 (kE + 2) = e2 (kE + 2) from Function.update_of_ne (by omega) _ _, he2]
  have he7 : e7 (kE + 7) = e5 (kE + 5) + e6 (kE + 6) := by
    rw [show e7 (kE + 7) = _ from Function.update_self _ _ _,
        show e6 (kE + 5) = e5 (kE + 5) from Function.update_of_ne (by omega) _ _]
  rw [he7, he5, he6, hw1_A1, hw1_A2, hw1_Ht, hw1_P0]
  simp only [List.getD_cons_zero]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one (w posTag) with htg | htg <;> cases vd <;> simp [htg, h11]

end CoreCircuit

/-! ### 5. Exact agreement with `wordFn (Elem.gDL y)` and indexed bit-cost evaluation -/

section MainEval

variable (D e : ℕ) [NeZero D]

/-- For every `y : Fin D → QC`, every interval endpoint lies in `[0, Qn D e]`. -/
theorem recs_lo_hi_le (y : Fin D → QC) (x : Fin D) :
    lo D e y x ≤ 2 ^ q D e ∧ lo D e y x + (recs D e y).len x ≤ 2 ^ q D e := by
  have hsum : ∑ z : Fin D, (recs D e y).len z ≤ Qn D e := by
    have h1 := sum_lensAux (Q := Qn D e) (m := mass D y) (ys := Enum.labels (Fin D))
      Enum.labels_nodup (fun z _ => mass_nonneg D y z) le_rfl
    have htot : ((Enum.labels (Fin D)).map (mass D y)).sum ≤ 1 := by
      have he : ((Enum.labels (Fin D)).map (mass D y)).sum = ∑ z : Fin D, mass D y z := by
        rw [labels_fin, Fin.sum_univ_def]
      rw [he]
      by_cases ht : tot D y = 0
      · simp [mass, ht]
      · have hpos : 0 < tot D y := lt_of_le_of_ne (tot_nonneg D y) (Ne.symm ht)
        have : ∑ z : Fin D, mass D y z = 1 := by
          unfold mass; rw [← Finset.sum_div]; exact div_self hpos.ne'
        linarith
    have h2 : ∑ z : Fin D, (recs D e y).len z = ((Enum.labels (Fin D)).map (recs D e y).len).sum := by
      rw [labels_fin, Fin.sum_univ_def]
    rw [h2]; change _ ≤ Qn D e
    show ((Enum.labels (Fin D)).map (lensAux (Qn D e) (mass D y) (Enum.labels (Fin D)) 0)).sum ≤ _
    rw [h1, zero_add, mul_zero, Nat.floor_zero, Nat.sub_zero]
    exact Nat.floor_le_of_le (by
      have : (Qn D e : ℚ) * ((Enum.labels (Fin D)).map (mass D y)).sum ≤ (Qn D e : ℚ) * 1 :=
        mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg _)
      linarith)
  have hpart : lo D e y x + (recs D e y).len x ≤ ∑ z : Fin D, (recs D e y).len z := by
    unfold lo ivLeft
    have hsub : ∑ j : Fin x.val, (recs D e y).len (Fin.castLE x.2.le j) + (recs D e y).len x =
        ∑ j : Fin (x.val + 1), (recs D e y).len (Fin.castLE x.2 j) := by
      rw [Fin.sum_univ_castSucc]
      rfl
    show ∑ j : Fin x.val, (recs D e y).len (Fin.castLE x.2.le j) + (recs D e y).len x ≤ _
    rw [hsub, ← Finset.sum_image (f := (recs D e y).len)
      (g := fun j : Fin (x.val + 1) => Fin.castLE x.2 j)
      (fun _ _ _ _ h => Fin.castLE_injective _ h)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  unfold Qn at hsum
  exact ⟨by omega, by omega⟩

/-- The `parVal + rowPRec` computed by `denseCircCore` on a row equals `dot (w₁(x), m)` and
`dot (w₂(x), m)`. -/
theorem row_dots_eq (y : Fin D → QC) (m : Fin (KD D e) → ZMod 2) (w : ℕ → ZMod 2)
    (posMask : ℕ) (hm : ∀ j : Fin (KD D e), w (posMask + j.val) = m j) (x : Fin D) :
    let lx := lo D e y x
    let dx := (recs D e y).len x
    let kx := (recs D e y).ph x
    let rW := recCode (K₂ D e) (Qn D e) (Bn e) (recOfR (Qn D e) (Bn e) (recs D e y) x)
    rowPRec D e w posMask (recIdxOf D e lx dx kx) (flagH dx) (flagRes (bF e) dx) =
      dot (gWord (K₁ D) (K₂ D e) (Qn D e) (Bn e) (Kh D e) (bF e) (Fin.append 0 rW)) m ∧
    parVal w posMask (K₁ D) x.val +
      rowPRec D e w posMask (recIdxOf D e lx dx kx) (flagH dx) (flagRes (bF e) dx) =
      dot (gWord (K₁ D) (K₂ D e) (Qn D e) (Bn e) (Kh D e) (bF e) (Fin.append (code D x) rW)) m := by
  obtain ⟨hlx, hhi⟩ := recs_lo_hi_le D e y x
  have hdx : (recs D e y).len x ≤ Qn D e := by unfold Qn; omega
  have hkx : (recs D e y).ph x < Bn e := by
    show angleIdx (prec e) (bP e) (y x) < 2 ^ bP e
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrec := rec_fits D e
  have hrW : recCode (K₂ D e) (Qn D e) (Bn e) (recOfR (Qn D e) (Bn e) (recs D e y) x) =
      natBits (K₂ D e) (recIdxOf D e (lo D e y x) ((recs D e y).len x) ((recs D e y).ph x)) := by
    unfold recCode enumCode
    congr 1
    rw [index_recT]
    simp only [recOfR, Fin.val_ofNat, recIdxOf]
    have hlx' : ivLeft Enum.equiv (recs D e y).len (Enum.equiv x) ≤ Qn D e := hlx
    rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hlx'), Nat.mod_eq_of_lt (Nat.lt_succ_of_le hdx),
        Nat.mod_eq_of_lt hkx]
    rfl
  have hgRec : gRec (K₂ D e) (Qn D e) (Bn e) (Kh D e) (bF e)
      (recCode (K₂ D e) (Qn D e) (Bn e) (recOfR (Qn D e) (Bn e) (recs D e y) x)) =
      Fin.append (natBits (K₂ D e) (recIdxOf D e (lo D e y x) ((recs D e y).len x) ((recs D e y).ph x)))
        (Fin.append (natBits (Kh D e) (flagH ((recs D e y).len x)))
          (natBits (bF e) (flagRes (bF e) ((recs D e y).len x)))) := by
    rw [gRec_recCode hrec, hrW, gateFields]
    simp only [recOfR, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hdx)]
  have hsplit : m = Fin.append (splitL m)
      (Fin.append (splitL (splitR m))
        (Fin.append (splitL (splitR (splitR m))) (splitR (splitR (splitR m))))) := by
    rw [append_split, append_split, append_split]
  have h1 : parVal w posMask (K₁ D) x.val = dot (code D x) (splitL m) := by
    rw [parVal_eq_dot, dense_code_eq]
    congr 1
    funext j
    have hj : j.val < KD D e := by unfold KD; omega
    exact hm ⟨j.val, hj⟩
  have h2 : parVal w (posMask + K₁ D) (K₂ D e)
      (recIdxOf D e (lo D e y x) ((recs D e y).len x) ((recs D e y).ph x)) =
      dot (natBits (K₂ D e) (recIdxOf D e (lo D e y x) ((recs D e y).len x) ((recs D e y).ph x)))
        (splitL (splitR m)) := by
    rw [parVal_eq_dot]
    congr 1
    funext j
    have hj : K₁ D + j.val < KD D e := by unfold KD; omega
    have he : posMask + K₁ D + j.val = posMask + (K₁ D + j.val) := by omega
    rw [he, hm ⟨K₁ D + j.val, hj⟩]; rfl
  have h3 : parVal w (posMask + K₁ D + K₂ D e) (Kh D e) (flagH ((recs D e y).len x)) =
      dot (natBits (Kh D e) (flagH ((recs D e y).len x))) (splitL (splitR (splitR m))) := by
    rw [parVal_eq_dot]
    congr 1
    funext j
    have hj : K₁ D + (K₂ D e + j.val) < KD D e := by unfold KD Kx; omega
    have he : posMask + K₁ D + K₂ D e + j.val = posMask + (K₁ D + (K₂ D e + j.val)) := by omega
    rw [he, hm ⟨K₁ D + (K₂ D e + j.val), hj⟩]; rfl
  have h4 : parVal w (posMask + K₁ D + K₂ D e + Kh D e) (bF e)
      (flagRes (bF e) ((recs D e y).len x)) =
      dot (natBits (bF e) (flagRes (bF e) ((recs D e y).len x)))
        (splitR (splitR (splitR m))) := by
    rw [parVal_eq_dot]
    congr 1
    funext j
    have hj : K₁ D + (K₂ D e + (Kh D e + j.val)) < KD D e := by unfold KD Kx; omega
    have he : posMask + K₁ D + K₂ D e + Kh D e + j.val =
        posMask + (K₁ D + (K₂ D e + (Kh D e + j.val))) := by omega
    rw [he, hm ⟨K₁ D + (K₂ D e + (Kh D e + j.val)), hj⟩]; rfl
  constructor
  · rw [gWord_append, hgRec]
    conv_rhs => rw [hsplit]
    rw [dot_append, dot_zero_left, zero_add, dot_append, dot_append]
    unfold rowPRec; rw [h2, h3, h4, add_assoc]
  · rw [gWord_append, hgRec]
    conv_rhs => rw [hsplit]
    rw [dot_append, dot_append, dot_append]
    unfold rowPRec; rw [h1, h2, h3, h4]; ring

/-- General semantic agreement: whenever raw wires `w` place `m`, `tag`, `lab`, `off` at
`(posMask, posTag, posLab, posOff)`, `denseCircCore` computes `wordFn (gDL y)` exactly. -/
theorem denseCircCore_eq_wordFn (y : Fin D → QC)
    (p : (Fin (KD D e) → ZMod 2) × (St Unit × St (WDL D e)))
    (w : ℕ → ZMod 2) (nIn posMask posTag posLab posOff : ℕ)
    (hm : posMask + KD D e ≤ nIn) (ht : posTag < nIn) (hl : posLab + K₁ D ≤ nIn)
    (ho : posOff + q D e ≤ nIn)
    (hMask : ∀ j : Fin (KD D e), w (posMask + j.val) = p.1 j)
    (hTag : w posTag = p.2.1 ())
    (hLab : ∀ j : Fin (K₁ D), w (posLab + j.val) = p.2.2 (Sum.inl (Sum.inl (Sum.inr (Sum.inl j)))))
    (hOff : ∀ j : Fin (q D e), w (posOff + j.val) = p.2.2 (Sum.inl (Sum.inr (Sum.inl j)))) :
    SLC.run w nIn
        (denseCircCore D e nIn posMask posTag posLab posOff (valid D e y) (denseRows D e y))
        (nIn + denseCircLen D e - 1) =
      wordFn (gDL y) p := by
  have hDpos : 0 < D := NeZero.pos D
  have hne : denseRows D e y ≠ [] := by
    intro h; have := congrArg List.length h; rw [denseRows_length] at this; simp at this; omega
  have hbnds : ∀ r ∈ denseRows D e y, r.2.1 ≤ 2 ^ q D e ∧ r.2.2.1 ≤ 2 ^ q D e := by
    intro r hr
    simp only [denseRows, List.mem_map] at hr
    obtain ⟨x, _, rfl⟩ := hr
    exact recs_lo_hi_le D e y x
  have hidx : nIn + denseCircLen D e - 1 = nIn + 5 + (denseRows D e y).length * denseStepLen D e + 7 := by
    rw [denseRows_length, denseCircLen]; omega
  rw [hidx]
  rw [denseCircCore_eval D e w nIn posMask posTag posLab posOff (valid D e y)
    (denseRows D e y) hne hm ht hl ho hbnds]
  have hoff : wireNum w posOff (q D e) = (((dgEnc D e (PoolDL D e)).dec p.2.2).2.1 : ℕ) := by
    rw [wireNum_eq_bitsNat, dgEnc_dec_off]
    congr 1; funext j; exact hOff j
  have hlb : wireNum w posLab (K₁ D) = bitsNat ((dgEnc D e (PoolDL D e)).dec p.2.2).1.2.1 := by
    rw [wireNum_eq_bitsNat, dgEnc_dec_lab]
    congr 1; funext j; exact hLab j
  have hcard : D ≤ 2 ^ K₁ D := card_le D
  have hmod : ∀ x : Fin D, x.val % 2 ^ K₁ D = x.val := fun x =>
    Nat.mod_eq_of_lt (x.2.trans_le hcard)
  change (if w posTag = 1 then _ else _) = dot (gDL y p.2) p.1
  unfold gDL wordsG wordsX
  rw [hTag]
  have hR0 : (denseRows D e y).getD 0 default =
      (0, lo D e y 0, lo D e y 0 + (recs D e y).len 0,
       recIdxOf D e (lo D e y 0) ((recs D e y).len 0) ((recs D e y).ph 0),
       flagH ((recs D e y).len 0), flagRes (bF e) ((recs D e y).len 0)) := by
    rw [List.getD_eq_getElem _ _ (by rw [denseRows_length]; exact hDpos)]
    simp [denseRows]
  by_cases htg : p.2.1 () = 1
  · simp only [htg, ↓reduceIte, decide_true]
    rw [hR0, hlb]
    simp only [denseRows, List.map_map, Function.comp_apply, ← Fin.sum_univ_def, hmod]
    have hdots : ∀ x : Fin D,
        rowPRec D e w posMask
          (recIdxOf D e (lo D e y x) ((recs D e y).len x) ((recs D e y).ph x))
          (flagH ((recs D e y).len x)) (flagRes (bF e) ((recs D e y).len x)) =
        dot (gWord (K₁ D) (K₂ D e) (Qn D e) (Bn e) (Kh D e) (bF e)
          (Fin.append 0 (recCode (K₂ D e) (Qn D e) (Bn e)
            (recOfR (Qn D e) (Bn e) (recs D e y) x)))) p.1 :=
      fun x => (row_dots_eq D e y p.1 w posMask hMask x).1
    simp_rw [hdots]
    have hsum1 := sum_lb (D := D) (bitsNat ((dgEnc D e (PoolDL D e)).dec p.2.2).1.2.1)
      (fun x => dot (gWord (K₁ D) (K₂ D e) (Qn D e) (Bn e) (Kh D e) (bF e)
        (Fin.append 0 (recCode (K₂ D e) (Qn D e) (Bn e)
          (recOfR (Qn D e) (Bn e) (recs D e y) x)))) p.1)
    have hsumH := sum_lb (D := D) (bitsNat ((dgEnc D e (PoolDL D e)).dec p.2.2).1.2.1) (fun _ => (1 : ZMod 2))
    simp only [mul_one] at hsumH
    rw [hsum1, hsumH]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hrhs : words D e y true (projReg D e (projG D e ((dgEnc D e (PoolDL D e)).dec p.2.2))) =
        wordR₂ (K₁ D) (K₂ D e) (Qn D e) (Bn e) (dec D) (recs D e y)
          ((dgEnc D e (PoolDL D e)).dec p.2.2).1.2.1 := rfl
    rw [hrhs, wordR₂, dec_eq]
    by_cases hlt : bitsNat ((dgEnc D e (PoolDL D e)).dec p.2.2).1.2.1 < D
    · simp only [hlt, ↓reduceDIte, h11, zero_mul, add_zero]
    · simp only [hlt, ↓reduceDIte, zero_add, one_mul]
  · simp only [htg, ↓reduceIte, decide_false]
    have hrhs : words D e y false (projReg D e (projG D e ((dgEnc D e (PoolDL D e)).dec p.2.2))) =
        wordR₁ (K₁ D) (K₂ D e) (Qn D e) (Bn e) (code D) (recs D e y) id
          ((dgEnc D e (PoolDL D e)).dec p.2.2).2.1 := rfl
    rw [hrhs, wordR₁]
    unfold valid
    by_cases hV : ∑ x, (recs D e y).len x = Qn D e
    · simp only [hV, decide_true, ↓reduceIte, ↓reduceDIte]
      simp only [denseRows, List.map_map, Function.comp_apply, ← Fin.sum_univ_def, hoff]
      have hdots : ∀ x : Fin D,
          parVal w posMask (K₁ D) x.val +
          rowPRec D e w posMask
            (recIdxOf D e (lo D e y x) ((recs D e y).len x) ((recs D e y).ph x))
            (flagH ((recs D e y).len x)) (flagRes (bF e) ((recs D e y).len x)) =
          dot (gWord (K₁ D) (K₂ D e) (Qn D e) (Bn e) (Kh D e) (bF e)
            (Fin.append (code D x) (recCode (K₂ D e) (Qn D e) (Bn e)
              (recOfR (Qn D e) (Bn e) (recs D e y) x)))) p.1 :=
        fun x => (row_dots_eq D e y p.1 w posMask hMask x).2
      simp_rw [hdots]
      have hiv : ∀ x : Fin D,
          (lo D e y x ≤ (((dgEnc D e (PoolDL D e)).dec p.2.2).2.1 : ℕ) ∧
           (((dgEnc D e (PoolDL D e)).dec p.2.2).2.1 : ℕ) < lo D e y x + (recs D e y).len x) ↔
          x = ivLabel Enum.equiv (recs D e y).len hV ((dgEnc D e (PoolDL D e)).dec p.2.2).2.1 :=
        fun x => iv_iff y hV ((dgEnc D e (PoolDL D e)).dec p.2.2).2.1 x
      simp_rw [hiv, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, id]
    · simp only [hV, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, gWord_zero,
        dot_zero_left]

/-- **Exact raw-wire evaluation** of `denseCircL D e y` on `rawMemL D e p`. -/
theorem denseCircL_eval (y : Fin D → QC)
    (p : (Fin (KD D e) → ZMod 2) × (St Unit × St (WDL D e))) :
    SLC.run (rawMemL D e p) (nRawL D e) (denseCircL D e y)
        (nRawL D e + denseCircLen D e - 1) = wordFn (gDL y) p :=
  denseCircCore_eq_wordFn D e y p (rawMemL D e p) (nRawL D e)
    posMaskL (posTagL D e) (posLabL D e) (posOffL D e)
    (by unfold posMaskL nRawL; omega)
    (by unfold posTagL nRawL; omega)
    (by unfold posLabL nRawL; omega)
    (by unfold posOffL nRawL; omega)
    (fun j => by simpa [posMaskL] using rawBitsL_mask p j)
    (rawBitsL_tag p)
    (fun j => rawBitsL_lab p j)
    (fun j => rawBitsL_off p j)

/-! ### 6. Indexed bit-cost evaluation of `denseCircL` via `Refined.BitEval.evalBits` -/

/-- Field width `v` for serializing and evaluating `denseCircL D e y` (independent of `y`). -/
def denseWidthL : ℕ := RandomSubcubic.EvaluateBit.width (nRawL D e) (denseCircLen D e)

theorem denseCircLen_le : denseCircLen D e ≤ 1000 * D * (Nat.clog 2 D + e + 1) := by
  have hD : 1 ≤ D := NeZero.pos D
  have hKh : Kh D e ≤ q D e := Kh_le_q (D := D) (e := e)
  have hK1 : K₁ D = Nat.clog 2 D := rfl
  have hq : q D e = Nat.clog 2 D + 2 * e + 8 := rfl
  have hK2 : K₂ D e = 2 * Nat.clog 2 D + 5 * e + 22 := by unfold K₂ q bP; ring
  have hbF : bF e = e + 6 := rfl
  have hstep : denseStepLen D e ≤ 500 * (Nat.clog 2 D + e + 1) := by
    unfold denseStepLen; omega
  have h1 : D * denseStepLen D e ≤ 500 * D * (Nat.clog 2 D + e + 1) := by
    calc D * denseStepLen D e ≤ D * (500 * (Nat.clog 2 D + e + 1)) := Nat.mul_le_mul_left D hstep
      _ = 500 * D * (Nat.clog 2 D + e + 1) := by ring
  have h3 : 13 ≤ 500 * D * (Nat.clog 2 D + e + 1) := by
    have : 1 ≤ D * (Nat.clog 2 D + e + 1) := Nat.mul_pos hD (by omega)
    nlinarith
  have h2x : 1000 * D * (Nat.clog 2 D + e + 1) =
      500 * D * (Nat.clog 2 D + e + 1) + 500 * D * (Nat.clog 2 D + e + 1) := by ring
  unfold denseCircLen
  rw [h2x]; omega

theorem denseWidthL_le : denseWidthL D e ≤ 2 * (Nat.clog 2 D + e + 1) + 25 := by
  unfold denseWidthL RandomSubcubic.EvaluateBit.width
  have hD : 1 ≤ D := NeZero.pos D
  have hR := nRawL_le D e
  have hG := denseCircLen_le D e
  have hK2 : K₂ D e = 2 * Nat.clog 2 D + 5 * e + 22 := by unfold K₂ q bP; ring
  have hD2 : D ≤ 2 ^ Nat.clog 2 D := card_le D
  set M := Nat.clog 2 D + e + 1
  have hM1 : 1 ≤ M := by omega
  have hMpow : M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
  have h1 : nRawL D e + denseCircLen D e + 1 ≤ 2 ^ (2 * M + 22) := by
    have hA : nRawL D e + denseCircLen D e + 1 ≤ 2 ^ 22 * D * M := by
      have hR' : nRawL D e ≤ 14000 * M := by omega
      have hDM : 1 ≤ D * M := Nat.mul_pos hD hM1
      have hMle : M ≤ D * M := Nat.le_mul_of_pos_left M hD
      have h22 : 2 ^ 22 * D * M = 4194304 * (D * M) := by ring
      have hG' : denseCircLen D e ≤ 1000 * (D * M) := by simpa [mul_assoc] using hG
      rw [h22]; omega
    calc nRawL D e + denseCircLen D e + 1
        ≤ 2 ^ 22 * D * M := hA
      _ ≤ 2 ^ 22 * 2 ^ Nat.clog 2 D * 2 ^ M :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hD2) hMpow
      _ ≤ 2 ^ 22 * 2 ^ M * 2 ^ M :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
      _ = 2 ^ (2 * M + 22) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hcl : Nat.clog 2 (nRawL D e + denseCircLen D e + 1) ≤ 2 * M + 22 :=
    Nat.clog_le_of_le_pow h1
  omega

/-- **Indexed bit-cost evaluation of `denseCircL D e y` on raw query wires**:
running `Refined.BitEval.evalBits` on `IBC.serial (denseWidthL D e) (denseCircL D e y)`
and the raw wire input `List.ofFn (rawBitsL D e p)` returns `wordFn (gDL y) p` at indexed bit cost
at most `10^6 * D * (⌈log₂ D⌉ + e + 1)^2`. -/
theorem denseCircL_bitEval (y : Fin D → QC)
    (p : (Fin (KD D e) → ZMod 2) × (St Unit × St (WDL D e))) :
    let v := denseWidthL D e
    let bs := IBC.serial v (denseCircL D e y)
    let ev := Refined.BitEval.evalBits v (denseCircLen D e) (List.ofFn (rawBitsL D e p)) bs
    ev.val = wordFn (gDL y) p ∧
      ev.cost ≤ 10 ^ 6 * D * (Nat.clog 2 D + e + 1) ^ 2 := by
  set v := denseWidthL D e
  have hv_gt : 2 < 2 ^ v := by
    have hv3 : 3 ≤ v := by unfold v denseWidthL RandomSubcubic.EvaluateBit.width; omega
    calc 2 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hv3
  have hfit : nRawL D e + denseCircLen D e < 2 ^ v := by
    have h1 := Nat.le_pow_clog (b := 2) (by norm_num) (nRawL D e + denseCircLen D e + 1)
    have hv : Nat.clog 2 (nRawL D e + denseCircLen D e + 1) ≤ v := by
      unfold v denseWidthL RandomSubcubic.EvaluateBit.width; omega
    have h2 : 2 ^ Nat.clog 2 (nRawL D e + denseCircLen D e + 1) ≤ 2 ^ v :=
      Nat.pow_le_pow_right (by norm_num) hv
    omega
  have hlen : (denseCircL D e y).length = denseCircLen D e := denseCircL_length D e y
  have hGpos : 0 < (denseCircL D e y).length := by rw [hlen]; unfold denseCircLen; omega
  have hreads : ∀ g ∈ denseCircL D e y, g.Reads (2 ^ v) := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hg
    have hw := denseCircL_wf D e y j hj
    have hlt : nRawL D e + j < 2 ^ v := by rw [hlen] at hj; omega
    cases hgx : (denseCircL D e y)[j] with
    | const _ => trivial
    | not a => rw [hgx] at hw; exact lt_trans hw hlt
    | and a b => rw [hgx] at hw; exact ⟨lt_trans hw.1 hlt, lt_trans hw.2 hlt⟩
    | xor a b => rw [hgx] at hw; exact ⟨lt_trans hw.1 hlt, lt_trans hw.2 hlt⟩
  have hev := Refined.BitEval.evalBits_spec v (List.ofFn (rawBitsL D e p)) (denseCircL D e y)
    (by simp [hlen, hfit]) hreads hv_gt hGpos
  rw [hlen] at hev
  have hrunIn : SLC.run (fun _ => 0) 0 ((List.ofFn (rawBitsL D e p)).map Gt.const) = rawMemL D e p := by
    rw [Refined.BitEval.run_inputs]; rfl
  refine ⟨?_, ?_⟩
  · change (Refined.BitEval.evalBits v (denseCircLen D e) (List.ofFn (rawBitsL D e p))
      (RandomSubcubic.ProductSerial.emit v (denseCircL D e y)).val).val = _
    rw [hev.1, hrunIn, List.length_ofFn]
    exact denseCircL_eval D e y p
  · change (Refined.BitEval.evalBits v (denseCircLen D e) (List.ofFn (rawBitsL D e p))
      (RandomSubcubic.ProductSerial.emit v (denseCircL D e y)).val).cost ≤ _
    have hc := hev.2
    rw [List.length_ofFn] at hc
    have hR := nRawL_le D e
    have hK2 : K₂ D e = 2 * Nat.clog 2 D + 5 * e + 22 := by unfold K₂ q bP; ring
    have hG := denseCircLen_le D e
    have hvL := denseWidthL_le D e
    have hD : 1 ≤ D := NeZero.pos D
    set M := Nat.clog 2 D + e + 1
    have hM : 1 ≤ M := by omega
    have hR3 : nRawL D e ≤ 13420 * D * M := by
      have h1 : nRawL D e ≤ 13420 * M := by omega
      have h2 : M ≤ D * M := Nat.le_mul_of_pos_left M hD
      calc nRawL D e ≤ 13420 * M := h1
        _ ≤ 13420 * (D * M) := Nat.mul_le_mul_left 13420 h2
        _ = 13420 * D * M := by ring
    have hv' : v ≤ 27 * M := by omega
    have h2v : 2 * v + 2 ≤ 56 * M := by omega
    have h6v : 6 * v + 8 ≤ 170 * M := by omega
    have h1' : nRawL D e * (2 * v + 2) ≤ (13420 * D * M) * (56 * M) :=
      Nat.mul_le_mul hR3 h2v
    have h2 : denseCircLen D e * (6 * v + 8) ≤ (1000 * D * M) * (170 * M) :=
      Nat.mul_le_mul hG h6v
    calc (Refined.BitEval.evalBits v (denseCircLen D e) (List.ofFn (rawBitsL D e p))
            (RandomSubcubic.ProductSerial.emit v (denseCircL D e y)).val).cost
        ≤ nRawL D e * (2 * v + 2) + denseCircLen D e * (6 * v + 8) := hc
      _ ≤ (13420 * D * M) * (56 * M) + (1000 * D * M) * (170 * M) := Nat.add_le_add h1' h2
      _ = 921520 * (D * M ^ 2) := by ring
      _ ≤ 10 ^ 6 * (D * M ^ 2) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 10 ^ 6 * D * M ^ 2 := by ring

end MainEval

end MinorCov

end LinearQuerySynthesis
