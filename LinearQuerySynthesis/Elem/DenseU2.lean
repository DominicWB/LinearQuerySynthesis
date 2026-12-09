/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.DenseU

/-!
# The interval unitary of Corollary D.2 in elementary gates, part 2: the flag rotation

* `dgProg`, **`dgProg_spec`**: the let-program of the controls `[V < d] m_i` of the flag
  rotations, with the length `d` decoded from the record word (the field of a code word, the
  default otherwise) and `m_i` the bits of the stored residue.
* `rz_bits`: `R_z(2πm/2^b)` on the diagonal is the product of the rotations by `2π 2^i/2^b` on the
  bits of `m`.
* **`dgG_impl`**: the diagonal `GDg` (compute the controls, a controlled twirl per bit onto the
  flag, uncompute), within `2bη`.
* **`crG_impl`**: the controlled flag rotation `GCr`, within `2bη`.
* **`aG_impl`**: the attenuated preparation `GA = GCr · GHh`, within `2bη`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### The comparison program -/

section DgProg

/-- The head of the comparison program; with `n = K + b + q`: `n` the number `N` of the record
word, `n + 1` is `[N < M]`, `n + 2` is `N / m`, `n + 3` is `N / 2^bp - Q1 (N / m)`, `n + 4` the
length `d̃` (`n + 3` for a code word, `d₀` otherwise), `n + 5` the offset `V`, `n + 6` is
`[V < d̃]`. -/
def dgHead (K b q M m bp Q1 d₀ : ℕ) : List WExp :=
  [binExp K 0,
    .sub (.cst 0) (.sar (.sub (.var (K + b + q)) (.cst M)) K),
    WExp.divE (.var (K + b + q)) m 0 (K + K),
    .sub (.sar (.var (K + b + q)) bp) (.mul (.cst Q1) (.var (K + b + q + 2))),
    .add (.cst d₀) (.mul (.var (K + b + q + 1)) (.sub (.var (K + b + q + 3)) (.cst d₀))),
    binExp q (K + b),
    .sub (.cst 0) (.sar (.sub (.var (K + b + q + 5)) (.var (K + b + q + 4))) K)]

/-- The tail: `[V < d̃] m_i` for the residue bits `m_i` on the variables `K, …, K + b - 1`. -/
def dgTail (K b q : ℕ) : List WExp :=
  List.ofFn fun i : Fin b => .mul (.var (K + b + q + 6)) (.var (K + i))

/-- **The comparison program.** -/
def dgProg (K b q M m bp Q1 d₀ : ℕ) : List WExp := dgHead K b q M m bp Q1 d₀ ++ dgTail K b q

/-- The outputs: the controls. -/
def dgO (K b q : ℕ) (i : Fin b) : ℕ × ℕ := (K + b + q + 7 + i, 0)

theorem dgHead_len (K b q M m bp Q1 d₀ : ℕ) : (dgHead K b q M m bp Q1 d₀).length = 7 := rfl

theorem dgProg_len (K b q M m bp Q1 d₀ : ℕ) : (dgProg K b q M m bp Q1 d₀).length = 7 + b := by
  simp [dgProg, dgHead, dgTail]; omega

theorem dgProg_tail (K b q M m bp Q1 d₀ : ℕ) (i : ℕ) (hi : i < b) :
    (dgProg K b q M m bp Q1 d₀)[7 + i]'(by rw [dgProg_len]; omega) =
      .mul (.var (K + b + q + 6)) (.var (K + i)) := by
  have h := List.getElem_append_right (as := dgHead K b q M m bp Q1 d₀) (bs := dgTail K b q)
    (i := 7 + i) (by rw [dgHead_len]; omega)
    (h₂ := by rw [List.length_append, dgHead_len]; simp [dgTail]; omega)
  exact h.trans (by simp [dgTail, dgHead_len])

theorem dgProg_ok (K b q M m bp Q1 d₀ : ℕ) : LetsOK (dgProg K b q M m bp Q1 d₀) (K + b + q) := by
  refine LetsOK_append ?_ ?_
  · refine letsOK_cons (binExp_varsLt (by omega)) (letsOK_cons ?_ (letsOK_cons
      (WExp.varsLt_divE (show WExp.VarsLt (K + b + q + 1 + 1) (.var (K + b + q)) by
        show K + b + q < _; omega) _ _ _) (letsOK_cons ?_ (letsOK_cons ?_
      (letsOK_cons (binExp_varsLt (by omega)) (letsOK_cons ?_ (letsOK_nil _)))))))
    all_goals simp only [WExp.VarsLt, true_and, and_true]
    all_goals omega
  · intro j hj
    simp only [dgTail, List.length_ofFn] at hj
    simp only [dgTail, List.getElem_ofFn, WExp.VarsLt, dgHead_len]
    omega

theorem letsSize_dgProg (K b q M m bp Q1 d₀ : ℕ) :
    letsSize (dgProg K b q M m bp Q1 d₀) ≤ 3 * K + 3 * q + b + 40 := by
  rw [dgProg, letsSize_append]
  have h2 : letsSize (dgTail K b q) = b := by
    simp only [letsSize, dgTail, List.map_ofFn, List.sum_ofFn, Function.comp_def, WExp.size,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [h2]
  simp only [letsSize, dgHead, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    WExp.size, binExp_size, WExp.size_divE]
  omega

/-- **The comparison program is in range and computes the controls.** -/
theorem dgProg_spec {K b q M m bp Q1 d₀ : ℕ} (hM : M ≤ 2 ^ K) (hm : 0 < m) (hmK : m ≤ 2 ^ K)
    (hmB : m = Q1 * 2 ^ bp) (hqK : q ≤ K) (hd₀ : d₀ ≤ 2 ^ q) (hQ1 : Q1 ≤ 2 ^ q + 1)
    {v : ℕ → ℤ} {N V : ℕ} (hN : N < 2 ^ K) (hV : V < 2 ^ q)
    (h01 : ∀ j, 0 ≤ v j ∧ v j ≤ 1)
    (hNb : ∀ j : Fin K, v (0 + j) = ((natBits K N j).val : ℤ))
    (hVb : ∀ j : Fin q, v (K + b + j) = ((natBits q V j).val : ℤ)) :
    LetsIn (3 * K + 4) (dgProg K b q M m bp Q1 d₀) v (K + b + q) ∧ ∀ i : Fin b,
      letsEval (dgProg K b q M m bp Q1 d₀) v (K + b + q) (K + b + q + 7 + i) =
        if V < (if N < M then N / 2 ^ bp % Q1 else d₀) then v (K + i) else 0 := by
  set n := K + b + q with hn
  set F := letsEval (dgProg K b q M m bp Q1 d₀) v n with hF
  have hok := dgProg_ok K b q M m bp Q1 d₀
  have hlen := dgProg_len K b q M m bp Q1 d₀
  have hlt : ∀ u < n, F u = v u := fun u hu => letsEval_lt _ _ _ hu
  have hfix : ∀ j (hj : j < 7 + b), F (n + j) =
      ((dgProg K b q M m bp Q1 d₀)[j]'(by rw [hlen]; exact hj)).eval F :=
    fun j hj => letsEval_fix _ _ _ hok j _
  have hhead : ∀ j (hj : j < 7), (dgProg K b q M m bp Q1 d₀)[j]'(by rw [hlen]; omega) =
      (dgHead K b q M m bp Q1 d₀)[j]'(by rw [dgHead_len]; exact hj) := fun j hj =>
    List.getElem_append_left (by rw [dgHead_len]; exact hj)
  have hfixh : ∀ j (hj : j < 7), F (n + j) =
      ((dgHead K b q M m bp Q1 d₀)[j]'(by rw [dgHead_len]; exact hj)).eval F := fun j hj => by
    rw [hfix j (by omega), hhead j hj]
  have hpK : (0 : ℤ) < 2 ^ K := by positivity
  have hqK' : (2 : ℤ) ^ q ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hqK
  have hK3 : (2 : ℤ) ^ K ≤ 2 ^ (3 * K) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hNz : (N : ℤ) < 2 ^ K := by exact_mod_cast hN
  have hVz : (V : ℤ) < 2 ^ q := by exact_mod_cast hV
  have hMz : (M : ℤ) ≤ 2 ^ K := by exact_mod_cast hM
  have hd₀z : (d₀ : ℤ) ≤ 2 ^ q := by exact_mod_cast hd₀
  have hQ1z : (Q1 : ℤ) ≤ 2 ^ q + 1 := by exact_mod_cast hQ1
  -- the magic constant
  have hgle : (2 ^ (K + K) + m - 1) / m ≤ 2 ^ (K + K) := by
    apply Nat.div_le_of_le_mul
    have hT := Nat.one_le_two_pow (n := K + K)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [show 2 ^ (K + K) + (m' + 1) - 1 = 2 ^ (K + K) + m' by omega]
    nlinarith
  have hprod : (N : ℤ) * (((2 ^ (K + K) + m - 1) / m : ℕ) : ℤ) < 2 ^ (3 * K) := by
    have h1 : (N : ℤ) * (((2 ^ (K + K) + m - 1) / m : ℕ) : ℤ) ≤ N * 2 ^ (K + K) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hgle) (by positivity)
    have h2 : (N : ℤ) * 2 ^ (K + K) < 2 ^ K * 2 ^ (K + K) :=
      mul_lt_mul_of_pos_right hNz (by positivity)
    have h3 : (2 : ℤ) ^ K * 2 ^ (K + K) = 2 ^ (3 * K) := by rw [← pow_add]; congr 1; ring
    linarith
  have hsar : (N : ℤ) * (((2 ^ (K + K) + m - 1) / m : ℕ) : ℤ) / 2 ^ (K + K) = ((N / m : ℕ) : ℤ) := by
    have := WExp.magic_div hm hN (show m * 2 ^ K ≤ 2 ^ (K + K) by
      rw [pow_add]; exact Nat.mul_le_mul_right _ hmK)
    rw [← this]; push_cast; rfl
  have hNm : N / m ≤ N := Nat.div_le_self N m
  have hgz : (((2 ^ (K + K) + m - 1) / m : ℕ) : ℤ) ≤ 2 ^ (K + K) := by exact_mod_cast hgle
  have hKK : (2 : ℤ) ^ (K + K) ≤ 2 ^ (3 * K) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hg0 : (0 : ℤ) ≤ (((2 ^ (K + K) + m - 1) / m : ℕ) : ℤ) := by positivity
  have hprod0 : (0 : ℤ) ≤ (N : ℤ) * (((2 ^ (K + K) + m - 1) / m : ℕ) : ℤ) := by positivity
  -- the decoded length
  have hX : N / m = N / 2 ^ bp / Q1 := by
    rw [hmB, Nat.div_div_eq_div_mul, mul_comm]
  have hdc_eq : ((N / 2 ^ bp : ℕ) : ℤ) - Q1 * ((N / m : ℕ) : ℤ) = ((N / 2 ^ bp % Q1 : ℕ) : ℤ) := by
    rw [hX, Nat.mod_def, Nat.cast_sub (Nat.mul_div_le _ _)]
    push_cast; ring
  have hdcl : N / 2 ^ bp % Q1 ≤ 2 ^ q := by
    rcases Nat.eq_zero_or_pos Q1 with h0 | h0
    · rw [h0, Nat.mod_zero]
      rw [hmB, h0, zero_mul] at hm; omega
    · have := Nat.mod_lt (N / 2 ^ bp) h0; omega
  set dt : ℕ := if N < M then N / 2 ^ bp % Q1 else d₀ with hdt
  have hdtl : dt ≤ 2 ^ q := by rw [hdt]; split_ifs <;> assumption
  have hdtz : (dt : ℤ) ≤ 2 ^ q := by exact_mod_cast hdtl
  have hNB : N / 2 ^ bp ≤ N := Nat.div_le_self _ _
  have hNBz : ((N / 2 ^ bp : ℕ) : ℤ) ≤ N := by exact_mod_cast hNB
  have hsarN : (N : ℤ) / 2 ^ bp = ((N / 2 ^ bp : ℕ) : ℤ) := by push_cast; rfl
  have hmc : Q1 * (N / m) ≤ N / 2 ^ bp := by rw [hX]; exact Nat.mul_div_le _ _
  have hmcz : (Q1 : ℤ) * ((N / m : ℕ) : ℤ) ≤ ((N / 2 ^ bp : ℕ) : ℤ) := by exact_mod_cast hmc
  have hNm0 : (0 : ℤ) ≤ ((N / m : ℕ) : ℤ) := by positivity
  -- the values
  have e0 : F n = N := by
    have h := hfixh 0 (by omega)
    simp only [add_zero] at h
    rw [h]
    exact binExp_eval hN fun j => by rw [hlt (0 + j) (by have := j.2; omega)]; exact hNb j
  have hdcM : ((N : ℤ) - M) / 2 ^ K = if N < M then -1 else 0 := by
    split_ifs with h
    · exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have e1 : F (n + 1) = if N < M then 1 else 0 := by
    rw [hfixh 1 (by omega)]
    show 0 - (F n - M) / 2 ^ K = _
    rw [e0, hdcM]
    split_ifs <;> simp
  have e2 : F (n + 2) = ((N / m : ℕ) : ℤ) := by
    rw [hfixh 2 (by omega)]
    show (WExp.divE (.var n) m 0 (K + K)).eval F = _
    rw [WExp.eval_divE F (.var n) hm (Q := K) (by simp [WExp.eval, e0])
      (by simp [WExp.eval, e0]; exact hNz)
      (by rw [pow_add]; exact Nat.mul_le_mul_right _ hmK)]
    simp only [WExp.eval, e0]
    push_cast; rfl
  have e3 : F (n + 3) = ((N / 2 ^ bp % Q1 : ℕ) : ℤ) := by
    rw [hfixh 3 (by omega)]
    show F n / 2 ^ bp - Q1 * F (n + 2) = _
    rw [e0, e2, hsarN, hdc_eq]
  have e4 : F (n + 4) = dt := by
    rw [hfixh 4 (by omega)]
    show d₀ + F (n + 1) * (F (n + 3) - d₀) = _
    rw [e1, e3, hdt]
    split_ifs <;> simp
  have e5 : F (n + 5) = V := by
    rw [hfixh 5 (by omega)]
    exact binExp_eval hV fun j => by rw [hlt (K + b + j) (by have := j.2; omega)]; exact hVb j
  have hdcV : ((V : ℤ) - dt) / 2 ^ K = if V < dt then -1 else 0 := by
    split_ifs with h
    · exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have e6 : F (n + 6) = if V < dt then 1 else 0 := by
    rw [hfixh 6 (by omega)]
    show 0 - (F (n + 5) - F (n + 4)) / 2 ^ K = _
    rw [e5, e4, hdcV]
    split_ifs <;> simp
  have e7 : ∀ i : Fin b, F (n + 7 + i) = F (n + 6) * v (K + i) := by
    intro i
    rw [show n + 7 + (i : ℕ) = n + (7 + i) by omega, hfix (7 + i) (by omega),
      dgProg_tail K b q M m bp Q1 d₀ i i.2]
    show F (K + b + q + 6) * F (K + i) = _
    rw [hlt (K + i) (by omega)]
  have hcase : (N < M ∧ F (n + 1) = 1) ∨ (¬ N < M ∧ F (n + 1) = 0) := by
    rw [e1]; by_cases h : N < M
    · exact Or.inl ⟨h, ite_eq_left h⟩
    · exact Or.inr ⟨h, ite_eq_right h⟩
  have a0 : ((dgHead K b q M m bp Q1 d₀)[0]'(by rw [dgHead_len]; omega)).AllIn (3 * K + 4) F :=
    WExp.allIn_congr (binExp_varsLt (by omega : 0 + K ≤ n)) (fun u hu => (hlt u hu).symm)
      (binExp_allIn (by omega) hN h01 hNb)
  have a5 : ((dgHead K b q M m bp Q1 d₀)[5]'(by rw [dgHead_len]; omega)).AllIn (3 * K + 4) F :=
    WExp.allIn_congr (binExp_varsLt (by omega : K + b + q ≤ n)) (fun u hu => (hlt u hu).symm)
      (binExp_allIn (by omega) hV h01 hVb)
  refine ⟨LetsIn_of_fix _ _ _ _ hok fun j hj => ?_, fun i => ?_⟩
  · rw [← hF]
    rw [hlen] at hj
    by_cases hj7 : j < 7
    · rw [hhead j hj7]
      interval_cases j
      · exact a0
      · simp only [dgHead, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn,
          WExp.eval, inRange_sub_iff, ← hn, e0, hdcM]
        split_ifs <;> omega
      · simp only [dgHead, List.getElem_cons_succ, List.getElem_cons_zero, WExp.divE,
          WExp.AllIn, WExp.eval, inRange_sub_iff, ← hn, e0, Nat.zero_mul, Nat.cast_zero, add_zero,
          sub_zero, hsar]
        have : ((N / m : ℕ) : ℤ) ≤ N := by exact_mod_cast hNm
        omega
      · simp only [dgHead, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn,
          WExp.eval, inRange_sub_iff, ← hn, e0, e2, hsarN]
        omega
      · rcases hcase with ⟨hNM, hc⟩ | ⟨hNM, hc⟩ <;>
          simp only [dgHead, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn,
            WExp.eval, inRange_sub_iff, ← hn, hc, e3] <;>
          have := hdcl <;> have : ((N / 2 ^ bp % Q1 : ℕ) : ℤ) ≤ 2 ^ q := by exact_mod_cast hdcl
        all_goals omega
      · exact a5
      · simp only [dgHead, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn,
          WExp.eval, inRange_sub_iff, ← hn, e5, e4, hdcV]
        have : (0 : ℤ) ≤ dt := by positivity
        split_ifs <;> omega
    · obtain ⟨i, rfl⟩ : ∃ i, j = 7 + i := ⟨j - 7, by omega⟩
      rw [dgProg_tail K b q M m bp Q1 d₀ i (by omega)]
      simp only [WExp.AllIn, WExp.eval, inRange_sub_iff]
      have hv := h01 (K + i)
      have hu : K + i < n := by omega
      rw [show K + b + q + 6 = n + 6 from rfl, hlt _ hu, e6]
      split_ifs <;> omega
  · rw [e7 i, e6]
    split_ifs <;> simp

end DgProg

/-! ### Rotations by a stored residue on the diagonal -/

section RzBits

theorem rz_sum_diag {ι : Type*} (s : Finset ι) (t : ι → ℝ) (a : ZMod 2) :
    rz (∑ i ∈ s, t i) a a = ∏ i ∈ s, rz (t i) a a := by
  simp only [rz_apply_diag]
  rcases zmod_two_cases a with rfl | rfl
  · have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
    simp only [h01, ite_false]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_div, ← Finset.sum_neg_distrib, Finset.sum_mul]
  · simp only [ite_true]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_div, Finset.sum_mul]

/-- **A rotation by a stored residue on the diagonal**: `R_z(2πm/2^b)_{aa}` is the product of the
entries of the rotations by `2π 2^i/2^b` on the bits of `m`. -/
theorem rz_bits {b : ℕ} (w : Fin b → ZMod 2) (a : ZMod 2) :
    rz (2 * Real.pi * (bitsNat w : ℝ) / 2 ^ b) a a =
      ∏ i : Fin b, if w i = 0 then 1 else rz (2 * Real.pi * 2 ^ (i : ℕ) / 2 ^ b) a a := by
  have e1 : 2 * Real.pi * (bitsNat w : ℝ) / 2 ^ b =
      ∑ i : Fin b, (if w i = 0 then 0 else 2 * Real.pi * 2 ^ (i : ℕ) / 2 ^ b) := by
    rw [bitsNat_eq_sum]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases zmod_two_cases (w i) with h | h
    · rw [h, ite_eq_left rfl]; simp
    · rw [h, ite_eq_right (by decide), ZMod.val_one]; push_cast; ring
  rw [e1, rz_sum_diag]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · rw [rz_zero]; simp
  · rfl

end RzBits

/-! ### The flag rotation of Corollary D.2 -/

section DgGate

variable (D e : ℕ) [NeZero D]

open _root_.LinearQuerySynthesis.Dense

/-- The default length of a word that is no code. -/
noncomputable abbrev dd₀ : ℕ :=
  ((recDec (K₂ D e) (Qn D e) (Bn e) (natBits (K₂ D e) (2 ^ K₂ D e - 1))).2.1 : ℕ)

/-- The width of the comparison program. -/
abbrev dWd : ℕ := 3 * K₂ D e + 4

/-- The number of work wires of the comparison program. -/
def dG : ℕ := 2 + 6 * dWd D e ^ 2 * (3 * K₂ D e + 3 * q D e + bF e + 40)

/-- The ancillas of the flag rotation: the controls, padding, work. -/
abbrev DgA := Fin (bF e) ⊕ ((Fin (K₂ D e + bF e + q D e) × Fin (dWd D e - 1)) ⊕ Fin (dG D e))

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The bits read: the record, the residue, the offset. -/
def dgInF (i : Fin (K₂ D e + bF e + q D e)) : DgW D e ⊕ P :=
  if h : (i : ℕ) < K₂ D e then
    Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Fin.castAdd (Kx D e) ⟨i, h⟩)))))
  else if h' : (i : ℕ) < K₂ D e + bF e then
    Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl
      (Fin.natAdd (K₂ D e) (Fin.natAdd (Kh D e) ⟨i - K₂ D e, by omega⟩))))))
  else Sum.inl (Sum.inr (Sum.inl ⟨i - (K₂ D e + bF e), by omega⟩))

omit [DecidableEq P] [Fintype P] [NeZero D] in
theorem dgInF_inj : Function.Injective (dgInF D e (P := P)) := by
  intro i i' h
  have := i.2
  have := i'.2
  unfold dgInF at h
  split_ifs at h <;> simp [Fin.ext_iff] at h <;> ext <;> omega

/-- The bits read by the comparison program. -/
def dgIn : Fin (K₂ D e + bF e + q D e) ↪ DgW D e ⊕ P := ⟨dgInF D e, dgInF_inj D e⟩

variable (pa : DgA D e ↪ P)

/-- The control wires. -/
def dgOut : Fin (bF e) ↪ DgW D e ⊕ P :=
  ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩

omit [Fintype P] [DecidableEq P] [NeZero D] in
theorem dgOut_apply (j : Fin (bF e)) : dgOut D e pa j = Sum.inr (pa (Sum.inl j)) := rfl

/-- The padding wires. -/
def dgPad (p : Fin (K₂ D e + bF e + q D e) × Fin (dWd D e - 1)) : DgW D e ⊕ P :=
  Sum.inr (pa (Sum.inr (Sum.inl p)))

/-- The work wires. -/
def dgWork (g : Fin (dG D e)) : DgW D e ⊕ P := Sum.inr (pa (Sum.inr (Sum.inr g)))

/-- The controlled rotations: on control `i`, `R_z(2π 2^i/2^b)` on the flag. -/
noncomputable def dgList : List ((DgW D e ⊕ P) × (DgW D e ⊕ P) × ℝ) :=
  List.ofFn fun i : Fin (bF e) =>
    (dgOut D e pa i, flagW D e (P := P) 0, 2 * Real.pi * 2 ^ (i : ℕ) / 2 ^ bF e / 2)

/-- The comparison program of Corollary D.2. -/
noncomputable abbrev dgP : List WExp :=
  dgProg (K₂ D e) (bF e) (q D e) ((Qn D e + 1) * (Qn D e + 1) * Bn e) ((Qn D e + 1) * Bn e)
    (bP e) (Qn D e + 1) (dd₀ D e)

/-- **The diagonal of the flag rotation in elementary gates.** -/
noncomputable def dgC (wd : ℝ → List OG) : ECirc (DgW D e ⊕ P) :=
  wordActC (dWd D e) (dgIn D e) (dgOut D e pa) (dgPad D e pa) (dgWork D e pa)
    (dgWork D e pa ⟨0, by unfold dG; omega⟩) (dgP D e) (dgO (K₂ D e) (bF e) (q D e))
    (ctwsC wd (dgList D e pa))

variable {D e}

omit [NeZero D] in
/-- The residue bits of the register. -/
theorem mW_eq (c : DCtl D e) :
    mW D e c = bitsNat (fun i : Fin (bF e) => c.2.2.1 (Fin.natAdd (K₂ D e) (Fin.natAdd (Kh D e) i))) :=
  rfl

omit [NeZero D] in
/-- The length of every record word: the field of its number if it is a code, the default
otherwise. -/
theorem dW_eq (c : DCtl D e) :
    dW D e c = if bitsNat (splitL c.2.2.1) < (Qn D e + 1) * (Qn D e + 1) * Bn e then
      bitsNat (splitL c.2.2.1) / Bn e % (Qn D e + 1) else dd₀ D e := by
  have hrec := rec_fits D e
  unfold dW dFld
  split_ifs with h
  · rw [(recDec_code hrec _ h).2.1]
  · have hb : ¬ bitsNat (natBits (K₂ D e) (2 ^ K₂ D e - 1)) <
        (Qn D e + 1) * (Qn D e + 1) * Bn e := by
      rw [bitsNat_natBits (by have := Nat.one_le_two_pow (n := K₂ D e); omega)]
      have := bitsNat_lt (splitL c.2.2.1)
      omega
    rw [recDec_noncode h hb]

omit [DecidableEq P] in
theorem dg_bits (y : RegG D e) (u : ℕ) (hu : u < K₂ D e + bF e + q D e) :
    bitsZ (fun i => (dgEnc D e P).enc y (dgIn D e i)) u =
      if h : u < K₂ D e then
        ((natBits (K₂ D e) (bitsNat (splitL y.1.2.2.1)) ⟨u, h⟩).val : ℤ)
      else if h' : u < K₂ D e + bF e then
        ((y.1.2.2.1 (Fin.natAdd (K₂ D e) (Fin.natAdd (Kh D e) ⟨u - K₂ D e, by omega⟩))).val : ℤ)
      else ((natBits (q D e) y.2.1.val ⟨u - (K₂ D e + bF e), by omega⟩).val : ℤ) := by
  rw [bitsZ, dite_eq_left hu]
  show (((dgEnc D e P).enc y (dgInF D e ⟨u, hu⟩)).val : ℤ) = _
  unfold dgInF
  by_cases h : u < K₂ D e
  · simp only [h, dite_true]
    rw [dg_rec, natBits_bitsNat]
    rfl
  · by_cases h' : u < K₂ D e + bF e
    · simp only [h, h', dite_true, dite_false]
      rw [dg_rec]
    · simp only [h, h', dite_false]
      rfl

/-- The controls: the residue bit when the offset is below the length. -/
noncomputable def dgCv (y : RegG D e) (i : Fin (bF e)) : ZMod 2 :=
  if (y.2.1 : ℕ) < dW D e y.1 then y.1.2.2.1 (Fin.natAdd (K₂ D e) (Fin.natAdd (Kh D e) i)) else 0

omit [DecidableEq P] in
/-- **The comparison program computes the controls.** -/
theorem dgBits (y : RegG D e) :
    ProgBits (dWd D e) (dgP D e) (dgO (K₂ D e) (bF e) (q D e))
      (fun i => (dgEnc D e P).enc y (dgIn D e i)) (dgCv y) := by
  set b := fun i => (dgEnc D e P).enc y (dgIn D e i) with hb
  have hrec := rec_fits D e
  have hQn : Qn D e = 2 ^ q D e := rfl
  have hBn : Bn e = 2 ^ bP e := rfl
  have hq := q_le_K₂ (D := D) (e := e)
  have hm : (Qn D e + 1) * Bn e ≤ 2 ^ K₂ D e := m_le_N.trans hrec
  have hd₀ : dd₀ D e ≤ 2 ^ q D e :=
    Nat.lt_succ_iff.1 (recDec (K₂ D e) (Qn D e) (Bn e) (natBits (K₂ D e) (2 ^ K₂ D e - 1))).2.1.2
  obtain ⟨hLets, h7⟩ := dgProg_spec hrec (by positivity) hm (by rw [hBn]) hq hd₀ (by omega)
    (bitsNat_lt (splitL y.1.2.2.1)) y.2.1.2 (bitsZ_bounds b)
    (fun j => by rw [zero_add, dg_bits y j (by have := j.2; omega), dite_eq_left j.2])
    (fun j => by
      rw [dg_bits y (K₂ D e + bF e + j) (by have := j.2; omega), dite_eq_right (by omega),
        dite_eq_right (by omega)]
      congr 3; ext; simp)
  refine ⟨hLets, fun i => ?_⟩
  have hi := i.2
  simp only [dgO]
  rw [h7 i, ← hBn, ← dW_eq]
  have hv : bitsZ b (K₂ D e + i) =
      ((y.1.2.2.1 (Fin.natAdd (K₂ D e) (Fin.natAdd (Kh D e) i))).val : ℤ) := by
    rw [dg_bits y (K₂ D e + i) (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    simp
  rw [hv]
  refine ⟨by rw [dgProg_len]; omega, by unfold dWd; omega, by split_ifs <;> positivity, ?_⟩
  unfold dgCv
  split_ifs with h
  · rw [Int.toNat_natCast, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  · rfl

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem flagW_zero : flagW D e (P := P) 0 = Sum.inl (Sum.inr (Sum.inr 0)) := rfl

/-- **The diagonal of the flag rotation of `prepG`**, within `2bη` for rotation words within
`η`. -/
theorem dgG_impl {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (dgEnc D e P) (ECirc.eval (dgC D e pa wd)) (GDg D e) (2 * η * bF e) := by
  have hinj : Function.Injective (Sum.elim (dgIn D e (P := P))
      (Sum.elim (dgPad D e pa) (dgWork D e pa))) := by
    rintro (i | i | i) (i' | i' | i') h
    · rw [(dgIn D e).injective h]
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, dgPad, dgWork, dgIn,
      Function.Embedding.coeFn_mk, dgInF] at h
    all_goals first | split_ifs at h | (simp at h; done) |
      (simp at h; rw [h])
  have hout : ∀ a j, Sum.elim (dgIn D e (P := P)) (Sum.elim (dgPad D e pa) (dgWork D e pa)) a ≠
      dgOut D e pa j := by
    rintro (i | i | i) j h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, dgPad, dgWork, dgIn, dgOut_apply,
        Function.Embedding.coeFn_mk, dgInF] at h
    · split_ifs at h
    all_goals simp at h
  have hG : 2 + 6 * dWd D e ^ 2 * letsSize (dgP D e) ≤ dG D e := by
    have := letsSize_dgProg (K₂ D e) (bF e) (q D e) ((Qn D e + 1) * (Qn D e + 1) * Bn e)
      ((Qn D e + 1) * Bn e) (bP e) (Qn D e + 1) (dd₀ D e)
    unfold dG
    have h6 : 6 * dWd D e ^ 2 * letsSize (dgP D e) ≤
        6 * dWd D e ^ 2 * (3 * K₂ D e + 3 * q D e + bF e + 40) := Nat.mul_le_mul_left _ this
    omega
  -- the encoding with the controls
  obtain ⟨E', hE'⟩ : ∃ E' : Enc (RegG D e) (DgW D e ⊕ P), ∀ y,
      E'.enc y = (wireLens (dgOut D e pa)).set ((dgEnc D e P).enc y) (dgCv y) :=
    ⟨(dgEnc D e P).mapSt (RCirc.perm (wordBenRC (dWd D e) (dgIn D e) (dgOut D e pa)
      (dgPad D e pa) (dgWork D e pa) (dgWork D e pa ⟨0, by unfold dG; omega⟩) (dgP D e)
      (dgO (K₂ D e) (bF e) (q D e)))),
      fun y => by
        show RCirc.perm _ _ = _
        rw [wordBenRC_spec (by unfold dWd; omega) hinj hout (dgProg_ok _ _ _ _ _ _ _ _) hG
          (fun p => rfl) (fun g => rfl) (dgBits y)]
        congr 1; funext j; rw [dgOut_apply, dg_pool, zero_add]⟩
  have hl : ∀ p ∈ dgList D e pa, p.1 ≠ p.2.1 := by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
    simp [dgOut_apply, flagW_zero]
  have hdiag := Impl.of_diag (E := E') (ctwsC_err hwd (dgList D e pa) hl)
  refine Impl.of_wordAct (by unfold dWd; omega) hinj hout (dgProg_ok _ _ _ _ _ _ _ _) hG
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) dgCv (fun y => dgBits y) hE' ?_
  have hlen : ((dgList D e pa).length : ℝ) = bF e := by simp [dgList]
  rw [hlen] at hdiag
  unfold GDg
  convert hdiag using 2
  funext y
  have hE'o : ∀ j, E'.enc y (dgOut D e pa j) = dgCv y j := fun j => by
    rw [hE', wireLens_set_tgt]
  have hE'f : E'.enc y (flagW D e (P := P) 0) = bz y.2.2 := by
    rw [hE', wireLens_set_of_not, flagW_zero, dg_flag_bz]
    intro j h
    rw [dgOut_apply, flagW_zero] at h
    exact absurd h (by simp)
  rw [crzD, dgList, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply, hE'o, hE'f]
  unfold dgCv
  by_cases h : (y.2.1 : ℕ) < dW D e y.1
  · simp only [h, ite_true]
    rw [αW, mW_eq, rz_bits]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    ring
  · simp only [h, ite_false, ite_true, Finset.prod_const_one]

end DgGate

/-! ### The controlled flag rotation and the attenuated preparation -/

section AGate

variable {D e : ℕ} [NeZero D]

open _root_.LinearQuerySynthesis.Dense

variable {P : Type*} [Fintype P] [DecidableEq P]

omit [NeZero D] in
theorem GDg_mem : GDg D e ∈ unitaryGroup _ ℂ :=
  diagonal_mem_unitaryGroup_of fun y => by
    split_ifs
    · exact star_rz_mul_self _ _
    · simp

omit [NeZero D] in
theorem GHh_mem : GHh D e ∈ unitaryGroup _ ℂ :=
  ctrl_mem_unitaryGroup fun _ => kronecker_mem_unitary (hadAt_mem _ _) (Submonoid.one_mem _)

omit [NeZero D] in
theorem GCr_mem : GCr D e ∈ unitaryGroup _ ℂ := ctrl_mem_unitaryGroup fun _ => crot_mem _ _ _

omit [NeZero D] in
theorem GA_mem : GA D e ∈ unitaryGroup _ ℂ := ctrl_mem_unitaryGroup fun _ => adGate_mem _ _ _ _

variable (pD : DgA D e ↪ P) (pX : XorA D e ↪ P)

/-- **The controlled flag rotation in elementary gates**: `(S H)†` on the flag, the diagonal,
`S H` on the flag. -/
noncomputable def crC (wd : ℝ → List OG) : ECirc (DgW D e ⊕ P) :=
  (onWs (fun _ : Fin 1 => owAdj wWord)).map (flagW D e) ++ dgC D e pD wd ++
    (onWs (fun _ : Fin 1 => wWord)).map (flagW D e)

/-- **The controlled flag rotation of `U`**, within `2bη`. -/
theorem crG_impl {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (dgEnc D e P) (crC pD wd).eval (GCr D e) (2 * η * bF e) := by
  have h1 := flagC_impl (D := D) (e := e) (P := P) (owAdj wWord)
  have h2 := dgG_impl pD hwd
  have h3 := flagC_impl (D := D) (e := e) (P := P) wWord
  have h12 := Impl.append h1 h2 (norm_le_one_of_mem_unitaryGroup (kron_flag_mem (tpow_word_mem _)))
  have h123 := Impl.append h12 h3 (norm_le_one_of_mem_unitaryGroup (Submonoid.mul_mem _ GDg_mem
    (kron_flag_mem (tpow_word_mem _))))
  unfold crC
  rw [GCr_eq, Matrix.mul_assoc]
  exact h123.mono (le_of_eq (by ring))

/-- **The attenuated preparation `A` in elementary gates**: the Hadamards on the low bits, then
the flag rotation. -/
noncomputable def aC (wd : ℝ → List OG) : ECirc (DgW D e ⊕ P) := hhC pX ++ crC pD wd

/-- **The attenuated preparation of `U`, controlled by the record**, within `2bη`. -/
theorem aG_impl {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (dgEnc D e P) (aC pD pX wd).eval (GA D e) (2 * η * bF e) := by
  have h := Impl.append (hhG_impl pX) (crG_impl pD hwd) (norm_le_one_of_mem_unitaryGroup GHh_mem)
  rw [GA_eq]
  exact h.mono (le_of_eq (by ring))

end AGate

end Elem

end LinearQuerySynthesis
