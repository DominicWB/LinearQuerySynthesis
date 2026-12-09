/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.DenseGates

/-!
# The record decoder and the offset subtraction of Corollary D.2

The gates of the interval preparation read the fields of the record word: `(l, d, k)` in mixed
radix `k + B d + (Q + 1) B l` for a code word (`recDec_code`), and one fixed record for every word
that is no code (`recDec_noncode`, the default of `Function.invFun`).

* `recEnum_val`, **`recDec_code`**, `recDec_noncode`, `lFld_eq`: the fields from the number of the
  word.
* `subProg`, **`subProg_spec`**: the let-program of the offset update `O ↦ O - l + 2^q` (forward)
  or `O + l` (inverse), with the left end `l` read from the record word (`divE`, the division by
  the constant `(Q + 1) B`).
* **`subG_impl`**: the subtraction gate `subPermg` of `prepG`, exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### The record fields -/

section Rec

variable {K₂ Q B : ℕ} [NeZero B]

omit [NeZero B] in
theorem recEnum_val (ρ : RecT Q B) :
    ((Enum.equiv ρ : Fin (Enum.card (RecT Q B))) : ℕ) =
      (ρ.2.2 : ℕ) + B * (ρ.2.1 : ℕ) + (Q + 1) * B * (ρ.1 : ℕ) := by
  obtain ⟨l, d, k⟩ := ρ
  rw [Enum.equiv_prod_val, Enum.equiv_prod_val]
  show (k : ℕ) + B * (d : ℕ) + (Q + 1) * B * (l : ℕ) = _
  rfl

/-- **The fields of a code word**: a word whose number `N` is below `(Q + 1)² B` decodes to
`(N / ((Q + 1) B), (N / B) mod (Q + 1), N mod B)`. -/
theorem recDec_code (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) (w : Fin K₂ → ZMod 2)
    (hw : bitsNat w < (Q + 1) * (Q + 1) * B) :
    ((recDec K₂ Q B w).1 : ℕ) = bitsNat w / ((Q + 1) * B) ∧
      ((recDec K₂ Q B w).2.1 : ℕ) = bitsNat w / B % (Q + 1) ∧
      ((recDec K₂ Q B w).2.2 : ℕ) = bitsNat w % B := by
  have hc : bitsNat w < Enum.card (RecT Q B) := by
    show bitsNat w < (Q + 1) * ((Q + 1) * B); rw [← mul_assoc]; exact hw
  set ρ : RecT Q B := Enum.equiv.symm ⟨bitsNat w, hc⟩ with hρ
  have hcode : recCode K₂ Q B ρ = w := by
    show natBits K₂ (Enum.equiv ρ : ℕ) = w
    rw [hρ, Equiv.apply_symm_apply]
    exact natBits_bitsNat w
  have hdec : recDec K₂ Q B w = ρ := by rw [← hcode, recDec_recCode hrec]
  have hv := recEnum_val ρ
  rw [hρ, Equiv.apply_symm_apply] at hv
  simp only at hv
  rw [hdec]
  have hk := ρ.2.2.2
  have hd := ρ.2.1.2
  have hB : 0 < B := NeZero.pos B
  refine ⟨?_, ?_, ?_⟩
  · rw [hv, show (ρ.2.2 : ℕ) + B * (ρ.2.1 : ℕ) + (Q + 1) * B * (ρ.1 : ℕ) =
      ((ρ.2.2 : ℕ) + B * (ρ.2.1 : ℕ)) + (Q + 1) * B * (ρ.1 : ℕ) from rfl,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by nlinarith), zero_add]
  · rw [hv, show (ρ.2.2 : ℕ) + B * (ρ.2.1 : ℕ) + (Q + 1) * B * (ρ.1 : ℕ) =
      (ρ.2.2 : ℕ) + B * ((ρ.2.1 : ℕ) + (Q + 1) * (ρ.1 : ℕ)) by ring,
      Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hk, zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hd]
  · rw [hv, show (ρ.2.2 : ℕ) + B * (ρ.2.1 : ℕ) + (Q + 1) * B * (ρ.1 : ℕ) =
      (ρ.2.2 : ℕ) + B * ((ρ.2.1 : ℕ) + (Q + 1) * (ρ.1 : ℕ)) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]

/-- **All words that are no code decode to the same record.** -/
theorem recDec_noncode {w w' : Fin K₂ → ZMod 2} (hw : ¬ bitsNat w < (Q + 1) * (Q + 1) * B)
    (hw' : ¬ bitsNat w' < (Q + 1) * (Q + 1) * B) : recDec K₂ Q B w = recDec K₂ Q B w' := by
  have hn : ∀ u : Fin K₂ → ZMod 2, ¬ bitsNat u < (Q + 1) * (Q + 1) * B →
      ¬ ∃ ρ, recCode K₂ Q B ρ = u := by
    rintro u hu ⟨ρ, hρ⟩
    apply hu
    have h1 : bitsNat u = (Enum.equiv ρ : ℕ) % 2 ^ K₂ := by
      rw [← hρ]
      show bitsNat (natBits K₂ (Enum.equiv ρ : ℕ)) = _
      simp [bitsNat, natBits]
    have h2 : ((Enum.equiv ρ : Fin (Enum.card (RecT Q B))) : ℕ) < (Q + 1) * (Q + 1) * B := by
      have := (Enum.equiv ρ).2
      rw [mul_assoc]; exact this
    rw [h1]
    exact lt_of_le_of_lt (Nat.mod_le _ _) h2
  unfold recDec
  rw [Function.invFun_neg (hn w hw), Function.invFun_neg (hn w' hw')]


/-- **The left end of any record word**: from its number for a code word, the fixed default
otherwise. -/
theorem lFld_eq (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) (w : Fin K₂ → ZMod 2) :
    lFld K₂ Q B w = if bitsNat w < (Q + 1) * (Q + 1) * B then bitsNat w / ((Q + 1) * B)
      else lFld K₂ Q B (natBits K₂ (2 ^ K₂ - 1)) := by
  split_ifs with h
  · exact (recDec_code hrec w h).1
  · have hb : ¬ bitsNat (natBits K₂ (2 ^ K₂ - 1)) < (Q + 1) * (Q + 1) * B := by
      rw [bitsNat_natBits (by have := Nat.one_le_two_pow (n := K₂); omega)]
      have := bitsNat_lt w
      omega
    rw [lFld, lFld, recDec_noncode h hb]

theorem lFld_le (w : Fin K₂ → ZMod 2) : lFld K₂ Q B w ≤ Q :=
  Nat.lt_succ_iff.1 (recDec K₂ Q B w).1.2

end Rec

/-! ### The offset update program -/

section SubProg

/-- **The offset update program** on the record word (`K` bits, variables `0, …, K - 1`) and the
offset (`q` bits, `K, …, K + q - 1`); with `n = K + q`, variable `n` is the number `R` of the record
word, `n + 1` the offset `O`, `n + 2` is `[R < N]`, `n + 3` is `R / m`, `n + 4` the left end
`L` (`R / m` for a code word, `l₀` otherwise) and `n + 5` the new offset `O - L + 2^q` (forward) or
`O + L` (inverse). -/
def subProg (K q N m l₀ : ℕ) (fwd : Bool) : List WExp :=
  [binExp K 0, binExp q K,
    .sub (.cst 0) (.sar (.sub (.var (K + q)) (.cst N)) K),
    WExp.divE (.var (K + q)) m 0 (K + K),
    .add (.mul (.var (K + q + 2)) (.var (K + q + 3)))
      (.mul (.sub (.cst 1) (.var (K + q + 2))) (.cst l₀)),
    if fwd then .add (.sub (.var (K + q + 1)) (.var (K + q + 4))) (.cst (2 ^ q))
    else .add (.var (K + q + 1)) (.var (K + q + 4))]

/-- The outputs: the record bits unchanged, then the bits of the new offset. -/
def subO (K q : ℕ) (j : Fin (K + q)) : ℕ × ℕ :=
  if (j : ℕ) < K then ((j : ℕ), 0) else (K + q + 5, (j : ℕ) - K)

theorem subProg_ok (K q N m l₀ : ℕ) (fwd : Bool) : LetsOK (subProg K q N m l₀ fwd) (K + q) := by
  refine letsOK_cons (binExp_varsLt (by omega)) (letsOK_cons (binExp_varsLt (by omega))
    (letsOK_cons ?_ (letsOK_cons (WExp.varsLt_divE (show WExp.VarsLt (K + q + 1 + 1 + 1)
      (.var (K + q)) by show K + q < _; omega) _ _ _) (letsOK_cons ?_ (letsOK_cons ?_
      (letsOK_nil _))))))
  · simp only [WExp.VarsLt, true_and, and_true]; omega
  · simp only [WExp.VarsLt, true_and, and_true]; omega
  · cases fwd <;> simp only [WExp.VarsLt, and_true, Bool.false_eq_true, ite_false,
      ite_true] <;> omega

theorem letsSize_subProg (K q N m l₀ : ℕ) (fwd : Bool) :
    letsSize (subProg K q N m l₀ fwd) ≤ 3 * K + 3 * q + 30 := by
  cases fwd <;> simp only [letsSize, subProg, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, WExp.size, binExp_size, WExp.size_divE, Bool.false_eq_true, ite_false, ite_true] <;>
    omega

theorem inRange_sub_iff (K : ℕ) {x : ℤ} :
    InRange (3 * K + 4) x ↔ -(8 * 2 ^ (3 * K)) ≤ x ∧ x < 8 * 2 ^ (3 * K) := by
  have : (2 : ℤ) ^ (3 * K + 4 - 1) = 8 * 2 ^ (3 * K) := by
    rw [show 3 * K + 4 - 1 = 3 * K + 3 by omega, pow_add]; ring
  rw [InRange, this]

/-- **The offset update program is in range and computes the new offset.** -/
theorem subProg_spec {K q N m l₀ : ℕ} (fwd : Bool) (hN : N ≤ 2 ^ K) (hm : 0 < m)
    (hmK : m ≤ 2 ^ K) (hqK : q ≤ K) (hl₀ : l₀ ≤ 2 ^ q) {v : ℕ → ℤ} {R O : ℕ} (hR : R < 2 ^ K)
    (hO : O < 2 ^ q) (hlc : R < N → R / m ≤ 2 ^ q) (h01 : ∀ j, 0 ≤ v j ∧ v j ≤ 1)
    (hRb : ∀ j : Fin K, v (0 + j) = ((natBits K R j).val : ℤ))
    (hOb : ∀ j : Fin q, v (K + j) = ((natBits q O j).val : ℤ)) :
    LetsIn (3 * K + 4) (subProg K q N m l₀ fwd) v (K + q) ∧
      letsEval (subProg K q N m l₀ fwd) v (K + q) (K + q + 5) =
        if fwd then (O : ℤ) - ((if R < N then R / m else l₀ : ℕ) : ℤ) + 2 ^ q
        else (O : ℤ) + ((if R < N then R / m else l₀ : ℕ) : ℤ) := by
  set F := letsEval (subProg K q N m l₀ fwd) v (K + q) with hF
  have hok := subProg_ok K q N m l₀ fwd
  have hlen : (subProg K q N m l₀ fwd).length = 6 := rfl
  have hlt : ∀ u < K + q, F u = v u := fun u hu => letsEval_lt _ _ _ hu
  have hfix : ∀ j (hj : j < 6), F (K + q + j) =
      ((subProg K q N m l₀ fwd)[j]'(by rw [hlen]; exact hj)).eval F :=
    fun j hj => letsEval_fix _ _ _ hok j _
  have hpK : (0 : ℤ) < 2 ^ K := by positivity
  have hqK' : (2 : ℤ) ^ q ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hqK
  have hK3 : (2 : ℤ) ^ K ≤ 2 ^ (3 * K) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hRz : (R : ℤ) < 2 ^ K := by exact_mod_cast hR
  have hOz : (O : ℤ) < 2 ^ q := by exact_mod_cast hO
  have hNz : (N : ℤ) ≤ 2 ^ K := by exact_mod_cast hN
  have hl₀z : (l₀ : ℤ) ≤ 2 ^ q := by exact_mod_cast hl₀
  -- the magic constant
  have hgle : (2 ^ (K + K) + m - 1) / m ≤ 2 ^ (K + K) := by
    apply Nat.div_le_of_le_mul
    have hT := Nat.one_le_two_pow (n := K + K)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [show 2 ^ (K + K) + (m' + 1) - 1 = 2 ^ (K + K) + m' by omega]
    nlinarith
  have hprod : (R : ℤ) * (((2 ^ (K + K) + m - 1) / m : ℕ) : ℤ) < 2 ^ (3 * K) := by
    have h1 : (R : ℤ) * (((2 ^ (K + K) + m - 1) / m : ℕ) : ℤ) ≤ R * 2 ^ (K + K) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hgle) (by positivity)
    have h2 : (R : ℤ) * 2 ^ (K + K) < 2 ^ K * 2 ^ (K + K) :=
      mul_lt_mul_of_pos_right hRz (by positivity)
    have h3 : (2 : ℤ) ^ K * 2 ^ (K + K) = 2 ^ (3 * K) := by rw [← pow_add]; congr 1; ring
    linarith
  have hgz : (((2 ^ (K + K) + m - 1) / m : ℕ) : ℤ) ≤ 2 ^ (K + K) := by exact_mod_cast hgle
  have hKK : (2 : ℤ) ^ (K + K) ≤ 2 ^ (3 * K) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsar : (R : ℤ) * (((2 ^ (K + K) + m - 1) / m : ℕ) : ℤ) / 2 ^ (K + K) = ((R / m : ℕ) : ℤ) := by
    have := WExp.magic_div hm hR (show m * 2 ^ K ≤ 2 ^ (K + K) by
      rw [pow_add]; exact Nat.mul_le_mul_right _ hmK)
    rw [← this]; push_cast; rfl
  have hRm : R / m ≤ R := Nat.div_le_self R m
  have hRm0 : (0 : ℤ) ≤ ((R / m : ℕ) : ℤ) := by positivity
  have hg0 : (0 : ℤ) ≤ (((2 ^ (K + K) + m - 1) / m : ℕ) : ℤ) := by positivity
  have hprod0 : (0 : ℤ) ≤ (R : ℤ) * (((2 ^ (K + K) + m - 1) / m : ℕ) : ℤ) := by positivity
  -- the values
  have e0 : F (K + q) = R := by
    have h := hfix 0 (by omega)
    simp only [add_zero] at h
    rw [h]
    exact binExp_eval hR fun j => by rw [hlt (0 + j) (by have := j.2; omega)]; exact hRb j
  have e1 : F (K + q + 1) = O := by
    have h := hfix 1 (by omega)
    rw [h]
    exact binExp_eval hO fun j => by rw [hlt (K + j) (by have := j.2; omega)]; exact hOb j
  have hdc : ((R : ℤ) - N) / 2 ^ K = if R < N then -1 else 0 := by
    split_ifs with h
    · exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have e2 : F (K + q + 2) = if R < N then 1 else 0 := by
    have h := hfix 2 (by omega)
    rw [h]
    show 0 - (F (K + q) - N) / 2 ^ K = _
    rw [e0, hdc]
    split_ifs <;> simp
  have e3 : F (K + q + 3) = ((R / m : ℕ) : ℤ) := by
    have h := hfix 3 (by omega)
    rw [h]
    show (WExp.divE (.var (K + q)) m 0 (K + K)).eval F = _
    rw [WExp.eval_divE F (.var (K + q)) hm (Q := K) (by simp [WExp.eval, e0])
      (by simp [WExp.eval, e0]; exact hRz)
      (by rw [pow_add]; exact Nat.mul_le_mul_right _ hmK)]
    simp only [WExp.eval, e0]
    push_cast; rfl
  have e4 : F (K + q + 4) = ((if R < N then R / m else l₀ : ℕ) : ℤ) := by
    have h := hfix 4 (by omega)
    rw [h]
    show F (K + q + 2) * F (K + q + 3) + (1 - F (K + q + 2)) * l₀ = _
    rw [e2, e3]
    split_ifs <;> simp
  have e5 : F (K + q + 5) = if fwd then F (K + q + 1) - F (K + q + 4) + 2 ^ q
      else F (K + q + 1) + F (K + q + 4) := by
    have h := hfix 5 (by omega)
    rw [h]
    cases fwd <;> rfl
  have hcase : (R < N ∧ F (K + q + 2) = 1) ∨ (¬ R < N ∧ F (K + q + 2) = 0) := by
    rw [e2]; by_cases h : R < N
    · exact Or.inl ⟨h, ite_eq_left h⟩
    · exact Or.inr ⟨h, ite_eq_right h⟩
  have a0 : ((subProg K q N m l₀ fwd)[0]'(by rw [hlen]; omega)).AllIn (3 * K + 4) F :=
    WExp.allIn_congr (binExp_varsLt (by omega : 0 + K ≤ K + q)) (fun u hu => (hlt u hu).symm)
      (binExp_allIn (by omega) hR h01 hRb)
  have a1 : ((subProg K q N m l₀ fwd)[1]'(by rw [hlen]; omega)).AllIn (3 * K + 4) F :=
    WExp.allIn_congr (binExp_varsLt (by omega : K + q ≤ K + q)) (fun u hu => (hlt u hu).symm)
      (binExp_allIn (by omega) hO h01 hOb)
  refine ⟨LetsIn_of_fix _ _ _ _ hok fun j hj => ?_, ?_⟩
  · rw [← hF]
    rw [hlen] at hj
    interval_cases j
    · exact a0
    · exact a1
    · simp only [subProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn,
        WExp.eval, inRange_sub_iff, e0, hdc]
      split_ifs <;> omega
    · simp only [subProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.divE, WExp.AllIn,
        WExp.eval, inRange_sub_iff, e0, Nat.zero_mul, Nat.cast_zero, add_zero, sub_zero, hsar]
      have : ((R / m : ℕ) : ℤ) ≤ R := by exact_mod_cast hRm
      omega
    · rcases hcase with ⟨hRN, hc⟩ | ⟨hRN, hc⟩
      · have := hlc hRN
        have : ((R / m : ℕ) : ℤ) ≤ 2 ^ q := by exact_mod_cast this
        simp only [subProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn,
          WExp.eval, inRange_sub_iff, hc, e3]
        omega
      · simp only [subProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn,
          WExp.eval, inRange_sub_iff, hc, e3]
        have : ((R / m : ℕ) : ℤ) ≤ R := by exact_mod_cast hRm
        omega
    · have hL : ((if R < N then R / m else l₀ : ℕ) : ℤ) ≤ 2 ^ q := by
        split_ifs with h
        · exact_mod_cast hlc h
        · exact hl₀z
      have hL0 : (0 : ℤ) ≤ ((if R < N then R / m else l₀ : ℕ) : ℤ) := by positivity
      cases fwd <;> simp only [subProg, List.getElem_cons_succ, List.getElem_cons_zero,
        WExp.AllIn, WExp.eval, inRange_sub_iff, e1, e4, Bool.false_eq_true, ite_false,
        ite_true] <;> omega
  · rw [e5, e1, e4]

end SubProg

/-! ### The offset subtraction of Corollary D.2 -/

section SubGate

variable (D e : ℕ) [NeZero D]

open _root_.LinearQuerySynthesis.Dense

/-- The left end of the record word of the register. -/
noncomputable abbrev dLF (w : Fin (K₂ D e + Kx D e) → ZMod 2) : ℕ :=
  lFld (K₂ D e) (Qn D e) (Bn e) (splitL w)

/-- The default left end. -/
noncomputable abbrev dl₀ : ℕ := lFld (K₂ D e) (Qn D e) (Bn e) (natBits (K₂ D e) (2 ^ K₂ D e - 1))

/-- The width of the offset update program. -/
abbrev subWd : ℕ := 3 * K₂ D e + 4

/-- The number of work wires of the offset update. -/
def subG : ℕ := 2 + 6 * subWd D e ^ 2 * (3 * K₂ D e + 3 * q D e + 30)

omit [NeZero D] in
theorem subG_pos : 0 < subG D e := by unfold subG; omega

/-- The ancillas of the offset update. -/
abbrev SubA := Fin (K₂ D e + q D e) ⊕ ((Fin (K₂ D e + q D e) × Fin (subWd D e - 1)) ⊕ Fin (subG D e))

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The bits read and written: the record part of the record word, then the offset. -/
def subInF (j : Fin (K₂ D e + q D e)) : DgW D e ⊕ P :=
  if h : (j : ℕ) < K₂ D e then
    Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Fin.castAdd (Kx D e) ⟨j, h⟩)))))
  else Sum.inl (Sum.inr (Sum.inl ⟨j - K₂ D e, by omega⟩))

omit [DecidableEq P] [Fintype P] [NeZero D] in
theorem subInF_inj : Function.Injective (subInF D e (P := P)) := by
  intro j j' h
  have := j.2
  have := j'.2
  unfold subInF at h
  split_ifs at h <;> simp [Fin.ext_iff] at h <;> ext <;> omega

/-- The bits read and written. -/
def subIn : Fin (K₂ D e + q D e) ↪ DgW D e ⊕ P := ⟨subInF D e, subInF_inj D e⟩

variable (pa : SubA D e ↪ P)

/-- **The offset subtraction circuit.** -/
noncomputable def subRC : RCirc (DgW D e ⊕ P) :=
  wordPermRC (subWd D e) (subIn D e)
    ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩
    (fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))) (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, subG_pos D e⟩))))
    (subProg (K₂ D e) (q D e) ((Qn D e + 1) * (Qn D e + 1) * Bn e) ((Qn D e + 1) * Bn e)
      (dl₀ D e) true)
    (subProg (K₂ D e) (q D e) ((Qn D e + 1) * (Qn D e + 1) * Bn e) ((Qn D e + 1) * Bn e)
      (dl₀ D e) false)
    (subO (K₂ D e) (q D e)) (subO (K₂ D e) (q D e))

/-- The offset subtraction in elementary gates. -/
noncomputable def subC : ECirc (DgW D e ⊕ P) := RCirc.lower (subRC D e pa)

variable {D e}

omit [Fintype P] [DecidableEq P] [NeZero D] in
theorem subIn_lo {j : Fin (K₂ D e + q D e)} (h : (j : ℕ) < K₂ D e) :
    subIn D e (P := P) j =
      Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Fin.castAdd (Kx D e) ⟨j, h⟩))))) := by
  show subInF D e j = _
  rw [subInF, dite_eq_left h]

omit [Fintype P] [DecidableEq P] [NeZero D] in
theorem subIn_hi {j : Fin (K₂ D e + q D e)} (h : ¬ (j : ℕ) < K₂ D e) :
    subIn D e (P := P) j = Sum.inl (Sum.inr (Sum.inl ⟨j - K₂ D e, by omega⟩)) := by
  show subInF D e j = _
  rw [subInF, dite_eq_right h]

omit [DecidableEq P] in
theorem sub_bits (y : RegG D e) (u : ℕ) (hu : u < K₂ D e + q D e) :
    bitsZ (fun i => (dgEnc D e P).enc y (subIn D e i)) u =
      if h : u < K₂ D e then ((natBits (K₂ D e) (bitsNat (splitL y.1.2.2.1)) ⟨u, h⟩).val : ℤ)
      else ((natBits (q D e) y.2.1.val ⟨u - K₂ D e, by omega⟩).val : ℤ) := by
  rw [bitsZ, dite_eq_left hu]
  by_cases h : u < K₂ D e
  · rw [dite_eq_left h]
    show (((dgEnc D e P).enc y (subIn D e ⟨u, hu⟩)).val : ℤ) = _
    rw [subIn_lo (show ((⟨u, hu⟩ : Fin _) : ℕ) < K₂ D e from h), dg_rec, natBits_bitsNat]
    rfl
  · rw [dite_eq_right h]
    show (((dgEnc D e P).enc y (subIn D e ⟨u, hu⟩)).val : ℤ) = _
    rw [subIn_hi (show ¬ ((⟨u, hu⟩ : Fin _) : ℕ) < K₂ D e from h)]
    rfl

omit [NeZero D] in
theorem q_le_K₂ : q D e ≤ K₂ D e := by unfold K₂; omega

omit [NeZero D] in
theorem m_le_N : (Qn D e + 1) * Bn e ≤ (Qn D e + 1) * (Qn D e + 1) * Bn e := by
  rw [mul_comm (Qn D e + 1) (Qn D e + 1), mul_assoc]
  exact Nat.le_mul_of_pos_left _ (by omega)

omit [DecidableEq P] in
/-- **The offset update program computes the bits of an updated register**: of `y'` with the
record and flag of `y` and the offset `O - L mod Q` (forward) or `O + L mod Q` (inverse). -/
theorem subBits (fwd : Bool) (y y' : RegG D e) (h1 : y'.1 = y.1)
    (hoff : (y'.2.1 : ℕ) = (if fwd then y.2.1.val + Qn D e - dLF D e y.1.2.2.1
      else y.2.1.val + dLF D e y.1.2.2.1) % Qn D e) :
    ProgBits (subWd D e)
      (subProg (K₂ D e) (q D e) ((Qn D e + 1) * (Qn D e + 1) * Bn e) ((Qn D e + 1) * Bn e)
        (dl₀ D e) fwd) (subO (K₂ D e) (q D e))
      (fun i => (dgEnc D e P).enc y (subIn D e i))
      (fun i => (dgEnc D e P).enc y' (subIn D e i)) := by
  set b := fun i => (dgEnc D e P).enc y (subIn D e i) with hb
  set R := bitsNat (splitL y.1.2.2.1) with hR
  have hRlt : R < 2 ^ K₂ D e := bitsNat_lt (splitL y.1.2.2.1)
  have hQn : Qn D e = 2 ^ q D e := rfl
  have hO := y.2.1.2
  have hrec := rec_fits D e
  have hLF : dLF D e y.1.2.2.1 = if R < (Qn D e + 1) * (Qn D e + 1) * Bn e
      then R / ((Qn D e + 1) * Bn e) else dl₀ D e := lFld_eq hrec _
  obtain ⟨hLets, h5⟩ := subProg_spec fwd hrec (by positivity) (m_le_N.trans hrec) q_le_K₂
    (lFld_le (Q := Qn D e) (B := Bn e) _) hRlt hO
    (fun hRN => by
      have : R / ((Qn D e + 1) * Bn e) < Qn D e + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        calc R < (Qn D e + 1) * (Qn D e + 1) * Bn e := hRN
          _ = (Qn D e + 1) * ((Qn D e + 1) * Bn e) := by ring
      omega)
    (bitsZ_bounds b)
    (fun j => by rw [zero_add, sub_bits y j (by have := j.2; omega), dite_eq_left j.2])
    (fun j => by
      rw [sub_bits y (K₂ D e + j) (by have := j.2; omega),
        dite_eq_right (show ¬ K₂ D e + (j : ℕ) < K₂ D e by omega)]
      congr 3; ext; simp)
  have hlen : (subProg (K₂ D e) (q D e) ((Qn D e + 1) * (Qn D e + 1) * Bn e)
      ((Qn D e + 1) * Bn e) (dl₀ D e) fwd).length = 6 := rfl
  refine ⟨hLets, fun j => ?_⟩
  have hj := j.2
  by_cases h : (j : ℕ) < K₂ D e
  · have hO' : subO (K₂ D e) (q D e) j = ((j : ℕ), 0) := by rw [subO, ite_eq_left h]
    rw [hO']
    have hv := letsEval_lt (subProg (K₂ D e) (q D e) ((Qn D e + 1) * (Qn D e + 1) * Bn e)
      ((Qn D e + 1) * Bn e) (dl₀ D e) fwd) (bitsZ b) (K₂ D e + q D e)
      (show (j : ℕ) < K₂ D e + q D e from hj)
    rw [hv, sub_bits y j hj, dite_eq_left h]
    refine ⟨by rw [hlen]; omega, by unfold subWd; omega, by positivity, ?_⟩
    rw [Int.toNat_natCast, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    show _ = ((dgEnc D e P).enc y' (subIn D e j)).val
    rw [subIn_lo h, dg_rec, h1, natBits_bitsNat]
    rfl
  · have hO' : subO (K₂ D e) (q D e) j = (K₂ D e + q D e + 5, (j : ℕ) - K₂ D e) := by
      rw [subO, ite_eq_right h]
    rw [hO', h5]
    have hL : (if R < (Qn D e + 1) * (Qn D e + 1) * Bn e then R / ((Qn D e + 1) * Bn e)
        else dl₀ D e) ≤ Qn D e := by rw [← hLF]; exact lFld_le _
    have hval : (if fwd then (y.2.1.val : ℤ) - ((if R < (Qn D e + 1) * (Qn D e + 1) * Bn e then
        R / ((Qn D e + 1) * Bn e) else dl₀ D e : ℕ) : ℤ) + 2 ^ q D e
        else (y.2.1.val : ℤ) + ((if R < (Qn D e + 1) * (Qn D e + 1) * Bn e then
        R / ((Qn D e + 1) * Bn e) else dl₀ D e : ℕ) : ℤ)) =
        ((if fwd then y.2.1.val + Qn D e - dLF D e y.1.2.2.1
          else y.2.1.val + dLF D e y.1.2.2.1 : ℕ) : ℤ) := by
      rw [hLF]
      cases fwd
      · simp
      · simp only [ite_true]
        rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hval]
    refine ⟨by rw [hlen]; omega, by unfold subWd; have := q_le_K₂ (D := D) (e := e); omega,
      by positivity, ?_⟩
    rw [Int.toNat_natCast]
    show _ = ((dgEnc D e P).enc y' (subIn D e j)).val
    rw [subIn_hi h, dg_off, natBits_apply, Nat.mod_eq_of_lt y'.2.1.2, hoff,
      bit_mod_pow _ (show (j : ℕ) - K₂ D e < q D e by omega)]

omit [NeZero D] in
theorem subPermg_off (y : RegG D e) :
    ((subPermg (Tg := Fin D) (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e) (dLF D e) y).2.1 :
      ℕ) = (y.2.1.val + Qn D e - dLF D e y.1.2.2.1) % Qn D e := by
  show ((y.2.1 - Fin.ofNat (Qn D e) (dLF D e y.1.2.2.1) : Fin (Qn D e)) : ℕ) = _
  have hL : dLF D e y.1.2.2.1 ≤ Qn D e := lFld_le _
  obtain ⟨L, hLd⟩ : ∃ L, L = dLF D e y.1.2.2.1 := ⟨_, rfl⟩
  rw [← hLd] at hL ⊢
  rw [Fin.sub_def]
  simp only [Fin.val_ofNat]
  rcases Nat.lt_or_ge L (Qn D e) with h | h
  · rw [Nat.mod_eq_of_lt h]
    congr 1; omega
  · have he : L = Qn D e := le_antisymm hL h
    rw [he, Nat.mod_self, Nat.sub_zero, Nat.add_sub_cancel, Nat.add_mod_left]

/-- **The offset subtraction of `prepG`, exactly.** -/
theorem subG_impl : Impl (dgEnc D e P) (ECirc.eval (subC D e pa))
    (permMat (subPermg (Tg := Fin D) (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e)
      (dLF D e))) 0 := by
  have hl : ∀ j, ∃ g, subIn D e (P := P) j = Sum.inl g := fun j => by
    by_cases h1 : (j : ℕ) < K₂ D e
    · exact ⟨_, subIn_lo h1⟩
    · exact ⟨_, subIn_hi h1⟩
  have hinj : Function.Injective (Sum.elim (subIn D e (P := P))
      (Sum.elim (⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩ :
        Fin (K₂ D e + q D e) ↪ DgW D e ⊕ P)
        (Sum.elim (fun p => (Sum.inr (pa (Sum.inr (Sum.inl p))) : DgW D e ⊕ P))
          (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))))) := by
    rintro (i | i | i | i) (i' | i' | i' | i') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(subIn D e).injective h]
    all_goals first
      | (obtain ⟨g, hg⟩ := hl i; rw [hg] at h; exact absurd h (by simp))
      | (obtain ⟨g, hg⟩ := hl i'; rw [hg] at h; exact absurd h (by simp))
      | (have := pa.injective (Sum.inr_injective h); simp at this; try rw [this])
  have hG : ∀ fwd : Bool, 2 + 6 * subWd D e ^ 2 * letsSize (subProg (K₂ D e) (q D e)
      ((Qn D e + 1) * (Qn D e + 1) * Bn e) ((Qn D e + 1) * Bn e) (dl₀ D e) fwd) ≤ subG D e :=
    fun fwd => by
      have := letsSize_subProg (K₂ D e) (q D e) ((Qn D e + 1) * (Qn D e + 1) * Bn e)
        ((Qn D e + 1) * Bn e) (dl₀ D e) fwd
      unfold subG
      have h6 : 6 * subWd D e ^ 2 * letsSize (subProg (K₂ D e) (q D e)
          ((Qn D e + 1) * (Qn D e + 1) * Bn e) ((Qn D e + 1) * Bn e) (dl₀ D e) fwd) ≤
          6 * subWd D e ^ 2 * (3 * K₂ D e + 3 * q D e + 30) := Nat.mul_le_mul_left _ this
      omega
  unfold subC subRC
  refine Impl.of_wordPerm (by unfold subWd; omega) hinj (subProg_ok _ _ _ _ _ _)
    (subProg_ok _ _ _ _ _ _) (hG true) (hG false) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun y w hw => ?_) (fun y => subBits true y _ rfl (subPermg_off y))
    (fun y => ?_)
  · rcases w with (((j | j | j | j) | (j | j)) | p)
    · rfl
    · rfl
    · rfl
    · rfl
    · refine absurd ?_ (hw ⟨K₂ D e + j, by omega⟩)
      rw [subIn_hi (by simp)]
      congr 3; ext; simp
    · rfl
    · rfl
  · refine subBits false _ y rfl ?_
    have h2 : (subPermg (Tg := Fin D) (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e)
        (dLF D e) y).1 = y.1 := rfl
    simp only [ite_false, Bool.false_eq_true]
    rw [h2]
    show y.2.1.val = ((y.2.1 - Fin.ofNat (Qn D e) (dLF D e y.1.2.2.1) : Fin (Qn D e)).val +
      dLF D e y.1.2.2.1) % Qn D e
    have h3 := congrArg Fin.val (sub_add_cancel y.2.1 (Fin.ofNat (Qn D e) (dLF D e y.1.2.2.1)))
    rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod] at h3
    exact h3.symm

end SubGate

end Elem

end LinearQuerySynthesis
