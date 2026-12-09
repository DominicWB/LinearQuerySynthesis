/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.LinPort

/-!
# The degree test with a linear number of gates

The degree test of `Elem/DegTest.lean` on one word `V = z + 2^k m + 2^(k + mb) f` of the grid
coordinate `z`, the degree `m` and the flag `f`, of width `k + mb + 4`: the fields by shifts, the
input degree `d = (-z) mod 2^k`, the test `[d ≤ L]`, the new degree `(m + σ [d ≤ L] d) mod (L + 1)`
by two selected corrections and the new flag by a selection. It uses `117 (k + mb + 4)` gates.

* `ldtProg`, `ldtO`, **`ldtProg_spec`**.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace LX

open SLC Elem

/-- **The linear degree-test program** on the word `V` (variable `0`): `1` is `m + 2^mb f`, `3` is
`z`, `4` is `f`, `6` is `m`, `10` is `d`, `11` is `[d ≤ L]`, `12` is `0`, `13` is `[d ≤ L] d`,
`14` is `m ± [d ≤ L] d`, `15`, `16` its wraps below `0` and above `L`, `20` the new degree, `22`
the new flag. -/
def ldtProg (k mb L : ℕ) (σ : ℤ) : List LE :=
  [.e (.sar (.var 0) k), .shl 1 k, .e (.sub (.var 0) (.var 2)),
    .e (.sar (.var 1) mb), .shl 4 mb, .e (.sub (.var 1) (.var 5)),
    .e (.sub (.cst (2 ^ k)) (.var 3)), .e (.sar (.var 7) k), .shl 8 k,
    .e (.sub (.var 7) (.var 9)),
    .e (.add (.cst 1) (.sar (.sub (.cst L) (.var 10)) (k + mb + 1))),
    .e (.cst 0), .sel 11 10 12,
    .e (if σ = 1 then .add (.var 6) (.var 13) else .sub (.var 6) (.var 13)),
    .e (.sub (.cst 0) (.sar (.var 14) (k + mb + 1))),
    .e (.add (.cst 1) (.sar (.sub (.var 14) (.cst (L + 1))) (k + mb + 1))),
    .e (.cst (L + 1)), .sel 15 17 12, .sel 16 17 12,
    .e (.sub (.add (.var 14) (.var 18)) (.var 19)),
    .e (.sub (.cst 1) (.var 4)), .sel 11 4 21]

/-- The outputs: the grid bits are bits of the input word, the degree bits are bits of variable
`20`, the flag is variable `22`. -/
def ldtO (k mb : ℕ) (q : Fin (1 * (k + mb + 1))) : ℕ × ℕ :=
  if (q : ℕ) < k then (0, (q : ℕ)) else if (q : ℕ) < k + mb then (20, (q : ℕ) - k) else (22, 0)

theorem ldtProg_length (k mb L : ℕ) (σ : ℤ) : (ldtProg k mb L σ).length = 22 := rfl

theorem ldtProg_ok (k mb L : ℕ) (σ : ℤ) : LLetsOK (ldtProg k mb L σ) 1 := by
  refine lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_
    (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_
    (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_
    (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_
    (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_nil _))))))))))))))))))))))
  all_goals try (split_ifs)
  all_goals simp only [LE.VarsLt, WExp.VarsLt, true_and, and_true]
  all_goals omega

theorem lletsCost_ldtProg (k mb L W : ℕ) (σ : ℤ) : lletsCost W (ldtProg k mb L σ) ≤ 117 * W := by
  simp only [lletsCost, ldtProg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    LE.cost, wcostE]
  split_ifs <;> simp only [wcostE] <;> omega

set_option maxHeartbeats 1000000 in
/-- **The linear degree-test program is in range and computes the new degree and the new flag.** -/
theorem ldtProg_spec {k mb L : ℕ} {σ : ℤ} (hσ : σ = -1 ∨ σ = 1) (hmb : L + 1 ≤ 2 ^ mb)
    (b : Fin (1 * (k + mb + 1)) → ZMod 2) {z m f : ℕ} (hz : z < 2 ^ k) (hm : m ≤ L) (hf : f ≤ 1)
    (hV : wordsZ b 0 = ((z + 2 ^ k * m + 2 ^ (k + mb) * f : ℕ) : ℤ)) :
    LLetsIn (k + mb + 4) (ldtProg k mb L σ) (wordsZ b) 1 ∧
      lletsEval (ldtProg k mb L σ) (wordsZ b) 1 20 =
        ((m : ℤ) + σ * (if (2 ^ k - z) % 2 ^ k ≤ L then (((2 ^ k - z) % 2 ^ k : ℕ) : ℤ) else 0))
          % ((L : ℤ) + 1) ∧
      lletsEval (ldtProg k mb L σ) (wordsZ b) 1 22 =
        if (2 ^ k - z) % 2 ^ k ≤ L then (f : ℤ) else 1 - f := by
  obtain ⟨F, hF⟩ : ∃ F, lletsEval (ldtProg k mb L σ) (wordsZ b) 1 = F := ⟨_, rfl⟩
  have hok := ldtProg_ok k mb L σ
  have hfix : ∀ j (hj : j < 22), F (1 + j) =
      ((ldtProg k mb L σ)[j]'(by rw [ldtProg_length]; omega)).eval F :=
    fun j hj => by rw [← hF]; exact lletsEval_fix _ _ _ hok j _
  -- powers as atoms
  have pk : (0 : ℤ) < 2 ^ k := by positivity
  have pm : (0 : ℤ) < 2 ^ mb := by positivity
  have hmbz : (L : ℤ) + 1 ≤ 2 ^ mb := by exact_mod_cast hmb
  have hzz : (z : ℤ) < 2 ^ k := by exact_mod_cast hz
  have hmz : (m : ℤ) ≤ L := by exact_mod_cast hm
  have hfz : (f : ℤ) ≤ 1 := by exact_mod_cast hf
  have hm2 : (m : ℤ) < 2 ^ mb := by omega
  have hkm : (2 : ℤ) ^ (k + mb) = 2 ^ k * 2 ^ mb := pow_add _ _ _
  have hkm1 : (2 : ℤ) ^ (k + mb + 1) = 2 * (2 ^ k * 2 ^ mb) := by rw [pow_succ, hkm]; ring
  have f0 : F 0 = z + 2 ^ k * (m + 2 ^ mb * f) := by
    rw [← hF, lletsEval_lt _ _ _ (by norm_num), hV]; push_cast; rw [hkm]; ring
  have q1 : F 0 / 2 ^ k = m + 2 ^ mb * f := by
    rw [f0, Int.add_mul_ediv_left _ _ pk.ne', Int.ediv_eq_zero_of_lt (by positivity) hzz,
      zero_add]
  have f1 : F 1 = m + 2 ^ mb * f := by rw [hfix 0 (by omega)]; exact q1
  have f2 : F 2 = (m + 2 ^ mb * f) * 2 ^ k := by
    rw [hfix 1 (by omega)]; show F 1 * 2 ^ k = _; rw [f1]
  have f3 : F 3 = z := by
    rw [hfix 2 (by omega)]; show F 0 - F 2 = _; rw [f0, f2]; ring
  have q4 : F 1 / 2 ^ mb = f := by
    rw [f1, Int.add_mul_ediv_left _ _ pm.ne', Int.ediv_eq_zero_of_lt (by positivity) hm2,
      zero_add]
  have f4 : F 4 = f := by rw [hfix 3 (by omega)]; exact q4
  have f5 : F 5 = f * 2 ^ mb := by
    rw [hfix 4 (by omega)]; show F 4 * 2 ^ mb = _; rw [f4]
  have f6 : F 6 = m := by
    rw [hfix 5 (by omega)]; show F 1 - F 5 = _; rw [f1, f5]; ring
  have f7 : F 7 = 2 ^ k - z := by
    rw [hfix 6 (by omega)]; show 2 ^ k - F 3 = _; rw [f3]
  have q8 : ((2 : ℤ) ^ k - z) / 2 ^ k = if z = 0 then 1 else 0 := by
    split_ifs with h
    · rw [h]; simp [pk.ne']
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have f8 : F 8 = if z = 0 then 1 else 0 := by
    rw [hfix 7 (by omega)]; show F 7 / 2 ^ k = _; rw [f7, q8]
  have f9 : F 9 = (if z = 0 then 1 else 0) * 2 ^ k := by
    rw [hfix 8 (by omega)]; show F 8 * 2 ^ k = _; rw [f8]
  -- the input degree
  obtain ⟨D, hD⟩ : ∃ D, (2 ^ k - z) % 2 ^ k = D := ⟨_, rfl⟩
  have hDv : (D : ℤ) = if z = 0 then 0 else (2 : ℤ) ^ k - (z : ℤ) := by
    rw [← hD]
    by_cases h : z = 0
    · subst h; simp
    · have h1 : 2 ^ k - z < 2 ^ k := by omega
      rw [ite_eq_right h, Nat.mod_eq_of_lt h1, Nat.cast_sub hz.le]
      push_cast
      ring
  have hD0 : (0 : ℤ) ≤ D := by positivity
  have hDk : (D : ℤ) < 2 ^ k := by rw [hDv]; split_ifs <;> omega
  have f10 : F 10 = D := by
    rw [hfix 9 (by omega)]; show F 7 - F 9 = _; rw [f7, f9, hDv]
    by_cases h : z = 0
    · subst h; simp
    · simp only [h, ite_false, zero_mul, sub_zero]
  have hDL : (((L : ℤ) - D) / 2 ^ (k + mb + 1)) = if D ≤ L then 0 else -1 := by
    rw [hkm1]
    have hkmz : (2 : ℤ) ^ k ≤ 2 ^ k * 2 ^ mb := le_mul_of_one_le_right pk.le (by omega)
    have hmbz' : (2 : ℤ) ^ mb ≤ 2 ^ k * 2 ^ mb := le_mul_of_one_le_left pm.le (by omega)
    split_ifs with h
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
    · rw [← hkm1]
      exact ediv_pow_neg_one (by rw [hkm1]; omega) (by omega)
  have f11 : F 11 = if D ≤ L then 1 else 0 := by
    rw [hfix 10 (by omega)]; show 1 + (L - F 10) / 2 ^ (k + mb + 1) = _; rw [f10, hDL]
    split_ifs <;> simp
  have f12 : F 12 = 0 := by rw [hfix 11 (by omega)]; rfl
  have hodd11 : (F 11 % 2 = 1) ↔ D ≤ L := by
    rw [f11]; split_ifs with h <;> simp [h]
  have f13 : F 13 = if D ≤ L then (D : ℤ) else 0 := by
    rw [hfix 12 (by omega)]
    show (if F 11 % 2 = 1 then F 10 else F 12) = _
    rw [f10, f12]
    by_cases h : D ≤ L
    · rw [ite_eq_left (hodd11.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hodd11.1 h')), ite_eq_right h]
  obtain ⟨e, he⟩ : ∃ e : ℤ, (if D ≤ L then (D : ℤ) else 0) = e := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [← he]; split_ifs <;> omega
  have heL : e ≤ L := by rw [← he]; split_ifs with h <;> [exact_mod_cast h; omega]
  rw [he] at f13
  have f14 : F 14 = m + σ * e := by
    rw [hfix 13 (by omega)]
    rcases hσ with rfl | rfl
    · show (if (-1 : ℤ) = 1 then WExp.add (.var 6) (.var 13) else .sub (.var 6) (.var 13)).eval F =
        _
      rw [ite_eq_right (by norm_num)]
      show F 6 - F 13 = _
      rw [f6, f13]; ring
    · show (if (1 : ℤ) = 1 then WExp.add (.var 6) (.var 13) else .sub (.var 6) (.var 13)).eval F =
        _
      rw [ite_eq_left rfl]
      show F 6 + F 13 = _
      rw [f6, f13]; ring
  obtain ⟨M, hM⟩ : ∃ M : ℤ, (m : ℤ) + σ * e = M := ⟨_, rfl⟩
  have hM1 : -(L : ℤ) ≤ M := by rw [← hM]; rcases hσ with rfl | rfl <;> omega
  have hM2 : M ≤ 2 * L := by rw [← hM]; rcases hσ with rfl | rfl <;> omega
  rw [hM] at f14
  have hkmz : (2 : ℤ) ^ mb ≤ 2 ^ k * 2 ^ mb := le_mul_of_one_le_left pm.le (by omega)
  have hlo : M / 2 ^ (k + mb + 1) = if M < 0 then -1 else 0 := by
    split_ifs with h
    · exact ediv_pow_neg_one (by rw [hkm1]; omega) h
    · exact Int.ediv_eq_zero_of_lt (by omega) (by rw [hkm1]; omega)
  have hhi : (M - (L + 1)) / 2 ^ (k + mb + 1) = if L + 1 ≤ M then 0 else -1 := by
    split_ifs with h
    · exact Int.ediv_eq_zero_of_lt (by omega) (by rw [hkm1]; omega)
    · exact ediv_pow_neg_one (by rw [hkm1]; omega) (by omega)
  have f15 : F 15 = if M < 0 then 1 else 0 := by
    rw [hfix 14 (by omega)]; show 0 - F 14 / 2 ^ (k + mb + 1) = _; rw [f14, hlo]
    split_ifs <;> simp
  have f16 : F 16 = if L + 1 ≤ M then 1 else 0 := by
    rw [hfix 15 (by omega)]; show 1 + (F 14 - (L + 1)) / 2 ^ (k + mb + 1) = _
    rw [f14, hhi]
    split_ifs <;> simp
  have f17 : F 17 = L + 1 := by rw [hfix 16 (by omega)]; show ((L + 1 : ℕ) : ℤ) = _; push_cast; rfl
  have f18 : F 18 = if M < 0 then (L : ℤ) + 1 else 0 := by
    rw [hfix 17 (by omega)]
    show (if F 15 % 2 = 1 then F 17 else F 12) = _
    rw [f15, f17, f12]
    split_ifs <;> simp_all
  have f19 : F 19 = if L + 1 ≤ M then (L : ℤ) + 1 else 0 := by
    rw [hfix 18 (by omega)]
    show (if F 16 % 2 = 1 then F 17 else F 12) = _
    rw [f16, f17, f12]
    split_ifs <;> simp_all
  have f20 : F 20 = M % ((L : ℤ) + 1) := by
    rw [hfix 19 (by omega)]; show F 14 + F 18 - F 19 = _
    rw [f14, f18, f19]
    by_cases h1 : M < 0
    · rw [ite_eq_left h1, ite_eq_right (by omega)]
      exact eq_emod_of_cong 1 (by ring) (by omega) (by omega)
    · rw [ite_eq_right h1]
      by_cases h2 : L + 1 ≤ M
      · rw [ite_eq_left h2]
        exact eq_emod_of_cong (-1) (by ring) (by omega) (by omega)
      · rw [ite_eq_right h2]
        exact eq_emod_of_cong 0 (by ring) (by omega) (by omega)
  have f21 : F 21 = 1 - f := by
    rw [hfix 20 (by omega)]; show 1 - F 4 = _; rw [f4]
  have f22 : F 22 = if D ≤ L then (f : ℤ) else 1 - f := by
    rw [hfix 21 (by omega)]
    show (if F 11 % 2 = 1 then F 4 else F 21) = _
    rw [f4, f21]
    by_cases h : D ≤ L
    · rw [ite_eq_left (hodd11.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hodd11.1 h')), ite_eq_right h]
  have hin : ∀ x : ℤ, InRange (k + mb + 4) x ↔ -(8 * (2 ^ k * 2 ^ mb)) ≤ x ∧
      x < 8 * (2 ^ k * 2 ^ mb) := fun x => by
    have : (2 : ℤ) ^ (k + mb + 4 - 1) = 8 * (2 ^ k * 2 ^ mb) := by
      rw [show k + mb + 4 - 1 = k + mb + 3 by omega, pow_add, hkm]; ring
    rw [InRange, this]
  refine ⟨?_, ?_, ?_⟩
  · -- the range
    have hA1 : (2 : ℤ) ^ k ≤ 2 ^ k * 2 ^ mb := le_mul_of_one_le_right pk.le (by omega)
    have hfQ : (2 : ℤ) ^ mb * f ≤ 2 ^ mb := mul_le_of_le_one_right pm.le hfz
    have hfQ0 : (0 : ℤ) ≤ 2 ^ mb * f := by positivity
    have hc1 : (f : ℤ) * 2 ^ mb = 2 ^ mb * f := mul_comm _ _
    have hPT : (2 : ℤ) ^ k * (m + 2 ^ mb * f) ≤ 2 * (2 ^ k * 2 ^ mb) :=
      calc (2 : ℤ) ^ k * (m + 2 ^ mb * f) ≤ 2 ^ k * (2 * 2 ^ mb) :=
            mul_le_mul_of_nonneg_left (by omega) pk.le
        _ = 2 * (2 ^ k * 2 ^ mb) := by ring
    have hPT0 : (0 : ℤ) ≤ 2 ^ k * (m + 2 ^ mb * f) := by positivity
    have hc2 : ((m : ℤ) + 2 ^ mb * f) * 2 ^ k = 2 ^ k * (m + 2 ^ mb * f) := mul_comm _ _
    have hz0 : (0 : ℤ) ≤ z := by positivity
    have hm0 : (0 : ℤ) ≤ m := by positivity
    have hf0 : (0 : ℤ) ≤ f := by positivity
    refine LLetsIn_of_fix _ _ _ _ hok fun j hj => ?_
    rw [hF]
    rw [ldtProg_length] at hj
    interval_cases j
    · simp only [ldtProg, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, WExp.eval, hin]
      rw [q1, f0]; and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, hin, f1]
      and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
        WExp.eval, hin, f0, f2]
      and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
        WExp.eval, hin]
      rw [q4, f1]; and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, hin, f4]
      and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
        WExp.eval, hin, f1, f5]
      and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
        WExp.eval, hin, f3]
      and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
        WExp.eval, hin, f7, q8]
      split_ifs <;> and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, hin, f8]
      split_ifs <;> and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
        WExp.eval, hin, f7, f9]
      split_ifs <;> and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
        WExp.eval, hin, f10, hDL]
      split_ifs <;> and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, hin]
      and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, hin]
      rw [show (if F 11 % 2 = 1 then F 10 else F 12) = F 13 from (hfix 12 (by omega)).symm, f13]
      and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn]
      rcases hσ with rfl | rfl
      · rw [ite_eq_right (by norm_num)]
        simp only [WExp.AllIn, WExp.eval, hin, f6, f13]
        and_intros <;> omega
      · rw [ite_eq_left rfl]
        simp only [WExp.AllIn, WExp.eval, hin, f6, f13]
        and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
        WExp.eval, hin, f14, hlo]
      split_ifs <;> and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
        WExp.eval, hin, f14]
      rw [hhi]
      split_ifs <;> and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, hin]
      and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, hin]
      rw [show (if F 15 % 2 = 1 then F 17 else F 12) = F 18 from (hfix 17 (by omega)).symm, f18]
      split_ifs <;> and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, hin]
      rw [show (if F 16 % 2 = 1 then F 17 else F 12) = F 19 from (hfix 18 (by omega)).symm, f19]
      split_ifs <;> and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
        WExp.eval, hin, f14, f18, f19]
      split_ifs <;> and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
        WExp.eval, hin, f4]
      and_intros <;> omega
    · simp only [ldtProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, hin]
      rw [show (if F 11 % 2 = 1 then F 4 else F 21) = F 22 from (hfix 21 (by omega)).symm, f22]
      split_ifs <;> and_intros <;> omega
  · rw [hF, f20, ← hM, ← he, hD]
  · rw [hF, f22, hD]


/-! ### The word and the ancillas -/

/-- **The word of a grid coordinate, a degree and a flag.** -/
theorem wordsZ_three {k mb : ℕ} (b : Fin (1 * (k + mb + 1)) → ZMod 2) {z m f : ℕ}
    (hzlt : z < 2 ^ k) (hmlt : m < 2 ^ mb)
    (hz : ∀ j : Fin k, b ⟨j, by have := j.2; omega⟩ = natBits k z j)
    (hm : ∀ j : Fin mb, b ⟨k + j, by have := j.2; omega⟩ = natBits mb m j)
    (hf : (b ⟨k + mb, by omega⟩).val = f) :
    wordsZ b 0 = ((z + 2 ^ k * m + 2 ^ (k + mb) * f : ℕ) : ℤ) := by
  rw [wordsZ, dite_eq_left (by norm_num)]
  congr 1
  rw [lbitsNat_add (a := k + mb) (b := 1), lbitsNat_add (a := k) (b := mb)]
  have e1 : (bitsNat fun j : Fin k => b ⟨j, by have := j.2; omega⟩) = z := by
    rw [show (fun j : Fin k => b ⟨j, by have := j.2; omega⟩) = natBits k z from funext hz,
      bitsNat_natBits hzlt]
  have e2 : (bitsNat fun j : Fin mb => b ⟨k + j, by have := j.2; omega⟩) = m := by
    rw [show (fun j : Fin mb => b ⟨k + j, by have := j.2; omega⟩) = natBits mb m from funext hm,
      bitsNat_natBits hmlt]
  have e3 : (bitsNat fun j : Fin 1 => b ⟨k + mb + j, by have := j.2; omega⟩) = f := by
    rw [bitsNat_eq_sum, Fin.sum_univ_one]
    simpa using hf
  show bitsNat (fun j : Fin k => b ⟨j, _⟩) +
      2 ^ k * bitsNat (fun j : Fin mb => b ⟨k + j, _⟩) +
      2 ^ (k + mb) * bitsNat (fun j : Fin 1 => b ⟨k + mb + j, _⟩) = _
  rw [e1, e2, e3]

variable (k mb : ℕ)

/-- The number of work wires of the linear degree test. -/
def ldtG : ℕ := 2 + 117 * (k + mb + 4)

theorem ldtG_pos : 0 < ldtG k mb := by unfold ldtG; omega

/-- The ancillas of the linear degree test: copies, padding, work. -/
abbrev LDtA := Fin (1 * (k + mb + 1)) ⊕ ((Fin 1 × Fin (k + mb + 4 - (k + mb + 1))) ⊕
  Fin (ldtG k mb))

/-- The gates of the linear degree test. -/
abbrev ldtB : ℕ := 19 * (8 * ldtG k mb + 5 * (1 * (k + mb + 1)))

theorem ldtG_bound (L : ℕ) (σ : ℤ) : 2 + lletsCost (k + mb + 4) (ldtProg k mb L σ) ≤ ldtG k mb := by
  have := lletsCost_ldtProg k mb L (k + mb + 4) σ
  unfold ldtG
  omega

end LX

end Refined

end LinearQuerySynthesis
