import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Refined.AddrCirc

/-! # Theorem A.2 under the operator tolerance: the declarations of `Refined/AddrCirc.lean` re-threaded -/

/-! ## `LinearQuerySynthesis.Refined.AddrCirc` re-threaded at `tolW` -/
/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined

namespace AddrP

open SLC XC Exec Bin ChainC

section Transfer

end Transfer

section Ranges

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- The words of the top matrix lie in range. -/
theorem matIn_range_w (hA : AdmW n p Uin) (q : ℕ) :
    InRange (PrmB.Wh n p) (matIn (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n)) (PrmB.eS n p (Prm.J n))
      (Mtop n p Uin) q) := by
  obtain ⟨U, hU⟩ := hA
  obtain ⟨-, -, -, -, hden, Uc, hUc, hUe⟩ := chain_at_w n p U Uin hU (fun _ => 0)
  have h := Prm.ok n p
  have hUc1 : ‖Uc‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hUc
  have hτ : sT (Prm.aW n p) (Prm.τ₀ n p) (Prm.J n) ≤ 1 / 16 := Prm.sT_le_sixteenth n p (Prm.J n)
  have hM : ‖cm (Mtop n p Uin)‖ ≤ 17 / 16 := by
    have := norm_sub_norm_le (cm (Mtop n p Uin)) Uc
    linarith
  have hb := matIn_abs (Mtop n p Uin) hden hM q
  have heS : PrmB.eS n p (Prm.J n) = Prm.inExp n p := by
    unfold PrmB.eS; rw [ite_eq_right (lt_irrefl _)]
  rw [heS] at hb ⊢
  have hW := Wh_ge n p
  have h2 : (2 : ℤ) ^ (Prm.inExp n p + 1) < 2 ^ (PrmB.Wh n p - 1) :=
    pow_lt_pow_right₀ (by norm_num) (by unfold Prm.inExp; omega)
  rw [abs_le] at hb
  constructor <;> linarith [hb.1, hb.2]

end Ranges

section Standing

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

end Standing

end AddrP

end Refined

end LinearQuerySynthesis
