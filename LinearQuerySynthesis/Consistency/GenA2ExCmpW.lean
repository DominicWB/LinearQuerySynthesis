/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.GenA2ExCmpW` (`setRC_spec_list`, `length_convA_le`, `convA_spec`). -/
import LinearQuerySynthesis.Consistency.GenA2ExDefs

/-! ## Theorem A.2, explicit chain: explicit-definition lemmas corresponding to `Refined.CmpW` -/

/-!
Re-proves `convA_spec`, `length_convA_le`, and `setRC_spec` under the explicit definitions of `Ex.Defs`.
-/

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace Explicit

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

section Mask

variable {n p r : ℕ}

end Mask

section SetRC

variable {W : Type*} [DecidableEq W] [Fintype W] {K : ℕ} {A : Type*} [DecidableEq A] [Fintype A]

/-- **The written sources on clean address wires**: the address `valS (s a) x` is written, the
buffer, the register and the response are unchanged; for any list `l` of all the address wires without repetition
(`setRC_spec` is the list `Finset.univ.toList`). -/
theorem setRC_spec_list (s : A → ZMod 2 ⊕ W) (l : List A) (hl : l.Nodup)
    (hm : ∀ a, a ∈ l) (w : Fin K → ZMod 2) (x : St W) :
    RCirc.perm (setRC (K := K) s l) (phiE.symm ((w, (0, x)), 0)) =
      phiE.symm ((w, (fun a => valS (s a) x, x)), 0) := by
  have hoff : ∀ v : CW W K A, (∀ a, v ≠ auxW K a) →
      RCirc.perm (setRC (K := K) s l) (phiE.symm ((w, (0, x)), 0)) v =
        phiE.symm ((w, (0, x)), 0) v :=
    fun v hv => perm_setRC_off s _ _ v fun a _ => hv a
  funext v
  rcases v with v | (k | a) | u
  · rw [hoff _ fun a e => by simp [auxW] at e]; rfl
  · rw [hoff _ fun a e => by simp [auxW] at e]; rfl
  · rw [show (Sum.inr (Sum.inl (Sum.inr a)) : CW W K A) = auxW K a from rfl,
      perm_setRC_on s _ hl _ a (hm a)]
    show (0 : ZMod 2) + valS (s a) (fun w => x w) = valS (s a) x
    rw [zero_add]
  · rw [hoff _ fun a e => by simp [auxW] at e]; rfl

end SetRC

section Addr

variable {n p r : ℕ}

variable {WR WP : Type} [Fintype WR] [DecidableEq WR] [Fintype WP] [DecidableEq WP]

/-- The address computation has at most one gate per address wire. -/
theorem length_convA_le (lw : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option WR)
    (t : Fin (Prm.J n + 1) × Fin 8) :
    (convA (r := r) (WP := WP) lw t).length ≤ OW.jW n + 3 + OW.locW n p := by
  unfold convA
  refine (length_setRC_le _ _).trans (le_of_eq ?_)
  rw [List.length_finRange]

theorem convA_spec (lw : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option WR)
    (t : Fin (Prm.J n + 1) × Fin 8) :
    ConvSpec (convA (r := r) (WP := WP) lw t) (alphaA lw t) := fun w x =>
  setRC_spec_list _ _ (List.nodup_finRange _) (List.mem_finRange) w x

end Addr

section Block

end Block

section RefOnce

variable {Y W A T : Type*} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] [Fintype A]
  [DecidableEq A] {K : ℕ}

end RefOnce

section Compiled

variable (n p r : ℕ)

end Compiled

end Explicit

end RS

end Refined

end LinearQuerySynthesis
