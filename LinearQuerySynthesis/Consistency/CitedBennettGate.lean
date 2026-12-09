import LinearQuerySynthesis.Elem.Bennett
import LinearQuerySynthesis.PaperRoute.S5.Build

/-!
# Theorem F.1: reversible circuits in the Appendix F gate model
-/

/-!
## Translation overview

The crux of `Gates.exists_circ_of_slc` (Bennett's construction in the gate model of Appendix F) is
that the package's reversible circuits (`Elem.RCirc`, permutations of `W → ZMod 2`, with
`Elem.bennett_spec`) are classical circuits of Appendix F gates (`Sec6.clRun` on `W → Bool`,
with `Sec6.Col.BPhase.eval_mul_ket_of_cl`). Main results proved here:

* `Gates.ofRG`: `X`, CNOT, Toffoli to the same Appendix F gates;
* **`Gates.clRun_map_ofRG`**: on a circuit whose gates have distinct wires, the classical run of the
  translated circuit is the package permutation, read through `Bool ≃ ZMod 2`;
* `Gates.nonClifford_map_ofRG`: the non-Clifford count is the number of Toffolis.
-/

namespace LinearQuerySynthesis

namespace Gates

open Elem Sec6 Sec6.Col

variable {W : Type*}

/-- A reversible gate of the package as an Appendix F gate. -/
def ofRG : RG W → Gate W
  | .X i => .X i
  | .CNOT c t => .CNOT c t
  | .CCX a b t => .CCX a b t

/-- The wires of a reversible gate are distinct. -/
def RGWF : RG W → Prop
  | .X _ => True
  | .CNOT c t => c ≠ t
  | .CCX a b t => a ≠ b ∧ a ≠ t ∧ b ≠ t

/-- A bit as an element of `ZMod 2`. -/
def zb (b : Bool) : ZMod 2 := if b then 1 else 0

/-- `Bool` states as `ZMod 2` states. -/
def zOfB (x : W → Bool) : St W := fun w => zb (x w)

/-- `ZMod 2` states as `Bool` states. -/
def bOfZ (x : St W) : W → Bool := fun w => decide (x w = 1)

theorem zb_decide : ∀ z : ZMod 2, zb (decide (z = 1)) = z := by decide

theorem dz1 : ∀ a : Bool, decide (zb a = 1) = a := by decide

theorem dz2 : ∀ a : Bool, decide (zb a + 1 = 1) = !a := by decide

theorem dz3 : ∀ a b : Bool, decide (zb a + zb b = 1) = xor a b := by decide

theorem dz4 : ∀ a b c : Bool, decide (zb a + zb b * zb c = 1) = xor a (b && c) := by decide

theorem zOfB_bOfZ (x : St W) : zOfB (bOfZ x) = x := by
  funext w
  exact zb_decide (x w)

theorem bOfZ_zOfB (x : W → Bool) : bOfZ (zOfB x) = x := by
  funext w
  exact dz1 (x w)

theorem wf_ofRG {g : RG W} (hg : RGWF g) : (ofRG g).WF := by
  cases g with
  | X i => trivial
  | CNOT c t => exact hg
  | CCX a b t => exact hg

theorem isCl_ofRG (g : RG W) : IsCl (ofRG g) := by
  cases g <;> trivial

section Run

variable [Fintype W] [DecidableEq W]

/-- **One gate**: the classical action of the translated gate is the package permutation. -/
theorem clFun_ofRG {g : RG W} (hg : RGWF g) (x : W → Bool) :
    clFun (ofRG g) x = bOfZ (g.perm (zOfB x)) := by
  funext w
  cases g with
  | X i =>
    simp only [ofRG, clFun, RG.perm_X, bOfZ]
    by_cases hw : w = i
    · subst hw
      simp only [Function.update_self, zOfB, dz2]
    · simp only [Function.update_of_ne hw, zOfB, dz1]
  | CNOT c t =>
    simp only [ofRG, clFun, Gate.cnotFun, RG.perm_CNOT (show c ≠ t from hg), bOfZ]
    by_cases hw : w = t
    · subst hw
      simp only [Function.update_self, zOfB, dz3]
    · simp only [Function.update_of_ne hw, zOfB, dz1]
  | CCX a b t =>
    obtain ⟨hab, hat, hbt⟩ := (show a ≠ b ∧ a ≠ t ∧ b ≠ t from hg)
    simp only [ofRG, clFun, Gate.ccxFun, RG.perm_CCX hab hat hbt, bOfZ]
    by_cases hw : w = t
    · subst hw
      simp only [Function.update_self, zOfB, dz4]
    · simp only [Function.update_of_ne hw, zOfB, dz1]

/-- **A reversible circuit of the package as an Appendix F circuit**: the classical run of the
translated circuit is the package permutation (`RCirc.perm`), read through `Bool ≃ ZMod 2`. With
`Sec6.Col.BPhase.eval_mul_ket_of_cl` this turns `Elem.bennett_spec` into a statement about `Circ.eval` on
kets. -/
theorem clRun_map_ofRG {c : RCirc W} (hc : ∀ g ∈ c, RGWF g) (x : W → Bool) :
    clRun (c.map ofRG) x = bOfZ (RCirc.perm c (zOfB x)) := by
  induction c generalizing x with
  | nil => simp [clRun, bOfZ_zOfB]
  | cons g c ih =>
    simp only [List.map_cons, clRun]
    rw [clFun_ofRG (hc g List.mem_cons_self), ih (fun g' hg' => hc g' (List.mem_cons_of_mem _ hg')),
      zOfB_bOfZ, RCirc.perm_cons, Equiv.Perm.mul_apply]

end Run

theorem wf_map_ofRG {c : RCirc W} (hc : ∀ g ∈ c, RGWF g) : Circ.WF (c.map ofRG) := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact wf_ofRG (hc g' hg')

/-- The number of Toffolis of a reversible circuit. -/
def ccxCount : RCirc W → ℕ
  | [] => 0
  | .CCX _ _ _ :: c => ccxCount c + 1
  | _ :: c => ccxCount c

theorem nonClifford_map_ofRG (c : RCirc W) : Circ.nonClifford (c.map ofRG) = ccxCount c := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    rw [List.map_cons, Circ.nonClifford_cons, ih]
    cases g with
    | X i => simp [ofRG, ccxCount, Gate.nonClifford]
    | CNOT c t => simp [ofRG, ccxCount, Gate.nonClifford]
    | CCX a b t => simp [ofRG, ccxCount, Gate.nonClifford]; omega

end Gates

end LinearQuerySynthesis
