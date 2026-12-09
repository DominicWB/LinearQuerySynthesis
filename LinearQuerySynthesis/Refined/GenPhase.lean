/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenSel
import LinearQuerySynthesis.Refined.PhaseProg

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the phases of a stage

The template `GenS.PhT.phX` of the program `PhaseC.phProg nZ s K b a wr wi` (the exponents
`∑_t a_{jt} z_t mod 2^K`, their bits, and the chains of the rounded powering).

* `phX_eval`: under `PhOK` (the numbers `nZ, s, K, 2b`, the constants `2^K, 2^b, wr - 2^b, wi` and
  the coefficient table `a`), the template emits `PhaseC.phProg nZ s K b a wr wi`.
* `phX_cdA`, `phX_ob_le`, `phX_cost_le`: the cost.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenS

open Exec SLC SLC.WExp Gen RT XC

theorem range_map_eq_ofFn {α : Type} {m : ℕ} {F : ℕ → α} {G : Fin m → α} (h : ∀ x : Fin m, F x = G x) :
    (List.range m).map F = List.ofFn G := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact h ⟨i, by simpa using h1⟩

namespace PhT

/-! ### Positions -/

abbrev nZN : NE := .prm 0
abbrev sN : NE := .prm 1
abbrev KN : NE := .prm 2
def K2N : NE := .mul (.lit 2) (.add KN (.lit 1))
def cIN (j : NE) : NE := .add nZN j
def bIN (j i : NE) : NE := .add (.add nZN sN) (.add (.mul j KN) i)
def xIN (j t r : NE) : NE :=
  .add (.add (.add nZN sN) (.mul sN KN)) (.add (.mul j K2N) (.add (.mul (.lit 2) t) r))

/-! ### Entries -/

/-- `∑_t a_{jt} z_t` (the row `j` at depth `0`, the sum at depth `1`). -/
def sumAT : RE := .sumF nZN (.mul (.cst (.tab 0 (.add (.mul (.lv 0) nZN) (.lv 1)))) (.var (.lv 1)))

/-- The exponents. -/
def expX : XP := .ofFn sN (.e (.sub sumAT (.mul (.cst (.prm 0)) (.sar sumAT KN))))

/-- The bits of the exponents. -/
def bitX : XP := .ofFn (.mul sN KN) (.e (.sub (.sar (.var (cIN (.div (.lv 0) KN))) (.mod (.lv 0) KN))
  (.mul (.cst (SelT.zc 2)) (.sar (.var (cIN (.div (.lv 0) KN))) (.add (.mod (.lv 0) KN) (.lit 1))))))

/-- One rounded step of the powering. -/
def stepT (j t r : NE) : RE :=
  .sar (.ite .eq r (.lit 0)
    (.sub (.mul (.sub (.mul (.var (xIN j t (.lit 0))) (.var (xIN j t (.lit 0))))
          (.mul (.var (xIN j t (.lit 1))) (.var (xIN j t (.lit 1)))))
        (.add (.cst (.prm 1)) (.mul (.var (bIN j (.sub (.sub KN (.lit 1)) t))) (.cst (.prm 2)))))
      (.mul (.mul (.cst (SelT.zc 2)) (.mul (.var (xIN j t (.lit 0))) (.var (xIN j t (.lit 1)))))
        (.mul (.var (bIN j (.sub (.sub KN (.lit 1)) t))) (.cst (.prm 3)))))
    (.add (.mul (.sub (.mul (.var (xIN j t (.lit 0))) (.var (xIN j t (.lit 0))))
          (.mul (.var (xIN j t (.lit 1))) (.var (xIN j t (.lit 1)))))
        (.mul (.var (bIN j (.sub (.sub KN (.lit 1)) t))) (.cst (.prm 3))))
      (.mul (.mul (.cst (SelT.zc 2)) (.mul (.var (xIN j t (.lit 0))) (.var (xIN j t (.lit 1)))))
        (.add (.cst (.prm 1)) (.mul (.var (bIN j (.sub (.sub KN (.lit 1)) t))) (.cst (.prm 2)))))))
    (.prm 3)

/-- The chains of the powering. -/
def xX : XP :=
  .ofFn (.mul sN K2N) (.e (.ite .eq (.div (.mod (.lv 0) K2N) (.lit 2)) (.lit 0)
    (.ite .eq (.mod (.mod (.lv 0) K2N) (.lit 2)) (.lit 0) (.cst (.prm 1)) (.cst (SelT.zc 0)))
    (stepT (.div (.lv 0) K2N) (.sub (.div (.mod (.lv 0) K2N) (.lit 2)) (.lit 1))
      (.mod (.mod (.lv 0) K2N) (.lit 2)))))

/-- **The template of the phases.** -/
def phX : XP := .app expX (.app bitX xX)

/-- **The environment fits the phases.** -/
structure PhOK (nZ s K b : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ) (E : Env) : Prop where
  hnZ : E.en 0 = nZ
  hs : E.en 1 = s
  hK : E.en 2 = K
  hb2 : E.en 3 = 2 * b
  hz0 : E.ez 0 = 2 ^ K
  hz1 : E.ez 1 = 2 ^ b
  hz2 : E.ez 2 = wr - 2 ^ b
  hz3 : E.ez 3 = wi
  ha : ∀ j < s, ∀ t < nZ, E.tz 0 (j * nZ + t) = a j t

section Eval

variable {nZ s K b : ℕ} {a : ℕ → ℕ → ℕ} {wr wi : ℤ} {E : Env} (hE : PhOK nZ s K b a wr wi E)
include hE

theorem sumAT_eval {j : ℕ} (hj : j < s) : sumAT.eval E [j] = PhaseC.sumA nZ a j := by
  simp only [sumAT, RE.eval, NE.eval, ZE.eval, List.getD_cons_zero, List.getD_cons_succ,
    List.cons_append, List.nil_append, hE.hnZ, PhaseC.sumA, childSumE_eq]
  exact sumF_congr fun r hr => by simp only [hE.ha j hj r hr]

theorem expX_eval : expX.eval E [] = List.ofFn (fun j : Fin s => XE.e (PhaseC.expE nZ K a j)) := by
  simp only [expX, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, List.nil_append, hE.hs, hE.hK,
    hE.hz0]
  refine range_map_eq_ofFn fun j => ?_
  rw [sumAT_eval hE j.2]
  rfl

theorem bitX_eval : bitX.eval E [] =
    List.ofFn (fun p : Fin (s * K) => XE.e (PhaseC.bitE nZ (p / K) (p % K))) := by
  simp only [bitX, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, cIN, List.getD_cons_zero,
    List.nil_append, hE.hnZ, hE.hs, hE.hK, Nat.cast_ofNat]
  exact range_map_eq_ofFn fun p => rfl

theorem xX_eval : xX.eval E [] =
    List.ofFn (fun p : Fin (s * (2 * (K + 1))) => XE.e (PhaseC.xEnt nZ s K b wr wi p)) := by
  simp only [xX, stepT, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, K2N, bIN, xIN, Cmp.sel_eq,
    List.getD_cons_zero, List.nil_append, hE.hnZ, hE.hs, hE.hK, hE.hb2, hE.hz1, hE.hz2, hE.hz3,
    Nat.cast_ofNat, Nat.cast_zero]
  refine range_map_eq_ofFn fun p => ?_
  simp only [PhaseC.xEnt, PhaseC.stepE, PhaseC.xI, PhaseC.bI]

/-- **The template emits the phases.** -/
theorem phX_eval : phX.eval E [] = PhaseC.phProg nZ s K b a wr wi := by
  simp only [phX, XP.eval, expX_eval hE, bitX_eval hE, xX_eval hE]
  rfl

end Eval

/-! ### The environment and the cost -/

/-- The numbers of the phases. -/
def prmPh (nZ s K b : ℕ) : List ℕ := [nZ, s, K, 2 * b]

/-- The integer numbers of the phases. -/
def zprmPh (K b : ℕ) (wr wi : ℤ) : List ℤ := [2 ^ K, 2 ^ b, wr - 2 ^ b, wi]

theorem phOK_envLZ {nZ s K b : ℕ} {a : ℕ → ℕ → ℕ} {wr wi : ℤ} {tz : ℕ → ℕ → ℤ}
    (ha : ∀ j < s, ∀ t < nZ, tz 0 (j * nZ + t) = a j t) :
    PhOK nZ s K b a wr wi (envLZ (prmPh nZ s K b) (zprmPh K b wr wi) tz) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ha⟩

/-- **The counted phases**, shifted by `c`. -/
theorem phX_evalC_val {nZ s K b : ℕ} {a : ℕ → ℕ → ℕ} {wr wi : ℤ} {tz : ℕ → ℕ → ℤ}
    (ha : ∀ j < s, ∀ t < nZ, tz 0 (j * nZ + t) = a j t) (c : ℕ) :
    (phX.evalC (envLZ (prmPh nZ s K b) (zprmPh K b wr wi) tz) c []).val =
      (PhaseC.phProg nZ s K b a wr wi).map (XE.shift c) := by
  rw [XP.evalC_val, phX_eval (phOK_envLZ ha)]

theorem phX_cdA : phX.cdA [] = (28, 3) := by decide

theorem phX_ob (E : Env) :
    phX.ob E [] = 4 + 609 * E.en 1 + 8 * (E.en 1 * E.en 0) + 618 * (E.en 1 * E.en 2) := by
  simp only [phX, expX, bitX, xX, stepT, sumAT, K2N, cIN, bIN, xIN, SelT.zc, XP.ob, XT.ob, RE.ob, NE.ob,
    NE.vb, ZE.ob]
  ring

/-- **The operations of the phases**: at most `1239 (s + 1)(nZ + K + 1)`. -/
theorem phX_ob_le (E : Env) : phX.ob E [] ≤ 1239 * ((E.en 1 + 1) * (E.en 0 + E.en 2 + 1)) := by
  rw [phX_ob]
  generalize E.en 0 = z
  generalize E.en 1 = s
  generalize E.en 2 = K
  nlinarith [Nat.zero_le (s * z), Nat.zero_le (s * K), Nat.zero_le z, Nat.zero_le K, Nat.zero_le s]

/-- **The cost of the counted phases**, the numbers at most `M` and `28 M³ < 2^Z`. -/
theorem phX_cost_le {E : Env} {M Z c : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (hT : E.TabOK) (hZ : 1 ≤ Z)
    (hc : c < 2 ^ Z) (h : 28 * M ^ 3 < 2 ^ Z) :
    (phX.evalC E c []).cost ≤ 1239 * ((E.en 1 + 1) * (E.en 0 + E.en 2 + 1)) * cB Z :=
  (XP.cost_le_of_cdA phX hM hE hT hZ hc (by rw [phX_cdA]; exact h)).trans
    (Nat.mul_le_mul_right _ (phX_ob_le E))

end PhT

end GenS

end Refined

end LinearQuerySynthesis
