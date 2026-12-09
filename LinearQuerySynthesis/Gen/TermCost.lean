/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.TermV

/-!
# Counted generation: the matrix source and the cost of the terminal block

* `TermT.msT`: the matrix source of `oprog2` — the supplied matrix (table `5`) when `jz = 0`, else the `dd2` scanned
  words from `mb`; it interprets to `TermT.msF jz dd2 mb tabs`.
* `TermT.termC`, `termC_val`, `termC_cost_le`: the counted terminal block, `TmC.TPar.Term pr p1 p2 (msF …) o`, at a
  cost of at most `termOps T · cB Z` when the parameters are at most `M` and `63 M² < 2^Z`; `termOps T` is quadratic in
  the dimension `d` and the widths `q_Q, b_B, b_F`.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC TmC HelpT

attribute [local irreducible] Exec.cN

namespace TermT

variable (T : TPar) (pr p1 p2 o jz dd2 mb : ℕ) (tabs : ℕ → ℕ → ℤ)

/-- **The matrix source of `oprog2`**: the supplied matrix (table `5`) when `jz = 0`, else the `dd2` scanned words
from `mb`. -/
def msT (u : NE) : TE :=
  .ite .eq (.prm 58) (l 0) (.cst (.tab 5 u)) (.ite .lt u (.prm 59) (.var (.add (.prm 60) u)) (.cst (zl 0)))

/-- The matrix source it interprets to. -/
def msF (jz dd2 mb : ℕ) (tabs : ℕ → ℕ → ℤ) (u : ℕ) : WExp :=
  if jz = 0 then cst (tabs 5 u) else if u < dd2 then var (mb + u) else cst 0

theorem msT_eval (ctx : List ℕ) (u : NE) :
    (msT u).eval (env T pr p1 p2 o jz dd2 mb tabs) ctx =
      msF jz dd2 mb tabs (u.eval (env T pr p1 p2 o jz dd2 mb tabs) ctx) := by
  simp only [msT, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, Cmp.sel_lt, msF, en58, en59, en60, tz_eq,
    Nat.cast_zero]

theorem termT_cdA : (termT msT).cdA [] = (63, 2) := by decide

/-- The operations of the terminal block. -/
def termOps : ℕ :=
  19889 + 6038 * T.d + 1136 * T.d ^ 2 + 1220 * T.bB + 48 * T.bB ^ 2 + 292 * T.qQ + 12 * T.qQ ^ 2 +
    3148 * T.bF + 96 * T.bF ^ 2 + 30 * T.K₁ + 42 * T.K₂ + 36 * T.Kh

theorem termT_ob : (termT msT).ob (env T pr p1 p2 o jz dd2 mb tabs) [] = termOps T := by
  simp only [termT, preP, ang1P, ang2P, recP, gate1P, gate2P, outP, msT, preET, segAT, oP, eET, fNextT,
    codeNZ, segST, segLT, eqWT, fET, xsET, nET, shET, recET, rET, bitET, bitDotT, tET, gateT, g1ET, sqT, sqET,
    pwKT, prevT, angT, angET, o3T, angStepT, SelT.divT, FPT.geZG, PE.ob, TE.ob, NE.ob, NE.vb, ZE.ob, en2, en6,
    en10, en11, en12, en13, en14, en34, List.getD_cons_zero, List.nil_append, ↓reduceIte, Bool.false_eq_true]
  unfold termOps
  ring

theorem tabOK : (env T pr p1 p2 o jz dd2 mb tabs).TabOK := fun _ _ => le_rfl

/-- **The counted terminal block.** -/
def termC : Cnt (List WExp) := (termT msT).evalC (env T pr p1 p2 o jz dd2 mb tabs) 0 []

theorem termC_val (hT : Tabs T tabs) :
    (termC T pr p1 p2 o jz dd2 mb tabs).val = T.Term pr p1 p2 (msF jz dd2 mb tabs) o := by
  rw [termC, PE.evalC_val_zero, termT_eval T pr p1 p2 o jz dd2 mb tabs msT (msF jz dd2 mb tabs)
    (msT_eval T pr p1 p2 o jz dd2 mb tabs) hT]

/-- **The cost of the counted terminal block**, when its parameters are at most `M` and `63 M² < 2^Z`. -/
theorem termC_cost_le {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB (env T pr p1 p2 o jz dd2 mb tabs) M) (hZ : 1 ≤ Z)
    (h : 63 * M ^ 2 < 2 ^ Z) : (termC T pr p1 p2 o jz dd2 mb tabs).cost ≤ termOps T * cB Z := by
  have h1 := PE.cost_le_of_cdA (E := env T pr p1 p2 o jz dd2 mb tabs) (b := 0) (termT msT) hM hE
    (tabOK T pr p1 p2 o jz dd2 mb tabs) hZ (by positivity) (by rw [termT_cdA]; exact h)
  rwa [termT_ob] at h1

end TermT

end Gen

end LinearQuerySynthesis
