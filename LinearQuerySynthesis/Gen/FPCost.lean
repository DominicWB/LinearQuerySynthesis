/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.FPT
import LinearQuerySynthesis.Gen.SelCost

/-!
# Counted generation: the program of a transition

* `FPT.midT_ob`, `FPT.s1aT_ob`, `FPT.s2aT_ob`: the operations of the templates of a transition,
  in closed form; `FPT.*_cdA`: their crude bounds (`16 M²` or `16 M³`).
* **`FPT.tprogC`**: the counted program of a transition without its second stage, every variable
  shifted by `b`: the inputs of the first stage, the first stage (`SelT.progT`, shifted by
  `nIn0 + b`) and the middle part. **`tprogC_val`**: it is `F.tprog` shifted by `b`;
  **`tprogC_cost_le`**: its cost is at most `tprogOps F · cB Z`.
* **`FPT.progC`**, `progC_val`, `progC_cost_le`: the same for the whole program `F.prog` (with the
  second stage, shifted by `o2 + b`).
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp SelC FbC

attribute [local irreducible] Exec.cN

theorem shift_shift (a b : ℕ) : ∀ e : WExp, (e.shift a).shift b = e.shift (a + b)
  | .var _ => by simp only [shift, Nat.add_assoc]
  | .cst _ => rfl
  | .add x y => by simp only [shift, shift_shift a b x, shift_shift a b y]
  | .sub x y => by simp only [shift, shift_shift a b x, shift_shift a b y]
  | .mul x y => by simp only [shift, shift_shift a b x, shift_shift a b y]
  | .sar x _ => by simp only [shift, shift_shift a b x]

theorem map_shift_shift (a b : ℕ) (l : List WExp) :
    (l.map (shift a)).map (shift b) = l.map (shift (a + b)) := by
  simp only [List.map_map]
  exact List.map_congr_left fun e _ => shift_shift a b e

namespace FPT

theorem s1aT_cdA : s1aT.cdA [] = (16, 2) := by decide
theorem midT_cdA : midT.cdA [] = (16, 3) := by decide
theorem s2aT_cdA : s2aT.cdA [] = (16, 2) := by decide

theorem s1aT_ob (F : FPar) : s1aT.ob (env F) [] = 12 * F.P1.nIn := by
  simp only [s1aT, in1T, PE.ob, TE.ob, NE.ob, NE.vb, ZE.ob, vIT, en24]
  ring

theorem s2aT_ob (F : FPar) : s2aT.ob (env F) [] = 13 * F.P2.nIn := by
  simp only [s2aT, in2T, PE.ob, TE.ob, NE.ob, NE.vb, ZE.ob, fIT, en25]
  ring

/-- The operations of the middle part. -/
def midOps (F : FPar) : ℕ :=
  12 + F.d ^ 2 * 15 + F.d ^ 3 * 30 + F.s * F.Phs * 271 + F.s * F.Phs * F.L * 9 + F.s * F.k * 190 +
    F.s * F.k ^ 2 * 174 + F.s * F.nI * F.hsz * 92 + F.s * F.hsz * 92 + F.s ^ 2 * 198 +
    F.k ^ 2 * 28 + F.nI * F.hsz * 19 + F.hsz * 19

theorem midT_ob (F : FPar) : midT.ob (env F) [] = midOps F := by
  simp only [midT, meqT, mwT, phiT, xbT, bzbT, hbT, fbT, eqT, wET, phET, xET, bzET, hET, hAtT, fET,
    geZG, SelT.cmulT, PE.ob, TE.ob, NE.ob, NE.vb, ZE.ob, vIT, destT, eqIT, wIT, sIT, cIT, bitIT,
    vpIT, stIT, zI0T, zIlT, xIT, zeIT, bzIT, hIT, en2, en6, en8, en12, en13, en18, en20, midOps]
  ring

/-- Every parameter of a transition is at most `M`. -/
def Bounded (F : FPar) (M : ℕ) : Prop :=
  EnvB (env F) M ∧ ∀ i, (SelT.env F.P1).en i ≤ M

/-- Every parameter of a transition, its second stage included, is at most `M`. -/
def Bounded2 (F : FPar) (M : ℕ) : Prop := Bounded F M ∧ ∀ i, (SelT.env F.P2).en i ≤ M

/-! ### The program without the second stage -/

/-- **The counted program of a transition without its second stage**, shifted by `b`. -/
def tprogC (F : FPar) (b : ℕ) : Cnt (List WExp) := do
  let x ← s1aT.evalC (env F) b []
  let b1 ← addN F.nIn0 b
  let y ← SelT.progT.evalC (SelT.env F.P1) b1 []
  let z ← midT.evalC (env F) b []
  pure (x ++ y ++ z)

theorem tprogC_val (F : FPar) (b : ℕ) : (tprogC F b).val = F.tprog.map (shift b) := by
  simp only [tprogC, val_bind, val_pure, addN_val, PE.evalC_val, SelT.progT_eval, tprog_eq,
    List.map_append, map_shift_shift]

/-- The operations of the program of a transition without its second stage. -/
def tprogOps (F : FPar) : ℕ :=
  12 * F.P1.nIn + F.P1.total * (390 + 106 * F.d + 1888 * F.s) + midOps F + 1

/-- **The cost of the counted program of a transition without its second stage.** -/
theorem tprogC_cost_le (F : FPar) {M Z b : ℕ} (hM : 1 ≤ M) (hF : Bounded F M) (hZ : 1 ≤ Z)
    (hb : F.nIn0 + b < 2 ^ Z) (h : 16 * M ^ 3 < 2 ^ Z) :
    (tprogC F b).cost ≤ tprogOps F * cB Z := by
  have hM2 : 16 * M ^ 2 ≤ 16 * M ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (by norm_num))
  have h1 := PE.cost_le_of_cdA (E := env F) (b := b) s1aT hM hF.1 (fun _ _ => le_rfl) hZ (by omega)
    (by rw [s1aT_cdA]; simp only [bd]; omega)
  have h2 := (SelT.prog_counted F.P1 (b := F.nIn0 + b) hM hF.2 hZ hb h).2
  have h3 := PE.cost_le_of_cdA (E := env F) (b := b) midT hM hF.1 (fun _ _ => le_rfl) hZ (by omega)
    (by rw [midT_cdA]; exact h)
  have h4 := cN_le_cB (a := F.nIn0) (b := b) (Z := Z) (by omega) (by omega)
  rw [s1aT_ob] at h1
  rw [midT_ob] at h3
  simp only [tprogC, cost_bind, cost_pure, addN_cost, addN_val]
  simp only [tprogOps, add_mul, one_mul]
  have e : F.P1.n = F.d := rfl
  have e2 : F.P1.s = F.s := rfl
  rw [e, e2] at h2
  omega

/-! ### The whole program -/

/-- **The counted program of a transition**, shifted by `b`. -/
def progC (F : FPar) (b : ℕ) : Cnt (List WExp) := do
  let x ← tprogC F b
  let y ← s2aT.evalC (env F) b []
  let b2 ← addN F.o2 b
  let z ← SelT.progT.evalC (SelT.env F.P2) b2 []
  pure (x ++ (y ++ z))

theorem progC_val (F : FPar) (b : ℕ) : (progC F b).val = F.prog.map (shift b) := by
  simp only [progC, val_bind, val_pure, addN_val, PE.evalC_val, SelT.progT_eval, tprogC_val,
    prog_eq F, List.map_append, map_shift_shift]

/-- The operations of the program of a transition. -/
def progOps (F : FPar) : ℕ :=
  tprogOps F + 13 * F.P2.nIn + F.P2.total * (390 + 106 * F.k + 1888 * F.s2) + 1

/-- **The cost of the counted program of a transition.** -/
theorem progC_cost_le (F : FPar) {M Z b : ℕ} (hM : 1 ≤ M) (hF : Bounded2 F M) (hZ : 1 ≤ Z)
    (hb : F.nIn0 + F.o2 + b < 2 ^ Z) (h : 16 * M ^ 3 < 2 ^ Z) :
    (progC F b).cost ≤ progOps F * cB Z := by
  have hM2 : 16 * M ^ 2 ≤ 16 * M ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (by norm_num))
  have h0 := tprogC_cost_le F hM hF.1 hZ (b := b) (by omega) h
  have h1 := PE.cost_le_of_cdA (E := env F) (b := b) s2aT hM hF.1.1 (fun _ _ => le_rfl) hZ (by omega)
    (by rw [s2aT_cdA]; simp only [bd]; omega)
  have h2 := (SelT.prog_counted F.P2 (b := F.o2 + b) hM hF.2 hZ (by omega) h).2
  have h4 := cN_le_cB (a := F.o2) (b := b) (Z := Z) (by omega) (by omega)
  rw [s2aT_ob] at h1
  simp only [progC, cost_bind, cost_pure, addN_cost, addN_val]
  simp only [progOps, add_mul, one_mul]
  have e : F.P2.n = F.k := rfl
  have e2 : F.P2.s = F.s2 := rfl
  rw [e, e2] at h2
  omega

end FPT

end Gen

end LinearQuerySynthesis
