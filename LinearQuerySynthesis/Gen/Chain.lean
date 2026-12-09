/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.FPCost
import LinearQuerySynthesis.FbCirc.OracleVal

/-!
# Counted generation: the chain of transition blocks

The blocks of the transitions (`Prm.blocks`): for each transition, from the top down, its sources
(the supplied matrix at the top, the outputs of the block above otherwise, and the decoded grid)
followed by its program, shifted to the start of its block.

The supplied matrix is read as an array of `2N²` integers (row-major, the real and imaginary parts
interleaved): `topV u` is a read of cell `u`.

* `ChainT.srcT`: the template of the sources of a transition; `srcT_eval`.
* **`ChainT.blocksC`**: the counted chain; **`blocksC_val`**: it is `Prm.blocks`;
  **`blocksC_cost_le`**: its cost is at most `blocksOps · cB Z`.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp SelC FbC Prm

attribute [local irreducible] Exec.cN

namespace ChainT

variable (n p : ℕ)

/-- The environment of the sources of transition `c`: `2d²`, `widthX + 7`, `c`, `LW`, the start
`B` of the outputs of the block above and `nIn0`; the table of the supplied matrix. -/
def env (W E1 c B : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) : Env :=
  { en := fun i => [2 * ((trF n p W E1 c).d * (trF n p W E1 c).d), widthX n p + 7, c, LW n p, B,
      (trF n p W E1 c).nIn0].getD i 0,
    tz := fun _ u => topV n p Uin u }

/-- A source: the supplied matrix (`top`) or the outputs of the block above, then the grid. -/
def srcET (top : Bool) (u : NE) : TE :=
  .ite .lt u (.prm 0) (if top then .cst (.tab 0 u) else .var (.add (.prm 4) u))
    (.var (.add (.prm 1) (.add (.mul (.prm 2) (.prm 3)) (.add (.lit 6) (.sub u (.prm 0))))))

/-- **The sources of a transition.** -/
def srcT (top : Bool) : PE := .ofFn (.prm 5) (srcET top (.lv 0))

/-- The sources above a transition: the supplied matrix, or the outputs of the block above. -/
def vsrcOf (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    Option ℕ → ℕ → WExp
  | none => vtop n p Uin
  | some B => fun u => var (B + u)

theorem srcT_eval (W E1 c : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (src : Option ℕ) :
    (srcT src.isNone).eval (env n p W E1 c (src.getD 0) Uin) [] =
      List.ofFn (fun u : Fin (trF n p W E1 c).nIn0 =>
        srcOf n p W E1 c (vsrcOf n p Uin src) (zsrcD n p) u) := by
  rw [ofFn_eq_range (f := srcOf n p W E1 c (vsrcOf n p Uin src) (zsrcD n p))]
  simp only [srcT, PE.eval, NE.eval, env]
  refine List.map_congr_left fun u _ => ?_
  simp only [srcET, TE.eval, NE.eval, Cmp.sel_lt, srcOf, zsrcD, dL, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  cases src with
  | none => simp [vsrcOf, vtop, TE.eval, ZE.eval, NE.eval]
  | some B => simp [vsrcOf, TE.eval, NE.eval]

theorem srcT_cdA (top : Bool) : (srcT top).cdA [] = (9, 2) := by cases top <;> decide

theorem srcT_ob_le (W E1 c B : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (top : Bool) : (srcT top).ob (env n p W E1 c B Uin) [] ≤ 10 * (trF n p W E1 c).nIn0 := by
  cases top <;> simp only [srcT, srcET, PE.ob, TE.ob, NE.ob, NE.vb, ZE.ob, env, List.getD_cons_zero,
    List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte] <;> omega

/-! ### The chain -/

/-- **The counted chain of transition blocks**: transitions `c - 1, …, 0` from `b` down, the
sources of the first one given by `src`. -/
def blocksC (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    ℕ → ℕ → Option ℕ → Cnt (List WExp)
  | 0, _, _ => pure []
  | c + 1, b, src => do
    let s ← (srcT src.isNone).evalC (env n p W E1 c (src.getD 0) Uin) 0 []
    let t ← FPT.tprogC (trF n p W E1 c) b
    let b' ← addN b (trF n p W E1 c).o2
    let B ← addN b (trF n p W E1 c).oF
    let rest ← blocksC W E1 Uin c b' (some B)
    pure (s ++ t ++ rest)

/-- **The counted chain is the chain of blocks.** -/
theorem blocksC_val (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    ∀ (c b : ℕ) (src : Option ℕ),
      (blocksC n p W E1 Uin c b src).val = blocks n p W E1 (zsrcD n p) c b (vsrcOf n p Uin src)
  | 0, _, _ => rfl
  | c + 1, b, src => by
    simp only [blocksC, val_bind, val_pure, addN_val, PE.evalC_val_zero, srcT_eval,
      FPT.tprogC_val, blocksC_val W E1 Uin c, blocks, FPar.tblock]
    rfl

/-- The operations of one level. -/
def levOps (W E1 c : ℕ) : ℕ := 10 * (trF n p W E1 c).nIn0 + FPT.tprogOps (trF n p W E1 c) + 2

/-- The operations of the chain. -/
def blocksOps (W E1 : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => levOps n p W E1 c + blocksOps W E1 c

/-- **The cost of the counted chain**: at most `blocksOps · cB Z` when every parameter of every
level, every block end and every entry of the supplied matrix is at most `M`, and
`16 M³ < 2^Z`. -/
theorem blocksC_cost_le (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    {M Z : ℕ} (hM : 1 ≤ M) (hZ : 1 ≤ Z) (h : 16 * M ^ 3 < 2 ^ Z) (hW : widthX n p + 7 ≤ M)
    (hLW : LW n p ≤ M) (htop : ∀ u, (topV n p Uin u).natAbs ≤ M) :
    ∀ (c b : ℕ) (src : Option ℕ), c ≤ M → src.getD 0 ≤ M →
      (∀ i < c, FPT.Bounded (trF n p W E1 i) M) →
      (∀ i < c, bAt n p W E1 c b i + (trF n p W E1 i).o2 + (trF n p W E1 i).nIn0 ≤ M) →
      (blocksC n p W E1 Uin c b src).cost ≤ blocksOps n p W E1 c * cB Z
  | 0, _, _, _, _, _, _ => by simp [blocksC, blocksOps]
  | c + 1, b, src, hc, hs, hF, hpos => by
    have hM3 : M ≤ 16 * M ^ 3 := by have := Nat.le_self_pow (by norm_num : 3 ≠ 0) M; omega
    have hM2 : 16 * M ^ 2 ≤ 16 * M ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (by norm_num))
    have hp := hpos c (by omega)
    rw [bAt_self] at hp
    have hoF : (trF n p W E1 c).oF ≤ (trF n p W E1 c).o2 := by simp only [FPar.o2]; omega
    have hdd : 2 * ((trF n p W E1 c).d * (trF n p W E1 c).d) ≤ (trF n p W E1 c).nIn0 := by
      simp only [FPar.nIn0]; omega
    have hE : EnvB (env n p W E1 c (src.getD 0) Uin) M := by
      refine ⟨⟨fun i => ?_, fun _ _ => by simp [env]⟩, fun _ => by simp [env], fun _ u => htop u⟩
      simp only [env]
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp <;> omega
    have h1 := PE.cost_le_of_cdA (E := env n p W E1 c (src.getD 0) Uin) (b := 0) (srcT src.isNone)
      hM hE (fun _ _ => le_rfl) hZ (by positivity)
      (by rw [srcT_cdA]; simp only [bd]; omega)
    have h2 := FPT.tprogC_cost_le (trF n p W E1 c) (b := b) hM (hF c (by omega)) hZ (by omega) h
    have h3 := cN_le_cB (a := b) (b := (trF n p W E1 c).o2) (Z := Z) (by omega) (by omega)
    have h4 := cN_le_cB (a := b) (b := (trF n p W E1 c).oF) (Z := Z) (by omega) (by omega)
    have ih := blocksC_cost_le W E1 Uin hM hZ h hW hLW htop c (b + (trF n p W E1 c).o2)
      (some (b + (trF n p W E1 c).oF)) (by omega) (by simp; omega)
      (fun i hi => hF i (by omega))
      (fun i hi => by
        have := hpos i (by omega)
        rw [bAt, ite_eq_right (by omega)] at this
        exact this)
    have h5 := srcT_ob_le n p W E1 c (src.getD 0) Uin src.isNone
    simp only [blocksC, cost_bind, cost_pure, addN_cost, addN_val, blocksOps, levOps]
    have h6 : (srcT src.isNone).ob (env n p W E1 c (src.getD 0) Uin) [] * cB Z ≤
        10 * (trF n p W E1 c).nIn0 * cB Z := Nat.mul_le_mul_right _ h5
    rw [add_mul, add_mul, add_mul]
    omega

end ChainT

end Gen

end LinearQuerySynthesis
