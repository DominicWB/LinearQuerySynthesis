/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.FqT
import LinearQuerySynthesis.FbCirc.RowCirc

/-!
# Counted generation: the template of the row-word block

`RowT.rowT`: the template of the row-word block `RwC.RPar.Row pq pm pu pok o` (the register fields, the prefix counts
and floors, the interval and label tests, the selected records, two gate-field blocks and the two parities). Its
environment has the fourteen fields of the block, the derived offsets, the constants of the four divisions by
constants, the positions and the powers of the gate-field blocks; the constants of the divisions by `j + 1`, `j < L`,
form a natural-number table, and the integer tables hold the powers of two and the numerators of the roots of the
angle searches.

* **`RowT.rowT_eval`**: the template interprets to the block.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC RwC HelpT

namespace RowT

/-- The constant of the division by `m` with shift `t`. -/
def mg (t m : ℕ) : ℕ := (2 ^ t + m - 1) / m

/-- The numbers of the block. -/
def prms (R : RPar) (pq pm pu pok o : ℕ) : List ℕ := [R.W, R.k, R.s, R.L, R.qQ, R.B, R.K₁, R.K₂, R.Kh, R.bF, R.cWB, R.cWc, R.cMA, R.tD, R.Q, R.X, R.nA, R.oB, R.oC, R.oD, R.nPre, mg R.tD R.cWB, mg R.tD R.cWc, mg R.tD R.cMA, mg R.tD R.k, R.K₂ + R.K₁, R.X - 1, R.Q + 1, pq, pm, pu, pok, o, 2 ^ GtC.sF R.bF, 4 ^ GtC.sF R.bF, 2 ^ GtC.pF R.bF, 2 ^ (R.bF - 1), 2 ^ R.bF, R.oG1 o, R.oG2 o, GtC.pH R.qQ (R.oG1 o), GtC.pR R.qQ R.bF (R.oG1 o), GtC.pH R.qQ (R.oG2 o), GtC.pR R.qQ R.bF (R.oG2 o), R.K₁ + R.K₂, R.K₁ + R.K₂ + R.Kh, o + R.oD]

/-- The tables of the block: the powers of two (table `0`) and the numerators of the roots of the angle searches
of the gate-field blocks (tables `1`, `2`). -/
structure Tabs (R : RPar) (tabs : ℕ → ℕ → ℤ) : Prop where
  pw : ∀ i < GtC.Ks R.qQ R.bF, tabs 0 i = 2 ^ i
  re : ∀ s < AngC.nS R.bF, tabs 1 s = AngC.rre (GtC.pF R.bF) (s + 3)
  im : ∀ s < AngC.nS R.bF, tabs 2 s = AngC.rim (GtC.pF R.bF) (s + 3)

/-- The constants of the divisions by `j + 1`, `j < L`. -/
def mgL (R : RPar) : List ℕ := (List.range R.L).map fun j => mg R.tD (j + 1)

/-- The environment of the block: the constants of the divisions by `j + 1` form the natural-number table `0`. -/
def env (R : RPar) (pq pm pu pok o : ℕ) (tabs : ℕ → ℕ → ℤ) : Env :=
  { en := fun i => (prms R pq pm pu pok o).getD i 0, tz := tabs, tn := fun _ j => (mgL R).getD j 0,
    tnB := fun _ => 2 ^ R.tD }

section Prm

variable (R : RPar) (pq pm pu pok o : ℕ) (tabs : ℕ → ℕ → ℤ)

@[simp] theorem en0 : (env R pq pm pu pok o tabs).en 0 = R.W := rfl
@[simp] theorem en1 : (env R pq pm pu pok o tabs).en 1 = R.k := rfl
@[simp] theorem en2 : (env R pq pm pu pok o tabs).en 2 = R.s := rfl
@[simp] theorem en3 : (env R pq pm pu pok o tabs).en 3 = R.L := rfl
@[simp] theorem en4 : (env R pq pm pu pok o tabs).en 4 = R.qQ := rfl
@[simp] theorem en5 : (env R pq pm pu pok o tabs).en 5 = R.B := rfl
@[simp] theorem en6 : (env R pq pm pu pok o tabs).en 6 = R.K₁ := rfl
@[simp] theorem en7 : (env R pq pm pu pok o tabs).en 7 = R.K₂ := rfl
@[simp] theorem en8 : (env R pq pm pu pok o tabs).en 8 = R.Kh := rfl
@[simp] theorem en9 : (env R pq pm pu pok o tabs).en 9 = R.bF := rfl
@[simp] theorem en10 : (env R pq pm pu pok o tabs).en 10 = R.cWB := rfl
@[simp] theorem en11 : (env R pq pm pu pok o tabs).en 11 = R.cWc := rfl
@[simp] theorem en12 : (env R pq pm pu pok o tabs).en 12 = R.cMA := rfl
@[simp] theorem en13 : (env R pq pm pu pok o tabs).en 13 = R.tD := rfl
@[simp] theorem en14 : (env R pq pm pu pok o tabs).en 14 = R.Q := rfl
@[simp] theorem en15 : (env R pq pm pu pok o tabs).en 15 = R.X := rfl
@[simp] theorem en16 : (env R pq pm pu pok o tabs).en 16 = R.nA := rfl
@[simp] theorem en17 : (env R pq pm pu pok o tabs).en 17 = R.oB := rfl
@[simp] theorem en18 : (env R pq pm pu pok o tabs).en 18 = R.oC := rfl
@[simp] theorem en19 : (env R pq pm pu pok o tabs).en 19 = R.oD := rfl
@[simp] theorem en20 : (env R pq pm pu pok o tabs).en 20 = R.nPre := rfl
@[simp] theorem en21 : (env R pq pm pu pok o tabs).en 21 = mg R.tD R.cWB := rfl
@[simp] theorem en22 : (env R pq pm pu pok o tabs).en 22 = mg R.tD R.cWc := rfl
@[simp] theorem en23 : (env R pq pm pu pok o tabs).en 23 = mg R.tD R.cMA := rfl
@[simp] theorem en24 : (env R pq pm pu pok o tabs).en 24 = mg R.tD R.k := rfl
@[simp] theorem en25 : (env R pq pm pu pok o tabs).en 25 = R.K₂ + R.K₁ := rfl
@[simp] theorem en26 : (env R pq pm pu pok o tabs).en 26 = R.X - 1 := rfl
@[simp] theorem en27 : (env R pq pm pu pok o tabs).en 27 = R.Q + 1 := rfl
@[simp] theorem en28 : (env R pq pm pu pok o tabs).en 28 = pq := rfl
@[simp] theorem en29 : (env R pq pm pu pok o tabs).en 29 = pm := rfl
@[simp] theorem en30 : (env R pq pm pu pok o tabs).en 30 = pu := rfl
@[simp] theorem en31 : (env R pq pm pu pok o tabs).en 31 = pok := rfl
@[simp] theorem en32 : (env R pq pm pu pok o tabs).en 32 = o := rfl
@[simp] theorem en33 : (env R pq pm pu pok o tabs).en 33 = 2 ^ GtC.sF R.bF := rfl
@[simp] theorem en34 : (env R pq pm pu pok o tabs).en 34 = 4 ^ GtC.sF R.bF := rfl
@[simp] theorem en35 : (env R pq pm pu pok o tabs).en 35 = 2 ^ GtC.pF R.bF := rfl
@[simp] theorem en36 : (env R pq pm pu pok o tabs).en 36 = 2 ^ (R.bF - 1) := rfl
@[simp] theorem en37 : (env R pq pm pu pok o tabs).en 37 = 2 ^ R.bF := rfl
@[simp] theorem en38 : (env R pq pm pu pok o tabs).en 38 = R.oG1 o := rfl
@[simp] theorem en39 : (env R pq pm pu pok o tabs).en 39 = R.oG2 o := rfl
@[simp] theorem en40 : (env R pq pm pu pok o tabs).en 40 = GtC.pH R.qQ (R.oG1 o) := rfl
@[simp] theorem en41 : (env R pq pm pu pok o tabs).en 41 = GtC.pR R.qQ R.bF (R.oG1 o) := rfl
@[simp] theorem en42 : (env R pq pm pu pok o tabs).en 42 = GtC.pH R.qQ (R.oG2 o) := rfl
@[simp] theorem en43 : (env R pq pm pu pok o tabs).en 43 = GtC.pR R.qQ R.bF (R.oG2 o) := rfl
@[simp] theorem en44 : (env R pq pm pu pok o tabs).en 44 = R.K₁ + R.K₂ := rfl
@[simp] theorem en45 : (env R pq pm pu pok o tabs).en 45 = R.K₁ + R.K₂ + R.Kh := rfl
@[simp] theorem en46 : (env R pq pm pu pok o tabs).en 46 = o + R.oD := rfl

@[simp] theorem tz_eq : (env R pq pm pu pok o tabs).tz = tabs := rfl
theorem tn_eq (t : ℕ) {j : ℕ} (hj : j < R.L) : (env R pq pm pu pok o tabs).tn t j = mg R.tD (j + 1) :=
  getD_map_range _ _ hj

theorem mg_le_two_pow (t j : ℕ) : mg t (j + 1) ≤ 2 ^ t := by
  show (2 ^ t + (j + 1) - 1) / (j + 1) ≤ 2 ^ t
  apply Nat.div_le_of_le_mul
  have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have h2 : 2 ^ t + (j + 1) - 1 = 2 ^ t + j := by omega
  rw [h2]
  nlinarith

theorem tabOK : (env R pq pm pu pok o tabs).TabOK := fun _ j =>
  getD_map_range_le (fun j _ => mg_le_two_pow R.tD j) j

end Prm

/-- `eqW W x y` -/
def eqWT (x y : TE) : TE := .mul (FPT.geZG (.prm 0) (.sub x y)) (FPT.geZG (.prm 0) (.sub y x))

/-- A division by a constant `m` (its constant at the parameter `mg`). -/
def dvT (e : TE) (mg : ℕ) : TE := SelT.divT e (l 0) (.prm mg) (l 0) (.prm 13)

/-- `pCc o x` -/
def pCcT (x : NE) : NE := .add (.add (.prm 32) (.prm 17)) (.mul (l 2) x)

/-- `pFl o x` -/
def pFlT (x : NE) : NE := .add (.add (.add (.prm 32) (.prm 17)) (.mul (l 2) x)) (l 1)

/-- `pEs o x` -/
def pEsT (x : NE) : NE := .add (.add (.prm 32) (.prm 18)) (.mul (l 2) x)

/-- `pDs o x` -/
def pDsT (x : NE) : NE := .add (.add (.add (.prm 32) (.prm 18)) (.mul (l 2) x)) (l 1)

/-- `selE pu o x` -/
def selET (x : NE) : TE :=
  .ite .lt x (.prm 1) (.cst (zl 0)) <|
  .ite .lt x (.add (.prm 1) (.prm 2)) (.var (.add (.prm 30) (.sub x (.prm 1)))) <|
  FPT.geZG (.prm 0) (.sub (.var (.add (.prm 32) (l 12))) (.cst (.ofN (.add (.sub x (.add (.prm 1) (.prm 2))) (l 1)))))

/-- `FgE o x`, the loop variable at depth `kk`. -/
def FgET (kk : ℕ) (x : NE) : TE :=
  .sum (.prm 3) (.mul (.var (.add (.add (.prm 32) (l 15)) (.lv kk)))
    (SelT.divT (.mul (.cst (.ofN (.prm 14))) (.var (pCcT x))) (l 0) (.tab 0 (.lv kk)) (l 0) (.prm 13)))

/-- `FbE o x` -/
def FbET (x : NE) : TE :=
  .mul (.cst (.ofN (.prm 14))) (FPT.geZG (.prm 0) (.sub (.cst (.ofN x)) (.add (.var (.add (.prm 32) (l 6))) (.cst (zl 1)))))

/-- `aE pq pm pu pok o u`, the loop variable at depth `kk`. -/
def aET (kk : ℕ) (u : NE) : TE :=
  .ite .eq u (l 0) (dvT (.var (.prm 28)) 21) <|
  .ite .eq u (l 1) (.sub (.var (.prm 28)) (.mul (.cst (.ofN (.prm 10))) (.var (.add (.prm 32) (l 0))))) <|
  .ite .eq u (l 2) (dvT (.var (.add (.prm 32) (l 0))) 22) <|
  .ite .eq u (l 3) (dvT (.var (.add (.prm 32) (l 2))) 23) <|
  .ite .eq u (l 4) (.sub (.var (.add (.prm 32) (l 2))) (.mul (.cst (.ofN (.prm 12))) (.var (.add (.prm 32) (l 3))))) <|
  .ite .eq u (l 5) (dvT (.var (.add (.prm 32) (l 4))) 24) <|
  .ite .eq u (l 6) (.sub (.var (.add (.prm 32) (l 4))) (.mul (.cst (.ofN (.prm 1))) (.var (.add (.prm 32) (l 5))))) <|
  .ite .eq u (l 7) (.sar (.var (.add (.prm 32) (l 1))) (l 1)) <|
  .ite .eq u (l 8) (.sar (.var (.add (.prm 32) (l 7))) (.prm 4)) <|
  .ite .eq u (l 9) (.sub (.var (.add (.prm 32) (l 7))) (.mul (.cst (.ofN (.prm 14))) (.var (.add (.prm 32) (l 8))))) <|
  .ite .eq u (l 10) (.sar (.var (.add (.prm 32) (l 8))) (.prm 25)) <|
  .ite .eq u (l 11) (.sum (.prm 2) (.var (.add (.prm 30) (.lv kk)))) <|
  .ite .eq u (l 12) (.sub (.var (.add (.prm 32) (l 5))) (.var (.add (.prm 32) (l 11)))) <|
  .ite .eq u (l 13) (.mul (.var (.prm 31)) (.mul (FPT.geZG (.prm 0) (.sub (.var (.add (.prm 32) (l 5))) (.cst (zl 1))))
    (eqWT (.var (.prm 29)) (.var (.add (.prm 32) (l 5)))))) <|
  .ite .eq u (l 14) (.mul (FPT.geZG (.prm 0) (.sub (.cst (.ofN (.prm 26))) (.var (.add (.prm 32) (l 10))))) (.var (.add (.prm 32) (l 10)))) <|
  eqWT (.var (.add (.prm 32) (l 5))) (.cst (.ofN (.sub u (l 14))))

/-- `bE pu o v`, the loop variable at depth `kk`. -/
def bET (kk : ℕ) (v : NE) : TE :=
  .ite .eq (.mod v (l 2)) (l 0)
    (.ite .eq (.div v (l 2)) (l 0) (.cst (zl 0))
      (.add (.var (pCcT (.sub (.div v (l 2)) (l 1)))) (selET (.sub (.div v (l 2)) (l 1)))))
    (.add (.mul (.var (.add (.prm 32) (l 13))) (FgET kk (.div v (l 2))))
      (.mul (.sub (.cst (zl 1)) (.var (.add (.prm 32) (l 13)))) (FbET (.div v (l 2)))))

/-- `cE o v` -/
def cET (v : NE) : TE :=
  .ite .eq (.mod v (l 2)) (l 0)
    (.mul (FPT.geZG (.prm 0) (.sub (.var (.add (.prm 32) (l 9))) (.var (pFlT (.div v (l 2))))))
      (FPT.geZG (.prm 0) (.sub (.sub (.var (pFlT (.add (.div v (l 2)) (l 1)))) (.var (.add (.prm 32) (l 9)))) (.cst (zl 1)))))
    (eqWT (.var (.add (.prm 32) (l 14))) (.cst (.ofN (.div v (l 2)))))

/-- `dE o j`, the loop variable at depth `kk`. -/
def dET (kk : ℕ) (j : NE) : TE :=
  .ite .eq j (l 0) (.sum (.prm 15) (.mul (.var (pEsT (.lv kk))) (.cst (.ofN (.lv kk))))) <|
  .ite .eq j (l 1) (.sum (.prm 15) (.mul (.var (pEsT (.lv kk))) (.var (pFlT (.lv kk))))) <|
  .ite .eq j (l 2) (.sum (.prm 15) (.mul (.var (pEsT (.lv kk))) (.var (pFlT (.add (.lv kk) (l 1)))))) <|
  .ite .eq j (l 3) (.sub (.var (.add (.prm 46) (l 2))) (.var (.add (.prm 46) (l 1)))) <|
  .ite .eq j (l 4) (.sum (.prm 15) (.mul (.var (pDsT (.lv kk))) (.var (pFlT (.lv kk))))) <|
  .ite .eq j (l 5) (.sum (.prm 15) (.mul (.var (pDsT (.lv kk))) (.var (pFlT (.add (.lv kk) (l 1)))))) <|
  .ite .eq j (l 6) (.sub (.var (.add (.prm 46) (l 5))) (.var (.add (.prm 46) (l 4)))) <|
  .ite .eq j (l 7) (.mul (.cst (.ofN (.prm 5))) (.add (.var (.add (.prm 46) (l 3))) (.mul (.cst (.ofN (.prm 27))) (.var (.add (.prm 46) (l 1)))))) <|
  .mul (.cst (.ofN (.prm 5))) (.add (.var (.add (.prm 46) (l 6))) (.mul (.cst (.ofN (.prm 27))) (.var (.add (.prm 46) (l 4)))))

/-- `preE pq pm pu pok o u`, the loop variable at depth `kk`. -/
def preET (kk : ℕ) (u : NE) : TE :=
  .ite .lt u (.prm 16) (aET kk u) <|
  .ite .lt u (.prm 18) (bET kk (.sub u (.prm 17))) <|
  .ite .lt u (.prm 19) (cET (.sub u (.prm 18))) <|
  dET kk (.sub u (.prm 19))

/-- `parE o u`, the loop variable at depth `kk`. -/
def parET (kk : ℕ) (u : NE) : TE :=
  .ite .eq u (l 0)
    (.add (.add (.add (TermT.bitDotT kk (.prm 46) (l 0) (.prm 6)) (TermT.bitDotT kk (.add (.prm 46) (l 7)) (.prm 6) (.prm 7)))
      (TermT.bitDotT kk (.prm 40) (.prm 44) (.prm 8))) (TermT.bitDotT kk (.prm 41) (.prm 45) (.prm 9)))
    (.add (.add (TermT.bitDotT kk (.add (.prm 46) (l 8)) (.prm 6) (.prm 7)) (TermT.bitDotT kk (.prm 42) (.prm 44) (.prm 8)))
      (TermT.bitDotT kk (.prm 43) (.prm 45) (.prm 9)))

/-- The words before the gate blocks. -/
def preP : PE := .ofFn (.prm 20) (preET 1 (.lv 0))

/-- The first gate-field block. -/
def gate1P : PE :=
  gateT 0 (.prm 0) (.prm 4) (.prm 9) (.add (.prm 46) (l 3)) (.prm 38) (.prm 33) (.prm 34) (.prm 35) (.prm 36) (.prm 37) 1 2 0

/-- The second gate-field block. -/
def gate2P : PE :=
  gateT 0 (.prm 0) (.prm 4) (.prm 9) (.add (.prm 46) (l 6)) (.prm 39) (.prm 33) (.prm 34) (.prm 35) (.prm 36) (.prm 37) 1 2 0

/-- The two parity words. -/
def parP : PE := .ofFn (l 2) (parET 1 (.lv 0))

/-- **The template of the row-word block.** -/
def rowT : PE := .app (.app (.app preP gate1P) gate2P) parP

/-! ### The template interprets to the block -/

theorem bitET_evalE (E : Env) (ctx : List ℕ) (pv m : NE) :
    (TermT.bitET pv m).eval E ctx = TmC.TPar.bitE (pv.eval E ctx) (m.eval E ctx) := by
  simp [TermT.bitET, TE.eval, NE.eval, ZE.eval, TmC.TPar.bitE]

theorem bitDotT_evalE (E : Env) (ctx : List ℕ) {pv q K : NE} (hpv : pv.LvLt ctx.length)
    (hq : q.LvLt ctx.length) :
    (TermT.bitDotT ctx.length pv q K).eval E ctx =
      TmC.TPar.bitDot (pv.eval E ctx) (q.eval E ctx) (K.eval E ctx) := by
  simp only [TermT.bitDotT, TE.eval, bitET_evalE, NE.eval, SelT.getD_snoc_self, NE.eval_snoc _ hpv,
    NE.eval_snoc _ hq, TmC.TPar.bitDot]

section Val

variable (R : RPar) (pq pm pu pok o : ℕ) (tabs : ℕ → ℕ → ℤ)

local notation "𝔼" => env R pq pm pu pok o tabs

theorem Tabs.gate (hT : Tabs R tabs) : GateTabs (env R pq pm pu pok o tabs) R.qQ R.bF 1 2 0 :=
  ⟨fun i hi => hT.pw i hi, ⟨fun s hs => hT.re s hs, fun s hs => hT.im s hs, fun i hi => hT.pw i (by gomega)⟩⟩

theorem eqWT_eval (ctx : List ℕ) (x y : TE) :
    (eqWT x y).eval 𝔼 ctx = Prm.eqW R.W (x.eval 𝔼 ctx) (y.eval 𝔼 ctx) := by
  simp [eqWT, TE.eval, NE.eval, Prm.eqW]

theorem dvT_eval (ctx : List ℕ) (e : TE) {i m : ℕ} (hi : (env R pq pm pu pok o tabs).en i = mg R.tD m) :
    (dvT e i).eval 𝔼 ctx = divE (e.eval 𝔼 ctx) m 0 R.tD := by
  rw [dvT, SelT.divT_eval _ _ _ m (by simp [NE.eval]) (by simp [NE.eval, hi, mg])]
  simp [NE.eval]

theorem dvB_eval (ctx : List ℕ) (e : TE) : (dvT e 21).eval 𝔼 ctx = divE (e.eval 𝔼 ctx) R.cWB 0 R.tD :=
  dvT_eval R pq pm pu pok o tabs ctx e rfl
theorem dvC_eval (ctx : List ℕ) (e : TE) : (dvT e 22).eval 𝔼 ctx = divE (e.eval 𝔼 ctx) R.cWc 0 R.tD :=
  dvT_eval R pq pm pu pok o tabs ctx e rfl
theorem dvM_eval (ctx : List ℕ) (e : TE) : (dvT e 23).eval 𝔼 ctx = divE (e.eval 𝔼 ctx) R.cMA 0 R.tD :=
  dvT_eval R pq pm pu pok o tabs ctx e rfl
theorem dvK_eval (ctx : List ℕ) (e : TE) : (dvT e 24).eval 𝔼 ctx = divE (e.eval 𝔼 ctx) R.k 0 R.tD :=
  dvT_eval R pq pm pu pok o tabs ctx e rfl

theorem pCcT_eval (ctx : List ℕ) (x : NE) : (pCcT x).eval 𝔼 ctx = R.pCc o (x.eval 𝔼 ctx) := by
  simp [pCcT, NE.eval, RPar.pCc]
theorem pFlT_eval (ctx : List ℕ) (x : NE) : (pFlT x).eval 𝔼 ctx = R.pFl o (x.eval 𝔼 ctx) := by
  simp [pFlT, NE.eval, RPar.pFl]
theorem pEsT_eval (ctx : List ℕ) (x : NE) : (pEsT x).eval 𝔼 ctx = R.pEs o (x.eval 𝔼 ctx) := by
  simp [pEsT, NE.eval, RPar.pEs]
theorem pDsT_eval (ctx : List ℕ) (x : NE) : (pDsT x).eval 𝔼 ctx = R.pDs o (x.eval 𝔼 ctx) := by
  simp [pDsT, NE.eval, RPar.pDs]

theorem selET_eval (ctx : List ℕ) (x : NE) : (selET x).eval 𝔼 ctx = R.selE pu o (x.eval 𝔼 ctx) := by
  simp only [selET, TE.eval, NE.eval, ZE.eval, Cmp.sel_lt, FPT.geZG_eval, RPar.selE, en0, en1, en2, en30,
    en32]
  split_ifs <;> simp

theorem FgET_eval (ctx : List ℕ) {x : NE} (hx : x.LvLt ctx.length) :
    (FgET ctx.length x).eval 𝔼 ctx = R.FgE o (x.eval 𝔼 ctx) := by
  simp only [FgET, TE.eval, NE.eval, RPar.FgE, SelT.getD_snoc_self, en3, en32]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [SelT.divT_eval _ _ _ (j + 1) (by simp [NE.eval])
    (by simp only [NE.eval, SelT.getD_snoc_self, tn_eq R pq pm pu pok o tabs 0 (List.mem_range.1 hj), mg, en13])]
  simp [TE.eval, NE.eval, ZE.eval, pCcT_eval, NE.eval_snoc _ hx]

theorem FbET_eval (ctx : List ℕ) (x : NE) : (FbET x).eval 𝔼 ctx = R.FbE o (x.eval 𝔼 ctx) := by
  simp [FbET, TE.eval, NE.eval, ZE.eval, RPar.FbE]

theorem aET_eval (ctx : List ℕ) (u : NE) :
    (aET ctx.length u).eval 𝔼 ctx = R.aE pq pm pu pok o (u.eval 𝔼 ctx) := by
  simp only [aET, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, dvB_eval, dvC_eval, dvM_eval, dvK_eval,
    eqWT_eval, FPT.geZG_eval, SelT.getD_snoc_self, en0, en1, en2, en4, en10, en12, en14, en25, en26, en28,
    en29, en30, en31, en32]
  generalize u.eval 𝔼 ctx = x
  match x with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | 14 => rfl
  | j + 15 => simp [RPar.aE]

theorem bET_eval (ctx : List ℕ) {v : NE} (hv : v.LvLt ctx.length) :
    (bET ctx.length v).eval 𝔼 ctx = R.bE pu o (v.eval 𝔼 ctx) := by
  simp only [bET, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, RPar.bE, selET_eval, FbET_eval, pCcT_eval, en32]
  rw [FgET_eval R pq pm pu pok o tabs ctx (by simp [NE.LvLt, hv])]
  split_ifs <;> simp [NE.eval]

theorem cET_eval (ctx : List ℕ) (v : NE) : (cET v).eval 𝔼 ctx = R.cE o (v.eval 𝔼 ctx) := by
  simp only [cET, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, RPar.cE, FPT.geZG_eval, pFlT_eval, eqWT_eval,
    en0, en32]
  split_ifs <;> simp

theorem dET_eval (ctx : List ℕ) (j : NE) : (dET ctx.length j).eval 𝔼 ctx = R.dE o (j.eval 𝔼 ctx) := by
  simp only [dET, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, RPar.dE, pEsT_eval, pDsT_eval, pFlT_eval,
    SelT.getD_snoc_self, en5, en15, en27, en46]

theorem preET_eval (ctx : List ℕ) {u : NE} (hu : u.LvLt ctx.length) :
    (preET ctx.length u).eval 𝔼 ctx = R.preE pq pm pu pok o (u.eval 𝔼 ctx) := by
  simp only [preET, TE.eval, NE.eval, Cmp.sel_lt, RPar.preE, aET_eval, cET_eval, dET_eval, en16, en18,
    en19]
  rw [bET_eval R pq pm pu pok o tabs ctx (by simp [NE.LvLt, hu])]
  simp [NE.eval]

theorem parET_eval (ctx : List ℕ) (u : NE) : (parET ctx.length u).eval 𝔼 ctx = R.parE o (u.eval 𝔼 ctx) := by
  simp only [parET, TE.eval, NE.eval, Cmp.sel_eq, RPar.parE]
  rw [bitDotT_evalE _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt]),
    bitDotT_evalE _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt]),
    bitDotT_evalE _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt]),
    bitDotT_evalE _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt]),
    bitDotT_evalE _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt]),
    bitDotT_evalE _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt]),
    bitDotT_evalE _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt])]
  simp [NE.eval]

theorem preP_eval : preP.eval 𝔼 [] = List.ofFn (fun u : Fin R.nPre => R.preE pq pm pu pok o u) := by
  rw [ofFn_eq_range (f := R.preE pq pm pu pok o)]
  simp only [preP, PE.eval, NE.eval, en20]
  refine List.map_congr_left fun u _ => ?_
  have := preET_eval R pq pm pu pok o tabs [u] (u := .lv 0) (by simp [NE.LvLt])
  simpa [NE.eval] using this

theorem gate1P_eval (hT : Tabs R tabs) :
    gate1P.eval 𝔼 [] = GtC.Gate R.W R.qQ R.bF (o + R.oD + 3) (R.oG1 o) := by
  rw [gate1P]
  erw [gateT_eval 𝔼 [] (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.eval])
    (by simp [NE.eval]) (by simp [NE.eval]) (by simp [NE.eval]) (by simp [NE.eval])
    (by simpa [NE.eval] using Tabs.gate R pq pm pu pok o tabs hT)]
  simp [NE.eval]

theorem gate2P_eval (hT : Tabs R tabs) :
    gate2P.eval 𝔼 [] = GtC.Gate R.W R.qQ R.bF (o + R.oD + 6) (R.oG2 o) := by
  rw [gate2P]
  erw [gateT_eval 𝔼 [] (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.eval])
    (by simp [NE.eval]) (by simp [NE.eval]) (by simp [NE.eval]) (by simp [NE.eval])
    (by simpa [NE.eval] using Tabs.gate R pq pm pu pok o tabs hT)]
  simp [NE.eval]

theorem parP_eval : parP.eval 𝔼 [] = List.ofFn (fun u : Fin 2 => R.parE o u) := by
  rw [ofFn_eq_range (f := R.parE o)]
  simp only [parP, PE.eval, NE.eval]
  refine List.map_congr_left fun u _ => ?_
  have := parET_eval R pq pm pu pok o tabs [u] (.lv 0)
  simpa [NE.eval] using this

/-- **The template interprets to the row-word block.** -/
theorem rowT_eval (hT : Tabs R tabs) : rowT.eval 𝔼 [] = R.Row pq pm pu pok o := by
  simp only [rowT, PE.eval, RPar.Row, preP_eval, gate1P_eval R pq pm pu pok o tabs hT,
    gate2P_eval R pq pm pu pok o tabs hT, parP_eval]

end Val

end RowT

end Gen

end LinearQuerySynthesis
