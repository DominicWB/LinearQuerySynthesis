/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.FPT
import LinearQuerySynthesis.FbCirc.OracleVal

/-!
# Counted generation: the templates of the decoder and of the output block

* `DecT.decT`: the template of the decoder `Prm.Dec` (the address number, the level and kind fields, the register
  and the fields of every level by divisions by public constants). Its environment has sixteen numbers, four tables
  over the levels (the constants of the divisions by `c_R(c)`, `c_E(c)`, `c_low(c)` and the numbers `c_E(c)`) and the
  table of the powers `2^l`, `l < A_w`. `DecT.decT_eval`: it interprets to `Prm.Dec`.
* `OutT.outT`: the template of the output block `Prm.Out` (the destination words of every level, their sum, its bits,
  the parity with the mask). Its environment has seven numbers and four tables over the levels (the dimensions
  `dimL (c + 1)`, the starts of the inputs and of the outputs of the first stage, the starts of the blocks).
  `OutT.outT_eval`: it interprets to `Prm.Out`.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp SelC FbC Prm

/-! ### The decoder -/

namespace DecT

variable (n p : ℕ)

/-- The constant of the division by `m` at the shift `tD`. -/
def mg (m : ℕ) : ℕ := (2 ^ tD n p + m - 1) / m

/-- The numbers of the decoder. -/
def prms (W : ℕ) : List ℕ :=
  [widthX n p, Aw n p, Km n p, tD n p, mg n p (2 ^ n * cRTop n p), 8 * (J n + 1) - 1, mg n p (cRTop n p), cRTop n p, LW n p, KM n p * (L n p + 1), 2 ^ (KM n p * (L n p + 1)), KM n p * L n p, KM n p, 2 ^ KM n p, nDec n p, W]

/-- The tables of the decoder over the levels. -/
def tabs : ℕ → List ℕ
  | 0 => (List.range (J n)).map fun c => mg n p (cR n p c)
  | 1 => (List.range (J n)).map (cE n p)
  | 2 => (List.range (J n)).map fun c => mg n p (cE n p c)
  | 3 => (List.range (J n)).map fun c => mg n p (cLow n p c)
  | _ => []

/-- The powers `2^l`, `l < A_w`. -/
def pows : List ℤ := (List.range (Aw n p)).map fun l => (2 : ℤ) ^ l

/-- The environment of the decoder. -/
def env (W : ℕ) : Env :=
  { en := fun i => (prms n p W).getD i 0, tz := fun _ i => (pows n p).getD i 0,
    tn := fun t i => (tabs n p t).getD i 0, tnB := fun t => lmax (tabs n p t) }

section Prm

variable (W : ℕ)

@[simp] theorem en0 : (env n p W).en 0 = widthX n p := rfl
@[simp] theorem en1 : (env n p W).en 1 = Aw n p := rfl
@[simp] theorem en2 : (env n p W).en 2 = Km n p := rfl
@[simp] theorem en3 : (env n p W).en 3 = tD n p := rfl
@[simp] theorem en4 : (env n p W).en 4 = mg n p (2 ^ n * cRTop n p) := rfl
@[simp] theorem en5 : (env n p W).en 5 = 8 * (J n + 1) - 1 := rfl
@[simp] theorem en6 : (env n p W).en 6 = mg n p (cRTop n p) := rfl
@[simp] theorem en7 : (env n p W).en 7 = cRTop n p := rfl
@[simp] theorem en8 : (env n p W).en 8 = LW n p := rfl
@[simp] theorem en9 : (env n p W).en 9 = KM n p * (L n p + 1) := rfl
@[simp] theorem en10 : (env n p W).en 10 = 2 ^ (KM n p * (L n p + 1)) := rfl
@[simp] theorem en11 : (env n p W).en 11 = KM n p * L n p := rfl
@[simp] theorem en12 : (env n p W).en 12 = KM n p := rfl
@[simp] theorem en13 : (env n p W).en 13 = 2 ^ KM n p := rfl
@[simp] theorem en14 : (env n p W).en 14 = nDec n p := rfl
@[simp] theorem en15 : (env n p W).en 15 = W := rfl
@[simp] theorem tn_eq (t i : ℕ) : (env n p W).tn t i = (tabs n p t).getD i 0 := rfl
@[simp] theorem tz_eq (t i : ℕ) : (env n p W).tz t i = (pows n p).getD i 0 := rfl

end Prm

theorem tabOK (W : ℕ) : (env n p W).TabOK := fun _ _ => getD_le_lmax _ _

/-- A natural-number literal. -/
abbrev l (k : ℕ) : NE := .lit k

/-- An integer literal. -/
abbrev zl (k : ℕ) : ZE := .ofN (.lit k)

/-- `dL c k` -/
def dLT (c k : NE) : NE := .add (.add (.prm 0) (l 7)) (.add (.mul c (.prm 8)) k)

@[simp] theorem dLT_eval (W : ℕ) (ctx : List ℕ) (c k : NE) :
    (dLT c k).eval (env n p W) ctx = dL n p (c.eval (env n p W) ctx) (k.eval (env n p W) ctx) := rfl

/-- `levE c k` -/
def levET (c k : NE) : TE :=
  .ite .eq k (l 0) (SelT.divT (.var (.add (.prm 0) (l 6))) (l 0) (.tab 0 c) (l 0) (.prm 3)) <|
  .ite .eq k (l 1) (SelT.divT (.var (dLT c (l 0))) (l 0) (.tab 2 c) (l 0) (.prm 3)) <|
  .ite .eq k (l 2) (.sub (.var (dLT c (l 0))) (.mul (.cst (.ofN (.tab 1 c))) (.var (dLT c (l 1))))) <|
  .ite .eq k (l 3) (SelT.divT (.var (dLT c (l 2))) (l 0) (.tab 3 c) (l 0) (.prm 3)) <|
  .ite .eq k (l 4) (.sar (.var (dLT c (l 3))) (.prm 9)) <|
  .ite .eq k (l 5) (.sub (.var (dLT c (l 3))) (.mul (.cst (.ofN (.prm 10))) (.var (dLT c (l 4))))) <|
  .ite .eq k (l 6) (.sar (.var (dLT c (l 5))) (.prm 11)) <|
  .sub (.sar (.var (dLT c (l 5))) (.mul (.prm 12) (.sub k (l 7))))
    (.mul (.cst (.ofN (.prm 13))) (.sar (.var (dLT c (l 5))) (.mul (.prm 12) (.add (.sub k (l 7)) (l 1)))))

theorem levET_eval (W : ℕ) (ctx : List ℕ) (c k : NE) (hc : c.eval (env n p W) ctx < J n) :
    (levET c k).eval (env n p W) ctx =
      levE n p (c.eval (env n p W) ctx) (k.eval (env n p W) ctx) := by
  simp only [levET, TE.eval, NE.eval, Cmp.sel_eq, levE]
  by_cases h0 : k.eval (env n p W) ctx = 0
  · simp only [h0, ↓reduceIte]
    rw [SelT.divT_eval _ _ _ (cR n p (c.eval (env n p W) ctx)) (by simp [NE.eval])
      (by simp only [NE.eval, tn_eq, tabs, getD_map_range _ _ hc, mg, en3])]
    simp [TE.eval, NE.eval]
  simp only [h0, ↓reduceIte]
  by_cases h1 : k.eval (env n p W) ctx = 1
  · simp only [h1, ↓reduceIte]
    rw [SelT.divT_eval _ _ _ (cE n p (c.eval (env n p W) ctx)) (by simp [NE.eval])
      (by simp only [NE.eval, tn_eq, tabs, getD_map_range _ _ hc, mg, en3])]
    simp [TE.eval, NE.eval]
  simp only [h1, ↓reduceIte]
  by_cases h2 : k.eval (env n p W) ctx = 2
  · have ht : (NE.tab 1 c).eval (env n p W) ctx = cE n p (c.eval (env n p W) ctx) := by
      simp only [NE.eval, tn_eq, tabs, getD_map_range _ _ hc]
    simp [h2, ZE.eval, ht]
    simp [NE.eval]
  simp only [h2, ↓reduceIte]
  by_cases h3 : k.eval (env n p W) ctx = 3
  · simp only [h3, ↓reduceIte]
    rw [SelT.divT_eval _ _ _ (cLow n p (c.eval (env n p W) ctx)) (by simp [NE.eval])
      (by simp only [NE.eval, tn_eq, tabs, getD_map_range _ _ hc, mg, en3])]
    simp [TE.eval, NE.eval]
  simp only [h3, ↓reduceIte]
  by_cases h4 : k.eval (env n p W) ctx = 4
  · simp [h4, NE.eval]
  simp only [h4, ↓reduceIte]
  by_cases h5 : k.eval (env n p W) ctx = 5
  · simp [h5, ZE.eval, NE.eval]
  simp only [h5, ↓reduceIte]
  by_cases h6 : k.eval (env n p W) ctx = 6
  · simp [h6, NE.eval]
  simp only [h6, ↓reduceIte]
  simp [ZE.eval, NE.eval]

/-- `decE W u`, the loop variable at depth `k`. -/
def decET (k : ℕ) (u : NE) : TE :=
  .ite .eq u (l 0) (.sum (.prm 1) (.mul (.cst (.tab 0 (.lv k))) (.var (.add (.prm 2) (.lv k))))) <|
  .ite .eq u (l 1) (SelT.divT (.var (.prm 0)) (l 0) (.prm 4) (l 0) (.prm 3)) <|
  .ite .eq u (l 2) (FPT.geZG (.prm 15) (.sub (.cst (.ofN (.prm 5))) (.var (.add (.prm 0) (l 1))))) <|
  .ite .eq u (l 3) (.sar (.var (.add (.prm 0) (l 1))) (l 3)) <|
  .ite .eq u (l 4)
    (.sub (.var (.add (.prm 0) (l 1))) (.mul (.cst (zl 8)) (.var (.add (.prm 0) (l 3))))) <|
  .ite .eq u (l 5) (SelT.divT (.var (.prm 0)) (l 0) (.prm 6) (l 0) (.prm 3)) <|
  .ite .eq u (l 6)
    (.sub (.var (.prm 0)) (.mul (.cst (.ofN (.prm 7))) (.var (.add (.prm 0) (l 5))))) <|
  levET (.div (.sub u (l 7)) (.prm 8)) (.mod (.sub u (l 7)) (.prm 8))

theorem decET_eval (W : ℕ) (ctx : List ℕ) {u : NE} (hu : u.LvLt ctx.length)
    (hlt : u.eval (env n p W) ctx < nDec n p) :
    (decET ctx.length u).eval (env n p W) ctx = decE n p W (u.eval (env n p W) ctx) := by
  have _ := hu  -- not needed by this proof; kept in the statement
  simp only [decET, TE.eval, NE.eval, Cmp.sel_eq, decE]
  by_cases h0 : u.eval (env n p W) ctx = 0
  · simp only [h0, ↓reduceIte, en1]
    congr 1
    refine List.map_congr_left fun l' hl' => ?_
    have hp : (pows n p).getD l' 0 = 2 ^ l' := getD_map_range _ _ (List.mem_range.1 hl')
    simp only [ZE.eval, NE.eval, tz_eq, SelT.getD_snoc_self, hp, en2]
  simp only [h0, ↓reduceIte]
  by_cases h1 : u.eval (env n p W) ctx = 1
  · simp only [h1, ↓reduceIte]
    rw [SelT.divT_eval _ _ _ (2 ^ n * cRTop n p) (by simp [NE.eval]) (by simp [NE.eval, mg])]
    simp [TE.eval, NE.eval]
  simp only [h1, ↓reduceIte]
  by_cases h2 : u.eval (env n p W) ctx = 2
  · simp [h2, TE.eval, ZE.eval, NE.eval]
  simp only [h2, ↓reduceIte]
  by_cases h3 : u.eval (env n p W) ctx = 3
  · simp [h3]
  simp only [h3, ↓reduceIte]
  by_cases h4 : u.eval (env n p W) ctx = 4
  · simp [h4, ZE.eval, NE.eval]
  simp only [h4, ↓reduceIte]
  by_cases h5 : u.eval (env n p W) ctx = 5
  · simp only [h5, ↓reduceIte]
    rw [SelT.divT_eval _ _ _ (cRTop n p) (by simp [NE.eval]) (by simp [NE.eval, mg])]
    simp [TE.eval, NE.eval]
  simp only [h5, ↓reduceIte]
  by_cases h6 : u.eval (env n p W) ctx = 6
  · simp [h6, ZE.eval, NE.eval]
  simp only [h6, ↓reduceIte]
  have hLW : 0 < LW n p := by simp [LW]
  have hc : (u.eval (env n p W) ctx - 7) / LW n p < J n := by
    rw [Nat.div_lt_iff_lt_mul hLW]; simp only [nDec] at hlt
    have : J n * LW n p = LW n p * J n := Nat.mul_comm _ _
    omega
  rw [levET_eval n p W ctx _ _ (by simpa [NE.eval] using hc)]
  simp [NE.eval]

/-- **The template of the decoder.** -/
def decT : PE := .ofFn (.prm 14) (decET 1 (.lv 0))

/-- **The template of the decoder interprets to the decoder.** -/
theorem decT_eval (W : ℕ) : decT.eval (env n p W) [] = Dec n p W := by
  simp only [Dec, ofFn_eq_range (f := decE n p W)]
  simp only [decT, PE.eval, NE.eval, en14]
  refine List.map_congr_left fun u hu => ?_
  have := decET_eval n p W [u] (u := .lv 0) (by simp [NE.LvLt])
    (by simpa [NE.eval] using List.mem_range.1 hu)
  simpa [NE.eval] using this

end DecT

/-! ### The output block -/

namespace OutT

variable (n p : ℕ)

/-- The numbers of the output block. -/
def prms (W oO : ℕ) : List ℕ :=
  [widthX n p, J n, K₁ n p, oO, W, LW n p, nOut n p]

/-- The tables of the output block over the levels. -/
def tabs (W E1 : ℕ) (bpos : ℕ → ℕ) : ℕ → List ℕ
  | 0 => (List.range (J n)).map fun c => dimL n (c + 1)
  | 1 => (List.range (J n)).map fun c => (trF n p W E1 c).nIn0
  | 2 => (List.range (J n)).map fun c => (trF n p W E1 c).P1.nIn + (trF n p W E1 c).P1.n +
      (trF n p W E1 c).P1.s * (trF n p W E1 c).P1.SZ
  | 3 => (List.range (J n)).map bpos
  | _ => []

/-- The environment of the output block. -/
def env (W E1 oO : ℕ) (bpos : ℕ → ℕ) : Env :=
  { en := fun i => (prms n p W oO).getD i 0, tn := fun t i => (tabs n p W E1 bpos t).getD i 0,
    tnB := fun t => lmax (tabs n p W E1 bpos t) }

section Prm

variable (W E1 oO : ℕ) (bpos : ℕ → ℕ)

@[simp] theorem en0 : (env n p W E1 oO bpos).en 0 = widthX n p := rfl
@[simp] theorem en1 : (env n p W E1 oO bpos).en 1 = J n := rfl
@[simp] theorem en2 : (env n p W E1 oO bpos).en 2 = K₁ n p := rfl
@[simp] theorem en3 : (env n p W E1 oO bpos).en 3 = oO := rfl
@[simp] theorem en4 : (env n p W E1 oO bpos).en 4 = W := rfl
@[simp] theorem en5 : (env n p W E1 oO bpos).en 5 = LW n p := rfl
@[simp] theorem en6 : (env n p W E1 oO bpos).en 6 = nOut n p := rfl
@[simp] theorem tn_eq (t i : ℕ) : (env n p W E1 oO bpos).tn t i = (tabs n p W E1 bpos t).getD i 0 :=
  rfl

end Prm

theorem tabOK (W E1 oO : ℕ) (bpos : ℕ → ℕ) : (env n p W E1 oO bpos).TabOK :=
  fun _ _ => getD_le_lmax _ _

/-- A natural-number literal. -/
abbrev l (k : ℕ) : NE := .lit k

/-- An integer literal. -/
abbrev zl (k : ℕ) : ZE := .ofN (.lit k)

/-- `dL c k` -/
def dLT (c k : NE) : NE := .add (.add (.prm 0) (l 7)) (.add (.mul c (.prm 5)) k)

/-- `dP c r` -/
def dPT (c r : NE) : NE := .add (.add (.tab 1 c) (.add (.tab 2 c) r)) (.tab 3 c)

/-- `eqW W x y` -/
def eqWT (x y : TE) : TE := .mul (FPT.geZG (.prm 4) (.sub x y)) (FPT.geZG (.prm 4) (.sub y x))

section Eval

variable (W E1 oO : ℕ) (bpos : ℕ → ℕ) (ctx : List ℕ)

@[simp] theorem dLT_eval (c k : NE) : (dLT c k).eval (env n p W E1 oO bpos) ctx =
    dL n p (c.eval (env n p W E1 oO bpos) ctx) (k.eval (env n p W E1 oO bpos) ctx) := rfl

theorem dPT_eval {c : NE} (r : NE) (hc : c.eval (env n p W E1 oO bpos) ctx < J n) :
    (dPT c r).eval (env n p W E1 oO bpos) ctx =
      dP n p W E1 bpos (c.eval (env n p W E1 oO bpos) ctx) (r.eval (env n p W E1 oO bpos) ctx) := by
  simp only [dPT, NE.eval, tn_eq, tabs, getD_map_range _ _ hc, dP]
  rfl

@[simp] theorem eqWT_eval (x y : TE) : (eqWT x y).eval (env n p W E1 oO bpos) ctx =
    eqW W (x.eval (env n p W E1 oO bpos) ctx) (y.eval (env n p W E1 oO bpos) ctx) := by
  simp [eqWT, TE.eval, NE.eval, eqW]

end Eval

/-- `w6E c`, the loop variable at depth `k`. -/
def w6ET (k : ℕ) (c : NE) : TE :=
  .sum (.tab 0 c) (.mul (.cst (.ofN (.lv k))) (eqWT (.var (dPT c (.lv k))) (.var (dLT c (l 4)))))

/-- `w7E c`, the loop variable at depth `k`. -/
def w7ET (k : ℕ) (c : NE) : TE :=
  .sum (.tab 0 c) (.mul (eqWT (.cst (.ofN (.lv k))) (.var (dLT c (l 4)))) (.var (dPT c (.lv k))))

/-- `wE c`, the loop variable at depth `k`. -/
def wET (k : ℕ) (c : NE) : TE :=
  .mul (eqWT (.var (.add (.prm 0) (l 3))) (.cst (.ofN (.add c (l 1)))))
    (.add (.add (.mul (.var (.prm 3)) (w6ET k c)) (.mul (.var (.add (.prm 3) (l 1))) (w7ET k c)))
      (.mul (FPT.geZG (.prm 4) (.sub (.var (dLT c (l 4))) (.cst (.ofN (.tab 0 c)))))
        (.var (dLT c (l 4)))))

theorem w6ET_eval (W E1 oO : ℕ) (bpos : ℕ → ℕ) (ctx : List ℕ) {c : NE} (hcl : c.LvLt ctx.length)
    (hc : c.eval (env n p W E1 oO bpos) ctx < J n) :
    (w6ET ctx.length c).eval (env n p W E1 oO bpos) ctx =
      w6E n p W E1 bpos (c.eval (env n p W E1 oO bpos) ctx) := by
  have hdim : (NE.tab 0 c).eval (env n p W E1 oO bpos) ctx = dimL n (c.eval (env n p W E1 oO bpos) ctx + 1) := by
    simp only [NE.eval, tn_eq, tabs, getD_map_range _ _ hc]
  simp only [w6ET, TE.eval, hdim, w6E]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  have hc' : c.eval (env n p W E1 oO bpos) (ctx ++ [r]) < J n := by rw [NE.eval_snoc _ hcl]; exact hc
  simp only [TE.eval, ZE.eval, NE.eval, eqWT_eval, dLT_eval, SelT.getD_snoc_self, NE.eval_snoc _ hcl]
  rw [dPT_eval n p W E1 oO bpos (ctx ++ [r]) _ hc']
  simp only [NE.eval, SelT.getD_snoc_self, NE.eval_snoc _ hcl]

theorem w7ET_eval (W E1 oO : ℕ) (bpos : ℕ → ℕ) (ctx : List ℕ) {c : NE} (hcl : c.LvLt ctx.length)
    (hc : c.eval (env n p W E1 oO bpos) ctx < J n) :
    (w7ET ctx.length c).eval (env n p W E1 oO bpos) ctx =
      w7E n p W E1 bpos (c.eval (env n p W E1 oO bpos) ctx) := by
  have hdim : (NE.tab 0 c).eval (env n p W E1 oO bpos) ctx = dimL n (c.eval (env n p W E1 oO bpos) ctx + 1) := by
    simp only [NE.eval, tn_eq, tabs, getD_map_range _ _ hc]
  simp only [w7ET, TE.eval, hdim, w7E]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  have hc' : c.eval (env n p W E1 oO bpos) (ctx ++ [r]) < J n := by rw [NE.eval_snoc _ hcl]; exact hc
  simp only [TE.eval, ZE.eval, NE.eval, eqWT_eval, dLT_eval, SelT.getD_snoc_self, NE.eval_snoc _ hcl]
  rw [dPT_eval n p W E1 oO bpos (ctx ++ [r]) _ hc']
  simp only [NE.eval, SelT.getD_snoc_self, NE.eval_snoc _ hcl]

theorem wET_eval (W E1 oO : ℕ) (bpos : ℕ → ℕ) (ctx : List ℕ) {c : NE} (hcl : c.LvLt ctx.length)
    (hc : c.eval (env n p W E1 oO bpos) ctx < J n) :
    (wET ctx.length c).eval (env n p W E1 oO bpos) ctx =
      Prm.wE n p W E1 oO bpos (c.eval (env n p W E1 oO bpos) ctx) := by
  have hdim : (NE.tab 0 c).eval (env n p W E1 oO bpos) ctx = dimL n (c.eval (env n p W E1 oO bpos) ctx + 1) := by
    simp only [NE.eval, tn_eq, tabs, getD_map_range _ _ hc]
  simp only [wET, TE.eval, ZE.eval, w6ET_eval n p W E1 oO bpos ctx hcl hc,
    w7ET_eval n p W E1 oO bpos ctx hcl hc, eqWT_eval, FPT.geZG_eval, dLT_eval, hdim, Prm.wE]
  simp [NE.eval]

/-- `outE u`, the loop variable at depth `k`. -/
def outET (k : ℕ) (u : NE) : TE :=
  .ite .eq u (l 0) (eqWT (.var (.add (.prm 0) (l 4))) (.cst (zl 6))) <|
  .ite .eq u (l 1) (eqWT (.var (.add (.prm 0) (l 4))) (.cst (zl 7))) <|
  .ite .lt u (.add (l 2) (.prm 1)) (wET k (.sub u (l 2))) <|
  .ite .eq u (.add (l 2) (.prm 1)) (.sum (.prm 1) (.var (.add (.add (.prm 3) (l 2)) (.lv k)))) <|
  .ite .lt u (.add (.add (l 3) (.prm 1)) (.prm 2))
    (.sub (.sar (.var (.add (.add (.prm 3) (l 2)) (.prm 1))) (.sub u (.add (l 3) (.prm 1))))
      (.mul (.cst (zl 2)) (.sar (.var (.add (.add (.prm 3) (l 2)) (.prm 1)))
        (.add (.sub u (.add (l 3) (.prm 1))) (l 1))))) <|
  .ite .eq u (.add (.add (l 3) (.prm 1)) (.prm 2))
    (.sum (.prm 2) (.mul (.var (.add (.add (.add (.prm 3) (l 3)) (.prm 1)) (.lv k))) (.var (.lv k)))) <|
  .mul (.var (.add (.prm 0) (l 2)))
    (.sub (.var (.add (.add (.add (.prm 3) (l 3)) (.prm 1)) (.prm 2)))
      (.mul (.cst (zl 2)) (.sar (.var (.add (.add (.add (.prm 3) (l 3)) (.prm 1)) (.prm 2))) (l 1))))

theorem outET_eval (W E1 oO : ℕ) (bpos : ℕ → ℕ) (ctx : List ℕ) {u : NE} (hu : u.LvLt ctx.length) :
    (outET ctx.length u).eval (env n p W E1 oO bpos) ctx =
      outE n p W E1 oO bpos (u.eval (env n p W E1 oO bpos) ctx) := by
  simp only [outET, TE.eval, NE.eval, Cmp.sel_eq, Cmp.sel_lt, en0, en1, en2, en3, outE]
  by_cases h0 : u.eval (env n p W E1 oO bpos) ctx = 0
  · simp [h0, TE.eval, ZE.eval, NE.eval]
  simp only [h0, ↓reduceIte]
  by_cases h1 : u.eval (env n p W E1 oO bpos) ctx = 1
  · simp [h1, TE.eval, ZE.eval, NE.eval]
  simp only [h1, ↓reduceIte]
  by_cases h2 : u.eval (env n p W E1 oO bpos) ctx < 2 + J n
  · simp only [h2, ↓reduceIte]
    rw [wET_eval n p W E1 oO bpos ctx (c := .sub u (l 2)) ⟨hu, trivial⟩
      (by simp only [NE.eval]; omega)]
    simp [NE.eval]
  simp only [h2, ↓reduceIte]
  by_cases h3 : u.eval (env n p W E1 oO bpos) ctx = 2 + J n
  · simp [h3]
  simp only [h3, ↓reduceIte]
  by_cases h4 : u.eval (env n p W E1 oO bpos) ctx < 3 + J n + K₁ n p
  · simp [h4, ZE.eval, NE.eval]
  simp only [h4, ↓reduceIte]
  by_cases h5 : u.eval (env n p W E1 oO bpos) ctx = 3 + J n + K₁ n p
  · simp [h5]
  simp only [h5, ↓reduceIte]
  simp [ZE.eval, NE.eval]

/-- **The template of the output block.** -/
def outT : PE := .ofFn (.prm 6) (outET 1 (.lv 0))

/-- **The template of the output block interprets to the output block.** -/
theorem outT_eval (W E1 oO : ℕ) (bpos : ℕ → ℕ) :
    outT.eval (env n p W E1 oO bpos) [] = Out n p W E1 oO bpos := by
  simp only [Out, ofFn_eq_range (f := outE n p W E1 oO bpos)]
  simp only [outT, PE.eval, NE.eval, en6]
  refine List.map_congr_left fun u _ => ?_
  have := outET_eval n p W E1 oO bpos [u] (u := .lv 0) (by simp [NE.LvLt])
  simpa [NE.eval] using this

end OutT

end Gen

end LinearQuerySynthesis
