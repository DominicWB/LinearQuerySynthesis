/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.SelT
import LinearQuerySynthesis.FbCirc.Layout

/-!
# Counted generation: the template of a transition

The program of one transition (`FbC.FPar.prog`) is `S1 ++ Meq ++ Mw ++ Phi ++ Xb ++ BZb ++ Hb ++ Fb
++ S2`, where the two selection stages `S1`, `S2` are the inputs of the stages followed by their
programs (`SelT.progT`, shifted). The other parts are templates interpreted in the environment
`FPT.env F` of the transition: its twelve fields, seventeen derived numbers, five integers (the
scale `2^{b_φ}`, the two parts of the root of unity, the scale of the feedback and one difference)
and the table of the frequency coefficients.

* `FPT.s1aT`, `FPT.s2aT`: the inputs of the two stages; `FPT.midT`: `Meq ++ Mw ++ Phi ++ Xb ++ BZb
  ++ Hb ++ Fb`.
* **`FPT.tprog_eq`**, **`FPT.prog_eq`**: the program of the transition from the templates and the
  two stage programs.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp SelC FbC

namespace FPT

/-! ### The environment -/

/-- The natural-number parameters of a transition. -/
def prms (F : FPar) : List ℕ :=
  [F.k2, F.s2, F.s, F.eV, F.bS, F.bph, F.nI, F.K, F.L, F.Pm, F.W, F.E1, F.k, F.d, F.nIn0,
    F.P1.nIn + F.P1.n + F.P1.s * F.P1.SZ, F.oM, F.oP, F.Phs, F.oN, F.hsz, F.oH, F.oF, F.o2,
    F.P1.nIn, F.P2.nIn, 2 ^ F.K, F.eV + F.bph, 2 * F.bph]

/-- The integer parameters of a transition. -/
def zprms (F : FPar) : List ℤ := [F.one, F.wre, F.wim, F.cScale, F.wre - F.one]

/-- The table of the frequency coefficients, `j · L + l ↦ coef j l`. -/
def coefT (F : FPar) (i : ℕ) : ℤ := (F.coef (i / F.L) (i % F.L) : ℤ)

/-- The table of the frequency coefficients as a list, `j < s`, `l < L`. -/
def coefL (F : FPar) : List ℤ := (List.range (F.s * F.L)).map (coefT F)

/-- The environment of a transition. -/
def env (F : FPar) : Env :=
  { en := fun i => (prms F).getD i 0, ez := fun i => (zprms F).getD i 0, tz := fun _ i => (coefL F).getD i 0 }

section Prm

variable (F : FPar)

@[simp] theorem en0 : (env F).en 0 = F.k2 := rfl
@[simp] theorem en1 : (env F).en 1 = F.s2 := rfl
@[simp] theorem en2 : (env F).en 2 = F.s := rfl
@[simp] theorem en3 : (env F).en 3 = F.eV := rfl
@[simp] theorem en4 : (env F).en 4 = F.bS := rfl
@[simp] theorem en5 : (env F).en 5 = F.bph := rfl
@[simp] theorem en6 : (env F).en 6 = F.nI := rfl
@[simp] theorem en7 : (env F).en 7 = F.K := rfl
@[simp] theorem en8 : (env F).en 8 = F.L := rfl
@[simp] theorem en9 : (env F).en 9 = F.Pm := rfl
@[simp] theorem en10 : (env F).en 10 = F.W := rfl
@[simp] theorem en11 : (env F).en 11 = F.E1 := rfl
@[simp] theorem en12 : (env F).en 12 = F.k := rfl
@[simp] theorem en13 : (env F).en 13 = F.d := rfl
@[simp] theorem en14 : (env F).en 14 = F.nIn0 := rfl
@[simp] theorem en15 : (env F).en 15 = F.P1.nIn + F.P1.n + F.P1.s * F.P1.SZ := rfl
@[simp] theorem en16 : (env F).en 16 = F.oM := rfl
@[simp] theorem en17 : (env F).en 17 = F.oP := rfl
@[simp] theorem en18 : (env F).en 18 = F.Phs := rfl
@[simp] theorem en19 : (env F).en 19 = F.oN := rfl
@[simp] theorem en20 : (env F).en 20 = F.hsz := rfl
@[simp] theorem en21 : (env F).en 21 = F.oH := rfl
@[simp] theorem en22 : (env F).en 22 = F.oF := rfl
@[simp] theorem en23 : (env F).en 23 = F.o2 := rfl
@[simp] theorem en24 : (env F).en 24 = F.P1.nIn := rfl
@[simp] theorem en25 : (env F).en 25 = F.P2.nIn := rfl
@[simp] theorem en26 : (env F).en 26 = 2 ^ F.K := rfl
@[simp] theorem en27 : (env F).en 27 = F.eV + F.bph := rfl
@[simp] theorem en28 : (env F).en 28 = 2 * F.bph := rfl
@[simp] theorem ez0 : (env F).ez 0 = F.one := rfl
@[simp] theorem ez1 : (env F).ez 1 = F.wre := rfl
@[simp] theorem ez2 : (env F).ez 2 = F.wim := rfl
@[simp] theorem ez3 : (env F).ez 3 = F.cScale := rfl
@[simp] theorem ez4 : (env F).ez 4 = F.wre - F.one := rfl
theorem tz0 (t : ℕ) {i : ℕ} (hi : i < F.s * F.L) : (env F).tz t i = coefT F i := getD_map_range _ _ hi

end Prm

/-! ### Notation -/

/-- `k2` -/ abbrev pk2 : NE := .prm 0
/-- `s2` -/ abbrev ps2 : NE := .prm 1
/-- `s` -/ abbrev ps : NE := .prm 2
/-- `nI` -/ abbrev pnI : NE := .prm 6
/-- `K` -/ abbrev pK : NE := .prm 7
/-- `L` -/ abbrev pL : NE := .prm 8
/-- `W` -/ abbrev pW : NE := .prm 10
/-- `k` -/ abbrev pk : NE := .prm 12
/-- `d` -/ abbrev pd : NE := .prm 13
/-- `nIn0` -/ abbrev pnIn0 : NE := .prm 14
/-- the start of the output of the first stage -/ abbrev pD1 : NE := .prm 15
/-- `oM` -/ abbrev poM : NE := .prm 16
/-- `oP` -/ abbrev poP : NE := .prm 17
/-- `Phs` -/ abbrev pPhs : NE := .prm 18
/-- `oN` -/ abbrev poN : NE := .prm 19
/-- `hsz` -/ abbrev phsz : NE := .prm 20
/-- `oH` -/ abbrev poH : NE := .prm 21
/-- `oF` -/ abbrev poF : NE := .prm 22
/-- the inputs of the first stage -/ abbrev pP1nIn : NE := .prm 24
/-- the inputs of the second stage -/ abbrev pP2nIn : NE := .prm 25
/-- `2^K` -/ abbrev p2K : NE := .prm 26
/-- `eV + bph` -/ abbrev peb : NE := .prm 27
/-- `2 bph` -/ abbrev p2bph : NE := .prm 28

/-- A natural-number literal. -/
abbrev l (k : ℕ) : NE := .lit k

/-- An integer literal. -/
abbrev zl (k : ℕ) : ZE := .ofN (.lit k)

/-- `geZ W e` -/
def geZG (W : NE) (e : TE) : TE := .add (.cst (zl 1)) (.sar e (.sub W (l 1)))

@[simp] theorem geZG_eval (E : Env) (ctx : List ℕ) (W : NE) (e : TE) :
    (geZG W e).eval E ctx = geZ (W.eval E ctx) (e.eval E ctx) := by
  simp only [geZG, TE.eval, ZE.eval, NE.eval, geZ]
  push_cast; rfl

/-! ### Positions -/

/-- `vI i j q` -/
def vIT (i j q : NE) : NE := .add (.mul (l 2) (.add (.mul i pd) j)) q
/-- `dest r` -/
def destT (r : NE) : NE := .add pnIn0 (.add pD1 r)
/-- `eqI r p` -/
def eqIT (r p : NE) : NE := .add poM (.add (.mul r pd) p)
/-- `wI p c q` -/
def wIT (p c q : NE) : NE := .add (.add poM (.mul pd pd)) (.add (.mul (l 2) (.add (.mul p pd) c)) q)
/-- `sI j` -/
def sIT (j : NE) : NE := .add poP (.mul j pPhs)
/-- `cI j` -/
def cIT (j : NE) : NE := .add (sIT j) (l 1)
/-- `bitI j i` -/
def bitIT (j i : NE) : NE := .add (.add (sIT j) (l 2)) i
/-- `vpI j m q` -/
def vpIT (j m q : NE) : NE := .add (.add (.add (.add (sIT j) (l 2)) pK) (.mul (l 6) m)) q
/-- `stI j m f` -/
def stIT (j m f : NE) : NE := .add (.add (.add (.add (sIT j) (l 4)) pK) (.mul (l 6) m)) f
/-- `zI0` -/
def zI0T : NE := .mul (l 2) (.mul pd pd)
/-- `zIl l` -/
def zIlT (l' : NE) : NE := .add (.add (.mul (l 2) (.mul pd pd)) (l 1)) l'
/-- `xI i j q` -/
def xIT (i j q : NE) : NE := .add poN (.add (.mul (l 2) (.add (.mul i ps) j)) q)
/-- `zeI j q` -/
def zeIT (j q : NE) : NE := vpIT j pK q
/-- `bzI i j q` -/
def bzIT (i j q : NE) : NE :=
  .add (.add poN (.mul (l 2) (.mul ps ps))) (.add (.mul (l 2) (.add (.mul i ps) j)) q)
/-- `hI m i j q` -/
def hIT (m i j q : NE) : NE := .add poH (.add (.mul m phsz) (.add (.mul (l 2) (.add (.mul i pk) j)) q))
/-- `fI i j q` -/
def fIT (i j q : NE) : NE := .add poF (.add (.mul (l 2) (.add (.mul i pk) j)) q)

section Pos

variable (F : FPar) (ctx : List ℕ)

@[simp] theorem vIT_eval (i j q : NE) : (vIT i j q).eval (env F) ctx =
    F.vI (i.eval (env F) ctx) (j.eval (env F) ctx) (q.eval (env F) ctx) := rfl
@[simp] theorem destT_eval (r : NE) : (destT r).eval (env F) ctx = F.dest (r.eval (env F) ctx) := rfl
@[simp] theorem eqIT_eval (r p : NE) : (eqIT r p).eval (env F) ctx =
    F.eqI (r.eval (env F) ctx) (p.eval (env F) ctx) := rfl
@[simp] theorem wIT_eval (p c q : NE) : (wIT p c q).eval (env F) ctx =
    F.wI (p.eval (env F) ctx) (c.eval (env F) ctx) (q.eval (env F) ctx) := rfl
@[simp] theorem sIT_eval (j : NE) : (sIT j).eval (env F) ctx = F.sI (j.eval (env F) ctx) := rfl
@[simp] theorem cIT_eval (j : NE) : (cIT j).eval (env F) ctx = F.cI (j.eval (env F) ctx) := rfl
@[simp] theorem bitIT_eval (j i : NE) : (bitIT j i).eval (env F) ctx =
    F.bitI (j.eval (env F) ctx) (i.eval (env F) ctx) := rfl
@[simp] theorem vpIT_eval (j m q : NE) : (vpIT j m q).eval (env F) ctx =
    F.vpI (j.eval (env F) ctx) (m.eval (env F) ctx) (q.eval (env F) ctx) := rfl
@[simp] theorem stIT_eval (j m f : NE) : (stIT j m f).eval (env F) ctx =
    F.stI (j.eval (env F) ctx) (m.eval (env F) ctx) (f.eval (env F) ctx) := rfl
@[simp] theorem zI0T_eval : zI0T.eval (env F) ctx = F.zI0 := rfl
@[simp] theorem zIlT_eval (l' : NE) : (zIlT l').eval (env F) ctx = F.zIl (l'.eval (env F) ctx) := rfl
@[simp] theorem xIT_eval (i j q : NE) : (xIT i j q).eval (env F) ctx =
    F.xI (i.eval (env F) ctx) (j.eval (env F) ctx) (q.eval (env F) ctx) := rfl
@[simp] theorem zeIT_eval (j q : NE) : (zeIT j q).eval (env F) ctx =
    F.zeI (j.eval (env F) ctx) (q.eval (env F) ctx) := rfl
@[simp] theorem bzIT_eval (i j q : NE) : (bzIT i j q).eval (env F) ctx =
    F.bzI (i.eval (env F) ctx) (j.eval (env F) ctx) (q.eval (env F) ctx) := rfl
@[simp] theorem hIT_eval (m i j q : NE) : (hIT m i j q).eval (env F) ctx =
    F.hI (m.eval (env F) ctx) (i.eval (env F) ctx) (j.eval (env F) ctx) (q.eval (env F) ctx) := rfl
@[simp] theorem fIT_eval (i j q : NE) : (fIT i j q).eval (env F) ctx =
    F.fI (i.eval (env F) ctx) (j.eval (env F) ctx) (q.eval (env F) ctx) := rfl

end Pos

/-! ### The parts -/

/-- `in1E u` -/
def in1T (u : NE) : TE :=
  .mul (.cst (zl 16)) (.var (vIT (.div u (.mul (l 2) ps)) (.add pk (.mod (.div u (l 2)) ps)) (.mod u (l 2))))

/-- The inputs of the first stage. -/
def s1aT : PE := .ofFn pP1nIn (in1T (.lv 0))

theorem s1aT_eval (F : FPar) :
    s1aT.eval (env F) [] = List.ofFn (fun u : Fin F.P1.nIn => F.in1E u) := by
  rw [ofFn_eq_range (f := F.in1E)]
  simp only [s1aT, PE.eval, NE.eval, en24]
  refine List.map_congr_left fun u _ => ?_
  simp only [in1T, TE.eval, ZE.eval, NE.eval, vIT_eval, en2, en12, FPar.in1E, List.nil_append,
    List.getD_cons_zero]
  push_cast; rfl

/-- `eqE r p` -/
def eqT (r p : NE) : TE :=
  .mul (geZG pW (.sub (.var (destT r)) (.cst (.ofN p))))
    (geZG pW (.sub (.cst (.ofN p)) (.var (destT r))))

/-- `Meq` -/
def meqT : PE := .ofFn (.mul pd pd) (eqT (.div (.lv 0) pd) (.mod (.lv 0) pd))

theorem meqT_eval (F : FPar) : meqT.eval (env F) [] = F.Meq := by
  simp only [FPar.Meq, ofFn_eq_range (f := fun u => F.eqE (u / F.d) (u % F.d))]
  simp only [meqT, PE.eval, NE.eval, en13]
  refine List.map_congr_left fun u _ => ?_
  simp only [eqT, TE.eval, ZE.eval, NE.eval, geZG_eval, destT_eval, en10, en13, FPar.eqE,
    List.nil_append, List.getD_cons_zero]

/-- `wE p c q`, the loop variable at depth `k`. -/
def wET (k : ℕ) (p c q : NE) : TE := .sum pd (.mul (.var (eqIT (.lv k) p)) (.var (vIT (.lv k) c q)))

theorem wET_eval (F : FPar) (ctx : List ℕ) {p c q : NE} (hp : p.LvLt ctx.length)
    (hc : c.LvLt ctx.length) (hq : q.LvLt ctx.length) :
    (wET ctx.length p c q).eval (env F) ctx =
      F.wE (p.eval (env F) ctx) (c.eval (env F) ctx) (q.eval (env F) ctx) := by
  simp only [wET, TE.eval, NE.eval, en13, eqIT_eval, vIT_eval, SelT.getD_snoc_self,
    NE.eval_snoc _ hp, NE.eval_snoc _ hc, NE.eval_snoc _ hq, FPar.wE]

/-- `Mw` -/
def mwT : PE :=
  .ofFn (.mul (l 2) (.mul pd pd))
    (wET 1 (.div (.div (.lv 0) (l 2)) pd) (.mod (.div (.lv 0) (l 2)) pd) (.mod (.lv 0) (l 2)))

theorem mwT_eval (F : FPar) : mwT.eval (env F) [] = F.Mw := by
  simp only [FPar.Mw, ofFn_eq_range (f := fun u => F.wE (u / 2 / F.d) (u / 2 % F.d) (u % 2))]
  simp only [mwT, PE.eval, NE.eval, en13]
  refine List.map_congr_left fun u _ => ?_
  have := wET_eval F [u] (p := .div (.div (.lv 0) (l 2)) pd) (c := .mod (.div (.lv 0) (l 2)) pd)
    (q := .mod (.lv 0) (l 2)) (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt])
  simpa [NE.eval] using this

/-- `phE j ℓ`, the loop variable at depth `k`. -/
def phET (k : ℕ) (j ℓ : NE) : TE :=
  .ite .eq ℓ (l 0)
    (.add (.var zI0T) (.sum pL (.mul (.cst (.tab 0 (.add (.mul j pL) (.lv k)))) (.var (zIlT (.lv k)))))) <|
  .ite .eq ℓ (l 1) (.sub (.var (sIT j)) (.mul (.cst (.ofN p2K)) (.sar (.var (sIT j)) pK))) <|
  .ite .lt ℓ (.add (l 2) pK)
    (.sub (.sar (.var (cIT j)) (.sub ℓ (l 2)))
      (.mul (.cst (zl 2)) (.sar (.var (cIT j)) (.add (.sub ℓ (l 2)) (l 1))))) <|
  .ite .eq ℓ (.add (l 2) pK) (.cst (.prm 0)) <|
  .ite .eq ℓ (.add (l 3) pK) (.cst (zl 0)) <|
  .ite .eq (.mod (.sub ℓ (.add (l 4) pK)) (l 6)) (l 0)
    (.add (.cst (.prm 0))
      (.mul (.var (bitIT j (.sub (.sub pK (l 1)) (.div (.sub ℓ (.add (l 4) pK)) (l 6)))))
        (.cst (.prm 4)))) <|
  .ite .eq (.mod (.sub ℓ (.add (l 4) pK)) (l 6)) (l 1)
    (.mul (.var (bitIT j (.sub (.sub pK (l 1)) (.div (.sub ℓ (.add (l 4) pK)) (l 6)))))
      (.cst (.prm 2))) <|
  .ite .eq (.mod (.sub ℓ (.add (l 4) pK)) (l 6)) (l 2)
    (.sub (.mul (.var (vpIT j (.div (.sub ℓ (.add (l 4) pK)) (l 6)) (l 0)))
        (.var (vpIT j (.div (.sub ℓ (.add (l 4) pK)) (l 6)) (l 0))))
      (.mul (.var (vpIT j (.div (.sub ℓ (.add (l 4) pK)) (l 6)) (l 1)))
        (.var (vpIT j (.div (.sub ℓ (.add (l 4) pK)) (l 6)) (l 1))))) <|
  .ite .eq (.mod (.sub ℓ (.add (l 4) pK)) (l 6)) (l 3)
    (.mul (.cst (zl 2)) (.mul (.var (vpIT j (.div (.sub ℓ (.add (l 4) pK)) (l 6)) (l 0)))
      (.var (vpIT j (.div (.sub ℓ (.add (l 4) pK)) (l 6)) (l 1))))) <|
  .ite .eq (.mod (.sub ℓ (.add (l 4) pK)) (l 6)) (l 4)
    (.sar (.sub (.mul (.var (stIT j (.div (.sub ℓ (.add (l 4) pK)) (l 6)) (l 2)))
        (.var (stIT j (.div (.sub ℓ (.add (l 4) pK)) (l 6)) (l 0))))
      (.mul (.var (stIT j (.div (.sub ℓ (.add (l 4) pK)) (l 6)) (l 3)))
        (.var (stIT j (.div (.sub ℓ (.add (l 4) pK)) (l 6)) (l 1))))) p2bph) <|
  .sar (.add (.mul (.var (stIT j (.div (.sub ℓ (.add (l 4) pK)) (l 6)) (l 2)))
      (.var (stIT j (.div (.sub ℓ (.add (l 4) pK)) (l 6)) (l 1))))
    (.mul (.var (stIT j (.div (.sub ℓ (.add (l 4) pK)) (l 6)) (l 3)))
      (.var (stIT j (.div (.sub ℓ (.add (l 4) pK)) (l 6)) (l 0))))) p2bph

theorem coefT_eq (F : FPar) {j l' : ℕ} (hl : l' < F.L) : coefT F (j * F.L + l') = F.coef j l' := by
  have hL : 0 < F.L := lt_of_le_of_lt (Nat.zero_le _) hl
  unfold coefT
  rw [show (j * F.L + l') / F.L = j by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hl, zero_add],
    show (j * F.L + l') % F.L = l' by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]]

theorem phET_eval (F : FPar) (ctx : List ℕ) {j ℓ : NE} (hj : j.LvLt ctx.length)
    (hℓ : ℓ.LvLt ctx.length) (hjs : j.eval (env F) ctx < F.s) :
    (phET ctx.length j ℓ).eval (env F) ctx = F.phE (j.eval (env F) ctx) (ℓ.eval (env F) ctx) := by
  have _ := hℓ  -- not needed by this proof; kept in the statement
  simp only [phET, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, Cmp.sel_lt, en7, en26, en28, ez0, ez2,
    ez4, sIT_eval, cIT_eval, bitIT_eval, vpIT_eval, stIT_eval, zI0T_eval, FPar.phE]
  by_cases h0 : ℓ.eval (env F) ctx = 0
  · simp only [h0, ↓reduceIte, sumE]
    congr 1
    simp only [en8]
    congr 1
    refine List.map_congr_left fun l' hl' => ?_
    have hl'' := List.mem_range.1 hl'
    have hidx : j.eval (env F) ctx * F.L + l' < F.s * F.L :=
      calc j.eval (env F) ctx * F.L + l' < j.eval (env F) ctx * F.L + F.L := by omega
        _ = (j.eval (env F) ctx + 1) * F.L := by ring
        _ ≤ F.s * F.L := Nat.mul_le_mul_right _ hjs
    simp only [NE.eval, zIlT_eval, SelT.getD_snoc_self, NE.eval_snoc _ hj, tz0 F 0 hidx, coefT_eq F hl'']
  simp only [h0, ↓reduceIte]
  by_cases h1 : ℓ.eval (env F) ctx = 1
  · simp only [h1, ↓reduceIte]; push_cast; rfl
  simp only [h1, ↓reduceIte]
  by_cases h2 : ℓ.eval (env F) ctx < 2 + F.K
  · simp only [h2, ↓reduceIte]; push_cast; rfl
  simp only [h2, ↓reduceIte]
  by_cases h3 : ℓ.eval (env F) ctx = 2 + F.K
  · simp only [h3, ↓reduceIte]
  simp only [h3, ↓reduceIte]
  by_cases h4 : ℓ.eval (env F) ctx = 3 + F.K
  · simp only [h4, ↓reduceIte]; push_cast; rfl
  simp only [h4, ↓reduceIte]
  split_ifs <;> push_cast <;> rfl

/-- `Phi` -/
def phiT : PE := .ofFn (.mul ps pPhs) (phET 1 (.div (.lv 0) pPhs) (.mod (.lv 0) pPhs))

theorem phiT_eval (F : FPar) : phiT.eval (env F) [] = F.Phi := by
  simp only [FPar.Phi, ofFn_eq_range (f := fun u => F.phE (u / F.Phs) (u % F.Phs))]
  simp only [phiT, PE.eval, NE.eval, en2, en18]
  refine List.map_congr_left fun u hu => ?_
  have hus : u / F.Phs < F.s :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact List.mem_range.1 hu)
  have := phET_eval F [u] (j := .div (.lv 0) pPhs) (ℓ := .mod (.lv 0) pPhs) (by simp [NE.LvLt])
    (by simp [NE.LvLt]) (by simpa [NE.eval] using hus)
  simpa [NE.eval] using this

/-- `xE i j q` -/
def xET (i j q : NE) : TE :=
  SelT.cmulT q (.var (wIT (.add pk i) (.add pk j) (l 0))) (.var (wIT (.add pk i) (.add pk j) (l 1)))
    (.var (zeIT j (l 0))) (.var (zeIT j (l 1)))

/-- `Xb` -/
def xbT : PE :=
  .ofFn (.mul (l 2) (.mul ps ps)) (xET (.div (.div (.lv 0) (l 2)) ps) (.mod (.div (.lv 0) (l 2)) ps)
    (.mod (.lv 0) (l 2)))

theorem xbT_eval (F : FPar) : xbT.eval (env F) [] = F.Xb := by
  simp only [FPar.Xb, ofFn_eq_range (f := fun u => F.xE (u / 2 / F.s) (u / 2 % F.s) (u % 2))]
  simp only [xbT, PE.eval, NE.eval, en2]
  refine List.map_congr_left fun u _ => ?_
  simp only [xET, SelT.cmulT_eval, TE.eval, NE.eval, wIT_eval, zeIT_eval, en2, en12, FPar.xE,
    List.nil_append, List.getD_cons_zero]

/-- `bzE i j q` -/
def bzET (i j q : NE) : TE :=
  SelT.cmulT q (.var (wIT i (.add pk j) (l 0))) (.var (wIT i (.add pk j) (l 1)))
    (.var (zeIT j (l 0))) (.var (zeIT j (l 1)))

/-- `BZb` -/
def bzbT : PE :=
  .ofFn (.mul (l 2) (.mul pk ps)) (bzET (.div (.div (.lv 0) (l 2)) ps) (.mod (.div (.lv 0) (l 2)) ps)
    (.mod (.lv 0) (l 2)))

theorem bzbT_eval (F : FPar) : bzbT.eval (env F) [] = F.BZb := by
  simp only [FPar.BZb, ofFn_eq_range (f := fun u => F.bzE (u / 2 / F.s) (u / 2 % F.s) (u % 2))]
  simp only [bzbT, PE.eval, NE.eval, en2, en12]
  refine List.map_congr_left fun u _ => ?_
  simp only [bzET, SelT.cmulT_eval, TE.eval, NE.eval, wIT_eval, zeIT_eval, en2, en12, FPar.bzE,
    List.nil_append, List.getD_cons_zero]

/-- `hE m i j q`, the loop variable at depth `k`. -/
def hET (k : ℕ) (m i j q : NE) : TE :=
  .sar (.add (.mul (.cst (.prm 3)) (.var (wIT (.add pk i) j q)))
    (.sum ps (SelT.cmulT q (.var (xIT i (.lv k) (l 0))) (.var (xIT i (.lv k) (l 1)))
      (.var (hIT m (.lv k) j (l 0))) (.var (hIT m (.lv k) j (l 1)))))) peb

theorem hET_eval (F : FPar) (ctx : List ℕ) {m i j q : NE} (hm : m.LvLt ctx.length)
    (hi : i.LvLt ctx.length) (hj : j.LvLt ctx.length) (hq : q.LvLt ctx.length) :
    (hET ctx.length m i j q).eval (env F) ctx = F.hE (m.eval (env F) ctx) (i.eval (env F) ctx)
      (j.eval (env F) ctx) (q.eval (env F) ctx) := by
  simp only [hET, TE.eval, ZE.eval, NE.eval, SelT.cmulT_eval, ez3, en2, en12, en27, wIT_eval,
    xIT_eval, hIT_eval, SelT.getD_snoc_self, NE.eval_snoc _ hm, NE.eval_snoc _ hi,
    NE.eval_snoc _ hj, NE.eval_snoc _ hq, FPar.hE]

/-- `hAt u`, the loop variable at depth `k`. -/
def hAtT (k : ℕ) (u : NE) : TE :=
  .ite .lt u phsz (.cst (zl 0))
    (hET k (.sub (.div u phsz) (l 1)) (.div (.div (.mod u phsz) (l 2)) pk)
      (.mod (.div (.mod u phsz) (l 2)) pk) (.mod (.mod u phsz) (l 2)))

/-- `Hb` -/
def hbT : PE := .ofFn (.mul (.add pnI (l 1)) phsz) (hAtT 1 (.lv 0))

theorem hbT_eval (F : FPar) : hbT.eval (env F) [] = F.Hb := by
  simp only [FPar.Hb, ofFn_eq_range (f := F.hAt)]
  simp only [hbT, PE.eval, NE.eval, en6, en20]
  refine List.map_congr_left fun u _ => ?_
  simp only [hAtT, TE.eval, NE.eval, Cmp.sel_lt, en20, FPar.hAt, List.nil_append,
    List.getD_cons_zero]
  split_ifs
  · simp [ZE.eval, NE.eval]
  · have := hET_eval F [u] (m := .sub (.div (.lv 0) phsz) (l 1))
      (i := .div (.div (.mod (.lv 0) phsz) (l 2)) pk) (j := .mod (.div (.mod (.lv 0) phsz) (l 2)) pk)
      (q := .mod (.mod (.lv 0) phsz) (l 2)) (by simp [NE.LvLt]) (by simp [NE.LvLt])
      (by simp [NE.LvLt]) (by simp [NE.LvLt])
    simpa [NE.eval] using this

/-- `fE i j q`, the loop variable at depth `k`. -/
def fET (k : ℕ) (i j q : NE) : TE :=
  .sar (.add (.mul (.cst (.prm 3)) (.var (wIT i j q)))
    (.sum ps (SelT.cmulT q (.var (bzIT i (.lv k) (l 0))) (.var (bzIT i (.lv k) (l 1)))
      (.var (hIT pnI (.lv k) j (l 0))) (.var (hIT pnI (.lv k) j (l 1)))))) peb

theorem fET_eval (F : FPar) (ctx : List ℕ) {i j q : NE} (hi : i.LvLt ctx.length)
    (hj : j.LvLt ctx.length) (hq : q.LvLt ctx.length) :
    (fET ctx.length i j q).eval (env F) ctx =
      F.fE (i.eval (env F) ctx) (j.eval (env F) ctx) (q.eval (env F) ctx) := by
  simp only [fET, TE.eval, ZE.eval, NE.eval, SelT.cmulT_eval, ez3, en2, en6, en27, wIT_eval,
    bzIT_eval, hIT_eval, SelT.getD_snoc_self, NE.eval_snoc _ hi, NE.eval_snoc _ hj,
    NE.eval_snoc _ hq, FPar.fE]

/-- `Fb` -/
def fbT : PE :=
  .ofFn (.mul (l 2) (.mul pk pk))
    (fET 1 (.div (.div (.lv 0) (l 2)) pk) (.mod (.div (.lv 0) (l 2)) pk) (.mod (.lv 0) (l 2)))

theorem fbT_eval (F : FPar) : fbT.eval (env F) [] = F.Fb := by
  simp only [FPar.Fb, ofFn_eq_range (f := fun u => F.fE (u / 2 / F.k) (u / 2 % F.k) (u % 2))]
  simp only [fbT, PE.eval, NE.eval, en12]
  refine List.map_congr_left fun u _ => ?_
  have := fET_eval F [u] (i := .div (.div (.lv 0) (l 2)) pk) (j := .mod (.div (.lv 0) (l 2)) pk)
    (q := .mod (.lv 0) (l 2)) (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt])
  simpa [NE.eval] using this

/-- `in2E u` -/
def in2T (u : NE) : TE :=
  .mul (.cst (zl 16))
    (.var (fIT (.div u (.mul (l 2) ps2)) (.add pk2 (.mod (.div u (l 2)) ps2)) (.mod u (l 2))))

/-- The inputs of the second stage. -/
def s2aT : PE := .ofFn pP2nIn (in2T (.lv 0))

theorem s2aT_eval (F : FPar) :
    s2aT.eval (env F) [] = List.ofFn (fun u : Fin F.P2.nIn => F.in2E u) := by
  rw [ofFn_eq_range (f := F.in2E)]
  simp only [s2aT, PE.eval, NE.eval, en25]
  refine List.map_congr_left fun u _ => ?_
  simp only [in2T, TE.eval, ZE.eval, NE.eval, fIT_eval, en0, en1, FPar.in2E, List.nil_append,
    List.getD_cons_zero]
  push_cast; rfl

/-- `Meq ++ Mw ++ Phi ++ Xb ++ BZb ++ Hb ++ Fb` -/
def midT : PE := .app (.app (.app (.app (.app (.app meqT mwT) phiT) xbT) bzbT) hbT) fbT

theorem midT_eval (F : FPar) :
    midT.eval (env F) [] = F.Meq ++ F.Mw ++ F.Phi ++ F.Xb ++ F.BZb ++ F.Hb ++ F.Fb := by
  simp only [midT, PE.eval, meqT_eval, mwT_eval, phiT_eval, xbT_eval, bzbT_eval, hbT_eval, fbT_eval]

/-- **The program of a transition without its second stage**, from the templates and the program
of the first stage. -/
theorem tprog_eq (F : FPar) : F.tprog = s1aT.eval (env F) [] ++
    F.P1.prog.map (shift F.nIn0) ++ midT.eval (env F) [] := by
  rw [s1aT_eval, midT_eval]
  simp only [FPar.tprog, FPar.S1, List.append_assoc]

/-- **The program of a transition**, from the templates and the programs of the two stages. -/
theorem prog_eq (F : FPar) : F.prog = F.tprog ++ (s2aT.eval (env F) [] ++
    F.P2.prog.map (shift F.o2)) := by
  rw [s2aT_eval]
  simp only [FPar.prog, FPar.tprog, FPar.S2, List.append_assoc]

end FPT

end Gen

end LinearQuerySynthesis
