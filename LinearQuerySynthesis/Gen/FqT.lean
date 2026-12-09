/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.TermV
import LinearQuerySynthesis.FbCirc.FreqCirc

/-!
# Counted generation: the template of the Fourier-label decoder

`FqT.decT`: the template of the decoder of the row records `FqC.QPar.Dec pz o` (the power sums modulo `P`, the rounds
of Newton's identities and Horner's rule, the final test). Its environment has the six fields of the record, the
derived offsets, the constant of the division by `P` and the positions `pz`, `o`; its tables are `(a + 1) mod P`, the
powers `(a + 1)^(l + 1) mod P` (at `a L + l`) and the inverses `j⁻¹ mod P`.

* **`FqT.decT_eval`**: the template interprets to the decoder, when the tables hold the points, the coordinates of
  the frequencies and the inverses (`FqT.Tabs`).
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC FqC

namespace FqT

/-- The numbers of the decoder. -/
def prms (R : QPar) (pz o : ℕ) : List ℕ := [R.W, R.s, R.L, R.P, R.KM, R.M, R.tq, (2 ^ R.tq + R.P - 1) / R.P, R.nS0, R.nC, R.oCd, R.oAc, R.oD, R.oSt, R.nR, R.oFin, R.nQ, pz, o]

/-- The tables of the decoder: the points `(a + 1) mod P` of the labels (table `0`), the coordinates
`(a + 1)^(l + 1) mod P` of their frequencies at `a L + l` (table `1`) and the inverses `j⁻¹ mod P`, `j ≤ L`
(table `2`). -/
structure Tabs (R : QPar) (tabs : ℕ → ℕ → ℤ) : Prop where
  xa : ∀ a < R.s, tabs 0 a = R.xa a
  ca : ∀ a < R.s, ∀ l < R.L, tabs 1 (a * R.L + l) = R.ca a l
  inv : ∀ j ≤ R.L, tabs 2 j = R.invP j

/-- The environment of the decoder. -/
def env (R : QPar) (pz o : ℕ) (tabs : ℕ → ℕ → ℤ) : Env :=
  { en := fun i => (prms R pz o).getD i 0, tz := tabs }

section Prm

variable (R : QPar) (pz o : ℕ) (tabs : ℕ → ℕ → ℤ)

@[simp] theorem en0 : (env R pz o tabs).en 0 = R.W := rfl
@[simp] theorem en1 : (env R pz o tabs).en 1 = R.s := rfl
@[simp] theorem en2 : (env R pz o tabs).en 2 = R.L := rfl
@[simp] theorem en3 : (env R pz o tabs).en 3 = R.P := rfl
@[simp] theorem en4 : (env R pz o tabs).en 4 = R.KM := rfl
@[simp] theorem en5 : (env R pz o tabs).en 5 = R.M := rfl
@[simp] theorem en6 : (env R pz o tabs).en 6 = R.tq := rfl
@[simp] theorem en7 : (env R pz o tabs).en 7 = (2 ^ R.tq + R.P - 1) / R.P := rfl
@[simp] theorem en8 : (env R pz o tabs).en 8 = R.nS0 := rfl
@[simp] theorem en9 : (env R pz o tabs).en 9 = R.nC := rfl
@[simp] theorem en10 : (env R pz o tabs).en 10 = R.oCd := rfl
@[simp] theorem en11 : (env R pz o tabs).en 11 = R.oAc := rfl
@[simp] theorem en12 : (env R pz o tabs).en 12 = R.oD := rfl
@[simp] theorem en13 : (env R pz o tabs).en 13 = R.oSt := rfl
@[simp] theorem en14 : (env R pz o tabs).en 14 = R.nR := rfl
@[simp] theorem en15 : (env R pz o tabs).en 15 = R.oFin := rfl
@[simp] theorem en16 : (env R pz o tabs).en 16 = R.nQ := rfl
@[simp] theorem en17 : (env R pz o tabs).en 17 = pz := rfl
@[simp] theorem en18 : (env R pz o tabs).en 18 = o := rfl

end Prm

/-- A natural-number literal. -/
abbrev l (k : ℕ) : NE := .lit k

/-- An integer literal. -/
abbrev zl (k : ℕ) : ZE := .ofN (.lit k)

/-- `eqW W x y` -/
def eqWT (x y : TE) : TE := .mul (FPT.geZG (.prm 0) (.sub x y)) (FPT.geZG (.prm 0) (.sub y x))

/-- `modP e` -/
def modPT (e : TE) : TE :=
  .sub e (.mul (.cst (.ofN (.prm 3))) (SelT.divT e (l 0) (.prm 7) (l 0) (.prm 6)))

/-- `modM e` -/
def modMT (e : TE) : TE := .sub e (.mul (.cst (.ofN (.prm 5))) (.sar e (.prm 4)))

/-- `rb o r` -/
def rbT (r : NE) : NE := .add (.add (.prm 18) (.prm 8)) (.mul r (.prm 14))

/-- `sb o r` -/
def sbT (r : NE) : NE := .ite .eq r (l 0) (.prm 18) (.add (rbT (.sub r (l 1))) (.prm 13))

/-- `segE pz o u` -/
def segET (u : NE) : TE :=
  .ite .eq u (l 0) (modMT (.sub (.cst (zl 0)) (.var (.prm 17)))) <|
  .ite .le u (.prm 2) (modMT (.sub (.cst (zl 0)) (.var (.add (.prm 17) u)))) <|
  .mul (FPT.geZG (.prm 0) (.sub (.var (.prm 18)) (.cst (zl 1))))
    (FPT.geZG (.prm 0) (.sub (.cst (.ofN (.prm 2))) (.var (.prm 18))))

/-- `eW b i` -/
def eWT (b i : NE) : TE :=
  .ite .eq i (l 0) (.cst (zl 1)) (.var (.add (.add (.add b (.mul (l 2) (.prm 2))) (.mul (l 3) (.sub i (l 1)))) (l 2)))

/-- `pW b k` -/
def pWT (b k : NE) : TE := .var (.add (.add b (.prm 2)) (.sub k (l 1)))

/-- `(-1)^n` -/
def negPowZ (n : NE) : ZE := .ite .eq (.mod n (l 2)) (l 0) (zl 1) (.sub (zl 0) (zl 1))

/-- `newtE b j` (for `j ≤ L`), the loop variable at depth `k`. -/
def newtET (k : ℕ) (b j : NE) : TE :=
  .add (.sum (.min j (.prm 2)) (.mul (.cst (negPowZ (.add (.add (.lv k) j) (l 1))))
      (.mul (eWT b (.lv k)) (pWT b (.sub j (.lv k))))))
    (.cst (.ofN (.mul (.mul j (.prm 3)) (.prm 3))))

/-- `hP b a j` -/
def hPT (b a j : NE) : NE := .add (.add (.add b (.prm 10)) (.mul a (.prm 9))) (.sub j (l 1))

/-- `b + oCd + a nC + x` -/
def cdT (b a : NE) (x : NE) : NE := .add (.add (.add b (.prm 10)) (.mul a (.prm 9))) x

/-- `nfW b a` -/
def nfWT (b a : NE) : TE :=
  .ite .eq a (l 0) (.cst (zl 1)) (.var (.add (.add (.add (.add b (.prm 10)) (.mul (.sub a (l 1)) (.prm 9))) (.prm 2)) (l 2)))

/-- `sgnE b j` -/
def sgnET (b j : NE) : TE :=
  .ite .eq (.mod j (l 2)) (l 0) (eWT b j) (.sub (.cst (.ofN (.prm 3))) (eWT b j))

/-- `candE o r a w`, the loop variable at depth `k`. -/
def candET (k : ℕ) (r a w : NE) : TE :=
  .ite .lt w (.prm 2)
    (modPT (.add (.mul (.ite .eq w (l 0) (.cst (zl 1)) (.var (hPT (rbT r) a w))) (.cst (.tab 0 a)))
      (sgnET (rbT r) (.add w (l 1))))) <|
  .ite .eq w (.prm 2) (.sum (.prm 2) (.mul (.var (.add (rbT r) (.lv k))) (.var (hPT (rbT r) a (.add (.lv k) (l 1)))))) <|
  .ite .eq w (.add (.prm 2) (l 1)) (FPT.geZG (.prm 0) (.sub (.cst (zl 0)) (.var (cdT (rbT r) a (.prm 2))))) <|
  .ite .eq w (.add (.prm 2) (l 2))
    (.mul (nfWT (rbT r) a) (.sub (.cst (zl 1)) (.var (.add (cdT (rbT r) a (.prm 2)) (l 1))))) <|
  .mul (.var (.add (.add (sbT r) (.prm 2)) (l 1)))
    (.mul (nfWT (rbT r) a) (.var (.add (cdT (rbT r) a (.prm 2)) (l 1))))

/-- `diffE o r l`, the loop variable at depth `k`. -/
def diffET (k : ℕ) (r l' : NE) : TE :=
  .sub (.var (.add (.add (sbT r) (l 1)) l'))
    (.sum (.prm 1) (.mul (.var (.add (cdT (rbT r) (.lv k) (.prm 2)) (l 3)))
      (.cst (.tab 1 (.add (.mul (.lv k) (.prm 2)) l')))))

/-- `rndE o r v`, the loop variable at depth `k`. -/
def rndET (k : ℕ) (r v : NE) : TE :=
  .ite .lt v (.prm 2) (eqWT (.var (.prm 18)) (.cst (.ofN (.add (.add r v) (l 1))))) <|
  .ite .lt v (.mul (l 2) (.prm 2)) (modPT (.var (.add (.add (sbT r) (l 1)) (.sub v (.prm 2))))) <|
  .ite .lt v (.mul (l 5) (.prm 2))
    (.ite .eq (.mod (.sub v (.mul (l 2) (.prm 2))) (l 3)) (l 0)
      (newtET k (rbT r) (.add (.div (.sub v (.mul (l 2) (.prm 2))) (l 3)) (l 1)))
      (.ite .eq (.mod (.sub v (.mul (l 2) (.prm 2))) (l 3)) (l 1)
        (modPT (.var (.sub (.add (rbT r) v) (l 1))))
        (modPT (.mul (.cst (.tab 2 (.add (.div (.sub v (.mul (l 2) (.prm 2))) (l 3)) (l 1))))
          (.var (.sub (.add (rbT r) v) (l 1))))))) <|
  .ite .lt v (.prm 11) (candET k r (.div (.sub v (.prm 10)) (.prm 9)) (.mod (.sub v (.prm 10)) (.prm 9))) <|
  .ite .eq v (.prm 11) (.mul (.var (.add (.add (sbT r) (.prm 2)) (l 1))) (.sub (.cst (zl 1)) (nfWT (rbT r) (.prm 1)))) <|
  .ite .lt v (.prm 13) (diffET k r (.sub v (.prm 12))) <|
  .ite .eq v (.prm 13) (modMT (.sub (.var (sbT r)) (.var (.add (rbT r) (.prm 11))))) <|
  .ite .lt v (.add (.add (.prm 13) (.prm 2)) (l 1))
    (modMT (.var (.add (.add (rbT r) (.prm 12)) (.sub (.sub v (.prm 13)) (l 1))))) <|
  .mul (.var (.add (rbT r) (.prm 11))) (FPT.geZG (.prm 0) (.sub (.var (.prm 18)) (.cst (.ofN (.add r (l 2))))))

/-- `finE o u`, the loop variable at depth `k`. -/
def finET (k : ℕ) (u : NE) : TE :=
  .ite .lt u (.prm 1)
    (FPT.geZG (.prm 0) (.sub (.sum (.prm 2) (.var (.add (cdT (rbT (.lv k)) u (.prm 2)) (l 3)))) (.cst (zl 1))))
    (.mul (FPT.geZG (.prm 0) (.sub (.cst (.ofN (.prm 2))) (.var (.prm 18))))
      (FPT.geZG (.prm 0) (.sub (.cst (zl 0)) (.sum (.add (.prm 2) (l 1)) (.var (.add (sbT (.prm 2)) (.lv k)))))))

/-- `qE pz o u`, the loop variables at depth `k`. -/
def qET (k : ℕ) (u : NE) : TE :=
  .ite .lt u (.prm 8) (segET u) <|
  .ite .lt u (.prm 15) (rndET k (.div (.sub u (.prm 8)) (.prm 14)) (.mod (.sub u (.prm 8)) (.prm 14))) <|
  finET k (.sub u (.prm 15))

/-- **The template of the decoder.** -/
def decT : PE := .ofFn (.prm 16) (qET 1 (.lv 0))

/-! ### The template interprets to the decoder -/

section Val

variable (R : QPar) (pz o : ℕ) (tabs : ℕ → ℕ → ℤ)

local notation "𝔼" => env R pz o tabs

@[simp] theorem tz_eq : (env R pz o tabs).tz = tabs := rfl

theorem sb_eq (r : ℕ) : R.sb o r = if r = 0 then o else R.rb o (r - 1) + R.oSt := by
  cases r <;> simp [QPar.sb]

theorem eqWT_eval (ctx : List ℕ) (x y : TE) :
    (eqWT x y).eval 𝔼 ctx = Prm.eqW R.W (x.eval 𝔼 ctx) (y.eval 𝔼 ctx) := by
  simp [eqWT, TE.eval, NE.eval, Prm.eqW]

theorem modPT_eval (ctx : List ℕ) (e : TE) : (modPT e).eval 𝔼 ctx = R.modP (e.eval 𝔼 ctx) := by
  simp only [modPT, TE.eval, ZE.eval, NE.eval, en3]
  rw [SelT.divT_eval _ _ _ R.P (by simp [NE.eval]) (by simp [NE.eval])]
  simp [NE.eval, QPar.modP]

theorem modMT_eval (ctx : List ℕ) (e : TE) : (modMT e).eval 𝔼 ctx = R.modM (e.eval 𝔼 ctx) := by
  simp [modMT, TE.eval, ZE.eval, NE.eval, QPar.modM]

theorem rbT_eval (ctx : List ℕ) (r : NE) : (rbT r).eval 𝔼 ctx = R.rb o (r.eval 𝔼 ctx) := by
  simp [rbT, NE.eval, QPar.rb]

theorem sbT_eval (ctx : List ℕ) (r : NE) : (sbT r).eval 𝔼 ctx = R.sb o (r.eval 𝔼 ctx) := by
  simp only [sbT, NE.eval, Cmp.sel_eq, rbT_eval, en13, en18, sb_eq]

theorem cdT_eval (ctx : List ℕ) (b a x : NE) :
    (cdT b a x).eval 𝔼 ctx = b.eval 𝔼 ctx + R.oCd + a.eval 𝔼 ctx * R.nC + x.eval 𝔼 ctx := by
  simp [cdT, NE.eval]

theorem hPT_eval (ctx : List ℕ) (b a j : NE) :
    (hPT b a j).eval 𝔼 ctx = R.hP (b.eval 𝔼 ctx) (a.eval 𝔼 ctx) (j.eval 𝔼 ctx) := by
  simp [hPT, NE.eval, QPar.hP]

theorem segET_eval (ctx : List ℕ) (u : NE) : (segET u).eval 𝔼 ctx = R.segE pz o (u.eval 𝔼 ctx) := by
  simp only [segET, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, Cmp.sel_le, modMT_eval, FPT.geZG_eval,
    QPar.segE, en0, en2, en17, en18]
  split_ifs <;> simp

theorem eWT_eval (ctx : List ℕ) (b i : NE) :
    (eWT b i).eval 𝔼 ctx = R.eW (b.eval 𝔼 ctx) (i.eval 𝔼 ctx) := by
  simp only [eWT, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, QPar.eW, en2]
  split_ifs <;> simp

theorem pWT_eval (ctx : List ℕ) (b k : NE) :
    (pWT b k).eval 𝔼 ctx = R.pW (b.eval 𝔼 ctx) (k.eval 𝔼 ctx) := by
  simp [pWT, TE.eval, NE.eval, QPar.pW]

theorem negPowZ_eval (ctx : List ℕ) (n : NE) : (negPowZ n).eval 𝔼 ctx = (-1 : ℤ) ^ (n.eval 𝔼 ctx) := by
  simp only [negPowZ, ZE.eval, NE.eval, Cmp.sel_eq]
  by_cases h : n.eval 𝔼 ctx % 2 = 0
  · simp only [h, ↓reduceIte]
    rw [Even.neg_one_pow (Nat.even_iff.mpr h)]; simp
  · simp only [h, ↓reduceIte]
    rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]; simp

theorem newtET_eval (ctx : List ℕ) {b j : NE} (hb : b.LvLt ctx.length) (hj : j.LvLt ctx.length)
    (hjL : j.eval 𝔼 ctx ≤ R.L) :
    (newtET ctx.length b j).eval 𝔼 ctx = R.newtE (b.eval 𝔼 ctx) (j.eval 𝔼 ctx) := by
  simp only [newtET, TE.eval, NE.eval, en2, QPar.newtE, Nat.min_eq_left hjL, negPowZ_eval,
    eWT_eval, pWT_eval, SelT.getD_snoc_self, NE.eval_snoc _ hb, NE.eval_snoc _ hj]
  rfl

theorem nfWT_eval (ctx : List ℕ) (b a : NE) :
    (nfWT b a).eval 𝔼 ctx = R.nfW (b.eval 𝔼 ctx) (a.eval 𝔼 ctx) := by
  simp only [nfWT, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, QPar.nfW, en2, en9, en10]
  split_ifs <;> simp

theorem sgnET_eval (ctx : List ℕ) (b j : NE) :
    (sgnET b j).eval 𝔼 ctx = R.sgnE (b.eval 𝔼 ctx) (j.eval 𝔼 ctx) := by
  simp only [sgnET, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, eWT_eval, QPar.sgnE, en3]

theorem candET_eval (hT : Tabs R tabs) (ctx : List ℕ) {r a w : NE} (hr : r.LvLt ctx.length)
    (ha : a.LvLt ctx.length) (has : a.eval 𝔼 ctx < R.s) :
    (candET ctx.length r a w).eval 𝔼 ctx = R.candE o (r.eval 𝔼 ctx) (a.eval 𝔼 ctx) (w.eval 𝔼 ctx) := by
  simp only [candET, TE.eval, NE.eval, ZE.eval, Cmp.sel_lt, Cmp.sel_eq, QPar.candE, en2]
  by_cases h0 : w.eval 𝔼 ctx < R.L
  · simp only [h0, ↓reduceIte, modPT_eval, TE.eval, ZE.eval, NE.eval, Cmp.sel_eq, hPT_eval, rbT_eval,
      sgnET_eval, tz_eq, hT.xa _ has]
    split_ifs <;> simp
  simp only [h0, ↓reduceIte]
  by_cases h1 : w.eval 𝔼 ctx = R.L
  · simp only [h1, ↓reduceIte, NE.eval, rbT_eval, hPT_eval, SelT.getD_snoc_self,
      NE.eval_snoc _ hr, NE.eval_snoc _ ha]
  simp only [h1, ↓reduceIte]
  by_cases h2 : w.eval 𝔼 ctx = R.L + 1
  · simp [h2, TE.eval, NE.eval, ZE.eval, cdT_eval, rbT_eval]
  simp only [h2, ↓reduceIte]
  by_cases h3 : w.eval 𝔼 ctx = R.L + 2
  · simp [h3, NE.eval, cdT_eval, rbT_eval, nfWT_eval]
  simp [h3, NE.eval, cdT_eval, rbT_eval, sbT_eval, nfWT_eval]

theorem diffET_eval (hT : Tabs R tabs) (ctx : List ℕ) {r l' : NE} (hr : r.LvLt ctx.length)
    (hl : l'.LvLt ctx.length) (hlL : l'.eval 𝔼 ctx < R.L) :
    (diffET ctx.length r l').eval 𝔼 ctx = R.diffE o (r.eval 𝔼 ctx) (l'.eval 𝔼 ctx) := by
  simp only [diffET, TE.eval, NE.eval, ZE.eval, sbT_eval, rbT_eval, cdT_eval, QPar.diffE, en1, en2,
    SelT.getD_snoc_self, NE.eval_snoc _ hr, NE.eval_snoc _ hl, tz_eq]
  have h : ∀ a ∈ List.range R.s, mul (var (R.rb o (r.eval 𝔼 ctx) + R.oCd + a * R.nC + R.L + 3))
      (cst (tabs 1 (a * R.L + l'.eval 𝔼 ctx))) =
      mul (var (R.rb o (r.eval 𝔼 ctx) + R.oCd + a * R.nC + R.L + 3)) (cst (R.ca a (l'.eval 𝔼 ctx) : ℤ)) :=
    fun a ha => by rw [hT.ca a (List.mem_range.1 ha) _ hlL]
  rw [List.map_congr_left h]

theorem rndET_eval (hT : Tabs R tabs) (ctx : List ℕ) {r v : NE} (hr : r.LvLt ctx.length)
    (hv : v.LvLt ctx.length) :
    (rndET ctx.length r v).eval 𝔼 ctx = R.rndE o (r.eval 𝔼 ctx) (v.eval 𝔼 ctx) := by
  simp only [rndET, TE.eval, NE.eval, ZE.eval, Cmp.sel_lt, Cmp.sel_eq, QPar.rndE, en2, en11, en13]
  by_cases h0 : v.eval 𝔼 ctx < R.L
  · simp [h0, eqWT_eval, TE.eval, NE.eval, ZE.eval]
  simp only [h0, ↓reduceIte]
  by_cases h1 : v.eval 𝔼 ctx < 2 * R.L
  · simp [h1, modPT_eval, TE.eval, NE.eval, sbT_eval]
  simp only [h1, ↓reduceIte]
  by_cases h2 : v.eval 𝔼 ctx < 5 * R.L
  · simp only [h2, ↓reduceIte]
    by_cases h3 : (v.eval 𝔼 ctx - 2 * R.L) % 3 = 0
    · simp only [h3, ↓reduceIte]
      rw [newtET_eval R pz o tabs ctx (by simp [rbT, NE.LvLt, hr]) (by simp [NE.LvLt, hv])
        (by simp only [NE.eval, en2]; omega)]
      simp [NE.eval, rbT_eval]
    simp only [h3, ↓reduceIte]
    by_cases h4 : (v.eval 𝔼 ctx - 2 * R.L) % 3 = 1
    · simp [h4, modPT_eval, TE.eval, NE.eval, rbT_eval]
    simp [h4, modPT_eval, TE.eval, NE.eval, ZE.eval, rbT_eval, hT.inv _ (by omega : (v.eval 𝔼 ctx - 2 * R.L) / 3 + 1 ≤ R.L)]
  simp only [h2, ↓reduceIte]
  by_cases h5 : v.eval 𝔼 ctx < R.oAc
  · simp only [h5, ↓reduceIte]
    rw [candET_eval R pz o tabs hT ctx hr (by simp [NE.LvLt, hv])
      (by simp only [NE.eval, en9, en10]; exact (Nat.div_lt_iff_lt_mul (by qomega)).2 (by qomega))]
    simp [NE.eval]
  simp only [h5, ↓reduceIte]
  by_cases h6 : v.eval 𝔼 ctx = R.oAc
  · simp [h6, NE.eval, sbT_eval, rbT_eval, nfWT_eval]
  simp only [h6, ↓reduceIte]
  by_cases h7 : v.eval 𝔼 ctx < R.oSt
  · simp only [h7, ↓reduceIte]
    rw [diffET_eval R pz o tabs hT ctx hr (by simp [NE.LvLt, hv]) (by simp only [NE.eval, en12]; qomega)]
    simp [NE.eval]
  simp only [h7, ↓reduceIte]
  by_cases h8 : v.eval 𝔼 ctx = R.oSt
  · simp [h8, modMT_eval, TE.eval, NE.eval, sbT_eval, rbT_eval]
  simp only [h8, ↓reduceIte]
  by_cases h9 : v.eval 𝔼 ctx < R.oSt + R.L + 1
  · simp [h9, modMT_eval, TE.eval, NE.eval, rbT_eval]
  simp [h9, TE.eval, NE.eval, ZE.eval, rbT_eval]

theorem finET_eval (ctx : List ℕ) {u : NE} (hu : u.LvLt ctx.length) :
    (finET ctx.length u).eval 𝔼 ctx = R.finE o (u.eval 𝔼 ctx) := by
  simp only [finET, TE.eval, NE.eval, ZE.eval, Cmp.sel_lt, FPT.geZG_eval, QPar.finE, en0, en1, en2,
    en18, cdT_eval, rbT_eval, sbT_eval, SelT.getD_snoc_self, NE.eval_snoc _ hu, Nat.cast_one,
    Nat.cast_zero]

theorem qET_eval (hT : Tabs R tabs) (ctx : List ℕ) {u : NE} (hu : u.LvLt ctx.length) :
    (qET ctx.length u).eval 𝔼 ctx = R.qE pz o (u.eval 𝔼 ctx) := by
  simp only [qET, TE.eval, NE.eval, Cmp.sel_lt, QPar.qE, en8, en15]
  by_cases h0 : u.eval 𝔼 ctx < R.nS0
  · simp only [h0, ↓reduceIte, segET_eval]
  simp only [h0, ↓reduceIte]
  by_cases h1 : u.eval 𝔼 ctx < R.oFin
  · simp only [h1, ↓reduceIte]
    rw [rndET_eval R pz o tabs hT ctx (by simp [NE.LvLt, hu]) (by simp [NE.LvLt, hu])]
    simp [NE.eval]
  simp only [h1, ↓reduceIte]
  rw [finET_eval R pz o tabs ctx (by simp [NE.LvLt, hu])]
  simp [NE.eval]

/-- **The template interprets to the decoder.** -/
theorem decT_eval (hT : Tabs R tabs) : decT.eval (env R pz o tabs) [] = R.Dec pz o := by
  rw [QPar.Dec, ofFn_eq_range (f := R.qE pz o)]
  simp only [decT, PE.eval, NE.eval, en16]
  refine List.map_congr_left fun u _ => ?_
  have := qET_eval R pz o tabs hT [u] (u := .lv 0) (by simp [NE.LvLt])
  simpa [NE.eval] using this

end Val

end FqT

end Gen

end LinearQuerySynthesis
