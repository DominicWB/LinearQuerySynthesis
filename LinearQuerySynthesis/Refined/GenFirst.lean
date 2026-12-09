/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenLevel
import LinearQuerySynthesis.Refined.AddrProg

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the blocks of the first stage

Templates of the blocks of `AddrP.prog n p M` around the chain of levels: the mixed-radix decoder
`decX` (`AddrP.decP`), the validity test `valX` (`AddrP.valP`), the inputs of the chain `adX`
(`AddrP.adP M`, the words of the top matrix from a table), the permutation blocks `permX`
(`AddrP.permP`, per-level numbers from tables) and the selection `finX` (`AddrP.finP`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenS

open Exec SLC SLC.WExp Gen RT XC

/-- An environment from lists: numbers, integer numbers, tables of numbers and of integers. -/
def envG (lp : List ℕ) (lz : List ℤ) (tns : List (List ℕ)) (tzs : List (List ℤ)) : Env :=
  { en := fun i => lp.getD i 0, ez := fun i => lz.getD i 0,
    tz := fun t i => (tzs.getD t []).getD i 0, tn := fun t i => (tns.getD t []).getD i 0,
    tnB := fun t => lmax (tns.getD t []) }

theorem envG_tabOK (lp : List ℕ) (lz : List ℤ) (tns : List (List ℕ)) (tzs : List (List ℤ)) :
    (envG lp lz tns tzs).TabOK := fun _ i => getD_le_lmax _ i

theorem mixP_eq_flatten (W A o : ℕ) (Rs bp : ℕ → ℕ) : ∀ F, DivC.mixP W A o Rs bp F =
    ((List.range F).map fun f => DivC.divP W (Rs f) A (o + 3 * A * f) (DivC.qpos A o bp f)).flatten
  | 0 => rfl
  | F + 1 => by
    rw [DivC.mixP, mixP_eq_flatten W A o Rs bp F, List.range_succ, List.map_append, List.flatten_append]
    simp

theorem qpos_eq (A o : ℕ) (bp : ℕ → ℕ) (f k : ℕ) : DivC.qpos A o bp f k =
    if f = 0 then bp k else o + 3 * A * (f - 1) + 3 * (A - 1 - k) + 1 := by
  rcases f with _ | f <;> rfl

namespace FirstT

/-! ### Gadgets -/

/-- `eqE W x y`, with `W - 1` at `w1`. -/
def eqT (w1 : NE) (x y : RE) : RE := .add (.cst (SelT.zc 1)) (.sar (.mul (.sub x y) (.sub y x)) w1)

/-- `bitE x b`. -/
def bitT (x : RE) (b : NE) : RE := .sub (.sar x b) (.mul (.cst (SelT.zc 2)) (.sar x (.add b (.lit 1))))

/-! ### The decoder (numbers: `W - 1, A, nIn, KM, FD`; table `0`: the radices) -/

abbrev w1N : NE := .prm 0
abbrev AN : NE := .prm 1
abbrev nInN : NE := .prm 2
abbrev KMN : NE := .prm 3

/-- The bit `k` read by division `f`. -/
def qposN (f k : NE) : NE :=
  .ite .eq f (.lit 0) (.add KMN k)
    (.add (.add (.add nInN (.mul (.mul (.lit 3) AN) (.sub f (.lit 1)))) (.mul (.lit 3) (.sub (.sub AN (.lit 1)) k)))
      (.lit 1))

/-- Entry `p` (depth `1`) of division `f` (depth `0`). -/
def divT : XT :=
  let f : NE := .lv 0
  let p : NE := .lv 1
  let o : NE := .add nInN (.mul (.mul (.lit 3) AN) f)
  let R : ZE := .ofN (.tab 0 f)
  .ite .eq (.mod p (.lit 3)) (.lit 0)
    (.ite .eq (.div p (.lit 3)) (.lit 0) (.e (.var (qposN f (.sub AN (.lit 1)))))
      (.e (.add (.mul (.cst (SelT.zc 2)) (.var (.add (.add o (.mul (.lit 3) (.sub (.div p (.lit 3)) (.lit 1))))
          (.lit 2))))
        (.var (qposN f (.sub (.sub AN (.lit 1)) (.div p (.lit 3)))))))) <|
  .ite .eq (.mod p (.lit 3)) (.lit 1)
    (.e (.add (.cst (SelT.zc 1)) (.sar (.sub (.var (.add o (.mul (.lit 3) (.div p (.lit 3))))) (.cst R)) w1N))) <|
  .e (.sub (.var (.add o (.mul (.lit 3) (.div p (.lit 3)))))
    (.mul (.var (.add (.add o (.mul (.lit 3) (.div p (.lit 3)))) (.lit 1))) (.cst R)))

/-- **The mixed-radix decoder.** -/
def decX : XP := .loop (.prm 4) (.ofFn (.mul (.lit 3) AN) divT)

/-- The environment fits the decoder of `AddrP.decP n p`. -/
structure DecOK (n p : ℕ) (E : Env) : Prop where
  hw1 : E.en 0 = Bin.PrmB.Wh n p - 1
  hA : E.en 1 = AddrP.AN n p
  hnIn : E.en 2 = AddrP.nIn n p
  hKM : E.en 3 = AddrP.KM n p
  hFD : E.en 4 = AddrP.FD n p
  hR : ∀ f < AddrP.FD n p, E.tn 0 f = Dig.radF (AddrP.rads n p) f

theorem decX_eval {n p : ℕ} {E : Env} (hE : DecOK n p E) : decX.eval E [] = AddrP.decP n p := by
  rw [AddrP.decP, mixP_eq_flatten]
  simp only [decX, XP.eval, NE.eval, List.nil_append, hE.hFD, hE.hA]
  congr 1
  refine List.map_congr_left fun f hf => ?_
  have hf' := List.mem_range.1 hf
  rw [DivC.divP]
  refine range_map_eq_ofFn fun q => ?_
  simp only [DivC.divE, qpos_eq]
  simp only [divT, qposN, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_eq, List.getD_cons_zero,
    List.getD_cons_succ, List.cons_append, List.nil_append, hE.hw1, hE.hA, hE.hnIn, hE.hKM,
    hE.hR f hf', SelT.zc, Nat.cast_ofNat, Nat.cast_one]

/-! ### The validity test (numbers: `A, nIn, FD - 1, oV`) -/

/-- The bit `k` of the last quotient. -/
def qbN (k : NE) : NE :=
  .add (.add (.add (.prm 1) (.mul (.mul (.lit 3) (.prm 0)) (.prm 2))) (.mul (.lit 3) (.sub (.sub (.prm 0) (.lit 1)) k)))
    (.lit 1)

def orT (a b : NE) : RE := .sub (.add (.var a) (.var b)) (.mul (.var a) (.var b))

/-- **The validity test.** -/
def valX : XP :=
  let k : NE := .lv 0
  .ofFn (.add (.prm 0) (.lit 1)) <|
    .ite .eq k (.lit 0) (.e (.var (qbN (.lit 0)))) <|
    .ite .lt k (.prm 0) (.e (orT (.add (.prm 3) (.sub k (.lit 1))) (qbN k))) <|
    .e (.sub (.cst (SelT.zc 1)) (.var (.add (.prm 3) (.sub (.prm 0) (.lit 1)))))

/-- The environment fits the validity test of `AddrP.valP n p`. -/
structure ValOK (n p : ℕ) (E : Env) : Prop where
  hA : E.en 0 = AddrP.AN n p
  hnIn : E.en 1 = AddrP.nIn n p
  hFD : E.en 2 = AddrP.FD n p - 1
  hoV : E.en 3 = AddrP.oV n p

theorem valX_eval {n p : ℕ} {E : Env} (hE : ValOK n p E) (hFD : AddrP.FD n p ≠ 0) :
    valX.eval E [] = AddrP.valP n p := by
  simp only [valX, qbN, orT, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_eq, Cmp.sel_lt,
    List.getD_cons_zero, List.nil_append, hE.hA, hE.hnIn, hE.hFD, hE.hoV, SelT.zc, Nat.cast_one]
  refine range_map_eq_ofFn fun k => ?_
  simp only [AddrP.valEnt, AddrP.qb, qpos_eq, hFD, ↓reduceIte, orV]

/-! ### Inputs of the chain

Parameter layout: numbers `A, nIn, 1 + L m, J (1 + L m), L, m, nCh`; integer table `0` (words of the top matrix). -/

def dgN (f : NE) : NE :=
  .add (.add (.add (.prm 1) (.mul (.mul (.lit 3) (.prm 0)) f)) (.mul (.lit 3) (.sub (.prm 0) (.lit 1)))) (.lit 2)
def lbaseN (l : NE) : NE := .add (.lit 9) (.mul (.sub l (.lit 1)) (.add (.mul (.prm 4) (.prm 5)) (.lit 16)))
def gqN (q : NE) : NE :=
  .ite .eq q (.lit 0) (.add (.lit 14) (.mul (.prm 4) (.prm 5)))
    (.add (.lit 14) (.add (.mul (.sub (.sub (.prm 4) (.lit 1)) (.div (.sub q (.lit 1)) (.prm 5))) (.prm 5))
      (.sub (.sub (.prm 5) (.lit 1)) (.mod (.sub q (.lit 1)) (.prm 5)))))

/-- **The inputs of the chain.** -/
def adX : XP :=
  let q : NE := .lv 0
  .ofFn (.prm 6) (.ite .lt q (.prm 3)
    (.e (.var (dgN (.add (lbaseN (.add (.div q (.prm 2)) (.lit 1))) (gqN (.mod q (.prm 2)))))))
    (.e (.cst (.tab 0 (.sub q (.prm 3))))))

/-- The environment fits the inputs of the chain of `AddrP.adP n p M`. -/
structure AdOK (n p : ℕ) (M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) (E : Env) : Prop where
  hA : E.en 0 = AddrP.AN n p
  hnIn : E.en 1 = AddrP.nIn n p
  hLm : E.en 2 = 1 + Prm.L n p * fieldDeg n
  hJL : E.en 3 = Prm.J n * (1 + Prm.L n p * fieldDeg n)
  hL : E.en 4 = Prm.L n p
  hm : E.en 5 = fieldDeg n
  hnCh : E.en 6 = AddrP.nCh n p
  hM : ∀ i, E.tz 0 i = ChainC.matIn (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n)) (Bin.PrmB.eS n p (Prm.J n)) M i

theorem adX_eval {n p : ℕ} {M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)} {E : Env} (hE : AdOK n p M E) :
    adX.eval E [] = AddrP.adP n p M := by
  simp only [adX, dgN, lbaseN, gqN, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_lt, Cmp.sel_eq,
    List.getD_cons_zero, List.nil_append, hE.hA, hE.hnIn, hE.hLm, hE.hJL, hE.hL, hE.hm, hE.hnCh, hE.hM]
  refine range_map_eq_ofFn fun q => ?_
  simp only [AddrP.adEnt, AddrP.dg, AddrP.lbase, AddrP.gq]

/-! ### Permutation blocks

Parameter layout: numbers `W - 1, oP, Bsz, Nm, K₁, oA, 1 + L m, J Bsz`; tables `1, 2, 3, 4`
(per-level numbers `k + s`, `pρ`, `bL`, `oC`). -/

/-- The position of the position word `pos(u)` of level `i + 1`. -/
def pPosN (i u : NE) : NE :=
  .add (.prm 5) (.add (.tab 3 i) (.add (.mul i (.prm 6)) (.add (.prm 6)
    (.add (.add (.tab 4 i) (.mul (.lit 5) u)) (.lit 4)))))

/-- **The permutation blocks.** -/
def permX : XP :=
  let q : NE := .lv 0
  let u : NE := .lv 1
  let i : NE := .div q (.prm 2)
  let r : NE := .mod q (.prm 2)
  let ob : NE := .add (.prm 1) (.mul i (.prm 2))
  let Nm : NE := .prm 3
  let nl : NE := .tab 1 i
  let pr : NE := .tab 2 i
  .ofFn (.prm 7) <|
    .ite .lt r Nm (.ite .lt r nl (.e (eqT (.prm 0) (.var pr) (.cst (.ofN r)))) (.e (.cst (SelT.zc 0)))) <|
    .ite .lt r (.mul (.lit 2) Nm) (.ite .lt (.sub r Nm) nl
        (.e (eqT (.prm 0) (.var (pPosN i (.sub r Nm))) (.var pr))) (.e (.cst (SelT.zc 0)))) <|
    .ite .eq r (.mul (.lit 2) Nm) (.e (.sumF nl (.var (.add ob u)))) <|
    .ite .eq r (.add (.mul (.lit 2) Nm) (.lit 1))
      (.e (.add (.sumF nl (.mul (.cst (.ofN u)) (.var (.add (.add ob Nm) u))))
        (.mul (.sub (.cst (SelT.zc 1)) (.var (.add ob (.mul (.lit 2) Nm)))) (.var pr)))) <|
    .ite .eq r (.add (.mul (.lit 2) Nm) (.lit 2))
      (.e (.add (.sumF nl (.mul (.var (.add ob u)) (.var (pPosN i u))))
        (.mul (.sub (.cst (SelT.zc 1)) (.var (.add ob (.mul (.lit 2) Nm)))) (.var pr)))) <|
    .ite .eq r (.add (.mul (.lit 2) Nm) (.lit 3))
      (.e (.sumF (.prm 4) (.mul (bitT (.var (.add (.add ob (.mul (.lit 2) Nm)) (.lit 1))) u) (.var u)))) <|
    .e (.sumF (.prm 4) (.mul (bitT (.var (.add (.add ob (.mul (.lit 2) Nm)) (.lit 2))) u) (.var u)))

/-- The environment fits the permutation blocks of `AddrP.permP n p`. -/
structure PermOK (n p : ℕ) (E : Env) : Prop where
  hw1 : E.en 0 = Bin.PrmB.Wh n p - 1
  hoP : E.en 1 = AddrP.oP n p
  hB : E.en 2 = AddrP.Bsz n
  hNm : E.en 3 = AddrP.Nm n
  hK : E.en 4 = Prm.K₁ n p
  hoA : E.en 5 = AddrP.oA n p
  hLm : E.en 6 = 1 + Prm.L n p * fieldDeg n
  hn : E.en 7 = Prm.J n * AddrP.Bsz n
  hnl : ∀ i < Prm.J n, E.tn 1 i = dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)
  hpr : ∀ i < Prm.J n, E.tn 2 i = AddrP.pρ n p (i + 1)
  hbL : ∀ i < Prm.J n, E.tn 3 i = AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Bin.PrmB.Wh n p)
    (Prm.Dτ n p) (Prm.s n) (Bin.PrmB.Kf n) (Bin.PrmB.eS n p) (Prm.J n) (i + 1)
  hoC : ∀ i < Prm.J n, E.tn 4 i = SelC.oC (dimR (Prm.d₀ n) (Prm.s n) i) (Prm.s n (i + 1))

theorem permX_eval {n p : ℕ} {E : Env} (hE : PermOK n p E) : permX.eval E [] = AddrP.permP n p := by
  simp only [permX, XP.eval, NE.eval, List.nil_append, hE.hn]
  refine range_map_eq_ofFn fun q => ?_
  have hB : 0 < AddrP.Bsz n := by unfold AddrP.Bsz; omega
  have hi : (q : ℕ) / AddrP.Bsz n < Prm.J n := (Nat.div_lt_iff_lt_mul hB).2 q.2
  simp only [pPosN, eqT, bitT, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_lt, Cmp.sel_eq,
    List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append, hE.hw1, hE.hoP, hE.hB,
    hE.hNm, hE.hK, hE.hoA, hE.hLm, hE.hnl _ hi, hE.hpr _ hi, hE.hbL _ hi, hE.hoC _ hi, SelT.zc,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  simp only [AddrP.pbEnt, AddrP.pPos, SelC.posI, eqE, bitE]

/-! ### The selection (numbers: `W - 1, J, dg (fU + 2), dg (fU + 1), oV + A, oR, oP, Bsz, Nm`) -/

/-- **The selection.** -/
def finX : XP :=
  let q : NE := .lv 0
  let i : NE := .lv 1
  let J : NE := .prm 1
  let oR : NE := .prm 5
  let ob : NE := .add (.prm 6) (.mul i (.prm 7))
  .ofFn (.add J (.lit 10)) <|
    .ite .le q J (.e (eqT (.prm 0) (.var (.prm 2)) (.cst (.ofN q)))) <|
    .ite .lt q (.add J (.lit 9))
      (.e (eqT (.prm 0) (.var (.prm 3)) (.cst (.sub (.ofN q) (.add (.ofN J) (SelT.zc 1)))))) <|
    .e (.mul (.var (.prm 4)) (.sumF J (.mul (.var (.add oR (.add i (.lit 1))))
      (.add (.mul (.var (.add oR (.add (.add J (.lit 1)) (.lit 6))))
          (.var (.add ob (.add (.mul (.lit 2) (.prm 8)) (.lit 3)))))
        (.mul (.var (.add oR (.add (.add J (.lit 1)) (.lit 7))))
          (.var (.add ob (.add (.mul (.lit 2) (.prm 8)) (.lit 4)))))))))

/-- The environment fits the selection of `AddrP.finP n p`. -/
structure FinOK (n p : ℕ) (E : Env) : Prop where
  hw1 : E.en 0 = Bin.PrmB.Wh n p - 1
  hJ : E.en 1 = Prm.J n
  hd2 : E.en 2 = AddrP.dg n p (AddrP.fU n p + 2)
  hd1 : E.en 3 = AddrP.dg n p (AddrP.fU n p + 1)
  hoV : E.en 4 = AddrP.oV n p + AddrP.AN n p
  hoR : E.en 5 = AddrP.oR n p
  hoP : E.en 6 = AddrP.oP n p
  hB : E.en 7 = AddrP.Bsz n
  hNm : E.en 8 = AddrP.Nm n

theorem finX_eval {n p : ℕ} {E : Env} (hE : FinOK n p E) : finX.eval E [] = AddrP.finP n p := by
  simp only [finX, eqT, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_lt, Cmp.sel_le,
    List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append, hE.hw1, hE.hJ, hE.hd2,
    hE.hd1, hE.hoV, hE.hoR, hE.hoP, hE.hB, hE.hNm, SelT.zc, Nat.cast_one]
  refine range_map_eq_ofFn fun q => ?_
  simp only [AddrP.finEnt, eqE]

/-! ### The costs of the blocks -/

theorem decX_cdA : decX.cdA [] = (15, 2) := by decide
theorem valX_cdA : valX.cdA [] = (8, 2) := by decide
theorem adX_cdA : adX.cdA [] = (183, 4) := by decide
theorem permX_cdA : permX.cdA [] = (14, 2) := by decide
theorem finX_cdA : finX.cdA [] = (13, 2) := by decide

theorem decX_ob (E : Env) : decX.ob E [] = 2 * E.en 4 + 210 * (E.en 4 * E.en 1) := by
  simp only [decX, divT, qposN, SelT.zc, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob]
  ring

theorem valX_ob (E : Env) : valX.ob E [] = 40 + 39 * E.en 0 := by
  simp only [valX, qbN, orT, SelT.zc, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob]
  ring

theorem adX_ob (E : Env) : adX.ob E [] = 36 * E.en 6 := by
  simp only [adX, dgN, lbaseN, gqN, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob]
  ring

theorem permX_ob (E : Env) :
    permX.ob E [] = 85 * E.en 7 + 31 * (E.en 7 * E.tnB 1) + 34 * (E.en 7 * E.en 4) := by
  simp only [permX, pPosN, eqT, bitT, SelT.zc, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob]
  ring

theorem finX_ob (E : Env) : finX.ob E [] = 131 + 253 * E.en 1 + 24 * E.en 1 ^ 2 := by
  simp only [finX, eqT, SelT.zc, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob]
  ring

/-! ### The counted first stage -/

/-- The environments of the first stage. -/
structure P1Envs where
  Edec : Env
  Eval : Env
  Ead : Env
  Eperm : Env
  Efin : Env
  ch : LvT.ChEnvs
  oA : ℕ
  J : ℕ

/-- **The counted program of the first stage.** -/
def prog1C (P : P1Envs) : Cnt (List XE) := do
  let D ← decX.evalC P.Edec 0 []
  let V ← valX.evalC P.Eval 0 []
  let A ← adX.evalC P.Ead 0 []
  let C ← LvT.chC P.ch P.J P.oA
  let Q ← permX.evalC P.Eperm 0 []
  let F ← finX.evalC P.Efin 0 []
  pure (D ++ (V ++ (A ++ (C ++ (Q ++ F)))))

/-- **The counted first stage emits the program of the first stage.** -/
theorem prog1C_val {n p : ℕ} {M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)} {P : P1Envs}
    (hdec : DecOK n p P.Edec) (hval : ValOK n p P.Eval) (hFD : AddrP.FD n p ≠ 0) (had : AdOK n p M P.Ead)
    (hperm : PermOK n p P.Eperm) (hfin : FinOK n p P.Efin) (hoA : P.oA = AddrP.oA n p)
    (hJ : P.J = Prm.J n)
    (hlv : ∀ l < Prm.J n, ∀ c, (LvT.lvC (P.ch.lv l) c).val = (ChainC.PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n)
      (Bin.PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (Bin.PrmB.Kf n) (Bin.PrmB.eS n p) l).map (XE.shift c))
    (hcad : ∀ l < Prm.J n, LvT.ChAdOK (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) l (P.ch.Ead l))
    (hsh : ∀ l < Prm.J n, P.ch.sh l = l * (1 + Prm.L n p * fieldDeg n))
    (hin : ∀ l < Prm.J n, P.ch.inC (l + 1) = ChainC.inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (l + 1))
    (hlen : ∀ l < Prm.J n, P.ch.len l = (ChainC.PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Bin.PrmB.Wh n p)
      (Prm.Dτ n p) (Prm.s n) (Bin.PrmB.Kf n) (Bin.PrmB.eS n p) l).length) :
    (prog1C P).val = AddrP.prog n p M := by
  simp only [prog1C, val_bind, val_pure, XP.evalC_val, map_xshift_zero, decX_eval hdec,
    valX_eval hval hFD, adX_eval had, permX_eval hperm, finX_eval hfin, hoA, hJ,
    LvT.chC_val (Prm.J n) hlv hcad hsh hin hlen, AddrP.prog, AddrP.chainP]

/-- The operations charged to the blocks of the first stage around the chain. -/
def p1Ops (P : P1Envs) : ℕ :=
  decX.ob P.Edec [] + valX.ob P.Eval [] + adX.ob P.Ead [] + permX.ob P.Eperm [] + finX.ob P.Efin []

/-- **The cost of the counted first stage**: the environments bounded by `M`, the offsets of the
chain below `2^Z`, and `431 M⁴ < 2^Z`. -/
theorem prog1C_cost_le {P : P1Envs} {M Z : ℕ} (hM : 1 ≤ M) (hZ : 1 ≤ Z)
    (hdec : EnvB P.Edec M) (hval : EnvB P.Eval M) (had : EnvB P.Ead M) (hperm : EnvB P.Eperm M)
    (hfin : EnvB P.Efin M) (tdec : P.Edec.TabOK) (tval : P.Eval.TabOK) (tad : P.Ead.TabOK)
    (tperm : P.Eperm.TabOK) (tfin : P.Efin.TabOK) (hch : LvT.ChFit P.ch M Z P.J P.oA)
    (h : 431 * M ^ 4 < 2 ^ Z) :
    (prog1C P).cost ≤ (p1Ops P + LvT.chOps P.ch P.J) * cB Z := by
  have h2 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right hM (by norm_num)
  have h3 : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right hM (by norm_num)
  have h0 : (0 : ℕ) < 2 ^ Z := by positivity
  have c1 := XP.cost_le_of_cdA decX hM hdec tdec hZ h0 (by rw [decX_cdA]; show 15 * M ^ 2 < 2 ^ Z; omega)
  have c2 := XP.cost_le_of_cdA valX hM hval tval hZ h0 (by rw [valX_cdA]; show 8 * M ^ 2 < 2 ^ Z; omega)
  have c3 := XP.cost_le_of_cdA adX hM had tad hZ h0 (by rw [adX_cdA]; show 183 * M ^ 4 < 2 ^ Z; omega)
  have c4 := LvT.chC_cost_le hM hZ (by omega) P.J P.oA hch
  have c5 := XP.cost_le_of_cdA permX hM hperm tperm hZ h0
    (by rw [permX_cdA]; show 14 * M ^ 2 < 2 ^ Z; omega)
  have c6 := XP.cost_le_of_cdA finX hM hfin tfin hZ h0 (by rw [finX_cdA]; show 13 * M ^ 2 < 2 ^ Z; omega)
  simp only [prog1C, cost_bind, cost_pure, add_zero]
  unfold p1Ops
  simp only [Nat.add_mul]
  omega

end FirstT

end GenS

end Refined

end LinearQuerySynthesis
