/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenChol
import LinearQuerySynthesis.Refined.ChildProg

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: one feedback update

The templates `GenS.ChT.childAX` (the blocks `P`, `C` and `G` of `ChildC.childProg`) and
`GenS.ChT.childBX` (the blocks `Z` and `F`), and the counted program `childC`, which emits them
around the counted Cholesky solve (`CholT.cholX`, shifted by the start `oG` of its block).

* `childC_val`: under `ChildOK` and `CholOK`, `childC` emits `ChildC.childProg k s e q f b w`
  shifted by `c`.
* `childC_cost_le`: the cost.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenS

open Exec SLC SLC.WExp Gen RT XC

theorem wshift_shift (a b : ℕ) : ∀ e : WExp, (e.shift a).shift b = e.shift (a + b)
  | .var _ => by simp only [WExp.shift, Nat.add_assoc]
  | .cst _ => rfl
  | .add x y => by simp only [WExp.shift, wshift_shift a b x, wshift_shift a b y]
  | .sub x y => by simp only [WExp.shift, wshift_shift a b x, wshift_shift a b y]
  | .mul x y => by simp only [WExp.shift, wshift_shift a b x, wshift_shift a b y]
  | .sar x _ => by simp only [WExp.shift, wshift_shift a b x]

theorem xshift_shift (a b : ℕ) (x : XE) : (x.shift a).shift b = x.shift (a + b) := by
  cases x with
  | e x => exact congrArg XE.e (wshift_shift a b x)
  | div a' c => simp only [XE.shift, Nat.add_assoc]
  | sqrt a' => simp only [XE.shift, Nat.add_assoc]

theorem map_xshift_shift (a b : ℕ) (l : List XE) :
    (l.map (XE.shift a)).map (XE.shift b) = l.map (XE.shift (a + b)) := by
  simp only [List.map_map]
  exact List.map_congr_left fun x _ => xshift_shift a b x

namespace ChT

/-! ### Positions -/

abbrev kN : NE := .prm 0
abbrev sN : NE := .prm 1
def ksN : NE := .add kN sN
def vrIN (x y : NE) : NE := .add (.mul x ksN) y
def viIN (x y : NE) : NE := .add (.mul ksN ksN) (.add (.mul x ksN) y)
def zrIN (l m : NE) : NE := .add (.mul (.lit 2) (.mul ksN ksN)) (.add (.mul l sN) m)
def ziIN (l m : NE) : NE := .add (.add (.mul (.lit 2) (.mul ksN ksN)) (.mul sN sN)) (.add (.mul l sN) m)
def pRIN (i j : NE) : NE := .add (.prm 5) (.add (.mul i sN) j)
def pIIN (i j : NE) : NE := .add (.add (.prm 5) (.mul sN sN)) (.add (.mul i sN) j)
def cRIN (i c : NE) : NE := .add (.prm 6) (.add (.mul i kN) c)
def cIIN (i c : NE) : NE := .add (.add (.prm 6) (.mul sN kN)) (.add (.mul i kN) c)
def zRIN (i l : NE) : NE := .add (.prm 8) (.add (.mul i sN) l)
def zIIN (i l : NE) : NE := .add (.add (.prm 8) (.mul kN sN)) (.add (.mul i sN) l)
def zIN (i c t : NE) : NE :=
  .add (.add (.add (.prm 10) (.mul sN (.prm 11))) (.mul (.lit 10) (.mul sN kN)))
    (.add (.mul (.lit 10) (.add (.mul (.sub (.sub sN (.lit 1)) i) kN) c)) t)
def xRPN (l c : NE) : NE := .add (.prm 7) (zIN l c (.lit 5))
def xIPN (l c : NE) : NE := .add (.prm 7) (zIN l c (.lit 9))

/-! ### Entries (the position `p` at depth `0`, the sums at depth `1`) -/

def mReT (i j : NE) : RE :=
  .sumF sN (.sub (.mul (.var (vrIN (.add kN i) (.add kN (.lv 1)))) (.var (zrIN (.lv 1) j)))
    (.mul (.var (viIN (.add kN i) (.add kN (.lv 1)))) (.var (ziIN (.lv 1) j))))
def mImT (i j : NE) : RE :=
  .sumF sN (.add (.mul (.var (vrIN (.add kN i) (.add kN (.lv 1)))) (.var (ziIN (.lv 1) j)))
    (.mul (.var (viIN (.add kN i) (.add kN (.lv 1)))) (.var (zrIN (.lv 1) j))))
def pReT (i j : NE) : RE :=
  .sub (.cst (.ite .eq i j (.prm 0) (SelT.zc 0))) (.sar (.mul (mReT i j) (.cst (.prm 0))) (.prm 2))
def pImT (i j : NE) : RE := .sub (.cst (SelT.zc 0)) (.sar (.mul (mImT i j) (.cst (.prm 0))) (.prm 2))

/-- The block `P`. -/
def blkPX : XP := .ofFn (.mul (.lit 2) (.mul sN sN)) (.e (.ite .lt (.lv 0) (.mul sN sN)
  (pReT (.div (.lv 0) sN) (.mod (.lv 0) sN))
  (pImT (.div (.sub (.lv 0) (.mul sN sN)) sN) (.mod (.sub (.lv 0) (.mul sN sN)) sN))))

def cReT (i c : NE) : RE := .sar (.mul (.var (vrIN (.add kN i) c)) (.cst (.prm 0))) (.prm 3)
def cImT (i c : NE) : RE := .sar (.mul (.var (viIN (.add kN i) c)) (.cst (.prm 0))) (.prm 3)

/-- The block `C`. -/
def blkCX : XP := .ofFn (.mul (.lit 2) (.mul sN kN)) (.e (.ite .lt (.lv 0) (.mul sN kN)
  (cReT (.div (.lv 0) kN) (.mod (.lv 0) kN))
  (cImT (.div (.sub (.lv 0) (.mul sN kN)) kN) (.mod (.sub (.lv 0) (.mul sN kN)) kN))))

def grT (i j : NE) : RE := .sumF sN (.add (.mul (.var (pRIN (.lv 1) i)) (.var (pRIN (.lv 1) j)))
  (.mul (.var (pIIN (.lv 1) i)) (.var (pIIN (.lv 1) j))))
def giT (i j : NE) : RE := .sumF sN (.sub (.mul (.var (pRIN (.lv 1) i)) (.var (pIIN (.lv 1) j)))
  (.mul (.var (pIIN (.lv 1) i)) (.var (pRIN (.lv 1) j))))
def brT (i c : NE) : RE := .sumF sN (.add (.mul (.var (pRIN (.lv 1) i)) (.var (cRIN (.lv 1) c)))
  (.mul (.var (pIIN (.lv 1) i)) (.var (cIIN (.lv 1) c))))
def biT (i c : NE) : RE := .sumF sN (.sub (.mul (.var (pRIN (.lv 1) i)) (.var (cIIN (.lv 1) c)))
  (.mul (.var (pIIN (.lv 1) i)) (.var (cRIN (.lv 1) c))))

/-- The block `G`. -/
def blkGX : XP :=
  let p : NE := .lv 0
  let ss : NE := .mul sN sN
  .ofFn (.add (.mul (.lit 2) ss) (.mul (.lit 2) (.mul sN kN))) (.e <|
    .ite .lt p ss (grT (.div p sN) (.mod p sN)) <|
    .ite .lt p (.mul (.lit 2) ss) (giT (.div (.sub p ss) sN) (.mod (.sub p ss) sN)) <|
    .ite .lt p (.add (.mul (.lit 2) ss) (.mul sN kN))
      (brT (.div (.sub p (.mul (.lit 2) ss)) kN) (.mod (.sub p (.mul (.lit 2) ss)) kN)) <|
    biT (.div (.sub (.sub p (.mul (.lit 2) ss)) (.mul sN kN)) kN)
      (.mod (.sub (.sub p (.mul (.lit 2) ss)) (.mul sN kN)) kN))

def bzRT (i l : NE) : RE :=
  .sumF sN (.sub (.mul (.var (vrIN i (.add kN (.lv 1)))) (.var (zrIN (.lv 1) l)))
    (.mul (.var (viIN i (.add kN (.lv 1)))) (.var (ziIN (.lv 1) l))))
def bzIT (i l : NE) : RE :=
  .sumF sN (.add (.mul (.var (vrIN i (.add kN (.lv 1)))) (.var (ziIN (.lv 1) l)))
    (.mul (.var (viIN i (.add kN (.lv 1)))) (.var (zrIN (.lv 1) l))))

/-- The block `Z`. -/
def blkZX : XP := .ofFn (.mul (.lit 2) (.mul kN sN)) (.e (.ite .lt (.lv 0) (.mul kN sN)
  (bzRT (.div (.lv 0) sN) (.mod (.lv 0) sN))
  (bzIT (.div (.sub (.lv 0) (.mul kN sN)) sN) (.mod (.sub (.lv 0) (.mul kN sN)) sN))))

def fReT (i c : NE) : RE :=
  .sar (.mul (.add (.mul (.var (vrIN i c)) (.cst (.prm 1)))
      (.sumF sN (.sub (.mul (.var (zRIN i (.lv 1))) (.var (xRPN (.lv 1) c)))
        (.mul (.var (zIIN i (.lv 1))) (.var (xIPN (.lv 1) c)))))) (.cst (.prm 2))) (.prm 4)
def fImT (i c : NE) : RE :=
  .sar (.mul (.add (.mul (.var (viIN i c)) (.cst (.prm 1)))
      (.sumF sN (.add (.mul (.var (zRIN i (.lv 1))) (.var (xIPN (.lv 1) c)))
        (.mul (.var (zIIN i (.lv 1))) (.var (xRPN (.lv 1) c)))))) (.cst (.prm 2))) (.prm 4)

/-- The block `F`. -/
def blkFX : XP := .ofFn (.mul (.lit 2) (.mul kN kN)) (.e (.ite .lt (.lv 0) (.mul kN kN)
  (fReT (.div (.lv 0) kN) (.mod (.lv 0) kN))
  (fImT (.div (.sub (.lv 0) (.mul kN kN)) kN) (.mod (.sub (.lv 0) (.mul kN kN)) kN))))

/-- The blocks before the Cholesky solve, and after it. -/
def childAX : XP := .app blkPX (.app blkCX blkGX)
def childBX : XP := .app blkZX blkFX

/-- **The environment fits the blocks of the feedback update.** -/
structure ChildOK (k s e q f b : ℕ) (E : Env) : Prop where
  hk : E.en 0 = k
  hs : E.en 1 = s
  heq : E.en 2 = e + q
  he : E.en 3 = e
  heqf : E.en 4 = e + q + f
  hoP : E.en 5 = ChildC.oP k s
  hoC : E.en 6 = ChildC.oC k s
  hoG : E.en 7 = ChildC.oG k s
  hoZ : E.en 8 = ChildC.oZ k s
  hnIn : E.en 10 = CholC.nIn s k
  hbc : E.en 11 = CholC.bc s
  hz0 : E.ez 0 = 2 ^ f
  hz1 : E.ez 1 = 2 ^ (q + f)
  hz2 : E.ez 2 = 2 ^ b

section Eval

variable {k s e q f b : ℕ} {E : Env} (hE : ChildOK k s e q f b E)
include hE

theorem blkPX_eval : blkPX.eval E [] = ChildC.blkP k s e q f := by
  simp only [blkPX, pReT, pImT, mReT, mImT, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_lt,
    Cmp.sel_eq, ksN, vrIN, viIN, zrIN, ziIN, List.getD_cons_zero, List.getD_cons_succ,
    List.cons_append, List.nil_append, hE.hk, hE.hs, hE.heq, hE.hz0, SelT.zc, Nat.cast_zero]
  refine range_map_eq_ofFn fun p => ?_
  simp only [ChildC.pReE, ChildC.pImE, ChildC.mReE, ChildC.mImE, childSumE_eq, ChildC.vrI, ChildC.viI,
    ChildC.zrI, ChildC.ziI]

theorem blkCX_eval : blkCX.eval E [] = ChildC.blkC k s e f := by
  simp only [blkCX, cReT, cImT, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_lt, ksN, vrIN,
    viIN, List.getD_cons_zero, List.nil_append, hE.hk, hE.hs, hE.he, hE.hz0]
  refine range_map_eq_ofFn fun p => ?_
  simp only [ChildC.cReE, ChildC.cImE, ChildC.vrI, ChildC.viI]

theorem blkGX_eval : blkGX.eval E [] = ChildC.blkG k s := by
  simp only [blkGX, grT, giT, brT, biT, XP.eval, XT.eval, RE.eval, NE.eval, Cmp.sel_lt, pRIN, pIIN,
    cRIN, cIIN, List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append, hE.hk,
    hE.hs, hE.hoP, hE.hoC]
  refine range_map_eq_ofFn fun p => ?_
  simp only [ChildC.gEnt, ChildC.grE, ChildC.giE, ChildC.brE, ChildC.biE, childSumE_eq, ChildC.pRI,
    ChildC.pII, ChildC.cRI, ChildC.cII]

theorem blkZX_eval : blkZX.eval E [] = ChildC.blkZ k s := by
  simp only [blkZX, bzRT, bzIT, XP.eval, XT.eval, RE.eval, NE.eval, Cmp.sel_lt, ksN, vrIN, viIN, zrIN,
    ziIN, List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append, hE.hk, hE.hs]
  refine range_map_eq_ofFn fun p => ?_
  simp only [ChildC.bzRE, ChildC.bzIE, childSumE_eq, ChildC.vrI, ChildC.viI, ChildC.zrI, ChildC.ziI]

theorem blkFX_eval : blkFX.eval E [] = ChildC.blkF k s e q f b := by
  simp only [blkFX, fReT, fImT, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_lt, ksN, vrIN,
    viIN, zRIN, zIIN, xRPN, xIPN, zIN, List.getD_cons_zero, List.getD_cons_succ, List.cons_append,
    List.nil_append, hE.hk, hE.hs, hE.heqf, hE.hoG, hE.hoZ, hE.hnIn, hE.hbc, hE.hz1, hE.hz2]
  refine range_map_eq_ofFn fun p => ?_
  simp only [ChildC.fReE, ChildC.fImE, childSumE_eq, ChildC.vrI, ChildC.viI, ChildC.zRI, ChildC.zII,
    ChildC.xRP, ChildC.xIP, CholC.xrV, CholC.xiV, CholC.zI]

end Eval

/-! ### The counted feedback update -/

/-- **The counted feedback update**, shifted by `c`: the blocks `P, C, G`, the Cholesky solve at
`c + oG`, and the blocks `Z, F`. -/
def childC (E Ec : Env) (oG c : ℕ) : Cnt (List XE) := do
  let A ← childAX.evalC E c []
  let cg ← addN c oG
  let X ← CholT.cholX.evalC Ec cg []
  let B ← childBX.evalC E c []
  pure (A ++ (X ++ B))

/-- **The counted feedback update emits the program of the feedback update.** -/
theorem childC_val {k s e q f b w : ℕ} {E Ec : Env} (hE : ChildOK k s e q f b E)
    (hc : CholT.CholOK s k f w Ec) (c : ℕ) :
    (childC E Ec (ChildC.oG k s) c).val = (ChildC.childProg k s e q f b w).map (XE.shift c) := by
  simp only [childC, val_bind, val_pure, addN_val, XP.evalC_val, childAX, childBX, XP.eval,
    blkPX_eval hE, blkCX_eval hE, blkGX_eval hE, blkZX_eval hE, blkFX_eval hE, CholT.cholX_eval hc,
    ChildC.childProg, ChildC.blkX, List.map_append, map_xshift_shift, Nat.add_comm c, List.append_assoc]

theorem childAX_cdA : childAX.cdA [] = (12, 3) := by decide
theorem childBX_cdA : childBX.cdA [] = (52, 3) := by decide

theorem childAX_ob (E : Env) : childAX.ob E [] = 9 + 72 * (E.en 1 * E.en 0) + 34 * E.en 1 ^ 2 +
    280 * (E.en 1 ^ 2 * E.en 0) + 452 * E.en 1 ^ 3 := by
  simp only [childAX, blkPX, blkCX, blkGX, pReT, pImT, mReT, mImT, cReT, cImT, grT, giT, brT, biT, ksN,
    vrIN, viIN, zrIN, ziIN, pRIN, pIIN, cRIN, cIIN, SelT.zc, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob]
  ring

theorem childBX_ob (E : Env) : childBX.ob E [] = 4 + 6 * (E.en 0 * E.en 1) +
    164 * (E.en 0 * E.en 1 ^ 2) + 46 * E.en 0 ^ 2 + 188 * (E.en 0 ^ 2 * E.en 1) := by
  simp only [childBX, blkZX, blkFX, bzRT, bzIT, fReT, fImT, ksN, vrIN, viIN, zrIN, ziIN, zRIN, zIIN,
    xRPN, xIPN, zIN, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob]
  ring

theorem childAX_ob_le (E : Env) : childAX.ob E [] ≤ 847 * (E.en 0 + E.en 1 + 1) ^ 3 := by
  rw [childAX_ob]
  generalize E.en 0 = k
  generalize E.en 1 = s
  nlinarith [Nat.zero_le (k * s), Nat.zero_le (k * s ^ 2), Nat.zero_le (k ^ 2 * s), Nat.zero_le (k ^ 2),
    Nat.zero_le (s ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (s ^ 3), Nat.zero_le k, Nat.zero_le s]

theorem childBX_ob_le (E : Env) : childBX.ob E [] ≤ 408 * (E.en 0 + E.en 1 + 1) ^ 3 := by
  rw [childBX_ob]
  generalize E.en 0 = k
  generalize E.en 1 = s
  nlinarith [Nat.zero_le (k * s), Nat.zero_le (k * s ^ 2), Nat.zero_le (k ^ 2 * s), Nat.zero_le (k ^ 2),
    Nat.zero_le (s ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (s ^ 3), Nat.zero_le k, Nat.zero_le s]

/-- **The cost of the counted feedback update**: at most
`(1256 (k + s + 1)³ + 30000 (s + 1)² (bc + k + 1) + 1) cB Z`, the numbers at most `M`, the offset
`c + oG` below `2^Z` and `431 M³ < 2^Z`. -/
theorem childC_cost_le {E Ec : Env} {M Z oG c : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (hEc : EnvB Ec M)
    (hT : E.TabOK) (hTc : Ec.TabOK) (hZ : 1 ≤ Z) (hc : c + oG < 2 ^ Z) (h : 431 * M ^ 3 < 2 ^ Z) :
    (childC E Ec oG c).cost ≤ (1256 * (E.en 0 + E.en 1 + 1) ^ 3 +
      30000 * ((Ec.en 0 + 1) ^ 2 * (Ec.en 4 + Ec.en 1 + 1)) + 1) * cB Z := by
  have hM3 : M ^ 3 ≥ 1 := Nat.one_le_pow _ _ hM
  have hc1 : c < 2 ^ Z := by omega
  have hoG : oG < 2 ^ Z := by omega
  have h1 := XP.cost_le_of_cdA childAX hM hE hT hZ hc1 (by rw [childAX_cdA]; show 12 * M ^ 3 < 2 ^ Z; omega)
  have h2 := CholT.cholX_cost_le hM hEc hTc hZ hc h
  have h3 := XP.cost_le_of_cdA childBX hM hE hT hZ hc1 (by rw [childBX_cdA]; show 52 * M ^ 3 < 2 ^ Z; omega)
  have h4 := cN_le_cB hc1 hoG
  have hA := childAX_ob_le E
  have hB := childBX_ob_le E
  simp only [childC, cost_bind, cost_pure, add_zero, addN_cost, addN_val]
  have e1 : childAX.ob E [] * cB Z ≤ 847 * (E.en 0 + E.en 1 + 1) ^ 3 * cB Z := Nat.mul_le_mul_right _ hA
  have e2 : childBX.ob E [] * cB Z ≤ 408 * (E.en 0 + E.en 1 + 1) ^ 3 * cB Z := Nat.mul_le_mul_right _ hB
  have e : (1256 * (E.en 0 + E.en 1 + 1) ^ 3 + 30000 * ((Ec.en 0 + 1) ^ 2 * (Ec.en 4 + Ec.en 1 + 1)) + 1) *
      cB Z = 847 * (E.en 0 + E.en 1 + 1) ^ 3 * cB Z + 408 * (E.en 0 + E.en 1 + 1) ^ 3 * cB Z +
      30000 * ((Ec.en 0 + 1) ^ 2 * (Ec.en 4 + Ec.en 1 + 1)) * cB Z + (E.en 0 + E.en 1 + 1) ^ 3 * cB Z +
      cB Z := by ring
  rw [e]
  omega

end ChT

end GenS

end Refined

end LinearQuerySynthesis
