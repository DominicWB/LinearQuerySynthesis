import LinearQuerySynthesis.Refined.GenTermS
import LinearQuerySynthesis.Consistency.Generation.Camp.W1c.CoefT
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.Rel
import LinearQuerySynthesis.Refined.CoefBlk

set_option autoImplicit false

/-!
`CfB.Coef W q r β Kh wr wi pd pk pm o` (`Refined/CoefBlk.lean`) as one constant program template
`CoefT.coefX` of `Refined/GenTmpl.lean`, read in an environment of ten numbers, two integers and
one table:

* numbers `W - 1, q, r, β, K_h, b = CoefR.phPrec r β, pd, pk, pm, o` (`0`–`9`), integers `wr, wi`
  (`0`, `1`), table `0`: the powers `2^i` for `i ≤ q + 2r + b` (`CoefOK`);
* **`coefX_eval`**: under `CoefOK`, the template evaluates to the coefficient block.

The template reproduces the five parts of the block (`flE`, `lpE`, `rdE`, `sgE`, `parE`) term by
term. It is placed in the templates of the stages by relocation (`Rel`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace CoefT

open SLC SLC.WExp Gen RT XC


/-! ### Gadgets and names -/

/-- The integer constant `k`. -/
abbrev zk (k : ℕ) : ZE := .ofN (.lit k)

/-- The power `2^x` (table `0`). -/
abbrev pw (x : NE) : ZE := .tab 0 x

/-- `geZ W e`, with `W - 1` the number `0`. -/
def geT (e : RE) : RE := .add (.cst (zk 1)) (.sar e (.prm 0))

/-- `bitE x b`. -/
def bitT (x : RE) (b : NE) : RE := .sub (.sar x b) (.mul (.cst (zk 2)) (.sar x (.add b (.lit 1))))

abbrev qN : NE := .prm 1
abbrev rN : NE := .prm 2
abbrev bN : NE := .prm 3
abbrev khN : NE := .prm 4
abbrev bpN : NE := .prm 5
abbrev pdN : NE := .prm 6
abbrev pkN : NE := .prm 7
abbrev pmN : NE := .prm 8
abbrev oN : NE := .prm 9

/-- `o + q + k`. -/
abbrev oq (k : ℕ) : NE := .add (.add oN qN) (.lit k)

/-- `oL q o = o + (q + 13)`. -/
abbrev oLN : NE := .add oN (.add qN (.lit 13))

/-- `pe q β o = oL q o + 7 β`. -/
abbrev peN : NE := .add oLN (.mul (.lit 7) bN)

/-- `os q β o = pe q β o + 6`. -/
abbrev osN : NE := .add peN (.lit 6)

/-! ### The template -/

/-- **The flag words** (`flE`, loop variable `0`). -/
def flT : XT :=
  let u : NE := .lv 0
  .ite .lt u (.add qN (.lit 1))
    (.e (geT (.sub (.sub (.var pdN) (.cst (zk 1))) (.cst (pw u))))) <|
  .ite .eq u (.add qN (.lit 1)) (.e (.sumF (.add qN (.lit 1)) (.var (.add oN (.lv 1))))) <|
  .ite .eq u (.add qN (.lit 2))
    (.e (.add (.cst (zk 1)) (.sumF (.add qN (.lit 1)) (.mul (.var (.add oN (.lv 1))) (.cst (pw (.lv 1))))))) <|
  .ite .eq u (.add qN (.lit 3)) (.e (geT (.sub (.var pdN) (.cst (zk 1))))) <|
  .ite .eq u (.add qN (.lit 4))
    (.e (.sub (.add (.mul (.cst (zk 4)) (.var pdN)) (.cst (zk 1))) (.var (oq 3)))) <|
  .ite .eq u (.add qN (.lit 5)) (.e (.mul (.cst (pw (.mul (.lit 2) rN))) (.var (oq 2)))) <|
  .ite .eq u (.add qN (.lit 6)) (.div (oq 5) (oq 4)) <|
  .ite .eq u (.add qN (.lit 7)) (.sqrt (oq 6)) <|
  .ite .eq u (.add qN (.lit 8)) (.e (.mul (.var (oq 3)) (.var (oq 7)))) <|
  .ite .eq u (.add qN (.lit 9))
    (.e (.mul (.cst (pw (.mul (.lit 2) rN)))
      (.mul (.var (oq 3)) (.sub (.mul (.cst (zk 4)) (.var pdN)) (.var (oq 2)))))) <|
  .ite .eq u (.add qN (.lit 10)) (.div (oq 9) (oq 4)) <|
  .ite .eq u (.add qN (.lit 11)) (.sqrt (oq 10)) <|
  .e (.add (.mul (.var (oq 3)) (.var (oq 11))) (.mul (.sub (.cst (zk 1)) (.var (oq 3))) (.cst (pw rN))))

/-- The real part of the running power before round `t`. -/
def aReT (t : NE) : RE :=
  .ite .eq t (.lit 0) (.cst (pw bpN)) (.var (.sub (.add oLN (.mul (.lit 7) t)) (.lit 2)))

/-- The imaginary part of the running power before round `t`. -/
def aImT (t : NE) : RE :=
  .ite .eq t (.lit 0) (.cst (zk 0)) (.var (.sub (.add oLN (.mul (.lit 7) t)) (.lit 1)))

/-- **The words of the powering** (`lpE`, loop variable `0`: word `7t + e`). -/
def lpT : XT :=
  let t : NE := .div (.lv 0) (.lit 7)
  let e : NE := .mod (.lv 0) (.lit 7)
  let w : NE := .add oLN (.mul (.lit 7) t)
  .ite .eq e (.lit 0) (.e (bitT (.var pkN) (.sub (.sub bN (.lit 1)) t))) <|
  .ite .eq e (.lit 1) (.e (.sub (.mul (aReT t) (aReT t)) (.mul (aImT t) (aImT t)))) <|
  .ite .eq e (.lit 2) (.e (.mul (.cst (zk 2)) (.mul (aReT t) (aImT t)))) <|
  .ite .eq e (.lit 3)
    (.e (.add (.mul (.var w) (.cst (.prm 0))) (.mul (.sub (.cst (zk 1)) (.var w)) (.cst (pw bpN))))) <|
  .ite .eq e (.lit 4) (.e (.mul (.var w) (.cst (.prm 1)))) <|
  .ite .eq e (.lit 5)
    (.e (.sar (.sub (.mul (.var (.add w (.lit 1))) (.var (.add w (.lit 3))))
      (.mul (.var (.add w (.lit 2))) (.var (.add w (.lit 4))))) (.mul (.lit 2) bpN))) <|
  .e (.sar (.add (.mul (.var (.add w (.lit 1))) (.var (.add w (.lit 4))))
      (.mul (.var (.add w (.lit 2))) (.var (.add w (.lit 3))))) (.mul (.lit 2) bpN))

/-- `min(x, 2^r)` of the word `px`. -/
def minT (px : NE) : RE :=
  .sub (.var px) (.mul (geT (.sub (.var px) (.cst (pw rN)))) (.sub (.var px) (.cst (pw rN))))

/-- `max(x, -2^r)` of the word `px`. -/
def maxT (px : NE) : RE :=
  .add (.var px) (.mul (geT (.sub (.cst (.sub (zk 0) (pw rN))) (.var px)))
    (.sub (.cst (.sub (zk 0) (pw rN))) (.var px)))

/-- **The rounding and the clamping** (`rdE`, loop variable `0`). -/
def rdT : XT :=
  let u : NE := .lv 0
  let h : ZE := pw (.sub (.sub bpN rN) (.lit 1))
  .ite .eq u (.lit 0) (.e (.sar (.add (aReT bN) (.cst h)) (.sub bpN rN))) <|
  .ite .eq u (.lit 1) (.e (minT peN)) <|
  .ite .eq u (.lit 2) (.e (maxT (.add peN (.lit 1)))) <|
  .ite .eq u (.lit 3) (.e (.sar (.add (.sub (.cst (zk 0)) (aImT bN)) (.cst h)) (.sub bpN rN))) <|
  .ite .eq u (.lit 4) (.e (minT (.add peN (.lit 3)))) <|
  .e (maxT (.add peN (.lit 4)))

/-- The position of the value of field `f` (`vPos`). -/
def vPosN (f : NE) : NE :=
  .ite .eq f (.lit 0) (oq 12) <| .ite .eq f (.lit 1) (oq 8) <|
  .ite .eq f (.lit 2) (.add peN (.lit 2)) (.add peN (.lit 5))

/-- **The signs and magnitudes** (`sgE`, loop variable `0`). -/
def sgT : XT :=
  let u : NE := .lv 0
  let f : NE := .div u (.lit 2)
  .ite .eq (.mod u (.lit 2)) (.lit 0) (.e (geT (.sub (.cst (.sub (zk 0) (zk 1))) (.var (vPosN f))))) <|
  .e (.sub (.var (vPosN f)) (.mul (.cst (zk 2))
    (.mul (.var (.add osN (.mul (.lit 2) f))) (.var (vPosN f)))))

/-- **The parity** (`parE`). -/
def parT : XT :=
  .e (.add (.sumF khN (.mul (bitT (.var (oq 1)) (.lv 0)) (.var (.add pmN (.lv 0)))))
    (.sumF (.lit 4) (.add
      (.sumF (.add rN (.lit 1)) (.mul (bitT (.var (.add (.add osN (.mul (.lit 2) (.lv 0))) (.lit 1))) (.lv 1))
        (.var (.add (.add (.add pmN khN) (.mul (.lv 0) (.add rN (.lit 2)))) (.lv 1)))))
      (.mul (.var (.add osN (.mul (.lit 2) (.lv 0))))
        (.var (.add (.add (.add pmN khN) (.mul (.lv 0) (.add rN (.lit 2)))) (.add rN (.lit 1))))))))

/-- **The template of the coefficient block.** -/
def coefX : XP :=
  .app (.app (.app (.app (.ofFn (.add qN (.lit 13)) flT) (.ofFn (.mul (.lit 7) bN) lpT))
    (.ofFn (.lit 6) rdT)) (.ofFn (.lit 8) sgT)) (.one parT)

/-! ### The environment and the value -/

/-- **The environment fits the coefficient block** `CfB.Coef W q r β Kh wr wi pd pk pm o`. -/
structure CoefOK (W q r β Kh : ℕ) (wr wi : ℤ) (pd pk pm o : ℕ) (E : Env) : Prop where
  hw : E.en 0 = W - 1
  hq : E.en 1 = q
  hr : E.en 2 = r
  hβ : E.en 3 = β
  hKh : E.en 4 = Kh
  hb : E.en 5 = CfB.bP r β
  hpd : E.en 6 = pd
  hpk : E.en 7 = pk
  hpm : E.en 8 = pm
  ho : E.en 9 = o
  hwr : E.ez 0 = wr
  hwi : E.ez 1 = wi
  hpw : ∀ i, i ≤ q + 2 * r + CfB.bP r β → E.tz 0 i = 2 ^ i

section Eval

variable {W q r β Kh : ℕ} {wr wi : ℤ} {pd pk pm o : ℕ} {E : Env}
  (hE : CoefOK W q r β Kh wr wi pd pk pm o E)
include hE

theorem pw_4r : E.tz 0 (2 * r) = 4 ^ r := by
  rw [hE.hpw _ (by omega), pow_mul]; norm_num

theorem pw_r : E.tz 0 r = 2 ^ r := hE.hpw _ (by omega)

theorem pw_b : E.tz 0 (CfB.bP r β) = 2 ^ CfB.bP r β := hE.hpw _ (by omega)

theorem pw_h : E.tz 0 (CfB.bP r β - r - 1) = 2 ^ (CfB.bP r β - r - 1) := hE.hpw _ (by omega)

theorem flT_eval (u : ℕ) : flT.eval E [u] = CfB.flE W q r pd o u := by
  have hs : (XC.sumF (q + 1) fun k => mul (var (o + k)) (cst (E.tz 0 k))) =
      XC.sumF (q + 1) fun k => mul (var (o + k)) (cst (2 ^ k)) :=
    _root_.LinearQuerySynthesis.Refined.GenS.sumF_congr fun k hk => by rw [hE.hpw k (by omega)]
  simp only [flT, geT, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_lt, Cmp.sel_eq,
    List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append, hE.hw, hE.hq,
    hE.hr, hE.hpd, hE.ho, pw_4r hE, pw_r hE, Nat.cast_one, Nat.cast_ofNat, CfB.flE, geZ, hs]
  by_cases h1 : u < q + 1
  · rw [ite_eq_left h1, ite_eq_left h1, hE.hpw u (by omega)]
  · rw [ite_eq_right h1, ite_eq_right h1]

theorem lpT_eval (u : ℕ) : lpT.eval E [u] = CfB.lpE q r β wr wi pk o (u / 7) (u % 7) := by
  simp only [lpT, aReT, aImT, bitT, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_eq,
    List.getD_cons_zero, hE.hq, hE.hβ, hE.hb, hE.hpk, hE.ho, hE.hwr, hE.hwi,
    pw_b hE, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, CfB.lpE, CfB.aRe, CfB.aIm, bitE]

theorem rdT_eval (u : ℕ) : rdT.eval E [u] = CfB.rdE W q r β o u := by
  simp only [rdT, aReT, aImT, minT, maxT, geT, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_eq,
    List.getD_cons_zero, hE.hw, hE.hq, hE.hr, hE.hβ, hE.hb, hE.ho, pw_b hE,
    pw_r hE, pw_h hE, Nat.cast_zero, Nat.cast_one, zero_sub, CfB.rdE, CfB.aRe, CfB.aIm, CfB.minE,
    CfB.maxE, geZ]

theorem sgT_eval (u : ℕ) : sgT.eval E [u] = CfB.sgE W q β o u := by
  simp only [sgT, vPosN, geT, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_eq, List.getD_cons_zero,
    hE.hw, hE.hq, hE.hβ, hE.ho, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_sub, CfB.sgE, CfB.vPos, geZ]

theorem parT_eval : parT.eval E [] = CfB.parE q r β Kh pm o := by
  simp only [parT, bitT, XT.eval, RE.eval, NE.eval, ZE.eval, List.getD_cons_zero,
    List.getD_cons_succ, List.nil_append, List.cons_append, hE.hq, hE.hr, hE.hβ, hE.hKh, hE.hpm,
    hE.ho, Nat.cast_ofNat, CfB.parE, bitE]

/-- **The template emits the coefficient block.** -/
theorem coefX_eval : coefX.eval E [] = CfB.Coef W q r β Kh wr wi pd pk pm o := by
  simp only [coefX, XP.eval, NE.eval, List.nil_append, hE.hq, hE.hβ, parT_eval hE, CfB.Coef]
  rw [ofFn_eq_range (q + 13) (CfB.flE W q r pd o), ofFn_eq_range (7 * β)
      (fun u => CfB.lpE q r β wr wi pk o (u / 7) (u % 7)), ofFn_eq_range 6 (CfB.rdE W q r β o),
    ofFn_eq_range 8 (CfB.sgE W q β o)]
  simp only [flT_eval hE, lpT_eval hE, rdT_eval hE, sgT_eval hE]

end Eval

end CoefT

end Refined

end LinearQuerySynthesis

