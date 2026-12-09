import LinearQuerySynthesis.Refined.GenTermS
import LinearQuerySynthesis.Refined.GenTmpl
import LinearQuerySynthesis.Refined.CoefBlk

set_option autoImplicit false

/-!
`CfT.coefX`: a refined program template (`RT.XP`) whose interpretation is the coefficient block
`CfB.Coef W q r β Kh wr wi pd pk pm o` of `Refined/CoefBlk.lean` (the flag words, the rounds of the
phase powering, the rounding and clamping, the signs and magnitudes, the parity). Its arguments are
natural-number and integer expressions (`NE`, `ZE`) of the environment: `W - 1`, `q`, `r`, `β`,
`K_h`, the working precision `b = CfB.bP r β`, the four positions and the two integer coordinates of
the root; the powers of two are read from integer table `0`. The block is used by the column, row
and terminal stages of the wire oracle (`ClW.ColW`, `RowW`, `TermW`).

* **`CfT.coefX_eval`**: `(coefX k …).eval E ctx = CfB.Coef W q r β Kh wr wi pd pk pm o` when the
  argument expressions evaluate to these numbers, `ctx` has length `k`, and table `0` holds `2^j` for
  `j ≤ q + 2r + b`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace CfT

open Gen RT XC SLC SLC.WExp

/-! ### Small expression templates -/

/-- The integer literal `k`. -/
def cR (k : ℕ) : RE := .cst (.ofN (.lit k))

/-- `2^x`, read from integer table `0`. -/
def pwR (x : NE) : RE := .cst (.tab 0 x)

/-- `geZ W e`, with `w1 = W - 1`. -/
def geZR (w1 : NE) (e : RE) : RE := .add (cR 1) (.sar e w1)

/-- `bitE x b`. -/
def bitR (x : RE) (b : NE) : RE := .sub (.sar x b) (.mul (cR 2) (.sar x (.add b (.lit 1))))

/-- `o + q + k`. -/
def oq (o q : NE) (k : ℕ) : NE := .add (.add o q) (.lit k)

/-- `CfB.oL q o = o + (q + 13)`. -/
def oLN (o q : NE) : NE := .add o (.add q (.lit 13))

/-- `CfB.pe q β o`. -/
def peN (o q β : NE) : NE := .add (oLN o q) (.mul (.lit 7) β)

/-- `CfB.os q β o`. -/
def osN (o q β : NE) : NE := .add (peN o q β) (.lit 6)

/-- `CfB.aRe q r β o t`. -/
def aReR (o q bP t : NE) : RE :=
  .ite .eq t (.lit 0) (pwR bP) (.var (.sub (.add (oLN o q) (.mul (.lit 7) t)) (.lit 2)))

/-- `CfB.aIm q o t`. -/
def aImR (o q t : NE) : RE :=
  .ite .eq t (.lit 0) (cR 0) (.var (.sub (.add (oLN o q) (.mul (.lit 7) t)) (.lit 1)))

/-- `CfB.minE W px N`. -/
def minR (w1 px : NE) (N : ZE) : RE :=
  .sub (.var px) (.mul (geZR w1 (.sub (.var px) (.cst N))) (.sub (.var px) (.cst N)))

/-- `CfB.maxE W px N`, given `-N`. -/
def maxR (w1 px : NE) (mN : ZE) : RE :=
  .add (.var px) (.mul (geZR w1 (.sub (.cst mN) (.var px))) (.sub (.cst mN) (.var px)))

/-- `CfB.vPos q β o f`. -/
def vPosN (o q β f : NE) : NE :=
  .ite .eq f (.lit 0) (oq o q 12) (.ite .eq f (.lit 1) (oq o q 8)
    (.ite .eq f (.lit 2) (.add (peN o q β) (.lit 2)) (.add (peN o q β) (.lit 5))))

/-! ### The entry templates of the block (loop variable at depth `k`) -/

/-- **The flag words** `CfB.flE`. -/
def flT (k : ℕ) (w1 q r pd o : NE) : XT :=
  .ite .lt (.lv k) (.add q (.lit 1))
    (.e (geZR w1 (.sub (.sub (.var pd) (cR 1)) (pwR (.lv k))))) <|
  .ite .eq (.lv k) (.add q (.lit 1))
    (.e (.sumF (.add q (.lit 1)) (.var (.add o (.lv (k + 1)))))) <|
  .ite .eq (.lv k) (.add q (.lit 2))
    (.e (.add (cR 1) (.sumF (.add q (.lit 1))
      (.mul (.var (.add o (.lv (k + 1)))) (pwR (.lv (k + 1))))))) <|
  .ite .eq (.lv k) (.add q (.lit 3)) (.e (geZR w1 (.sub (.var pd) (cR 1)))) <|
  .ite .eq (.lv k) (.add q (.lit 4))
    (.e (.sub (.add (.mul (cR 4) (.var pd)) (cR 1)) (.var (oq o q 3)))) <|
  .ite .eq (.lv k) (.add q (.lit 5)) (.e (.mul (pwR (.mul (.lit 2) r)) (.var (oq o q 2)))) <|
  .ite .eq (.lv k) (.add q (.lit 6)) (.div (oq o q 5) (oq o q 4)) <|
  .ite .eq (.lv k) (.add q (.lit 7)) (.sqrt (oq o q 6)) <|
  .ite .eq (.lv k) (.add q (.lit 8)) (.e (.mul (.var (oq o q 3)) (.var (oq o q 7)))) <|
  .ite .eq (.lv k) (.add q (.lit 9))
    (.e (.mul (pwR (.mul (.lit 2) r))
      (.mul (.var (oq o q 3)) (.sub (.mul (cR 4) (.var pd)) (.var (oq o q 2)))))) <|
  .ite .eq (.lv k) (.add q (.lit 10)) (.div (oq o q 9) (oq o q 4)) <|
  .ite .eq (.lv k) (.add q (.lit 11)) (.sqrt (oq o q 10)) <|
  .e (.add (.mul (.var (oq o q 3)) (.var (oq o q 11))) (.mul (.sub (cR 1) (.var (oq o q 3))) (pwR r)))

/-- The base `oL + 7 t` of round `t = u / 7`. -/
def lbN (k : ℕ) (o q : NE) : NE := .add (oLN o q) (.mul (.lit 7) (.div (.lv k) (.lit 7)))

/-- **The rounds of the powering** `CfB.lpE` (entry `u`: round `u / 7`, word `u % 7`). -/
def lpT (k : ℕ) (q β bP pk o : NE) (wr wi : ZE) : XT :=
  .ite .eq (.mod (.lv k) (.lit 7)) (.lit 0)
    (.e (bitR (.var pk) (.sub (.sub β (.lit 1)) (.div (.lv k) (.lit 7))))) <|
  .ite .eq (.mod (.lv k) (.lit 7)) (.lit 1)
    (.e (.sub (.mul (aReR o q bP (.div (.lv k) (.lit 7))) (aReR o q bP (.div (.lv k) (.lit 7))))
      (.mul (aImR o q (.div (.lv k) (.lit 7))) (aImR o q (.div (.lv k) (.lit 7)))))) <|
  .ite .eq (.mod (.lv k) (.lit 7)) (.lit 2)
    (.e (.mul (cR 2) (.mul (aReR o q bP (.div (.lv k) (.lit 7))) (aImR o q (.div (.lv k) (.lit 7)))))) <|
  .ite .eq (.mod (.lv k) (.lit 7)) (.lit 3)
    (.e (.add (.mul (.var (lbN k o q)) (.cst wr)) (.mul (.sub (cR 1) (.var (lbN k o q))) (pwR bP)))) <|
  .ite .eq (.mod (.lv k) (.lit 7)) (.lit 4) (.e (.mul (.var (lbN k o q)) (.cst wi))) <|
  .ite .eq (.mod (.lv k) (.lit 7)) (.lit 5)
    (.e (.sar (.sub (.mul (.var (.add (lbN k o q) (.lit 1))) (.var (.add (lbN k o q) (.lit 3))))
      (.mul (.var (.add (lbN k o q) (.lit 2))) (.var (.add (lbN k o q) (.lit 4))))) (.mul (.lit 2) bP))) <|
  .e (.sar (.add (.mul (.var (.add (lbN k o q) (.lit 1))) (.var (.add (lbN k o q) (.lit 4))))
      (.mul (.var (.add (lbN k o q) (.lit 2))) (.var (.add (lbN k o q) (.lit 3))))) (.mul (.lit 2) bP))

/-- **The rounding and the clamping** `CfB.rdE`. -/
def rdT (k : ℕ) (w1 q r β bP o : NE) : XT :=
  .ite .eq (.lv k) (.lit 0)
    (.e (.sar (.add (aReR o q bP β) (pwR (.sub (.sub bP r) (.lit 1)))) (.sub bP r))) <|
  .ite .eq (.lv k) (.lit 1) (.e (minR w1 (peN o q β) (.tab 0 r))) <|
  .ite .eq (.lv k) (.lit 2) (.e (maxR w1 (.add (peN o q β) (.lit 1)) (.sub (.ofN (.lit 0)) (.tab 0 r)))) <|
  .ite .eq (.lv k) (.lit 3)
    (.e (.sar (.add (.sub (cR 0) (aImR o q β)) (pwR (.sub (.sub bP r) (.lit 1)))) (.sub bP r))) <|
  .ite .eq (.lv k) (.lit 4) (.e (minR w1 (.add (peN o q β) (.lit 3)) (.tab 0 r))) <|
  .e (maxR w1 (.add (peN o q β) (.lit 4)) (.sub (.ofN (.lit 0)) (.tab 0 r)))

/-- **The signs and magnitudes** `CfB.sgE`. -/
def sgT (k : ℕ) (w1 q β o : NE) : XT :=
  .ite .eq (.mod (.lv k) (.lit 2)) (.lit 0)
    (.e (geZR w1 (.sub (.cst (.sub (.ofN (.lit 0)) (.ofN (.lit 1))))
      (.var (vPosN o q β (.div (.lv k) (.lit 2)))))))
    (.e (.sub (.var (vPosN o q β (.div (.lv k) (.lit 2))))
      (.mul (cR 2) (.mul (.var (.add (osN o q β) (.mul (.lit 2) (.div (.lv k) (.lit 2)))))
        (.var (vPosN o q β (.div (.lv k) (.lit 2))))))))

/-- **The parity** `CfB.parE` (the sums bind depths `k` and `k + 1`). -/
def parT (k : ℕ) (q r β Kh pm o : NE) : XT :=
  .e (.add (.sumF Kh (.mul (bitR (.var (oq o q 1)) (.lv k)) (.var (.add pm (.lv k)))))
    (.sumF (.lit 4) (.add
      (.sumF (.add r (.lit 1))
        (.mul (bitR (.var (.add (.add (osN o q β) (.mul (.lit 2) (.lv k))) (.lit 1))) (.lv (k + 1)))
          (.var (.add (.add (.add pm Kh) (.mul (.lv k) (.add r (.lit 2)))) (.lv (k + 1))))))
      (.mul (.var (.add (osN o q β) (.mul (.lit 2) (.lv k))))
        (.var (.add (.add (.add pm Kh) (.mul (.lv k) (.add r (.lit 2)))) (.add r (.lit 1))))))))

/-- **The template of the coefficient block** (loop variables from depth `k`). -/
def coefX (k : ℕ) (w1 q r β Kh bP pd pk pm o : NE) (wr wi : ZE) : XP :=
  .app (.app (.app (.app (.ofFn (.add q (.lit 13)) (flT k w1 q r pd o))
    (.ofFn (.mul (.lit 7) β) (lpT k q β bP pk o wr wi)))
    (.ofFn (.lit 6) (rdT k w1 q r β bP o)))
    (.ofFn (.lit 8) (sgT k w1 q β o)))
    (.one (parT k q r β Kh pm o))

/-! ### The interpretation -/

theorem getD_last (ctx : List ℕ) (u : ℕ) : (ctx ++ [u]).getD ctx.length 0 = u  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Gen.SelT.getD_snoc_self, *]

theorem getD_last2 (ctx : List ℕ) (u v : ℕ) : (ctx ++ [u] ++ [v]).getD (ctx.length + 1) 0 = v := by
  rw [getD_snoc]; simp

theorem getD_mid2 (ctx : List ℕ) (u v : ℕ) : (ctx ++ [u] ++ [v]).getD ctx.length 0 = u := by
  rw [getD_snoc, ite_eq_left (by simp), getD_last]


section Eval

variable {E : Env} {w1 qn rn βn Khn bPn pd pk pm o : NE} {wrz wiz : ZE}
  {W q r β Kh PD PK PM O : ℕ} {wr wi : ℤ}

theorem aReR_eval (hq : ∀ c, qn.eval E c = q) (ho : ∀ c, o.eval E c = O)
    (hbP : ∀ c, bPn.eval E c = CfB.bP r β) (hp : E.tz 0 (CfB.bP r β) = 2 ^ CfB.bP r β)
    (t : NE) (c : List ℕ) :
    (aReR o qn bPn t).eval E c = CfB.aRe q r β O (t.eval E c) := by
  simp only [aReR, pwR, oLN, RE.eval, NE.eval, ZE.eval, Cmp.sel_eq, hq, ho, hbP, hp, CfB.aRe, CfB.oL,
    CfB.nF]

theorem aImR_eval (hq : ∀ c, qn.eval E c = q) (ho : ∀ c, o.eval E c = O) (t : NE) (c : List ℕ) :
    (aImR o qn t).eval E c = CfB.aIm q O (t.eval E c) := by
  simp only [aImR, cR, oLN, RE.eval, NE.eval, ZE.eval, Cmp.sel_eq, hq, ho, CfB.aIm, CfB.oL, CfB.nF,
    Nat.cast_zero]

theorem geZR_eval (hw1 : ∀ c, w1.eval E c = W - 1) (e : RE) (c : List ℕ) :
    (geZR w1 e).eval E c = geZ W (e.eval E c) := by
  simp only [geZR, cR, RE.eval, NE.eval, ZE.eval, hw1, geZ, Nat.cast_one]

theorem bitR_eval (x : RE) (b : NE) (c : List ℕ) :
    (bitR x b).eval E c = XC.bitE (x.eval E c) (b.eval E c) := by
  simp only [bitR, cR, RE.eval, NE.eval, ZE.eval, XC.bitE, Nat.cast_ofNat]

theorem minR_eval (hw1 : ∀ c, w1.eval E c = W - 1) (px : NE) (N : ZE) (c : List ℕ) :
    (minR w1 px N).eval E c = CfB.minE W (px.eval E c) (N.eval E c) := by
  simp only [minR, RE.eval, geZR_eval hw1, CfB.minE]

theorem maxR_eval (hw1 : ∀ c, w1.eval E c = W - 1) {mN : ZE} {N : ℤ} (hN : ∀ c, mN.eval E c = -N)
    (px : NE) (c : List ℕ) :
    (maxR w1 px mN).eval E c = CfB.maxE W (px.eval E c) N := by
  simp only [maxR, RE.eval, geZR_eval hw1, CfB.maxE, hN]

theorem vPosN_eval (hq : ∀ c, qn.eval E c = q) (hβ : ∀ c, βn.eval E c = β)
    (ho : ∀ c, o.eval E c = O) (f : NE) (c : List ℕ) :
    (vPosN o qn βn f).eval E c = CfB.vPos q β O (f.eval E c) := by
  simp only [vPosN, oq, peN, oLN, NE.eval, Cmp.sel_eq, hq, hβ, ho, CfB.vPos, CfB.pe, CfB.oL, CfB.nF]

theorem flT_eval {ctx : List ℕ} (hw1 : ∀ c, w1.eval E c = W - 1) (hq : ∀ c, qn.eval E c = q)
    (hr : ∀ c, rn.eval E c = r) (hpd : ∀ c, pd.eval E c = PD) (ho : ∀ c, o.eval E c = O)
    (hpw : ∀ j ≤ q + 2 * r, E.tz 0 j = 2 ^ j) (u : ℕ) :
    (flT ctx.length w1 qn rn pd o).eval E (ctx ++ [u]) = CfB.flE W q r PD O u := by
  have h4 : (2 : ℤ) ^ (2 * r) = 4 ^ r := by rw [pow_mul]; norm_num
  have p2r : E.tz 0 (2 * r) = 4 ^ r := by rw [hpw _ (by omega), h4]
  have pr : E.tz 0 r = 2 ^ r := hpw _ (by omega)
  simp only [flT, oq, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_lt, Cmp.sel_eq, geZR_eval hw1,
    cR, pwR, getD_last, getD_last2, hq, hr, hpd, ho, p2r, pr, Nat.cast_one, Nat.cast_ofNat]
  have hs : (XC.sumF (q + 1) fun k => (var (O + k)).mul (cst (E.tz 0 k))) =
      XC.sumF (q + 1) fun k => (var (O + k)).mul (cst (2 ^ k)) :=
    _root_.LinearQuerySynthesis.Refined.GenS.sumF_congr fun k hk => by rw [hpw k (by omega)]
  unfold CfB.flE
  by_cases h1 : u < q + 1
  · rw [ite_eq_left h1, ite_eq_left h1, hpw u (by omega)]
  · rw [ite_eq_right h1, ite_eq_right h1, hs]

theorem lpT_eval {ctx : List ℕ} (hq : ∀ c, qn.eval E c = q) (hβ : ∀ c, βn.eval E c = β)
    (hbP : ∀ c, bPn.eval E c = CfB.bP r β) (hpk : ∀ c, pk.eval E c = PK)
    (ho : ∀ c, o.eval E c = O) (hwr : ∀ c, wrz.eval E c = wr) (hwi : ∀ c, wiz.eval E c = wi)
    (hp : E.tz 0 (CfB.bP r β) = 2 ^ CfB.bP r β) (u : ℕ) :
    (lpT ctx.length qn βn bPn pk o wrz wiz).eval E (ctx ++ [u]) =
      CfB.lpE q r β wr wi PK O (u / 7) (u % 7) := by
  simp only [lpT, lbN, oLN, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_eq, bitR_eval,
    aReR_eval hq ho hbP hp, aImR_eval hq ho, cR, pwR, getD_last, hq, hβ, hbP, hpk, ho, hwr, hwi, hp,
    Nat.cast_one, Nat.cast_ofNat]
  unfold CfB.lpE
  simp only [CfB.oL, CfB.nF]

theorem rdT_eval {ctx : List ℕ} (hw1 : ∀ c, w1.eval E c = W - 1) (hq : ∀ c, qn.eval E c = q)
    (hr : ∀ c, rn.eval E c = r) (hβ : ∀ c, βn.eval E c = β) (hbP : ∀ c, bPn.eval E c = CfB.bP r β)
    (ho : ∀ c, o.eval E c = O) (hpw : ∀ j ≤ CfB.bP r β, E.tz 0 j = 2 ^ j) (u : ℕ) :
    (rdT ctx.length w1 qn rn βn bPn o).eval E (ctx ++ [u]) = CfB.rdE W q r β O u := by
  have hp : E.tz 0 (CfB.bP r β) = 2 ^ CfB.bP r β := hpw _ le_rfl
  have hbr : r ≤ CfB.bP r β := by unfold CfB.bP CoefR.phPrec; omega
  have pr : E.tz 0 r = 2 ^ r := hpw _ hbr
  have pr1 : E.tz 0 (CfB.bP r β - r - 1) = 2 ^ (CfB.bP r β - r - 1) := hpw _ (by omega)
  have hmN : ∀ c, (ZE.sub (.ofN (.lit 0)) (.tab 0 rn)).eval E c = -((2 : ℤ) ^ r) := fun c => by
    simp only [ZE.eval, NE.eval, hr, pr, Nat.cast_zero, zero_sub]
  simp only [rdT, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_eq, aReR_eval hq ho hbP hp,
    aImR_eval hq ho, minR_eval hw1, maxR_eval hw1 hmN, cR, pwR, peN, oLN,
    getD_last, hq, hr, hβ, hbP, ho, pr, pr1, Nat.cast_zero]
  unfold CfB.rdE
  simp only [CfB.pe, CfB.oL, CfB.nF]

theorem sgT_eval {ctx : List ℕ} (hw1 : ∀ c, w1.eval E c = W - 1) (hq : ∀ c, qn.eval E c = q)
    (hβ : ∀ c, βn.eval E c = β) (ho : ∀ c, o.eval E c = O) (u : ℕ) :
    (sgT ctx.length w1 qn βn o).eval E (ctx ++ [u]) = CfB.sgE W q β O u := by
  simp only [sgT, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_eq, geZR_eval hw1,
    vPosN_eval hq hβ ho, cR, osN, peN, oLN, getD_last, hq, hβ, ho, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_sub]
  unfold CfB.sgE
  simp only [CfB.os, CfB.pe, CfB.oL, CfB.nF]

theorem parT_eval {ctx : List ℕ} (hq : ∀ c, qn.eval E c = q) (hr : ∀ c, rn.eval E c = r)
    (hβ : ∀ c, βn.eval E c = β) (hKh : ∀ c, Khn.eval E c = Kh) (hpm : ∀ c, pm.eval E c = PM)
    (ho : ∀ c, o.eval E c = O) :
    (parT ctx.length qn rn βn Khn pm o).eval E ctx = CfB.parE q r β Kh PM O := by
  simp only [parT, oq, osN, peN, oLN, XT.eval, RE.eval, NE.eval, bitR_eval, getD_last, getD_last2,
    getD_mid2, hq, hr, hβ, hKh, hpm, ho]
  unfold CfB.parE
  simp only [CfB.os, CfB.pe, CfB.oL, CfB.nF]

/-- **The template of the coefficient block interprets to the block.** -/
theorem coefX_eval {ctx : List ℕ} {k : ℕ} (hk : ctx.length = k)
    (hw1 : ∀ c, w1.eval E c = W - 1) (hq : ∀ c, qn.eval E c = q) (hr : ∀ c, rn.eval E c = r)
    (hβ : ∀ c, βn.eval E c = β) (hKh : ∀ c, Khn.eval E c = Kh)
    (hbP : ∀ c, bPn.eval E c = CfB.bP r β) (hpd : ∀ c, pd.eval E c = PD)
    (hpk : ∀ c, pk.eval E c = PK) (hpm : ∀ c, pm.eval E c = PM) (ho : ∀ c, o.eval E c = O)
    (hwr : ∀ c, wrz.eval E c = wr) (hwi : ∀ c, wiz.eval E c = wi)
    (hpw : ∀ j ≤ q + 2 * r + CfB.bP r β, E.tz 0 j = 2 ^ j) :
    (coefX k w1 qn rn βn Khn bPn pd pk pm o wrz wiz).eval E ctx =
      CfB.Coef W q r β Kh wr wi PD PK PM O := by
  subst hk
  have hp : E.tz 0 (CfB.bP r β) = 2 ^ CfB.bP r β := hpw _ (by omega)
  have e1 : List.ofFn (fun u : Fin (CfB.nF q) => CfB.flE W q r PD O u) =
      (List.range (CfB.nF q)).map (CfB.flE W q r PD O) := ofFn_eq_range _ _
  have e2 : List.ofFn (fun u : Fin (7 * β) => CfB.lpE q r β wr wi PK O (u / 7) (u % 7)) =
      (List.range (7 * β)).map (fun u => CfB.lpE q r β wr wi PK O (u / 7) (u % 7)) :=
    ofFn_eq_range (7 * β) (fun u => CfB.lpE q r β wr wi PK O (u / 7) (u % 7))
  have e3 : List.ofFn (fun u : Fin 6 => CfB.rdE W q r β O u) =
      (List.range 6).map (CfB.rdE W q r β O) := ofFn_eq_range _ _
  have e4 : List.ofFn (fun u : Fin 8 => CfB.sgE W q β O u) =
      (List.range 8).map (CfB.sgE W q β O) := ofFn_eq_range _ _
  simp only [coefX, XP.eval, NE.eval, hq, hβ,
    flT_eval hw1 hq hr hpd ho (fun j hj => hpw j (by omega)),
    lpT_eval hq hβ hbP hpk ho hwr hwi hp,
    rdT_eval hw1 hq hr hβ hbP ho (fun j hj => hpw j (by omega)),
    sgT_eval hw1 hq hβ ho, parT_eval hq hr hβ hKh hpm ho]
  rw [CfB.Coef, e1, e2, e3, e4]

end Eval

end CfT

end Refined

end LinearQuerySynthesis

