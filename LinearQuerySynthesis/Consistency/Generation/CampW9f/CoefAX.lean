import LinearQuerySynthesis.Refined.GenTermS
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefBlkA
import LinearQuerySynthesis.Consistency.Generation.Camp.W1c.CoefT

set_option autoImplicit false

/-!
# The amplitude-coefficient block `CfA.CoefA` as a constant template

The template is written **word by word** (no `ite` over the word index): the `q + 1` comparison words as
one loop, then one entry per remaining word. So its template size scales linearly in `q + K_h + r` (this module proves value correctness
`coefAX_eval`, avoiding the quadratic `q` cost that an `ite`-chain loop over all `q + 13` flag
words would incur).

Big constants it emits (read from table `0`): `2^u` (`u ≤ q`, one per comparison word and one per term of
flag word `q + 2`), `4^r = 2^{2r}` (flag words `q + 5`, `q + 9`, phase words `3`, `8`), `2^r` (flag word
`q + 12`, phase word `7`). All are values of the D9 program itself.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace CfAT

open Gen RT XC SLC SLC.WExp CfT

/-! ### The template -/

/-- The integer literal `-1`. -/
def cM1 : RE := .cst (.sub (.ofN (.lit 0)) (.ofN (.lit 1)))

/-- `o + q + 13 + j` (word `j` of the phase part). -/
def opj (o q : NE) (j : ℕ) : NE := .add (.add o (.add q (.lit 13))) (.lit j)

/-- The flag words `u < q + 1` (loop variable at depth `k`). -/
def flLo (k : ℕ) (w1 pd : NE) : XT := .e (geZR w1 (.sub (.sub (.var pd) (cR 1)) (pwR (.lv k))))

/-- **The flag part** `CfB.flE` (words `q + 1, …, q + 12` one entry each). -/
def flX (k : ℕ) (w1 q r pd o : NE) : XP :=
  .app (.ofFn (.add q (.lit 1)) (flLo k w1 pd)) <|
  .app (.one (.e (.sumF (.add q (.lit 1)) (.var (.add o (.lv k)))))) <|
  .app (.one (.e (.add (cR 1) (.sumF (.add q (.lit 1)) (.mul (.var (.add o (.lv k))) (pwR (.lv k))))))) <|
  .app (.one (.e (geZR w1 (.sub (.var pd) (cR 1))))) <|
  .app (.one (.e (.sub (.add (.mul (cR 4) (.var pd)) (cR 1)) (.var (oq o q 3))))) <|
  .app (.one (.e (.mul (pwR (.mul (.lit 2) r)) (.var (oq o q 2))))) <|
  .app (.one (.div (oq o q 5) (oq o q 4))) <|
  .app (.one (.sqrt (oq o q 6))) <|
  .app (.one (.e (.mul (.var (oq o q 3)) (.var (oq o q 7))))) <|
  .app (.one (.e (.mul (pwR (.mul (.lit 2) r))
    (.mul (.var (oq o q 3)) (.sub (.mul (cR 4) (.var pd)) (.var (oq o q 2))))))) <|
  .app (.one (.div (oq o q 9) (oq o q 4))) <|
  .app (.one (.sqrt (oq o q 10))) <|
  .one (.e (.add (.mul (.var (oq o q 3)) (.var (oq o q 11))) (.mul (.sub (cR 1) (.var (oq o q 3))) (pwR r))))

/-- **The phase part** `CfA.phE` (thirteen entries). -/
def phX (w1 q r px py o : NE) : XP :=
  .app (.one (.e (.add (.mul (.var px) (.var px)) (.mul (.var py) (.var py))))) <|
  .app (.one (.e (geZR w1 (.sub (cR 0) (.var (opj o q 0)))))) <|
  .app (.one (.e (.add (.var (opj o q 0)) (.var (opj o q 1))))) <|
  .app (.one (.e (.mul (pwR (.mul (.lit 2) r)) (.mul (.var px) (.var px))))) <|
  .app (.one (.div (opj o q 3) (opj o q 2))) <|
  .app (.one (.sqrt (opj o q 4))) <|
  .app (.one (.e (.sub (cR 1) (.mul (cR 2) (geZR w1 (.sub cM1 (.var px))))))) <|
  .app (.one (.e (.add (.mul (.sub (cR 1) (.var (opj o q 1))) (.mul (.var (opj o q 6)) (.var (opj o q 5))))
    (.mul (.var (opj o q 1)) (pwR r))))) <|
  .app (.one (.e (.mul (pwR (.mul (.lit 2) r)) (.mul (.var py) (.var py))))) <|
  .app (.one (.div (opj o q 8) (opj o q 2))) <|
  .app (.one (.sqrt (opj o q 9))) <|
  .app (.one (.e (.sub (cR 1) (.mul (cR 2) (geZR w1 (.sub (.var py) (cR 1))))))) <|
  .one (.e (.mul (.sub (cR 1) (.var (opj o q 1))) (.mul (.var (opj o q 11)) (.var (opj o q 10)))))

/-- The even sign word: `geZ W (-1 - x_v)`. -/
def sgEv (w1 vp : NE) : XT := .e (geZR w1 (.sub cM1 (.var vp)))

/-- The odd sign word: `x_v - 2 s x_v`. -/
def sgOd (vp sp : NE) : XT := .e (.sub (.var vp) (.mul (cR 2) (.mul (.var sp) (.var vp))))

/-- **The signs and magnitudes** `CfA.sgE` (eight entries). -/
def sgX (w1 q o : NE) : XP :=
  .app (.one (sgEv w1 (oq o q 12))) <| .app (.one (sgOd (oq o q 12) (opj o q 13))) <|
  .app (.one (sgEv w1 (oq o q 8))) <| .app (.one (sgOd (oq o q 8) (opj o q 15))) <|
  .app (.one (sgEv w1 (opj o q 7))) <| .app (.one (sgOd (opj o q 7) (opj o q 17))) <|
  .app (.one (sgEv w1 (opj o q 12))) <| .one (sgOd (opj o q 12) (opj o q 19))

/-- The start `os` of the signs. -/
def osA (o q : NE) : NE := opj o q 13

/-- **The parity** `CfA.parE` (the sums bind depths `k` and `k + 1`). -/
def parAT (k : ℕ) (q r Kh pm o : NE) : XT :=
  .e (.add (.sumF Kh (.mul (bitR (.var (oq o q 1)) (.lv k)) (.var (.add pm (.lv k)))))
    (.sumF (.lit 4) (.add
      (.sumF (.add r (.lit 1))
        (.mul (bitR (.var (.add (.add (osA o q) (.mul (.lit 2) (.lv k))) (.lit 1))) (.lv (k + 1)))
          (.var (.add (.add (.add pm Kh) (.mul (.lv k) (.add r (.lit 2)))) (.lv (k + 1))))))
      (.mul (.var (.add (osA o q) (.mul (.lit 2) (.lv k))))
        (.var (.add (.add (.add pm Kh) (.mul (.lv k) (.add r (.lit 2)))) (.add r (.lit 1))))))))

/-- **The template of the amplitude-coefficient block** (loop variables from depth `k`). -/
def coefAX (k : ℕ) (w1 q r Kh pd px py pm o : NE) : XP :=
  .app (flX k w1 q r pd o) (.app (phX w1 q r px py o) (.app (sgX w1 q o) (.one (parAT k q r Kh pm o))))

/-! ### The value -/

section Eval

variable {E : Env} {w1 qn rn Khn pd px py pm o : NE} {W q r Kh PD PX PY PM O : ℕ}

theorem range13 (f : ℕ → XE) : (List.range 13).map f =
    [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12] := by
  simp [List.range_succ]

theorem range8 (f : ℕ → XE) : (List.range 8).map f = [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] := by
  simp [List.range_succ]

theorem range12 (f : ℕ → XE) : (List.range 12).map f =
    [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11] := by
  simp [List.range_succ]

/-- The flag words, split at `q + 1`. -/
theorem flE_split (W q r PD O : ℕ) :
    List.ofFn (fun u : Fin (CfA.nF q) => CfB.flE W q r PD O u) =
      (List.range (q + 1)).map (CfB.flE W q r PD O) ++
        (List.range 12).map (fun j => CfB.flE W q r PD O (q + 1 + j)) := by
  rw [ofFn_eq_range]
  show (List.range (q + 1 + 12)).map _ = _
  rw [List.range_add, List.map_append, List.map_map]
  rfl

theorem opj_eval (hq : ∀ c, qn.eval E c = q) (ho : ∀ c, o.eval E c = O) (j : ℕ) (c : List ℕ) :
    (opj o qn j).eval E c = O + (q + 13) + j := by
  simp only [opj, NE.eval, hq, ho]

theorem oq_eval (hq : ∀ c, qn.eval E c = q) (ho : ∀ c, o.eval E c = O) (j : ℕ) (c : List ℕ) :
    (oq o qn j).eval E c = O + q + j := by
  simp only [oq, NE.eval, hq, ho]

theorem cM1_eval (c : List ℕ) : cM1.eval E c = cst (-1) := by
  simp only [cM1, RE.eval, ZE.eval, NE.eval, Nat.cast_zero, Nat.cast_one, zero_sub]

theorem flX_eval {ctx : List ℕ} (hw1 : ∀ c, w1.eval E c = W - 1) (hq : ∀ c, qn.eval E c = q)
    (hr : ∀ c, rn.eval E c = r) (hpd : ∀ c, pd.eval E c = PD) (ho : ∀ c, o.eval E c = O)
    (hpw : ∀ j ≤ q + 2 * r, E.tz 0 j = 2 ^ j) :
    (flX ctx.length w1 qn rn pd o).eval E ctx =
      List.ofFn (fun u : Fin (CfA.nF q) => CfB.flE W q r PD O u) := by
  have h4 : (2 : ℤ) ^ (2 * r) = 4 ^ r := by rw [pow_mul]; norm_num
  have p2r : E.tz 0 (2 * r) = 4 ^ r := by rw [hpw _ (by omega), h4]
  have pr : E.tz 0 r = 2 ^ r := hpw _ (by omega)
  have hs : (XC.sumF (q + 1) fun k => (var (O + k)).mul (cst (E.tz 0 k))) =
      XC.sumF (q + 1) fun k => (var (O + k)).mul (cst (2 ^ k)) :=
    _root_.LinearQuerySynthesis.Refined.GenS.sumF_congr fun k hk => by rw [hpw k (by omega)]
  rw [flE_split, range12]
  simp only [flX, flLo, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, geZR_eval hw1, oq_eval hq ho, cR,
    pwR, getD_last, hq, hr, hpd, ho, p2r, pr, Nat.cast_one, Nat.cast_ofNat, hs, List.cons_append]
  congr 1
  · refine List.map_congr_left fun u hu => ?_
    have hu' : u < q + 1 := List.mem_range.mp hu
    rw [hpw u (by omega)]
    simp only [CfB.flE, hu', ↓reduceIte]
  · simp only [CfB.flE, show ¬ q + 1 + 0 < q + 1 by omega, show ¬ q + 1 + 1 < q + 1 by omega,
      show ¬ q + 1 + 2 < q + 1 by omega, show ¬ q + 1 + 3 < q + 1 by omega,
      show ¬ q + 1 + 4 < q + 1 by omega, show ¬ q + 1 + 5 < q + 1 by omega,
      show ¬ q + 1 + 6 < q + 1 by omega, show ¬ q + 1 + 7 < q + 1 by omega,
      show ¬ q + 1 + 8 < q + 1 by omega, show ¬ q + 1 + 9 < q + 1 by omega,
      show ¬ q + 1 + 10 < q + 1 by omega, show ¬ q + 1 + 11 < q + 1 by omega, ite_false,
      show q + 1 + 0 = q + 1 by omega, show q + 1 + 1 = q + 2 by omega, show q + 1 + 2 = q + 3 by omega,
      show q + 1 + 3 = q + 4 by omega, show q + 1 + 4 = q + 5 by omega, show q + 1 + 5 = q + 6 by omega,
      show q + 1 + 6 = q + 7 by omega, show q + 1 + 7 = q + 8 by omega, show q + 1 + 8 = q + 9 by omega,
      show q + 1 + 9 = q + 10 by omega, show q + 1 + 10 = q + 11 by omega,
      show q + 1 + 11 = q + 12 by omega, Nat.add_right_cancel_iff, OfNat.ofNat_ne_one,
      Nat.succ_ne_self, ite_true, Nat.add_left_cancel_iff]
    norm_num

theorem phX_eval (hw1 : ∀ c, w1.eval E c = W - 1) (hq : ∀ c, qn.eval E c = q)
    (hr : ∀ c, rn.eval E c = r) (hpx : ∀ c, px.eval E c = PX) (hpy : ∀ c, py.eval E c = PY)
    (ho : ∀ c, o.eval E c = O) (hpw : ∀ j ≤ q + 2 * r, E.tz 0 j = 2 ^ j) (ctx : List ℕ) :
    (phX w1 qn rn px py o).eval E ctx = List.ofFn (fun u : Fin 13 => CfA.phE W q r PX PY O u) := by
  have h4 : (2 : ℤ) ^ (2 * r) = 4 ^ r := by rw [pow_mul]; norm_num
  have p2r : E.tz 0 (2 * r) = 4 ^ r := by rw [hpw _ (by omega), h4]
  have pr : E.tz 0 r = 2 ^ r := hpw _ (by omega)
  rw [ofFn_eq_range, range13]
  simp only [phX, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, geZR_eval hw1, opj_eval hq ho, cM1_eval,
    cR, pwR, hr, hpx, hpy, p2r, pr, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, List.cons_append, CfA.phE]
  norm_num

theorem sgX_eval (hw1 : ∀ c, w1.eval E c = W - 1) (hq : ∀ c, qn.eval E c = q)
    (ho : ∀ c, o.eval E c = O) (ctx : List ℕ) :
    (sgX w1 qn o).eval E ctx = List.ofFn (fun u : Fin 8 => CfA.sgE W q O u) := by
  rw [ofFn_eq_range, range8]
  simp only [sgX, sgEv, sgOd, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, geZR_eval hw1,
    opj_eval hq ho, oq_eval hq ho, cM1_eval, cR, Nat.cast_ofNat, List.cons_append, CfA.sgE, CfA.vPos]
  norm_num

theorem parAT_eval {ctx : List ℕ} (hq : ∀ c, qn.eval E c = q) (hr : ∀ c, rn.eval E c = r)
    (hKh : ∀ c, Khn.eval E c = Kh) (hpm : ∀ c, pm.eval E c = PM) (ho : ∀ c, o.eval E c = O) :
    (parAT ctx.length qn rn Khn pm o).eval E ctx = CfA.parE q r Kh PM O := by
  simp only [parAT, osA, opj, oq, XT.eval, RE.eval, NE.eval, bitR_eval, getD_last, getD_last2,
    getD_mid2, hq, hr, hKh, hpm, ho]
  unfold CfA.parE
  simp only [CfA.os, CfA.oP, CfA.nF]

/-- **The template of the amplitude-coefficient block interprets to the block.** -/
theorem coefAX_eval {ctx : List ℕ} {k : ℕ} (hk : ctx.length = k)
    (hw1 : ∀ c, w1.eval E c = W - 1) (hq : ∀ c, qn.eval E c = q) (hr : ∀ c, rn.eval E c = r)
    (hKh : ∀ c, Khn.eval E c = Kh) (hpd : ∀ c, pd.eval E c = PD) (hpx : ∀ c, px.eval E c = PX)
    (hpy : ∀ c, py.eval E c = PY) (hpm : ∀ c, pm.eval E c = PM) (ho : ∀ c, o.eval E c = O)
    (hpw : ∀ j ≤ q + 2 * r, E.tz 0 j = 2 ^ j) :
    (coefAX k w1 qn rn Khn pd px py pm o).eval E ctx = CfA.CoefA W q r Kh PD PX PY PM O := by
  subst hk
  simp only [coefAX, XP.eval, flX_eval hw1 hq hr hpd ho hpw, phX_eval hw1 hq hr hpx hpy ho hpw,
    sgX_eval hw1 hq ho, parAT_eval hq hr hKh hpm ho, CfA.CoefA, List.append_assoc]

end Eval

end CfAT

end Refined

end LinearQuerySynthesis

