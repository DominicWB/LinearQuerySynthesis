import LinearQuerySynthesis.Consistency.Generation.Camp.W1c.Lift
import LinearQuerySynthesis.Consistency.Generation.Camp.W1c.CoefT
import LinearQuerySynthesis.Refined.WireColP
import LinearQuerySynthesis.Gen.ColT
import LinearQuerySynthesis.Gen.Asm
import LinearQuerySynthesis.Refined.GenTermS

set_option autoImplicit false

/-!
`WCT.progCT: RT.XP` is a constant refined program template (it does not depend on `n`, `p`, `r`)
whose interpretation in the environment `WCT.envC n p r` is the program `WireC.progC n p r` of the
column stage (`Refined/WireColP.lean`):

* the label number and the register number (`preNT`, `preQT`);
* a loop over the levels `i < J` (`lvlCT`): the column bit and the padded index, the column-word
  prefix `ClC.CPar.Col` (the template `ColT.colT` of `Gen/ColT.lean`, converted by `TL.toXP` and
  lifted by `TL.Inj.liftP`), the two phase residues, two binary coefficient blocks (the template
  `CfT.coefX`), the two parities and the selection word;
* the output word (`finET`).

The environment `envC n p r` holds the eight numbers `prmG` of the stage, the shared tables `tabC`
(powers of two below `BW`, the roots of the angle searches), and per level `i < J` the 73 numbers
`prmCB` and 10 integers of the column-word prefix and the 31 numbers `prmX`, 2 integers `zprmX` of
the rest of the level, stored in the natural and integer tables `4 j + 1` and `4 j + 3` at index `i`.

* **`WCT.progCT_eval`**: `progCT.eval (envC n p r) [] = WireC.progC n p r` (no hypotheses).
* **`WCT.progCT_val`**: the counted interpretation at shift `0` has the same value.
* `WCT.envC_tabOK`: the natural tables are below their bounds.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WCT

open Gen RT XC SLC SLC.WExp CfT TL

/-! ### The templates (constants) -/

/-- `eqE W x y`, with `W - 1` the level parameter `0`. -/
def eqR (x y : RE) : RE := .add (cR 1) (.sar (.mul (.sub x y) (.sub y x)) (.prm 0))

/-- The column bit `vxE`. -/
def vxR : RE := geZR (.prm 0) (.sub (.cst (.ofN (.prm 1))) (.var (.prm 2)))

/-- The padded index `rhoE`. -/
def rhoR : RE := .mul (.var (.prm 3)) (.var (.prm 2))

/-- The two phase residues `ClW.kE`. -/
def k0R : RE := .mul (.var (.prm 4)) (.var (.prm 5))
def k1R : RE := .mul (.var (.prm 6)) (.var (.prm 7))

/-- `TmC.TPar.bitDot pv p K` at an empty context. -/
def bdR (pv p K : NE) : RE := .sumE K (.mul (bitR (.var pv) (.lv 0)) (.var (.add p (.lv 0))))

/-- `q + 1`. -/
def q1 : NE := .add (.prm 8) (.lit 1)

/-- The two parities `ClW.parE`. -/
def par0R : RE :=
  .add (.add (.add (.add (bdR (.prm 20) (.lit 0) (.prm 22)) (bdR (.prm 21) (.prm 22) q1))
    (bdR (.prm 14) (.add (.prm 22) q1) q1)) (bdR (.prm 15) (.add (.add (.prm 22) q1) q1) (.prm 10)))
    (.var (.prm 23))
def par1R : RE :=
  .add (.add (.add (bdR (.prm 24) (.prm 22) q1) (bdR (.prm 17) (.add (.prm 22) q1) q1))
    (bdR (.prm 18) (.add (.add (.prm 22) q1) q1) (.prm 10))) (.var (.prm 25))

/-- The kinds `kd1`, `kd2`. -/
def kdR (a b : ℕ) : RE := .add (eqR (.var (.prm 29)) (cR a)) (eqR (.var (.prm 29)) (cR b))

/-- The selection word `selE`. -/
def selR : RE :=
  .mul (.mul (eqR (.var (.prm 26)) (.cst (.ofN (.prm 27)))) (.var (.prm 3)))
    (.add (.mul (kdR 0 4) (.var (.prm 28))) (.mul (kdR 1 5) (.var (.add (.prm 28) (.lit 1)))))

/-- The two coefficient blocks. -/
def coef1X : XP :=
  coefX 0 (.prm 0) (.prm 8) (.prm 9) (.prm 10) (.prm 11) (.prm 12) (.prm 14) (.prm 15) (.prm 13)
    (.prm 16) (.prm 0) (.prm 1)
def coef2X : XP :=
  coefX 0 (.prm 0) (.prm 8) (.prm 9) (.prm 10) (.prm 11) (.prm 12) (.prm 17) (.prm 18) (.prm 13)
    (.prm 19) (.prm 0) (.prm 1)

/-- The level before the column-word prefix. -/
def preLX : XP := .app (.one (.e vxR)) (.one (.e rhoR))

/-- The level after the column-word prefix. -/
def postLX : XP :=
  .app (.app (.app (.app (.app (.one (.e k0R)) (.one (.e k1R))) coef1X) coef2X)
    (.app (.one (.e par0R)) (.one (.e par1R)))) (.one (.e selR))

/-- The column-word prefix in the tables `4 j + 1`, the rest of the level in the tables `4 j + 3`;
the shared tables at even indices. -/
def ι1 : Inj := ⟨fun j => 4 * j + 1, fun j => 4 * j + 1, fun t => 2 * t, fun t => 2 * t⟩
def ιX : Inj := ⟨fun j => 4 * j + 3, fun j => 4 * j + 3, fun t => 2 * t, fun t => 2 * t⟩

/-- **The template of a level** (outer loop variable `0`). -/
def lvlCT : XP := .app (ιX.liftP preLX) (.app (ι1.liftP (toXP ColT.colT)) (ιX.liftP postLX))

/-- The label number, the register number and the output. -/
def preNT : RE := .sumF (.prm 0) (.mul (.cst (.tab 0 (.lv 0))) (.var (.add (.prm 1) (.lv 0))))
def preQT : RE :=
  .mul (.cst (.tab 0 (.prm 2))) (.add (.var (.prm 4)) (.mul (.cst (.tab 0 (.prm 3))) (.var (.prm 5))))
def finET : RE := .mul (.var (.prm 6)) (.sumF (.prm 7) (.var (.tab (4 * 30 + 3) (.lv 0))))

/-- **The template of the column stage.** -/
def progCT : XP :=
  .app (.one (.e preNT)) (.app (.one (.e preQT)) (.app (.loop (.prm 7) lvlCT) (.one (.e finET))))

/-! ### The environment -/

section Env

variable (n p r : ℕ)

local notation "CC" => WireC.cP n p r (WireC.WW n p r)

/-- The length of the table of powers of two. -/
def BW : ℕ :=
  Prm.K₁ n p + WireC.eScW n p r + Prm.qQ n p + 2 * r + CfB.bP r (Prm.bB n p) +
    GtC.Ks (Prm.qQ n p) 1 + AngC.nS (Prm.bB n p) + 2

/-- The shared integer tables: powers of two, roots of the two kinds of angle searches. -/
def tabC : ℕ → ℕ → ℤ
  | 0, i => (AsmT.powL (BW n p r)).getD i 0
  | 1, i => (AsmT.rreL (Prm.prec n p) (Prm.bB n p)).getD i 0
  | 2, i => (AsmT.rimL (Prm.prec n p) (Prm.bB n p)).getD i 0
  | 3, i => (AsmT.rreL (GtC.pF 1) 1).getD i 0
  | _, i => (AsmT.rimL (GtC.pF 1) 1).getD i 0

/-- The numbers of the stage. -/
def prmG : List ℕ :=
  [Prm.K₁ n p, WireC.KMc n p r + 5, WireC.eScW n p r + 1,
    Prm.qQ n p + WireC.K2w n p r + Prm.K₁ n p, WireC.KMc n p r + 3, WireC.pN n p r,
    WireC.KMc n p r, Prm.J n]

/-- The numbers of the column-word prefix of level `i + 1`. -/
def prmCB (i : ℕ) : List ℕ :=
  ColT.prms (CC i) (WireC.pq n p r) (WireC.pρ n p r i) (WireC.KMc n p r + 2) (WireC.pW n p r i)
    (WireC.pB n p r i) (WireC.oCo n p r i)

/-- The numbers of the rest of level `i + 1`. -/
def prmX (i : ℕ) : List ℕ :=
  [WireC.WW n p r - 1, AddrC.dL n i + Prm.L n p - 1, WireC.KMc n p r + 4, WireC.pv n p r i,
    (CC i).sP (WireC.oCo n p r i) 6, (CC i).pIdx ((CC i).oA1 (WireC.oCo n p r i)),
    (CC i).sP (WireC.oCo n p r i) 12, (CC i).pIdx ((CC i).oA2 (WireC.oCo n p r i)),
    Prm.qQ n p, r, Prm.bB n p, Prm.Kh n p, CfB.bP r (Prm.bB n p),
    (CC i).K₁ + ClW.KR (Prm.qQ n p) (Prm.bB n p),
    (CC i).sP (WireC.oCo n p r i) 3, ClW.oK (CC i) (WireC.oCo n p r i),
    ClW.oC1 (CC i) (WireC.oCo n p r i),
    (CC i).sP (WireC.oCo n p r i) 9, ClW.oK (CC i) (WireC.oCo n p r i) + 1,
    ClW.oC2 (CC i) (Prm.qQ n p) (Prm.bB n p) (WireC.oCo n p r i),
    (CC i).sP (WireC.oCo n p r i) 0, (CC i).sP (WireC.oCo n p r i) 1, (CC i).K₁,
    CfB.pP (Prm.qQ n p) (Prm.bB n p) (ClW.oC1 (CC i) (WireC.oCo n p r i)),
    (CC i).sP (WireC.oCo n p r i) 7,
    CfB.pP (Prm.qQ n p) (Prm.bB n p) (ClW.oC2 (CC i) (Prm.qQ n p) (Prm.bB n p) (WireC.oCo n p r i)),
    WireC.KMc n p r + 1, i + 1, ClW.oPW (CC i) (Prm.qQ n p) (Prm.bB n p) (WireC.oCo n p r i),
    WireC.KMc n p r + 2, WireC.pSel n p r i]

/-- The integers of the rest of a level: the root of the phase powering. -/
def zprmX : List ℤ := [WireT.wrR n p r, WireT.wiR n p r]

/-- The natural tables: table `4 j + 1` (`4 j + 3`) holds number `j` of the prefix (of the rest) of
every level. -/
def tnC (t x : ℕ) : ℕ :=
  if t % 2 = 0 then 0
  else if x < Prm.J n then
    (if t % 4 = 1 then (prmCB n p r x).getD (t / 4) 0 else (prmX n p r x).getD (t / 4) 0)
  else 0

/-- The integer tables: the shared tables at even indices, the integers of the levels at odd. -/
def tzC (t x : ℕ) : ℤ :=
  if t % 2 = 0 then tabC n p r (t / 2) x
  else if x < Prm.J n then
    (if t % 4 = 1 then (ColT.zprms (CC x)).getD (t / 4) 0 else (zprmX n p r).getD (t / 4) 0)
  else 0

/-- **The environment of the column stage.** -/
def envC : Env where
  en j := (prmG n p r).getD j 0
  tz := tzC n p r
  tn := tnC n p r
  tnB t := lmax ((List.range (Prm.J n)).map (tnC n p r t))

/-- The environment of the column-word prefix of level `i + 1`. -/
def F1 (i : ℕ) : Env :=
  ColT.env (CC i) (WireC.pq n p r) (WireC.pρ n p r i) (WireC.KMc n p r + 2) (WireC.pW n p r i)
    (WireC.pB n p r i) (WireC.oCo n p r i) (tabC n p r)

/-- The environment of the rest of level `i + 1`. -/
def FX (i : ℕ) : Env where
  en j := (prmX n p r i).getD j 0
  ez j := (zprmX n p r).getD j 0
  tz := tabC n p r

theorem envC_tabOK : (envC n p r).TabOK := by
  intro t x
  show tnC n p r t x ≤ lmax ((List.range (Prm.J n)).map (tnC n p r t))
  by_cases hx : x < Prm.J n
  · have h := getD_le_lmax ((List.range (Prm.J n)).map (tnC n p r t)) x
    rwa [getD_map_range _ _ hx] at h
  · have h : tnC n p r t x = 0 := by unfold tnC; simp [hx]
    rw [h]; exact Nat.zero_le _

theorem tabC_pw {j : ℕ} (hj : j < BW n p r) : tabC n p r 0 j = 2 ^ j := AsmT.powL_get hj

theorem tabs_ok (i : ℕ) : ColT.Tabs (CC i) (tabC n p r) where
  pw j hj := tabC_pw n p r (by change j < GtC.Ks (Prm.qQ n p) 1 at hj; unfold BW; omega)
  pwa j hj := tabC_pw n p r (by change j < AngC.nS (Prm.bB n p) at hj; unfold BW; omega)
  are _ hs := AsmT.rreL_get hs
  aim _ hs := AsmT.rimL_get hs
  gre _ hs := AsmT.rreL_get hs
  gim _ hs := AsmT.rimL_get hs

theorem hpwX (i : ℕ) :
    ∀ j ≤ Prm.qQ n p + 2 * r + CfB.bP r (Prm.bB n p), (FX n p r i).tz 0 j = 2 ^ j :=
  fun _ hj => tabC_pw n p r (by unfold BW; omega)

variable {n p r} in
theorem holds1 {i : ℕ} (hi : i < Prm.J n) : ι1.Holds (envC n p r) (F1 n p r i) i where
  pn j := by
    show tnC n p r (4 * j + 1) i = (prmCB n p r i).getD j 0
    rw [tnC, ite_eq_right (show ¬ (4 * j + 1) % 2 = 0 by omega), ite_eq_left hi,
      ite_eq_left (show (4 * j + 1) % 4 = 1 by omega), show (4 * j + 1) / 4 = j by omega]
  pz j := by
    show tzC n p r (4 * j + 1) i = (ColT.zprms (CC i)).getD j 0
    rw [tzC, ite_eq_right (show ¬ (4 * j + 1) % 2 = 0 by omega), ite_eq_left hi,
      ite_eq_left (show (4 * j + 1) % 4 = 1 by omega), show (4 * j + 1) / 4 = j by omega]
  tn t x := by
    show tnC n p r (2 * t) x = 0
    rw [tnC, ite_eq_left (show (2 * t) % 2 = 0 by omega)]
  tz t x := by
    show tzC n p r (2 * t) x = tabC n p r t x
    rw [tzC, ite_eq_left (show (2 * t) % 2 = 0 by omega), show 2 * t / 2 = t by omega]

variable {n p r} in
theorem holdsX {i : ℕ} (hi : i < Prm.J n) : ιX.Holds (envC n p r) (FX n p r i) i where
  pn j := by
    show tnC n p r (4 * j + 3) i = (prmX n p r i).getD j 0
    rw [tnC, ite_eq_right (show ¬ (4 * j + 3) % 2 = 0 by omega), ite_eq_left hi,
      ite_eq_right (show ¬ (4 * j + 3) % 4 = 1 by omega), show (4 * j + 3) / 4 = j by omega]
  pz j := by
    show tzC n p r (4 * j + 3) i = (zprmX n p r).getD j 0
    rw [tzC, ite_eq_right (show ¬ (4 * j + 3) % 2 = 0 by omega), ite_eq_left hi,
      ite_eq_right (show ¬ (4 * j + 3) % 4 = 1 by omega), show (4 * j + 3) / 4 = j by omega]
  tn t x := by
    show tnC n p r (2 * t) x = 0
    rw [tnC, ite_eq_left (show (2 * t) % 2 = 0 by omega)]
  tz t x := by
    show tzC n p r (2 * t) x = tabC n p r t x
    rw [tzC, ite_eq_left (show (2 * t) % 2 = 0 by omega), show 2 * t / 2 = t by omega]

/-! ### The interpretation of a level -/

theorem ofFn_two {α : Type} (g : Fin 2 → α) : List.ofFn g = [g 0, g 1] := rfl

theorem preLX_eval (i : ℕ) :
    preLX.eval (FX n p r i) [] =
      [XE.e (WireC.vxE n p r (WireC.WW n p r) i), XE.e (WireC.rhoE n p r i)] := rfl

theorem coef1X_eval (i : ℕ) :
    coef1X.eval (FX n p r i) [] =
      CfB.Coef (CC i).W (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r) (WireT.wiR n p r)
        ((CC i).sP (WireC.oCo n p r i) 3) (ClW.oK (CC i) (WireC.oCo n p r i))
        ((CC i).K₁ + ClW.KR (Prm.qQ n p) (Prm.bB n p)) (ClW.oC1 (CC i) (WireC.oCo n p r i)) := by
  refine coefX_eval rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hpwX n p r i) <;> intro _ <;> rfl

theorem coef2X_eval (i : ℕ) :
    coef2X.eval (FX n p r i) [] =
      CfB.Coef (CC i).W (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r) (WireT.wiR n p r)
        ((CC i).sP (WireC.oCo n p r i) 9) (ClW.oK (CC i) (WireC.oCo n p r i) + 1)
        ((CC i).K₁ + ClW.KR (Prm.qQ n p) (Prm.bB n p))
        (ClW.oC2 (CC i) (Prm.qQ n p) (Prm.bB n p) (WireC.oCo n p r i)) := by
  refine coefX_eval rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hpwX n p r i) <;> intro _ <;> rfl

theorem postLX_eval (i : ℕ) :
    postLX.eval (FX n p r i) [] =
      [XE.e (ClW.kE (CC i) (WireC.oCo n p r i) 0), XE.e (ClW.kE (CC i) (WireC.oCo n p r i) 1)] ++
        CfB.Coef (CC i).W (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r)
          (WireT.wiR n p r) ((CC i).sP (WireC.oCo n p r i) 3) (ClW.oK (CC i) (WireC.oCo n p r i))
          ((CC i).K₁ + ClW.KR (Prm.qQ n p) (Prm.bB n p)) (ClW.oC1 (CC i) (WireC.oCo n p r i)) ++
        CfB.Coef (CC i).W (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r)
          (WireT.wiR n p r) ((CC i).sP (WireC.oCo n p r i) 9)
          (ClW.oK (CC i) (WireC.oCo n p r i) + 1) ((CC i).K₁ + ClW.KR (Prm.qQ n p) (Prm.bB n p))
          (ClW.oC2 (CC i) (Prm.qQ n p) (Prm.bB n p) (WireC.oCo n p r i)) ++
        [XE.e (ClW.parE (CC i) (Prm.qQ n p) (Prm.bB n p) (WireC.oCo n p r i) 0),
          XE.e (ClW.parE (CC i) (Prm.qQ n p) (Prm.bB n p) (WireC.oCo n p r i) 1)] ++
        [XE.e (WireC.selE n p r (WireC.WW n p r) i)] := by
  simp only [postLX, XP.eval, coef1X_eval, coef2X_eval]
  rfl

variable {n p r} in
/-- **The template of a level interprets to the block of the level.** -/
theorem lvlCT_eval {i : ℕ} (hi : i < Prm.J n) :
    lvlCT.eval (envC n p r) [i] = WireC.blkW n p r (WireC.WW n p r) i := by
  have hC : ColT.colT.eval (F1 n p r i) [] =
      (CC i).Col (WireC.pq n p r) (WireC.pρ n p r i) (WireC.KMc n p r + 2) (WireC.pW n p r i)
        (WireC.pB n p r i) (WireC.oCo n p r i) :=
    ColT.colT_eval _ _ _ _ _ _ _ _ (tabs_ok n p r i)
  simp only [lvlCT, XP.eval]
  rw [Inj.liftP_eval (holdsX hi) preLX [], Inj.liftP_eval (holds1 hi) _ [],
    Inj.liftP_eval (holdsX hi) postLX [], toXP_eval, hC, preLX_eval, postLX_eval, WireC.blkW,
    ClW.ColW, ofFn_two, ofFn_two]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-! ### The interpretation of the stage -/

theorem blksW_eq (W : ℕ) :
    ∀ J, WireC.blksW n p r W J = ((List.range J).map (WireC.blkW n p r W)).flatten
  | 0 => rfl
  | J + 1 => by
    rw [WireC.blksW, blksW_eq W J, List.range_succ, List.map_append, List.flatten_append]
    simp

theorem envC_tz0 {j : ℕ} (hj : j < BW n p r) : (envC n p r).tz 0 j = 2 ^ j := tabC_pw n p r hj

theorem preNT_eval : (XT.e preNT).eval (envC n p r) [] = XE.e (WireC.preN n p r) := by
  simp only [preNT, XT.eval, RE.eval, NE.eval, ZE.eval, List.nil_append, List.getD_cons_zero]
  unfold WireC.preN
  congr 1
  refine _root_.LinearQuerySynthesis.Refined.GenS.sumF_congr fun b hb => ?_
  rw [envC_tz0 n p r (show b < BW n p r by change b < Prm.K₁ n p at hb; unfold BW; omega)]
  rfl

theorem preQT_eval : (XT.e preQT).eval (envC n p r) [] = XE.e (WireC.preQ n p r) := by
  simp only [preQT, XT.eval, RE.eval, NE.eval, ZE.eval]
  rw [show (envC n p r).tz 0 ((envC n p r).en 2) = 2 ^ (WireC.eScW n p r + 1) from
      envC_tz0 n p r (j := WireC.eScW n p r + 1) (by unfold BW; omega),
    show (envC n p r).tz 0 ((envC n p r).en 3) = 2 ^ (Prm.qQ n p + WireC.K2w n p r + Prm.K₁ n p) from
      envC_tz0 n p r (j := Prm.qQ n p + WireC.K2w n p r + Prm.K₁ n p) (by unfold BW WireC.eScW; omega)]
  rfl

theorem tnC_X {j x : ℕ} (hx : x < Prm.J n) : tnC n p r (4 * j + 3) x = (prmX n p r x).getD j 0 := by
  rw [tnC, ite_eq_right (show ¬ (4 * j + 3) % 2 = 0 by omega), ite_eq_left hx,
    ite_eq_right (show ¬ (4 * j + 3) % 4 = 1 by omega), show (4 * j + 3) / 4 = j by omega]

theorem finET_eval : (XT.e finET).eval (envC n p r) [] = XE.e (WireC.finE n p r) := by
  simp only [finET, XT.eval, RE.eval, NE.eval, List.nil_append, List.getD_cons_zero]
  unfold WireC.finE
  congr 2
  refine _root_.LinearQuerySynthesis.Refined.GenS.sumF_congr fun x hx => ?_
  exact congrArg WExp.var (tnC_X n p r (j := 30) (show x < Prm.J n from hx))

/-- **The template of the column stage interprets to the program of the column stage.** -/
theorem progCT_eval : progCT.eval (envC n p r) [] = WireC.progC n p r := by
  simp only [progCT, XP.eval, preNT_eval, preQT_eval, finET_eval, List.nil_append]
  have e : (List.range (Prm.J n)).map (fun u => lvlCT.eval (envC n p r) [u]) =
      (List.range (Prm.J n)).map (WireC.blkW n p r (WireC.WW n p r)) :=
    List.map_congr_left fun u hu => lvlCT_eval (List.mem_range.mp hu)
  rw [show NE.eval (envC n p r) [] (.prm 7) = Prm.J n from rfl, e, ← blksW_eq]
  rfl

/-- **The counted template** (shift `0`) has the same value. -/
theorem progCT_val : (progCT.evalC (envC n p r) 0 []).val = WireC.progC n p r := by
  rw [XP.evalC_val, progCT_eval, GenS.map_xshift_zero]

end Env

end WCT

end Refined

end LinearQuerySynthesis

