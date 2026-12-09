import LinearQuerySynthesis.Consistency.Generation.Camp.W1c.ColStage
import LinearQuerySynthesis.Consistency.Generation.CampW9f.CoefAX
import LinearQuerySynthesis.Consistency.Generation.CampW9f.PreSplit
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.ColBlkA
import LinearQuerySynthesis.Consistency.Generation.Camp.W1c.Lift
import LinearQuerySynthesis.Refined.GenTermS

set_option autoImplicit false

/-!
# The template of the column stage `WireCA.progCA`

* the label number and the register number (`preNT`, `preQT`, as `WCT`);
* a loop over the levels `i < J` (`lvlAX`): the column bit and the padded index, the column-word prefix
 (`PreS.preSplit`, thirteen region loops with the package's word templates, converted by `TL.toXP` and
 lifted by `TL.Inj.liftP`), two amplitude-coefficient blocks (`CfAT.coefAX`), the two parities `ClA.parE`
 and the selection word `WireCA.selE`;
* the output word (`finAT`).

The environment `envCA n p r` holds the eight numbers of the stage (`prmG`), the powers `2^j`, `j < BWA`, at
integer table `0` (the only shared table), and per level `i < J` the 73 numbers and 10 integers of the
column-word prefix (`ColT.prms`, `ColT.zprms`) at the natural and integer tables `4 j + 1`, and the 25 numbers
`prmXA` of the rest of the level at the natural tables `4 j + 3`. Every other table is zero; `tnB` is the
maximum over the levels.

* **`WCA9.progCAX_eval`**: `progCAX.eval (envCA n p r) [] = WireCA.progCA n p r` (no hypotheses).
* `WCA9.envCA_tabOK`, `WCA9.envCA_zero`: `TabOK`, and every table from `4 · 73` on is zero.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WCA9

open Gen RT XC SLC SLC.WExp CfT CfAT TL

/-! ### The templates -/

/-- `eqE W x y`, with `W - 1` the level parameter `0`. -/
def eqR (x y : RE) : RE := .add (cR 1) (.sar (.mul (.sub x y) (.sub y x)) (.prm 0))

/-- The column bit `vxE` and the padded index `rhoE`. -/
def vxR : RE := geZR (.prm 0) (.sub (.cst (.ofN (.prm 1))) (.var (.prm 2)))
def rhoR : RE := .mul (.var (.prm 3)) (.var (.prm 2))

/-- `TmC.TPar.bitDot pv p K` at an empty context. -/
def bdR (pv p K : NE) : RE := .sumE K (.mul (bitR (.var pv) (.lv 0)) (.var (.add p (.lv 0))))

/-- `q + 1`. -/
def q1 : NE := .add (.prm 4) (.lit 1)

/-- The two coefficient blocks (`ClA.ColA`). -/
def coef1X : XP :=
  coefAX 0 (.prm 0) (.prm 4) (.prm 5) (.prm 6) (.prm 7) (.prm 8) (.prm 9) (.prm 10) (.prm 11)
def coef2X : XP :=
  coefAX 0 (.prm 0) (.prm 4) (.prm 5) (.prm 6) (.prm 12) (.prm 13) (.prm 14) (.prm 10) (.prm 15)

/-- The two parities `ClA.parE`. -/
def par0R : RE :=
  .add (.add (.add (bdR (.prm 16) (.lit 0) (.prm 19)) (bdR (.prm 17) (.prm 19) q1))
    (bdR (.prm 7) (.add (.prm 19) q1) q1)) (.var (opj (.prm 11) (.prm 4) 21))
def par1R : RE :=
  .add (.add (bdR (.prm 18) (.prm 19) q1) (bdR (.prm 12) (.add (.prm 19) q1) q1))
    (.var (opj (.prm 15) (.prm 4) 21))

/-- The kinds `kd1`, `kd2`. -/
def kdR (a b : ℕ) : RE := .add (eqR (.var (.prm 22)) (cR a)) (eqR (.var (.prm 22)) (cR b))

/-- The selection word `WireCA.selE`. -/
def selR : RE :=
  .mul (.mul (eqR (.var (.prm 20)) (.cst (.ofN (.prm 21)))) (.var (.prm 3)))
    (.add (.mul (kdR 0 4) (.var (.prm 23))) (.mul (kdR 1 5) (.var (.add (.prm 23) (.lit 1)))))

/-- The level before the column-word prefix. -/
def preLX : XP := .app (.one (.e vxR)) (.one (.e rhoR))

/-- The level after the column-word prefix. -/
def postLX : XP :=
  .app coef1X (.app coef2X (.app (.one (.e par0R)) (.app (.one (.e par1R)) (.one (.e selR)))))

/-- The column-word prefix in the tables `4 j + 1`, the rest of the level in the tables `4 j + 3`; the
shared tables at even indices. -/
def ι1 : Inj := ⟨fun j => 4 * j + 1, fun j => 4 * j + 1, fun t => 2 * t, fun t => 2 * t⟩
def ιX : Inj := ⟨fun j => 4 * j + 3, fun j => 4 * j + 3, fun t => 2 * t, fun t => 2 * t⟩

/-- **The template of a level** (outer loop variable `0`). -/
def lvlAX : XP := .app (ιX.liftP preLX) (.app (ι1.liftP (toXP PreS.preSplit)) (ιX.liftP postLX))

/-- The label number, the register number and the output. -/
def preNT : RE := .sumF (.prm 0) (.mul (.cst (.tab 0 (.lv 0))) (.var (.add (.prm 1) (.lv 0))))
def preQT : RE :=
  .mul (.cst (.tab 0 (.prm 2))) (.add (.var (.prm 4)) (.mul (.cst (.tab 0 (.prm 3))) (.var (.prm 5))))
def finAT : RE := .mul (.var (.prm 6)) (.sumF (.prm 7) (.var (.tab (4 * 24 + 3) (.lv 0))))

/--  **The template of the column stage.** -/
def progCAX : XP :=
  .app (.one (.e preNT)) (.app (.one (.e preQT)) (.app (.loop (.prm 7) lvlAX) (.one (.e finAT))))

/-! ### The environment -/

section Env

variable (n p r : ℕ)

local notation "CC" => WireC.cP n p r (WireCA.WWA n p r)

/-- The length of the table of powers of two. -/
def BWA : ℕ := WireC.eScW n p r + Prm.qQ n p + 2 * r + 2

/-- The shared integer table: the powers of two below `BWA` at table `0`. -/
def tabCA (t i : ℕ) : ℤ := if t = 0 ∧ i < BWA n p r then 2 ^ i else 0

/-- The numbers of the stage. -/
def prmG : List ℕ :=
  [Prm.K₁ n p, WireC.KMc n p r + 5, WireC.eScW n p r + 1,
    Prm.qQ n p + WireC.K2w n p r + Prm.K₁ n p, WireC.KMc n p r + 3, WireC.pN n p r,
    WireC.KMc n p r, Prm.J n]

/-- The numbers of the column-word prefix of level `i + 1`. -/
def prmCB (i : ℕ) : List ℕ :=
  ColT.prms (CC i) (WireC.pq n p r) (WireCA.pρ n p r i) (WireC.KMc n p r + 2) (WireC.pW n p r i)
    (WireC.pB n p r i) (WireCA.oCo n p r i)

/-- The numbers of the rest of level `i + 1`. -/
def prmXA (i : ℕ) : List ℕ :=
  [WireCA.WWA n p r - 1, AddrC.dL n i + Prm.L n p - 1, WireC.KMc n p r + 4, WireCA.pv n p r i,
    Prm.qQ n p, r, Prm.Kh n p,
    (CC i).sP (WireCA.oCo n p r i) 3, (CC i).sP (WireCA.oCo n p r i) 4, (CC i).sP (WireCA.oCo n p r i) 5,
    (CC i).K₁ + ClW.KR (Prm.qQ n p) (Prm.bB n p), ClA.oC1 (CC i) (WireCA.oCo n p r i),
    (CC i).sP (WireCA.oCo n p r i) 9, (CC i).sP (WireCA.oCo n p r i) 10, (CC i).sP (WireCA.oCo n p r i) 11,
    ClA.oC2 (CC i) (Prm.qQ n p) (WireCA.oCo n p r i),
    (CC i).sP (WireCA.oCo n p r i) 0, (CC i).sP (WireCA.oCo n p r i) 1, (CC i).sP (WireCA.oCo n p r i) 7,
    (CC i).K₁, WireC.KMc n p r + 1, i + 1, WireC.KMc n p r + 2,
    ClA.oPW (CC i) (Prm.qQ n p) (WireCA.oCo n p r i), WireCA.pSel n p r i]

/-- The natural tables: table `4 j + 1` (`4 j + 3`) holds number `j` of the prefix (of the rest) of every
level. -/
def tnCA (t x : ℕ) : ℕ :=
  if t % 2 = 0 then 0
  else if x < Prm.J n then
    (if t % 4 = 1 then (prmCB n p r x).getD (t / 4) 0 else (prmXA n p r x).getD (t / 4) 0)
  else 0

/-- The integer tables: the shared table at even indices, the integers of the prefixes at `4 j + 1`. -/
def tzCA (t x : ℕ) : ℤ :=
  if t % 2 = 0 then tabCA n p r (t / 2) x
  else if x < Prm.J n then (if t % 4 = 1 then (ColT.zprms (CC x)).getD (t / 4) 0 else 0)
  else 0

/--  **The environment of the column stage.** -/
def envCA : Env where
  en j := (prmG n p r).getD j 0
  tz := tzCA n p r
  tn := tnCA n p r
  tnB t := lmax ((List.range (Prm.J n)).map (tnCA n p r t))

/-- The environment of the column-word prefix of level `i + 1`. -/
def F1 (i : ℕ) : Env :=
  ColT.env (CC i) (WireC.pq n p r) (WireCA.pρ n p r i) (WireC.KMc n p r + 2) (WireC.pW n p r i)
    (WireC.pB n p r i) (WireCA.oCo n p r i) (tabCA n p r)

/-- The environment of the rest of level `i + 1`. -/
def FX (i : ℕ) : Env where
  en j := (prmXA n p r i).getD j 0
  tz := tabCA n p r

theorem envCA_tabOK : (envCA n p r).TabOK := by
  intro t x
  show tnCA n p r t x ≤ lmax ((List.range (Prm.J n)).map (tnCA n p r t))
  by_cases hx : x < Prm.J n
  · have h := getD_le_lmax ((List.range (Prm.J n)).map (tnCA n p r t)) x
    rwa [getD_map_range _ _ hx] at h
  · have h : tnCA n p r t x = 0 := by unfold tnCA; simp [hx]
    rw [h]; exact Nat.zero_le _

theorem prmCB_length (i : ℕ) : (prmCB n p r i).length = 73 := rfl
theorem prmXA_length (i : ℕ) : (prmXA n p r i).length = 25 := rfl

/-- **Every table from `4 · 73` on is zero**, and every integer table but table `0` and the ten integer
tables of the prefixes. -/
theorem envCA_zero : ∀ t, 4 * 73 ≤ t → ∀ i, (envCA n p r).tz t i = 0 ∧ (envCA n p r).tn t i = 0 := by
  intro t ht i
  refine ⟨?_, ?_⟩
  · show tzCA n p r t i = 0
    unfold tzCA tabCA
    split_ifs with h1 h2 h3 h4 <;> first | rfl | omega |
      exact List.getD_eq_default _ _ (by simp only [ColT.zprms, List.length_cons, List.length_nil]; omega)
  · show tnCA n p r t i = 0
    unfold tnCA
    split_ifs with h1 h2 h3 <;> first | rfl |
      exact List.getD_eq_default _ _ (by rw [prmCB_length]; omega) |
      exact List.getD_eq_default _ _ (by rw [prmXA_length]; omega)

theorem tabCA_pw {j : ℕ} (hj : j < BWA n p r) : tabCA n p r 0 j = 2 ^ j := by
  simp only [tabCA, true_and, hj, ↓reduceIte]

theorem hpwX (i : ℕ) : ∀ j ≤ Prm.qQ n p + 2 * r, (FX n p r i).tz 0 j = 2 ^ j :=
  fun _ hj => tabCA_pw n p r (by unfold BWA; omega)

variable {n p r} in
theorem holds1 {i : ℕ} (hi : i < Prm.J n) : ι1.Holds (envCA n p r) (F1 n p r i) i where
  pn j := by
    show tnCA n p r (4 * j + 1) i = (prmCB n p r i).getD j 0
    rw [tnCA, ite_eq_right (show ¬ (4 * j + 1) % 2 = 0 by omega), ite_eq_left hi,
      ite_eq_left (show (4 * j + 1) % 4 = 1 by omega), show (4 * j + 1) / 4 = j by omega]
  pz j := by
    show tzCA n p r (4 * j + 1) i = (ColT.zprms (CC i)).getD j 0
    rw [tzCA, ite_eq_right (show ¬ (4 * j + 1) % 2 = 0 by omega), ite_eq_left hi,
      ite_eq_left (show (4 * j + 1) % 4 = 1 by omega), show (4 * j + 1) / 4 = j by omega]
  tn t x := by
    show tnCA n p r (2 * t) x = 0
    rw [tnCA, ite_eq_left (show (2 * t) % 2 = 0 by omega)]
  tz t x := by
    show tzCA n p r (2 * t) x = tabCA n p r t x
    rw [tzCA, ite_eq_left (show (2 * t) % 2 = 0 by omega), show 2 * t / 2 = t by omega]

variable {n p r} in
theorem holdsX {i : ℕ} (hi : i < Prm.J n) : ιX.Holds (envCA n p r) (FX n p r i) i where
  pn j := by
    show tnCA n p r (4 * j + 3) i = (prmXA n p r i).getD j 0
    rw [tnCA, ite_eq_right (show ¬ (4 * j + 3) % 2 = 0 by omega), ite_eq_left hi,
      ite_eq_right (show ¬ (4 * j + 3) % 4 = 1 by omega), show (4 * j + 3) / 4 = j by omega]
  pz j := by
    show tzCA n p r (4 * j + 3) i = 0
    rw [tzCA, ite_eq_right (show ¬ (4 * j + 3) % 2 = 0 by omega), ite_eq_left hi,
      ite_eq_right (show ¬ (4 * j + 3) % 4 = 1 by omega)]
  tn t x := by
    show tnCA n p r (2 * t) x = 0
    rw [tnCA, ite_eq_left (show (2 * t) % 2 = 0 by omega)]
  tz t x := by
    show tzCA n p r (2 * t) x = tabCA n p r t x
    rw [tzCA, ite_eq_left (show (2 * t) % 2 = 0 by omega), show 2 * t / 2 = t by omega]

/-! ### The interpretation of a level -/


theorem preLX_eval (i : ℕ) :
    preLX.eval (FX n p r i) [] =
      [XE.e (WireC.vxE n p r (WireCA.WWA n p r) i), XE.e (WireCA.rhoE n p r i)] := rfl

theorem coef1X_eval (i : ℕ) :
    coef1X.eval (FX n p r i) [] =
      CfA.CoefA (CC i).W (Prm.qQ n p) r (Prm.Kh n p) ((CC i).sP (WireCA.oCo n p r i) 3)
        ((CC i).sP (WireCA.oCo n p r i) 4) ((CC i).sP (WireCA.oCo n p r i) 5)
        ((CC i).K₁ + ClW.KR (Prm.qQ n p) (Prm.bB n p)) (ClA.oC1 (CC i) (WireCA.oCo n p r i)) := by
  refine coefAX_eval rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hpwX n p r i) <;> intro _ <;> rfl

theorem coef2X_eval (i : ℕ) :
    coef2X.eval (FX n p r i) [] =
      CfA.CoefA (CC i).W (Prm.qQ n p) r (Prm.Kh n p) ((CC i).sP (WireCA.oCo n p r i) 9)
        ((CC i).sP (WireCA.oCo n p r i) 10) ((CC i).sP (WireCA.oCo n p r i) 11)
        ((CC i).K₁ + ClW.KR (Prm.qQ n p) (Prm.bB n p)) (ClA.oC2 (CC i) (Prm.qQ n p) (WireCA.oCo n p r i)) := by
  refine coefAX_eval rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hpwX n p r i) <;> intro _ <;> rfl

theorem postLX_eval (i : ℕ) :
    postLX.eval (FX n p r i) [] =
      CfA.CoefA (CC i).W (Prm.qQ n p) r (Prm.Kh n p) ((CC i).sP (WireCA.oCo n p r i) 3)
          ((CC i).sP (WireCA.oCo n p r i) 4) ((CC i).sP (WireCA.oCo n p r i) 5)
          ((CC i).K₁ + ClW.KR (Prm.qQ n p) (Prm.bB n p)) (ClA.oC1 (CC i) (WireCA.oCo n p r i)) ++
        CfA.CoefA (CC i).W (Prm.qQ n p) r (Prm.Kh n p) ((CC i).sP (WireCA.oCo n p r i) 9)
          ((CC i).sP (WireCA.oCo n p r i) 10) ((CC i).sP (WireCA.oCo n p r i) 11)
          ((CC i).K₁ + ClW.KR (Prm.qQ n p) (Prm.bB n p)) (ClA.oC2 (CC i) (Prm.qQ n p) (WireCA.oCo n p r i)) ++
        [XE.e (ClA.parE (CC i) (Prm.qQ n p) (WireCA.oCo n p r i) 0),
          XE.e (ClA.parE (CC i) (Prm.qQ n p) (WireCA.oCo n p r i) 1)] ++
        [XE.e (WireCA.selE n p r (WireCA.WWA n p r) i)] := by
  simp only [postLX, XP.eval, coef1X_eval, coef2X_eval, List.append_assoc,
    List.cons_append, List.nil_append]
  rfl

variable {n p r} in
/-- **The template of a level interprets to the block of the level.** -/
theorem lvlAX_eval {i : ℕ} (hi : i < Prm.J n) :
    lvlAX.eval (envCA n p r) [i] = WireCA.blkW n p r (WireCA.WWA n p r) i := by
  have hC : PreS.preSplit.eval (F1 n p r i) [] =
      List.ofFn (fun u : Fin (CC i).nPre => (CC i).preE (WireC.pq n p r) (WireCA.pρ n p r i)
        (WireC.KMc n p r + 2) (WireC.pW n p r i) (WireC.pB n p r i) (WireCA.oCo n p r i) u) :=
    PreS.preSplit_eval _ _ _ _ _ _ _ _
  simp only [lvlAX, XP.eval]
  rw [Inj.liftP_eval (holdsX hi) preLX [], Inj.liftP_eval (holds1 hi) _ [],
    Inj.liftP_eval (holdsX hi) postLX [], toXP_eval, hC, preLX_eval, postLX_eval, WireCA.blkW,
    ClA.ColA, _root_.LinearQuerySynthesis.Refined.WCT.ofFn_two]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-! ### The interpretation of the stage -/

theorem blksW_eq (W : ℕ) :
    ∀ J, WireCA.blksW n p r W J = ((List.range J).map (WireCA.blkW n p r W)).flatten
  | 0 => rfl
  | J + 1 => by
    rw [WireCA.blksW, blksW_eq W J, List.range_succ, List.map_append, List.flatten_append]
    simp

theorem envCA_tz0 {j : ℕ} (hj : j < BWA n p r) : (envCA n p r).tz 0 j = 2 ^ j := tabCA_pw n p r hj

theorem preNT_eval : (XT.e preNT).eval (envCA n p r) [] = XE.e (WireC.preN n p r) := by
  simp only [preNT, XT.eval, RE.eval, NE.eval, ZE.eval, List.nil_append, List.getD_cons_zero]
  unfold WireC.preN
  congr 1
  refine _root_.LinearQuerySynthesis.Refined.GenS.sumF_congr fun b hb => ?_
  rw [envCA_tz0 n p r (show b < BWA n p r by
    change b < Prm.K₁ n p at hb; unfold BWA WireC.eScW; omega)]
  rfl

theorem preQT_eval : (XT.e preQT).eval (envCA n p r) [] = XE.e (WireC.preQ n p r) := by
  simp only [preQT, XT.eval, RE.eval, NE.eval, ZE.eval]
  rw [show (envCA n p r).tz 0 ((envCA n p r).en 2) = 2 ^ (WireC.eScW n p r + 1) from
      envCA_tz0 n p r (j := WireC.eScW n p r + 1) (by unfold BWA; omega),
    show (envCA n p r).tz 0 ((envCA n p r).en 3) = 2 ^ (Prm.qQ n p + WireC.K2w n p r + Prm.K₁ n p) from
      envCA_tz0 n p r (j := Prm.qQ n p + WireC.K2w n p r + Prm.K₁ n p) (by unfold BWA WireC.eScW; omega)]
  rfl

theorem tnCA_X {j x : ℕ} (hx : x < Prm.J n) : tnCA n p r (4 * j + 3) x = (prmXA n p r x).getD j 0 := by
  rw [tnCA, ite_eq_right (show ¬ (4 * j + 3) % 2 = 0 by omega), ite_eq_left hx,
    ite_eq_right (show ¬ (4 * j + 3) % 4 = 1 by omega), show (4 * j + 3) / 4 = j by omega]

theorem finAT_eval : (XT.e finAT).eval (envCA n p r) [] = XE.e (WireCA.finE n p r) := by
  simp only [finAT, XT.eval, RE.eval, NE.eval, List.nil_append, List.getD_cons_zero]
  unfold WireCA.finE
  congr 2
  refine _root_.LinearQuerySynthesis.Refined.GenS.sumF_congr fun x hx => ?_
  exact congrArg WExp.var (tnCA_X n p r (j := 24) (show x < Prm.J n from hx))

/--  **The template of the column stage interprets to the column program.** -/
theorem progCAX_eval : progCAX.eval (envCA n p r) [] = WireCA.progCA n p r := by
  simp only [progCAX, XP.eval, preNT_eval, preQT_eval, finAT_eval, List.nil_append]
  have e : (List.range (Prm.J n)).map (fun u => lvlAX.eval (envCA n p r) [u]) =
      (List.range (Prm.J n)).map (WireCA.blkW n p r (WireCA.WWA n p r)) :=
    List.map_congr_left fun u hu => lvlAX_eval (List.mem_range.mp hu)
  rw [show NE.eval (envCA n p r) [] (.prm 7) = Prm.J n from rfl, e, ← blksW_eq]
  rfl

/-- **The counted template** (shift `0`) has the same value. -/
theorem progCAX_val : (progCAX.evalC (envCA n p r) 0 []).val = WireCA.progCA n p r := by
  rw [XP.evalC_val, progCAX_eval, GenS.map_xshift_zero]

end Env

end WCA9

end Refined

end LinearQuerySynthesis

