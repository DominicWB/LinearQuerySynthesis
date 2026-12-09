import LinearQuerySynthesis.Consistency.Generation.Camp.W1c.ColStage

set_option autoImplicit false

/-!
`WCT.envC n p r` stores the shared tables `tabC t` at the even indices `2 t` for EVERY `t`
(`tabC _ = rimL (pF 1) 1` for `t ≥ 4`), so it has nonzero tables at every even index: it meets neither
`EnvAt s g T` (zero tables from `T`) nor `EnvOK` for any `T`. The template `progCT` reads the shared tables
`0, …, 4` only (`ColT.Tabs`, `coefX`, `preNT`, `preQT`).

* `tabCb`: `tabC` on `0, …, 4`, zero from `5`; `envCb`: `envC` with `tabCb`;
* **`progCTb_eval`**: `progCT.eval (envCb n p r) [] = WireC.progC n p r` (no hypotheses; the proof with
 `tabCb`), `progCTb_val` (the counted template at shift `0`);
* **`envCb_zero`**: every table of index `≥ 290` is zero; `envCb_tabOK`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WCT

open Gen RT XC SLC SLC.WExp CfT TL

section EnvCut

variable (n p r : ℕ)

local notation "CC" => WireC.cP n p r (WireC.WW n p r)

/-- The shared tables of the stage, zero from index `5`. -/
def tabCb : ℕ → ℕ → ℤ
  | 0, i => (AsmT.powL (BW n p r)).getD i 0
  | 1, i => (AsmT.rreL (Prm.prec n p) (Prm.bB n p)).getD i 0
  | 2, i => (AsmT.rimL (Prm.prec n p) (Prm.bB n p)).getD i 0
  | 3, i => (AsmT.rreL (GtC.pF 1) 1).getD i 0
  | 4, i => (AsmT.rimL (GtC.pF 1) 1).getD i 0
  | _, _ => 0

/-- The integer tables with the cut shared tables. -/
def tzCb (t x : ℕ) : ℤ :=
  if t % 2 = 0 then tabCb n p r (t / 2) x
  else if x < Prm.J n then
    (if t % 4 = 1 then (ColT.zprms (CC x)).getD (t / 4) 0 else (zprmX n p r).getD (t / 4) 0)
  else 0

/-- **The environment of the column stage, cut** (`envC` with the shared tables zero from `5`). -/
def envCb : Env where
  en j := (prmG n p r).getD j 0
  tz := tzCb n p r
  tn := tnC n p r
  tnB t := lmax ((List.range (Prm.J n)).map (tnC n p r t))

/-- The environment of the column-word prefix of level `i + 1`, cut. -/
def F1b (i : ℕ) : Env :=
  ColT.env (CC i) (WireC.pq n p r) (WireC.pρ n p r i) (WireC.KMc n p r + 2) (WireC.pW n p r i)
    (WireC.pB n p r i) (WireC.oCo n p r i) (tabCb n p r)

/-- The environment of the rest of level `i + 1`, cut. -/
def FXb (i : ℕ) : Env where
  en j := (prmX n p r i).getD j 0
  ez j := (zprmX n p r).getD j 0
  tz := tabCb n p r

theorem envCb_tabOK : (envCb n p r).TabOK := envC_tabOK n p r

theorem tabCb_pw {j : ℕ} (hj : j < BW n p r) : tabCb n p r 0 j = 2 ^ j := AsmT.powL_get hj

theorem tabsb_ok (i : ℕ) : ColT.Tabs (CC i) (tabCb n p r) where
  pw j hj := tabCb_pw n p r (by change j < GtC.Ks (Prm.qQ n p) 1 at hj; unfold BW; omega)
  pwa j hj := tabCb_pw n p r (by change j < AngC.nS (Prm.bB n p) at hj; unfold BW; omega)
  are _ hs := AsmT.rreL_get hs
  aim _ hs := AsmT.rimL_get hs
  gre _ hs := AsmT.rreL_get hs
  gim _ hs := AsmT.rimL_get hs

theorem hpwXb (i : ℕ) :
    ∀ j ≤ Prm.qQ n p + 2 * r + CfB.bP r (Prm.bB n p), (FXb n p r i).tz 0 j = 2 ^ j :=
  fun _ hj => tabCb_pw n p r (by unfold BW; omega)

variable {n p r} in
theorem holds1b {i : ℕ} (hi : i < Prm.J n) : ι1.Holds (envCb n p r) (F1b n p r i) i where
  pn j := by
    show tnC n p r (4 * j + 1) i = (prmCB n p r i).getD j 0
    rw [tnC, ite_eq_right (show ¬ (4 * j + 1) % 2 = 0 by omega), ite_eq_left hi,
      ite_eq_left (show (4 * j + 1) % 4 = 1 by omega), show (4 * j + 1) / 4 = j by omega]
  pz j := by
    show tzCb n p r (4 * j + 1) i = (ColT.zprms (CC i)).getD j 0
    rw [tzCb, ite_eq_right (show ¬ (4 * j + 1) % 2 = 0 by omega), ite_eq_left hi,
      ite_eq_left (show (4 * j + 1) % 4 = 1 by omega), show (4 * j + 1) / 4 = j by omega]
  tn t x := by
    show tnC n p r (2 * t) x = 0
    rw [tnC, ite_eq_left (show (2 * t) % 2 = 0 by omega)]
  tz t x := by
    show tzCb n p r (2 * t) x = tabCb n p r t x
    rw [tzCb, ite_eq_left (show (2 * t) % 2 = 0 by omega), show 2 * t / 2 = t by omega]

variable {n p r} in
theorem holdsXb {i : ℕ} (hi : i < Prm.J n) : ιX.Holds (envCb n p r) (FXb n p r i) i where
  pn j := by
    show tnC n p r (4 * j + 3) i = (prmX n p r i).getD j 0
    rw [tnC, ite_eq_right (show ¬ (4 * j + 3) % 2 = 0 by omega), ite_eq_left hi,
      ite_eq_right (show ¬ (4 * j + 3) % 4 = 1 by omega), show (4 * j + 3) / 4 = j by omega]
  pz j := by
    show tzCb n p r (4 * j + 3) i = (zprmX n p r).getD j 0
    rw [tzCb, ite_eq_right (show ¬ (4 * j + 3) % 2 = 0 by omega), ite_eq_left hi,
      ite_eq_right (show ¬ (4 * j + 3) % 4 = 1 by omega), show (4 * j + 3) / 4 = j by omega]
  tn t x := by
    show tnC n p r (2 * t) x = 0
    rw [tnC, ite_eq_left (show (2 * t) % 2 = 0 by omega)]
  tz t x := by
    show tzCb n p r (2 * t) x = tabCb n p r t x
    rw [tzCb, ite_eq_left (show (2 * t) % 2 = 0 by omega), show 2 * t / 2 = t by omega]

theorem preLXb_eval (i : ℕ) :
    preLX.eval (FXb n p r i) [] =
      [XE.e (WireC.vxE n p r (WireC.WW n p r) i), XE.e (WireC.rhoE n p r i)] := rfl

theorem coef1Xb_eval (i : ℕ) :
    coef1X.eval (FXb n p r i) [] =
      CfB.Coef (CC i).W (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r) (WireT.wiR n p r)
        ((CC i).sP (WireC.oCo n p r i) 3) (ClW.oK (CC i) (WireC.oCo n p r i))
        ((CC i).K₁ + ClW.KR (Prm.qQ n p) (Prm.bB n p)) (ClW.oC1 (CC i) (WireC.oCo n p r i)) := by
  refine coefX_eval rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hpwXb n p r i) <;> intro _ <;> rfl

theorem coef2Xb_eval (i : ℕ) :
    coef2X.eval (FXb n p r i) [] =
      CfB.Coef (CC i).W (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r) (WireT.wiR n p r)
        ((CC i).sP (WireC.oCo n p r i) 9) (ClW.oK (CC i) (WireC.oCo n p r i) + 1)
        ((CC i).K₁ + ClW.KR (Prm.qQ n p) (Prm.bB n p))
        (ClW.oC2 (CC i) (Prm.qQ n p) (Prm.bB n p) (WireC.oCo n p r i)) := by
  refine coefX_eval rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hpwXb n p r i) <;> intro _ <;> rfl

theorem postLXb_eval (i : ℕ) : postLX.eval (FXb n p r i) [] = postLX.eval (FX n p r i) [] := by
  simp only [postLX, XP.eval, coef1Xb_eval, coef2Xb_eval, coef1X_eval, coef2X_eval]
  rfl

variable {n p r} in
/-- **The template of a level interprets to the block of the level** (cut environment). -/
theorem lvlCTb_eval {i : ℕ} (hi : i < Prm.J n) :
    lvlCT.eval (envCb n p r) [i] = WireC.blkW n p r (WireC.WW n p r) i := by
  have hC : ColT.colT.eval (F1b n p r i) [] =
      (CC i).Col (WireC.pq n p r) (WireC.pρ n p r i) (WireC.KMc n p r + 2) (WireC.pW n p r i)
        (WireC.pB n p r i) (WireC.oCo n p r i) :=
    ColT.colT_eval _ _ _ _ _ _ _ _ (tabsb_ok n p r i)
  have hC' : ColT.colT.eval (F1 n p r i) [] =
      (CC i).Col (WireC.pq n p r) (WireC.pρ n p r i) (WireC.KMc n p r + 2) (WireC.pW n p r i)
        (WireC.pB n p r i) (WireC.oCo n p r i) :=
    ColT.colT_eval _ _ _ _ _ _ _ _ (tabs_ok n p r i)
  rw [← lvlCT_eval (r := r) hi]
  simp only [lvlCT, XP.eval]
  rw [Inj.liftP_eval (holdsXb hi) preLX [], Inj.liftP_eval (holds1b hi) _ [],
    Inj.liftP_eval (holdsX hi) preLX [], Inj.liftP_eval (holds1 hi) _ [],
    Inj.liftP_eval (holdsXb hi) postLX [], Inj.liftP_eval (holdsX hi) postLX [], toXP_eval, toXP_eval,
    hC, hC', preLXb_eval, preLX_eval, postLXb_eval]

theorem envCb_tz0 {j : ℕ} (hj : j < BW n p r) : (envCb n p r).tz 0 j = 2 ^ j := tabCb_pw n p r hj

theorem preNTb_eval : (XT.e preNT).eval (envCb n p r) [] = XE.e (WireC.preN n p r) := by
  simp only [preNT, XT.eval, RE.eval, NE.eval, ZE.eval, List.nil_append, List.getD_cons_zero]
  unfold WireC.preN
  congr 1
  refine _root_.LinearQuerySynthesis.Refined.GenS.sumF_congr fun b hb => ?_
  rw [envCb_tz0 n p r (show b < BW n p r by change b < Prm.K₁ n p at hb; unfold BW; omega)]
  rfl

theorem preQTb_eval : (XT.e preQT).eval (envCb n p r) [] = XE.e (WireC.preQ n p r) := by
  simp only [preQT, XT.eval, RE.eval, NE.eval, ZE.eval]
  rw [show (envCb n p r).tz 0 ((envCb n p r).en 2) = 2 ^ (WireC.eScW n p r + 1) from
      envCb_tz0 n p r (j := WireC.eScW n p r + 1) (by unfold BW; omega),
    show (envCb n p r).tz 0 ((envCb n p r).en 3) = 2 ^ (Prm.qQ n p + WireC.K2w n p r + Prm.K₁ n p) from
      envCb_tz0 n p r (j := Prm.qQ n p + WireC.K2w n p r + Prm.K₁ n p) (by unfold BW WireC.eScW; omega)]
  rfl

theorem finETb_eval : (XT.e finET).eval (envCb n p r) [] = XE.e (WireC.finE n p r) := by
  simp only [finET, XT.eval, RE.eval, NE.eval, List.nil_append, List.getD_cons_zero]
  unfold WireC.finE
  congr 2
  refine _root_.LinearQuerySynthesis.Refined.GenS.sumF_congr fun x hx => ?_
  exact congrArg WExp.var (tnC_X n p r (j := 30) (show x < Prm.J n from hx))

/-- **The template of the column stage interprets to the program of the column stage** in the cut
environment. -/
theorem progCTb_eval : progCT.eval (envCb n p r) [] = WireC.progC n p r := by
  simp only [progCT, XP.eval, preNTb_eval, preQTb_eval, finETb_eval, List.nil_append]
  have e : (List.range (Prm.J n)).map (fun u => lvlCT.eval (envCb n p r) [u]) =
      (List.range (Prm.J n)).map (WireC.blkW n p r (WireC.WW n p r)) :=
    List.map_congr_left fun u hu => lvlCTb_eval (List.mem_range.mp hu)
  rw [show NE.eval (envCb n p r) [] (.prm 7) = Prm.J n from rfl, e, ← blksW_eq]
  rfl

/-- The counted template (shift `0`) has the same value. -/
theorem progCTb_val : (progCT.evalC (envCb n p r) 0 []).val = WireC.progC n p r := by
  rw [XP.evalC_val, progCTb_eval, GenS.map_xshift_zero]

theorem prmCB_length (i : ℕ) : (prmCB n p r i).length = 73 := by
  simp [prmCB, ColT.prms]

theorem prmX_length (i : ℕ) : (prmX n p r i).length = 31 := by
  simp [prmX]

/-- **Every table of the cut environment of index `≥ 290` is zero.** -/
theorem envCb_zero : ∀ t, 290 ≤ t → ∀ x, (envCb n p r).tz t x = 0 ∧ (envCb n p r).tn t x = 0 := by
  intro t ht x
  refine ⟨?_, ?_⟩
  · show tzCb n p r t x = 0
    unfold tzCb
    split_ifs with h1 h2 h3
    · rcases h : t / 2 with _ | _ | _ | _ | _ | k <;> first | omega | rfl
    · exact List.getD_eq_default _ _ (by simp [ColT.zprms]; omega)
    · exact List.getD_eq_default _ _ (by simp [zprmX]; omega)
    · rfl
  · show tnC n p r t x = 0
    unfold tnC
    split_ifs with h1 h2 h3
    · rfl
    · exact List.getD_eq_default _ _ (by rw [prmCB_length]; omega)
    · exact List.getD_eq_default _ _ (by rw [prmX_length]; omega)
    · rfl

end EnvCut

end WCT

end Refined

end LinearQuerySynthesis

