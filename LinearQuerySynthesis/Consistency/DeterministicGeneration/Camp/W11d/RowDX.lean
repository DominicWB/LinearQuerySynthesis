import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.LevDX
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowBX
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.LevDT
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.GenDecB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.Rel
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements

set_option autoImplicit false

/-!
# The template of the row stage `WireRD.progRD`

The row stage `WireRD.progRD` is `WireRB.progRB` with the bit-level decoder `LevD` for `LevB`, the
other entries word entries `YE.x`. Its template `progRDY: YP` is `WRowBT.progRBX` with the decoder
template `levDY` relocated (`relDD`, the view `dEnvD` of the decoder of level `i + 1`) and the word parts
embedded by `YP.ofXP`:

* `ROKD n p r E`: `ROKB` and the two tables of `DecOKD` per level (the size width `bS` at number table
 `6`, the pivot-count widths `bR (t_j)` at number table `5`, stride `L + 2`; both unread by `ROKB`);
* **`progRDY_eval`**: under `ROKD`, the template evaluates to `WireRD.progRD n p r`.

The word parts are read off `blkRBX_eval` and `progRBX_eval` (`List.append_inj`), not re-derived.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

namespace RowDY

open SLC Gen RT XC YC RelT WRowBT DecY

/-! ### The template -/

/--
 **The relocation of the decoder** of the current level (`relD`, and the two tables of
`DecOKD`: number `10` at table `6`, number table `4` at table `5`).
-/
def relDD : Rel :=
  ⟨1, fun j => if j < 10 then .tab (10 + j) (.lv 0) else if j = 10 then .tab 6 (.lv 0) else .lit 0,
    fun _ => .ofN (.lit 0),
    fun t a => if t = 0 then .tab 1 a
      else if t = 1 then .tab 2 (.add (.mul (.lv 0) l2N) a)
      else if t = 2 then .tab 3 (.add (.mul (.lv 0) l2N) a)
      else if t = 3 then .tab 4 (.add (.mul (.lv 0) l2N) a)
      else .tab 5 (.add (.mul (.lv 0) l2N) a),
    relD.tz⟩

/--  The four words of a level before the decoder (the first part of `blkRBX`). -/
def preRX : XP := .app (.one (.e vrT)) (.app (.one (.e mrT)) (.app (.one (.e arT)) (.one (.e qrT))))

/--  The row-word block and the selection word of a level (the last part of `blkRBX`). -/
def postRX : XP := .app rowRBX (.one (.e selT))

/-- **The block of the current level** (`WireRD.blkWD`). -/
def blkRDY : YP := .app (YP.ofXP preRX) (.app (YP.rel relDD levDY) (YP.ofXP postRX))

/--  The three words before the levels (the first part of `progRBX`). -/
def pre3X : XP :=
  .app (.one (.e (preNT pLbN)))
    (.app (.one (.e (preNT (.add pLbN k1N)))) (.one (.e (preNT (.add pLbN (.mul (.lit 2) k1N))))))

/-- **The template of the row stage with the Boolean-block decoder** (`WireRD.progRD`). -/
def progRDY : YP := .app (YP.ofXP pre3X) (.app (.loop jN blkRDY) (.one (.wd (.e finRT))))

/-! ### The environment -/

/--
 **The environment fits the row stage** `WireRD.progRD n p r`: `ROKB` and, per level, the size
width `bS` and the pivot-count widths `bR (t_j)` of its decoder.
-/
structure ROKD (n p r : ℕ) (E : Env) : Prop extends ROKB n p r E where
  hbS : ∀ i < Prm.J n, E.tn 6 i = (Dl n p r i).bS
  hbR : ∀ i < Prm.J n, ∀ j ≤ Prm.L n p,
    E.tn 5 (i * (Prm.L n p + 2) + j) = DecC.DPar.bR ((Dl n p r i).tt j)

/--  **The view of the decoder** of level `i + 1` (`dEnv` and the two tables of `DecOKD`). -/
def dEnvD (E : Env) (i : ℕ) : Env :=
  { en := fun j => if j < 10 then E.tn (10 + j) i else if j = 10 then E.tn 6 i else 0,
    tz := (dEnv E i).tz,
    tn := fun t y => if t = 0 then E.tn 1 y else if t = 1 then E.tn 2 (i * (E.en 2 + 2) + y)
      else if t = 2 then E.tn 3 (i * (E.en 2 + 2) + y) else if t = 3 then E.tn 4 (i * (E.en 2 + 2) + y)
      else E.tn 5 (i * (E.en 2 + 2) + y) }

/-- The blocks of the levels as a concatenation. -/
theorem blksWD_eq_flatten (n p r W : ℕ) :
    ∀ j, WireRD.blksWD n p r W j = ((List.range j).map (WireRD.blkWD n p r W)).flatten
  | 0 => rfl
  | j + 1 => by
    rw [WireRD.blksWD, blksWD_eq_flatten n p r W j, List.range_succ, List.map_append,
      List.flatten_append]
    simp

/-! ### The value -/

section Eval

variable {n p r : ℕ} {E : Env}

theorem relDD_view (i : ℕ) : relDD.View E [i] (dEnvD E i) :=
  { len := rfl
    pn := fun j c => by
      show (if j < 10 then NE.tab (10 + j) (.lv 0) else if j = 10 then NE.tab 6 (.lv 0) else NE.lit 0).eval
        E ([i] ++ c) = _
      simp only [dEnvD]
      split_ifs <;> rfl
    pz := fun _ _ => rfl
    tn := fun t a c => by
      show (if t = 0 then NE.tab 1 a else if t = 1 then NE.tab 2 (.add (.mul (.lv 0) l2N) a)
        else if t = 2 then NE.tab 3 (.add (.mul (.lv 0) l2N) a)
        else if t = 3 then NE.tab 4 (.add (.mul (.lv 0) l2N) a)
        else NE.tab 5 (.add (.mul (.lv 0) l2N) a)).eval E ([i] ++ c) = _
      simp only [dEnvD]
      split_ifs <;> rfl
    tz := fun t a c => (relD_view i).tz t a c }

theorem decOKD_dEnvD (hE : ROKD n p r E) {i : ℕ} (hi : i < Prm.J n) :
    DecOKD (Dl n p r i) (WireR.gB n p r i) (WireR.oDe n p r i) (dEnvD E i) :=
  have h := decOK_dEnv hE.toROKB hi
  { w1 := h.w1, s := h.s, L := h.L, m := h.m, es := h.es, epg := h.epg, eo := h.eo, nW := h.nW,
    oR0 := h.oR0, oFi := h.oFi, pw := h.pw, peu := h.peu, bn := h.bn, rt := h.rt, ca := h.ca, cm := h.cm,
    eu := h.eu, oRd := h.oRd, tt := h.tt, pdR := h.pdR
    bS := hE.hbS i hi
    bR := fun j hj => by
      show E.tn 5 (i * (E.en 2 + 2) + j) = _
      rw [hE.hL]
      exact hE.hbR i hi j hj }

/--  The words of a level around its decoder, read off `blkRBX_eval`. -/
theorem prePost_eval (hE : ROKB n p r E) {i : ℕ} (hi : i < Prm.J n) :
    preRX.eval E [i] = [XE.e (WireR.vrE n p r (WireRS.WWrS n p r) i), XE.e (WireR.mrE n p r i),
      XE.e (WireR.arE n p r i), XE.e (WireR.qrE n p r i)] ∧
    postRX.eval E [i] =
      WireRS.rowBS n p r (WireRS.WWrS n p r) i ++ [XE.e (WireR.selE n p r (WireRS.WWrS n p r) i)] := by
  have h := blkRBX_eval hE hi
  have e : blkRBX.eval E [i] =
      preRX.eval E [i] ++ ((XP.rel relD GenS.DecT.levBX).eval E [i] ++ postRX.eval E [i]) := rfl
  rw [e, levRX_eval hE hi, WireRB.blkWB] at h
  obtain ⟨h1, h2⟩ := List.append_inj h rfl
  exact ⟨h1, List.append_cancel_left h2⟩

/-- **The template of a level is the block `WireRD.blkWD` of the level.** -/
theorem blkRDY_eval (hE : ROKD n p r E) {i : ℕ} (hi : i < Prm.J n) :
    blkRDY.eval E [i] = WireRD.blkWD n p r (WireRS.WWrS n p r) i := by
  obtain ⟨h1, h2⟩ := prePost_eval hE.toROKB hi
  show (YP.ofXP preRX).eval E [i] ++ ((YP.rel relDD levDY).eval E [i] ++ (YP.ofXP postRX).eval E [i]) = _
  rw [YP.ofXP_eval, YP.ofXP_eval, h1, h2, YP.rel_eval_nil (relDD_view i),
    levDY_eval (decOKD_dEnvD hE hi), WireRD.blkWD]

/-- **The template emits the program of the row stage with the Boolean-block decoder.** -/
theorem progRDY_eval (hE : ROKD n p r E) : progRDY.eval E [] = WireRD.progRD n p r := by
  have hpre : pre3X.eval E [] =
      [XE.e (WireR.preN n p r), XE.e (WireR.preM n p r), XE.e (WireR.preA n p r)] := by
    have h := progRBX_eval hE.toROKB
    have e : progRBX.eval E [] =
        pre3X.eval E [] ++ ((XP.loop jN blkRBX).eval E [] ++ (XP.one (.e finRT)).eval E []) := rfl
    rw [e, WireRB.progRB] at h
    exact (List.append_inj h rfl).1
  show (YP.ofXP pre3X).eval E [] ++ ((YP.loop jN blkRDY).eval E [] ++ (YP.one (.wd (.e finRT))).eval E []) = _
  rw [YP.ofXP_eval, hpre]
  simp only [YP.eval, YT.eval, XT.eval, finRT_eval hE.toROKB, NE.eval, hE.hJ, List.nil_append,
    WireRD.progRD]
  rw [blksWD_eq_flatten, List.map_congr_left fun i hi => blkRDY_eval hE (List.mem_range.1 hi)]

end Eval

end RowDY

end YGen

end Refined

end LinearQuerySynthesis
