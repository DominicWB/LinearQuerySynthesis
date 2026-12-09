import LinearQuerySynthesis.Consistency.Generation.Camp.W1c.CoefT
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.CoefX
import LinearQuerySynthesis.Refined.GenDec
import LinearQuerySynthesis.Refined.WireRowP
import LinearQuerySynthesis.Gen.RowT

set_option autoImplicit false

/-!
The let-program `WireR.progR n p r` of the row stage of the wire circuit (`Refined/WireRowP.lean`)
as one constant program template `WRowT.progRX` of `Refined/GenTmpl.lean` (`RT.XP`):

* the three words before the levels (`preNT`), a loop over the levels `i < J` of the block
  `blkRX` (the four words before the decoder, the decoder `GenS.DecT.levX` relocated, the row-word
  block, the selection word) and the output word (`finRT`);
* the row-word block `RwW.RowW`: the template `Gen.RowT.rowT` of the package relocated, the zero
  word, two relocated copies of the coefficient block (`CoefT.coefX`) and the two parities;
* `ROK n p r E`: the environment holds the level-independent numbers, the integers `wr, wi`, the
  tables of the blocks, and one table per number of a level (indexed by the level);
* **`progRX_eval`**: under `ROK`, the template evaluates to `WireR.progR n p r`.

The relocated blocks of level `i` read the environment `E` through views: `dEnv E i` for the
decoder (`DecOK`), `RowT.env` for the row-word block, `cEnv E b i` for the coefficient blocks.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WRowT

open SLC SLC.WExp Gen RT XC RelT CoefT

section Params

variable (n p r : ℕ)

/-- The decoder of level `i + 1` at the word length of the stage. -/
abbrev Dl (i : ℕ) : DecC.DPar := AddrR.dP n p (WireR.WWr n p r) i

/-- The row-word block of level `i + 1` at the word length of the stage. -/
abbrev Rl (i : ℕ) : RwC.RPar := WireR.rP n p r (WireR.WWr n p r) i

/-- The numbers of the decoder of level `i + 1` (`DecOK`). -/
def decNums (i : ℕ) : List ℕ :=
  [WireR.WWr n p r - 1, (Dl n p r i).s, (Dl n p r i).L, (Dl n p r i).m, (Dl n p r i).es,
    WireR.gB n p r i, WireR.oDe n p r i, (Dl n p r i).nW, (Dl n p r i).oR0 (WireR.oDe n p r i),
    (Dl n p r i).oFi (WireR.oDe n p r i)]

/-- The numbers of the row-word block of level `i + 1` (`RowT.prms`). -/
abbrev rowNums (i : ℕ) : List ℕ :=
  RowT.prms (Rl n p r i) (WireR.pq n p r i) ((Dl n p r i).pSd (WireR.oDe n p r i))
    ((Dl n p r i).oU (WireR.oDe n p r i)) ((Dl n p r i).pOk (WireR.oDe n p r i)) (WireR.oRw n p r i)

/-- The numbers of the first coefficient block of level `i + 1` (`CoefOK`). -/
def c1Nums (i : ℕ) : List ℕ :=
  [(Rl n p r i).W - 1, Prm.qQ n p, r, Prm.bB n p, Prm.Kh n p, CfB.bP r (Prm.bB n p),
    WireR.oRw n p r i + (Rl n p r i).oD + 3, RwW.oK (Rl n p r i) (WireR.oRw n p r i),
    (Rl n p r i).K₁ + RwW.KR (Prm.qQ n p) (Prm.bB n p), RwW.oC1 (Rl n p r i) (WireR.oRw n p r i)]

/-- The numbers of the second coefficient block of level `i + 1`. -/
def c2Nums (i : ℕ) : List ℕ :=
  [(Rl n p r i).W - 1, Prm.qQ n p, r, Prm.bB n p, Prm.Kh n p, CfB.bP r (Prm.bB n p),
    WireR.oRw n p r i + (Rl n p r i).oD + 6, RwW.oK (Rl n p r i) (WireR.oRw n p r i),
    (Rl n p r i).K₁ + RwW.KR (Prm.qQ n p) (Prm.bB n p),
    RwW.oC2 (Rl n p r i) (Prm.qQ n p) (Prm.bB n p) (WireR.oRw n p r i)]

/-- The numbers of the words of level `i + 1` around the decoder and the row-word block. -/
def blkNums (i : ℕ) : List ℕ :=
  [AddrC.kL n i - 1, WireR.oc n p r i, AddrC.kL n i, WireR.oRw n p r i + (Rl n p r i).oD,
    RwW.oPW (Rl n p r i) (Prm.qQ n p) (Prm.bB n p) (WireR.oRw n p r i),
    RwW.oC1 (Rl n p r i) (WireR.oRw n p r i),
    RwW.oC2 (Rl n p r i) (Prm.qQ n p) (Prm.bB n p) (WireR.oRw n p r i), WireR.pSel n p r i]

/-- The bound of the powers read by the stage. -/
abbrev bdR : ℕ :=
  Prm.qQ n p + WireR.K2r n p r + Prm.K₁ n p + 2 * r + CfB.bP r (Prm.bB n p) + Prm.L n p +
    estar (Prm.L n p) + 1

end Params

/-! ### The row-stage template

Parameter layout: numbers `0`–`12` (`W - 1, J, L, K₁, K_M, n_in, c_WB, q + K₂ + K₁, q, β`, and the
strides of `bn`, `ca`, `cm`); integer tables `0` (powers), `1`–`3` (row-word block), `4`–`8`
(`2^{e_{u+1}}`, `rt`, `bn`, `ca`, `cm` of the decoders); number tables `0` (`mg`), `1` (`e_{u+1}`),
`2`–`4` (decoder rounds), and `10 + j`, `20 + j`, `70 + j`, `80 + j`, `90 + j` (per-level decoder,
row-word, coefficient-block, and level-word parameters). -/

abbrev w1N : NE := .prm 0
abbrev jN : NE := .prm 1
abbrev lLN : NE := .prm 2
abbrev k1N : NE := .prm 3
abbrev kmN : NE := .prm 4
abbrev ninN : NE := .prm 5
abbrev qqN : NE := .prm 8
abbrev bbN : NE := .prm 9

/-- Number `k` of the current level (loop variable `0`). -/
abbrev tb (k : ℕ) : NE := .tab k (.lv 0)

/-- `geZ W e`. -/
def geW (e : RE) : RE := .add (.cst (zk 1)) (.sar e w1N)

/-- `eqE W x y`. -/
def eqWT (x y : RE) : RE := .add (.cst (zk 1)) (.sar (.mul (.sub x y) (.sub y x)) w1N)

/-- `WireP.fldE o K₁` (the sum at loop variable `0`). -/
def preNT (o : NE) : RE := .sumF k1N (.mul (.cst (.tab 0 (.lv 0))) (.var (.add o (.lv 0))))

/-- The first bit word `K_M + 4` of the label word. -/
abbrev pLbN : NE := .add kmN (.lit 4)

/-- `WireR.vrE`. -/
def vrT : RE :=
  .mul (geW (.sub (.cst (.ofN lLN)) (.var (.add ninN (.lit 1)))))
    (geW (.sub (.cst (.ofN (tb 90))) (.var (.add ninN (.lit 2)))))

/-- `WireR.mrE`. -/
def mrT : RE := .mul (.var (tb 91)) (.var (.add ninN (.lit 1)))

/-- `WireR.arE`. -/
def arT : RE := .mul (.var (tb 91)) (.var (.add ninN (.lit 2)))

/-- `WireR.qrE`. -/
def qrT : RE :=
  .add (.mul (.cst (.ofN (.prm 6)))
      (.add (.mul (.var (.add (tb 91) (.lit 1))) (.cst (.ofN (tb 92)))) (.var (.add (tb 91) (.lit 2)))))
    (.mul (.cst (zk 2)) (.add (.var (.add kmN (.lit 3))) (.mul (.cst (.tab 0 (.prm 7))) (.var ninN))))

/-- `WireR.selE`. -/
def selT : RE :=
  .mul (.mul (eqWT (.var (.add kmN (.lit 1))) (.cst (.ofN (.add (.lv 0) (.lit 1))))) (.var (tb 91)))
    (.add (.mul (eqWT (.var (.add kmN (.lit 2))) (.cst (zk 2))) (.var (tb 94)))
      (.mul (eqWT (.var (.add kmN (.lit 2))) (.cst (zk 3))) (.var (.add (tb 94) (.lit 1)))))

/-- `TPar.bitDot pv p K` (the sum at loop variable `2`). -/
def bdotR (pv p K : NE) : RE := .sumE K (.mul (bitT (.var pv) (.lv 2)) (.var (.add p (.lv 2))))

/-- `CfB.pP q β o'`. -/
abbrev ppR (o' : NE) : NE :=
  .add (.add (.add (.add o' (.add qqN (.lit 13))) (.mul (.lit 7) bbN)) (.lit 6)) (.lit 8)

/-- **The parities of the row-word block** (`RwW.parE`, loop variable `1`). -/
def parRT : RE :=
  let q1 : NE := .add qqN (.lit 1)
  .ite .eq (.lv 1) (.lit 0)
    (.add (.add (.add (bdotR (tb 93) (.lit 0) k1N) (bdotR (.add (tb 93) (.lit 1)) k1N q1))
      (bdotR (.add (tb 93) (.lit 3)) (.add k1N q1) q1)) (.var (ppR (tb 95))))
    (.add (.add (bdotR (.add (tb 93) (.lit 4)) k1N q1) (bdotR (.add (tb 93) (.lit 6)) (.add k1N q1) q1))
      (.var (ppR (tb 96))))

/-- The stride `L + 2` of the tables of the rounds. -/
abbrev l2N : NE := .add lLN (.lit 2)

/-- **The relocation of the decoder** of the current level. -/
def relD : Rel :=
  ⟨1, fun j => if j < 10 then .tab (10 + j) (.lv 0) else .lit 0, fun _ => .ofN (.lit 0),
    fun t a => if t = 0 then .tab 1 a
      else if t = 1 then .tab 2 (.add (.mul (.lv 0) l2N) a)
      else if t = 2 then .tab 3 (.add (.mul (.lv 0) l2N) a)
      else .tab 4 (.add (.mul (.lv 0) l2N) a),
    fun t a => if t = 0 then .tab 0 a
      else if t = 1 then .tab 4 a
      else if t = 2 then .tab 6 (.add (.mul (.lv 0) (.prm 10)) a)
      else if t = 3 then .tab 5 a
      else if t = 4 then .tab 7 (.add (.mul (.lv 0) (.prm 11)) a)
      else .tab 8 (.add (.mul (.lv 0) (.prm 12)) a)⟩

/-- **The relocation of the row-word block** of the current level. -/
def relR : Rel :=
  ⟨1, fun j => if j < 47 then .tab (20 + j) (.lv 0) else .lit 0, fun _ => .ofN (.lit 0),
    fun _ a => .tab 0 a, fun t a => .tab (1 + t) a⟩

/-- **The relocation of a coefficient block** of the current level, its numbers at `b + j`. -/
def relCo (b : ℕ) : Rel :=
  ⟨1, fun j => if j < 10 then .tab (b + j) (.lv 0) else .lit 0,
    fun j => if j < 2 then .prm j else .ofN (.lit 0), fun _ _ => .lit 0, fun _ a => .tab 0 a⟩

/-- **The row-word block** (`RwW.RowW`) of the current level. -/
def rowRX : XP :=
  .app (.app (.app (.app (XP.rel relR (PE.toXP RowT.rowT)) (.one (.e (.cst (zk 0)))))
    (XP.rel (relCo 70) coefX)) (XP.rel (relCo 80) coefX)) (.ofFn (.lit 2) (.e parRT))

/-- **The block of the current level** (`WireR.blkW`). -/
def blkRX : XP :=
  .app (.app (.one (.e vrT)) (.app (.one (.e mrT)) (.app (.one (.e arT)) (.one (.e qrT)))))
    (.app (XP.rel relD GenS.DecT.levX) (.app rowRX (.one (.e selT))))

/-- **The output word** (`WireR.finE`). -/
def finRT : RE := .mul (.var kmN) (.sumF jN (.var (.tab 97 (.lv 0))))

/-- **The template of the row stage.** -/
def progRX : XP :=
  .app (.app (.one (.e (preNT pLbN)))
      (.app (.one (.e (preNT (.add pLbN k1N)))) (.one (.e (preNT (.add pLbN (.mul (.lit 2) k1N)))))))
    (.app (.loop jN blkRX) (.one (.e finRT)))

/-! ### The environment -/

/-- **The environment fits the row stage** `WireR.progR n p r`. -/
structure ROK (n p r : ℕ) (E : Env) : Prop where
  h0 : E.en 0 = WireR.WWr n p r - 1
  hJ : E.en 1 = Prm.J n
  hL : E.en 2 = Prm.L n p
  hK : E.en 3 = Prm.K₁ n p
  hKM : E.en 4 = WireR.KMr n p r
  hnIn : E.en 5 = WireR.nIn n p r
  hcW : E.en 6 = WireR.cWBw n p r
  hqe : E.en 7 = Prm.qQ n p + WireR.K2r n p r + Prm.K₁ n p
  hq : E.en 8 = Prm.qQ n p
  hb : E.en 9 = Prm.bB n p
  hwr : E.ez 0 = WireT.wrR n p r
  hwi : E.ez 1 = WireT.wiR n p r
  hpw : ∀ x ≤ bdR n p r, E.tz 0 x = 2 ^ x
  hrow : ∀ i, RowT.Tabs (Rl n p r i) (fun t x => E.tz (1 + t) x)
  hpeu : ∀ u < Prm.L n p, E.tz 4 u = 2 ^ Refined.eu (Prm.L n p) (u + 1)
  hrt : ∀ u < fieldDeg n, ∀ v < fieldDeg n, ∀ h < fieldDeg n,
    E.tz 5 ((u * fieldDeg n + v) * fieldDeg n + h) = GFB.rt n u v h
  hbn : ∀ i < Prm.J n, ∀ u < Prm.L n p, ∀ h < fieldDeg n, ∀ j < (Dl n p r i).s,
    E.tz 6 (i * E.en 10 + ((u * fieldDeg n + h) * (Dl n p r i).s + j)) = (Dl n p r i).bn u h j
  hca : ∀ i < Prm.J n, ∀ j < (Dl n p r i).s, ∀ k < (Dl n p r i).s + 1, ∀ h < fieldDeg n,
    E.tz 7 (i * E.en 11 + ((j * ((Dl n p r i).s + 1) + k) * fieldDeg n + h)) = (Dl n p r i).ca j k h
  hcm : ∀ i < Prm.J n, ∀ j < (Dl n p r i).s, ∀ b < (Dl n p r i).s + 1, ∀ v < fieldDeg n,
    ∀ h < fieldDeg n, E.tz 8 (i * E.en 12 +
      (((j * ((Dl n p r i).s + 1) + b) * fieldDeg n + v) * fieldDeg n + h)) = (Dl n p r i).cm j b v h
  hmg : ∀ x, E.tn 0 x = (RowT.mgL (Rl n p r 0)).getD x 0
  heu : ∀ u < Prm.L n p, E.tn 1 u = Refined.eu (Prm.L n p) (u + 1)
  hoRd : ∀ i < Prm.J n, ∀ j ≤ Prm.L n p + 1, E.tn 2 (i * (Prm.L n p + 2) + j) = (Dl n p r i).oRd j
  htt : ∀ i < Prm.J n, ∀ j ≤ Prm.L n p, E.tn 3 (i * (Prm.L n p + 2) + j) = (Dl n p r i).tt j
  hpdR : ∀ i < Prm.J n, ∀ j ≤ Prm.L n p + 1,
    E.tn 4 (i * (Prm.L n p + 2) + j) = (Dl n p r i).pdR (WireR.oDe n p r i) j
  hdec : ∀ i < Prm.J n, ∀ j < 10, E.tn (10 + j) i = (decNums n p r i).getD j 0
  hrn : ∀ i < Prm.J n, ∀ j < 47, E.tn (20 + j) i = (rowNums n p r i).getD j 0
  hc1 : ∀ i < Prm.J n, ∀ j < 10, E.tn (70 + j) i = (c1Nums n p r i).getD j 0
  hc2 : ∀ i < Prm.J n, ∀ j < 10, E.tn (80 + j) i = (c2Nums n p r i).getD j 0
  hbk : ∀ i < Prm.J n, ∀ j < 8, E.tn (90 + j) i = (blkNums n p r i).getD j 0

/-- **The view of the decoder** of level `i + 1`. -/
def dEnv (E : Env) (i : ℕ) : Env :=
  { en := fun j => if j < 10 then E.tn (10 + j) i else 0,
    tz := fun t y => if t = 0 then E.tz 0 y else if t = 1 then E.tz 4 y
      else if t = 2 then E.tz 6 (i * E.en 10 + y) else if t = 3 then E.tz 5 y
      else if t = 4 then E.tz 7 (i * E.en 11 + y) else E.tz 8 (i * E.en 12 + y),
    tn := fun t y => if t = 0 then E.tn 1 y else if t = 1 then E.tn 2 (i * (E.en 2 + 2) + y)
      else if t = 2 then E.tn 3 (i * (E.en 2 + 2) + y) else E.tn 4 (i * (E.en 2 + 2) + y) }

/-- **The view of a coefficient block** of level `i + 1`, its numbers at `b + j`. -/
def cEnv (E : Env) (b i : ℕ) : Env :=
  { en := fun j => if j < 10 then E.tn (b + j) i else 0,
    ez := fun j => if j < 2 then E.ez j else 0, tz := fun _ y => E.tz 0 y }

/-- The blocks of the levels as a concatenation. -/
theorem blksW_eq_flatten (n p r W : ℕ) :
    ∀ j, WireR.blksW n p r W j = ((List.range j).map (WireR.blkW n p r W)).flatten
  | 0 => rfl
  | j + 1 => by
    rw [WireR.blksW, blksW_eq_flatten n p r W j, List.range_succ, List.map_append,
      List.flatten_append]
    simp

/-! ### The value -/

section Eval

variable {n p r : ℕ} {E : Env} (hE : ROK n p r E)
include hE

omit hE in
theorem relD_view (i : ℕ) : relD.View E [i] (dEnv E i) :=
  { len := rfl
    pn := fun j c => by
      show (if j < 10 then NE.tab (10 + j) (.lv 0) else NE.lit 0).eval E ([i] ++ c) = _
      simp only [dEnv]
      split_ifs <;> rfl
    pz := fun _ _ => rfl
    tn := fun t a c => by
      show (if t = 0 then NE.tab 1 a else if t = 1 then NE.tab 2 (.add (.mul (.lv 0) l2N) a)
        else if t = 2 then NE.tab 3 (.add (.mul (.lv 0) l2N) a)
        else NE.tab 4 (.add (.mul (.lv 0) l2N) a)).eval E ([i] ++ c) = _
      simp only [dEnv]
      split_ifs <;> rfl
    tz := fun t a c => by
      show (if t = 0 then ZE.tab 0 a else if t = 1 then ZE.tab 4 a
        else if t = 2 then ZE.tab 6 (.add (.mul (.lv 0) (.prm 10)) a) else if t = 3 then ZE.tab 5 a
        else if t = 4 then ZE.tab 7 (.add (.mul (.lv 0) (.prm 11)) a)
        else ZE.tab 8 (.add (.mul (.lv 0) (.prm 12)) a)).eval E ([i] ++ c) = _
      simp only [dEnv]
      split_ifs <;> rfl }

theorem decOK_dEnv {i : ℕ} (hi : i < Prm.J n) :
    GenS.DecT.DecOK (Dl n p r i) (WireR.gB n p r i) (WireR.oDe n p r i) (dEnv E i) :=
  { w1 := hE.hdec i hi 0 (by norm_num)
    s := hE.hdec i hi 1 (by norm_num)
    L := hE.hdec i hi 2 (by norm_num)
    m := hE.hdec i hi 3 (by norm_num)
    es := hE.hdec i hi 4 (by norm_num)
    epg := hE.hdec i hi 5 (by norm_num)
    eo := hE.hdec i hi 6 (by norm_num)
    nW := hE.hdec i hi 7 (by norm_num)
    oR0 := hE.hdec i hi 8 (by norm_num)
    oFi := hE.hdec i hi 9 (by norm_num)
    pw := fun x hx => hE.hpw x (by
      have : (Dl n p r i).L + (Dl n p r i).es + 1 = Prm.L n p + estar (Prm.L n p) + 1 := rfl
      unfold bdR; omega)
    peu := fun u hu => hE.hpeu u hu
    bn := fun u hu h hh j hj => hE.hbn i hi u hu h hh j hj
    rt := fun u hu v hv h hh => hE.hrt u hu v hv h hh
    ca := fun j hj k hk h hh => hE.hca i hi j hj k hk h hh
    cm := fun j hj b hb v hv h hh => hE.hcm i hi j hj b hb v hv h hh
    eu := fun u hu => hE.heu u hu
    oRd := fun j hj => by
      show E.tn 2 (i * (E.en 2 + 2) + j) = _
      rw [hE.hL]; exact hE.hoRd i hi j hj
    tt := fun j hj => by
      show E.tn 3 (i * (E.en 2 + 2) + j) = _
      rw [hE.hL]; exact hE.htt i hi j hj
    pdR := fun j hj => by
      show E.tn 4 (i * (E.en 2 + 2) + j) = _
      rw [hE.hL]; exact hE.hpdR i hi j hj }

theorem levRX_eval {i : ℕ} (hi : i < Prm.J n) : (XP.rel relD GenS.DecT.levX).eval E [i] =
    ((Dl n p r i).Lev (WireR.gB n p r i) (WireR.oDe n p r i)).map XE.e := by
  rw [XP.rel_eval_nil (relD_view i), GenS.DecT.levX_eval (decOK_dEnv hE hi)]

theorem rowT_relX_eval {i : ℕ} (hi : i < Prm.J n) : (XP.rel relR (PE.toXP RowT.rowT)).eval E [i] =
    ((Rl n p r i).Row (WireR.pq n p r i) ((Dl n p r i).pSd (WireR.oDe n p r i))
      ((Dl n p r i).oU (WireR.oDe n p r i)) ((Dl n p r i).pOk (WireR.oDe n p r i))
      (WireR.oRw n p r i)).map XE.e := by
  have hV : relR.View E [i] (RowT.env (Rl n p r i) (WireR.pq n p r i)
      ((Dl n p r i).pSd (WireR.oDe n p r i)) ((Dl n p r i).oU (WireR.oDe n p r i))
      ((Dl n p r i).pOk (WireR.oDe n p r i)) (WireR.oRw n p r i) (fun t x => E.tz (1 + t) x)) :=
    { len := rfl
      pn := fun j c => by
        show (if j < 47 then NE.tab (20 + j) (.lv 0) else NE.lit 0).eval E ([i] ++ c) =
          (rowNums n p r i).getD j 0
        split_ifs with h
        · exact hE.hrn i hi j h
        · exact (List.getD_eq_default _ _ (by show 47 ≤ j; omega)).symm
      pz := fun _ _ => rfl
      tn := fun _ a c => hE.hmg (a.eval E ([i] ++ c))
      tz := fun _ _ _ => rfl }
  rw [XP.rel_eval_nil hV, PE.toXP_eval, RowT.rowT_eval _ _ _ _ _ _ _ (hE.hrow i)]

omit hE in
theorem relCo_view (b i : ℕ) : (relCo b).View E [i] (cEnv E b i) :=
  { len := rfl
    pn := fun j c => by
      show (if j < 10 then NE.tab (b + j) (.lv 0) else NE.lit 0).eval E ([i] ++ c) = _
      simp only [cEnv]
      split_ifs <;> rfl
    pz := fun j c => by
      show (if j < 2 then ZE.prm j else ZE.ofN (.lit 0)).eval E ([i] ++ c) = _
      simp only [cEnv]
      split_ifs <;> rfl
    tn := fun _ _ _ => rfl
    tz := fun _ _ _ => rfl }

theorem coefOK_c1 {i : ℕ} (hi : i < Prm.J n) :
    CoefOK (Rl n p r i).W (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r)
      (WireT.wiR n p r) (WireR.oRw n p r i + (Rl n p r i).oD + 3)
      (RwW.oK (Rl n p r i) (WireR.oRw n p r i)) ((Rl n p r i).K₁ + RwW.KR (Prm.qQ n p) (Prm.bB n p))
      (RwW.oC1 (Rl n p r i) (WireR.oRw n p r i)) (cEnv E 70 i) :=
  { hw := hE.hc1 i hi 0 (by norm_num), hq := hE.hc1 i hi 1 (by norm_num),
    hr := hE.hc1 i hi 2 (by norm_num), hβ := hE.hc1 i hi 3 (by norm_num),
    hKh := hE.hc1 i hi 4 (by norm_num), hb := hE.hc1 i hi 5 (by norm_num),
    hpd := hE.hc1 i hi 6 (by norm_num), hpk := hE.hc1 i hi 7 (by norm_num),
    hpm := hE.hc1 i hi 8 (by norm_num), ho := hE.hc1 i hi 9 (by norm_num),
    hwr := hE.hwr, hwi := hE.hwi,
    hpw := fun x hx => hE.hpw x (by unfold bdR; omega) }

theorem coefOK_c2 {i : ℕ} (hi : i < Prm.J n) :
    CoefOK (Rl n p r i).W (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r)
      (WireT.wiR n p r) (WireR.oRw n p r i + (Rl n p r i).oD + 6)
      (RwW.oK (Rl n p r i) (WireR.oRw n p r i)) ((Rl n p r i).K₁ + RwW.KR (Prm.qQ n p) (Prm.bB n p))
      (RwW.oC2 (Rl n p r i) (Prm.qQ n p) (Prm.bB n p) (WireR.oRw n p r i)) (cEnv E 80 i) :=
  { hw := hE.hc2 i hi 0 (by norm_num), hq := hE.hc2 i hi 1 (by norm_num),
    hr := hE.hc2 i hi 2 (by norm_num), hβ := hE.hc2 i hi 3 (by norm_num),
    hKh := hE.hc2 i hi 4 (by norm_num), hb := hE.hc2 i hi 5 (by norm_num),
    hpd := hE.hc2 i hi 6 (by norm_num), hpk := hE.hc2 i hi 7 (by norm_num),
    hpm := hE.hc2 i hi 8 (by norm_num), ho := hE.hc2 i hi 9 (by norm_num),
    hwr := hE.hwr, hwi := hE.hwi,
    hpw := fun x hx => hE.hpw x (by unfold bdR; omega) }

theorem bk {i : ℕ} (hi : i < Prm.J n) (j : ℕ) (hj : j < 8) :
    E.tn (90 + j) i = (blkNums n p r i).getD j 0 := hE.hbk i hi j hj

theorem parRT_eval {i : ℕ} (hi : i < Prm.J n) (u : ℕ) : parRT.eval E [i, u] =
    RwW.parE (Rl n p r i) (Prm.qQ n p) (Prm.bB n p) (WireR.oRw n p r i) u := by
  have e3 : E.tn 93 i = WireR.oRw n p r i + (Rl n p r i).oD := bk hE hi 3 (by norm_num)
  have e5 : E.tn 95 i = RwW.oC1 (Rl n p r i) (WireR.oRw n p r i) := bk hE hi 5 (by norm_num)
  have e6 : E.tn 96 i = RwW.oC2 (Rl n p r i) (Prm.qQ n p) (Prm.bB n p) (WireR.oRw n p r i) :=
    bk hE hi 6 (by norm_num)
  simp only [parRT, bdotR, bitT, RE.eval, NE.eval, ZE.eval, Cmp.sel_eq, List.getD_cons_zero,
    List.getD_cons_succ, List.cons_append, List.nil_append, hE.hK, hE.hq, hE.hb, e3, e5, e6,
    Nat.cast_ofNat, RwW.parE, TmC.TPar.bitDot, TmC.TPar.bitE]
  rfl

theorem rowRX_eval {i : ℕ} (hi : i < Prm.J n) : rowRX.eval E [i] =
    WireR.rowB n p r (WireR.WWr n p r) i := by
  simp only [rowRX, XP.eval, XT.eval, RE.eval, ZE.eval, NE.eval, rowT_relX_eval hE hi,
    XP.rel_eval_nil (relCo_view 70 i), XP.rel_eval_nil (relCo_view 80 i),
    coefX_eval (coefOK_c1 hE hi), coefX_eval (coefOK_c2 hE hi), Nat.cast_zero, List.cons_append,
    List.nil_append, WireR.rowB, RwW.RowW]
  rw [ofFn_eq_range 2 (fun u => XE.e (RwW.parE (Rl n p r i) (Prm.qQ n p) (Prm.bB n p)
    (WireR.oRw n p r i) u))]
  simp only [parRT_eval hE hi]

theorem blkRX_eval {i : ℕ} (hi : i < Prm.J n) : blkRX.eval E [i] =
    WireR.blkW n p r (WireR.WWr n p r) i := by
  have e0 : E.tn 90 i = AddrC.kL n i - 1 := bk hE hi 0 (by norm_num)
  have e1 : E.tn 91 i = WireR.oc n p r i := bk hE hi 1 (by norm_num)
  have e2 : E.tn 92 i = AddrC.kL n i := bk hE hi 2 (by norm_num)
  have e4 : E.tn 94 i = RwW.oPW (Rl n p r i) (Prm.qQ n p) (Prm.bB n p) (WireR.oRw n p r i) :=
    bk hE hi 4 (by norm_num)
  simp only [blkRX, XP.eval, XT.eval, levRX_eval hE hi, rowRX_eval hE hi, vrT, mrT, arT, qrT, selT,
    geW, eqWT, RE.eval, NE.eval, ZE.eval, List.getD_cons_zero, hE.h0, hE.hL, hE.hKM, hE.hnIn,
    hE.hcW, hE.hqe, e0, e1, e2, e4, hE.hpw _ (show Prm.qQ n p + WireR.K2r n p r + Prm.K₁ n p ≤
      bdR n p r by unfold bdR; omega), Nat.cast_one, Nat.cast_ofNat, List.singleton_append,
    WireR.blkW, WireR.vrE, WireR.mrE, WireR.arE, WireR.qrE, WireR.selE, WireR.kd2, WireR.kd3,
    eqE, geZ]

theorem finRT_eval : finRT.eval E [] = WireR.finE n p r := by
  have hs : (XC.sumF (Prm.J n) fun i => var (E.tn 97 i)) =
      XC.sumF (Prm.J n) fun i => var (WireR.pSel n p r i) :=
    _root_.LinearQuerySynthesis.Refined.GenS.sumF_congr fun i hi => by rw [bk hE hi 7 (by norm_num)]; rfl
  simp only [finRT, RE.eval, NE.eval, List.nil_append, List.getD_cons_zero, hE.hKM, hE.hJ, hs,
    WireR.finE]

theorem preNT_eval (o : NE) (ov : ℕ) (ho : ∀ c, o.eval E c = ov) :
    (preNT o).eval E [] = WireP.fldE ov (Prm.K₁ n p) := by
  simp only [preNT, RE.eval, NE.eval, ZE.eval, List.nil_append, List.getD_cons_zero, hE.hK, ho,
    WireP.fldE]
  exact _root_.LinearQuerySynthesis.Refined.GenS.sumF_congr fun x hx => by rw [hE.hpw x (by unfold bdR; omega)]

/-- **The template emits the program of the row stage.** -/
theorem progRX_eval : progRX.eval E [] = WireR.progR n p r := by
  have h1 := preNT_eval hE pLbN (WireR.pLb n p r) fun c => by simp only [NE.eval, hE.hKM]
  have h2 := preNT_eval hE (.add pLbN k1N) (WireR.pMb n p r) fun c => by
    simp only [NE.eval, hE.hKM, hE.hK]
  have h3 := preNT_eval hE (.add pLbN (.mul (.lit 2) k1N)) (WireR.pAb n p r) fun c => by
    simp only [NE.eval, hE.hKM, hE.hK]
  simp only [progRX, XP.eval, XT.eval, h1, h2, h3, finRT_eval hE, NE.eval, hE.hJ, List.nil_append,
    List.cons_append, WireR.progR, WireR.preN, WireR.preM, WireR.preA]
  rw [blksW_eq_flatten, List.map_congr_left fun i hi => blkRX_eval hE (List.mem_range.1 hi)]

/-- The counted evaluation emits the program of the row stage, shifted by `c`. -/
theorem progRX_evalC_val (c : ℕ) :
    (progRX.evalC E c []).val = (WireR.progR n p r).map (XE.shift c) := by
  rw [XP.evalC_val, progRX_eval hE]

end Eval

end WRowT

end Refined

end LinearQuerySynthesis

