import LinearQuerySynthesis.Consistency.Generation.Camp.W1c.CoefT
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.CoefX
import LinearQuerySynthesis.Refined.GenTermS
import LinearQuerySynthesis.Refined.WireTerm
import LinearQuerySynthesis.Gen.Asm

set_option autoImplicit false

/-!
The let-program `WireT.progT n p r` of the terminal stage of the wire circuit
(`Refined/WireTerm.lean`) as one constant program template `WTermT.progTX` of
`Refined/GenTmpl.lean` (`RT.XP`), interpreted in an environment `envWT n p r` computed from
`(n, p, r)`:

* the four words before the block (`preWT`), the block `TmW.TermW` and the output word (`finWT`);
* the block: the terminal block of the package (`Gen.TermT.termT` with the matrix source
  `GenS.msR` of `Refined/GenTermS.lean`), as an extended template (`PE.toXP`) and relocated so that
  it reads only its own 61 numbers; the two phase residues (`kWT`); two relocated copies of the
  coefficient block (`CoefT.coefX`); the parities and the tag selection (`pWT`);
* `TOK n p r E`: the environment holds the 61 numbers of the terminal block, nine more numbers,
  the integers `wr, wi`, the tables of the terminal block and the powers `2^i` at table `5`;
* **`progTX_eval`**: under `TOK`, the template evaluates to `WireT.progT n p r`;
* `envWT`, `tOK_envWT`, **`progTX_eval_envWT`**: the environment from `(n, p, r)`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WTermT

open SLC SLC.WExp Gen RT XC RelT CoefT

/-! ### The terminal stage template

Parameter layout: numbers `0`–`60` (`TermT.prms`); `61`–`69` (`W - 1`, `K_M`, `n_T`, `d₀ + L - 1`,
`r`, `b`, `n_Term`, `K_R`, `n_B`); integers `wr, wi`; tables `0`–`4` (terminal block) and `5` (powers). -/

abbrev w1N : NE := .prm 61
abbrev kmN : NE := .prm 62
abbrev ntN : NE := .prm 63
abbrev oT : NE := .prm 33
abbrev k1N : NE := .prm 11
abbrev qqN : NE := .prm 6
abbrev bbN : NE := .prm 10
abbrev ntmN : NE := .prm 67

/-- The power `2^x` (table `5`). -/
abbrev pw5 (x : NE) : ZE := .tab 5 x

/-- `geZ W e`. -/
def geW (e : RE) : RE := .add (.cst (zk 1)) (.sar e w1N)

/-- `Prm.eqW W x y`. -/
def eqWT (x y : RE) : RE := .mul (geW (.sub x y)) (geW (.sub y x))

/-- **The words before the block** (`WireT.preW`, loop variable `0`). -/
def preWT : RE :=
  .ite .eq (.lv 0) (.lit 0) (geW (.sub (.cst (.ofN (.prm 64))) (.var (.add kmN (.lit 4))))) <|
  .ite .eq (.lv 0) (.lit 1) (.mul (.var ntN) (.var (.add kmN (.lit 4)))) <|
  .ite .eq (.lv 0) (.lit 2) (.sumF k1N (.mul (.cst (pw5 (.lv 1))) (.var (.add (.add kmN (.lit 5)) (.lv 1))))) <|
  .add (.mul (.var (.add ntN (.lit 1))) (.cst (pw5 (.prm 5))))
    (.add (.var (.add kmN (.lit 3))) (.mul (.cst (pw5 qqN)) (.var (.add ntN (.lit 2)))))

/-- **The relocation of the terminal block**: its 61 numbers and its tables. -/
def relT : Rel :=
  ⟨0, fun i => if i < 61 then .prm i else .lit 0, fun _ => .ofN (.lit 0), fun _ _ => .lit 0,
    fun t a => .tab t a⟩

/-- **The terminal block** of the package, relocated. -/
def termX : XP := XP.rel relT (PE.toXP (TermT.termT GenS.msR))

/-- **The phase residues** (`TmW.kE`, loop variable `0`). -/
def kWT : RE :=
  .ite .eq (.lv 0) (.lit 0)
    (.mul (.mul (.var (.add oT (.lit 6))) (.var (.add (.add oT (.prm 52)) (.lit 5)))) (.var (.prm 41)))
    (.mul (.mul (.var (.add oT (.lit 6))) (.var (.add (.add oT (.prm 55)) (.lit 4)))) (.var (.prm 42)))

/-- The start `oC1` of the first coefficient block. -/
abbrev oc1N : NE := .add (.add oT ntmN) (.lit 2)

/-- The start `oC2` of the second coefficient block. -/
abbrev oc2N : NE := .add oc1N (.prm 69)

/-- The start `oPW` of the parities. -/
abbrev opwN : NE := .add oc2N (.prm 69)

/-- The relocation of a coefficient block, its numbers `ps`. -/
def relC (ps : List NE) : Rel := ⟨0, lN ps, lZ [.prm 0, .prm 1], fun _ _ => .lit 0, fun _ a => .tab 5 a⟩

/-- The numbers of a coefficient block from its record words `pd`, `pk` and its start `o`. -/
def psC (pd pk o : NE) : List NE :=
  [w1N, qqN, .prm 65, bbN, .prm 13, .prm 66, pd, pk, .add k1N (.prm 68), o]

/-- **The first coefficient block.** -/
def coef1X : XP :=
  XP.rel (relC (psC (.add (.add oT (.prm 52)) (.lit 1)) (.add oT ntmN) oc1N)) coefX

/-- **The second coefficient block.** -/
def coef2X : XP :=
  XP.rel (relC (psC (.add (.add oT (.prm 55)) (.lit 1)) (.add (.add oT ntmN) (.lit 1)) oc2N)) coefX

/-- `TPar.bitDot pv p K` (the sum at loop variable `1`). -/
def bitDotT (pv p K : NE) : RE := .sumE K (.mul (bitT (.var pv) (.lv 1)) (.var (.add p (.lv 1))))

/-- The parity word `CfB.pP q β o'` of the coefficient block at `o'`. -/
abbrev ppN (o' : NE) : NE :=
  .add (.add (.add (.add o' (.add qqN (.lit 13))) (.mul (.lit 7) bbN)) (.lit 6)) (.lit 8)

/-- **The parities and the tag selection** (`TmW.pW`, loop variable `0`). -/
def pWT : RE :=
  let q1 : NE := .add qqN (.lit 1)
  .ite .eq (.lv 0) (.lit 0)
    (.add (.add (.add (.add (bitDotT (.add (.add oT (.prm 52)) (.lit 2)) (.lit 0) k1N)
      (bitDotT (.add oT (.prm 52)) k1N q1))
      (bitDotT (.add (.add oT (.prm 52)) (.lit 1)) (.add k1N q1) q1))
      (bitDotT (.add oT ntmN) (.add (.add k1N q1) q1) bbN))
      (.var (ppN oc1N))) <|
  .ite .eq (.lv 0) (.lit 1)
    (.add (.add (.add (bitDotT (.add oT (.prm 55)) k1N q1)
      (bitDotT (.add (.add oT (.prm 55)) (.lit 1)) (.add k1N q1) q1))
      (bitDotT (.add (.add oT ntmN) (.lit 1)) (.add (.add k1N q1) q1) bbN))
      (.var (ppN oc2N))) <|
  .mul (eqWT (.var (.prm 31)) (.cst (zk 0)))
    (.add (.mul (eqWT (.var (.prm 32)) (.cst (zk 0))) (.var opwN))
      (.mul (eqWT (.var (.prm 32)) (.cst (zk 1))) (.var (.add opwN (.lit 1)))))

/-- **The block** (`TmW.TermW`). -/
def blkTX : XP :=
  .app (.app (.app (.app termX (.ofFn (.lit 2) (.e kWT))) coef1X) coef2X) (.ofFn (.lit 3) (.e pWT))

/-- **The output word** (`WireT.finW`). -/
def finWT : RE := .mul (.mul (.var kmN) (.var ntN)) (.var (.add opwN (.lit 2)))

/-- **The template of the terminal stage.** -/
def progTX : XP := .app (.ofFn (.lit 4) (.e preWT)) (.app blkTX (.one (.e finWT)))

/-! ### The environment -/

section Env

variable (n p r : ℕ)

/-- The numbers of the terminal block of the stage. -/
abbrev prmsT : List ℕ :=
  TermT.prms (WireT.T n p r) (WireT.pr n p r) (WireT.KMt n p r + 1) (WireT.KMt n p r + 2)
    (WireT.oTm n p r) 1 (2 * (WireT.dT n * WireT.dT n)) (WireT.mB n p r)

/-- The bound of the powers read by the stage. -/
abbrev bdT : ℕ := WireT.eSc n p + 2 * r + CfB.bP r (Prm.bB n p)

/-- **The environment fits the terminal stage** `WireT.progT n p r`. -/
structure TOK (E : Env) : Prop where
  hT : ∀ i < 61, E.en i = (prmsT n p r).getD i 0
  hw : E.en 61 = WireT.WT n p r - 1
  hKM : E.en 62 = WireT.KMt n p r
  hnT : E.en 63 = WireT.nT n p r
  hDL : E.en 64 = WireT.dT n + Prm.L n p - 1
  hr : E.en 65 = r
  hb : E.en 66 = CfB.bP r (Prm.bB n p)
  hnTm : E.en 67 = (WireT.T n p r).nTerm
  hKR : E.en 68 = WireT.KRq n p
  hnB : E.en 69 = CfB.nB (Prm.qQ n p) (Prm.bB n p)
  hwr : E.ez 0 = WireT.wrR n p r
  hwi : E.ez 1 = WireT.wiR n p r
  htabs : TermT.Tabs (WireT.T n p r) E.tz
  hpw : ∀ i ≤ bdT n p r, E.tz 5 i = 2 ^ i

theorem prmsT_length : (prmsT n p r).length = 61 := rfl

end Env

/-! ### The value -/

section Eval

variable {n p r : ℕ} {E : Env} (hE : TOK n p r E)
include hE

theorem en5 : E.en 5 = WireT.eSc n p := hE.hT 5 (by norm_num)
theorem en6 : E.en 6 = Prm.qQ n p := hE.hT 6 (by norm_num)
theorem en10 : E.en 10 = Prm.bB n p := hE.hT 10 (by norm_num)
theorem en11 : E.en 11 = Prm.K₁ n p := hE.hT 11 (by norm_num)
theorem en13 : E.en 13 = Prm.Kh n p := hE.hT 13 (by norm_num)
theorem en31 : E.en 31 = WireT.KMt n p r + 1 := hE.hT 31 (by norm_num)
theorem en32 : E.en 32 = WireT.KMt n p r + 2 := hE.hT 32 (by norm_num)
theorem en33 : E.en 33 = WireT.oTm n p r := hE.hT 33 (by norm_num)
theorem en41 : E.en 41 = (WireT.T n p r).pIdx ((WireT.T n p r).oA1 (WireT.oTm n p r)) :=
  hE.hT 41 (by norm_num)
theorem en42 : E.en 42 = (WireT.T n p r).pIdx ((WireT.T n p r).oA2 (WireT.oTm n p r)) :=
  hE.hT 42 (by norm_num)
theorem en52 : E.en 52 = (WireT.T n p r).oS1 := hE.hT 52 (by norm_num)
theorem en55 : E.en 55 = (WireT.T n p r).oS2 := hE.hT 55 (by norm_num)

theorem pw5_eq {i : ℕ} (hi : i ≤ bdT n p r) : E.tz 5 i = 2 ^ i := hE.hpw i hi

theorem preWT_eval (u : ℕ) : preWT.eval E [u] = WireT.preW n p r u := by
  have hs : (XC.sumF (Prm.K₁ n p) fun i => mul (cst (E.tz 5 i)) (var (WireT.KMt n p r + 5 + i))) =
      XC.sumF (Prm.K₁ n p) fun i => mul (cst (2 ^ i)) (var (WireT.KMt n p r + 5 + i)) :=
    _root_.LinearQuerySynthesis.Refined.GenS.sumF_congr fun i hi => by rw [pw5_eq hE (by unfold bdT WireT.eSc; omega)]
  have h1 : E.tz 5 (WireT.eSc n p) = 2 ^ WireT.eSc n p := pw5_eq hE (by unfold bdT; omega)
  have h2 : E.tz 5 (Prm.qQ n p) = 2 ^ Prm.qQ n p := pw5_eq hE (by unfold bdT WireT.eSc; omega)
  simp only [preWT, geW, RE.eval, NE.eval, ZE.eval, Cmp.sel_eq, List.getD_cons_zero,
    List.getD_cons_succ, List.cons_append, List.nil_append, hE.hw, hE.hKM, hE.hnT, hE.hDL, en5 hE,
    en6 hE, en11 hE, h1, h2, hs, Nat.cast_one, WireT.preW, geZ]

theorem termX_eval : termX.eval E [] =
    ((WireT.T n p r).Term (WireT.pr n p r) (WireT.KMt n p r + 1) (WireT.KMt n p r + 2)
      (WireT.msrc n p r) (WireT.oTm n p r)).map XE.e := by
  have hV : relT.View E [] (TermT.env (WireT.T n p r) (WireT.pr n p r) (WireT.KMt n p r + 1)
      (WireT.KMt n p r + 2) (WireT.oTm n p r) 1 (2 * (WireT.dT n * WireT.dT n)) (WireT.mB n p r) E.tz) :=
    { len := rfl
      pn := fun i c => by
        show (if i < 61 then NE.prm i else NE.lit 0).eval E c = (prmsT n p r).getD i 0
        split_ifs with h
        · exact hE.hT i h
        · exact (List.getD_eq_default _ _ (by rw [prmsT_length]; omega)).symm
      pz := fun _ _ => rfl
      tn := fun _ _ _ => rfl
      tz := fun _ _ _ => rfl }
  have hm : GenS.msRF (2 * (WireT.dT n * WireT.dT n)) (WireT.mB n p r) = WireT.msrc n p r := by
    funext u
    have e : 2 * (WireT.dT n * WireT.dT n) / 2 = WireT.dT n * WireT.dT n := by omega
    unfold GenS.msRF WireT.msrc
    rw [e]
  rw [termX, XP.rel_eval_nil hV, PE.toXP_eval, TermT.termT_eval _ _ _ _ _ _ _ _ _ GenS.msR
    (GenS.msRF (2 * (WireT.dT n * WireT.dT n)) (WireT.mB n p r)) (GenS.msR_eval _ _ _ _ _ _ _ _ _)
    hE.htabs, hm]

theorem kWT_eval (u : ℕ) : kWT.eval E [u] = TmW.kE (WireT.T n p r) (WireT.oTm n p r) u := by
  simp only [kWT, RE.eval, NE.eval, Cmp.sel_eq, List.getD_cons_zero, en33 hE, en52 hE, en55 hE,
    en41 hE, en42 hE, TmW.kE]

/-- The environment of a coefficient block: its numbers, `wr, wi` and the powers. -/
def envCo (lp : List ℕ) (lz : List ℤ) (t5 : ℕ → ℤ) : Env :=
  { en := fun i => lp.getD i 0, ez := fun i => lz.getD i 0, tz := fun _ x => t5 x }

theorem coefOK_envCo {pd pk o : ℕ} :
    CoefOK (WireT.T n p r).W (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r)
      (WireT.wiR n p r) pd pk ((WireT.T n p r).K₁ + TmW.KR (Prm.qQ n p) (Prm.bB n p)) o
      (envCo [WireT.WT n p r - 1, Prm.qQ n p, r, Prm.bB n p, Prm.Kh n p, CfB.bP r (Prm.bB n p), pd, pk,
        (WireT.T n p r).K₁ + TmW.KR (Prm.qQ n p) (Prm.bB n p), o] [WireT.wrR n p r, WireT.wiR n p r]
        (E.tz 5)) :=
  { hw := rfl, hq := rfl, hr := rfl, hβ := rfl, hKh := rfl, hb := rfl, hpd := rfl, hpk := rfl,
    hpm := rfl, ho := rfl, hwr := rfl, hwi := rfl,
    hpw := fun i hi => pw5_eq hE (by unfold bdT WireT.eSc; omega) }

theorem relC_view {ps : List NE} {pd pk o : ℕ}
    (hp : ps.map (fun a => a.eval E []) = [WireT.WT n p r - 1, Prm.qQ n p, r, Prm.bB n p, Prm.Kh n p,
      CfB.bP r (Prm.bB n p), pd, pk, (WireT.T n p r).K₁ + TmW.KR (Prm.qQ n p) (Prm.bB n p), o])
    (hc : ∀ a ∈ ps, ∀ c, a.eval E c = a.eval E []) :
    (relC ps).View E [] (envCo [WireT.WT n p r - 1, Prm.qQ n p, r, Prm.bB n p, Prm.Kh n p,
      CfB.bP r (Prm.bB n p), pd, pk, (WireT.T n p r).K₁ + TmW.KR (Prm.qQ n p) (Prm.bB n p), o]
      [WireT.wrR n p r, WireT.wiR n p r] (E.tz 5)) :=
  { len := rfl
    pn := fun i c => by
      refine lN_eval ?_ i
      rw [← hp]
      exact List.map_congr_left fun a ha => hc a ha c
    pz := fun i c => lZ_eval (by simp only [List.map_cons, List.map_nil, ZE.eval, hE.hwr, hE.hwi]) i
    tn := fun _ _ _ => rfl
    tz := fun _ _ _ => rfl }

theorem coef1X_eval : coef1X.eval E [] =
    CfB.Coef (WireT.T n p r).W (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r)
      (WireT.wiR n p r) (WireT.oTm n p r + (WireT.T n p r).oS1 + 1)
      (TmW.oK (WireT.T n p r) (WireT.oTm n p r))
      ((WireT.T n p r).K₁ + TmW.KR (Prm.qQ n p) (Prm.bB n p))
      (TmW.oC1 (WireT.T n p r) (WireT.oTm n p r)) := by
  have hV := relC_view hE (ps := psC (.add (.add oT (.prm 52)) (.lit 1)) (.add oT ntmN) oc1N)
    (pd := WireT.oTm n p r + (WireT.T n p r).oS1 + 1) (pk := TmW.oK (WireT.T n p r) (WireT.oTm n p r))
    (o := TmW.oC1 (WireT.T n p r) (WireT.oTm n p r))
    (by simp only [psC, List.map_cons, List.map_nil, NE.eval, hE.hw, en6 hE, hE.hr, en10 hE, en13 hE,
          hE.hb, en33 hE, en52 hE, hE.hnTm, en11 hE, hE.hKR]; rfl)
    (by simp only [psC, List.mem_cons, List.not_mem_nil, or_false]
        rintro a (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) c <;> rfl)
  rw [coef1X, XP.rel_eval_nil hV, coefX_eval (coefOK_envCo hE)]

theorem coef2X_eval : coef2X.eval E [] =
    CfB.Coef (WireT.T n p r).W (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r)
      (WireT.wiR n p r) (WireT.oTm n p r + (WireT.T n p r).oS2 + 1)
      (TmW.oK (WireT.T n p r) (WireT.oTm n p r) + 1)
      ((WireT.T n p r).K₁ + TmW.KR (Prm.qQ n p) (Prm.bB n p))
      (TmW.oC2 (WireT.T n p r) (Prm.qQ n p) (Prm.bB n p) (WireT.oTm n p r)) := by
  have hV := relC_view hE
    (ps := psC (.add (.add oT (.prm 55)) (.lit 1)) (.add (.add oT ntmN) (.lit 1)) oc2N)
    (pd := WireT.oTm n p r + (WireT.T n p r).oS2 + 1)
    (pk := TmW.oK (WireT.T n p r) (WireT.oTm n p r) + 1)
    (o := TmW.oC2 (WireT.T n p r) (Prm.qQ n p) (Prm.bB n p) (WireT.oTm n p r))
    (by simp only [psC, List.map_cons, List.map_nil, NE.eval, hE.hw, en6 hE, hE.hr, en10 hE, en13 hE,
          hE.hb, en33 hE, en55 hE, hE.hnTm, en11 hE, hE.hKR, hE.hnB]; rfl)
    (by simp only [psC, List.mem_cons, List.not_mem_nil, or_false]
        rintro a (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) c <;> rfl)
  rw [coef2X, XP.rel_eval_nil hV, coefX_eval (coefOK_envCo hE)]

theorem pWT_eval (u : ℕ) : pWT.eval E [u] =
    TmW.pW (WireT.T n p r) (Prm.qQ n p) (Prm.bB n p) (WireT.KMt n p r + 1) (WireT.KMt n p r + 2)
      (WireT.oTm n p r) u := by
  simp only [pWT, bitDotT, bitT, eqWT, geW, RE.eval, NE.eval, ZE.eval, Cmp.sel_eq,
    List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append, hE.hw, en6 hE,
    en10 hE, en11 hE, en31 hE, en32 hE, en33 hE, en52 hE, en55 hE, hE.hnTm, hE.hnB, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, TmW.pW, TmC.TPar.bitDot, TmC.TPar.bitE, Prm.eqW, geZ]
  rfl

theorem finWT_eval : finWT.eval E [] = WireT.finW n p r := by
  simp only [finWT, RE.eval, NE.eval, hE.hKM, hE.hnT, en33 hE, hE.hnTm, hE.hnB, WireT.finW]

/-- **The template emits the program of the terminal stage.** -/
theorem progTX_eval : progTX.eval E [] = WireT.progT n p r := by
  simp only [progTX, blkTX, XP.eval, XT.eval, NE.eval, List.nil_append, termX_eval hE,
    coef1X_eval hE, coef2X_eval hE, finWT_eval hE, WireT.progT, WireT.blkT, TmW.TermW]
  rw [ofFn_eq_range 4 (fun u => XE.e (WireT.preW n p r u)),
    ofFn_eq_range 2 (fun u => XE.e (TmW.kE (WireT.T n p r) (WireT.oTm n p r) u)),
    ofFn_eq_range 3 (fun u => XE.e (TmW.pW (WireT.T n p r) (Prm.qQ n p) (Prm.bB n p)
      (WireT.KMt n p r + 1) (WireT.KMt n p r + 2) (WireT.oTm n p r) u))]
  simp only [preWT_eval hE, kWT_eval hE, pWT_eval hE]

/-- The counted evaluation emits the program of the terminal stage, shifted by `c`. -/
theorem progTX_evalC_val (c : ℕ) :
    (progTX.evalC E c []).val = (WireT.progT n p r).map (XE.shift c) := by
  rw [XP.evalC_val, progTX_eval hE]

end Eval

/-! ### The environment from `(n, p, r)` -/

section EnvWT

variable (n p r : ℕ)

/-- The nine further numbers of the stage. -/
def prmsW : List ℕ :=
  [WireT.WT n p r - 1, WireT.KMt n p r, WireT.nT n p r, WireT.dT n + Prm.L n p - 1, r,
    CfB.bP r (Prm.bB n p), (WireT.T n p r).nTerm, WireT.KRq n p, CfB.nB (Prm.qQ n p) (Prm.bB n p)]

/-- **The environment of the terminal stage**, computed from `(n, p, r)`: the numbers, the
integers `wr, wi`, the tables of the terminal block and the powers `2^i`, `i ≤ bdT`, at table `5`. -/
def envWT : Env :=
  { en := fun i => (prmsT n p r ++ prmsW n p r).getD i 0,
    ez := fun i => [WireT.wrR n p r, WireT.wiR n p r].getD i 0,
    tz := AsmT.termTabs (WireT.T n p r) fun i => (AsmT.powL (bdT n p r + 1)).getD i 0 }

theorem tOK_envWT : TOK n p r (envWT n p r) :=
  { hT := fun i hi => List.getD_append _ _ _ _ (by rw [prmsT_length]; exact hi)
    hw := rfl, hKM := rfl, hnT := rfl, hDL := rfl, hr := rfl, hb := rfl, hnTm := rfl, hKR := rfl,
    hnB := rfl, hwr := rfl, hwi := rfl
    htabs := AsmT.termTabs_ok _ _
    hpw := fun i hi => AsmT.powL_get (by omega) }

/-- **The template of the terminal stage in the environment from `(n, p, r)`.** -/
theorem progTX_eval_envWT : progTX.eval (envWT n p r) [] = WireT.progT n p r :=
  progTX_eval (tOK_envWT n p r)

end EnvWT

end WTermT

end Refined

end LinearQuerySynthesis

