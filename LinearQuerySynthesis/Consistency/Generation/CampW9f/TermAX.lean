import LinearQuerySynthesis.Consistency.Generation.CampW9f.CoefAX
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.Rel
import LinearQuerySynthesis.Refined.GenTermS
import LinearQuerySynthesis.Gen.TermV

set_option autoImplicit false

/-!
# The template of the terminal stage `WireTA.progTA`

* the four words before the block (`preWA`), one entry each;
* the prefix of the terminal block: the package's template `TermT.preP GenS.msR` (`Gen/TermT.lean`), as an
 extended template (`PE.toXP`, `Rel.lean`) relocated to read only its 61 numbers (`relTA`);
* two amplitude-coefficient blocks `CfAT.coefAX` (`CoefAX.lean`);
* the three parity / tag-selection words `TmA.pW`, one entry each; the output word `finWA`.

`TOKA n p r E`: numbers `0`–`60` are `TermT.prms` of the stage's terminal parameters, numbers `61`–`69` are
`WTA - 1, K_M, n_T, d₀ + L - 1, r, oC1, oC2, K₁ + K_R, oPW`, integer table `0` holds `2^j` for
`j ≤ e_Sc + 2r`. `envTA n p r` is such an environment (cut: one finite table, no natural tables).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WTA9

open SLC SLC.WExp Gen RT XC RelT CfT CfAT

/-! ### The template -/

abbrev w1N : NE := .prm 61
abbrev kmN : NE := .prm 62
abbrev ntN : NE := .prm 63
abbrev oT : NE := .prm 33
abbrev k1N : NE := .prm 11
abbrev qqN : NE := .prm 6

/-- `2^x` (table `0`). -/
abbrev pw0 (x : NE) : ZE := .tab 0 x

/-- **The words before the block** (`WireTA.preWA`). -/
def preW0 : RE := geZR w1N (.sub (.cst (.ofN (.prm 64))) (.var (.add kmN (.lit 4))))
def preW1 : RE := .mul (.var ntN) (.var (.add kmN (.lit 4)))
def preW2 : RE := .sumF k1N (.mul (.cst (pw0 (.lv 0))) (.var (.add (.add kmN (.lit 5)) (.lv 0))))
def preW3 : RE :=
  .add (.mul (.var (.add ntN (.lit 1))) (.cst (pw0 (.prm 5))))
    (.add (.var (.add kmN (.lit 3))) (.mul (.cst (pw0 qqN)) (.var (.add ntN (.lit 2)))))

/-- **The relocation of the prefix**: its 61 numbers, its tables. -/
def relTA : Rel :=
  ⟨0, fun i => if i < 61 then .prm i else .lit 0, fun _ => .ofN (.lit 0), fun _ _ => .lit 0,
    fun t a => .tab t a⟩

/-- **The prefix of the terminal block** (the package's template), relocated. -/
def preTX : XP := XP.rel relTA (PE.toXP (TermT.preP GenS.msR))

/-- The two coefficient blocks. -/
def coef1X : XP :=
  coefAX 0 w1N qqN (.prm 65) (.prm 13) (.add (.add oT (.prm 52)) (.lit 1)) (.add (.add oT (.prm 52)) (.lit 3))
    (.add (.add oT (.prm 52)) (.lit 4)) (.prm 68) (.prm 66)
def coef2X : XP :=
  coefAX 0 w1N qqN (.prm 65) (.prm 13) (.add (.add oT (.prm 55)) (.lit 1)) (.add (.add oT (.prm 55)) (.lit 2))
    (.add (.add oT (.prm 55)) (.lit 3)) (.prm 68) (.prm 67)

/-- `TPar.bitDot pv p K` (the sum at depth `0`). -/
def bdT (pv p K : NE) : RE := .sumE K (.mul (bitR (.var pv) (.lv 0)) (.var (.add p (.lv 0))))

/-- `Prm.eqW W x y`. -/
def eqWT (x y : RE) : RE := .mul (geZR w1N (.sub x y)) (geZR w1N (.sub y x))

/-- The parity word `CfA.pP q o'`. -/
abbrev ppN (o' : NE) : NE := opj o' qqN 21

/-- **The parities and the tag selection** (`TmA.pW`). -/
def pW0 : RE :=
  let q1 : NE := .add qqN (.lit 1)
  .add (.add (.add (bdT (.add (.add oT (.prm 52)) (.lit 2)) (.lit 0) k1N) (bdT (.add oT (.prm 52)) k1N q1))
    (bdT (.add (.add oT (.prm 52)) (.lit 1)) (.add k1N q1) q1)) (.var (ppN (.prm 66)))
def pW1 : RE :=
  let q1 : NE := .add qqN (.lit 1)
  .add (.add (bdT (.add oT (.prm 55)) k1N q1) (bdT (.add (.add oT (.prm 55)) (.lit 1)) (.add k1N q1) q1))
    (.var (ppN (.prm 67)))
def pW2 : RE :=
  .mul (eqWT (.var (.prm 31)) (cR 0))
    (.add (.mul (eqWT (.var (.prm 32)) (cR 0)) (.var (.prm 69)))
      (.mul (eqWT (.var (.prm 32)) (cR 1)) (.var (.add (.prm 69) (.lit 1)))))

/-- **The block** (`TmA.TermA`). -/
def blkTAX : XP :=
  .app preTX (.app coef1X (.app coef2X (.app (.one (.e pW0)) (.app (.one (.e pW1)) (.one (.e pW2))))))

/-- **The output word** (`WireTA.finWA`). -/
def finWT : RE := .mul (.mul (.var kmN) (.var ntN)) (.var (.add (.prm 69) (.lit 2)))

/--  **The template of the terminal stage.** -/
def progTAX : XP :=
  .app (.one (.e preW0)) <| .app (.one (.e preW1)) <| .app (.one (.e preW2)) <| .app (.one (.e preW3)) <|
  .app blkTAX (.one (.e finWT))

/-! ### The environment -/

section Env

variable (n p r : ℕ)

/-- The numbers of the prefix of the terminal block. -/
abbrev prmsT : List ℕ :=
  TermT.prms (WireTA.T n p r) (WireT.pr n p r) (WireT.KMt n p r + 1) (WireT.KMt n p r + 2)
    (WireT.oTm n p r) 1 (2 * (WireT.dT n * WireT.dT n)) (WireT.mB n p r)

theorem prmsT_length : (prmsT n p r).length = 61 := rfl

/-- The nine further numbers of the stage. -/
def prmsW : List ℕ :=
  [WireTA.WTA n p r - 1, WireT.KMt n p r, WireT.nT n p r, WireT.dT n + Prm.L n p - 1, r,
    TmA.oC1 (WireTA.T n p r) (WireT.oTm n p r),
    TmA.oC2 (WireTA.T n p r) (Prm.qQ n p) (WireT.oTm n p r),
    (WireTA.T n p r).K₁ + TmW.KR (Prm.qQ n p) (Prm.bB n p),
    TmA.oPW (WireTA.T n p r) (Prm.qQ n p) (WireT.oTm n p r)]

/-- The bound of the powers read by the stage. -/
abbrev bdP : ℕ := WireT.eSc n p + 2 * r

/--  **The environment fits the terminal stage.** -/
structure TOKA (E : Env) : Prop where
  hT : ∀ i < 61, E.en i = (prmsT n p r).getD i 0
  hW : ∀ i < 9, E.en (61 + i) = (prmsW n p r).getD i 0
  hpw : ∀ j ≤ bdP n p r, E.tz 0 j = 2 ^ j

/--
 **The environment of the terminal stage** from `(n, p, r)`: the 70 numbers and the powers `2^j`,
`j ≤ e_Sc + 2r`, at integer table `0`; every other table is zero.
-/
def envTA : Env :=
  { en := fun i => (prmsT n p r ++ prmsW n p r).getD i 0,
    tz := fun t j => if t = 0 ∧ j ≤ bdP n p r then 2 ^ j else 0 }

theorem tOK_envTA : TOKA n p r (envTA n p r) where
  hT i hi := List.getD_append _ _ _ _ (by rw [prmsT_length]; exact hi)
  hW i hi := by
    show (prmsT n p r ++ prmsW n p r).getD (61 + i) 0 = _
    rw [List.getD_append_right _ _ _ _ (by rw [prmsT_length]; omega), prmsT_length,
      Nat.add_sub_cancel_left]
  hpw j hj := by simp only [envTA, true_and, hj, ↓reduceIte]

theorem envTA_tabOK : (envTA n p r).TabOK := fun _ _ => le_rfl

theorem envTA_zero : ∀ t, 1 ≤ t → ∀ i, (envTA n p r).tz t i = 0 ∧ (envTA n p r).tn t i = 0 :=
  fun t ht _ => ⟨by simp only [envTA]; split_ifs with h <;> first | rfl | omega, rfl⟩

end Env

/-! ### The value -/

theorem ofFn4 {α : Type} (f : ℕ → α) : List.ofFn (fun u : Fin 4 => f u) = [f 0, f 1, f 2, f 3] := rfl
theorem ofFn3 {α : Type} (f : ℕ → α) : List.ofFn (fun u : Fin 3 => f u) = [f 0, f 1, f 2] := rfl

section Eval

variable {n p r : ℕ} {E : Env} (hE : TOKA n p r E)
include hE

theorem enW (i : ℕ) (hi : i < 9) : E.en (61 + i) = (prmsW n p r).getD i 0 := hE.hW i hi

theorem e5 : E.en 5 = WireT.eSc n p := hE.hT 5 (by norm_num)
theorem e6 : E.en 6 = Prm.qQ n p := hE.hT 6 (by norm_num)
theorem e11 : E.en 11 = Prm.K₁ n p := hE.hT 11 (by norm_num)
theorem e13 : E.en 13 = Prm.Kh n p := hE.hT 13 (by norm_num)
theorem e31 : E.en 31 = WireT.KMt n p r + 1 := hE.hT 31 (by norm_num)
theorem e32 : E.en 32 = WireT.KMt n p r + 2 := hE.hT 32 (by norm_num)
theorem e33 : E.en 33 = WireT.oTm n p r := hE.hT 33 (by norm_num)
theorem e52 : E.en 52 = (WireTA.T n p r).oS1 := hE.hT 52 (by norm_num)
theorem e55 : E.en 55 = (WireTA.T n p r).oS2 := hE.hT 55 (by norm_num)
theorem e61 : E.en 61 = WireTA.WTA n p r - 1 := hE.hW 0 (by norm_num)
theorem e62 : E.en 62 = WireT.KMt n p r := hE.hW 1 (by norm_num)
theorem e63 : E.en 63 = WireT.nT n p r := hE.hW 2 (by norm_num)
theorem e64 : E.en 64 = WireT.dT n + Prm.L n p - 1 := hE.hW 3 (by norm_num)
theorem e65 : E.en 65 = r := hE.hW 4 (by norm_num)
theorem e66 : E.en 66 = TmA.oC1 (WireTA.T n p r) (WireT.oTm n p r) := hE.hW 5 (by norm_num)
theorem e67 : E.en 67 = TmA.oC2 (WireTA.T n p r) (Prm.qQ n p) (WireT.oTm n p r) := hE.hW 6 (by norm_num)
theorem e68 : E.en 68 = (WireTA.T n p r).K₁ + TmW.KR (Prm.qQ n p) (Prm.bB n p) := hE.hW 7 (by norm_num)
theorem e69 : E.en 69 = TmA.oPW (WireTA.T n p r) (Prm.qQ n p) (WireT.oTm n p r) := hE.hW 8 (by norm_num)

theorem hw1N (c : List ℕ) : w1N.eval E c = WireTA.WTA n p r - 1 := e61 hE

theorem pw_eq {j : ℕ} (hj : j ≤ bdP n p r) : E.tz 0 j = 2 ^ j := hE.hpw j hj

theorem preW_eval :
    [(XT.e preW0).eval E [], (XT.e preW1).eval E [], (XT.e preW2).eval E [], (XT.e preW3).eval E []] =
      List.ofFn (fun u : Fin 4 => XE.e (WireTA.preWA n p r u)) := by
  have hs : (XC.sumF (Prm.K₁ n p) fun i => mul (cst (E.tz 0 i)) (var (WireT.KMt n p r + 5 + i))) =
      XC.sumF (Prm.K₁ n p) fun i => mul (cst (2 ^ i)) (var (WireT.KMt n p r + 5 + i)) :=
    _root_.LinearQuerySynthesis.Refined.GenS.sumF_congr fun i hi => by rw [pw_eq hE (by unfold bdP WireT.eSc; omega)]
  have h1 : E.tz 0 (WireT.eSc n p) = 2 ^ WireT.eSc n p := pw_eq hE (by unfold bdP; omega)
  have h2 : E.tz 0 (Prm.qQ n p) = 2 ^ Prm.qQ n p := pw_eq hE (by unfold bdP WireT.eSc; omega)
  rw [ofFn4 (fun u => XE.e (WireTA.preWA n p r u))]
  simp only [preW0, preW1, preW2, preW3, geZR_eval (hw1N hE), XT.eval, RE.eval, NE.eval, ZE.eval,
    List.getD_cons_zero, List.nil_append, e5 hE, e6 hE, e11 hE, e62 hE, e63 hE, e64 hE, h1, h2, hs,
    WireTA.preWA]
  norm_num

theorem preTX_eval : preTX.eval E [] =
    (List.ofFn (fun u : Fin (WireTA.T n p r).nPre =>
      (WireTA.T n p r).preE (WireT.pr n p r) (WireT.msrc n p r) (WireT.oTm n p r) u)).map XE.e := by
  have hV : relTA.View E [] (TermT.env (WireTA.T n p r) (WireT.pr n p r) (WireT.KMt n p r + 1)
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
  rw [preTX, XP.rel_eval_nil hV, PE.toXP_eval, TermT.preP_eval _ _ _ _ _ _ _ _ _ GenS.msR
    (GenS.msRF (2 * (WireT.dT n * WireT.dT n)) (WireT.mB n p r)) (GenS.msR_eval _ _ _ _ _ _ _ _ _), hm]

theorem coef1X_eval : coef1X.eval E [] =
    CfA.CoefA (WireTA.T n p r).W (Prm.qQ n p) r (Prm.Kh n p)
      (WireT.oTm n p r + (WireTA.T n p r).oS1 + 1) (WireT.oTm n p r + (WireTA.T n p r).oS1 + 3)
      (WireT.oTm n p r + (WireTA.T n p r).oS1 + 4)
      ((WireTA.T n p r).K₁ + TmW.KR (Prm.qQ n p) (Prm.bB n p))
      (TmA.oC1 (WireTA.T n p r) (WireT.oTm n p r)) :=
  coefAX_eval rfl (fun _ => e61 hE) (fun _ => e6 hE) (fun _ => e65 hE) (fun _ => e13 hE)
    (fun _ => by simp only [NE.eval, e33 hE, e52 hE]) (fun _ => by simp only [NE.eval, e33 hE, e52 hE])
    (fun _ => by simp only [NE.eval, e33 hE, e52 hE]) (fun _ => e68 hE) (fun _ => e66 hE)
    (fun j hj => pw_eq hE (by unfold bdP WireT.eSc; omega))

theorem coef2X_eval : coef2X.eval E [] =
    CfA.CoefA (WireTA.T n p r).W (Prm.qQ n p) r (Prm.Kh n p)
      (WireT.oTm n p r + (WireTA.T n p r).oS2 + 1) (WireT.oTm n p r + (WireTA.T n p r).oS2 + 2)
      (WireT.oTm n p r + (WireTA.T n p r).oS2 + 3)
      ((WireTA.T n p r).K₁ + TmW.KR (Prm.qQ n p) (Prm.bB n p))
      (TmA.oC2 (WireTA.T n p r) (Prm.qQ n p) (WireT.oTm n p r)) :=
  coefAX_eval rfl (fun _ => e61 hE) (fun _ => e6 hE) (fun _ => e65 hE) (fun _ => e13 hE)
    (fun _ => by simp only [NE.eval, e33 hE, e55 hE]) (fun _ => by simp only [NE.eval, e33 hE, e55 hE])
    (fun _ => by simp only [NE.eval, e33 hE, e55 hE]) (fun _ => e68 hE) (fun _ => e67 hE)
    (fun j hj => pw_eq hE (by unfold bdP WireT.eSc; omega))

theorem pW_eval :
    [(XT.e pW0).eval E [], (XT.e pW1).eval E [], (XT.e pW2).eval E []] =
      List.ofFn (fun u : Fin 3 => XE.e (TmA.pW (WireTA.T n p r) (Prm.qQ n p) (WireT.KMt n p r + 1)
        (WireT.KMt n p r + 2) (WireT.oTm n p r) u)) := by
  rw [ofFn3 (fun u => XE.e (TmA.pW (WireTA.T n p r) (Prm.qQ n p) (WireT.KMt n p r + 1)
    (WireT.KMt n p r + 2) (WireT.oTm n p r) u))]
  simp only [pW0, pW1, pW2, bdT, eqWT, opj, XT.eval, RE.eval, NE.eval, ZE.eval, bitR_eval, geZR_eval (hw1N hE),
    cR, List.getD_cons_zero, List.nil_append, e6 hE, e11 hE, e31 hE, e32 hE, e33 hE, e52 hE, e55 hE,
    e66 hE, e67 hE, e69 hE, Nat.cast_zero, Nat.cast_one, TmA.pW, TmC.TPar.bitDot, TmC.TPar.bitE,
    Prm.eqW, XC.bitE, Nat.zero_add]
  rfl

theorem finWT_eval : (XT.e finWT).eval E [] = XE.e (WireTA.finWA n p r) := by
  simp only [finWT, XT.eval, RE.eval, NE.eval, e62 hE, e63 hE, e69 hE, WireTA.finWA, WireTA.selTA]

/--  **The template emits the terminal program.** -/
theorem progTAX_eval : progTAX.eval E [] = WireTA.progTA n p r := by
  simp only [progTAX, blkTAX, XP.eval, preTX_eval hE, coef1X_eval hE, coef2X_eval hE, finWT_eval hE,
    WireTA.progTA, WireTA.blkTA, TmA.TermA, ← preW_eval hE, ← pW_eval hE, List.cons_append,
    List.nil_append, List.append_assoc]

/-- The counted evaluation emits the program, shifted by `c`. -/
theorem progTAX_evalC_val (c : ℕ) :
    (progTAX.evalC E c []).val = (WireTA.progTA n p r).map (XE.shift c) := by
  rw [XP.evalC_val, progTAX_eval hE]

end Eval

/--  **The template of the terminal stage in the environment from `(n, p, r)`.** -/
theorem progTAX_eval_envTA (n p r : ℕ) : progTAX.eval (envTA n p r) [] = WireTA.progTA n p r :=
  progTAX_eval (tOK_envTA n p r)

end WTA9

end Refined

end LinearQuerySynthesis

