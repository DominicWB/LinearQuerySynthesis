import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Arith
import LinearQuerySynthesis.Consistency.Generation.CampW9i.TermGlueA
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.C2Inter
import LinearQuerySynthesis.Consistency.Generation.Camp.W12e.TwoW
import LinearQuerySynthesis.Consistency.Generation.CampW9f.ObT
import LinearQuerySynthesis.Consistency.Generation.CampW9f.Ifc
import LinearQuerySynthesis.Consistency.Generation.CampW9b.TermSizeA

set_option autoImplicit false

/-!
# The terminal slot at index width `vA2`

* **Reads outside the constants** (`progTAX_ok`, decided on the template): outside its integer constants
 the template reads only the 33 parameters `readT` (`0, 2, 5–8, 11, 13, 15, 30–34, 47–55, 59–63, 65–69`)
 and no natural table. Their values (`readT_le`) are at most `600000 (n + p + r + 1)`: word length,
 dimension `d₀ < 256`, exponents and field widths, word offsets. **No wide natural-number template
 outside `.cst`**: the wide parameters of `TermT.prms` (`3, 4, 16–29`: `c_R(0)`, `c_TW`, `⌈2^{t_D}/c⌉`,
 `2^{e_Sc}`, `2^q`, `2^{b_B}`, `2^{prec}`, …) are read only inside integer constants.
* **`progTAX_ltV`**: `xpLtV E Zs Zb [] progTAX` from `TOKA`, `37 (600000 (n+p+r+1))² < 2^Zs` and
 `EnvB E Mb`, `37 Mb² < 2^Zb` (stronger: every `r`, every pair of widths).
* **`term_ltv`**: `∃ c, xpLtV E (c vA2) (c Tb) [] progTAX` for
 every family `E` meeting `TOKA` at `rCh` and `EnvOKA`.
* **`term_cost`** (the `stepsCostV` conjunct): from `EVC2`, `stepsCostV … ≤ C · BdA2` for every stage
 record with the terminal program, word length `WTA` and `nT` inputs (stronger than the conjunct: no
 size term needed). Inputs: the operation count `progTAX_ob_le` (`≤ 30 W_TA + 82902171`),
`WTA_le`, `progTA_size_le`, `rCh_le`, this unit's `xpBg_le`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12e

open Exec Gen SLC Refined Refined.XC Refined.RT RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k
  Refined.WTA9

/-! ### The reads of the terminal template -/

/-- The parameters the terminal template reads outside its integer constants. -/
def readT : List ℕ :=
  [0, 2, 5, 6, 7, 8, 11, 13, 15, 30, 31, 32, 33, 34, 47, 48, 49, 50, 51, 52, 53, 54, 55, 59, 60, 61, 62, 63,
    65, 66, 67, 68, 69]

/-- The parameters zeroed for the bound at the index width: all but `readT`. -/
def bpT (i : ℕ) : Bool := !(readT.contains i)

/-- Every natural table is zeroed (the template reads none outside its constants). -/
def btT (_ : ℕ) : Bool := true

/-- **The terminal template reads only `readT` outside its integer constants, and no natural table.** -/
theorem progTAX_ok : xpOK bpT btT WTA9.progTAX = true := by decide +kernel

/-- The values of the parameters read outside the constants. -/
theorem readT_le (n p r : ℕ) : ∀ i ∈ readT,
    (prmsT n p r ++ prmsW n p r).getD i 0 ≤ 600000 * (n + p + r + 1) := by
  have hK₁ := GateX.K₁_le n p
  have hqQ := GateX.qQ_le n p
  have hKh := GateX.Kh_le n p
  have hbB := GateX.bB_le n p
  have heT := GateX.eS_le n p 0
  have hD := GateX.D_le n p
  have hd := (Prm.ok n p).hd0'
  have hdd : Prm.d₀ n * Prm.d₀ n ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
  have hW := WireTA.WTA_le n p r
  simp only [readT, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructorm* _ ∧ _
  all_goals
    simp only [prmsT, prmsW, TermT.prms, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, WireTA.T, WireT.tP, TmC.TPar.tD, TmC.TPar.nPre, TmC.TPar.oC, TmC.TPar.oD,
      TmC.TPar.oP, TmC.TPar.oF, TmC.TPar.oE, TmC.TPar.oS1, TmC.TPar.oL, TmC.TPar.oE2, TmC.TPar.oS2,
      TmA.oC1, TmA.oC2, TmA.oPW, CfA.nB, CfA.nF, WireT.pr, WireT.oTm, WireT.nT, WireT.KMt, WireT.mB,
      WireT.dT, WireT.eSc, WireT.aT, WireT.eT, Bin.OW.KM, Bin.OW.KWW, CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF,
      CoefR.SW, TmW.KR]
    omega

/-! ### The widths of Theorem A.2 -/


/-- `n + p + 3 ≤ 2^{vA2}`. -/
theorem npl_le_pow (n p : ℕ) : n + p + 3 ≤ 2 ^ vA2 n p := by
  have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (n + p + 3)
  have h2 : 2 ^ Nat.clog 2 (n + p + 3) ≤ 2 ^ vA2 n p :=
    Nat.pow_le_pow_right (by norm_num) (by unfold vA2; omega)
  omega

theorem vA2_le (n p : ℕ) : vA2 n p ≤ 4 * (n + p + 1) := by
  have h : Nat.clog 2 (n + p + 3) ≤ n + p + 3 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold vA2; omega


/-- A linear value is below `2^{(a+1) vA2}` when its constant is below `2^a`. -/
theorem lin_lt_pow {K a : ℕ} (hK : K < 2 ^ a) (n p : ℕ) : K * (n + p + 1) < 2 ^ ((a + 1) * vA2 n p) := by
  have hX : n + p + 1 ≤ 2 ^ vA2 n p := by have := npl_le_pow n p; omega
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  calc K * (n + p + 1) < 2 ^ a * 2 ^ vA2 n p :=
        Nat.mul_lt_mul_of_lt_of_le hK hX (Nat.two_pow_pos _)
    _ = 2 ^ (a + vA2 n p) := by rw [pow_add]
    _ ≤ 2 ^ ((a + 1) * vA2 n p) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- `37 (K (n + p + 1))² < 2^{(a+2) vA2}` when `37 K² < 2^a`. -/
theorem sq_lt_pow {K a : ℕ} (hK : 37 * K ^ 2 < 2 ^ a) (n p : ℕ) :
    37 * (K * (n + p + 1)) ^ 2 < 2 ^ ((a + 2) * vA2 n p) := by
  have hX : n + p + 1 ≤ 2 ^ vA2 n p := by have := npl_le_pow n p; omega
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  calc 37 * (K * (n + p + 1)) ^ 2 = 37 * K ^ 2 * (n + p + 1) ^ 2 := by ring
    _ < 2 ^ a * (2 ^ vA2 n p) ^ 2 :=
        Nat.mul_lt_mul_of_lt_of_le hK (Nat.pow_le_pow_left hX 2) (by positivity)
    _ = 2 ^ (a + 2 * vA2 n p) := by rw [pow_add, ← pow_mul, mul_comm (vA2 n p) 2]
    _ ≤ 2 ^ ((a + 2) * vA2 n p) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- `37 (2^{c (n+p+1)})² < 2^{(c+1) Tb}`. -/
theorem big_lt_pow (c n p : ℕ) : 37 * (2 ^ (c * (n + p + 1))) ^ 2 < 2 ^ ((c + 1) * Prm.Tb n p) := by
  calc 37 * (2 ^ (c * (n + p + 1))) ^ 2 < 2 ^ 6 * (2 ^ (c * (n + p + 1))) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = 2 ^ (6 + 2 * (c * (n + p + 1))) := by rw [pow_add, ← pow_mul, mul_comm (c * (n + p + 1)) 2]
    _ ≤ 2 ^ ((c + 1) * Prm.Tb n p) := Nat.pow_le_pow_right (by norm_num) (by unfold Prm.Tb; nlinarith)



/-- `X^a v^b ≤ X³ v²` for `X, v ≥ 1`, `a ≤ 3`, `b ≤ 2`. -/
theorem mono_le {X v a b : ℕ} (hX : 1 ≤ X) (hv : 1 ≤ v) (ha : a ≤ 3) (hb : b ≤ 2) :
    X ^ a * v ^ b ≤ X ^ 3 * v ^ 2 :=
  Nat.mul_le_mul (Nat.pow_le_pow_right hX ha) (Nat.pow_le_pow_right hv hb)

/-! ### The two-width bound of the terminal template -/

theorem en_eq_of_TOKA {n p r : ℕ} {E : Env} (hE : TOKA n p r E) {i : ℕ} (hi : i < 70) :
    E.en i = (prmsT n p r ++ prmsW n p r).getD i 0 := by
  by_cases h : i < 61
  · rw [hE.hT i h]
    exact (List.getD_append _ _ _ _ (by rw [prmsT_length]; exact h)).symm
  · obtain ⟨j, rfl⟩ : ∃ j, i = 61 + j := ⟨i - 61, by omega⟩
    rw [hE.hW j (by omega), List.getD_append_right _ _ _ _ (by rw [prmsT_length]; omega), prmsT_length,
      Nat.add_sub_cancel_left]

theorem mem_readT {i : ℕ} (h : bpT i = false) : i ∈ readT := by simpa [bpT] using h

/-- **The two-width bound of the terminal template** in every environment meeting `TOKA` (every `r`):
the index width needs only `37 (600000 (n + p + r + 1))² < 2^Zs`. -/
theorem progTAX_ltV {n p r : ℕ} {E : Env} (hE : TOKA n p r E) {Mb Zs Zb : ℕ}
    (hs : 37 * (600000 * (n + p + r + 1)) ^ 2 < 2 ^ Zs) (hMb : 1 ≤ Mb) (hEb : EnvB E Mb)
    (hb : 37 * Mb ^ 2 < 2 ^ Zb) : xpLtV E Zs Zb [] WTA9.progTAX := by
  refine xpLtV_of_cdA progTAX_ok (Ms := 600000 * (n + p + r + 1)) (by omega) (fun i hi => ?_)
    (fun t x h => by simp [btT] at h) (by rw [progTAX_cdA]; exact hs) hMb hEb (by rw [progTAX_cdA]; exact hb)
  have hm := mem_readT hi
  have h70 : i < 70 := by simp only [readT, List.mem_cons, List.not_mem_nil, or_false] at hm; omega
  rw [en_eq_of_TOKA hE h70]
  exact readT_le n p r i hm

theorem rCh_lin (n p : ℕ) : n + p + RS.rCh n p + 1 ≤ 129 * (n + p + 1) := by
  have := WireTA.rCh_le n p; omega

/-- **The `xpLtV` conjunct of `TStageInV.tmpl` for the terminal slot**, explicit: index width
`60 vA2` for the template and `(c₀ + 1) Tb` for its constants, `c₀` the exponent of `EnvOKA`; one `c`
for both (`c = c₀ + 61`). -/
theorem term_ltv_c {T : ℕ} (E : (n p : ℕ) → UM n p → Env)
    (hT : ∀ n p Uin, AddrP.AdmW n p Uin → TOKA n p (RS.rCh n p) (E n p Uin)) (hok : W1jB.EnvOKA E T) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ n p Uin, AddrP.AdmW n p Uin →
      xpLtV (E n p Uin) (c * vA2 n p) (c * Prm.Tb n p) [] WTA9.progTAX := by
  obtain ⟨c₀, hc₀⟩ := hok
  refine ⟨c₀ + 61, by omega, fun n p Uin hA => ?_⟩
  refine progTAX_ltV (hT n p Uin hA) (Mb := 2 ^ (c₀ * (n + p + 1))) ?_ Nat.one_le_two_pow (hc₀ n p Uin hA).1 ?_
  · have h1 : 600000 * (n + p + RS.rCh n p + 1) ≤ 77400000 * (n + p + 1) := by
      have := rCh_lin n p; omega
    have h2 := sq_lt_pow (K := 77400000) (a := 58) (by norm_num) n p
    calc 37 * (600000 * (n + p + RS.rCh n p + 1)) ^ 2 ≤ 37 * (77400000 * (n + p + 1)) ^ 2 := by gcongr
      _ < 2 ^ ((58 + 2) * vA2 n p) := h2
      _ ≤ 2 ^ ((c₀ + 61) * vA2 n p) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  · exact (big_lt_pow c₀ n p).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))

/-- **The `xpLtV` conjunct of `TStageInV.tmpl` for the terminal slot.** -/
theorem term_ltv {T : ℕ} (E : (n p : ℕ) → UM n p → Env)
    (hT : ∀ n p Uin, AddrP.AdmW n p Uin → TOKA n p (RS.rCh n p) (E n p Uin)) (hok : W1jB.EnvOKA E T) :
    ∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin →
      xpLtV (E n p Uin) (c * vA2 n p) (c * Prm.Tb n p) [] WTA9.progTAX := by
  obtain ⟨c, -, hc⟩ := term_ltv_c E hT hok
  exact ⟨c, hc⟩

/-! ### The cost of the terminal compile step -/

/-- **The arithmetic of a stage cost**: the five terms of `stepsCostV_one_le` at most a constant times
`X³ v²`, from linear bounds in `X` of the operation count, the program size and the word length, the
wide-constant count at most `s (ob + 1)`, and quadratic bounds of the five widths. -/
theorem cost_arith {s X v ob bg1 bg2 xs W cb1 cb2 cb3 cb4 cb5 KO KS KW A B C D : ℕ} (hX : 1 ≤ X)
    (hv : 1 ≤ v) (hob : ob ≤ KO * X) (hbg1 : bg1 ≤ s * (ob + 1)) (hbg2 : bg2 ≤ s * (ob + 1))
    (hxs : xs ≤ KS * X) (hW : W ≤ KW * X) (h1 : cb1 ≤ A * v ^ 2) (h2 : cb2 ≤ B * X ^ 2)
    (h3 : cb3 ≤ C * v ^ 2) (h4 : cb4 ≤ 144 * v ^ 2) (h5 : cb5 ≤ D * X ^ 2) :
    ob * cb1 + s * bg1 * cb2 + xs * cb3 + ((s * (ob + 1) + W + 1) * cb4 + s * bg2 * cb5) ≤
      (KO * A + s * s * (KO + 1) * B + KS * C + (s * (KO + 1) + KW + 1) * 144 + s * s * (KO + 1) * D) *
        (X ^ 3 * v ^ 2) := by
  have hb : ob + 1 ≤ (KO + 1) * X := by nlinarith
  have m1 := mono_le hX hv (a := 1) (b := 2) (by norm_num) (by norm_num)
  have m3 := mono_le hX hv (a := 3) (b := 0) (by norm_num) (by norm_num)
  have e1 : ob * cb1 ≤ KO * A * (X ^ 3 * v ^ 2) :=
    calc ob * cb1 ≤ (KO * X) * (A * v ^ 2) := Nat.mul_le_mul hob h1
      _ = KO * A * (X ^ 1 * v ^ 2) := by ring
      _ ≤ KO * A * (X ^ 3 * v ^ 2) := Nat.mul_le_mul_left _ m1
  have hbg (bg : ℕ) (h : bg ≤ s * (ob + 1)) (cb D' : ℕ) (hc : cb ≤ D' * X ^ 2) :
      s * bg * cb ≤ s * s * (KO + 1) * D' * (X ^ 3 * v ^ 2) :=
    calc s * bg * cb ≤ s * (s * ((KO + 1) * X)) * (D' * X ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ hb))) hc
      _ = s * s * (KO + 1) * D' * (X ^ 3 * v ^ 0) := by ring
      _ ≤ s * s * (KO + 1) * D' * (X ^ 3 * v ^ 2) := Nat.mul_le_mul_left _ m3
  have e2 := hbg bg1 hbg1 cb2 B h2
  have e5 := hbg bg2 hbg2 cb5 D h5
  have e3 : xs * cb3 ≤ KS * C * (X ^ 3 * v ^ 2) :=
    calc xs * cb3 ≤ (KS * X) * (C * v ^ 2) := Nat.mul_le_mul hxs h3
      _ = KS * C * (X ^ 1 * v ^ 2) := by ring
      _ ≤ KS * C * (X ^ 3 * v ^ 2) := Nat.mul_le_mul_left _ m1
  have e4 : (s * (ob + 1) + W + 1) * cb4 ≤ (s * (KO + 1) + KW + 1) * 144 * (X ^ 3 * v ^ 2) := by
    have h : s * (ob + 1) + W + 1 ≤ (s * (KO + 1) + KW + 1) * X := by
      have := Nat.mul_le_mul_left s hb
      nlinarith
    calc (s * (ob + 1) + W + 1) * cb4 ≤ ((s * (KO + 1) + KW + 1) * X) * (144 * v ^ 2) := Nat.mul_le_mul h h4
      _ = (s * (KO + 1) + KW + 1) * 144 * (X ^ 1 * v ^ 2) := by ring
      _ ≤ (s * (KO + 1) + KW + 1) * 144 * (X ^ 3 * v ^ 2) := Nat.mul_le_mul_left _ m1
  calc _ ≤ KO * A * (X ^ 3 * v ^ 2) + s * s * (KO + 1) * B * (X ^ 3 * v ^ 2) + KS * C * (X ^ 3 * v ^ 2) +
        ((s * (KO + 1) + KW + 1) * 144 * (X ^ 3 * v ^ 2) + s * s * (KO + 1) * D * (X ^ 3 * v ^ 2)) := by
        omega
    _ = _ := by ring

theorem nT_le (n p r : ℕ) : WireT.nT n p r ≤ 600000 * (n + p + r + 1) := by
  have hK₁ := GateX.K₁_le n p
  have hqQ := GateX.qQ_le n p
  have hKh := GateX.Kh_le n p
  have hD := GateX.D_le n p
  have hd := (Prm.ok n p).hd0'
  have hdd : Prm.d₀ n * Prm.d₀ n ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
  simp only [WireT.nT, WireT.KMt, WireT.dT, Bin.OW.KM, Bin.OW.KWW, CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF,
    CoefR.SW]
  omega

theorem progTA_length_le (n p r : ℕ) : (WireTA.progTA n p r).length ≤ 600000 * (n + p + r + 1) := by
  have hqQ := GateX.qQ_le n p
  have hd := (Prm.ok n p).hd0'
  rw [_root_.LinearQuerySynthesis.Refined.WireTAv.progTA_length]
  simp only [TmA.nTW, CfA.nB, CfA.nF, WireTA.T, WireT.tP, TmC.TPar.nPre, WireT.dT]
  omega

/-- **The `stepsCostV` conjunct of `TStageInV.tmpl` for the terminal slot**, in the stronger form
`≤ C · BdA2` (no size term), for every stage record with word length `WTA` and `nT` inputs at `rCh`
(the stage program does not enter: the template's value is fixed by `TOKA`). -/
theorem term_cost_bd (hEV : EVC2) {T : ℕ} (E : (n p : ℕ) → UM n p → Env)
    (hT : ∀ n p Uin, AddrP.AdmW n p Uin → TOKA n p (RS.rCh n p) (E n p Uin)) (hok : W1jB.EnvOKA E T)
    (S : TStage) (hW : ∀ n p Uin, S.W n p Uin = WireTA.WTA n p (RS.rCh n p))
    (hn : ∀ n p Uin, S.nIn n p Uin = WireT.nT n p (RS.rCh n p)) :
    ∃ C : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin →
      stepsCostV (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1) (vA2 n p)
          (Prm.Tb n p) [(WTA9.progTAX, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
        C * BdA2 n p := by
  obtain ⟨c, hc1, hc⟩ := term_ltv_c E hT hok
  obtain ⟨c₀, hc₀⟩ := hok
  refine ⟨(2037252171 * (36 * (c + 1) ^ 2) + 6984 * 6984 * (2037252171 + 1) * (4 * (4000 * c + 1) ^ 2) +
    5624400000 * (36 * (34 + 1) ^ 2) + (6984 * (2037252171 + 1) + 65145000 + 1) * 144 +
    6984 * 6984 * (2037252171 + 1) * (4 * (4000 * 1 + 1) ^ 2)), fun n p Uin hA => ?_⟩
  rw [hW, hn]
  have hE := hT n p Uin hA
  have hTab := (hc₀ n p Uin hA).2.1
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have hr := rCh_lin n p
  have hX : 1 ≤ n + p + 1 := by omega
  have hnT := nT_le n p (RS.rCh n p)
  have hxs := WireTA.progTA_size_le n p (RS.rCh n p)
  have hlen := progTA_length_le n p (RS.rCh n p)
  have h34 : 5624400000 * (n + p + 1) < 2 ^ (34 * vA2 n p) :=
    lin_lt_pow (K := 5624400000) (a := 33) (by norm_num) n p
  have hx1 : WireT.nT n p (RS.rCh n p) + xletsSize (WireTA.progTA n p (RS.rCh n p)) < 2 ^ (34 * vA2 n p) := by
    omega
  have hx2 : WireT.nT n p (RS.rCh n p) + (WireTA.progTA n p (RS.rCh n p)).length < 2 ^ (34 * vA2 n p) := by
    omega
  refine (stepsCostV_one_le hEV hTab hc1 hv (_root_.LinearQuerySynthesis.IBC.W12f.v_le_Tb n p) (hc n p Uin hA) (progTAX_eval hE) hx1 hx2).trans ?_
  rw [progTAX_szXP]
  have hob : WTA9.progTAX.ob (E n p Uin) [] ≤ 2037252171 * (n + p + 1) := by
    have h1 := progTAX_ob_le hE
    have h2 := WireTA.WTA_le n p (RS.rCh n p)
    omega
  have hbg (Z : ℕ) : xpBg (E n p Uin) Z [] WTA9.progTAX ≤ 6984 * (WTA9.progTAX.ob (E n p Uin) [] + 1) := by
    have := xpBg_le (E n p Uin) hTab Z WTA9.progTAX [] [] Bnd.nil
    rwa [progTAX_szXP] at this
  have hWl : WireTA.WTA n p (RS.rCh n p) ≤ 65145000 * (n + p + 1) := by
    have := WireTA.WTA_le n p (RS.rCh n p); omega
  have hxl : xletsSize (WireTA.progTA n p (RS.rCh n p)) + (WireTA.progTA n p (RS.rCh n p)).length ≤
      5624400000 * (n + p + 1) := by omega
  have h4 : cB (vA2 n p) ≤ 144 * vA2 n p ^ 2 := by
    have := cB_mul_le 1 (vA2 n p) hv; rw [one_mul] at this; omega
  have h5 : cB (Prm.Tb n p) ≤ 4 * (4000 * 1 + 1) ^ 2 * (n + p + 1) ^ 2 := by
    have := _root_.LinearQuerySynthesis.IBC.W1m.cB_Tb_le 1 n p; rwa [one_mul] at this
  refine (cost_arith (s := 6984) hX hv hob (hbg _) (hbg _) hxl hWl (cB_mul_le c (vA2 n p) hv)
    (_root_.LinearQuerySynthesis.IBC.W1m.cB_Tb_le c n p) (cB_mul_le 34 (vA2 n p) hv) h4 h5).trans ?_
  unfold BdA2
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (_root_.LinearQuerySynthesis.Refined.WireBA.cube_le_SA2 n p))

/-- **The `stepsCostV` conjunct of `TStageInV.tmpl` for the terminal slot**, in its target form. -/
theorem term_cost (hEV : EVC2) {T : ℕ} (E : (n p : ℕ) → UM n p → Env)
    (hT : ∀ n p Uin, AddrP.AdmW n p Uin → TOKA n p (RS.rCh n p) (E n p Uin)) (hok : W1jB.EnvOKA E T)
    (S : TStage) (hW : ∀ n p Uin, S.W n p Uin = WireTA.WTA n p (RS.rCh n p))
    (hn : ∀ n p Uin, S.nIn n p Uin = WireT.nT n p (RS.rCh n p)) :
    ∃ C : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin →
      stepsCostV (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1) (vA2 n p)
          (Prm.Tb n p) [(WTA9.progTAX, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
        C * (((S.circ n p Uin).length + S.sz n p Uin) * cB (vA2 n p) + BdA2 n p) := by
  obtain ⟨C, hC⟩ := term_cost_bd hEV E hT hok S hW hn
  exact ⟨C, fun n p Uin hA => (hC n p Uin hA).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))⟩

end W12e

end D12

end IBC

end LinearQuerySynthesis

