import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Arith
import LinearQuerySynthesis.Consistency.Generation.CampW9i.TermGlueA
import LinearQuerySynthesis.Consistency.Generation.Camp.W12e.ColC

set_option autoImplicit false

/-! # The side fields of `TStageInV` for the term and column slots -/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12e

open Exec Gen SLC Refined Refined.XC Refined.RT RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k

/--  **The side fields of the terminal slot** (`ok` from `hok` = `progTA_ok`). -/
theorem sideV_term (hok : ∀ n p r, XLetsOK (WireTA.progTA n p r) (WireT.nT n p r)) (S : TStage)
    (hp : ∀ n p Uin, S.prog n p Uin = WireTA.progTA n p (RS.rCh n p))
    (hs : ∀ n p Uin, S.src n p Uin = WireT.src1 n p (RS.rCh n p))
    (hW : ∀ n p Uin, S.W n p Uin = WireTA.WTA n p (RS.rCh n p))
    (hn : ∀ n p Uin, S.nIn n p Uin = WireT.nT n p (RS.rCh n p))
    (hu : ∀ n p Uin, S.uo n p Uin = WireTA.outTA n p (RS.rCh n p)) :
    (∀ n p Uin, AddrP.AdmW n p Uin → XLetsOK (S.prog n p Uin) (S.nIn n p Uin)) ∧
    (∀ n p Uin, AddrP.AdmW n p Uin → ∀ k < S.nIn n p Uin,
      S.src n p Uin k < WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length) ∧
    (∀ n p Uin, AddrP.AdmW n p Uin → S.uo n p Uin < S.nIn n p Uin + (S.prog n p Uin).length) ∧
    (∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → 1 ≤ S.W n p Uin ∧ S.W n p Uin ≤ c * (n + p + 1)) := by
  refine ⟨fun n p Uin _ => by rw [hp, hn]; exact hok n p _, fun n p Uin _ k hk => ?_,
    fun n p Uin _ => by rw [hu, hn, hp]; exact _root_.LinearQuerySynthesis.Refined.WireTAv.outTA_lt n p _, ⟨65145000, fun n p Uin _ => ?_⟩⟩
  · rw [hs]
    rw [hn] at hk
    exact WireM.src1_lt (Uin := Uin) hk
  · rw [hW]
    have h1 := WireTA.WTA_pos n p (RS.rCh n p)
    have h2 := WireTA.WTA_le n p (RS.rCh n p)
    have h3 := rCh_lin n p
    omega

/--  **The side fields of the column slot** (`ok` from `hok` = `progCA_ok`). -/
theorem sideV_col (hok : ∀ n p r, XLetsOK (WireCA.progCA n p r) (WireC.nC n p r)) (S : TStage)
    (hp : ∀ n p Uin, S.prog n p Uin = WireCA.progCA n p (RS.rCh n p))
    (hs : ∀ n p Uin, S.src n p Uin = WireC.srcC n p (RS.rCh n p))
    (hW : ∀ n p Uin, S.W n p Uin = WireCA.WWA n p (RS.rCh n p))
    (hn : ∀ n p Uin, S.nIn n p Uin = WireC.nC n p (RS.rCh n p))
    (hu : ∀ n p Uin, S.uo n p Uin = WireCA.outCA n p (RS.rCh n p)) :
    (∀ n p Uin, AddrP.AdmW n p Uin → XLetsOK (S.prog n p Uin) (S.nIn n p Uin)) ∧
    (∀ n p Uin, AddrP.AdmW n p Uin → ∀ k < S.nIn n p Uin,
      S.src n p Uin k < WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length) ∧
    (∀ n p Uin, AddrP.AdmW n p Uin → S.uo n p Uin < S.nIn n p Uin + (S.prog n p Uin).length) ∧
    (∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → 1 ≤ S.W n p Uin ∧ S.W n p Uin ≤ c * (n + p + 1)) := by
  refine ⟨fun n p Uin _ => by rw [hp, hn]; exact hok n p _, fun n p Uin _ k hk => ?_,
    fun n p Uin _ => by rw [hu, hn, hp]; exact outCA_lt n p _, ⟨49250000, fun n p Uin _ => ?_⟩⟩
  · rw [hs]
    rw [hn] at hk
    exact WireC.srcC_lt (Uin := Uin) hk
  · rw [hW]
    refine ⟨?_, WireCA.WWA_ch n p⟩
    unfold WireCA.WWA
    omega

/--  **The second term of the column traffic bound sits in the budget `BdA2`.** -/
theorem colTraffic_le_BdA2 (n p : ℕ) :
    167637600 * ((n + 1) ^ 2 * (p + 1) * (2 ^ n) ^ 2) ≤ 167637600 * BdA2 n p := by
  apply Nat.mul_le_mul_left
  have h0 : n < 2 ^ n := Nat.lt_two_pow_self
  have hv : 1 ≤ vA2 n p ^ 2 := Nat.one_le_pow _ _ (_root_.LinearQuerySynthesis.IBC.W12f.v_pos n p)
  unfold BdA2 SA2
  calc (n + 1) ^ 2 * (p + 1) * (2 ^ n) ^ 2 = (2 ^ n) ^ 2 * (p + 1) * (n + 1) ^ 2 * 1 := by ring
    _ ≤ (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2 * vA2 n p ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
          (Nat.pow_le_pow_left (by omega) 2)) hv

/-!  ### The cost conjunct in the form of `TStageInV2` -/

/-- **The `TStageInV2` cost conjunct for the terminal slot** (`c = 1`). -/
theorem term_cost2 (hEV : EVC2) {T : ℕ} (E : (n p : ℕ) → UM n p → Env)
    (hT : ∀ n p Uin, AddrP.AdmW n p Uin → Refined.WTA9.TOKA n p (RS.rCh n p) (E n p Uin))
    (hok : W1jB.EnvOKA E T) (S : TStage) (hW : ∀ n p Uin, S.W n p Uin = WireTA.WTA n p (RS.rCh n p))
    (hn : ∀ n p Uin, S.nIn n p Uin = WireT.nT n p (RS.rCh n p)) :
    ∃ c C : ℕ, ∀ n p Uin, AddrP.Adm n p Uin →
      stepsCostV (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1)
          (c * vA2 n p) (Prm.Tb n p) [(WTA9.progTAX, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
        C * (((S.circ n p Uin).length + S.sz n p Uin) * cB (vA2 n p) + BdA2 n p) := by
  obtain ⟨C, hC⟩ := term_cost hEV E hT hok S hW hn
  exact ⟨1, C, fun n p Uin hA => by rw [one_mul]; exact hC n p Uin hA.admW⟩

/-- **The `TStageInV2` cost conjunct for the column slot** (`c = 1`). -/
theorem col_cost2 (hEV : EVC2) {T : ℕ} (E : (n p : ℕ) → UM n p → Env)
    (hag : ∀ n p Uin, AddrP.AdmW n p Uin → AgreeC (E n p Uin) (Refined.WCA9.envCA n p (RS.rCh n p)))
    (hev : ∀ n p Uin, AddrP.AdmW n p Uin → WCA9.progCAX.eval (E n p Uin) [] = WireCA.progCA n p (RS.rCh n p))
    (hok : W1jB.EnvOKA E T)
    (S : TStage) (hW : ∀ n p Uin, S.W n p Uin = WireCA.WWA n p (RS.rCh n p))
    (hn : ∀ n p Uin, S.nIn n p Uin = WireC.nC n p (RS.rCh n p)) :
    ∃ c C : ℕ, ∀ n p Uin, AddrP.Adm n p Uin →
      stepsCostV (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1)
          (c * vA2 n p) (Prm.Tb n p) [(WCA9.progCAX, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
        C * (((S.circ n p Uin).length + S.sz n p Uin) * cB (vA2 n p) + BdA2 n p) := by
  obtain ⟨C, hC⟩ := col_cost hEV E hag hev hok S hW hn
  exact ⟨1, C, fun n p Uin hA => by rw [one_mul]; exact hC n p Uin hA.admW⟩

end W12e

end D12

end IBC

end LinearQuerySynthesis

