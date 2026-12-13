import LinearQuerySynthesis.Consistency.Generation.Camp.W12h.C2
import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EnvA2

set_option autoImplicit false

/-!
# The `A2` composition with every stage input as a listed field

`C2.lean` proves the target `IBC.genA2_time_oracleCircB` from `CoreInV` and four `TStageInV`. This file
splits those inputs into their fields, so that each open piece is one listed hypothesis (see `TmplV`, `NumsV`, `SideV`, `tStageInV_iff`, `sideV_of_V`, `sideV_of_B`, ...).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12h

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k

/-- **The template field of `TStageInV`**: one template evaluating to the stage program in a
generated environment, its two-width bound at `(c · Zw, c · Tb)` and its counted cost in `stepsCostV`. -/
def TmplV (Bd Zw : ℕ → ℕ → ℕ) (S : TStage) (T : ℕ) : Prop :=
  ∃ (q : RT.XP) (E : (n p : ℕ) → UM n p → Env),
    (∀ n p Uin, AddrP.AdmW n p Uin → q.eval (E n p Uin) [] = S.prog n p Uin) ∧
    (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd E g T) ∧ W1jB.EnvOKA E T ∧
    (∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → D12.xpLtV (E n p Uin) (c * Zw n p) (c * Prm.Tb n p) [] q) ∧
    ∃ C : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin →
      D12.stepsCostV (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1) (Zw n p)
          (Prm.Tb n p) [(q, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
        C * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Zw n p) + Bd n p)

/-- **The numbers field of `TStageInV`**: `W`, `nIn`, `uo` from templates at budget `Bd`. -/
def NumsV (Bd : ℕ → ℕ → ℕ) (S : TStage) (T : ℕ) : Prop :=
  W1jB.NumsInB Bd 3 (fun n p Uin j => [S.W n p Uin, S.nIn n p Uin, S.uo n p Uin].getD j 0) T

/-- **The budget- and width-free fields of `TStageInV`**: `ok`, `srcLt`, `uoLt`, `W`. -/
def SideV (S : TStage) : Prop :=
  (∀ n p Uin, AddrP.AdmW n p Uin → XLetsOK (S.prog n p Uin) (S.nIn n p Uin)) ∧
  (∀ n p Uin, AddrP.AdmW n p Uin → ∀ k < S.nIn n p Uin,
    S.src n p Uin k < WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length) ∧
  (∀ n p Uin, AddrP.AdmW n p Uin → S.uo n p Uin < S.nIn n p Uin + (S.prog n p Uin).length) ∧
  (∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → 1 ≤ S.W n p Uin ∧ S.W n p Uin ≤ c * (n + p + 1))

/-- **`TStageInV` is exactly its fields.** -/
theorem tStageInV_iff {Bd Zw : ℕ → ℕ → ℕ} {S : TStage} {T : ℕ} :
    D12.TStageInV Bd Zw S T ↔
      TmplV Bd Zw S T ∧ W1jB.SrcInGB Bd S.src S.nIn T ∧ NumsV Bd S T ∧ SideV S :=
  ⟨fun h => ⟨h.tmpl, h.src, h.nums, h.ok, h.srcLt, h.uoLt, h.W⟩,
    fun ⟨ht, hs, hn, hok, hsl, hul, hW⟩ => ⟨ht, hs, hn, hok, hsl, hul, hW⟩⟩

/--  `SideV` is the budget-free part of `TStageInV`. -/
theorem sideV_of_V {Bd Zw : ℕ → ℕ → ℕ} {S : TStage} {T : ℕ} (h : D12.TStageInV Bd Zw S T) : SideV S :=
  ⟨h.ok, h.srcLt, h.uoLt, h.W⟩

/--  The `Adm`-restricted side fields from `TStageInB` (any budget). -/
theorem sideV_of_B {Bd : ℕ → ℕ → ℕ} {S : TStage} {T : ℕ} (h : TStageInB Bd S T) :
    (∀ n p Uin, AddrP.Adm n p Uin → XLetsOK (S.prog n p Uin) (S.nIn n p Uin)) ∧
    (∀ n p Uin, AddrP.Adm n p Uin → ∀ k < S.nIn n p Uin,
      S.src n p Uin k < WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length) ∧
    (∀ n p Uin, AddrP.Adm n p Uin → S.uo n p Uin < S.nIn n p Uin + (S.prog n p Uin).length) ∧
    (∃ c : ℕ, ∀ n p Uin, AddrP.Adm n p Uin → 1 ≤ S.W n p Uin ∧ S.W n p Uin ≤ c * (n + p + 1)) :=
  ⟨h.ok, h.srcLt, h.uoLt, h.W⟩

/-- **Theorem A.1's generation time `O(S v²)`** (the target's statement) from the fields:

* composition theorem `hG : GenOfV`;
* environment conditions (via `coreInV_A2_of`, `srcQ_A2`): `hfit`, `hD`, `hA`, `hL`, `hN`, `hSQ` at table count `T ≥ 3`;
* first stage: `f1b : F1bV`, `f1a : F1aNETmpl`, `chFit`, and `ltv`, `cost`;
* stage templates `tTA`, `tCA`, `tRB`, `tQ`;
* sources `sTA`, `sCA`, `sRB` of `src1`, `srcC`, `srcR` and stage numbers `nTA`, `nCA`, `nRB`, `nQ`;
* side facts `dTA`, `dCA`, `dRB`, `dQ`;
* `GenOfV`'s width side condition `hw` and `|GwG| + HwG ≤ C · SA2` for `n ≥ 1` (`hlen`). -/
theorem genA2_time_oracleCircB_of_parts (hG : D12.GenOfV)
    (hfit : W1jB.BdG_fit) (hD : W1jB.GenDecW) (hA : W1jB.GenAdW) (hL : W1jB.GenLv) (hN : W1jB.NumsFirst)
    (hSQ : W1jB.GenSrcQ) {T : ℕ} (hT : 3 ≤ T)
    (f1b : D12.F1bV) (f1a : F1aNETmpl)
    (chFit : ∀ n p, LvT.ChFit (PrmC.chEnvsOf (PrmC.lvDs n p)) (PrmC.Mg n p) (PrmC.Zg n p) (Prm.J n)
      (WireP.oA n p (RS.rCh n p)))
    (ltv : ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      ∀ st ∈ firstSteps n p Uin, D12.xpLtV st.2.1 (c * vA2 n p) (c * Prm.Tb n p) [] st.1)
    (cost : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      D12.stepsCostV (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
          (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (vA2 n p) (Prm.Tb n p) (firstSteps n p Uin)
          (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) ≤
        C * (((WireM.gates1 n p (RS.rCh n p) Uin).length +
          stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))) *
            cB (vA2 n p) + D12.BdA2 n p))
    (tTA : TmplV D12.BdA2 vA2 W1m.STA T) (tCA : TmplV D12.BdA2 vA2 W1m.SCA T)
    (tRB : TmplV D12.BdA2 vA2 W1m.SRB T) (tQ : TmplV D12.BdA2 vA2 W1m.SQ T)
    (sTA : W1jB.SrcInGB D12.BdA2 (fun n p _ => WireT.src1 n p (RS.rCh n p))
      (fun n p _ => WireT.nT n p (RS.rCh n p)) T)
    (sCA : W1jB.SrcInGB D12.BdA2 (fun n p _ => WireC.srcC n p (RS.rCh n p))
      (fun n p _ => WireC.nC n p (RS.rCh n p)) T)
    (sRB : W1jB.SrcInGB D12.BdA2 (fun n p _ => WireR.srcR n p (RS.rCh n p))
      (fun n p _ => WireR.nIn n p (RS.rCh n p)) T)
    (nTA : NumsV D12.BdA2 W1m.STA T) (nCA : NumsV D12.BdA2 W1m.SCA T)
    (nRB : NumsV D12.BdA2 W1m.SRB T) (nQ : NumsV D12.BdA2 W1m.SQ T)
    (dTA : SideV W1m.STA) (dCA : SideV W1m.SCA) (dRB : SideV W1m.SRB) (dQ : SideV W1m.SQ)
    (hw : ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      (GwG W1m.STA W1m.SCA W1m.SRB W1m.SQ n p Uin).length +
        HwG W1m.STA W1m.SCA W1m.SRB W1m.SQ n p Uin + n + p < 2 ^ (c * vA2 n p))
    (hlen : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), 1 ≤ n → AddrP.Adm n p Uin →
      (GwG W1m.STA W1m.SCA W1m.SRB W1m.SQ n p Uin).length +
        HwG W1m.STA W1m.SCA W1m.SRB W1m.SQ n p Uin ≤ C * SA2 n p) :
    GenTimeA2 (fun n p => Refined.Bin.OW.width n p (Refined.RS.rCh n p))
      (fun n p Uin => (Refined.WireB.oracleCircB n p (Refined.RS.rCh n p) Uin
        (Refined.WireBA.termSlotA n p (Refined.RS.rCh n p))
        (Refined.WireBA.colSlotA n p (Refined.RS.rCh n p))).gates) :=
  genA2_time_oracleCircB_of hG
    (D12.W12b.coreInV_A2_of hfit hD hA hL hN (by omega) f1b f1a chFit ltv cost)
    (tStageInV_iff.2 ⟨tTA, sTA, nTA, dTA⟩) (tStageInV_iff.2 ⟨tCA, sCA, nCA, dCA⟩)
    (tStageInV_iff.2 ⟨tRB, sRB, nRB, dRB⟩)
    (tStageInV_iff.2 ⟨tQ, D12.W12b.srcQ_A2 hfit hSQ T hT, nQ, dQ⟩) hw hlen


end W12h

end IBC

end LinearQuerySynthesis

