import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.GenV2L
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1

set_option autoImplicit false

/-!
**Why.** `TStageInB.W` and `TStageInV2L.W` ask `W ≤ c (n + p + 1)`; for `A1`'s terminal and column
stages `W` grows quadratically in `p`, so linear-`W` stage interfaces do not apply directly.
The V path (`F1bV`: no register `2^W`, no `W < Z`) uses only `1 ≤ W`.

**Budget and widths.** With `Zw = Tb` the first term needs no absorption. The polynomial widths
(`W = Θ((n+p)²)` for `ST`, `SC`) enter the stage costs only as `(W + 1)` factors (traffic
`(szXP (ob + 1) + W + 1) cB Zs`, F1bV's `(instrs + 1)(W + 1)`), and `W + 1 ≤ sz` (`W_succ_le_sz`), so they
are part of the `(|circ| + sz) cB Tb` term. The budget `BdA1 k = (p+1)^k N³ (n+1)⁴` absorbs the template traffic:
`k ≥ 6, 7, 12, 6` for `ST, SC, SR, SQ` (`*_traffic`) and `k ≥ 5` for the first stage (`coreInB_cost_A1`):
**`k = 12`**.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i D12 W12l

/--
 **A later stage's inputs at index width `Zw`, width field `1 ≤ W` only** (`TStageInV2L` with the
upper bound on `W` dropped).
-/
structure TStageInV2W (Bd Zw : ℕ → ℕ → ℕ) (S : TStage) (T : ℕ) : Prop where
  tmpl : ∃ (q : RT.XP) (E : (n p : ℕ) → UM n p → Env),
    (∀ n p Uin, AddrP.AdmW n p Uin → q.eval (E n p Uin) [] = S.prog n p Uin) ∧
    (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd E g T) ∧ W1jB.EnvOKA E T ∧
    (∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → xpLtV (E n p Uin) (c * Zw n p) (c * Prm.Tb n p) [] q) ∧
    ∃ c C : ℕ, 1 ≤ c ∧ ∀ n p Uin, AddrP.AdmW n p Uin →
      stepsCostV (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1) (c * Zw n p)
          (Prm.Tb n p) [(q, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
        C * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Zw n p) + Bd n p)
  src : SrcInL Bd Zw S.src S.nIn T
  nums : NumsInL Bd Zw 3 (fun n p Uin j => [S.W n p Uin, S.nIn n p Uin, S.uo n p Uin].getD j 0) T
  ok : ∀ n p Uin, AddrP.AdmW n p Uin → XLetsOK (S.prog n p Uin) (S.nIn n p Uin)
  srcLt : ∀ n p Uin, AddrP.AdmW n p Uin → ∀ k < S.nIn n p Uin,
    S.src n p Uin k < WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length
  uoLt : ∀ n p Uin, AddrP.AdmW n p Uin → S.uo n p Uin < S.nIn n p Uin + (S.prog n p Uin).length
  W : ∀ n p Uin, AddrP.AdmW n p Uin → 1 ≤ S.W n p Uin

/--  `TStageInV2W` is weaker than `TStageInV2L`. -/
theorem tStageInV2W_of_L {Bd Zw : ℕ → ℕ → ℕ} {S : TStage} {T : ℕ} (h : TStageInV2L Bd Zw S T) :
    TStageInV2W Bd Zw S T :=
  ⟨h.tmpl, h.src, h.nums, h.ok, h.srcLt, h.uoLt, fun n p Uin hA => (h.W.choose_spec n p Uin hA).1⟩

/--  **The generic composition on `TStageInV2W`**. -/
def GenOfV2W : Prop :=
  ∀ (Bd Zw : ℕ → ℕ → ℕ) (T : ℕ) (S₁ S₂ S₃ S₄ : TStage), CoreInV2L Bd Zw T → TStageInV2W Bd Zw S₁ T →
    TStageInV2W Bd Zw S₂ T → TStageInV2W Bd Zw S₃ T → TStageInV2W Bd Zw S₄ T →
    (∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      (GwG S₁ S₂ S₃ S₄ n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin + n + p < 2 ^ (c * Zw n p)) →
    GenStmtV Bd Zw S₁ S₂ S₃ S₄

/--  `GenOfV2W` implies `GenOfV2L`. -/
theorem genOfV2L_of_genOfV2W (h : GenOfV2W) : GenOfV2L :=
  fun Bd Zw T S₁ S₂ S₃ S₄ hC h₁ h₂ h₃ h₄ hw => h Bd Zw T S₁ S₂ S₃ S₄ hC (tStageInV2W_of_L h₁) (tStageInV2W_of_L h₂) (tStageInV2W_of_L h₃)
    (tStageInV2W_of_L h₄) hw

/-- `A1`'s index width. -/
def ZwA1 (n p : ℕ) : ℕ := Prm.Tb n p

/-- **The inputs of `A1` on the V path** at `Bd = BdA1 k`, `Zw = Tb`. -/
structure A1InputsV (k T : ℕ) : Prop where
  core : CoreInV2L (BdA1 k) ZwA1 T
  stT : TStageInV2W (BdA1 k) ZwA1 ST T
  stC : TStageInV2W (BdA1 k) ZwA1 SC T
  stR : TStageInV2W (BdA1 k) ZwA1 SR T
  stQ : TStageInV2W (BdA1 k) ZwA1 SQ T

/-- **`A1_gen` against its V-path inputs.** -/
def A1OfV : Prop := ∀ k T, A1InputsV k T → A1Stmt

/-- **`A1` from the V-path composition** (proved). -/
theorem A1_of_genOfV2W (hV : GenOfV2W) : A1OfV := by
  intro k T hI
  obtain ⟨cs, hcs⟩ := size_A1
  obtain ⟨P, K, c, hP⟩ := hV (BdA1 k) ZwA1 T ST SC SR SQ hI.core hI.stT hI.stC hI.stR hI.stQ
    ⟨cs + 1, fun n p Uin hA => by
      rw [← Gw_eq, ← Hw_eq]
      have h1 := hcs n p Uin hA
      have hZ : ZwA1 n p = Prm.Tb n p := rfl
      rw [hZ]
      have hTT' : n + p < Prm.Tb n p := by show n + p < 2000 * (n + p + 1); omega
      generalize Prm.Tb n p = TT at h1 hTT' ⊢
      have h2 : n + p < 2 ^ TT := lt_trans hTT' Nat.lt_two_pow_self
      have h3 : 2 ^ (cs * TT) * 2 ^ TT = 2 ^ ((cs + 1) * TT) := by rw [← pow_add, Nat.add_mul, one_mul]
      have key : ∀ a b x y : ℕ, x < a → y < b → x + y < a * b := fun a b x y hx hy => by nlinarith
      have := key _ _ _ _ h1 h2
      rw [h3] at this
      omega⟩
  refine ⟨P, K, c, k, fun n p Uin hA => ?_⟩
  rw [Gw_eq, Hw_eq]
  refine ⟨(hP n p Uin hA).1, ?_⟩
  have h := (hP n p Uin hA).2
  have e : K * BdA1 k n p = K * (p + 1) ^ k * ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by unfold BdA1; ring
  rw [e] at h
  exact h

/-! ### `1 ≤ W` for the four stages -/

theorem ST_W_pos (n p : ℕ) (Uin : UM n p) : 1 ≤ ST.W n p Uin := by
  show 1 ≤ WireT.WT n p (RS.rCh n p); unfold WireT.WT; omega

theorem SC_W_pos (n p : ℕ) (Uin : UM n p) : 1 ≤ SC.W n p Uin := by
  show 1 ≤ WireC.WW n p (RS.rCh n p); unfold WireC.WW; omega

theorem SR_W_pos (n p : ℕ) (Uin : UM n p) : 1 ≤ SR.W n p Uin := by
  show 1 ≤ WireR.WWr n p (RS.rCh n p); unfold WireR.WWr; omega

theorem SQ_W_pos (n p : ℕ) (Uin : UM n p) : 1 ≤ SQ.W n p Uin := WireM.Wh_pos (n := n) (p := p)

end W1k

end IBC

end LinearQuerySynthesis

