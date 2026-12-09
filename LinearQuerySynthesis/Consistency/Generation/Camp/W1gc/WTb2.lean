import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TA2
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.RowBnd
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.WTb1
import LinearQuerySynthesis.FbCirc.Bounds

set_option autoImplicit false

/-!
From the atoms in registers `B, …, B + 6` (`wt1_spec`), `wt2 PR g B` writes the arrays of `WTermT.envWTb n p r`
(`r = RS.rCh n p`) that are not zero:

The root-table writer enters as the body `RootTabWS` of the interface statement `W1jB.RootTabW`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined W1jB W1ga

/-- The body of the target `RootTabW` (`GenStmts.lean`) for a program family `P` and a constant `K`. -/
def RootTabWS (P : ℕ → ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ c A₁ A₂ Zi : ℕ, A₁ ≠ A₂ → c + 16 + A₁ + A₂ < 2 ^ Zi →
    ∀ pr bb : ℕ,
      Triple (fun s => s.reg c = pr ∧ s.reg (c + 1) = bb ∧ (∀ i, s.arr A₁ i = 0) ∧ ∀ i, s.arr A₂ i = 0)
        (P c A₁ A₂)
        (fun s s' => (∀ i, s'.arr A₁ i = (AsmT.rreL pr bb).getD i 0) ∧
          (∀ i, s'.arr A₂ i = (AsmT.rimL pr bb).getD i 0) ∧
          (∀ j, (j < c ∨ c + 16 ≤ j) → s'.reg j = s.reg j) ∧ (∀ A, A ≠ A₁ → A ≠ A₂ → s'.arr A = s.arr A) ∧
          s'.out = s.out)
        (K * ((bb + pr + 1) ^ 3 * (Nat.log 2 (bb + pr + 1) + 1)) * cB Zi)

theorem rootTabW_body (h : RootTabW) : ∃ (P : ℕ → ℕ → ℕ → Prog) (K : ℕ), RootTabWS P K := h


/-! ### Scratch windows -/


/-- A scratch window for every evaluation of the stage. -/
def ScT : ℕ := 4 * (AE.opsL wtE + AE.opsL wxE) + 8

theorem scrL_wtE : scrL wtE ≤ ScT := by unfold scrL ScT; omega

theorem scr_wx {j : ℕ} (hj : j < 11) : scr (wx j) ≤ ScT := by
  have := _root_.LinearQuerySynthesis.IBC.W12m.ops_le_opsL (wx_mem hj); unfold scr ScT; omega

/-! ### The program -/

/-- **Phases 2–4**: the arrays of the terminal environment. -/
def wt2 (PR : ℕ → ℕ → ℕ → Prog) (g B : ℕ) : Prog := Prog.seqs [
  evPL B 6 (B + 6) (B + 128) (B + 48) wtE,
  wrRegs g (B + 12) (B + 48) 70,
  evP B 6 (B + 6) (B + 128) (B + 32) (wx 0),
  evP B 6 (B + 6) (B + 128) (B + 33) (wx 1),
  PR (B + 32) (g + 3) (g + 5),
  evP B 6 (B + 6) (B + 128) (B + 12) (wx 2),
  .ins (.mov (.reg (B + 15)) (.idx (g + 3) (B + 12))),
  .ins (.mov (.reg (B + 16)) (.idx (g + 5) (B + 12))),
  .ins (.mov (.reg (B + 12)) (.imm 0)),
  .ins (.mov (.idx (g + 1) (B + 12)) (.reg (B + 15))),
  .ins (.mov (.reg (B + 12)) (.imm 1)),
  .ins (.mov (.idx (g + 1) (B + 12)) (.reg (B + 16))),
  evP B 6 (B + 6) (B + 128) (B + 14) (wx 3),
  clrW (g + 3) (B + 12) (B + 14),
  clrW (g + 5) (B + 12) (B + 14),
  evP B 6 (B + 6) (B + 128) (B + 14) (wx 4),
  powW (g + 2) (B + 12) (B + 13) (B + 14),
  evP B 6 (B + 6) (B + 128) (B + 32) (wx 5),
  evP B 6 (B + 6) (B + 128) (B + 33) (wx 1),
  PR (B + 32) (g + 4) (g + 6),
  evP B 6 (B + 6) (B + 128) (B + 14) (wx 6),
  powW (g + 12) (B + 12) (B + 13) (B + 14)]

/-! ### The numbers of the stage -/

section Nums

variable (n p : ℕ)

local notation "rr" => RS.rCh n p


theorem wx0 : (wx 0).eval (asT n p) = CfB.bP rr (Prm.bB n p) := by rw [_root_.LinearQuerySynthesis.IBC.W1gc.wx_eval n p (by norm_num), wxE_eval]; rfl
theorem wx1 : (wx 1).eval (asT n p) = Prm.bB n p := by rw [_root_.LinearQuerySynthesis.IBC.W1gc.wx_eval n p (by norm_num), wxE_eval]; rfl
theorem wx2 : (wx 2).eval (asT n p) = Prm.bB n p - 3 := by rw [_root_.LinearQuerySynthesis.IBC.W1gc.wx_eval n p (by norm_num), wxE_eval]; rfl
theorem wx3 : (wx 3).eval (asT n p) = Prm.bB n p - 1 := by rw [_root_.LinearQuerySynthesis.IBC.W1gc.wx_eval n p (by norm_num), wxE_eval]; rfl
theorem wx4 : (wx 4).eval (asT n p) = max (GtC.Ks (WireT.T n p (RS.rCh n p)).qQ (WireT.T n p (RS.rCh n p)).bF) (AngC.nS (WireT.T n p (RS.rCh n p)).bB) := by
  rw [_root_.LinearQuerySynthesis.IBC.W1gc.wx_eval n p (by norm_num), wxE_eval]; rfl
theorem wx5 : (wx 5).eval (asT n p) = (WireT.T n p (RS.rCh n p)).prec := by rw [_root_.LinearQuerySynthesis.IBC.W1gc.wx_eval n p (by norm_num), wxE_eval]; rfl
theorem wx6 : (wx 6).eval (asT n p) = WTermT.bdT n p rr + 1 := by rw [_root_.LinearQuerySynthesis.IBC.W1gc.wx_eval n p (by norm_num), wxE_eval]; rfl

theorem bB_ge : 3 ≤ Prm.bB n p := by unfold Prm.bB; omega

theorem TT_bB : (WireT.T n p (RS.rCh n p)).bB = Prm.bB n p := rfl

/-- The real part of the coefficient root is entry `bB - 3` of the root table at precision `bP`. -/
theorem wrR_eq : (AsmT.rreL (CfB.bP rr (Prm.bB n p)) (Prm.bB n p)).getD (Prm.bB n p - 3) 0 = WireT.wrR n p rr := by
  have h3 := bB_ge n p
  rw [AsmT.rreL_get (by simp only [AngC.nS]; omega), show Prm.bB n p - 3 + 3 = Prm.bB n p by omega]
  rfl

theorem wiR_eq : (AsmT.rimL (CfB.bP rr (Prm.bB n p)) (Prm.bB n p)).getD (Prm.bB n p - 3) 0 = WireT.wiR n p rr := by
  have h3 := bB_ge n p
  rw [AsmT.rimL_get (by simp only [AngC.nS]; omega), show Prm.bB n p - 3 + 3 = Prm.bB n p by omega]
  rfl

theorem wrR_lt : (WireT.wrR n p rr).natAbs < 2 ^ ZT n p ∧ (WireT.wiR n p rr).natAbs < 2 ^ ZT n p := by
  have hb : 7 ≤ CfB.bP rr (Prm.bB n p) := by
    show 7 ≤ CoefR.phPrec rr (Prm.bB n p); unfold CoefR.phPrec; omega
  obtain ⟨h1, h2⟩ := _root_.LinearQuerySynthesis.Refined.WRowBT.floor_root_le (CfB.bP rr (Prm.bB n p)) (Prm.bB n p) hb
  have hz := (wt_bounds n p).1
  have h3 := bB_ge n p
  have hp : 2 ^ (CfB.bP rr (Prm.bB n p) + 2) < 2 ^ ZT n p := Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact ⟨lt_of_le_of_lt h1 hp, lt_of_le_of_lt h2 hp⟩

theorem rreL_len_zero (pr bb i : ℕ) (hi : bb - 1 ≤ i) : (AsmT.rreL pr bb).getD i 0 = 0 :=
  List.getD_eq_default _ _ (by simp [AsmT.rreL, AngC.nS]; omega)

theorem rimL_len_zero (pr bb i : ℕ) (hi : bb - 1 ≤ i) : (AsmT.rimL pr bb).getD i 0 = 0 :=
  List.getD_eq_default _ _ (by simp [AsmT.rimL, AngC.nS]; omega)

end Nums


theorem asT_length (n p : ℕ) : (asT n p).length = 6 := rfl

end W1gc

end IBC

end LinearQuerySynthesis
