import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Vals
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.RootM
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.TopVH
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.B1V
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.B3V
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.StageB4VH
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.B2VH

set_option autoImplicit false

/-! # The composition through `F1bVH`, closed; `A1` and `A2` -/

namespace LinearQuerySynthesis

namespace IBC

namespace W12l

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 W1v

/-! ### The H blocks hold -/

theorem setup_holdsVH : ∀ Bd T SS Ds Dc, HypsVH Bd T SS Ds Dc → SetupStmtV Bd T SS Ds Dc := by
  intro Bd T SS Ds Dc h
  obtain ⟨hc, hs⟩ := h
  exact setup_ofV hc.dec hc.ad hc.genN hc.numEval (fun j hj =>
    ⟨(hs j hj).gen, (hs j hj).okE, (hs j hj).genS, (hs j hj).okS, (hs j hj).genN, (hs j hj).okN,
      (hs j hj).numEval⟩)

/-- **The H blocks hold.** -/
theorem blocksHoldVH : BlocksHoldVH :=
  ⟨setup_holdsVH, firstStage_blocksVH, fun _ _ _ _ _ hH j hj => tableStmt_sokV hj (hH.2 j hj), stage_holdsVH,
    W1wB5.widthStmt, W1wB5.xorStmt⟩

/-- **The composition through `F1bVH`.** -/
theorem genOfV2WCH_holds : GenOfV2WCH := genOfV2WCH_of_blocks blocksHoldVH

/-! ### The index widths of `A1` and `A2` are computable -/

/-- `41 := (16 + 17 + 1) · 2000`. -/
def tbP : Prog := .seq (.ins (.op .add (.reg 41) (.reg 16) (.reg 17)))
  (.seq (.ins (.op .add (.reg 41) (.reg 41) (.imm 1))) (.ins (.op .mul (.reg 41) (.reg 41) (.imm 2000))))

theorem zwProg_Tb : ZwProg ZwA1 := by
  refine ⟨tbP, 6, fun n p Z hZ h4 hT => ?_⟩
  intro s ⟨h16', h17'⟩
  have h16 : s.reg 16 = n := h16'
  have h17 : s.reg 17 = p := h17'
  have h2k : 2 ^ 11 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTb : ZwA1 n p = 2000 * (n + p + 1) := rfl
  have e1 : Op.app .add (((n + p : ℕ) : ℤ)) (1 : ℤ) = ((n + p + 1 : ℕ) : ℤ) := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, _root_.LinearQuerySynthesis.IBC.W1z.cast_add]
  have e2 : Op.app .mul (((n + p + 1 : ℕ) : ℤ)) (2000 : ℤ) = ((ZwA1 n p : ℕ) : ℤ) := by
    rw [show (2000 : ℤ) = ((2000 : ℕ) : ℤ) from rfl, _root_.LinearQuerySynthesis.IBC.W1z.cast_mul, hTb, Nat.mul_comm]
  obtain ⟨r1, c1⟩ := tr_opR .add 41 16 17 Z (by omega) (by omega) (by omega) s
    ⟨by rw [h16]; exact natAbs_lt (by omega), by rw [h17]; exact natAbs_lt (by omega), by
      rw [h16, h17, _root_.LinearQuerySynthesis.IBC.W1z.cast_add]; exact natAbs_lt (by omega)⟩
  set s1 := ((Prog.ins (.op .add (.reg 41) (.reg 16) (.reg 17))).run s).val with hs1
  have q1 : s1.reg 41 = ((n + p : ℕ) : ℤ) := by rw [r1, setReg_eq, h16, h17, _root_.LinearQuerySynthesis.IBC.W1z.cast_add]
  obtain ⟨r2, c2⟩ := tr_opI .add 41 41 Z 1 (by omega) (by omega) (natAbs_lt (x := 1) (by omega)) s1
    ⟨by rw [q1]; exact natAbs_lt (by omega), by rw [q1, e1]; exact natAbs_lt (by omega)⟩
  set s2 := ((Prog.ins (.op .add (.reg 41) (.reg 41) (.imm 1))).run s1).val with hs2
  have q2 : s2.reg 41 = ((n + p + 1 : ℕ) : ℤ) := by rw [r2, setReg_eq, q1, e1]
  obtain ⟨r3, c3⟩ := tr_opI .mul 41 41 Z 2000 (by omega) (by omega) (natAbs_lt (x := 2000) (by omega)) s2
    ⟨by rw [q2]; exact natAbs_lt (by omega), by rw [q2, e2]; exact natAbs_lt hT⟩
  have hrun : tbP.run s = ⟨s2.setReg 41 (Op.app .mul (s2.reg 41) 2000),
      ((Prog.ins (.op .add (.reg 41) (.reg 16) (.reg 17))).run s).cost +
        (((Prog.ins (.op .add (.reg 41) (.reg 41) (.imm 1))).run s1).cost +
          ((Prog.ins (.op .mul (.reg 41) (.reg 41) (.imm 2000))).run s2).cost)⟩ := by
    rw [← r3]; rfl
  rw [hrun]
  have hB := cB_ge Z
  refine ⟨⟨by show (s2.setReg 41 _).reg 41 = _; rw [setReg_eq, q2, e2], fun j hj => ?_, fun A => ?_, ?_⟩, ?_⟩
  · show (s2.setReg 41 _).reg j = _
    rw [setReg_ne _ _ (by omega), r2, setReg_ne _ _ (by omega), r1, setReg_ne _ _ (by omega)]
  · show (s2.setReg 41 _).arr A = _
    rw [W1v.setReg_arr, r2, W1v.setReg_arr, r1, W1v.setReg_arr]
  · show (s2.setReg 41 _).out = _
    rw [W1v.setReg_out, r2, W1v.setReg_out, r1, W1v.setReg_out]
  · have : 6 * cB Z ≤ 6 * (n + p + 1) * cB Z := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    dsimp only
    omega

theorem clog_shift (n p : ℕ) : Nat.clog 2 (n + p - 1 + 4) = Nat.clog 2 (n + p + 3) := by
  rcases Nat.eq_zero_or_pos (n + p) with h | h
  · rw [h]; decide
  · congr 1; omega

/-- `40 := (16 + 17) ∸ 1`, the width loop (`41 := 3 + ⌈log₂ (40 + 4)⌉`), `41 := (41 + 16) ∸ 2`. -/
def vaP (Pw : Prog) : Prog :=
  .seq (.ins (.op .add (.reg 40) (.reg 16) (.reg 17)))
    (.seq (.ins (.op .monus (.reg 40) (.reg 40) (.imm 1)))
      (.seq Pw (.seq (.ins (.op .add (.reg 41) (.reg 41) (.reg 16)))
        (.ins (.op .monus (.reg 41) (.reg 41) (.imm 2))))))

theorem zwProg_vA2 : ZwProg vA2 := by
  obtain ⟨Pw, Kw, hPw⟩ := W1wB5.widthStmt
  refine ⟨vaP Pw, Kw + 10, fun n p Z hZ h4 hv => ?_⟩
  intro s ⟨h16', h17'⟩
  have h16 : s.reg 16 = n := h16'
  have h17 : s.reg 17 = p := h17'
  have hc := _root_.LinearQuerySynthesis.IBC.W1gb.clog_le_self (n + p - 1 + 4)
  have hcs := clog_shift n p
  have hvA : vA2 n p = 1 + n + Nat.clog 2 (n + p + 3) := rfl
  -- 40 := n + p
  obtain ⟨r1, c1⟩ := tr_opR .add 40 16 17 Z (by omega) (by omega) (by omega) s
    ⟨by rw [h16]; exact natAbs_lt (by omega), by rw [h17]; exact natAbs_lt (by omega), by
      rw [h16, h17, _root_.LinearQuerySynthesis.IBC.W1z.cast_add]; exact natAbs_lt (by omega)⟩
  set s1 := ((Prog.ins (.op .add (.reg 40) (.reg 16) (.reg 17))).run s).val with hs1
  have q1 : s1.reg 40 = ((n + p : ℕ) : ℤ) := by rw [r1, setReg_eq, h16, h17, _root_.LinearQuerySynthesis.IBC.W1z.cast_add]
  -- 40 := n + p ∸ 1
  have e1 : Op.app .monus (((n + p : ℕ) : ℤ)) (1 : ℤ) = ((n + p - 1 : ℕ) : ℤ) := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, _root_.LinearQuerySynthesis.IBC.W1z.monus_nat]
  obtain ⟨r2, c2⟩ := tr_opI .monus 40 40 Z 1 (by omega) (by omega) (natAbs_lt (x := 1) (by omega)) s1
    ⟨by rw [q1]; exact natAbs_lt (by omega), by rw [q1, e1]; exact natAbs_lt (by omega)⟩
  set s2 := ((Prog.ins (.op .monus (.reg 40) (.reg 40) (.imm 1))).run s1).val with hs2
  have q2 : s2.reg Lay.rB = ((n + p - 1 : ℕ) : ℤ) := by
    show s2.reg 40 = _; rw [r2, setReg_eq, q1, e1]
  -- the width loop
  obtain ⟨⟨w1, w2, w3, w4⟩, cw⟩ := hPw Z (n + p - 1) (by omega) s2 q2
  set s3 := (Pw.run s2).val with hs3
  have q16 : s3.reg 16 = n := by
    rw [w3 16 (by omega) (by unfold Lay.rV; omega), r2, setReg_ne _ _ (by omega), r1, setReg_ne _ _ (by omega)]
    exact h16
  have q41 : s3.reg 41 = ((3 + Nat.clog 2 (n + p - 1 + 4) : ℕ) : ℤ) := w1
  -- 41 := 41 + n
  obtain ⟨r4, c4⟩ := tr_opR .add 41 41 16 Z (by omega) (by omega) (by omega) s3
    ⟨by rw [q41]; exact natAbs_lt (by omega), by rw [q16]; exact natAbs_lt (by omega), by
      rw [q41, q16, _root_.LinearQuerySynthesis.IBC.W1z.cast_add]; exact natAbs_lt (by omega)⟩
  set s4 := ((Prog.ins (.op .add (.reg 41) (.reg 41) (.reg 16))).run s3).val with hs4
  have q4 : s4.reg 41 = ((3 + Nat.clog 2 (n + p - 1 + 4) + n : ℕ) : ℤ) := by
    rw [r4, setReg_eq, q41, q16, _root_.LinearQuerySynthesis.IBC.W1z.cast_add]
  -- 41 := 41 ∸ 2
  have e2 : Op.app .monus (((3 + Nat.clog 2 (n + p - 1 + 4) + n : ℕ) : ℤ)) (2 : ℤ) = ((vA2 n p : ℕ) : ℤ) := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, _root_.LinearQuerySynthesis.IBC.W1z.monus_nat, hvA, hcs]
    congr 1; omega
  obtain ⟨r5, c5⟩ := tr_opI .monus 41 41 Z 2 (by omega) (by omega) (natAbs_lt (x := 2) (by omega)) s4
    ⟨by rw [q4]; exact natAbs_lt (by omega), by rw [q4, e2]; exact natAbs_lt hv⟩
  have hrun : (vaP Pw).run s = ⟨s4.setReg 41 (Op.app .monus (s4.reg 41) 2),
      ((Prog.ins (.op .add (.reg 40) (.reg 16) (.reg 17))).run s).cost +
        (((Prog.ins (.op .monus (.reg 40) (.reg 40) (.imm 1))).run s1).cost +
          ((Pw.run s2).cost + (((Prog.ins (.op .add (.reg 41) (.reg 41) (.reg 16))).run s3).cost +
            ((Prog.ins (.op .monus (.reg 41) (.reg 41) (.imm 2))).run s4).cost)))⟩ := by
    rw [← r5]; rfl
  rw [hrun]
  have hB := cB_ge Z
  refine ⟨⟨by show (s4.setReg 41 _).reg 41 = _; rw [setReg_eq, q4, e2], fun j hj => ?_, fun A => ?_, ?_⟩, ?_⟩
  · show (s4.setReg 41 _).reg j = _
    rw [setReg_ne _ _ (by omega), r4, setReg_ne _ _ (by omega), w3 j (by omega) (by unfold Lay.rV; omega), r2,
      setReg_ne _ _ (by omega), r1, setReg_ne _ _ (by omega)]
  · show (s4.setReg 41 _).arr A = _
    rw [W1v.setReg_arr, r4, W1v.setReg_arr, w4, r2, W1v.setReg_arr, r1, W1v.setReg_arr]
  · show (s4.setReg 41 _).out = _
    rw [W1v.setReg_out, r4, W1v.setReg_out, w2, r2, W1v.setReg_out, r1, W1v.setReg_out]
  · have h1 : Kw * (n + p - 1 + 1) * cB Z ≤ Kw * (n + p + 1) * cB Z :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have h2 : 8 * cB Z ≤ 10 * (n + p + 1) * cB Z := by
      rw [Nat.mul_assoc]; exact le_trans (by omega) (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))
    have e : (Kw + 10) * (n + p + 1) * cB Z = Kw * (n + p + 1) * cB Z + 10 * (n + p + 1) * cB Z := by ring
    dsimp only
    omega

/-! ### `A1` -/

/--  **`A1`'s V-path inputs through `F1bVH`**: `A1InputsV` (`A1V.lean`) with `CoreInV2LH`. -/
structure A1InputsVH (k T : ℕ) : Prop where
  core : CoreInV2LH (BdA1 k) ZwA1 T
  stT : TStageInV2W (BdA1 k) ZwA1 ST T
  stC : TStageInV2W (BdA1 k) ZwA1 SC T
  stR : TStageInV2W (BdA1 k) ZwA1 SR T
  stQ : TStageInV2W (BdA1 k) ZwA1 SQ T

/-- **`A1_gen` (target `A1Stmt`) against the V-path inputs through `F1bVH`.** -/
def A1OfVH : Prop := ∀ k T, A1InputsVH k T → A1Stmt

/-- `A1InputsV` gives `A1InputsVH`. -/
theorem A1InputsV.toH {k T : ℕ} (h : A1InputsV k T) : A1InputsVH k T :=
  ⟨h.core.toH, h.stT, h.stC, h.stR, h.stQ⟩

theorem chOffW_A1 {Bd : ℕ → ℕ → ℕ} {T : ℕ} (hC : CoreInV2LH Bd ZwA1 T) : ChOffW ZwA1 := by
  obtain ⟨c, hc⟩ := A1_genOfV2WZg_Tb
  exact ⟨c, fun n p => chOff_mono (hc n p) _ _ (chOff_of_fit _ _ (W1v.chFit_cut n p _ _ _ _ (hC.chFit n p)))⟩

/-- **`A1` through `F1bVH`, closed**. -/
theorem A1OfVH_holds : A1OfVH := by
  intro k T hI
  obtain ⟨cs, hcs⟩ := size_A1
  obtain ⟨P, K, c, hP⟩ := genOfV2WCH_holds (BdA1 k) ZwA1 T ST SC SR SQ hI.core hI.stT hI.stC hI.stR hI.stQ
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
      omega⟩ (chOffW_A1 hI.core) zwProg_Tb
  refine ⟨P, K, c, k, fun n p Uin hA => ?_⟩
  rw [Gw_eq, Hw_eq]
  refine ⟨(hP n p Uin hA).1, ?_⟩
  have h := (hP n p Uin hA).2
  have e : K * BdA1 k n p = K * (p + 1) ^ k * ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by unfold BdA1; ring
  rw [e] at h
  exact h


/--  `A1OfVH` gives `A1OfV` (the `F1bV` inputs are `F1bVH` inputs). -/
theorem A1OfV_of_H (h : A1OfVH) : A1OfV := fun k T hI => h k T (W12l.A1InputsV.toH hI)

/-! ### `A2` -/

/--
 **Theorem A.1's generation time through `F1bVH`**: the `A2` inputs
with `CoreInV2LH` at `Bd = SA2 · vA2²`, `Zw = vA2`, the width side condition, the chain offsets at `c · vA2`
(`ChOffW vA2`, `chOffW_A2`), a family `G` equal to the generic circuit and `|GwG| + HwG ≤ C · SA2`.
-/
theorem genA2_VH {T : ℕ} (S₁ S₂ S₃ S₄ : TStage)
    (hcore : CoreInV2LH BdA2 vA2 T) (h₁ : TStageInV2W BdA2 vA2 S₁ T) (h₂ : TStageInV2W BdA2 vA2 S₂ T)
    (h₃ : TStageInV2W BdA2 vA2 S₃ T) (h₄ : TStageInV2W BdA2 vA2 S₄ T)
    (hw : ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      (GwG S₁ S₂ S₃ S₄ n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin + n + p < 2 ^ (c * vA2 n p))
    (hoff : ChOffW vA2)
    (G : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → List Gt)
    (hG : ∀ (n p : ℕ) (Uin : UM n p), 1 ≤ n → AddrP.Adm n p Uin → GwG S₁ S₂ S₃ S₄ n p Uin = G n p Uin)
    (hlen : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), 1 ≤ n → AddrP.Adm n p Uin →
      (GwG S₁ S₂ S₃ S₄ n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin ≤ C * SA2 n p) :
    GenTimeA2 Aw G :=
  genA2_of_genStmtV S₁ S₂ S₃ S₄ G
    (genOfV2WCH_holds BdA2 vA2 T S₁ S₂ S₃ S₄ hcore h₁ h₂ h₃ h₄ hw hoff zwProg_vA2) hG hlen

end W12l

end IBC

end LinearQuerySynthesis

