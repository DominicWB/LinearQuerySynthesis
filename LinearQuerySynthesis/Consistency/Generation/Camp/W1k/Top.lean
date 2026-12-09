import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Vals
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.F1bZSide
import LinearQuerySynthesis.Consistency.Generation.Camp.W1u.Setup
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W12h.C2All
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Pass

set_option autoImplicit false

/-!
`genOfB_holds: BlocksHold → GenOfB`. The program:

`Setup (B1); [v:= 0, mode:= 0]; Pass(false, gL0); clrP; Width (B5w); [v:= reg rV, mode:= 1];
Pass(true, gL1); Xor (B5x)`,

with `Pass` from `pass_holds` (B2, B3, B4). The count pass computes the end base `bX`, the width is
`3 + ⌈log₂ (bX + 4)⌉ = EvaluateBit.width (Aw) |GwG|`, and the emit pass and the three exclusive-or gates
write `serial v GwG` (`serial_GwG`). The machine runs at `Z = cz · Tb`; the cost is collected as
`K (|GwG| + HwG) cB Z + K Bd`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin

/-- The four later stages as a function of `j`. -/
def sel4 {α : Type} (a b c d : α) : ℕ → α
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-! ### The circuit and the width -/


/-- **The serialised generic circuit** is the first stage's tape, the four stage tapes and the three gates. -/
theorem serial_GwG (S₁ S₂ S₃ S₄ : TStage) (n p : ℕ) (Uin : UM n p) (v : ℕ) :
    serial v (GwG S₁ S₂ S₃ S₄ n p Uin) = tape1 true v n p Uin ++ (tapeJ (sel4 S₁ S₂ S₃ S₄) true v n p Uin 0 ++
      (tapeJ (sel4 S₁ S₂ S₃ S₄) true v n p Uin 1 ++ (tapeJ (sel4 S₁ S₂ S₃ S₄) true v n p Uin 2 ++
        (tapeJ (sel4 S₁ S₂ S₃ S₄) true v n p Uin 3 ++
          serial v [Gt.xor (oJ (sel4 S₁ S₂ S₃ S₄) n p Uin 0) (oJ (sel4 S₁ S₂ S₃ S₄) n p Uin 1),
            Gt.xor (bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4) (oJ (sel4 S₁ S₂ S₃ S₄) n p Uin 2),
            Gt.xor (bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4 + 1) (oJ (sel4 S₁ S₂ S₃ S₄) n p Uin 3)])))) := by
  simp only [GwG, serial_append, tape1, tapeJ, tapeOf_true, TStage.gS, TStage.oS, TStage.rel, List.length_map,
    WireM.relAt]
  rw [gates1_tab]
  rfl

theorem width_GwG (S₁ S₂ S₃ S₄ : TStage) (n p : ℕ) (Uin : UM n p) :
    EvaluateBit.width (Aw n p) (GwG S₁ S₂ S₃ S₄ n p Uin).length =
      3 + Nat.clog 2 (bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4 + 4) := by
  unfold EvaluateBit.width
  rw [_root_.LinearQuerySynthesis.IBC.W12h.gwG_length, bse_four]
  congr 2
  show _ = OW.width n p (RS.rCh n p) + (WireM.gates1 n p (RS.rCh n p) Uin).length + _ + _ + _ + _ + 4
  simp only [sel4, Aw]
  omega

/-! ### Small register blocks -/

def i0P : Prog := .seq (.ins (.mov (.reg 0) (.imm 0))) (.ins (.mov (.reg 3) (.imm 0)))

def i1P : Prog := .seq (.ins (.mov (.reg 0) (.reg Lay.rV))) (.ins (.mov (.reg 3) (.imm 1)))

theorem i0P_spec {Z : ℕ} (hZ : 7 ≤ Z) (s : St) :
    (i0P.run s).val = (s.setReg 0 0).setReg 3 0 ∧ (i0P.run s).cost ≤ 2 * cB Z := by
  have h0 : (Prog.ins (.mov (.reg 0) (.imm 0))).run s = ⟨s.setReg 0 0, ((0 : ℤ).natAbs.size + 1) + acc 0 0⟩ := by
    rw [run_movR]; rfl
  have h3 : (Prog.ins (.mov (.reg 3) (.imm 0))).run (s.setReg 0 0) =
      ⟨(s.setReg 0 0).setReg 3 0, ((0 : ℤ).natAbs.size + 1) + acc 3 0⟩ := by rw [run_movR]; rfl
  rw [show i0P.run s = _ from run_seq_eq h0 h3]
  have hB1 := cB_ge Z
  have h128 := two_pow_ge_128 hZ
  have i0 : (0 : ℤ).natAbs.size + 1 = 1 := by decide
  have a0 : acc 0 (0 : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp)
  have a3 : acc 3 (0 : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp)
  exact ⟨rfl, by dsimp only; omega⟩

theorem i1P_spec {Z v : ℕ} (hZ : 7 ≤ Z) (hv : v < 2 ^ Z) (s : St) (hV : s.reg Lay.rV = v) :
    (i1P.run s).val = (s.setReg 0 v).setReg 3 1 ∧ (i1P.run s).cost ≤ 3 * cB Z := by
  have h0 : (Prog.ins (.mov (.reg 0) (.reg Lay.rV))).run s = ⟨s.setReg 0 v, acc Lay.rV v + acc 0 v⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, hV]
  have h3 : (Prog.ins (.mov (.reg 3) (.imm 1))).run (s.setReg 0 v) =
      ⟨(s.setReg 0 v).setReg 3 1, ((1 : ℤ).natAbs.size + 1) + acc 3 1⟩ := by rw [run_movR]; rfl
  rw [show i1P.run s = _ from run_seq_eq h0 h3]
  have hB1 := cB_ge Z
  have h128 := two_pow_ge_128 hZ
  have i1 : (1 : ℤ).natAbs.size + 1 = 2 := by decide
  have a0 : acc Lay.rV (v : ℤ) ≤ 2 * Z + 1 := acc_le' (by unfold Lay.rV; omega) (by simp; omega)
  have a1 : acc 0 (v : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
  have a3 : acc 3 (1 : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
  exact ⟨rfl, by dsimp only; omega⟩

/-! ### Arithmetic helpers -/

theorem cB_mul_le {c T : ℕ} (hc : 1 ≤ c) : cB (c * T) ≤ c ^ 2 * cB T := by
  unfold cB
  have h : 2 * (c * T) + 1 ≤ c * (2 * T + 1) := by nlinarith
  have h2 : (2 * (c * T) + 1) ^ 2 ≤ (c * (2 * T + 1)) ^ 2 := Nat.pow_le_pow_left h 2
  rw [mul_pow] at h2
  nlinarith

theorem clog_le_self : type_of% @_root_.LinearQuerySynthesis.IBC.W1gb.clog_le_self :=
  @_root_.LinearQuerySynthesis.IBC.W1gb.clog_le_self

theorem conv_le {f g C a Y Bd x : ℕ} (h1 : f ≤ a * g) (h2 : g ≤ C * (x + Bd)) (h3 : x ≤ Y) :
    f ≤ a * C * Y + a * C * Bd :=
  calc f ≤ a * g := h1
    _ ≤ a * (C * (x + Bd)) := Nat.mul_le_mul_left _ h2
    _ ≤ a * (C * (Y + Bd)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = a * C * Y + a * C * Bd := by ring


theorem mult_le {K' Ka Kb w cBZ cz cBT : ℕ} (hK : K' ≤ Ka + Kb) (hw : w ≤ cBZ) (hz : cBZ ≤ cz ^ 2 * cBT) :
    K' * (w + cBZ) ≤ 2 * (Ka + Kb + 1) * cz ^ 2 * cBT :=
  calc K' * (w + cBZ) ≤ (Ka + Kb + 1) * (2 * (cz ^ 2 * cBT)) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2 * (Ka + Kb + 1) * cz ^ 2 * cBT := by ring

theorem a_pos {Ka Kb cz : ℕ} (h : 1 ≤ cz) : 1 ≤ 2 * (Ka + Kb + 1) * cz ^ 2 := by
  have : 1 ≤ cz ^ 2 := Nat.one_le_pow _ _ h
  nlinarith

/-- **The arithmetic of the top cost.** -/
theorem top_cost_arith {k1 k2 k3 k4 k5 k6 k7 k8 fa ga1 ga2 ga3 ga4 fb gb1 gb2 gb3 gb4 : ℕ}
    {K1 Ka Kb Kw Kx a Cf C₁ C₂ C₃ C₄ CL cZL X cBZ Bd JB N tE bX v₁ : ℕ}
    (h1 : k1 ≤ K1 * Bd * cZL + K1 * cBZ) (h2 : k2 ≤ 2 * cBZ)
    (h3 : k3 ≤ fa + (ga1 + (ga2 + (ga3 + ga4))) + Ka * JB * cZL + Ka * (N + 1) * (0 + cBZ))
    (h4 : k4 ≤ 3 * cBZ + tE * (6 * cBZ)) (h5 : k5 ≤ Kw * (bX + 1) * cBZ) (h6 : k6 ≤ 3 * cBZ)
    (h7 : k7 ≤ fb + (gb1 + (gb2 + (gb3 + gb4))) + Kb * JB * cZL + Kb * (N + 1) * (v₁ + cBZ))
    (h8 : k8 ≤ Kx * (v₁ + 1) * cBZ)
    (hfa : fa ≤ a * Cf * (X * cBZ) + a * Cf * Bd) (hga1 : ga1 ≤ a * C₁ * (X * cBZ) + a * C₁ * Bd)
    (hga2 : ga2 ≤ a * C₂ * (X * cBZ) + a * C₂ * Bd) (hga3 : ga3 ≤ a * C₃ * (X * cBZ) + a * C₃ * Bd)
    (hga4 : ga4 ≤ a * C₄ * (X * cBZ) + a * C₄ * Bd)
    (hfb : fb ≤ a * Cf * (X * cBZ) + a * Cf * Bd) (hgb1 : gb1 ≤ a * C₁ * (X * cBZ) + a * C₁ * Bd)
    (hgb2 : gb2 ≤ a * C₂ * (X * cBZ) + a * C₂ * Bd) (hgb3 : gb3 ≤ a * C₃ * (X * cBZ) + a * C₃ * Bd)
    (hgb4 : gb4 ≤ a * C₄ * (X * cBZ) + a * C₄ * Bd)
    (hJ : JB ≤ CL * Bd) (hX1 : 1 ≤ X) (hN : N ≤ X) (htE : tE ≤ X) (hbX : bX ≤ X) (hv : v₁ ≤ cBZ)
    (hv' : v₁ ≤ bX + 7) :
    k1 + (k2 + (k3 + (k4 + (k5 + (k6 + (k7 + k8)))))) ≤
      ((K1 + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 +
        (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx) +
        (K1 * cZL + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Ka * CL * cZL) +
          (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cZL))) * X * cBZ +
      ((K1 + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 +
        (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx) +
        (K1 * cZL + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Ka * CL * cZL) +
          (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cZL))) * Bd := by
  have hY : cBZ ≤ X * cBZ := Nat.le_mul_of_pos_left _ hX1
  have la : Ka * JB * cZL ≤ Ka * CL * cZL * Bd := by
    calc Ka * JB * cZL ≤ Ka * (CL * Bd) * cZL := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hJ)
      _ = Ka * CL * cZL * Bd := by ring
  have lb : Kb * JB * cZL ≤ Kb * CL * cZL * Bd := by
    calc Kb * JB * cZL ≤ Kb * (CL * Bd) * cZL := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hJ)
      _ = Kb * CL * cZL * Bd := by ring
  have na : Ka * (N + 1) * (0 + cBZ) ≤ 2 * Ka * (X * cBZ) := by
    calc Ka * (N + 1) * (0 + cBZ) ≤ Ka * (2 * X) * cBZ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = 2 * Ka * (X * cBZ) := by ring
  have nb : Kb * (N + 1) * (v₁ + cBZ) ≤ 4 * Kb * (X * cBZ) := by
    calc Kb * (N + 1) * (v₁ + cBZ) ≤ Kb * (2 * X) * (2 * cBZ) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = 4 * Kb * (X * cBZ) := by ring
  have t1 : K1 * Bd * cZL + K1 * cBZ ≤ K1 * (X * cBZ) + K1 * cZL * Bd := by
    have : K1 * cBZ ≤ K1 * (X * cBZ) := Nat.mul_le_mul_left _ hY
    have e : K1 * Bd * cZL = K1 * cZL * Bd := by ring
    omega
  have t4 : 3 * cBZ + tE * (6 * cBZ) ≤ 9 * (X * cBZ) := by
    have : tE * (6 * cBZ) ≤ 6 * (X * cBZ) := by
      calc tE * (6 * cBZ) ≤ X * (6 * cBZ) := Nat.mul_le_mul_right _ htE
        _ = 6 * (X * cBZ) := by ring
    omega
  have t5 : Kw * (bX + 1) * cBZ ≤ 2 * Kw * (X * cBZ) := by
    calc Kw * (bX + 1) * cBZ ≤ Kw * (2 * X) * cBZ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 2 * Kw * (X * cBZ) := by ring
  have t8 : Kx * (v₁ + 1) * cBZ ≤ 9 * Kx * (X * cBZ) := by
    calc Kx * (v₁ + 1) * cBZ ≤ Kx * (9 * X) * cBZ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 9 * Kx * (X * cBZ) := by ring
  have eP : (K1 + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx) * (X * cBZ) = K1 * (X * cBZ) + 2 * (X * cBZ) + (a * Cf * (X * cBZ) + a * C₁ * (X * cBZ) + a * C₂ * (X * cBZ) + a * C₃ * (X * cBZ) +
      a * C₄ * (X * cBZ) + 2 * Ka * (X * cBZ)) + 9 * (X * cBZ) + 2 * Kw * (X * cBZ) + 3 * (X * cBZ) + (a * Cf * (X * cBZ) + a * C₁ * (X * cBZ) +
      a * C₂ * (X * cBZ) + a * C₃ * (X * cBZ) + a * C₄ * (X * cBZ) + 4 * Kb * (X * cBZ)) + 9 * Kx * (X * cBZ) := by ring
  have eQ : (K1 * cZL + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Ka * CL * cZL) + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cZL)) * Bd = K1 * cZL * Bd + (a * Cf * Bd + a * C₁ * Bd + a * C₂ * Bd + a * C₃ * Bd + a * C₄ * Bd +
      Ka * CL * cZL * Bd) + (a * Cf * Bd + a * C₁ * Bd + a * C₂ * Bd + a * C₃ * Bd + a * C₄ * Bd +
      Kb * CL * cZL * Bd) := by ring
  have h2' : k2 ≤ 2 * (X * cBZ) := by omega
  have h6' : k6 ≤ 3 * (X * cBZ) := by omega
  have hmain : k1 + (k2 + (k3 + (k4 + (k5 + (k6 + (k7 + k8)))))) ≤ (K1 + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx) * (X * cBZ) + (K1 * cZL + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Ka * CL * cZL) + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cZL)) * Bd := by
    rw [eP, eQ]; omega
  have eR : ((K1 + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx) + (K1 * cZL + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Ka * CL * cZL) + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cZL))) * X * cBZ + ((K1 + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx) + (K1 * cZL + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Ka * CL * cZL) + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cZL))) * Bd = (K1 + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx) * (X * cBZ) + (K1 * cZL + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Ka * CL * cZL) + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cZL)) * Bd + ((K1 * cZL + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Ka * CL * cZL) + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cZL)) * (X * cBZ) + (K1 + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx) * Bd) := by ring
  rw [eR]
  omega

/-! ### The generic composition -/

/-- The program of the generic composition. -/
def genP (P1 Pa Pw Pb Px : Prog) : Prog :=
  .seq P1 (.seq i0P (.seq Pa (.seq clrP (.seq Pw (.seq i1P (.seq Pb Px))))))

/--  **`BlocksHold → GenOfB`** (the top composition). -/
theorem genOfB_holds (hB : BlocksHold) : GenOfB := by
  intro Bd T S₁ S₂ S₃ S₄ hC h₁ h₂ h₃ h₄ ⟨csz, hsz⟩
  obtain ⟨Dc, hDc⟩ := COK.of_in hC
  obtain ⟨D₁, hD₁⟩ := SOK.of_in h₁
  obtain ⟨D₂, hD₂⟩ := SOK.of_in h₂
  obtain ⟨D₃, hD₃⟩ := SOK.of_in h₃
  obtain ⟨D₄, hD₄⟩ := SOK.of_in h₄
  have hS : ∀ j < 4, SOK Bd ((sel4 S₁ S₂ S₃ S₄) j) T ((sel4 D₁ D₂ D₃ D₄) j) := by
    intro j hj
    interval_cases j
    exacts [hD₁, hD₂, hD₃, hD₄]
  have hyps : Hyps Bd T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) Dc := ⟨hDc, hS⟩
  obtain ⟨hB1, hB2, hB3, hB4, hB5w, hB5x⟩ := hB
  obtain ⟨P1, K1, c1, hP1⟩ := hB1 Bd T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps
  obtain ⟨Pa, Ka, ca, hPa⟩ := pass_holds (gL := Lay.gB T Lay.kL0) (gB_mono (by unfold Lay.kL0; omega)) hS
    (hB2 Bd T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps false) (hB3 Bd T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps) (hB4 Bd T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps false)
  obtain ⟨Pb, Kb, cb, hPb⟩ := pass_holds (gL := Lay.gB T Lay.kL1) (gB_mono (by unfold Lay.kL1; omega)) hS
    (hB2 Bd T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps true) (hB3 Bd T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps) (hB4 Bd T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps true)
  obtain ⟨Pw, Kw, hPw⟩ := hB5w
  obtain ⟨Px, Kx, hPx⟩ := hB5x
  obtain ⟨Cf, hCf⟩ := hDc.cost
  obtain ⟨CL, hCL⟩ := hDc.lvB
  obtain ⟨C₁, hC₁⟩ := hD₁.cost
  obtain ⟨C₂, hC₂⟩ := hD₂.cost
  obtain ⟨C₃, hC₃⟩ := hD₃.cost
  obtain ⟨C₄, hC₄⟩ := hD₄.cost
  -- the constants
  obtain ⟨d, hd⟩ : ∃ d, d = 64 * (Lay.aL T + 65) := ⟨_, rfl⟩
  obtain ⟨cz, hcz⟩ : ∃ cz, cz = csz + d + c1 + ca + cb + 1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * (Ka + Kb + 1) * cz ^ 2 := ⟨_, rfl⟩
  obtain ⟨cY, hcY⟩ : ∃ c, c = K1 + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 +
      (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx := ⟨_, rfl⟩
  obtain ⟨cD, hcD⟩ : ∃ c, c = K1 * cB (Lay.Zlay T) + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ +
      Ka * CL * cB (Lay.Zlay T)) + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cB (Lay.Zlay T)) :=
    ⟨_, rfl⟩
  refine ⟨genP P1 Pa Pw Pb Px, cY + cD, cz, ?_⟩
  intro n p Uin hA
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = cz * Prm.Tb n p := ⟨_, rfl⟩
  rw [← hZ]
  have hTb : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  have hcz1 : 1 ≤ cz := by omega
  have hTbZ : Prm.Tb n p ≤ Z := by rw [hZ]; exact Nat.le_mul_of_pos_left _ hcz1
  have hZ7 : 7 ≤ Z := by omega
  have hc : ∀ c, c ≤ cz → c * Prm.Tb n p ≤ Z := fun c h => by rw [hZ]; exact Nat.mul_le_mul_right _ h
  -- the sizes
  obtain ⟨X, hX⟩ : ∃ X, X = (GwG S₁ S₂ S₃ S₄ n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin := ⟨_, rfl⟩
  have hXlt : X < 2 ^ (csz * Prm.Tb n p) := by rw [hX]; exact hsz n p Uin hA
  have hGl := _root_.LinearQuerySynthesis.IBC.W12h.gwG_length S₁ S₂ S₃ S₄ n p Uin
  have hHw : HwG S₁ S₂ S₃ S₄ n p Uin = (2 ^ n) ^ 2 + Aw n p + stH₁ n p Uin + S₁.sz n p Uin + S₂.sz n p Uin +
      S₃.sz n p Uin + S₄.sz n p Uin := rfl
  have hb2 : WireM.base2 n p (RS.rCh n p) Uin = Aw n p + (WireM.gates1 n p (RS.rCh n p) Uin).length := rfl
  have hNs : Nsz (sel4 S₁ S₂ S₃ S₄) n p Uin = WireM.base2 n p (RS.rCh n p) Uin + stH₁ n p Uin +
      ((S₁.circ n p Uin).length + S₁.sz n p Uin) + ((S₂.circ n p Uin).length + S₂.sz n p Uin) +
      ((S₃.circ n p Uin).length + S₃.sz n p Uin) + ((S₄.circ n p Uin).length + S₄.sz n p Uin) := rfl
  have hb4 : bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4 = WireM.base2 n p (RS.rCh n p) Uin + (S₁.circ n p Uin).length +
      (S₂.circ n p Uin).length + (S₃.circ n p Uin).length + (S₄.circ n p Uin).length := rfl
  have hNX : Nsz (sel4 S₁ S₂ S₃ S₄) n p Uin ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hBig : 64 * (Nsz (sel4 S₁ S₂ S₃ S₄) n p Uin + Lay.aL T + 64) < 2 ^ Z := by
    have h1 : Nsz (sel4 S₁ S₂ S₃ S₄) n p Uin + Lay.aL T + 64 ≤ (Lay.aL T + 65) * (X + 1) := by
      have : (Lay.aL T + 65) * (X + 1) = Lay.aL T * X + Lay.aL T + 65 * X + 65 := by ring
      omega
    have h2 : d < 2 ^ d := Nat.lt_two_pow_self
    have h3 : X + 1 ≤ 2 ^ (csz * Prm.Tb n p) := hXlt
    have h4 : d + csz * Prm.Tb n p ≤ Z := by
      have e : (csz + d + c1 + ca + cb + 1) * Prm.Tb n p =
          csz * Prm.Tb n p + d * Prm.Tb n p + (c1 + ca + cb + 1) * Prm.Tb n p := by ring
      have : d ≤ d * Prm.Tb n p := Nat.le_mul_of_pos_right _ (by omega)
      rw [hZ, hcz, e]; omega
    have h5 : 64 * (Nsz (sel4 S₁ S₂ S₃ S₄) n p Uin + Lay.aL T + 64) ≤ d * (X + 1) := by
      rw [hd, Nat.mul_assoc]; exact Nat.mul_le_mul_left 64 h1
    calc 64 * (Nsz (sel4 S₁ S₂ S₃ S₄) n p Uin + Lay.aL T + 64) ≤ d * (X + 1) := h5
      _ < 2 ^ d * (X + 1) := Nat.mul_lt_mul_of_pos_right h2 (by omega)
      _ ≤ 2 ^ d * 2 ^ (csz * Prm.Tb n p) := Nat.mul_le_mul_left _ h3
      _ = 2 ^ (d + csz * Prm.Tb n p) := by rw [pow_add]
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) h4
  have hBZ : bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4 + 8 ≤ X + 8 := by omega
  have hbX : 4 * (bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4 + 64) < 2 ^ Z := by omega
  -- 1. the setup
  obtain ⟨⟨u1B, u1z, u1L, u1o⟩, k1⟩ := hP1 n p Uin hA Z (hc c1 (by omega)) (St.init (inU n p Uin)) rfl
  set s1 := (P1.run (St.init (inU n p Uin))).val with hs1
  -- 2. v := 0, mode := 0
  obtain ⟨e2, k2⟩ := i0P_spec hZ7 s1
  set s2 := (i0P.run s1).val with hs2
  have hB2' : Base T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) n p Uin s2 :=
    Base_congr u1B (fun r hr => by
      rw [e2, setReg_reg_of_ne _ _ (by unfold BReg at hr; omega), setReg_reg_of_ne _ _ (by unfold BReg at hr; omega)])
      (fun A _ _ => by rw [e2]; rfl)
  -- 3. the count pass
  obtain ⟨⟨pa_out, pa_rB, -, pa_t, pa_z, pa_B, pa_fr⟩, k3⟩ := hPa n p Uin hA Z 0 (hc ca (by omega))
    (Nat.two_pow_pos Z) hBig s2
    ⟨by rw [e2, setReg_reg_of_ne _ _ (by decide), _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl, by rw [e2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl, hB2',
      fun i => by rw [e2]; exact u1z i, fun A h1 h2 i => by
        rw [e2]; exact u1L A h1 (by unfold Lay.aL Lay.gB at *; unfold Lay.kL0 at *; omega) i⟩
  set s3 := (Pa.run s2).val with hs3
  -- 4. clear array 2
  have htE : tEnd (sel4 S₁ S₂ S₃ S₄) n p Uin ≤ S₄.sz n p Uin := _root_.LinearQuerySynthesis.IBC.W1k.stH_ge _ _ _
  obtain ⟨⟨c4z, c4A, c4r, c4o⟩, k4⟩ := clrP_spec (tp := tEnd (sel4 S₁ S₂ S₃ S₄) n p Uin) hZ7 (by omega) s3 pa_t pa_z s3 rfl
  set s4 := (clrP.run s3).val with hs4
  -- 5. the width
  obtain ⟨⟨w5V, w5o, w5r, w5a⟩, k5⟩ := hPw Z (bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4) hbX s4
    (by show s4.reg Lay.rB = _; rw [c4r _ (by unfold Lay.rB; omega) (by unfold Lay.rB; omega)]; exact pa_rB)
  set s5 := (Pw.run s4).val with hs5
  obtain ⟨v₁, hv₁⟩ : ∃ v, v = 3 + Nat.clog 2 (bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4 + 4) := ⟨_, rfl⟩
  have hv1a : v₁ ≤ bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4 + 7 := by have := _root_.LinearQuerySynthesis.IBC.W1gb.clog_le_self (bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4 + 4); omega
  have hv1b : v₁ ≤ Z + 3 := by
    have : Nat.clog 2 (bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4 + 4) ≤ Z := Nat.clog_le_of_le_pow (by omega)
    omega
  have hcB := cB_ge Z
  have hv1c : v₁ ≤ cB Z := by omega
  have hv1 : v₁ < 2 ^ Z := by omega
  -- 6. v := reg rV, mode := 1
  obtain ⟨e6, k6⟩ := i1P_spec hZ7 hv1 s5 (by rw [w5V, hv₁])
  set s6 := (i1P.run s5).val with hs6
  have r6 : ∀ r, r ≠ 0 → r ≠ 3 → r ≠ 8 → r ≠ 9 → r ≠ Lay.rV → (16 ≤ r ∧ r < 44) → s6.reg r = s3.reg r :=
    fun r h0 h3 h8 h9 hV hr => by
      rw [e6, setReg_reg_of_ne _ _ h3, setReg_reg_of_ne _ _ h0, w5r r (Or.inr (Or.inr hr)) hV, c4r r h8 h9]
  have a6 : ∀ A, A ≠ 2 → s6.arr A = s3.arr A := fun A h => by rw [e6]; show s5.arr A = _; rw [w5a, c4A A h]
  have hB6 : Base T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) n p Uin s6 :=
    Base_congr pa_B (fun r hr => r6 r (by unfold BReg at hr; omega) (by unfold BReg at hr; omega)
      (by unfold BReg at hr; omega) (by unfold BReg at hr; omega) (by unfold BReg Lay.rV at *; omega)
      (by unfold BReg at hr; omega)) (fun A h8 _ => a6 A (by omega))
  -- 7. the emit pass
  obtain ⟨⟨pb_out, pb_rB, pb_rO, -, -, -, pb_fr⟩, k7⟩ := hPb n p Uin hA Z v₁ (hc cb (by omega)) hv1 hBig s6
    ⟨by rw [e6, setReg_reg_of_ne _ _ (by decide), _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same], by rw [e6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl, hB6,
      fun i => by rw [e6]; show s5.arr 2 i = _; rw [w5a]; exact c4z i, fun A h1 h2 i => by
        have hA8 : 8 ≤ A := le_trans (_root_.LinearQuerySynthesis.IBC.W1u.eight_le_gB T _) h1
        rw [a6 A (by omega), pa_fr.2 A (by unfold Lay.aL Lay.gB at *; unfold Lay.kL1 at *; omega) hA8
          (by unfold Lay.gB at *; unfold Lay.kL0 Lay.kL1 at *; omega), e2]
        exact u1L A (by unfold Lay.gB at *; unfold Lay.kL0 Lay.kL1 at *; omega)
          (by unfold Lay.aL Lay.gB at *; unfold Lay.kL1 at *; omega) i⟩
  set s7 := (Pb.run s6).val with hs7
  -- 8. the three gates
  have ho : ∀ j < 4, oJ (sel4 S₁ S₂ S₃ S₄) n p Uin j < bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4 := fun j hj => by
    have := oJ_lt (hS j hj) hA
    interval_cases j <;> simp only [bse] at this ⊢ <;> omega
  obtain ⟨x8o, k8⟩ := hPx Z v₁ (bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4) (fun j => oJ (sel4 S₁ S₂ S₃ S₄) n p Uin j)
    (by have := ho 0 (by decide); have := ho 1 (by decide); have := ho 2 (by decide); have := ho 3 (by decide)
        omega) s7
    ⟨by rw [pb_fr.1 0 (Or.inl rfl), e6, setReg_reg_of_ne _ _ (by decide), _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same], pb_rB, pb_rO⟩
  set s8 := (Px.run s7).val with hs8
  -- the run
  have hrun : (genP P1 Pa Pw Pb Px).run (St.init (inU n p Uin)) =
      ⟨s8, (P1.run (St.init (inU n p Uin))).cost + ((i0P.run s1).cost + ((Pa.run s2).cost + ((clrP.run s3).cost +
        ((Pw.run s4).cost + ((i1P.run s5).cost + ((Pb.run s6).cost + (Px.run s7).cost))))))⟩ := rfl
  rw [hrun]
  refine ⟨?_, ?_⟩
  · -- the tape
    dsimp only
    rw [x8o, pb_out, e6]
    show s5.out ++ _ ++ _ = _
    rw [w5o, c4o, pa_out, e2]
    show s1.out ++ _ ++ _ ++ _ = _
    rw [u1o, width_GwG, serial_GwG, ← hv₁]
    simp only [tape1, tapeJ, tapeOf, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append,
      List.append_assoc]
  · -- the cost
    obtain ⟨cBZ, hcBZ⟩ : ∃ c, c = cB Z := ⟨_, rfl⟩
    have hTbc : cB (Prm.Tb n p) ≤ cB Z := cB_mono hTbZ
    have hczc : cB Z ≤ cz ^ 2 * cB (Prm.Tb n p) := by rw [hZ]; exact cB_mul_le hcz1
    have ha1 : 1 ≤ a := by rw [ha]; exact a_pos hcz1
    have hm : ∀ K' w, K' ≤ Ka + Kb → w ≤ cB Z → K' * (w + cB Z) ≤ a * cB (Prm.Tb n p) := fun K' w hK hw => by
      rw [ha]; exact mult_le hK hw hczc
    have hsY : ∀ x, x ≤ X → x * cB (Prm.Tb n p) ≤ X * cB Z := fun x hx => Nat.mul_le_mul hx hTbc
    have hF : ∀ K' w, K' ≤ Ka + Kb → w ≤ cB Z →
        fCost n p Uin (K' * (w + cB Z)) ≤ a * Cf * (X * cB Z) + a * Cf * Bd n p := fun K' w hK hw =>
      conv_le (stepsCostM_le_mul _ _ _ (hm K' w hK hw) ha1 _ _)
        (by rw [← stepsCost_eq]; exact hCf n p Uin hA) (hsY _ (by omega))
    have hG1 : ∀ K' w, K' ≤ Ka + Kb → w ≤ cB Z → gCost (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) n p Uin (K' * (w + cB Z)) 0 ≤
        a * C₁ * (X * cB Z) + a * C₁ * Bd n p := fun K' w hK hw =>
      conv_le (stepsCostM_le_mul _ _ _ (hm K' w hK hw) ha1 _ _)
        (by rw [← stepsCost_eq]; exact hC₁ n p Uin hA) (hsY _ (by omega))
    have hG2 : ∀ K' w, K' ≤ Ka + Kb → w ≤ cB Z → gCost (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) n p Uin (K' * (w + cB Z)) 1 ≤
        a * C₂ * (X * cB Z) + a * C₂ * Bd n p := fun K' w hK hw =>
      conv_le (stepsCostM_le_mul _ _ _ (hm K' w hK hw) ha1 _ _)
        (by rw [← stepsCost_eq]; exact hC₂ n p Uin hA) (hsY _ (by omega))
    have hG3 : ∀ K' w, K' ≤ Ka + Kb → w ≤ cB Z → gCost (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) n p Uin (K' * (w + cB Z)) 2 ≤
        a * C₃ * (X * cB Z) + a * C₃ * Bd n p := fun K' w hK hw =>
      conv_le (stepsCostM_le_mul _ _ _ (hm K' w hK hw) ha1 _ _)
        (by rw [← stepsCost_eq]; exact hC₃ n p Uin hA) (hsY _ (by omega))
    have hG4 : ∀ K' w, K' ≤ Ka + Kb → w ≤ cB Z → gCost (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) n p Uin (K' * (w + cB Z)) 3 ≤
        a * C₄ * (X * cB Z) + a * C₄ * Bd n p := fun K' w hK hw =>
      conv_le (stepsCostM_le_mul _ _ _ (hm K' w hK hw) ha1 _ _)
        (by rw [← stepsCost_eq]; exact hC₄ n p Uin hA) (hsY _ (by omega))
    show _ ≤ (cY + cD) * ((GwG S₁ S₂ S₃ S₄ n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin) * cB Z + (cY + cD) * Bd n p
    rw [← hX, hcY, hcD]
    exact top_cost_arith k1 k2 k3 k4 k5 k6 k7 k8
      (hF Ka 0 (by omega) (by omega)) (hG1 Ka 0 (by omega) (by omega)) (hG2 Ka 0 (by omega) (by omega))
      (hG3 Ka 0 (by omega) (by omega)) (hG4 Ka 0 (by omega) (by omega))
      (hF Kb v₁ (by omega) hv1c) (hG1 Kb v₁ (by omega) hv1c) (hG2 Kb v₁ (by omega) hv1c)
      (hG3 Kb v₁ (by omega) hv1c) (hG4 Kb v₁ (by omega) hv1c)
      (hCL n p) hX1 hNX (by omega) (by omega) hv1c hv1a

end W1k

end IBC

end LinearQuerySynthesis

