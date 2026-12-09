import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Arith
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TAC
import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.LvTab
import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.Frame

set_option autoImplicit false

/-!
# The times of the column writers within `BdA2`

With `Q = n + p + 1`, `X = cB Y`, the level unit `Vu = Q³ X` and the stage unit `Mu = (n + 1) Q³ X`:

* the charges of one operation, the schedule and the evaluator: `cBn10`, `cBZ0`, `cBZ1`, `opC_ZT`
  (`opC (ZT n p) ≤ 2^71 Q³`), `sc_n10`, `sc_ZT`;
* `cDim_le`, `cLvAt_le`, `cIt_le`, `cLoop_le`, `cw1_le`, `cSt_le`, `cTab_le`; **`lvTab_cost`**: a level
  table costs at most `2^98 · Mu`;
* **`Mu_le_BdA2`**: `(n + 1) Q³ vA2 ≤ BdA2 n p` (`BdA2 = N² (N + p) Q² vA2²`, `n + 1 ≤ N`), and
  `cB (Zi + 20) ≤ 1681 cB Zi`; **`to_bd`**: `c ≤ K · Mu n p (Zi + 20)` gives `c ≤ 1681 K · BdA2 n p · cB Zi`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12n

open Exec Gen Refined W1jB W1ga W12m D12

section Cost

variable (n p Y : ℕ)

/-- The level unit `Q³ · cB Y`. -/
abbrev Vu : ℕ := (n + p + 1) ^ 3 * cB Y

/-- The stage unit `(n + 1) · Q³ · cB Y`. -/
abbrev Mu : ℕ := (n + 1) * Vu n p Y

/-- `Q² · cB Y`. -/
abbrev Wu : ℕ := (n + p + 1) ^ 2 * cB Y

theorem cB_ge1 : Y + 1 ≤ cB Y ∧ 4 ≤ cB Y := by
  have h : 2 * Y + 1 ≤ (2 * Y + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  unfold cB; constructor <;> omega

theorem cBn10 : cB (n + 10) ≤ 1764 * (n + p + 1) ^ 2 := by
  have h : 2 * (n + 10) + 1 ≤ 21 * (n + p + 1) := by omega
  have := Nat.pow_le_pow_left h 2
  unfold cB
  calc 4 * (2 * (n + 10) + 1) ^ 2 ≤ 4 * (21 * (n + p + 1)) ^ 2 := Nat.mul_le_mul_left _ this
    _ = 1764 * (n + p + 1) ^ 2 := by ring

theorem ZT_le' : ZT n p + 2 ≤ 2 ^ 21 * (n + p + 1) := by unfold ZT; simp only [pow_one]; omega

theorem cBZ1 : cB (ZT n p + 1) ≤ 2 ^ 48 * (n + p + 1) ^ 2 := by
  have h : 2 * (ZT n p + 1) + 1 ≤ 2 ^ 23 * (n + p + 1) := by have := ZT_le' n p; omega
  have := Nat.pow_le_pow_left h 2
  unfold cB
  calc 4 * (2 * (ZT n p + 1) + 1) ^ 2 ≤ 4 * (2 ^ 23 * (n + p + 1)) ^ 2 := Nat.mul_le_mul_left _ this
    _ = 2 ^ 48 * (n + p + 1) ^ 2 := by ring

theorem cBZ0 : cB (ZT n p) ≤ 2 ^ 48 * (n + p + 1) ^ 2 := (cB_mono (by omega)).trans (cBZ1 n p)

theorem opC_ZT : AE.opC (ZT n p) ≤ 2 ^ 71 * (n + p + 1) ^ 3 := by
  unfold AE.opC
  have h1 := ZT_le' n p
  have h2 := cBZ1 n p
  calc 4 * (ZT n p + 2) * cB (ZT n p + 1) ≤ 4 * (2 ^ 21 * (n + p + 1)) * (2 ^ 48 * (n + p + 1) ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = 2 ^ 71 * (n + p + 1) ^ 3 := by ring

/-- The units compared. -/
theorem units : cB Y ≤ Wu n p Y ∧ (n + p + 1) ^ 2 ≤ Wu n p Y ∧ n + p + 1 ≤ (n + p + 1) ^ 2 ∧
    Wu n p Y ≤ Vu n p Y ∧ Vu n p Y ≤ Mu n p Y ∧ (n + p + 1) * Wu n p Y = Vu n p Y := by
  have hX := (cB_ge1 Y).2
  have hQ : 1 ≤ n + p + 1 := by omega
  have q2 : 1 ≤ (n + p + 1) ^ 2 := Nat.one_le_pow _ _ hQ
  have q23 : (n + p + 1) ^ 2 ≤ (n + p + 1) ^ 3 := Nat.pow_le_pow_right hQ (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc cB Y = 1 * cB Y := by ring
      _ ≤ (n + p + 1) ^ 2 * cB Y := Nat.mul_le_mul_right _ q2
  · calc (n + p + 1) ^ 2 = (n + p + 1) ^ 2 * 1 := by ring
      _ ≤ (n + p + 1) ^ 2 * cB Y := Nat.mul_le_mul_left _ (by omega)
  · exact Nat.le_self_pow (by norm_num) _
  · exact Nat.mul_le_mul_right _ q23
  · calc Vu n p Y = 1 * Vu n p Y := by ring
      _ ≤ (n + 1) * Vu n p Y := Nat.mul_le_mul_right _ (by omega)
  · unfold Wu Vu; ring

theorem ev_le (o : ℕ) : 8 * (o + 1) * AE.opC (ZT n p) * cB Y ≤ 8 * (o + 1) * 2 ^ 71 * Vu n p Y := by
  have h := opC_ZT n p
  calc 8 * (o + 1) * AE.opC (ZT n p) * cB Y ≤ 8 * (o + 1) * (2 ^ 71 * (n + p + 1) ^ 3) * cB Y :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = 8 * (o + 1) * 2 ^ 71 * Vu n p Y := by unfold Vu; ring

theorem sc_n10 : sc Y (n + 10) ≤ 1800 * Wu n p Y := by
  obtain ⟨u1, u2, u3, _, _, _⟩ := units n p Y
  have h1 := (cB_ge1 Y).1
  have h2 := cBn10 n p
  show 3 * (Y + (n + 10) + 1) + cB (n + 10) ≤ _
  omega

theorem sc_ZT : sc Y (ZT n p) ≤ 2 ^ 50 * Wu n p Y ∧ sc Y (ZT n p + 1) ≤ 2 ^ 50 * Wu n p Y := by
  obtain ⟨u1, u2, u3, _, _, _⟩ := units n p Y
  have h1 := (cB_ge1 Y).1
  have h2 := cBZ0 n p
  have h3 := cBZ1 n p
  have h4 := ZT_le' n p
  constructor
  · show 3 * (Y + ZT n p + 1) + cB (ZT n p) ≤ _; omega
  · show 3 * (Y + (ZT n p + 1) + 1) + cB (ZT n p + 1) ≤ _; omega

/-- A product `m · S` with `m ≤ a Q` and `S ≤ b Q² X` is at most `a b Vu`. -/
theorem prod_le {m S a b : ℕ} (hm : m ≤ a * (n + p + 1)) (hS : S ≤ b * Wu n p Y) :
    m * S ≤ a * b * Vu n p Y := by
  have e := (units n p Y).2.2.2.2.2
  calc m * S ≤ (a * (n + p + 1)) * (b * Wu n p Y) := Nat.mul_le_mul hm hS
    _ = a * b * ((n + p + 1) * Wu n p Y) := by ring
    _ = a * b * Vu n p Y := by rw [e]


theorem stuff_le : cB (n + 10) + 3 * (Y + (n + 10) + 1) + cB (n + 10) ≤ 3600 * Wu n p Y ∧
    6 * cB (n + 10) + 15 * (Y + (n + 10) + 1) ≤ 11000 * Wu n p Y ∧
    7 * cB (n + 10) + 16 * (Y + n + 11) ≤ 13000 * Wu n p Y := by
  obtain ⟨u1, u2, u3, _, _, _⟩ := units n p Y
  have h1 := (cB_ge1 Y).1
  have h2 := cBn10 n p
  refine ⟨by omega, by omega, by omega⟩

theorem cDim_le : cDim n Y ≤ 2 ^ 22 * Vu n p Y := by
  obtain ⟨u1, u2, u3, u4, _, _⟩ := units n p Y
  have h1 := (cB_ge1 Y).1
  obtain ⟨s1, s2, _⟩ := stuff_le n p Y
  have p1 := prod_le n p Y (m := n) (a := 1) (by omega) s1
  have p2 := prod_le n p Y (m := Prm.J n) (a := 180) (_root_.LinearQuerySynthesis.Refined.GateX.J_le n p) s2
  have h3 := sc_n10 n p Y
  unfold cDim
  omega

theorem cpE_ops' : (ge cpE 0).ops + 1 = 28 := by decide

theorem cLvAt_le : cLvAt n p Y ≤ 2 ^ 80 * Vu n p Y := by
  obtain ⟨u1, u2, u3, u4, _, _⟩ := units n p Y
  have h1 := (cB_ge1 Y).1
  have h2 := cDim_le n p Y
  have h3 := sc_n10 n p Y
  have h4 := ev_le n p Y (ge cpE 0).ops
  rw [cpE_ops'] at h4
  unfold cLvAt
  rw [cpE_ops']
  omega

theorem cIt_le (cb : ℕ) : cIt n p Y cb ≤ 2 ^ 85 * Vu n p Y + cb := by
  obtain ⟨u1, u2, u3, u4, _, _⟩ := units n p Y
  have h2 := cLvAt_le n p Y
  have h3 := (sc_ZT n p Y).1
  have o0 := cnE_ops0
  have o1 := cnE_ops1
  have e0 := ev_le n p Y (ge cnE 0).ops
  have e1 := ev_le n p Y (ge cnE 1).ops
  have m0 : 8 * ((ge cnE 0).ops + 1) * 2 ^ 71 * Vu n p Y ≤ 8 * 132 * 2 ^ 71 * Vu n p Y :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  have m1 : 8 * ((ge cnE 1).ops + 1) * 2 ^ 71 * Vu n p Y ≤ 8 * 132 * 2 ^ 71 * Vu n p Y :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  unfold cIt
  omega

theorem cBW (Y : ℕ) : cB (Y + n + 10) ≤ 2 * cB Y + 2 * cB (n + 10) := by
  have e : 2 * (Y + n + 10) + 1 ≤ (2 * Y + 1) + (2 * (n + 10) + 1) := by omega
  have h1 := Nat.pow_le_pow_left e 2
  have h2 : ((2 * Y + 1) + (2 * (n + 10) + 1)) ^ 2 ≤ 2 * (2 * Y + 1) ^ 2 + 2 * (2 * (n + 10) + 1) ^ 2 := by
    zify; nlinarith [sq_nonneg ((2 * (Y : ℤ) + 1) - (2 * ((n : ℤ) + 10) + 1))]
  unfold cB; omega

theorem cLoop_le (cb : ℕ) : cLoop n p Y cb ≤ 2 ^ 95 * Mu n p Y + 180 * (n + 1) * cb := by
  obtain ⟨u1, u2, u3, u4, u5, _⟩ := units n p Y
  have h1 := (cB_ge1 Y).1
  have h2 := cIt_le n p Y cb
  have h3 := cBW n Y
  have h4 := cBn10 n p
  have hJ := _root_.LinearQuerySynthesis.Refined.GateX.J_le n p
  have hS : cB (Y + n + 10) + cIt n p Y cb ≤ 2 ^ 86 * Vu n p Y + cb := by omega
  have hp : Prm.J n * (cB (Y + n + 10) + cIt n p Y cb) ≤ 180 * (n + 1) * (2 ^ 86 * Vu n p Y + cb) :=
    Nat.mul_le_mul (by have := Prm.J_le n; omega) hS
  have e : 180 * (n + 1) * (2 ^ 86 * Vu n p Y + cb) = 180 * 2 ^ 86 * Mu n p Y + 180 * (n + 1) * cb := by
    unfold Mu; ring
  unfold cLoop
  omega

theorem rE_ops'' : rE.ops + 1 ≤ 8 := by decide

theorem cw1_le : cw1 n p Y ≤ 2 ^ 80 * Mu n p Y := by
  obtain ⟨u1, u2, u3, u4, u5, _⟩ := units n p Y
  have h1 := (cB_ge1 Y).1
  obtain ⟨s1, s2, s3⟩ := stuff_le n p Y
  have p1 := prod_le n p Y (m := n) (a := 1) (by omega) s1
  have p2 := prod_le n p Y (m := Prm.J n - 1) (a := 180) (by have := _root_.LinearQuerySynthesis.Refined.GateX.J_le n p; omega) s2
  have p3 := prod_le n p Y (m := 181 * n + 5) (a := 186) (by omega) s3
  have h3 := (sc_ZT n p Y).1
  have e0 := ev_le n p Y rE.ops
  have m0 : 8 * (rE.ops + 1) * 2 ^ 71 * Vu n p Y ≤ 8 * 8 * 2 ^ 71 * Vu n p Y :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rE_ops''))
  unfold cw1
  simp only [sc] at h3 ⊢
  omega

theorem cSt_le : cSt n p Y ≤ 2 ^ 97 * Mu n p Y := by
  obtain ⟨u1, u2, u3, u4, u5, _⟩ := units n p Y
  have h1 := (cB_ge1 Y).1
  have h2 := cw1_le n p Y
  have h3 := cLoop_le n p Y 0
  have h4 := (sc_ZT n p Y).1
  have h5 := ZT_le' n p
  have e0 := ev_le n p Y (ge c0E 0).ops
  have o0 := c0E_ops
  have m0 : 8 * ((ge c0E 0).ops + 1) * 2 ^ 71 * Vu n p Y ≤ 8 * 133 * 2 ^ 71 * Vu n p Y :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  have hz : ZT n p ≤ 2 ^ 21 * Wu n p Y := by
    have : n + p + 1 ≤ Wu n p Y := u3.trans u2
    omega
  unfold cSt
  simp only [Nat.mul_zero, Nat.add_zero] at h3
  omega

theorem cTab_le (e : AE) (hops : e.ops ≤ 1100) : cTab n p Y e ≤ 2 ^ 85 * Vu n p Y := by
  obtain ⟨u1, u2, u3, u4, _, _⟩ := units n p Y
  have h1 := (cB_ge1 Y).1
  have h3 := (sc_ZT n p Y).2
  have h5 := ZT_le' n p
  have e0 := ev_le n p Y e.ops
  have m0 : 8 * (e.ops + 1) * 2 ^ 71 * Vu n p Y ≤ 8 * 1101 * 2 ^ 71 * Vu n p Y :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  have hz : ZT n p ≤ 2 ^ 21 * Wu n p Y := by
    have : n + p + 1 ≤ Wu n p Y := u3.trans u2
    omega
  unfold cTab
  omega

/-- **A level table costs at most `2^99 · Mu`.** -/
theorem lvTab_cost (e : AE) (hops : e.ops ≤ 1100) :
    cSt n p Y + cLoop n p Y (cTab n p Y e) ≤ 2 ^ 99 * Mu n p Y := by
  have h1 := cSt_le n p Y
  have h2 := cLoop_le n p Y (cTab n p Y e)
  have h3 := cTab_le n p Y e hops
  have hp : 180 * (n + 1) * cTab n p Y e ≤ 180 * 2 ^ 85 * Mu n p Y := by
    calc 180 * (n + 1) * cTab n p Y e ≤ 180 * (n + 1) * (2 ^ 85 * Vu n p Y) := Nat.mul_le_mul_left _ h3
      _ = 180 * 2 ^ 85 * Mu n p Y := by unfold Mu; ring
  omega

end Cost

/-! ### The budget -/


theorem SA2_ge (n p : ℕ) : (n + 1) * (n + p + 1) ^ 3 ≤ SA2 n p := by
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 := _root_.LinearQuerySynthesis.IBC.W12f.b_le_B n p
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  unfold SA2
  calc (n + 1) * (n + p + 1) ^ 3 = ((n + 1) * (n + p + 1)) * (n + p + 1) ^ 2 := by ring
    _ ≤ ((2 ^ n) ^ 2 * (2 ^ n + p)) * (n + p + 1) ^ 2 := by
        refine Nat.mul_le_mul_right _ ?_
        calc (n + 1) * (n + p + 1) ≤ 2 ^ n * (2 ^ n + p) := Nat.mul_le_mul h1 h2
          _ ≤ (2 ^ n) ^ 2 * (2 ^ n + p) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2 := by ring


/-- **The stage unit within the budget.** -/
theorem Mu_le_BdA2 (n p : ℕ) : (n + 1) * (n + p + 1) ^ 3 * vA2 n p ≤ BdA2 n p := by
  have h := SA2_ge n p
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  unfold BdA2
  calc (n + 1) * (n + p + 1) ^ 3 * vA2 n p ≤ SA2 n p * vA2 n p := Nat.mul_le_mul_right _ h
    _ ≤ SA2 n p * vA2 n p ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)


/-- **A time `K · Mu` at the width `Zi + 20` is within `1681 K · BdA2 · cB Zi`.** -/
theorem to_bd (n p Zi K c : ℕ) (h : c ≤ K * Mu n p (Zi + 20)) : c ≤ K * 1681 * BdA2 n p * cB Zi := by
  have h1 : (n + 1) * (n + p + 1) ^ 3 ≤ BdA2 n p := by
    have := Mu_le_BdA2 n p
    have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
    calc (n + 1) * (n + p + 1) ^ 3 = (n + 1) * (n + p + 1) ^ 3 * 1 := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ hv).trans this
  have h2 := _root_.LinearQuerySynthesis.IBC.W12m.cB_shift Zi
  calc c ≤ K * Mu n p (Zi + 20) := h
    _ = K * ((n + 1) * (n + p + 1) ^ 3) * cB (Zi + 20) := by unfold Mu Vu; ring
    _ ≤ K * BdA2 n p * (1681 * cB Zi) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = K * 1681 * BdA2 n p * cB Zi := by ring

end W12n

end IBC

end LinearQuerySynthesis

