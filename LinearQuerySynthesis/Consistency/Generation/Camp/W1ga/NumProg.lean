import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.NumG

set_option autoImplicit false

/-!
`atP b`, from `n, p` in registers `0, 1`: `n, p` into `b, b + 1`; `J`, `d₀` into `b + 2`, `b + 5` (`schedP`); the value width `ZG = 10^8 (n + p + 1) + 2` into `b + 4`; `L`, `0`, `size L + 3` into
`b + 10 … b + 12` (evaluator); `gS = ∑_{u<L} e_{u+1}` into `b + 3` by a loop of `L` evaluations of `eEu` at the
small width `size L + 3`.

**`atP_ht`**: the atoms in place (`AtOK`), registers below `b`, arrays and tape kept, time `atCost`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ga

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB

/-! ### The program -/

/-- `ZG = 10^8 (n + p + 1) + 2` into register `b + 4`. -/
def zP (b : ℕ) : Prog :=
  .seq (.ins (.op .add (.reg (b + 4)) (.reg 0) (.reg 1)))
    (.seq (.ins (.op .add (.reg (b + 4)) (.reg (b + 4)) (.imm 1)))
      (.seq (.ins (.op .mul (.reg (b + 4)) (.reg (b + 4)) (.imm 100000000)))
        (.ins (.op .add (.reg (b + 4)) (.reg (b + 4)) (.imm 2)))))

/-- One step of the sum `gS`: `t := e_{u+1}`, `G := G + t`, `u := u + 1`. -/
def gBody (b : ℕ) : Prog :=
  .seq (evP (b + 10) 2 (b + 12) (b + 16) (b + 13) eEu)
    (.seq (.ins (.op .add (.reg (b + 3)) (.reg (b + 3)) (.reg (b + 13))))
      (.ins (.op .add (.reg (b + 11)) (.reg (b + 11)) (.imm 1))))

/-- **The atoms** `n, p, J, gS` into `b … b + 3`, `ZG` into `b + 4`, `d₀` into `b + 5`. -/
def atP (b : ℕ) : Prog :=
  .seq (.ins (.mov (.reg b) (.reg 0)))
    (.seq (.ins (.mov (.reg (b + 1)) (.reg 1)))
      (.seq (schedP (b + 5) (b + 2) (b + 6) (b + 7) (b + 8))
        (.seq (zP b)
          (.seq (evPL b 3 (b + 4) (b + 64) (b + 10) [lE, .lit 0, eZs])
            (.seq (.ins (.mov (.reg (b + 3)) (.imm 0)))
              (.rep (.reg (b + 10)) (gBody b)))))))

/-! ### State facts -/

/-- The registers below `b`, the arrays and the tape of `s0`. -/
def Keep0 (b : ℕ) (s0 s : St) : Prop := (∀ j < b, s.reg j = s0.reg j) ∧ s.arr = s0.arr ∧ s.out = s0.out

/-- **The atoms in place** after `atP`. -/
def AtOK (b n p : ℕ) (s0 s : St) : Prop :=
  Keep0 b s0 s ∧ s.reg b = n ∧ s.reg (b + 1) = p ∧ s.reg (b + 2) = Prm.J n ∧ s.reg (b + 3) = gS n p ∧
    s.reg (b + 4) = ZG n p ∧ s.reg (b + 5) = Prm.d₀ n

/-- The small width. -/
abbrev Zs (n p : ℕ) : ℕ := (Prm.L n p).size + 3

/-- The time of one step of the sum. -/
def gStepCost (n p Zj : ℕ) : ℕ :=
  8 * (5 + 1) * AE.opC (Zs n p) * cB Zj + 2 * (3 * (Zj + 2 * Zs n p + 1) + cB (2 * Zs n p))

/-- **The time of `atP`.** -/
def atCost (n p Zj : ℕ) : ℕ :=
  2 * (Zj + ZG n p + 1) + (2 * (Zj + ZG n p + 1) + ((181 * n + 5) * (7 * cB (n + 10) + 16 * (Zj + n + 11)) +
    (4 * (3 * (Zj + ZG n p + 1) + cB (ZG n p)) +
      (8 * (opsL [lE, .lit 0, eZs] + [lE, .lit 0, eZs].length) * AE.opC (ZG n p) * cB Zj +
        (2 * (Zj + ZG n p + 1) +
          (2 * (Zj + Zs n p) + 2 + Prm.L n p * (cB (Zj + Zs n p) + gStepCost n p Zj)))))))

theorem ZG_lt (n p : ℕ) : ZG n p < 2 ^ ZG n p := Nat.lt_two_pow_self

theorem le_ZG (n p : ℕ) : n + p + 1 ≤ ZG n p := by rw [ZG_eq]; omega

theorem lt_pow_ZG {x : ℕ} {n p : ℕ} (h : x ≤ ZG n p) : x < 2 ^ ZG n p := lt_of_le_of_lt h (ZG_lt n p)


/-- One operation into a register, from a register and an operand with known values. -/
theorem opReg {o : Op} {d x : ℕ} {a : Arg} {s : St} {Zj D vx va r : ℕ} (hd : d < 2 ^ Zj) (hx : x < 2 ^ Zj)
    (hvx : s.reg x = vx) (hva : a.val s = va) (haOK : ArgOK Zj D s a) (hr : o.app (vx : ℤ) (va : ℤ) = r)
    (hvxD : vx < 2 ^ D) (hrD : r < 2 ^ D) :
    ((Prog.ins (.op o (.reg d) (.reg x) a)).run s).val = s.setReg d r ∧
      ((Prog.ins (.op o (.reg d) (.reg x) a)).run s).cost ≤ 3 * (Zj + D + 1) + cB D := by
  have hv : (Arg.reg x).val s = vx := hvx
  refine ⟨by rw [run_op_val, hv, hva, hr], ?_⟩
  exact op_cost o d (.reg x) a s hd ⟨hx, _root_.LinearQuerySynthesis.IBC.W1jB.natAbs_lt_of hvx hvxD⟩ haOK (by rw [hv, hva, hr]; simpa using hrD)

/-! ### `ZG` into `b + 4` -/

theorem zP_ht (b Zj : ℕ) (hbZ : b + 4096 < 2 ^ Zj) (n p : ℕ) (P : St → Prop)
    (hP : ∀ s x, P s → P (s.setReg (b + 4) x)) (h01 : ∀ s, P s → s.reg 0 = n ∧ s.reg 1 = p) :
    W1gc.HT P (zP b) (fun s => P s ∧ s.reg (b + 4) = ZG n p) (4 * (3 * (Zj + ZG n p + 1) + cB (ZG n p))) := by
  intro s hs
  obtain ⟨h0, h1⟩ := h01 s hs
  have hZ := le_ZG n p
  have hZE := ZG_eq n p
  have h0Z : (0 : ℕ) < 2 ^ Zj := Nat.two_pow_pos _
  have h1Z : (1 : ℕ) < 2 ^ Zj := by omega
  have hd : b + 4 < 2 ^ Zj := by omega
  have hl (k : ℕ) (hk : k ≤ ZG n p) : ((k : ℤ)).natAbs < 2 ^ ZG n p := by simpa using lt_pow_ZG hk
  obtain ⟨e1, c1⟩ := opReg (o := .add) (a := .reg 1) (s := s) (vx := n) (va := p) (r := n + p) (D := ZG n p) hd
    h0Z h0 h1 ⟨h1Z, by rw [h1]; exact hl p (by omega)⟩ (by simp [Op.app]) (lt_pow_ZG (by omega))
    (lt_pow_ZG (by omega))
  set s1 := s.setReg (b + 4) ((n + p : ℕ) : ℤ) with hs1
  have r1 : s1.reg (b + 4) = ((n + p : ℕ) : ℤ) := by rw [hs1]; exact _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _
  obtain ⟨e2, c2⟩ := opReg (o := .add) (a := .imm 1) (s := s1) (vx := n + p) (va := 1) (r := n + p + 1)
    (D := ZG n p) hd hd r1 rfl (show (1 : ℤ).natAbs < 2 ^ ZG n p from hl 1 (by omega)) (by simp [Op.app])
    (lt_pow_ZG (by omega)) (lt_pow_ZG (by omega))
  set s2 := s1.setReg (b + 4) ((n + p + 1 : ℕ) : ℤ) with hs2
  have r2 : s2.reg (b + 4) = ((n + p + 1 : ℕ) : ℤ) := by rw [hs2]; exact _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _
  obtain ⟨e3, c3⟩ := opReg (o := .mul) (a := .imm 100000000) (s := s2) (vx := n + p + 1) (va := 100000000)
    (r := 100000000 * (n + p + 1)) (D := ZG n p) hd hd r2 rfl
    (show (100000000 : ℤ).natAbs < 2 ^ ZG n p from hl 100000000 (by omega)) (by simp [Op.app]; ring)
    (lt_pow_ZG (by omega)) (lt_pow_ZG (by omega))
  set s3 := s2.setReg (b + 4) ((100000000 * (n + p + 1) : ℕ) : ℤ) with hs3
  have r3 : s3.reg (b + 4) = ((100000000 * (n + p + 1) : ℕ) : ℤ) := by rw [hs3]; exact _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _
  obtain ⟨e4, c4⟩ := opReg (o := .add) (a := .imm 2) (s := s3) (vx := 100000000 * (n + p + 1)) (va := 2)
    (r := ZG n p) (D := ZG n p) hd hd r3 rfl (show (2 : ℤ).natAbs < 2 ^ ZG n p from hl 2 (by omega))
    (by simp [Op.app, hZE]) (lt_pow_ZG (by omega)) (ZG_lt n p)
  have hval : ((zP b).run s).val = s3.setReg (b + 4) (ZG n p : ℤ) := by
    simp only [zP, run_seq_val, e1, e2, e3, e4]
  have hcost : ((zP b).run s).cost = ((Prog.ins (.op .add (.reg (b + 4)) (.reg 0) (.reg 1))).run s).cost +
      (((Prog.ins (.op .add (.reg (b + 4)) (.reg (b + 4)) (.imm 1))).run s1).cost +
        (((Prog.ins (.op .mul (.reg (b + 4)) (.reg (b + 4)) (.imm 100000000))).run s2).cost +
          ((Prog.ins (.op .add (.reg (b + 4)) (.reg (b + 4)) (.imm 2))).run s3).cost)) := by
    simp only [zP, run_seq_cost, e1, e2, e3]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hval]; exact hP _ _ (hP _ _ (hP _ _ (hP _ _ hs)))
  · rw [hval]; exact _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _
  · rw [hcost]; omega

/-! ### One step of the sum -/

/-- The facts of the sum loop at step `k`. -/
def GInv (b n p : ℕ) (s0 : St) (k : ℕ) (s : St) : Prop :=
  Keep0 b s0 s ∧ s.reg b = n ∧ s.reg (b + 1) = p ∧ s.reg (b + 2) = Prm.J n ∧ s.reg (b + 4) = ZG n p ∧
    s.reg (b + 5) = Prm.d₀ n ∧ s.reg (b + 10) = Prm.L n p ∧ s.reg (b + 11) = k ∧
    s.reg (b + 12) = Zs n p ∧ s.reg (b + 3) = ((∑ j ∈ Finset.range k, eu (Prm.L n p) (j + 1) : ℕ) : ℤ)

theorem sum_eu_le (L k : ℕ) (hk : k ≤ L) : ∑ j ∈ Finset.range k, eu L (j + 1) ≤ L * (L + 1) :=
  calc ∑ j ∈ Finset.range k, eu L (j + 1) ≤ ∑ _j ∈ Finset.range k, (L + 1) :=
        Finset.sum_le_sum fun j _ => eu_le _ _
    _ = k * (L + 1) := by simp
    _ ≤ L * (L + 1) := Nat.mul_le_mul_right _ hk

theorem L_lt_Zs (n p : ℕ) : Prm.L n p + 1 ≤ 2 ^ ((Prm.L n p).size) := Nat.lt_size_self _

theorem sq_lt_Zs (n p : ℕ) : Prm.L n p * (Prm.L n p + 1) + (Prm.L n p + 1) < 2 ^ (2 * Zs n p) := by
  have h := L_lt_Zs n p
  have e : 2 ^ (2 * Zs n p) = 2 ^ (Prm.L n p).size * 2 ^ (Prm.L n p).size * 64 := by
    rw [show 2 * Zs n p = (Prm.L n p).size + (Prm.L n p).size + 6 by unfold Zs; ring, pow_add, pow_add]; norm_num
  rw [e]
  have h2 : (Prm.L n p + 1) * (Prm.L n p + 1) ≤ 2 ^ (Prm.L n p).size * 2 ^ (Prm.L n p).size :=
    Nat.mul_le_mul h h
  nlinarith

theorem gBody_step (b Zj : ℕ) (hbZ : b + 4096 < 2 ^ Zj) (n p : ℕ) (s0 : St) (k : ℕ) (hk : k < Prm.L n p)
    (t : St) (ht : GInv b n p s0 k t) :
    GInv b n p s0 (k + 1) ((gBody b).run t).val ∧ ((gBody b).run t).cost ≤ gStepCost n p Zj := by
  obtain ⟨⟨kr, ka, ko⟩, rb, rb1, rb2, rb4, rb5, rL, rk, rZ, rG⟩ := ht
  have hZs2 : 2 ≤ Zs n p := by unfold Zs; omega
  obtain ⟨⟨p1, p2, p3, p4⟩, pc⟩ := evP_spec (b + 10) 2 (b + 12) (b + 16) (b + 13) eEu [Prm.L n p, k] (Zs n p) Zj
    rfl (by omega) (by omega) hZs2 (eEu_lt hk) (by omega) (by unfold scr; rw [eEu_ops]; omega) t
    ⟨fun i hi => by
      rcases i with _ | _ | i
      · simpa using rL
      · simpa using rk
      · exact absurd hi (by simp), rZ⟩
  set t1 := ((evP (b + 10) 2 (b + 12) (b + 16) (b + 13) eEu).run t).val with ht1
  rw [eEu_val] at p1
  have kp (j : ℕ) (hj : j ≠ b + 13) (hj2 : j < b + 16) : t1.reg j = t.reg j := p2 j hj (Or.inl hj2)
  have hLs := sq_lt_Zs n p
  have hGk := sum_eu_le (Prm.L n p) k hk.le
  have heu := eu_le (Prm.L n p) (k + 1)
  have hGk1 : ∑ j ∈ Finset.range (k + 1), eu (Prm.L n p) (j + 1) ≤ Prm.L n p * (Prm.L n p + 1) :=
    sum_eu_le _ _ hk
  have hsum : ∑ j ∈ Finset.range (k + 1), eu (Prm.L n p) (j + 1) =
      ∑ j ∈ Finset.range k, eu (Prm.L n p) (j + 1) + eu (Prm.L n p) (k + 1) := Finset.sum_range_succ _ _
  obtain ⟨e2, c2⟩ := opReg (o := .add) (d := b + 3) (x := b + 3) (a := .reg (b + 13)) (s := t1)
    (vx := ∑ j ∈ Finset.range k, eu (Prm.L n p) (j + 1)) (va := eu (Prm.L n p) (k + 1))
    (r := ∑ j ∈ Finset.range (k + 1), eu (Prm.L n p) (j + 1)) (D := 2 * Zs n p) (Zj := Zj)
    (by omega) (by omega) (by rw [kp _ (by omega) (by omega), rG]) p1
    ⟨by omega, by rw [p1]; simpa using (show eu (Prm.L n p) (k + 1) < 2 ^ (2 * Zs n p) by omega)⟩
    (by simp only [Op.app]; rw [hsum]; push_cast; ring) (by omega) (by omega)
  set t2 := t1.setReg (b + 3) ((∑ j ∈ Finset.range (k + 1), eu (Prm.L n p) (j + 1) : ℕ) : ℤ) with ht2
  have r2 : t2.reg (b + 11) = k := by
    rw [ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), kp _ (by omega) (by omega), rk]
  obtain ⟨e3, c3⟩ := opReg (o := .add) (d := b + 11) (x := b + 11) (a := .imm 1) (s := t2) (vx := k) (va := 1) (r := k + 1)
    (D := 2 * Zs n p) (Zj := Zj) (by omega) (by omega) r2 rfl
    (show (1 : ℤ).natAbs < 2 ^ (2 * Zs n p) by rw [Int.natAbs_one]; exact Nat.one_lt_two_pow (by omega)) (by simp [Op.app]) (by omega) (by omega)
  have hval : ((gBody b).run t).val = t2.setReg (b + 11) ((k + 1 : ℕ) : ℤ) := by
    simp only [gBody, run_seq_val, ← ht1, e2, e3]
  have hcost : ((gBody b).run t).cost = ((evP (b + 10) 2 (b + 12) (b + 16) (b + 13) eEu).run t).cost +
      (((Prog.ins (.op .add (.reg (b + 3)) (.reg (b + 3)) (.reg (b + 13)))).run t1).cost +
        ((Prog.ins (.op .add (.reg (b + 11)) (.reg (b + 11)) (.imm 1))).run t2).cost) := by
    simp only [gBody, run_seq_cost, ← ht1, e2]
  have fr (j : ℕ) (hj : j ≠ b + 11) (hj3 : j ≠ b + 3) (hj13 : j ≠ b + 13) (hj16 : j < b + 16) :
      (t2.setReg (b + 11) ((k + 1 : ℕ) : ℤ)).reg j = t.reg j := by
    rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hj, ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hj3, kp _ hj13 hj16]
  refine ⟨?_, ?_⟩
  · rw [hval]
    refine ⟨⟨fun j hj => by rw [fr j (by omega) (by omega) (by omega) (by omega), kr j hj], ?_, ?_⟩,
      by rw [fr _ (by omega) (by omega) (by omega) (by omega), rb],
      by rw [fr _ (by omega) (by omega) (by omega) (by omega), rb1],
      by rw [fr _ (by omega) (by omega) (by omega) (by omega), rb2],
      by rw [fr _ (by omega) (by omega) (by omega) (by omega), rb4],
      by rw [fr _ (by omega) (by omega) (by omega) (by omega), rb5],
      by rw [fr _ (by omega) (by omega) (by omega) (by omega), rL],
      by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same],
      by rw [fr _ (by omega) (by omega) (by omega) (by omega), rZ],
      by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]⟩
    · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, p3, ka]
    · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, p4, ko]
  · rw [hcost]
    unfold gStepCost
    rw [eEu_ops] at pc
    omega

/-! ### The atoms stage -/

theorem atP_ht (b Zj : ℕ) (hb : 2 ≤ b) (hbZ : b + 4096 < 2 ^ Zj) (n p : ℕ) (s0 : St) (h0 : s0.reg 0 = n)
    (h1 : s0.reg 1 = p) :
    W1gc.HT (fun s => s = s0) (atP b) (AtOK b n p s0) (atCost n p Zj) := by
  have hZ := le_ZG n p
  have h0Z : (0 : ℕ) < 2 ^ Zj := Nat.two_pow_pos _
  have hZ2 : 2 ≤ ZG n p := by have := ZG_ge n p; omega
  -- the two copies
  have hA : W1gc.HT (fun s => s = s0) (.ins (.mov (.reg b) (.reg 0)))
      (fun s => Keep0 b s0 s ∧ s.reg b = n) (2 * (Zj + ZG n p + 1)) := by
    intro s hs; rw [hs]
    obtain ⟨e, c⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec b 0 Zj (ZG n p) (by omega) h0Z s0 (by rw [h0]; simpa using lt_pow_ZG (by omega))
    rw [e]
    exact ⟨⟨⟨fun j hj => _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), rfl, rfl⟩, by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, h0]⟩, c⟩
  have hB : W1gc.HT (fun s => Keep0 b s0 s ∧ s.reg b = n) (.ins (.mov (.reg (b + 1)) (.reg 1)))
      (fun s => Keep0 b s0 s ∧ s.reg b = n ∧ s.reg (b + 1) = p) (2 * (Zj + ZG n p + 1)) := by
    intro s ⟨⟨kr, ka, ko⟩, rb⟩
    have hs1 : s.reg 1 = p := by rw [kr 1 (by omega), h1]
    obtain ⟨e, c⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (b + 1) 1 Zj (ZG n p) (by omega) (by omega) s
      (by rw [hs1]; simpa using lt_pow_ZG (by omega))
    rw [e]
    refine ⟨⟨⟨fun j hj => ?_, by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ka], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ko]⟩, ?_, ?_⟩, c⟩
    · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), kr j hj]
    · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), rb]
    · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, hs1]
  -- the schedule
  have hC : W1gc.HT (fun s => Keep0 b s0 s ∧ s.reg b = n ∧ s.reg (b + 1) = p)
      (schedP (b + 5) (b + 2) (b + 6) (b + 7) (b + 8))
      (fun s => Keep0 b s0 s ∧ s.reg b = n ∧ s.reg (b + 1) = p ∧ s.reg (b + 2) = Prm.J n ∧
        s.reg (b + 5) = Prm.d₀ n) ((181 * n + 5) * (7 * cB (n + 10) + 16 * (Zj + n + 11))) := by
    intro s ⟨⟨kr, ka, ko⟩, rb, rb1⟩
    obtain ⟨c1, c2, -, c4, c5, c6, c7⟩ := schedP_spec n (b + 5) (b + 2) (b + 6) (b + 7) (b + 8) Zj
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) s (by rw [kr 0 (by omega), h0])
    refine ⟨⟨⟨fun j hj => ?_, by rw [c5, ka], by rw [c6, ko]⟩, ?_, ?_, c1, c2⟩, c7⟩
    · rw [c4 j (by omega) (by omega) (by omega) (by omega) (by omega), kr j hj]
    · rw [c4 b (by omega) (by omega) (by omega) (by omega) (by omega), rb]
    · rw [c4 (b + 1) (by omega) (by omega) (by omega) (by omega) (by omega), rb1]
  -- ZG
  have hD := zP_ht b Zj hbZ n p (fun s => Keep0 b s0 s ∧ s.reg b = n ∧ s.reg (b + 1) = p ∧
      s.reg (b + 2) = Prm.J n ∧ s.reg (b + 5) = Prm.d₀ n)
    (fun s x ⟨⟨kr, ka, ko⟩, rb, rb1, rb2, rb5⟩ =>
      ⟨⟨fun j hj => by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), kr j hj], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ka],
        by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ko]⟩, by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), rb],
        by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), rb1], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), rb2],
        by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), rb5]⟩)
    (fun s ⟨⟨kr, _, _⟩, _⟩ => ⟨by rw [kr 0 (by omega), h0], by rw [kr 1 (by omega), h1]⟩)
  -- L, 0, Zs
  have hlist : ∀ e ∈ [lE, AE.lit 0, eZs], e.Lt [n, p, Prm.J n] (ZG n p) := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact lE_lt n p
    · show 0 < 2 ^ ZG n p; positivity
    · exact eZs_lt n p
  have hscr : b + 64 + scrL [lE, AE.lit 0, eZs] < 2 ^ Zj := by
    have := lE_ops
    have : opsL [lE, AE.lit 0, eZs] = lE.ops + (lE.ops + 2) := by simp [opsL, eZs_ops, AE.ops]
    unfold scrL; omega
  have hE : W1gc.HT (fun s => (Keep0 b s0 s ∧ s.reg b = n ∧ s.reg (b + 1) = p ∧ s.reg (b + 2) = Prm.J n ∧
        s.reg (b + 5) = Prm.d₀ n) ∧ s.reg (b + 4) = ZG n p)
      (evPL b 3 (b + 4) (b + 64) (b + 10) [lE, .lit 0, eZs])
      (fun s => Keep0 b s0 s ∧ s.reg b = n ∧ s.reg (b + 1) = p ∧ s.reg (b + 2) = Prm.J n ∧
        s.reg (b + 5) = Prm.d₀ n ∧ s.reg (b + 4) = ZG n p ∧ s.reg (b + 10) = Prm.L n p ∧
        s.reg (b + 11) = 0 ∧ s.reg (b + 12) = Zs n p)
      (8 * (opsL [lE, .lit 0, eZs] + [lE, .lit 0, eZs].length) * AE.opC (ZG n p) * cB Zj) := by
    intro s ⟨⟨⟨kr, ka, ko⟩, rb, rb1, rb2, rb5⟩, rb4⟩
    obtain ⟨⟨q1, q2, q3, q4⟩, qc⟩ := evPL_spec b 3 (b + 4) (b + 64) [n, p, Prm.J n] (ZG n p) Zj rfl (by omega)
      (by omega) hZ2 [lE, .lit 0, eZs] (b + 10) (by simp) (by simp) (by simp) hlist hscr s
      ⟨fun i hi => by
        rcases i with _ | _ | _ | i
        · simpa using rb
        · simpa using rb1
        · simpa using rb2
        · exact absurd hi (by simp), rb4⟩
    have kq (j : ℕ) (hj : j < b + 10) : ((evPL b 3 (b + 4) (b + 64) (b + 10) [lE, .lit 0, eZs]).run s).val.reg j =
        s.reg j := q2 j (Or.inl hj) (Or.inl (by omega))
    refine ⟨⟨⟨fun j hj => by rw [kq j (by omega), kr j hj], by rw [q3, ka], by rw [q4, ko]⟩,
      by rw [kq b (by omega), rb], by rw [kq _ (by omega), rb1], by rw [kq _ (by omega), rb2],
      by rw [kq _ (by omega), rb5], by rw [kq _ (by omega), rb4], ?_, ?_, ?_⟩, qc⟩
    · have := q1 0 (by simp); simp only [List.map_cons, List.getD_cons_zero, Nat.add_zero, lE_val] at this
      exact this
    · have := q1 1 (by simp); simpa [AE.eval] using this
    · have := q1 2 (by simp); simpa [eZs_val] using this
  -- G := 0
  have hF : W1gc.HT (fun s => Keep0 b s0 s ∧ s.reg b = n ∧ s.reg (b + 1) = p ∧ s.reg (b + 2) = Prm.J n ∧
        s.reg (b + 5) = Prm.d₀ n ∧ s.reg (b + 4) = ZG n p ∧ s.reg (b + 10) = Prm.L n p ∧
        s.reg (b + 11) = 0 ∧ s.reg (b + 12) = Zs n p)
      (.ins (.mov (.reg (b + 3)) (.imm 0))) (GInv b n p s0 0) (2 * (Zj + ZG n p + 1)) := by
    intro s ⟨⟨kr, ka, ko⟩, rb, rb1, rb2, rb5, rb4, rL, rk, rZ⟩
    obtain ⟨e, c⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movI_spec (b + 3) 0 Zj (ZG n p) (by omega) (by simp) s
    rw [e]
    have fr (j : ℕ) (hj : j ≠ b + 3) : (s.setReg (b + 3) 0).reg j = s.reg j := _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hj
    refine ⟨⟨⟨fun j hj => by rw [fr j (by omega), kr j hj], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ka],
      by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ko]⟩, by rw [fr _ (by omega), rb], by rw [fr _ (by omega), rb1],
      by rw [fr _ (by omega), rb2], by rw [fr _ (by omega), rb4], by rw [fr _ (by omega), rb5],
      by rw [fr _ (by omega), rL], by rw [fr _ (by omega), rk]; rfl, by rw [fr _ (by omega), rZ],
      by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, Finset.range_zero, Finset.sum_empty]; rfl⟩, c⟩
  -- the sum loop
  have hG : W1gc.HT (GInv b n p s0 0) (.rep (.reg (b + 10)) (gBody b)) (AtOK b n p s0)
      (2 * (Zj + Zs n p) + 2 + Prm.L n p * (cB (Zj + Zs n p) + gStepCost n p Zj)) := by
    intro s hs
    have hLs : Prm.L n p < 2 ^ Zs n p := by
      have := Nat.lt_size_self (Prm.L n p)
      have : 2 ^ (Prm.L n p).size ≤ 2 ^ Zs n p := Nat.pow_le_pow_right (by norm_num) (by unfold Zs; omega)
      omega
    have hpw : 2 ^ Zs n p ≤ 2 ^ (Zj + Zs n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpw2 : 2 ^ Zj ≤ 2 ^ (Zj + Zs n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hZs3 : 3 ≤ Zs n p := by unfold Zs; omega
    obtain ⟨f1, f2⟩ := _root_.LinearQuerySynthesis.IBC.W12m.rep_spec (b + 10) (gBody b) (Prm.L n p) (Zj + Zs n p) (gStepCost n p Zj)
      (GInv b n p s0) (by omega) (by omega) (by omega)
      (fun k hk t ht => gBody_step b Zj hbZ n p s0 k hk t ht) s hs hs.2.2.2.2.2.2.1
    refine ⟨?_, f2⟩
    obtain ⟨k0, rb, rb1, rb2, rb4, rb5, -, -, -, rG⟩ := f1
    refine ⟨k0, rb, rb1, rb2, ?_, rb4, rb5⟩
    rw [rG]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun j => eu (Prm.L n p) (j + 1)) (Prm.L n p)).symm
  -- compose
  have h := hA.seq (hB.seq (hC.seq (hD.seq (hE.seq (hF.seq hG)))))
  exact h.mono (fun s hs => hs) (fun s hs => hs) (by unfold atCost; omega)

end W1ga

end IBC

end LinearQuerySynthesis

