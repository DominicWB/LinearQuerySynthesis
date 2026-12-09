import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Arith
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.SrcT6

set_option autoImplicit false

/-! # **`tab0`**, the level table of `envSrcC`, and its time -/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

theorem midL_ht (b Zj n p : ℕ) (s0 : St) (hbZ : b + 20000 < 2 ^ Zj) :
    W1gc.HT (P1Inv b n p s0 (Prm.J n)) (midL b) (fun s => At6 b n p s ∧ ((∀ j < b, s.reg j = s0.reg j) ∧
      s.arr = s0.arr ∧ s.out = s0.out ∧ s.reg (b + 152) = ((nCC n p - c0 n p : ℕ) : ℤ)))
      (2 * (Zj + (DL n p + 2) + 1)) := by
  intro s ⟨⟨a0, a1, a2, a3, a4, a5⟩, kr, ka, ko, r0, rS⟩
  rw [Nat.sub_self] at rS
  have hn := nC_lt n p
  have he := nC_eq n p
  have hS : lsum eNB n p 0 = nCC n p - c0 n p := by
    show lsum eNB n p 0 = WireC.nC n p (RS.rCh n p) - WireC.iB n p (RS.rCh n p) 0; omega
  obtain ⟨f1, c1⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (b + 152) (b + 151) Zj (DL n p + 2) (by omega) (by omega) s
    (by rw [rS]; exact W1gc.natAbs_cast_lt (by omega))
  rw [show (midL b).run s = (Prog.ins (.mov (.reg (b + 152)) (.reg (b + 151)))).run s from rfl, f1]
  have fr (i : ℕ) (h : i ≠ b + 152) : (s.setReg (b + 152) (s.reg (b + 151))).reg i = s.reg i :=
    _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h
  exact ⟨⟨⟨by rw [fr _ (by omega), a0], by rw [fr _ (by omega), a1], by rw [fr _ (by omega), a2],
      by rw [fr _ (by omega), a3], by rw [fr _ (by omega), a4], by rw [fr _ (by omega), a5]⟩,
    fun j hj => by rw [fr j (by omega), kr j hj], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ka], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ko],
    by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, rS, hS]⟩, c1⟩

/-- The first term of the budget. -/
theorem bdg1 (n p : ℕ) : (n + 1) * ((2 ^ n) ^ 2 * vA2 n p * (n + p + 1) ^ 2) ≤ BdG n p := by
  have hV := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have h1 : n + 1 ≤ (n + 1) ^ 12 := Nat.le_self_pow (by norm_num) _
  have h2 : vA2 n p ≤ vA2 n p ^ 2 := Nat.le_self_pow (by norm_num) _
  have : (n + 1) * ((2 ^ n) ^ 2 * vA2 n p * (n + p + 1) ^ 2) ≤
      (2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 2 := by
    calc (n + 1) * ((2 ^ n) ^ 2 * vA2 n p * (n + p + 1) ^ 2) =
          (2 ^ n) ^ 2 * (n + 1) * (n + p + 1) ^ 2 * vA2 n p := by ring
      _ ≤ (2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)) h2
  unfold BdG; omega

set_option maxHeartbeats 1000000 in
theorem levCost_le (n p Zi : ℕ) : Prm.J n * u2LCost n p (Zi + 12) ≤ 10 ^ 30 * BdG n p * cB Zi := by
  have hJ := Prm.J_le n
  set X := cB Zi with hX
  set b := n + p + 1 with hb
  set N := 2 ^ n with hN
  set v := vA2 n p with hv
  have hX4 : 4 ≤ X := by rw [hX]; exact cB_ge Zi
  have hb1 : 1 ≤ b := by omega
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hv1 : 1 ≤ v := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have hZj : Zi + 12 ≤ 4 * X := by rw [hX]; unfold cB; nlinarith
  have hc12 : cB (Zi + 12) ≤ 625 * X := cB12_le Zi
  have hDL : DL n p ≤ 100000012 * b := by show ZG n p + n + 10 ≤ _; rw [ZG_eq]; omega
  have hcD : cB (DL n p + 2) ≤ 4 * 300000000 ^ 2 * b ^ 2 := cB_le_sq _ (by omega)
  have hbb : b ≤ b ^ 2 := Nat.le_self_pow (by norm_num) _
  have Qb : b ^ 2 * 1 ≤ b ^ 2 * X := Nat.mul_le_mul_left _ (by omega)
  have Qx : 1 * X ≤ b ^ 2 * X := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
  -- the cell charge
  have hW : cB (Zi + 12 + DL n p + 2) ≤ 625 * (4 * 300000000 ^ 2) * (b ^ 2 * X) := by
    have h1 : cB (Zi + 12 + DL n p + 2) ≤ cB (Zi + 12) * cB (DL n p + 2) := by
      rw [show Zi + 12 + DL n p + 2 = (Zi + 12) + (DL n p + 2) by ring]; exact cB_add_le _ _
    calc cB (Zi + 12 + DL n p + 2) ≤ (625 * X) * (4 * 300000000 ^ 2 * b ^ 2) := h1.trans (Nat.mul_le_mul hc12 hcD)
      _ = 625 * (4 * 300000000 ^ 2) * (b ^ 2 * X) := by ring
  have hBc : bodyCost n p (Zi + 12) ≤ 10 ^ 18 * (b ^ 2 * X) := by
    unfold bodyCost
    have : cB (DL n p + 2) * 1 ≤ (4 * 300000000 ^ 2 * b ^ 2) * X := Nat.mul_le_mul hcD (by omega)
    have e : (4 * 300000000 ^ 2 * b ^ 2) * X = 4 * 300000000 ^ 2 * (b ^ 2 * X) := by ring
    omega
  have hY2 : cB (Zi + 12 + DL n p + 2) + bodyCost n p (Zi + 12) ≤ 10 ^ 21 * (b ^ 2 * X) := by
    have : 625 * (4 * 300000000 ^ 2) * (b ^ 2 * X) + 10 ^ 18 * (b ^ 2 * X) ≤ 10 ^ 21 * (b ^ 2 * X) := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
    omega
  have hNB : nBmax n p ≤ 18 * (N ^ 2 * v) := by
    unfold nBmax
    have h1 : N * (v + 9) ≤ N * N * (10 * v) := Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by omega)) (by omega)
    have e : N * N * (10 * v) = 10 * (N ^ 2 * v) := by ring
    have h2 : 8 * N ^ 2 ≤ 8 * (N ^ 2 * v) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
    show 8 * N ^ 2 + N * (v + 9) ≤ 18 * (N ^ 2 * v)
    omega
  have hP2 : Prm.J n * (nBmax n p * (cB (Zi + 12 + DL n p + 2) + bodyCost n p (Zi + 12))) ≤
      10 ^ 25 * (BdG n p * X) := by
    calc Prm.J n * (nBmax n p * (cB (Zi + 12 + DL n p + 2) + bodyCost n p (Zi + 12))) ≤
          (180 * (n + 1)) * ((18 * (N ^ 2 * v)) * (10 ^ 21 * (b ^ 2 * X))) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul hNB hY2)
      _ = (180 * 18 * 10 ^ 21) * ((n + 1) * (N ^ 2 * v * b ^ 2) * X) := by ring
      _ ≤ 10 ^ 25 * (BdG n p * X) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_right _ (bdg1 n p))
  -- the rest of the level
  have b3 := small_le n p Zi
  have hcb : 2 * (DL n p + 2) + 1 ≤ cB (DL n p + 2) := by unfold cB; nlinarith
  have hP1 : Prm.J n * (midCost n p (Zi + 12) + 2 * (Zi + 12 + (DL n p + 2) + 1) + (2 * (Zi + 12 + DL n p + 2) + 2)) ≤
      3600 * (10 ^ 18 * BdG n p * X) := by
    calc _ ≤ (180 * (n + 1)) * (20 * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) :=
          Nat.mul_le_mul (by omega) (by unfold midCost; omega)
      _ = 3600 * ((n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) := by ring
      _ ≤ 3600 * (10 ^ 18 * BdG n p * X) := Nat.mul_le_mul_left _ b3
  have e1 : Prm.J n * u2LCost n p (Zi + 12) = Prm.J n * (midCost n p (Zi + 12) + 2 * (Zi + 12 + (DL n p + 2) + 1) +
      (2 * (Zi + 12 + DL n p + 2) + 2)) +
      Prm.J n * (nBmax n p * (cB (Zi + 12 + DL n p + 2) + bodyCost n p (Zi + 12))) := by unfold u2LCost; ring
  have e2 : 3600 * (10 ^ 18 * BdG n p * X) = 3600 * 10 ^ 18 * (BdG n p * X) := by ring
  have e3 : 10 ^ 30 * BdG n p * X = 10 ^ 30 * (BdG n p * X) := by ring
  rw [e1, e3]
  have : 3600 * 10 ^ 18 * (BdG n p * X) + 10 ^ 25 * (BdG n p * X) ≤ 10 ^ 30 * (BdG n p * X) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
  omega

set_option maxHeartbeats 1000000 in
/-- **Natural table `0` of `envSrcC`**: the level table. -/
theorem tab0 : TabW (fun n p i => ((tSC n p 0 i : ℕ) : ℤ)) := by
  refine ⟨fun A b _ => lvP A b, 2 * KN + 2 * 10 ^ 45 + 10 ^ 39, fun A b a Zi hb hA hZ n p s hs => ?_⟩
  obtain ⟨h0, h1, hz⟩ := hs
  have e4 : 2 ^ (Zi + 12) = 2 ^ Zi * 4096 := by rw [pow_add]; norm_num
  have hbZ : b + 20000 < 2 ^ (Zi + 12) := by rw [e4]; omega
  have hA' : A < 2 ^ (Zi + 12) := by rw [e4]; omega
  have hw : wfL 1 PrmC.caM [eNB] = true := by simp [wfL, eNB_wf]
  have hm : mxL PrmC.caM [eNB] ≤ 50000 := by have := eNB_mx; simp [mxL]; omega
  have ho : opsL [eNB] ≤ 1000 := by have := eNB_ops; simp [AE.opsL]; omega
  have hnJ : WireC.iB n p (RS.rCh n p) (Prm.J n) = nCC n p := rfl
  have H2 := lvTail_ht b (Zi + 12) n p [eNB] (u2L A b) (u2LCost n p (Zi + 12))
    (fun t => (∀ j < b, t.reg j = s.reg j) ∧ t.arr = s.arr ∧ t.out = s.out ∧
      t.reg (b + 152) = ((nCC n p - c0 n p : ℕ) : ℤ)) (LVInv A b n p s) hbZ (by simp) hw hm ho
    (fun t t' ⟨k1, k2, k3, k4⟩ hr ha ho =>
      ⟨fun j hj => by rw [hr j (Or.inl (by omega)), k1 j hj], by rw [ho, k3], fun B _ => by rw [ha, k2],
        by rw [hr _ (Or.inr ⟨by omega, by omega⟩), k4, Nat.sub_zero, hnJ],
        fun x => by rw [ha, k2, hz x, Nat.sub_zero, hnJ, ite_eq_right (by omega)]⟩)
    (fun k t t' ⟨k1, k2, k3, k4, k5⟩ hr ha ho =>
      ⟨fun j hj => by rw [hr j (Or.inl (by omega)), k1 j hj], by rw [ho, k2], fun B hB => by rw [ha, k3 B hB],
        by rw [hr _ (Or.inr ⟨by simp, by omega⟩), k4], fun x => by rw [ha, k5 x]⟩)
    (fun k hk t ht h5 _ hv => u2L_step A b (Zi + 12) n p s hbZ hA' k hk t ht h5 hv)
  have H := (pass1_ht b (Zi + 12) n p s hb hbZ h0 h1).seq ((midL_ht b (Zi + 12) n p s hbZ).seq H2)
  obtain ⟨⟨k1, k2, k3, -, k5⟩, hc⟩ := H s rfl
  beta_reduce
  rw [show lvP A b = .seq (lvRunP b (preE eIB0 b) [eNB] (u1 b)) (.seq (midL b) (.seq (lvInit b)
    (.rep (.reg (b + 102)) (lvG (b + 100) (b + 4) [eNB] (u2L A b))))) from rfl]
  refine ⟨⟨fun x => ?_, k1, fun B _ hB => k3 B hB, k2⟩, ?_⟩
  · rw [k5 x, Nat.sub_self, show tSC n p 0 x = (lev n p).getD x 0 from rfl]
    have hl := W1kSrcC.levL_length_J n p (RS.rCh n p)
    by_cases hx : x < nCC n p - c0 n p
    · rw [ite_eq_left ⟨by unfold c0; omega, hx⟩]
    · rw [ite_eq_right (by omega), List.getD_eq_default _ _ (by unfold lev nCC c0 at *; omega)]; rfl
  · have hJ := Prm.J_le n
    have b3 := small_le n p Zi
    have hcb : 2 * (DL n p + 2) + 1 ≤ cB (DL n p + 2) := by unfold cB; nlinarith
    have hcm : cB (DL n p) ≤ cB (DL n p + 2) := cB_mono (by omega)
    have lin (c : ℕ) (hc : c ≤ 20 * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) :
        Prm.J n * c ≤ 10 ^ 30 * BdG n p * cB Zi := by
      calc Prm.J n * c ≤ (180 * (n + 1)) * (20 * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) :=
            Nat.mul_le_mul (by omega) hc
        _ = 3600 * ((n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) := by ring
        _ ≤ 3600 * (10 ^ 18 * BdG n p * cB Zi) := Nat.mul_le_mul_left _ b3
        _ ≤ 10 ^ 30 * BdG n p * cB Zi := by
          have : 3600 * (10 ^ 18 * BdG n p * cB Zi) = 3600 * 10 ^ 18 * (BdG n p * cB Zi) := by ring
          have h2 : 10 ^ 30 * BdG n p * cB Zi = 10 ^ 30 * (BdG n p * cB Zi) := by ring
          rw [this, h2]; exact Nat.mul_le_mul_right _ (by norm_num)
    have hmid : 2 * (Zi + 12 + (DL n p + 2) + 1) ≤ 10 ^ 30 * BdG n p * cB Zi := by
      have h1 : 2 * (Zi + 12 + (DL n p + 2) + 1) ≤ 20 * ((n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) := by
        have : Zi + 12 + DL n p + 3 + cB (DL n p + 2) ≤ (n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2)) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      have : 20 * ((n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) ≤ 20 * (10 ^ 18 * BdG n p * cB Zi) :=
        Nat.mul_le_mul_left _ b3
      have h3 : 20 * (10 ^ 18 * BdG n p * cB Zi) ≤ 10 ^ 30 * BdG n p * cB Zi := by
        have : 20 * (10 ^ 18 * BdG n p * cB Zi) = 20 * 10 ^ 18 * (BdG n p * cB Zi) := by ring
        have h2 : 10 ^ 30 * BdG n p * cB Zi = 10 ^ 30 * (BdG n p * cB Zi) := by ring
        rw [this, h2]; exact Nat.mul_le_mul_right _ (by norm_num)
      omega
    refine hc.trans (two_le n p Zi eIB0 eIB0_ok.2.2 [eNB] [eNB] (by have := eNB_ops; simp [AE.opsL]; omega)
      (by have := eNB_ops; simp [AE.opsL]; omega) _ _ _ (lin _ (by unfold u1Cost; omega)) (levCost_le n p Zi) hmid)

end W12p

end IBC

end LinearQuerySynthesis

