import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.Setup
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.GenSrcQ
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.StW2

set_option autoImplicit false

/-! # `stW`, the writer of `[f₀, f₁ + Σ e₀, f₂ + Σ e₀ + Σ e₁]` -/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

theorem cB12_le (Zi : ℕ) : cB (Zi + 12) ≤ 625 * cB Zi  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W1gd.cB_12, *]

/-- A linear-and-quadratic charge, `n + 1` times, within the budget. -/
theorem small_le (n p Zi : ℕ) :
    (n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2)) ≤ 10 ^ 18 * BdG n p * cB Zi := by
  set X := cB Zi with hX
  set N := n + p + 1 with hN
  have hX4 : 4 ≤ X := by rw [hX]; exact cB_ge Zi
  have hN1 : 1 ≤ N := by omega
  have hZj : Zi + 12 ≤ 4 * X := by rw [hX]; unfold cB; nlinarith
  have hDL : DL n p ≤ 100000012 * N := by show ZG n p + n + 10 ≤ _; rw [ZG_eq]; omega
  have hcB : cB (DL n p + 2) ≤ 4 * 300000000 ^ 2 * N ^ 2 := cB_le_sq _ (by omega)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) _
  have Q1 : N ^ 2 * 1 ≤ N ^ 2 * X := Nat.mul_le_mul_left _ (by omega)
  have Q2 : 1 * X ≤ N ^ 2 * X := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
  have Q3 : N * 1 ≤ N ^ 2 * X := le_trans (by simpa using hNN) Q1
  have hY : Zi + 12 + DL n p + 3 + cB (DL n p + 2) ≤ 10 ^ 18 / 2 * (N ^ 2 * X) := by
    norm_num; omega
  have hB : (n + 1) * N ^ 2 ≤ BdG n p :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by norm_num : 2 ≤ 3))) (_root_.LinearQuerySynthesis.IBC.W1ga.BdG_ge2 n p)
  calc (n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2)) ≤ (n + 1) * (10 ^ 18 / 2 * (N ^ 2 * X)) :=
        Nat.mul_le_mul_left _ hY
    _ = 10 ^ 18 / 2 * ((n + 1) * N ^ 2 * X) := by ring
    _ ≤ 10 ^ 18 * (BdG n p * X) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_right _ hB)
    _ = 10 ^ 18 * BdG n p * X := by ring

/-- The evaluation of at most `4000` operations within the budget. -/
theorem ev_le (n p Zi : ℕ) (fs : List AE) (hopf : opsL fs + fs.length ≤ 4003) :
    8 * (AE.opsL fs + fs.length) * AE.opC (ZG n p) * cB (Zi + 12) ≤ 10 ^ 36 * BdG n p * cB Zi := by
  set X := cB Zi with hX
  set N := n + p + 1 with hN
  have hcBZj : cB (Zi + 12) ≤ 625 * X := cB12_le Zi
  have hZG : ZG n p ≤ 100000002 * N := by rw [ZG_eq]; omega
  have hopZG : AE.opC (ZG n p) ≤ 16 * 300000000 ^ 3 * N ^ 3 := opC_le_cube _ (by omega)
  have hB := (BdG_ge n p).1
  calc 8 * (AE.opsL fs + fs.length) * AE.opC (ZG n p) * cB (Zi + 12) ≤
        8 * 4003 * (16 * 300000000 ^ 3 * N ^ 3) * (625 * X) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hopf) hopZG) hcBZj
    _ = 8 * 4003 * (16 * 300000000 ^ 3) * 625 * (N ^ 3 * X) := by ring
    _ ≤ 10 ^ 36 * (BdG n p * X) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_right _ hB)
    _ = 10 ^ 36 * BdG n p * X := by ring

set_option maxHeartbeats 1000000 in
/-- **The stage-numbers writer.** -/
theorem stW (e0 e1 : AE) (hw0 : e0.wf 1 PrmC.caM = true) (hm0 : e0.mx PrmC.caM ≤ 50000) (ho0 : e0.ops ≤ 500)
    (hw1 : e1.wf 1 PrmC.caM = true) (hm1 : e1.mx PrmC.caM ≤ 50000) (ho1 : e1.ops ≤ 500) (fs : List AE)
    (hwf : wfL 1 caG7 fs = true) (hmf : mxL caG7 fs ≤ 50000) (hopf : opsL fs ≤ 4000) (hlf : fs.length = 3) :
    TabW (fun n p i => (((stF e0 e1 fs n p).getD i 0 : ℕ) : ℤ)) := by
  refine ⟨fun A b _ => stP e0 e1 fs A b, KN + 10 ^ 45 + 10 ^ 37, fun A b a Zi hb hA hZ n p s hs => ?_⟩
  obtain ⟨h0, h1, hz⟩ := hs
  have e4 : 2 ^ (Zi + 12) = 2 ^ Zi * 4096 := by rw [pow_add]; norm_num
  have hbZ : b + 20000 < 2 ^ (Zi + 12) := by rw [e4]; omega
  have hA' : A < 2 ^ (Zi + 12) := by rw [e4]; omega
  have hw2 : wfL 1 PrmC.caM [e0, e1] = true := by simp [wfL, hw0, hw1]
  have hm2 : mxL PrmC.caM [e0, e1] ≤ 50000 := by simp [mxL]; omega
  have hops2 : opsL [e0, e1] ≤ 1000 := by simp [AE.opsL]; omega
  have H1 := lvRunP_ht b (Zi + 12) n p (preS b) (preCost n p (Zi + 12)) [e0, e1] (uS b) (uCost n p (Zi + 12))
    (fun t => At6 b n p t ∧ (∀ j < b, t.reg j = s.reg j) ∧ t.arr = s.arr ∧ t.out = s.out ∧
      t.reg (b + 140) = 0 ∧ t.reg (b + 141) = 0 ∧ t.reg (b + 142) = ((2 ^ n : ℕ) : ℤ))
    (StInv e0 e1 b n p s) s (by omega) hbZ (by simp) hw2 hm2 hops2 h0 h1
    ((preS_ht b (Zi + 12) n p s hb hbZ h0).mono (fun t ht => ht) (fun t ⟨h6, hR⟩ => ⟨h6, h6, hR⟩) le_rfl)
    (fun t t' ⟨⟨a0, a1, a2, a3, a4, a5⟩, k1, k2, k3, k4, k5, k6⟩ hr ha ho =>
      ⟨fun j hj => by rw [hr j (Or.inl (by omega)), k1 j hj], by rw [ha, k2], by rw [ho, k3],
        ⟨by rw [hr _ (Or.inl (by omega)), a0], by rw [hr _ (Or.inl (by omega)), a1],
          by rw [hr _ (Or.inl (by omega)), a2], by rw [hr _ (Or.inl (by omega)), a3],
          by rw [hr _ (Or.inl (by omega)), a4], by rw [hr _ (Or.inl (by omega)), a5]⟩,
        by rw [hr _ (Or.inr ⟨by omega, by omega⟩), k4]; simp [lsum],
        by rw [hr _ (Or.inr ⟨by omega, by omega⟩), k5]; simp [lsum],
        by rw [hr _ (Or.inr ⟨by omega, by omega⟩), k6]; rfl⟩)
    (fun k t t' ⟨k1, k2, k3, ⟨a0, a1, a2, a3, a4, a5⟩, k4, k5, k6⟩ hr ha ho =>
      ⟨fun j hj => by rw [hr j (Or.inl (by omega)), k1 j hj], by rw [ha, k2], by rw [ho, k3],
        ⟨by rw [hr _ (Or.inl (by omega)), a0], by rw [hr _ (Or.inl (by omega)), a1],
          by rw [hr _ (Or.inl (by omega)), a2], by rw [hr _ (Or.inl (by omega)), a3],
          by rw [hr _ (Or.inl (by omega)), a4], by rw [hr _ (Or.inl (by omega)), a5]⟩,
        by rw [hr _ (Or.inr ⟨by simp, by omega⟩), k4],
        by rw [hr _ (Or.inr ⟨by simp, by omega⟩), k5],
        by rw [hr _ (Or.inr ⟨by simp, by omega⟩), k6]⟩)
    (fun k hk t ht _ hat hv => uS_step e0 e1 hw0 hm0 hw1 hm1 b (Zi + 12) n p s hbZ k hk t ht hat hv)
  have H := H1.seq (postS_ht e0 e1 hw0 hm0 hw1 hm1 fs hwf hmf hopf hlf A b (Zi + 12) n p s hbZ hA')
  obtain ⟨⟨k1, k2, k3, k4⟩, hc⟩ := H s rfl
  beta_reduce
  rw [show stP e0 e1 fs A b = .seq (lvRunP b (preS b) [e0, e1] (uS b)) (postS A b fs) from rfl]
  refine ⟨⟨fun i => ?_, k2, fun B _ hB => k3 B hB, k4⟩, ?_⟩
  · rw [k1 i]
    by_cases hi : i < 3
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi, hz i, List.getD_eq_default _ _ (by simp [stF]; omega)]; rfl
  · have b1 := base_le n p Zi [e0, e1] (by simp [AE.opsL]; omega)
    have b2 := small_le n p Zi
    have b3 := ev_le n p Zi fs (by omega)
    have hJ := Prm.J_le n
    have hcm : cB (DL n p) ≤ cB (DL n p + 2) := cB_mono (by omega)
    have u1 : Prm.J n * uCost n p (Zi + 12) ≤ 1440 * ((n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) := by
      have : uCost n p (Zi + 12) ≤ 8 * (Zi + 12 + DL n p + 3 + cB (DL n p + 2)) := by unfold uCost; omega
      calc Prm.J n * uCost n p (Zi + 12) ≤ (180 * (n + 1)) * (8 * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) :=
            Nat.mul_le_mul (by omega) this
        _ = 1440 * ((n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) := by ring
    have u2 : preCost n p (Zi + 12) ≤ 10 * ((n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) := by
      unfold preCost
      have : n * (cB (DL n p) + 3 * (Zi + 12 + DL n p + 1) + cB (DL n p)) ≤
          n * (3 * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) := Nat.mul_le_mul_left _ (by omega)
      have : (n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2)) =
          n * (Zi + 12 + DL n p + 3 + cB (DL n p + 2)) + (Zi + 12 + DL n p + 3 + cB (DL n p + 2)) := by ring
      have : n * (3 * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) =
          3 * (n * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) := by ring
      omega
    have u3 : postCost n p (Zi + 12) fs ≤ 8 * (AE.opsL fs + fs.length) * AE.opC (ZG n p) * cB (Zi + 12) +
        40 * ((n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) := by
      unfold postCost
      have : Zi + 12 + DL n p + 3 + cB (DL n p + 2) ≤ (n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2)) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [loopCost_eq] at hc
    have e5 : (KN + 10 ^ 45 + 10 ^ 37) * BdG n p * cB Zi =
        (KN + 10 ^ 45) * BdG n p * cB Zi + 10 ^ 37 * (BdG n p * cB Zi) := by ring
    have e6 : 10 ^ 18 * BdG n p * cB Zi = 10 ^ 18 * (BdG n p * cB Zi) := by ring
    have e7 : 10 ^ 36 * BdG n p * cB Zi = 10 ^ 36 * (BdG n p * cB Zi) := by ring
    omega

end W12p

end IBC

end LinearQuerySynthesis

