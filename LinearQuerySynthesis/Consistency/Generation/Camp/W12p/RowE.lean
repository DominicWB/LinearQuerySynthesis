import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.RowD

set_option autoImplicit false

/-!
# The row stage numbers — `GenNums3` of `SR` (A.1) and `SRB` (A.2)

`rowP fs A b = lvRunP b (preR b) [eNR0] (uR b); postS A b fs`: `preR` = `preS` and the round parameters
`L, m, L + 1, Zr` (`rowE`); per level `S₂ += eNR0 + oRd (L + 1)` (`uR`); then `[f₀, f₁, f₂ + S₂]` with
`f = [W, n_in, n_in + 3]` (`postS`). `o_R = n_in + 3 + Σ_{i<J} nE_R i` (`rowS_zero`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

def preR (b : ℕ) : Prog := .seq (preS b) (evPL b 4 (b + 4) (b + 300) (b + 160) rowE)

def preRCost (n p Zj : ℕ) : ℕ := preCost n p Zj + 8 * (AE.opsL rowE + rowE.length) * AE.opC (ZG n p) * cB Zj

/-- The state after `preR`. -/
def RowR (b n p : ℕ) (s0 : St) (s : St) : Prop :=
  At6 b n p s ∧ (∀ j < b, s.reg j = s0.reg j) ∧ s.arr = s0.arr ∧ s.out = s0.out ∧ s.reg (b + 140) = 0 ∧
    s.reg (b + 141) = 0 ∧ s.reg (b + 142) = ((2 ^ n : ℕ) : ℤ) ∧ s.reg (b + 160) = (Prm.L n p : ℤ) ∧
    s.reg (b + 161) = (fieldDeg n : ℤ) ∧ s.reg (b + 162) = ((Prm.L n p + 1 : ℕ) : ℤ) ∧ s.reg (b + 163) = (Zr n p : ℤ)

theorem preR_ht (b Zj n p : ℕ) (s0 : St) (hb : 8 ≤ b) (hbZ : b + 20000 < 2 ^ Zj) (h0 : s0.reg 0 = n) :
    W1gc.HT (AtOK b n p s0) (preR b) (fun s => At6 b n p s ∧ RowR b n p s0 s) (preRCost n p Zj) := by
  refine (preS_ht b Zj n p s0 hb hbZ h0).seq ?_
  intro s ⟨⟨a0, a1, a2, a3, a4, a5⟩, kr, ka, ko, r140, r141, r142⟩
  have hZ2 : 2 ≤ ZG n p := by have := ZG_ge n p; omega
  have hscr : b + 300 + scrL rowE < 2 ^ Zj := by have := rowE_ok.2.2; unfold scrL; omega
  obtain ⟨⟨v1, v2, v3, v4⟩, vc⟩ := evPL_spec b 4 (b + 4) (b + 300) (aG n p) (ZG n p) Zj (by simp [aG])
    (by omega) (by omega) hZ2 rowE (b + 160) (by simp [rowE]) (by simp [rowE]) (by simp [rowE])
    (ltG rowE_ok.1 rowE_ok.2.1 n p) hscr s
    ⟨fun i hi => by
      rcases i with _ | _ | _ | _ | i
      · simpa [aG] using a0
      · simpa [aG] using a1
      · simpa [aG] using a2
      · simpa [aG] using a3
      · exact absurd hi (by simp [aG]), a4⟩
  set s1 := ((evPL b 4 (b + 4) (b + 300) (b + 160) rowE).run s).val with hs1
  have q (i : ℕ) (h : i < b + 160) : s1.reg i = s.reg i := v2 i (Or.inl h) (Or.inl (by omega))
  have rv (i : ℕ) (hi : i < 4) : s1.reg (b + 160 + i) =
      ((([Prm.L n p, fieldDeg n, Prm.L n p + 1, Zr n p] : List ℕ).getD i 0 : ℕ) : ℤ) := by
    rw [v1 i (by simpa [rowE] using hi), rowE_val]; rfl
  have h6 : At6 b n p s1 := ⟨by rw [q _ (by omega), a0], by rw [q _ (by omega), a1], by rw [q _ (by omega), a2],
    by rw [q _ (by omega), a3], by rw [q _ (by omega), a4], by rw [q _ (by omega), a5]⟩
  refine ⟨⟨h6, h6, fun j hj => by rw [q j (by omega), kr j hj], by rw [v3, ka], by rw [v4, ko],
    by rw [q _ (by omega), r140], by rw [q _ (by omega), r141], by rw [q _ (by omega), r142],
    by simpa using rv 0 (by omega), by simpa using rv 1 (by omega), by simpa using rv 2 (by omega),
    by simpa using rv 3 (by omega)⟩, vc⟩

def rowP (fs : List AE) (A b : ℕ) : Prog := .seq (lvRunP b (preR b) [eNR0] (uR b)) (postS A b fs)

set_option maxHeartbeats 2000000 in
/-- **The row-stage numbers writer.** -/
theorem rowW (fs : List AE) (hwf : wfL 1 caG7 fs = true) (hmf : mxL caG7 fs ≤ 50000) (hopf : opsL fs ≤ 4000)
    (hlf : fs.length = 3) : TabW (fun n p i => (((stG fs 0 (rowS n p 0) n p).getD i 0 : ℕ) : ℤ)) := by
  refine ⟨fun A b _ => rowP fs A b, KN + 10 ^ 45 + 10 ^ 41, fun A b a Zi hb hA hZ n p s hs => ?_⟩
  obtain ⟨h0, h1, hz⟩ := hs
  have e4 : 2 ^ (Zi + 12) = 2 ^ Zi * 4096 := by rw [pow_add]; norm_num
  have hbZ : b + 20000 < 2 ^ (Zi + 12) := by rw [e4]; omega
  have hA' : A < 2 ^ (Zi + 12) := by rw [e4]; omega
  have hw : wfL 1 PrmC.caM [eNR0] = true := by simp [wfL, eNR0_ok.1]
  have hm : mxL PrmC.caM [eNR0] ≤ 50000 := by have := eNR0_ok.2.1; simp [mxL]; omega
  have ho : opsL [eNR0] ≤ 1000 := by have := eNR0_ok.2.2; simp [AE.opsL]; omega
  have H1 := lvRunP_ht b (Zi + 12) n p (preR b) (preRCost n p (Zi + 12)) [eNR0] (uR b) (uRCost n p (Zi + 12))
    (RowR b n p s) (RowInv b n p s) s (by omega) hbZ (by simp) hw hm ho h0 h1
    (preR_ht b (Zi + 12) n p s hb hbZ h0)
    (fun t t' ⟨⟨a0, a1, a2, a3, a4, a5⟩, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ hr ha ho =>
      ⟨fun j hj => by rw [hr j (Or.inl (by omega)), k1 j hj], by rw [ha, k2], by rw [ho, k3],
        ⟨by rw [hr _ (Or.inl (by omega)), a0], by rw [hr _ (Or.inl (by omega)), a1],
          by rw [hr _ (Or.inl (by omega)), a2], by rw [hr _ (Or.inl (by omega)), a3],
          by rw [hr _ (Or.inl (by omega)), a4], by rw [hr _ (Or.inl (by omega)), a5]⟩,
        by rw [hr _ (Or.inr ⟨by omega, by omega⟩), k4],
        by rw [hr _ (Or.inr ⟨by omega, by omega⟩), k5]; simp [rowS],
        by rw [hr _ (Or.inr ⟨by omega, by omega⟩), k6]; rfl,
        by rw [hr _ (Or.inr ⟨by omega, by omega⟩), k7], by rw [hr _ (Or.inr ⟨by omega, by omega⟩), k8],
        by rw [hr _ (Or.inr ⟨by omega, by omega⟩), k9], by rw [hr _ (Or.inr ⟨by omega, by omega⟩), k10]⟩)
    (fun k t t' ⟨k1, k2, k3, ⟨a0, a1, a2, a3, a4, a5⟩, k4, k5, k6, k7, k8, k9, k10⟩ hr ha ho =>
      ⟨fun j hj => by rw [hr j (Or.inl (by omega)), k1 j hj], by rw [ha, k2], by rw [ho, k3],
        ⟨by rw [hr _ (Or.inl (by omega)), a0], by rw [hr _ (Or.inl (by omega)), a1],
          by rw [hr _ (Or.inl (by omega)), a2], by rw [hr _ (Or.inl (by omega)), a3],
          by rw [hr _ (Or.inl (by omega)), a4], by rw [hr _ (Or.inl (by omega)), a5]⟩,
        by rw [hr _ (Or.inr ⟨by simp, by omega⟩), k4], by rw [hr _ (Or.inr ⟨by simp, by omega⟩), k5],
        by rw [hr _ (Or.inr ⟨by simp, by omega⟩), k6], by rw [hr _ (Or.inr ⟨by simp, by omega⟩), k7],
        by rw [hr _ (Or.inr ⟨by simp, by omega⟩), k8], by rw [hr _ (Or.inr ⟨by simp, by omega⟩), k9],
        by rw [hr _ (Or.inr ⟨by simp, by omega⟩), k10]⟩)
    (fun k hk t ht _ hat hv => uR_step b (Zi + 12) n p s hbZ k hk t ht hat hv)
  have L1 : rowS n p 0 ≤ Prm.J n * 2 ^ ZG n p := by
    rcases Nat.eq_zero_or_pos (Prm.J n) with hJ | hJ
    · simp [rowS, hJ]
    · have := rowS_lt n p 0
      have : 1 * 2 ^ ZG n p ≤ Prm.J n * 2 ^ ZG n p := Nat.mul_le_mul_right _ hJ
      omega
  have H2 := postG_ht fs hwf hmf hopf hlf A b (Zi + 12) n p s hbZ hA' 0 (rowS n p 0) (by simp) L1
  have H := H1.seq (H2.mono (fun t ⟨k1, k2, k3, h6, k4, k5, k6, _⟩ => ⟨k1, k2, k3, h6, by rw [k4]; rfl,
    by rw [k5, Nat.sub_self], k6⟩) (fun t ht => ht) le_rfl)
  obtain ⟨⟨k1, k2, k3, k4⟩, hc⟩ := H s rfl
  beta_reduce
  rw [show rowP fs A b = .seq (lvRunP b (preR b) [eNR0] (uR b)) (postS A b fs) from rfl]
  refine ⟨⟨fun i => ?_, k2, fun B _ hB => k3 B hB, k4⟩, ?_⟩
  · rw [k1 i]
    by_cases hi : i < 3
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi, hz i, List.getD_eq_default _ _ (by simp [stG]; omega)]; rfl
  · have b1 := base_le n p Zi [eNR0] (by have := eNR0_ok.2.2; simp [AE.opsL]; omega)
    have b2 := small_le n p Zi
    have b3 := ev_le n p Zi fs (by omega)
    have b4 := ev_le n p Zi rowE (by have := rowE_ok.2.2; simp [rowE] at this ⊢; omega)
    have b5 := uRCost_le n p Zi
    have hJ := Prm.J_le n
    have hcm : cB (DL n p) ≤ cB (DL n p + 2) := cB_mono (by omega)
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
    unfold preRCost at hc
    have e5 : (KN + 10 ^ 45 + 10 ^ 41) * BdG n p * cB Zi =
        (KN + 10 ^ 45) * BdG n p * cB Zi + 10 ^ 41 * (BdG n p * cB Zi) := by ring
    have e6 : 10 ^ 18 * BdG n p * cB Zi = 10 ^ 18 * (BdG n p * cB Zi) := by ring
    have e7 : 10 ^ 36 * BdG n p * cB Zi = 10 ^ 36 * (BdG n p * cB Zi) := by ring
    have e8 : 10 ^ 40 * BdG n p * cB Zi = 10 ^ 40 * (BdG n p * cB Zi) := by ring
    omega

/-! ### The row stages -/

aeL_def fSR (n p : ℕ) : (aG7r n p) ↦
  [WireR.WWr n p (RS.rCh n p), WireR.nIn n p (RS.rCh n p), WireR.nIn n p (RS.rCh n p) + 3]
aeL_def fSRB (n p : ℕ) : (aG7r n p) ↦
  [WireRS.WWrS n p (RS.rCh n p), WireR.nIn n p (RS.rCh n p), WireR.nIn n p (RS.rCh n p) + 3]

theorem fSR_ok : wfL 1 caG7 fSR = true ∧ mxL caG7 fSR ≤ 50000 ∧ opsL fSR ≤ 4000 ∧ fSR.length = 3 := by decide
theorem fSRB_ok : wfL 1 caG7 fSRB = true ∧ mxL caG7 fSRB ≤ 50000 ∧ opsL fSRB ≤ 4000 ∧ fSRB.length = 3 := by
  decide

theorem stG_SR (n p : ℕ) : stG fSR 0 (rowS n p 0) n p =
    [WireR.WWr n p (RS.rCh n p), WireR.nIn n p (RS.rCh n p), WireR.outR n p (RS.rCh n p)] := by
  unfold stG
  rw [show aG7 n p = aG7r n p from rfl, fSR_val, rowS_zero]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]

theorem stG_SRB (n p : ℕ) : stG fSRB 0 (rowS n p 0) n p =
    [WireRS.WWrS n p (RS.rCh n p), WireR.nIn n p (RS.rCh n p), WireR.outR n p (RS.rCh n p)] := by
  unfold stG
  rw [show aG7 n p = aG7r n p from rfl, fSRB_val, rowS_zero]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]

/--  **`GenNums3 BdG` of the row stage `SR`** (Theorem A.1). -/
theorem genNums3_SR : W12jG.GenNums3 BdG W1k.SR := by
  intro T g _
  have h := genN_of_tab _ (rowW fSR fSR_ok.1 fSR_ok.2.1 fSR_ok.2.2.1 fSR_ok.2.2.2) T g
  have hE : W12jG.envN3 W1k.SR = fun n p _ => envG (stG fSR 0 (rowS n p 0) n p) [] [] [] := by
    funext n p Uin; rw [stG_SR]; rfl
  rw [hE]; exact h

/--  **`GenNums3 BdG` of the row stage `SRB`** (Theorem A.2). -/
theorem genNums3_SRB : W12jG.GenNums3 BdG W1m.SRB := by
  intro T g _
  have h := genN_of_tab _ (rowW fSRB fSRB_ok.1 fSRB_ok.2.1 fSRB_ok.2.2.1 fSRB_ok.2.2.2) T g
  have hE : W12jG.envN3 W1m.SRB = fun n p _ => envG (stG fSRB 0 (rowS n p 0) n p) [] [] [] := by
    funext n p Uin; rw [stG_SRB]; rfl
  rw [hE]; exact h

theorem genNums3_SRB_A2 : W12jG.GenNums3 D12.BdA2 W1m.SRB := genNums3_mono bdG_le_A2 genNums3_SRB
theorem genNums3_SR_A1 (k : ℕ) (hk : 4 ≤ k) : W12jG.GenNums3 (W1k.BdA1 k) W1k.SR :=
  genNums3_mono (bdG_le_A1 k hk) genNums3_SR

/--  **The number field of the row stage of Theorem A.2** (`nRB` input), with no hypothesis. -/
theorem numsRB_A2 (T : ℕ) :
    W1jB.NumsInB D12.BdA2 3 (fun n p Uin j => [W1m.SRB.W n p Uin, W1m.SRB.nIn n p Uin, W1m.SRB.uo n p Uin].getD j 0)
      T := W12j.numsRB_of genNums3_SRB_A2 T

end W12p

end IBC

end LinearQuerySynthesis

