import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.B2First

set_option autoImplicit false

/-!
**`first_holdsV`** proves the V block B2 (`FirstStmtV`) for every admissible level block, and
**`firstStage_blocksV`** is the B2V conjunct of `BlocksHoldV`. The program `firstPV` is `firstP` with
`initPV` and `F1bV` step family; `c₀ = 64 + aL T + 8 (S + 1) + 129` with `S` the sum of `szXP` over the ten
first-stage templates (the frame of `F1bV`); the chain fit at the machine width is `CoreInV2L.chFit` (environment
bounds, `TabOK`) with the block's `ChOff` input (`chFit_of_off`); `J < 2^Z` and `n, p < 2^Z` come from
`W_h ≥ 1600 (n + p + 1) + 30 J` (the package's `Wh_ge`) and the size input, not from `Z ≥ c₀ Tb`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12l

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 W1v

set_option hygiene false in
local notation "WH" => PrmB.Wh n p
set_option hygiene false in
local notation "NI" => WireP.nIn n p (RS.rCh n p)

/-- **B2, `FirstStage(e, gL)`, for every admissible level block.** -/
theorem first_holdsV {Bd : ℕ → ℕ → ℕ} {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {Dc : CData}
    (hC : COKV Bd T Dc) (e : Bool) (gL : ℕ) (hgL : 8 ≤ gL) (hgLa : gL + 7 * (2 + 2 * T) ≤ Lay.aL T)
    (hgd : Lay.gB T Lay.kAd + 2 + 2 * T ≤ gL) : FirstStmtV T SS Ds Dc e gL := by
  obtain ⟨P, Kx, hP⟩ := F1bV_iff.1 hC.f1b
  obtain ⟨PL, KL, hPL⟩ := hC.lv gL (by omega)
  obtain ⟨cd, hcd⟩ := hC.dec.2
  obtain ⟨ca, hca⟩ := hC.ad.2
  obtain ⟨Sx, hSx⟩ : ∃ S, S = szXP FirstWT.decWX + szXP FirstWT.adWX + szXP SelT.selX + szXP LvT.lvAdX +
      szXP PhT.phX + szXP LvT.stAdX + szXP ChT.childAX + szXP CholT.cholX + szXP ChT.childBX + szXP LvT.chAdX :=
    ⟨_, rfl⟩
  refine ⟨firstPV P PL T gL, Kx + KL + 400, 64 + Lay.aL T + 8 * (Sx + 1) + 129, ?_⟩
  intro n p Uin hA Z Zb v hc0 hZb hv hZ hF1 hOff s hs
  obtain ⟨-, hdT, -⟩ := hcd n p Uin hA.admW
  obtain ⟨-, haT, -⟩ := hca n p Uin hA.admW
  have hc0' : 64 + Lay.aL T + 8 * (Sx + 1) + 129 < 2 ^ Z := lt_of_le_of_lt hc0 Nat.lt_two_pow_self
  have hfrD : ∀ q ∈ [FirstWT.decWX, FirstWT.adWX], 64 + Lay.aL T + 8 * (szXP q + 1) < 2 ^ Z := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> omega
  have hfrL : ∀ q ∈ [SelT.selX, LvT.lvAdX, PhT.phX, LvT.stAdX, ChT.childAX, CholT.cholX, ChT.childBX, LvT.chAdX],
      64 + Lay.aL T + 8 * (szXP q + 1) < 2 ^ Z := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hfit : LvT.ChFit (chCut n p) (PrmC.Mg n p) Z (Prm.J n) (WireP.oA n p (RS.rCh n p)) :=
    chFit_of_off _ _ (W1v.chFit_cut n p _ _ _ _ (hC.chFit n p)) hOff
  have hZ2 : Z < 2 ^ Z := Nat.lt_two_pow_self
  have hB := cB_ge Z
  -- 1-4: the pre-loop part
  obtain ⟨⟨hI, h20⟩, pc⟩ := pre_specV (SS := SS) (Ds := Ds) (e := e) (gL := gL) (Z := Z) (Zb := Zb) (v := v)
    (Kx := Kx) (P := P) hA hP hdT haT hgL hgLa hgd hZb hfrD hF1 (by omega) hv hfit s hs
  set sL := ((prePV P T).run s).val with hsL
  -- the level loop
  obtain ⟨Bl, hBl⟩ : ∃ Bl, Bl = KL * Dc.BdL n p * cB (Lay.Zlay T) := ⟨_, rfl⟩
  have hLoad : ∀ i < Prm.J n, LoadT PL n p T gL Bl i := fun i hi => by
    rw [hBl]; exact hPL 80 (Lay.aL T) (Lay.Zlay T) (by norm_num) hgLa (by omega) hC.hT (Zlay_lt T) n p i hi
  have hs16 : s.reg 16 = n := hs.2.2.1.1
  have hs17 : s.reg 17 = p := hs.2.2.1.2.1
  obtain ⟨hE, rc⟩ := rep_ghost (x := 20) (body := lvBody P PL T gL)
    (LInvV Z v e n p Uin T gL s (s.out ++ tapeOf e v (NI * WH) NI (tab1 WH NI) [Gt.const 0, Gt.const 1]))
    (lvF n p) (lvBdV n p Kx (v + cB Z) Z (cB Zb) Bl)
    (body_stepV hA hP hLoad hgL hgLa hZb hfrL hF1 (by omega) hv hs16 hs17) (Prm.J n)
    (WireP.oA n p (RS.rCh n p), decSteps n p Uin) sL ⟨hI, h20⟩
  set sE := ((Prog.rep (.reg 20) (lvBody P PL T gL)).run sL).val with hsE
  rw [gh_costV] at rc
  obtain ⟨eE, eEnc, eout, -, -, efr, earr, efs, -, -⟩ := hE
  simp only [chSteps, List.append_nil] at efs
  rw [← efs, foldS_firstSteps] at eEnc
  rw [← efs] at eout
  -- 5: the wire base
  have e22 : sE.reg 22 = (Aw n p : ℤ) := (efr 22 (by omega) (by omega)).trans (hs.2.2.1.2.2.1 4 (by omega))
  have e64 : sE.reg 64 = ((fin1 n p (RS.rCh n p) Uin).1 : ℤ) := eEnc.1
  have e1 : sE.reg 1 = ((NI * WH : ℕ) : ℤ) := eE.2.1
  obtain ⟨c1, c2⟩ := fin1_counters n p Uin
  have hst := kr_le_stH n p Uin
  obtain ⟨f1, fc1⟩ := tr_opR .add 40 22 64 Z (by omega) (by omega) (by omega) sE
    ⟨by rw [e22]; exact natAbs_lt (by omega), by rw [e64]; exact natAbs_lt (by omega), by
      rw [e22, e64]; show ((Aw n p : ℤ) + ((fin1 n p (RS.rCh n p) Uin).1 : ℤ)).natAbs < _
      rw [← Nat.cast_add]; exact natAbs_lt (by omega)⟩
  set s1 := ((Prog.ins (.op .add (.reg 40) (.reg 22) (.reg 64))).run sE).val with hs1
  have s1_40 : s1.reg 40 = ((Aw n p + (fin1 n p (RS.rCh n p) Uin).1 : ℕ) : ℤ) := by
    rw [f1, setReg_eq, e22, e64]; push_cast; rfl
  have s1_1 : s1.reg 1 = ((NI * WH : ℕ) : ℤ) := by rw [f1, setReg_ne _ _ (by omega), e1]
  have hval : ((Aw n p + (fin1 n p (RS.rCh n p) Uin).1 : ℕ) : ℤ) - ((NI * WH : ℕ) : ℤ) =
      ((Aw n p + (WireM.wordCirc n p (RS.rCh n p) Uin).length : ℕ) : ℤ) := by
    rw [c1]; push_cast; ring
  obtain ⟨f2, fc2⟩ := tr_opR .sub 40 40 1 Z (by omega) (by omega) (by omega) s1
    ⟨by rw [s1_40]; exact natAbs_lt (by omega), by rw [s1_1]; exact natAbs_lt (by omega), by
      rw [s1_40, s1_1]; show (((Aw n p + (fin1 n p (RS.rCh n p) Uin).1 : ℕ) : ℤ) - ((NI * WH : ℕ) : ℤ)).natAbs < _
      rw [hval]; exact natAbs_lt (by omega)⟩
  set s2 := ((Prog.ins (.op .sub (.reg 40) (.reg 40) (.reg 1))).run s1).val with hs2
  -- the run
  have ev : ((firstPV P PL T gL).run s).val = s2 := by
    simp only [firstPV, finalP, run_seq_val]
    rw [← hsL, ← hsE, ← hs1]
  have ec : ((firstPV P PL T gL).run s).cost = ((prePV P T).run s).cost +
      ((Prog.rep (.reg 20) (lvBody P PL T gL)).run sL).cost +
      ((Prog.ins (.op .add (.reg 40) (.reg 22) (.reg 64))).run sE).cost +
      ((Prog.ins (.op .sub (.reg 40) (.reg 40) (.reg 1))).run s1).cost := by
    simp only [firstPV, finalP, run_seq_cost]
    rw [← hsL, ← hsE, ← hs1]
    omega
  rw [ev, ec]
  refine ⟨⟨?_, ?_, ?_, ⟨fun j hj hne => ?_, fun A hA hn => ?_⟩⟩, ?_⟩
  · rw [f2, f1]
    exact EncV_setReg (Or.inl (show (40 : ℕ) < 64 by norm_num)) _
      (EncV_setReg (Or.inl (show (40 : ℕ) < 64 by norm_num)) _ eEnc)
  · rw [f2, W1v.setReg_out, f1, W1v.setReg_out, eout]
    conv_rhs => rw [foldS_firstSteps_gates, tapeOf_cons2]
    rw [List.append_assoc]
  · show s2.reg 40 = _
    rw [f2, setReg_eq]
    show s1.reg 40 - s1.reg 1 = _
    rw [s1_40, s1_1, hval, (bases n p Uin).1, gates1_tab, List.length_map]
  · have hj40 : j ≠ 40 := fun h => hne (by rw [h]; rfl)
    rw [f2, setReg_ne _ _ hj40, f1, setReg_ne _ _ hj40]
    rcases hj with rfl | rfl | ⟨h1, h2⟩
    · rw [eE.1, hs.1]
    · rw [eE.2.2.2.1, hs.2.1]
    · exact efr j h1 h2
  · simp only [not_or, not_and, not_lt] at hn
    rw [f2, W1v.setReg_arr, f1, W1v.setReg_arr]
    exact earr A hA hn.1 hn.2.1 hn.2.2.1 (by
      by_cases h : gL ≤ A
      · exact Or.inr (hn.2.2.2 h)
      · exact Or.inl (by omega))
  · -- the cost
    have hcf : costFV WH (NI * WH) (NI * WH + 1) Kx (v + cB Z) Z (cB Zb) (firstSteps n p Uin) (initS WH NI) =
        costFV WH (NI * WH) (NI * WH + 1) Kx (v + cB Z) Z (cB Zb) (decSteps n p Uin) (initS WH NI) +
          costFV WH (NI * WH) (NI * WH + 1) Kx (v + cB Z) Z (cB Zb)
            (chSteps (chCut n p) (Prm.J n) (WireP.oA n p (RS.rCh n p)))
            (foldS WH (NI * WH) (NI * WH + 1) (decSteps n p Uin) (initS WH NI)).2 := by
      rw [firstSteps_split, costFV_append]
    have hce := costFV_eq WH (NI * WH) (NI * WH + 1) Kx (v + cB Z) Z (cB Zb) (firstSteps n p Uin) (initS WH NI)
    rw [foldS_firstSteps] at hce
    have hm := Nat.mul_le_mul_left (Kx * (v + cB Z)) (Phi_fin n p Uin)
    rw [Nat.mul_add (Kx * (v + cB Z))] at hm
    have hadd : stepsCostMV WH (NI * WH) (NI * WH + 1) ((Kx + KL + 400) * (v + cB Z)) Z ((Kx + KL + 400) * cB Zb)
        (firstSteps n p Uin) (initS WH NI) = stepsCostMV WH (NI * WH) (NI * WH + 1) (Kx * (v + cB Z)) Z
          ((Kx + KL + 400) * cB Zb) (firstSteps n p Uin) (initS WH NI) +
          obSumV WH (firstSteps n p Uin) * ((KL + 400) * (v + cB Z)) := by
      rw [show (Kx + KL + 400) * (v + cB Z) = Kx * (v + cB Z) + (KL + 400) * (v + cB Z) by ring, stepsCostMV_add]
    have hmb := stepsCostMV_mono WH (NI * WH) (NI * WH + 1) (Zs := Z) (le_refl (Kx * (v + cB Z)))
      (Nat.mul_le_mul_right (cB Zb) (show Kx ≤ Kx + KL + 400 by omega)) (firstSteps n p Uin) (initS WH NI)
    have hob : 8 * Prm.J n + 2 ≤ obSumV WH (firstSteps n p Uin) := by
      have := length_le_obSumV WH (firstSteps n p Uin); rw [_root_.LinearQuerySynthesis.IBC.W12f.first_length] at this; exact this
    have hWge := AddrP.Wh_ge n p
    have hJZ : Prm.J n < 2 ^ Z := by omega
    have hacc : acc 20 (Prm.J n) ≤ 2 * Z + 1 := acc_le' (by omega) (natAbs_lt hJZ)
    have hcN : cN (Prm.J n) 1 ≤ cB Z := cN_le_cB hJZ (by omega)
    have q1 : obSumV WH (firstSteps n p Uin) * ((KL + 400) * (v + cB Z)) =
        KL * (obSumV WH (firstSteps n p Uin) * (v + cB Z)) + 400 * (obSumV WH (firstSteps n p Uin) * (v + cB Z)) := by
      ring
    have q2 : (8 * Prm.J n + 2) * (v + cB Z) ≤ obSumV WH (firstSteps n p Uin) * (v + cB Z) :=
      Nat.mul_le_mul_right _ hob
    have q3 : (8 * Prm.J n + 2) * (v + cB Z) = 8 * (Prm.J n * (v + cB Z)) + 2 * (v + cB Z) := by ring
    have q4 : Prm.J n * cB Z ≤ Prm.J n * (v + cB Z) := Nat.mul_le_mul_left _ (by omega)
    have q5 : Prm.J n * cN (Prm.J n) 1 ≤ Prm.J n * cB Z := Nat.mul_le_mul_left _ hcN
    have q6 : Prm.J n * (100 * cB Z + Bl) = 100 * (Prm.J n * cB Z) + KL * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) := by
      rw [hBl]; ring
    have q8 : (Kx + KL + 400) * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) =
        Kx * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) + KL * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) +
          400 * (Prm.J n * Dc.BdL n p * cB (Lay.Zlay T)) := by ring
    have q9 : (Kx + KL + 400) * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * (v + cB Z) =
        Kx * (v + cB Z) * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin) + Kx * (v + cB Z) +
          KL * (((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * (v + cB Z)) +
          400 * (((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * (v + cB Z)) := by ring
    have q10 : (NI * WH + WH + 1) * cB Z ≤
        ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * (v + cB Z) :=
      Nat.mul_le_mul (by omega) (by omega)
    have q10' : 100 * (NI * WH + WH + 1) * cB Z = 100 * ((NI * WH + WH + 1) * cB Z) := by ring
    have q11 : v + cB Z ≤ ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * (v + cB Z) :=
      Nat.le_mul_of_pos_left _ (by omega)
    rw [hadd, q8, q9]
    rw [q10'] at pc
    rw [q6] at rc
    omega

/-- **B2V in `BlocksHoldV`**: the first stage of both passes, at the level blocks `kL0` and `kL1`. -/
theorem firstStage_blocksV : ∀ (Bd : ℕ → ℕ → ℕ) (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (Dc : CData),
    HypsV Bd T SS Ds Dc → ∀ e, FirstStmtV T SS Ds Dc e (Lay.gB T (if e then Lay.kL1 else Lay.kL0)) := by
  intro Bd T SS Ds Dc hH e
  refine first_holdsV hH.1 e _ ?_ ?_ ?_ <;> cases e <;>
    simp only [Lay.gB, Lay.aL, Lay.kL1, Lay.kL0, Lay.kAd, Bool.false_eq_true, ite_true, ite_false] <;> omega

end W12l

end IBC

end LinearQuerySynthesis

