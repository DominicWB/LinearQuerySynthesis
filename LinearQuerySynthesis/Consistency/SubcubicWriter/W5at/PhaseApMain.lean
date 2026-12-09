import LinearQuerySynthesis.Consistency.SubcubicWriter.W5at.PhaseAp

set_option autoImplicit false

/-! # Conditional phase-amplitude twin `phaseAp_twin_of` (given `RowStage` and `RowAngEnc`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5at

open IBC IBC.LP SLC TwinRC HornerTwin ColumnWords RecordColumn RecordColumn.Arrays

/-! ## Shared polynomial bounds on plan quantities (reused by `PhaseG`) -/

section Bounds

variable {P : Shape} {d : ℕ} (G : Plan P d) (wa wz : ℕ)

theorem planSmall_ge_fields :
    P.E ≤ planSmall G wa wz ∧ P.b ≤ planSmall G wa wz ∧ G.n ≤ planSmall G wa wz ∧
    G.L ≤ planSmall G wa wz ∧ G.Q.size ≤ planSmall G wa wz ∧ G.ea ≤ planSmall G wa wz ∧
    G.ez ≤ planSmall G wa wz ∧ G.va ≤ planSmall G wa wz ∧ G.vz ≤ planSmall G wa wz ∧
    G.prec ≤ planSmall G wa wz ∧ G.bB ≤ planSmall G wa wz := by
  unfold planSmall; omega

theorem e_le_S : G.e ≤ planSmall G wa wz + 1 := by
  rw [plan_e]; unfold planSmall; omega

theorem mmN_le_S : mmN G ≤ 110 * (planSmall G wa wz + 1) := by
  have he := e_le_S G wa wz
  have hf := planSmall_ge_fields G wa wz
  unfold mmN; omega

theorem w_le_S2 : G.w ≤ 230 * (planSmall G wa wz + 1) ^ 2 := by
  set S := planSmall G wa wz + 1
  have hmm : mmN G ≤ 110 * S := mmN_le_S G wa wz
  have hL : G.L ≤ S := by unfold S planSmall; omega
  have hn : G.n ≤ S := by unfold S planSmall; omega
  have hS1 : 1 ≤ S := by omega
  have hw : G.w = mmN G + G.L * (G.n + mmN G + 2) + 3 := rfl
  rw [hw]
  have h1 : G.L * (G.n + mmN G + 2) ≤ S * (113 * S) := Nat.mul_le_mul hL (by omega)
  nlinarith

theorem pwN_le_S2 : pwN G ≤ 480 * (planSmall G wa wz + 1) ^ 2 := by
  set S := planSmall G wa wz + 1
  have hw := w_le_S2 G wa wz
  have hpr : G.prec + 3 ≤ 4 * S := by unfold S planSmall; omega
  have hbB : G.bB + 1 ≤ 2 * S := by unfold S planSmall; omega
  have hS1 : 1 ≤ S := by omega
  have hpw : pwN G = 2 * G.w + (G.prec + 3) * (G.bB + 1) + 10 := rfl
  rw [hpw]
  have hmul : (G.prec + 3) * (G.bB + 1) ≤ (4 * S) * (2 * S) := Nat.mul_le_mul hpr hbB
  have hS2 : S ^ 2 = S * S := sq S
  have h1 : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S hS1
  have hw' : G.w ≤ 230 * S ^ 2 := hw
  nlinarith

theorem D_le_KS : G.D ≤ (P.s + P.k + 1) * (planSmall G wa wz + 1) := by
  have hD : G.D = (G.L + 1) * P.k := rfl
  rw [hD]
  have hL : G.L + 1 ≤ planSmall G wa wz + 1 := by unfold planSmall; omega
  have hk : P.k ≤ P.s + P.k + 1 := by omega
  rw [mul_comm]
  exact Nat.mul_le_mul hk hL

theorem pow_le_pow_of_ge {S a b : ℕ} (hS : 1 ≤ S) (hab : a ≤ b) : S ^ a ≤ S ^ b :=
  Nat.pow_le_pow_right hS hab

theorem angN_le {TAg : LProg} {CAg : ℕ}
    (hAg : ∀ W prec b : ℕ, IsTwin TAg 3 (fun xs _ => xs = [(W : ℤ), (prec : ℤ), (b : ℤ)])
      (fun _ _ => TwinLX.encLEs ((AngC.Ang W prec b 0 1 2).map Refined.LX.LE.e))
      (fun _ => CAg * (prec + b + 1) ^ 4) (fun _ => CAg * (prec + b + 1))) :
    (angN G).length ≤ 16 * CAg * (planSmall G wa wz + 1) ^ 4 := by
  have h := IsTwin.out_len_le (hAg (pwN G) G.prec G.bB)
    [(pwN G : ℤ), (G.prec : ℤ), (G.bB : ℤ)] ⟨[], []⟩ rfl rfl
  set S := planSmall G wa wz + 1
  have hpb : G.prec + G.bB + 1 ≤ 2 * S := by unfold S planSmall; omega
  have h4 : (G.prec + G.bB + 1) ^ 4 ≤ (2 * S) ^ 4 := Nat.pow_le_pow_left hpb 4
  have e : (2 * S) ^ 4 = 16 * S ^ 4 := by ring
  rw [e] at h4
  have hmul : CAg * (G.prec + G.bB + 1) ^ 4 ≤ CAg * (16 * S ^ 4) := Nat.mul_le_mul_left _ h4
  have e2 : CAg * (16 * S ^ 4) = 16 * CAg * S ^ 4 := by ring
  unfold angN; omega

theorem pcodeN_le {TL : LProg} {CL : ℕ}
    (hL : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin TL 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => CL * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => CL)) :
    (pcodeN G).length ≤ CL * (2 + (angN G).length + 1) * (pwN G + 1) ^ 2 := by
  have hpw1 : 1 ≤ pwN G := by unfold pwN; rw [plan_Wp]; omega
  unfold angN
  have h := IsTwin.out_len_le (hL (pwN G) 2 (AngC.Ang (pwN G) G.prec G.bB 0 1 2) 0)
    [(pwN G : ℤ), 2, 0, ((TwinLX.encLEs ((AngC.Ang (pwN G) G.prec G.bB 0 1 2).map Refined.LX.LE.e)).length : ℤ)]
    ⟨[], TwinLX.encLEs ((AngC.Ang (pwN G) G.prec G.bB 0 1 2).map Refined.LX.LE.e)⟩ rfl
    ⟨rfl, ⟨by simp, fun j _ => by simp⟩, AngC.Ang_ok _ _ _ (by decide) (by decide), hpw1⟩
  rw [encGtL_length] at h
  change 3 * (pcodeN G).length ≤ _ at h
  omega

theorem floorsG_le {TF : LProg} {cF jF : ℕ}
    (hF : ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
      IsTwin TF 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
          PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
        (fun _ _ => encGtL G.floorsG) (fun _ => planWork G wa wz cF jF) (fun _ => planFit G wa wz cF jF))
    {aA aZ aR aT aL aRR aDR aCR : ℕ} {m : Mem}
    (hm : PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m) :
    (encGtL G.floorsG).length ≤ planWork G wa wz cF jF :=
  IsTwin.out_len_le (hF P d G wa wz aA aZ aR aT aL aRR aDR aCR) _ m (planArgs_length ..) ⟨rfl, hm⟩

theorem phPre_ws {TF TL TAg body : LProg} (hF : TF.WS 33) (hL : TL.WS 4) (hAg : TAg.WS 3)
    (hb : body.WS 84) : (phPre TF TL TAg body).WS 33 := by
  unfold phPre
  refine chain_ws 33 ppSS1 _ (by simp [ppSS1, cWS, Stp.WS, Atom.WS]) ?_
  refine matP_ws (callWS hF (by simp [idArgs]) (by simp [ppSS1, idArgs, Atom.WS]; omega)) ?_
  refine chain_ws _ ppSS2 _ (by simp [ppSS1, ppSS2, cWS, Stp.WS, Atom.WS]) ?_
  refine matP_ws (by simp [ppSS1, ppSS2, negEncA, outsP, LProg.WS, Atom.WS]) ?_
  refine matP_ws (callWS hL rfl (by simp [ppSS1, ppSS2, Atom.WS])) ?_
  refine chain_ws _ ppSS3 _ (by simp [ppSS1, ppSS2, ppSS3, cWS, Stp.WS, Atom.WS]) ?_
  refine matP_ws (callWS hAg rfl (by simp [ppSS1, ppSS2, ppSS3, Atom.WS])) ?_
  refine matP_ws (callWS hL rfl (by simp [ppSS1, ppSS2, ppSS3, Atom.WS])) ?_
  refine chain_ws _ ppSS4 _ (by simp [ppSS1, ppSS2, ppSS3, ppSS4, cWS, Stp.WS, Atom.WS]) ?_
  simpa [ppSS1, ppSS2, ppSS3, ppSS4] using hb

theorem aaBody_ws {TA TO : LProg} (hA : TA.WS 3) (hO : TO.WS 10) : (aaBody TA TO).WS 84 := by
  unfold aaBody
  refine chain_ws 84 aaSS1 _ (by simp [aaSS1, cWS, Stp.WS, Atom.WS]) ?_
  refine matP_ws (callWS hA rfl (by simp [aaSS1, Atom.WS])) ?_
  refine matP_ws (by simp [aaSS1, outsP, LProg.WS, Atom.WS]) ?_
  refine matP_ws (callWS hO rfl (by simp [aaSS1, Atom.WS])) ?_
  exact ⟨by simp [aaSS1, Atom.WS], aaJob_ws⟩

theorem isTwin_of_exists_mem {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (hws : T.WS k) (h : (∃ xs m, xs.length = k ∧ pre xs m) → IsTwin T k pre out W B) :
    IsTwin T k pre out W B where
  ws := hws
  run xs m hl hp := (h ⟨xs, m, hl, hp⟩).run xs m hl hp
  work xs m hl hp := (h ⟨xs, m, hl, hp⟩).work xs m hl hp
  fits Z xs m hl hp := (h ⟨xs, m, hl, hp⟩).fits Z xs m hl hp

end Bounds

set_option maxHeartbeats 800000 in
theorem phaseAp_twin_of (hFl : RowStage fun G => encGtL G.floorsG) (hAg : RowAngEnc) :
    ∃ (T : LProg) (c j : ℕ), ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d)
      (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
      IsTwin T 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
          PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
        (fun _ _ => encA G)
        (fun _ => planWork G wa wz c j) (fun _ => planFit G wa wz c j) := by
  obtain ⟨TF, cF, jF, hF⟩ := hFl
  obtain ⟨TAg, CAg, hAg'⟩ := hAg
  obtain ⟨TL, CL, hL⟩ := GateTwin.wcircLets_twin
  obtain ⟨TA, CA, hA⟩ := GateTwin.affine_twin
  obtain ⟨TO, CO, hO⟩ := GateTwin.compLetsOut_twin
  set c := 100000 + 20 * cF + 500 * CAg + 200000000 * CL + 200000000 * CL * (CAg + 1) +
    3000000000 * CO * (CAg + 1) + 5000 * CA with hc
  set j := jF + 12 with hj
  refine ⟨phPre TF TL TAg (aaBody TA TO), c, j, fun P d G wa wz aA aZ aR aT aL aRR aDR aCR => ?_⟩
  have hws : (phPre TF TL TAg (aaBody TA TO)).WS 33 :=
    phPre_ws (hF P d G wa wz aA aZ aR aT aL aRR aDR aCR).ws (hL 0 0 [] 0).ws (hAg' 0 0 0).ws
      (aaBody_ws (hA 0 0 0).ws (hO 0 0 0 0 0 (fun _ => []) [] [] 0 0 0).ws)
  refine isTwin_of_exists_mem hws fun ⟨xs0, m0, _, hxs0, hm0⟩ => ?_
  set K := P.s + P.k + 1 with hK
  set S := planSmall G wa wz + 1 with hS
  set U := K ^ 2 * S ^ j with hU
  have hK1 : 1 ≤ K := by omega
  have hS1 : 1 ≤ S := by omega
  have hK2 : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K hK1
  have hU1 : 1 ≤ U := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (pow_ne_zero 2 (by omega)) (pow_ne_zero j (by omega)))
  have hSj : ∀ r, r ≤ 12 → S ^ r ≤ S ^ j := fun r hr => pow_le_pow_of_ge hS1 (by omega)
  have hSU : ∀ r, r ≤ 12 → S ^ r ≤ U := fun r hr =>
    le_trans (hSj r hr) (Nat.le_mul_of_pos_left _ (by omega))
  have hKSU : ∀ r, r ≤ 12 → K * S ^ r ≤ U := fun r hr =>
    Nat.mul_le_mul (by rw [sq]; nlinarith) (hSj r hr)
  have hSjF : S ^ jF ≤ S ^ j := pow_le_pow_of_ge hS1 (by omega)
  have hfl_enc : (encGtL G.floorsG).length ≤ cF * U := by
    have h1 := floorsG_le G wa wz hF hm0
    unfold planWork at h1
    rw [← hK, ← hS] at h1
    have h2 : cF * K ^ 2 * S ^ jF ≤ cF * K ^ 2 * S ^ j := Nat.mul_le_mul_left _ hSjF
    have e : cF * K ^ 2 * S ^ j = cF * U := by rw [hU]; ring
    rw [e] at h2; omega
  have hfl_len : G.floorsG.length ≤ cF * U := by rw [encGtL_length] at hfl_enc; omega
  have hpw : pwN G ≤ 480 * S ^ 2 := pwN_le_S2 G wa wz
  have hpw1 : pwN G + 1 ≤ 481 * S ^ 2 := by have : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S hS1; omega
  have hD : G.D ≤ K * S := D_le_KS G wa wz
  have hang : (angN G).length ≤ 16 * CAg * S ^ 4 := angN_le G wa wz hAg'
  have hnc : (ncodeN G).length ≤ CL * 14 * (pwN G + 1) ^ 2 := by
    have h1 : 1 ≤ pwN G := by unfold pwN; rw [plan_Wp]; omega
    have h2 := ncode_le hL (pwN G) h1
    change 3 * (ncodeN G).length ≤ _ at h2; omega
  have hpc : (pcodeN G).length ≤ CL * (2 + (angN G).length + 1) * (pwN G + 1) ^ 2 := pcodeN_le G hL
  have hpw2 : (pwN G + 1) ^ 2 ≤ 232000 * S ^ 4 := by
    calc (pwN G + 1) ^ 2 ≤ (481 * S ^ 2) ^ 2 := Nat.pow_le_pow_left hpw1 2
      _ = 231361 * S ^ 4 := by ring
      _ ≤ 232000 * S ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
  have hpw3 : (pwN G + 1) ^ 3 ≤ 112000000 * S ^ 6 := by
    calc (pwN G + 1) ^ 3 ≤ (481 * S ^ 2) ^ 3 := Nat.pow_le_pow_left hpw1 3
      _ = 111284641 * S ^ 6 := by ring
      _ ≤ 112000000 * S ^ 6 := Nat.mul_le_mul_right _ (by norm_num)
  have hCL_nc : CL * 14 * (pwN G + 1) ^ 2 ≤ 3300000 * CL * S ^ 4 := by
    calc CL * 14 * (pwN G + 1) ^ 2 ≤ CL * 14 * (232000 * S ^ 4) := Nat.mul_le_mul_left _ hpw2
      _ = 3248000 * CL * S ^ 4 := by ring
      _ ≤ 3300000 * CL * S ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  have hnc_S4 : (ncodeN G).length ≤ 3300000 * CL * S ^ 4 := le_trans hnc hCL_nc
  have hang3 : 2 + (angN G).length + 1 + 1 ≤ 20 * (CAg + 1) * S ^ 4 := by
    have : 1 ≤ S ^ 4 := Nat.one_le_pow 4 S hS1
    have h16 : 16 * CAg * S ^ 4 ≤ 20 * CAg * S ^ 4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    have e : 20 * (CAg + 1) * S ^ 4 = 20 * CAg * S ^ 4 + 20 * S ^ 4 := by ring
    omega
  have hCL_pc : CL * (2 + (angN G).length + 1) * (pwN G + 1) ^ 2 ≤ 4700000 * CL * (CAg + 1) * S ^ 8 := by
    have h1 : 2 + (angN G).length + 1 ≤ 20 * (CAg + 1) * S ^ 4 := by omega
    calc CL * (2 + (angN G).length + 1) * (pwN G + 1) ^ 2
        ≤ CL * (20 * (CAg + 1) * S ^ 4) * (232000 * S ^ 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left CL h1) hpw2
      _ = 4640000 * CL * (CAg + 1) * S ^ 8 := by ring
      _ ≤ 4700000 * CL * (CAg + 1) * S ^ 8 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
  have hpc_S8 : (pcodeN G).length ≤ 4700000 * CL * (CAg + 1) * S ^ 8 := le_trans hpc hCL_pc
  have hCO_S10 : CO * (2 + (angN G).length + 1 + 1) * (pwN G + 1) ^ 3 ≤ 2240000000 * CO * (CAg + 1) * S ^ 10 := by
    calc CO * (2 + (angN G).length + 1 + 1) * (pwN G + 1) ^ 3
        ≤ CO * (20 * (CAg + 1) * S ^ 4) * (112000000 * S ^ 6) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left CO hang3) hpw3
      _ = 2240000000 * CO * (CAg + 1) * S ^ 10 := by ring
  have hns_S4 : nsizeN G ≤ (481 + 3300000 * CL) * S ^ 4 := by
    unfold nsizeN
    have h1 : pwN G + 1 ≤ 481 * S ^ 4 := le_trans hpw1 (Nat.mul_le_mul_left _ (pow_le_pow_of_ge hS1 (by omega)))
    have e : (481 + 3300000 * CL) * S ^ 4 = 481 * S ^ 4 + 3300000 * CL * S ^ 4 := by ring
    omega
  have hps_S8 : psizeN G ≤ (961 + 4700000 * CL * (CAg + 1)) * S ^ 8 := by
    unfold psizeN
    have h1 : 2 * pwN G + 1 ≤ 961 * S ^ 8 := by
      have h28 : S ^ 2 ≤ S ^ 8 := pow_le_pow_of_ge hS1 (by omega)
      have h18 : 1 ≤ S ^ 8 := Nat.one_le_pow 8 S hS1
      omega
    have e : (961 + 4700000 * CL * (CAg + 1)) * S ^ 8 = 961 * S ^ 8 + 4700000 * CL * (CAg + 1) * S ^ 8 := by ring
    omega
  have hD1 : G.D + 1 ≤ 2 * K * S := by
    have hKS1 : 1 ≤ K * S := Nat.mul_pos hK1 hS1
    rw [show 2 * K * S = 2 * (K * S) by ring]; omega
  have hDns : (G.D + 1) * nsizeN G ≤ (962 + 6600000 * CL) * U := by
    calc (G.D + 1) * nsizeN G
        ≤ (2 * K * S) * ((481 + 3300000 * CL) * S ^ 4) := Nat.mul_le_mul hD1 hns_S4
      _ = (962 + 6600000 * CL) * (K * S ^ 5) := by ring
      _ ≤ (962 + 6600000 * CL) * U := Nat.mul_le_mul_left _ (hKSU 5 (by omega))
  have hDps : (G.D + 1) * psizeN G ≤ (1922 + 9400000 * CL * (CAg + 1)) * U := by
    calc (G.D + 1) * psizeN G
        ≤ (2 * K * S) * ((961 + 4700000 * CL * (CAg + 1)) * S ^ 8) := Nat.mul_le_mul hD1 hps_S8
      _ = (1922 + 9400000 * CL * (CAg + 1)) * (K * S ^ 9) := by ring
      _ ≤ (1922 + 9400000 * CL * (CAg + 1)) * U := Nat.mul_le_mul_left _ (hKSU 9 (by omega))
  have hpwU : pwN G ≤ 480 * U := le_trans hpw (Nat.mul_le_mul_left _ (hSU 2 (by omega)))
  have hpcU : (pcodeN G).length ≤ 4700000 * CL * (CAg + 1) * U :=
    le_trans hpc_S8 (Nat.mul_le_mul_left _ (hSU 8 (by omega)))
  have hbB_U : G.bB ≤ U := le_trans (by unfold S planSmall; omega : G.bB ≤ S) (by simpa using hSU 1 (by omega))
  have hwork_eq : planWork G wa wz c j = c * U := by unfold planWork; rw [hU, hK, hS]; ring
  have hBIGa : BIGa G ≤ G.base + planWork G wa wz c j := by
    rw [hwork_eq]
    have hba : BIGa G = G.base + G.floorsG.length + (G.D + 1) * nsizeN G + 2 * pwN G +
        (pcodeN G).length + 1 + (G.D + 1) * psizeN G + 3 * G.bB + 12 := by
      unfold BIGa BIGp; ring
    rw [hba]
    have hsum : G.floorsG.length + (G.D + 1) * nsizeN G + 2 * pwN G + (pcodeN G).length + 1 +
        (G.D + 1) * psizeN G + 3 * G.bB + 12 ≤ c * U := by
      have h1 : (cF + 962 + 6600000 * CL + 960 + 4700000 * CL * (CAg + 1) + 1 +
          1922 + 9400000 * CL * (CAg + 1) + 3 + 12) * U ≤ c * U :=
        Nat.mul_le_mul_right U (by rw [hc]; simp only [mul_assoc]; omega)
      have e : (cF + 962 + 6600000 * CL + 960 + 4700000 * CL * (CAg + 1) + 1 +
          1922 + 9400000 * CL * (CAg + 1) + 3 + 12) * U =
          cF * U + (962 + 6600000 * CL) * U + 960 * U + 4700000 * CL * (CAg + 1) * U + U +
          (1922 + 9400000 * CL * (CAg + 1)) * U + 3 * U + 12 * U := by ring
      rw [e] at h1
      omega
    omega
  have hBIGp : BIGp G ≤ BIGa G := by unfold BIGa; omega
  have hBF_pw2 : 2 * pwN G + 2 + CO * (2 + (angN G).length + 1 + 1) * (pwN G + 1) ^ 3 ≤
      G.base + planWork G wa wz c j := by
    rw [hwork_eq]
    have hCO_U : CO * (2 + (angN G).length + 1 + 1) * (pwN G + 1) ^ 3 ≤ 2240000000 * CO * (CAg + 1) * U :=
      le_trans hCO_S10 (Nat.mul_le_mul_left _ (hSU 10 (by omega)))
    have h1 : (960 + 2 + 2240000000 * CO * (CAg + 1)) * U ≤ c * U :=
      Nat.mul_le_mul_right U (by rw [hc]; simp only [mul_assoc]; omega)
    have e : (960 + 2 + 2240000000 * CO * (CAg + 1)) * U =
        960 * U + 2 * U + 2240000000 * CO * (CAg + 1) * U := by ring
    rw [e] at h1
    omega
  set BF := planFit G wa wz c j with hBF
  have hBF_eq : BF = (G.base + planWork G wa wz c j).size + c * S := rfl
  have hcS : c ≤ c * S := Nat.le_mul_of_pos_right c hS1
  have hCO_c : CO ≤ c := by
    have h1 : CO ≤ CO * (CAg + 1) := Nat.le_mul_of_pos_right CO (by omega)
    have e : 3000000000 * CO * (CAg + 1) = 3000000000 * (CO * (CAg + 1)) := by ring
    omega
  have hfitF : planFit G wa wz cF jF ≤ BF := by
    unfold planFit
    have hw : planWork G wa wz cF jF ≤ planWork G wa wz c j := by
      unfold planWork; rw [← hK, ← hS]
      calc cF * K ^ 2 * S ^ jF ≤ c * K ^ 2 * S ^ jF := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ ≤ c * K ^ 2 * S ^ j := Nat.mul_le_mul_left _ hSjF
    have hs : (G.base + planWork G wa wz cF jF).size ≤ (G.base + planWork G wa wz c j).size :=
      size_mono (by omega)
    have hcs : cF * S ≤ c * S := Nat.mul_le_mul_right S (by omega)
    rw [hBF_eq, ← hS]; omega
  have hpt := phPre_PT hF hL hAg' G wa wz aA aZ aR aT aL aRR aDR aCR BF
    hfitF
    (by rw [hBF_eq]; omega)
    (by
      rw [hBF_eq]
      have h1 : G.prec + G.bB + 1 ≤ 2 * S := by unfold S planSmall; omega
      have h2 : CAg * (G.prec + G.bB + 1) ≤ CAg * (2 * S) := Nat.mul_le_mul_left _ h1
      have h3 : CAg * (2 * S) = (2 * CAg) * S := by ring
      have h4 : (2 * CAg) * S ≤ c * S := Nat.mul_le_mul_right S (by omega)
      omega)
    (by rw [hBF_eq]; omega)
    (by rw [hBF_eq]; have := size_mono (le_trans hBIGp hBIGa); omega)
    (fun hF' aF' h1 a1 h2 a2 h3 a3 h4 a4 =>
      aaBody_PT hA hO G wa wz aA aZ aR aT aL aRR aDR aCR BF
        (by
          rw [hBF_eq]
          have h1 := size_mono (show 2 * pwN G + 2 ≤ G.base + planWork G wa wz c j by omega)
          omega)
        (by
          rw [hBF_eq]
          have h1 := size_mono hBF_pw2
          omega)
        (by rw [hBF_eq]; have := size_mono hBIGa; omega)
        (by rw [hBF_eq]; omega)
        hF' aF' h1 a1 h2 a2 h3 a3 h4 a4)
  refine TW5.weaken hpt (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
  -- Final work bound
  rw [hwork_eq]
  have w1 : planWork G wa wz cF jF ≤ cF * U := by
    unfold planWork; rw [← hK, ← hS, hU]
    have e : cF * K ^ 2 * S ^ jF = cF * (K ^ 2 * S ^ jF) := by ring
    rw [e]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSjF)
  have w2 : 7 * (encGtL G.floorsG).length ≤ 7 * cF * U := by
    have e : 7 * cF * U = 7 * (cF * U) := by ring
    omega
  have w3 : CL * 14 * (pwN G + 1) ^ 2 ≤ 3300000 * CL * U :=
    le_trans hCL_nc (Nat.mul_le_mul_left _ (hSU 4 (by omega)))
  have w4 : 7 * (encGtL (ncodeN G)).length ≤ 70000000 * CL * U := by
    rw [encGtL_length]
    have h1 : (ncodeN G).length ≤ 3300000 * CL * U := le_trans hnc_S4 (Nat.mul_le_mul_left _ (hSU 4 (by omega)))
    have e : 21 * (3300000 * CL * U) = 69300000 * CL * U := by ring
    have h2 : 69300000 * CL * U ≤ 70000000 * CL * U := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    omega
  have w5 : CAg * (G.prec + G.bB + 1) ^ 4 ≤ 16 * CAg * U := by
    have hpb : G.prec + G.bB + 1 ≤ 2 * S := by unfold S planSmall; omega
    calc CAg * (G.prec + G.bB + 1) ^ 4 ≤ CAg * (2 * S) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpb 4)
      _ = 16 * CAg * S ^ 4 := by ring
      _ ≤ 16 * CAg * U := Nat.mul_le_mul_left _ (hSU 4 (by omega))
  have w6 : 7 * (angN G).length ≤ 112 * CAg * U := by
    have h1 : (angN G).length ≤ 16 * CAg * U := le_trans hang (Nat.mul_le_mul_left _ (hSU 4 (by omega)))
    have e : 7 * (16 * CAg * U) = 112 * CAg * U := by ring
    omega
  have w7 : CL * (2 + (angN G).length + 1) * (pwN G + 1) ^ 2 ≤ 4700000 * CL * (CAg + 1) * U :=
    le_trans hCL_pc (Nat.mul_le_mul_left _ (hSU 8 (by omega)))
  have w8 : 7 * (encGtL (pcodeN G)).length ≤ 100000000 * CL * (CAg + 1) * U := by
    rw [encGtL_length]
    have e : 21 * (4700000 * CL * (CAg + 1) * U) = 98700000 * CL * (CAg + 1) * U := by ring
    have h2 : 98700000 * CL * (CAg + 1) * U ≤ 100000000 * CL * (CAg + 1) * U :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
    omega
  have w9 : CA * (2 * pwN G + 3) ≤ 963 * CA * U := by
    have h1 : 2 * pwN G + 3 ≤ 963 * U := by omega
    calc CA * (2 * pwN G + 3) ≤ CA * (963 * U) := Nat.mul_le_mul_left _ h1
      _ = 963 * CA * U := by ring
  have w10 : CO * (2 + (angN G).length + 1 + 1) * (pwN G + 1) ^ 3 ≤ 2240000000 * CO * (CAg + 1) * U :=
    le_trans hCO_S10 (Nat.mul_le_mul_left _ (hSU 10 (by omega)))
  have w11 : G.D * (10 + pwN G * 14) ≤ 6730 * U := by
    have h1 : 10 + pwN G * 14 ≤ 6730 * S ^ 2 := by
      have : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S hS1; omega
    calc G.D * (10 + pwN G * 14) ≤ (K * S) * (6730 * S ^ 2) := Nat.mul_le_mul hD h1
      _ = 6730 * (K * S ^ 3) := by ring
      _ ≤ 6730 * U := Nat.mul_le_mul_left _ (hKSU 3 (by omega))
  have htot : (300 + 8 * cF + 128 * CAg + 73300000 * CL + 104700000 * CL * (CAg + 1) +
      2240000000 * CO * (CAg + 1) + 963 * CA + 10080 + 6730) * U ≤ c * U :=
    Nat.mul_le_mul_right U (by rw [hc]; simp only [mul_assoc]; omega)
  have etot : (300 + 8 * cF + 128 * CAg + 73300000 * CL + 104700000 * CL * (CAg + 1) +
      2240000000 * CO * (CAg + 1) + 963 * CA + 10080 + 6730) * U =
      300 * U + (cF * U + 7 * cF * U) + (16 * CAg * U + 112 * CAg * U) +
      (3300000 * CL * U + 70000000 * CL * U) +
      (4700000 * CL * (CAg + 1) * U + 100000000 * CL * (CAg + 1) * U) +
      2240000000 * CO * (CAg + 1) * U + 963 * CA * U + 10080 * U + 6730 * U := by ring
  rw [etot] at htot
  omega

end W5at

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
