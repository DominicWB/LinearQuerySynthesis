import LinearQuerySynthesis.Consistency.UniformQGen.TW3.PartsC

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
**`partsNi`**, **`partsRu`**: `partsOf prtNi`, `partsOf prtRu` from `ni_chainG`, `ru_chainG` with TwinNum's
`prmV_twin`, `pw2e_twin`, Iface4's tables and `TW11.inj_twin`, and IfaceC's `lwordPhaseC_twin`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

theorem pow_mul_le {N c a jl j : ℕ} (hN : 1 ≤ N) (ha : a ≤ c * N) (hj : jl ≤ j) (C : ℕ) :
    C * a ^ jl ≤ C * c ^ jl * N ^ j := by
  calc C * a ^ jl ≤ C * (c * N) ^ jl := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
    _ = C * c ^ jl * N ^ jl := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ C * c ^ jl * N ^ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN hj)

theorem cpow_le {N C jx j : ℕ} (hN : 1 ≤ N) (hj : jx ≤ j) : C * N ^ jx ≤ C * N ^ j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN hj)

theorem partsNi : partsOf prtNi := by
  obtain ⟨⟨TDc, CDc, jDc, hDc⟩, ⟨TDr, CDr, jDr, hDr⟩⟩ := TW11.ptNiD_twin
  obtain ⟨⟨TPc, CPc, jPc, hPc⟩, ⟨TPr, CPr, jPr, hPr⟩⟩ := TW11.ptNiP_twin
  obtain ⟨⟨TWc, CWc, jWc, hWc⟩, ⟨TWr, CWr, jWr, hWr⟩⟩ := TW11.ptNiW_twin
  obtain ⟨⟨TSc, CSc, jSc, hSc⟩, ⟨TSr, CSr, jSr, hSr⟩⟩ := TW11.ptScal_twin
  obtain ⟨Tp, Cp, jp, hP⟩ := prmV_twin
  obtain ⟨Tl, Cl, jl, hL⟩ := lwordPhaseC_twin'
  obtain ⟨injc, injr⟩ := TW11.inj_twin
  have key : ∀ (CS jS CD jD CP jP CW jW : ℕ) (TS TD TP TW : LProg) (WT : ℕ → ℕ → Type)
      [∀ n p, Fintype (WT n p)] [∀ n p, DecidableEq (WT n p)]
      (ν : ∀ (n p i : ℕ), XWg (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p)
        (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) → ℕ),
      (∀ (n p i : ℕ), i ≤ Prm.J n → Function.Injective (ν n p i)) →
      (∀ (n p i : ℕ), i ≤ Prm.J n → IsTwin TS 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
        (fun _ _ => ptScal (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p) (ν n p i))
        (fun _ => CS * (n + p + 1) ^ jS) (fun _ => CS * (n + p + 1))) →
      (∀ (n p i : ℕ), i ≤ Prm.J n → IsTwin TD 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
        (fun _ _ => ptNiD (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p) (ν n p i))
        (fun _ => CD * (n + p + 1) ^ jD) (fun _ => CD * (n + p + 1))) →
      (∀ (n p i : ℕ), i ≤ Prm.J n → IsTwin TP 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
        (fun _ _ => ptNiP (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p) (ν n p i))
        (fun _ => CP * (n + p + 1) ^ jP) (fun _ => CP * (n + p + 1))) →
      (∀ (n p i : ℕ), i ≤ Prm.J n → IsTwin TW 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
        (fun _ _ => ptNiW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p) (ν n p i))
        (fun _ => CW * (n + p + 1) ^ jW) (fun _ => CW * (n + p + 1))) →
      PartTwin fun n p i => prtNi (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p)
        (ν n p i) := by
    intro CS jS CD jD CP jP CW jW TS TD TP TW WT _ _ ν hinj hS hD hPd hW
    refine ⟨niP Tp TS TD TP TW Tl,
      8 * Cp + 8 * CS + 8 * CD + 8 * CP + 8 * CW + Cl * 3000000 ^ jl + Cl + 100000000,
      jp + jS + jD + jP + jW + jl + 1, fun n p i => ?_⟩
    set C := 8 * Cp + 8 * CS + 8 * CD + 8 * CP + 8 * CW + Cl * 3000000 ^ jl + Cl + 100000000 with hC
    have hN1 : 1 ≤ n + p + 1 := by omega
    have hq := qQ_le_lin n p
    have hr := TW20.rCh_le_lin n p
    have hB : ∀ X, X ≤ C → X * (n + p + 1) ≤ C * (n + p + 1) := fun X hX => Nat.mul_le_mul_right _ hX
    have hBig : 100000000 * (n + p + 1) ≤ C * (n + p + 1) := hB _ (by omega)
    have hCl : Cl ≤ C * (n + p + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ hN1)
    obtain ⟨Wt, hWt, hT⟩ := ni_chainG (W := XWg (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
        (WT n p) (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
      (Tp := Tp) (Tsc := TS) (TD := TD) (TP := TP) (TW := TW) (Tl := Tl) (Cl := Cl) (jl := jl)
      n p i (Prm.J n) (Prm.qQ n p) (rCh n p) (prmV n p)
      (ptScal (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p) (ν n p i))
      (rιIn1 (Prm.K₁ n p) (Prm.Kh n p) (Prm.D n p + 3) (WT n p)
        (paG (Function.Embedding.refl (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))))
      (fun p' => poolW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p)
        (paR (Function.Embedding.refl (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
          (.inl (.inl p'))))
      (fun g => poolW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p)
        (paR (Function.Embedding.refl (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
          (.inl (.inr g))))
      (rTgt (Prm.K₁ n p) (Prm.Kh n p) (Prm.D n p + 3) (WT n p)
        (paR (Function.Embedding.refl (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))))
      (ν n p i) rfl rfl (by have := prmV_len n p; omega) rfl (by simp [ptScal])
      (mono_K (np_and (hP n p)) le_rfl (hB _ (by omega)))
      (tab_mono (by omega) (hS n p i) (hS 0 0 0 (Nat.zero_le _)).ws)
      (tab_mono (by omega) (hD n p i) (hD 0 0 0 (Nat.zero_le _)).ws)
      (tab_mono (by omega) (hPd n p i) (hPd 0 0 0 (Nat.zero_le _)).ws)
      (tab_mono (by omega) (hW n p i) (hW 0 0 0 (Nat.zero_le _)).ws)
      (hL _) hCl (by omega) (fun hA => hinj n p i (by omega))
    refine (mono_K hT ?_ le_rfl).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
      (fun _ => le_rfl)
    have ha : 1 * ((Prm.qQ n p + (rCh n p + 2) + 1) + 2) + ((Prm.qQ n p + (rCh n p + 2) + 1) + 2) +
        gNι (Prm.qQ n p) (rCh n p) + (encLEs (nzProg (Prm.qQ n p + (rCh n p + 2) + 1))).length + 1 ≤
        3000000 * (n + p + 1) := by
      rw [← nzAtoms_ev, List.length_map]
      simp only [nzAtoms, List.length_cons, List.length_nil]
      unfold gNι
      omega
    have e1 := cpow_le (C := Cp) hN1 (show jp ≤ jp + jS + jD + jP + jW + jl + 1 by omega)
    have e2 := cpow_le (C := CS) hN1 (show jS ≤ jp + jS + jD + jP + jW + jl + 1 by omega)
    have e3 := cpow_le (C := CD) hN1 (show jD ≤ jp + jS + jD + jP + jW + jl + 1 by omega)
    have e4 := cpow_le (C := CP) hN1 (show jP ≤ jp + jS + jD + jP + jW + jl + 1 by omega)
    have e5 := cpow_le (C := CW) hN1 (show jW ≤ jp + jS + jD + jP + jW + jl + 1 by omega)
    have e6 := pow_mul_le hN1 ha (show jl ≤ jp + jS + jD + jP + jW + jl + 1 by omega) Cl
    have e7 : 1 ≤ (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + 1) := Nat.one_le_pow _ _ hN1
    have e : C * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + 1) =
        8 * (Cp * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + 1)) +
        8 * (CS * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + 1)) +
        8 * (CD * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + 1)) +
        8 * (CP * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + 1)) +
        8 * (CW * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + 1)) +
        Cl * 3000000 ^ jl * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + 1) +
        Cl * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + 1) +
        100000000 * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + 1) := by rw [hC]; ring
    rw [e]
    have : 0 ≤ Cl * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + 1) := Nat.zero_le _
    clear hD hPd hW hS hT
    omega
  exact ⟨key _ _ _ _ _ _ _ _ TSc TDc TPc TWc (fun n p => MixW (Prm.K₁ n p) (Prm.K₁ n p)) νc injc hSc hDc hPc hWc,
    key _ _ _ _ _ _ _ _ TSr TDr TPr TWr (fun n p => Fin (Prm.K₁ n p)) νr injr hSr hDr hPr hWr⟩

theorem partsRu : partsOf prtRu := by
  obtain ⟨⟨TDc, CDc, jDc, hDc⟩, ⟨TDr, CDr, jDr, hDr⟩⟩ := TW11.ptRuD_twin
  obtain ⟨⟨TPc, CPc, jPc, hPc⟩, ⟨TPr, CPr, jPr, hPr⟩⟩ := TW11.ptRuP_twin
  obtain ⟨⟨TWc, CWc, jWc, hWc⟩, ⟨TWr, CWr, jWr, hWr⟩⟩ := TW11.ptRuW_twin
  obtain ⟨⟨TSc, CSc, jSc, hSc⟩, ⟨TSr, CSr, jSr, hSr⟩⟩ := TW11.ptScal_twin
  obtain ⟨Tp, Cp, jp, hP⟩ := prmV_twin
  obtain ⟨Tw, Cw, jw, hW2⟩ := pw2e_twin
  obtain ⟨Tl, Cl, jl, hL⟩ := lwordPhaseC_twin'
  obtain ⟨injc, injr⟩ := TW11.inj_twin
  have key : ∀ (CS jS CD jD CP jP CW jW : ℕ) (TS TD TP TW : LProg) (WT : ℕ → ℕ → Type)
      [∀ n p, Fintype (WT n p)] [∀ n p, DecidableEq (WT n p)]
      (ν : ∀ (n p i : ℕ), XWg (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p)
        (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) → ℕ),
      (∀ (n p i : ℕ), i ≤ Prm.J n → Function.Injective (ν n p i)) →
      (∀ (n p i : ℕ), i ≤ Prm.J n → IsTwin TS 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
        (fun _ _ => ptScal (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p) (ν n p i))
        (fun _ => CS * (n + p + 1) ^ jS) (fun _ => CS * (n + p + 1))) →
      (∀ (n p i : ℕ), i ≤ Prm.J n → IsTwin TD 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
        (fun _ _ => ptRuD (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p) (ν n p i))
        (fun _ => CD * (n + p + 1) ^ jD) (fun _ => CD * (n + p + 1))) →
      (∀ (n p i : ℕ), i ≤ Prm.J n → IsTwin TP 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
        (fun _ _ => ptRuP (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p) (ν n p i))
        (fun _ => CP * (n + p + 1) ^ jP) (fun _ => CP * (n + p + 1))) →
      (∀ (n p i : ℕ), i ≤ Prm.J n → IsTwin TW 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
        (fun _ _ => ptRuW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p) (ν n p i))
        (fun _ => CW * (n + p + 1) ^ jW) (fun _ => CW * (n + p + 1))) →
      PartTwin fun n p i => prtRu (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p)
        (ν n p i) := by
    intro CS jS CD jD CP jP CW jW TS TD TP TW WT _ _ ν hinj hS hD hPd hW
    refine ⟨ruP Tp Tw TS TD TP TW Tl,
      8 * Cp + 8 * CS + 8 * CD + 8 * CP + 8 * CW + Cl * 3000000 ^ jl + Cl + 100000000 + 8 * Cw * 40003 ^ jw +
        40003 * Cw,
      jp + jS + jD + jP + jW + jl + jw + 1, fun n p i => ?_⟩
    set C := 8 * Cp + 8 * CS + 8 * CD + 8 * CP + 8 * CW + Cl * 3000000 ^ jl + Cl + 100000000 + 8 * Cw * 40003 ^ jw +
      40003 * Cw with hC
    have hN1 : 1 ≤ n + p + 1 := by omega
    have hq := qQ_le_lin n p
    have hr := TW20.rCh_le_lin n p
    have hB : ∀ X, X ≤ C → X * (n + p + 1) ≤ C * (n + p + 1) := fun X hX => Nat.mul_le_mul_right _ hX
    have hBig : 100000000 * (n + p + 1) ≤ C * (n + p + 1) := hB _ (by omega)
    have hCl : Cl ≤ C * (n + p + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ hN1)
    have hBw : Cw * (rCh n p + 2 + 1) ≤ C * (n + p + 1) := by
      have h1 : Cw * (rCh n p + 2 + 1) ≤ Cw * (40003 * (n + p + 1)) := Nat.mul_le_mul_left _ (by omega)
      have h2 : Cw * (40003 * (n + p + 1)) = (40003 * Cw) * (n + p + 1) := by ring
      have h3 := hB (40003 * Cw) (by omega)
      omega
    have hcB : 2 ^ (rCh n p + 2) + 1 < 2 ^ (C * (n + p + 1)) := by
      have h1 : 2 ^ (rCh n p + 3) ≤ 2 ^ (C * (n + p + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (rCh n p + 3) = 2 * 2 ^ (rCh n p + 2) := by rw [pow_succ]; ring
      have h3 : 2 ≤ 2 ^ (rCh n p + 2) := by
        calc (2 : ℕ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (rCh n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨Wt, hWt, hT⟩ := ru_chainG (W := XWg (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
        (WT n p) (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
      (Tp := Tp) (Tw := Tw) (Tsc := TS) (TD := TD) (TP := TP) (TW := TW) (Tl := Tl) (Cl := Cl) (jl := jl)
      n p i (Prm.J n) (rCh n p) (prmV n p) (encL ((List.range (rCh n p + 2 + 1)).map (2 ^ ·)))
      (ptScal (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p) (ν n p i))
      (rυIn1 (Prm.K₁ n p) (Prm.Kh n p) (Prm.D n p + 3) (WT n p)
        (paG (Function.Embedding.refl (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))))
      (fun p' => poolW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p)
        (paR (Function.Embedding.refl (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
          (.inr (.inl (.inl p')))))
      (fun g => poolW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WT n p)
        (paR (Function.Embedding.refl (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
          (.inr (.inl (.inr g)))))
      (rTgt (Prm.K₁ n p) (Prm.Kh n p) (Prm.D n p + 3) (WT n p)
        (paR (Function.Embedding.refl (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))))
      (ν n p i) rfl (by have := prmV_len n p; omega) (pw2_getD le_rfl) (by simp [encL]) rfl (by simp [ptScal])
      (mono_K (np_and (hP n p)) le_rfl (hB _ (by omega)))
      (mono_K (np_and (hW2 (rCh n p + 2))) le_rfl hBw)
      (tab_mono (by omega) (hS n p i) (hS 0 0 0 (Nat.zero_le _)).ws)
      (tab_mono (by omega) (hD n p i) (hD 0 0 0 (Nat.zero_le _)).ws)
      (tab_mono (by omega) (hPd n p i) (hPd 0 0 0 (Nat.zero_le _)).ws)
      (tab_mono (by omega) (hW n p i) (hW 0 0 0 (Nat.zero_le _)).ws)
      (hL _) hCl (by omega) hcB (fun hA => hinj n p i (by omega))
    refine (mono_K hT ?_ le_rfl).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
      (fun _ => le_rfl)
    have ha : 1 * (((rCh n p + 2) + 1) + 2) + (((rCh n p + 2) + 1) + 2) + gNυ (rCh n p) +
        (encLEs (eqProg ((rCh n p + 2) + 1) (2 ^ (rCh n p + 2)))).length + 1 ≤ 3000000 * (n + p + 1) := by
      rw [← eqAtoms_ev, List.length_map]
      simp only [eqAtoms, List.length_cons, List.length_nil]
      unfold gNυ
      omega
    have hw2 : rCh n p + 2 + 1 ≤ 40003 * (n + p + 1) := by omega
    have e1 := cpow_le (C := Cp) hN1 (show jp ≤ jp + jS + jD + jP + jW + jl + jw + 1 by omega)
    have e2 := cpow_le (C := CS) hN1 (show jS ≤ jp + jS + jD + jP + jW + jl + jw + 1 by omega)
    have e3 := cpow_le (C := CD) hN1 (show jD ≤ jp + jS + jD + jP + jW + jl + jw + 1 by omega)
    have e4 := cpow_le (C := CP) hN1 (show jP ≤ jp + jS + jD + jP + jW + jl + jw + 1 by omega)
    have e5 := cpow_le (C := CW) hN1 (show jW ≤ jp + jS + jD + jP + jW + jl + jw + 1 by omega)
    have e6 := pow_mul_le hN1 ha (show jl ≤ jp + jS + jD + jP + jW + jl + jw + 1 by omega) Cl
    have e8 := pow_mul_le hN1 hw2 (show jw ≤ jp + jS + jD + jP + jW + jl + jw + 1 by omega) Cw
    have e7 : 1 ≤ (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + jw + 1) := Nat.one_le_pow _ _ hN1
    have e : C * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + jw + 1) =
        8 * (Cp * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + jw + 1)) +
        8 * (CS * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + jw + 1)) +
        8 * (CD * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + jw + 1)) +
        8 * (CP * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + jw + 1)) +
        8 * (CW * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + jw + 1)) +
        Cl * 3000000 ^ jl * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + jw + 1) +
        Cl * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + jw + 1) +
        100000000 * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + jw + 1) +
        8 * (Cw * 40003 ^ jw * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + jw + 1)) +
        40003 * Cw * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + jw + 1) := by rw [hC]; ring
    rw [e]
    have : 0 ≤ Cl * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + jw + 1) := Nat.zero_le _
    have : 0 ≤ 40003 * Cw * (n + p + 1) ^ (jp + jS + jD + jP + jW + jl + jw + 1) := Nat.zero_le _
    clear hD hPd hW hS hT hW2
    omega
  exact ⟨key _ _ _ _ _ _ _ _ TSc TDc TPc TWc (fun n p => MixW (Prm.K₁ n p) (Prm.K₁ n p)) νc injc hSc hDc hPc hWc,
    key _ _ _ _ _ _ _ _ TSr TDr TPr TWr (fun n p => Fin (Prm.K₁ n p)) νr injr hSr hDr hPr hWr⟩


end GenA2

end RS

end Refined

end LinearQuerySynthesis
