import LinearQuerySynthesis.Consistency.TerminalRows.W5ap.Final
set_option autoImplicit false

/-! Supporting definitions and lemmas (`pow_le_E`, `W2_bound`, `work_le`, `pre_twin_of`, `pre_twin_W5ap`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PreTwin

open IBC IBC.LP IBC.LP.TW5 GuardTwin TermTwin.FR TwinRC

section Main

variable {TCG TCF TFG TFP : LProg} {Ccg Ccf Cfg Cfp : ℕ}

theorem pow_le_E {x y E : ℕ} (hx : x < 2 ^ y) (hy : y ≤ E) : x < 2 ^ E :=
  lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hy)

theorem W2_bound (I : In2) (N Ccg Ccf Cfg Cfp : ℕ) (h1 : I.d * I.d * (I.e + 4) ≤ 5 * N ^ 3)
    (h2 : Ccg * (I.d * I.d + 1) * (I.e + 4 + I.e + (I.e + 4) + 6) ^ 3 ≤ 9826 * (Ccg * N ^ 5))
    (h3 : Ccf * (I.d * I.d + 1) * (I.e + 4 + I.e + 6) ^ 3 ≤ 4394 * (Ccf * N ^ 5))
    (h4 : Cfg * (I.bJ + I.W + 1) ^ 3 ≤ 6 * 6 * 6 * (Cfg * N ^ 5))
    (h5 : Cfg * (I.bT + I.W + 1) ^ 3 ≤ 6 * 6 * 6 * (Cfg * N ^ 5))
    (h6 : Cfg * (I.bN + I.W + 1) ^ 3 ≤ 6 * 6 * 6 * (Cfg * N ^ 5))
    (h7 : Cfp * (I.bJ + I.W + I.cb + 1) ^ 3 ≤ 7 * 7 * 7 * (Cfp * N ^ 5))
    (h8 : Cfp * (I.bT + I.W + I.iw + 1) ^ 3 ≤ 250 * 250 * 250 * (Cfp * N ^ 5))
    (h9 : Cfp * (I.bN + I.W + I.iw + 1) ^ 3 ≤ 250 * 250 * 250 * (Cfp * N ^ 5)) (hW : I.W ≤ N) :
    I.W2 Ccg Ccf Cfg Cfp ≤ 600 + 120 * N ^ 3 + 120 * N + 19652 * (Ccg * N ^ 5) + 4394 * (Ccf * N ^ 5) +
      1296 * (Cfg * N ^ 5) + 31250343 * (Cfp * N ^ 5) := by
  unfold In2.W2
  have e : I.d * I.d * I.e + I.d * I.d * 4 = I.d * I.d * (I.e + 4) := by ring
  rw [e]
  omega

theorem work_le (C : OracleRecords.Config) (es : ℕ → ℕ) (hQ : C.Q = 2 ^ C.prec) :
    (I1 C es).to2.W2 Ccg Ccf Cfg Cfp + 100 + 16 * (I1 C es).dL + 16 * ((I1 C es).d + (I1 C es).pr + 3) + 100 +
      16 * ((I1 C es).d + (I1 C es).pr + (I1 C es).k1 + (I1 C es).k1 + (I1 C es).k2 + 2) + 16 * (I1 C es).dL +
      100 + 8 * C.K₁ + 8 * C.K₂ ≤ cF Ccg Ccf Cfg Cfp * (TermTwin.termSize C es + 1) ^ 5 := by
  have hl := lin C es hQ
  obtain ⟨N, hN⟩ : ∃ N, N = TermTwin.termSize C es + 1 := ⟨_, rfl⟩
  rw [← hN]
  rw [← hN] at hl
  have hN1 : 1 ≤ N := by omega
  have h35 : N ^ 3 ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by norm_num)
  have h15 : N ≤ N ^ 5 := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by norm_num)
  set I := (I1 C es).to2 with hI
  have hIW : I.W = AssembledBit.W C := rfl
  have hId : I.d = C.d₀ := rfl
  have hIe : I.e = es 0 := rfl
  have hIQ : I.Q = C.Q := rfl
  have hIp1 : I.p1 = 2 ^ C.K₁ := rfl
  have hIlab : I.labD = C.Q * (2 ^ C.K₂ * 2 ^ C.K₁) := rfl
  have hIdL : I.dL = C.d₀ + C.L := rfl
  have hWN : I.W ≤ N := by omega
  have hdN : I.d ≤ N := by omega
  have heN : I.e ≤ N := by omega
  have hdd : I.d * I.d ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul hdN hdN
  have h1N2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN1
  have hdde : I.d * I.d * (I.e + 4) ≤ 5 * N ^ 3 := by
    calc I.d * I.d * (I.e + 4) ≤ N ^ 2 * (5 * N) := Nat.mul_le_mul hdd (by omega)
      _ = 5 * N ^ 3 := by ring
  have hdd4 : I.d * I.d * I.e + I.d * I.d * 4 = I.d * I.d * (I.e + 4) := by ring
  have hcg3 : Ccg * (I.d * I.d + 1) * (I.e + 4 + I.e + (I.e + 4) + 6) ^ 3 ≤ 9826 * (Ccg * N ^ 5) := by
    calc Ccg * (I.d * I.d + 1) * (I.e + 4 + I.e + (I.e + 4) + 6) ^ 3 ≤ Ccg * (2 * N ^ 2) * (17 * N) ^ 3 := by
          gcongr <;> omega
      _ = 9826 * (Ccg * N ^ 5) := by ring
  have hcf : Ccf * (I.d * I.d + 1) * (I.e + 4 + I.e + 6) ^ 3 ≤ 4394 * (Ccf * N ^ 5) := by
    calc Ccf * (I.d * I.d + 1) * (I.e + 4 + I.e + 6) ^ 3 ≤ Ccf * (2 * N ^ 2) * (13 * N) ^ 3 := by
          gcongr <;> omega
      _ = 4394 * (Ccf * N ^ 5) := by ring
  have hcs : I.colD.size ≤ C.d₀ + C.prec + C.K₁ + C.K₁ + C.K₂ + 2 := Nat.size_le.2 (colD_lt C hQ)
  have hds : I.dL.size ≤ I.dL := Nat.size_le.2 Nat.lt_two_pow_self
  have hbJ : I.bJ ≤ 4 * N := by
    have := bits_le I.W I.colD I.dL; show FieldRead.bits I.W I.colD I.dL ≤ _; omega
  have hbT : I.bT ≤ 2 * N := by
    have := bits_le I.W 1 I.Q
    have hq : I.Q.size = C.prec + 1 := by rw [hIQ, hQ, Nat.size_pow]
    rw [Nat.size_one, hq] at this; show FieldRead.bits I.W 1 I.Q ≤ _; omega
  have hbN : I.bN ≤ 3 * N := by
    have := bits_le I.W I.labD I.p1
    have hls : I.labD.size = C.prec + C.K₂ + C.K₁ + 1 := by
      rw [hIlab, hQ, ← pow_add, ← pow_add, Nat.size_pow]; omega
    have hps : I.p1.size = C.K₁ + 1 := by rw [hIp1, Nat.size_pow]
    rw [hls, hps] at this; show FieldRead.bits I.W I.labD I.p1 ≤ _; omega
  have hcb : I.cb ≤ N := by
    have := sizeOut_le ((I1 C es).dL - 1) (I1 C es).dL
    have h0 : (I1 C es).dL = C.d₀ + C.L := rfl
    show (sizeOut ((I1 C es).dL - 1) (I1 C es).dL).length ≤ N; omega
  have hcl : (I1 C es).cl ≤ C.d₀ + C.prec + 3 := sizeOut_le _ _
  have hiw : I.iw ≤ 242 * N := by
    show (C.K₁ + C.K₂ + C.Bbits + (I1 C es).cl + 1 + 2) * 40 + 2 ≤ _; omega
  have hfg1 := cube6 (C := Cfg) hN1 (show I.bJ + I.W + 1 ≤ 6 * N by omega)
  have hfg2 := cube6 (C := Cfg) hN1 (show I.bT + I.W + 1 ≤ 6 * N by omega)
  have hfg3 := cube6 (C := Cfg) hN1 (show I.bN + I.W + 1 ≤ 6 * N by omega)
  have hfp1 := cube6 (C := Cfp) hN1 (show I.bJ + I.W + I.cb + 1 ≤ 7 * N by omega)
  have hfp2 := cube6 (C := Cfp) hN1 (show I.bT + I.W + I.iw + 1 ≤ 250 * N by omega)
  have hfp3 := cube6 (C := Cfp) hN1 (show I.bN + I.W + I.iw + 1 ≤ 250 * N by omega)
  have hexp : cF Ccg Ccf Cfg Cfp * N ^ 5 = 3 * 10 ^ 9 * (Ccg * N ^ 5) + 3 * 10 ^ 9 * (Ccf * N ^ 5) +
      3 * 10 ^ 9 * (Cfg * N ^ 5) + 3 * 10 ^ 9 * (Cfp * N ^ 5) + (3 * 10 ^ 9 + 10) * N ^ 5 := by
    unfold cF Kb; ring
  have hW2 := W2_bound I N Ccg Ccf Cfg Cfp hdde hcg3 hcf hfg1 hfg2 hfg3 hfp1 hfp2 hfp3 hWN
  have hI1 : (I1 C es).dL = C.d₀ + C.L := rfl
  have hI2 : (I1 C es).d = C.d₀ := rfl
  have hI3 : (I1 C es).pr = C.prec := rfl
  have hI4 : (I1 C es).k1 = C.K₁ := rfl
  have hI5 : (I1 C es).k2 = C.K₂ := rfl
  rw [hexp]
  clear hcg3 hcf hfg1 hfg2 hfg3 hfp1 hfp2 hfp3 hbJ hbT hbN hcs hds hcb hcl hiw hdd hdde hdd4
  omega

theorem pre_twin_of (hCG : CGSpec TCG Ccg) (hCF : CFSpec TCF Ccf) (hFG : FGSpec TFG Cfg) (hFP : FPSpec TFP Cfp)
    (C : OracleRecords.Config) (es : ℕ → ℕ) (hQ : C.Q = 2 ^ C.prec) :
    IsTwin (p1a TermTwin.matT (Subs.uni TCG TCF TFG TFP tagP)) 9 (fun xs _ => xs = TermTwin.termArgs C es)
      (fun _ _ => TermTwin.preRec C es ++ encGtL (RecordTerminalLeaf.pre C es))
      (fun _ => cF Ccg Ccf Cfg Cfp * (TermTwin.termSize C es + 1) ^ 5)
      (fun _ => cF Ccg Ccf Cfg Cfp * (TermTwin.termSize C es + 1)) := by
  have hl := lin C es hQ
  have h2 := p2_at hCG hCF hFG hFP C es hQ
  obtain ⟨N, hN⟩ : ∃ N, N = TermTwin.termSize C es + 1 := ⟨_, rfl⟩
  rw [← hN] at hl h2
  rw [← hN]
  have hN1 : 1 ≤ N := by omega
  set K := Kb Ccg Ccf Cfg Cfp with hK
  have hc : cF Ccg Ccf Cfg Cfp = 3 * K + 10 := rfl
  rw [hc] at h2 ⊢
  have hK9 : 10 ^ 9 ≤ K := by rw [hK, Kb]; nlinarith
  have hKN : K ≤ K * N := Nat.le_mul_of_pos_right _ hN1
  have hBF : 10 * N ≤ (3 * K + 10) * N := Nat.mul_le_mul_right _ (by omega)
  have e3 : (3 * K + 10) * N = 3 * (K * N) + 10 * N := by ring
  set BF := (3 * K + 10) * N with hBFdef
  set E := BF - 2 with hE
  have hE2 : E + 2 = BF := by omega
  have h15 : N ≤ N ^ 5 := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by norm_num)
  have hK5 : 10 ^ 9 * N ^ 5 ≤ K * N ^ 5 := Nat.mul_le_mul_right _ hK9
  -- polynomial numbers are below `2^E`
  have hpolyE : ∀ x : ℕ, x ≤ 10 ^ 9 * N ^ 5 → x < 2 ^ E := fun x hx =>
    pow_le_E (lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by norm_num)
      (size_le_poly hN1 (le_trans hx hK5)))) (by omega)
  have hpolyB : ∀ x : ℕ, x ≤ 10 ^ 9 * N ^ 5 → x < 2 ^ BF := fun x hx => by
    rw [← hE2]; exact pow_le_E (hpolyE x hx) (by omega)
  -- phase 1c
  have hdQ : (C.d₀ + 1) * (C.Q + 1) < 2 ^ E := by
    have h1 : C.d₀ + 1 ≤ 2 ^ C.d₀ := Nat.lt_two_pow_self
    have h2' : C.Q + 1 ≤ 2 ^ (C.prec + 1) := by
      rw [hQ, pow_succ]; have : 1 ≤ 2 ^ C.prec := Nat.one_le_two_pow; omega
    have h3 : (C.d₀ + 1) * (C.Q + 1) ≤ 2 ^ (C.d₀ + (C.prec + 1)) := by
      rw [pow_add]; exact Nat.mul_le_mul h1 h2'
    exact pow_le_E (lt_of_le_of_lt h3 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))) (by omega)
  have h1c := p1c_pt TermTwin.matT (Subs.uni TCG TCF TFG TFP tagP) (I1 C es) BF h2 rfl (by
    show (C.d₀ + 1) * (C.Q + 1) + (C.d₀ + 1) * (C.Q + 1) +
      (C.d₀ + C.L + C.prec + C.K₁ + C.K₂ + C.Bbits + 6) * 41 < 2 ^ BF
    rw [← hE2]; exact sum3_lt hdQ hdQ (hpolyE _ (by omega)))
  -- phase 1b
  have h1b := p1b_pt TermTwin.matT (Subs.uni TCG TCF TFG TFP tagP) (I1 C es) BF h1c hQ rfl rfl
    (colD_lt C hQ) rfl (by
      show AssembledBit.W C + 2 * (C.d₀ + C.L + C.prec + C.K₁ + C.K₂) + 4 < 2 ^ BF
      exact hpolyB _ (by omega))
  -- phase 1a
  have hcolE := pow_le_E (colD_lt C hQ) (show C.d₀ + C.prec + C.K₁ + C.K₁ + C.K₂ + 2 ≤ E by omega)
  have hlabE : C.Q * (2 ^ C.K₂ * 2 ^ C.K₁) < 2 ^ E := by
    rw [hQ, ← pow_add, ← pow_add]
    exact pow_le_E (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)) (by omega)
  have hdd : C.d₀ * C.d₀ * (es 0 + 4) ≤ 5 * N ^ 3 := by
    have hdN : C.d₀ ≤ N := by omega
    calc C.d₀ * C.d₀ * (es 0 + 4) ≤ N * N * (5 * N) := Nat.mul_le_mul (Nat.mul_le_mul hdN hdN) (by omega)
      _ = 5 * N ^ 3 := by ring
  have h35 : N ^ 3 ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by norm_num)
  have h1a := p1a_pt TermTwin.matT (Subs.uni TCG TCF TFG TFP tagP) C.d₀ C.L C.Q C.K₁ C.K₂ C.prec C.Bbits
    (es 0) (AssembledBit.W C) BF h1b C.positive (by rw [hQ]; exact Nat.one_le_two_pow) (by omega) (by omega)
    (by
      have hP := hpolyE (AssembledBit.W C + AssembledBit.W C + 2 +
        (C.d₀ * C.d₀ * (es 0 + 4) + C.d₀ * C.d₀ * (es 0 + 4)) + C.d₀ + C.L + es 0 + 4) (by omega)
      have := sum3_lt hP hcolE hlabE
      rw [hE2] at this; omega)
  rw [out2_eq C es hQ] at h1a
  have hW := work_le (Ccg := Ccg) (Ccf := Ccf) (Cfg := Cfg) (Cfp := Cfp) C es hQ
  rw [← hN, hc] at hW
  exact pt_true (pt_mono h1a hW le_rfl)

end Main

end PreTwin

namespace TermTwin

open IBC IBC.LP TwinRC

/-- **(e1) The prefix**. -/
theorem pre_twin_W5ap : ∃ (T : LProg) (c j : ℕ), ∀ (C : OracleRecords.Config) (es : ℕ → ℕ),
    C.Q = 2 ^ C.prec →
    IsTwin T 9 (fun xs _ => xs = termArgs C es)
      (fun _ _ => preRec C es ++ encGtL (RecordTerminalLeaf.pre C es))
      (fun _ => c * (termSize C es + 1) ^ j) (fun _ => c * (termSize C es + 1)) := by
  obtain ⟨TCG, Ccg, hCG⟩ := PreTwin.cg_ex
  obtain ⟨TCF, Ccf, hCF⟩ := PreTwin.cf_ex
  obtain ⟨TFG, Cfg, hFG⟩ := PreTwin.fg_ex
  obtain ⟨TFP, Cfp, hFP⟩ := PreTwin.fp_ex
  exact ⟨_, PreTwin.cF Ccg Ccf Cfg Cfp, 5, fun C es hQ => PreTwin.pre_twin_of hCG hCF hFG hFP C es hQ⟩

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis

