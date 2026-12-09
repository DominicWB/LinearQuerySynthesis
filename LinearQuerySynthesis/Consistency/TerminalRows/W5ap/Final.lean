import LinearQuerySynthesis.Consistency.TerminalRows.W5ap.Bounds
set_option autoImplicit false

/-! Supporting definitions and lemmas (`cube6`, `p2_at`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PreTwin

open IBC IBC.LP IBC.LP.TW5 GuardTwin TermTwin.FR TwinRC

theorem cube6 {x N C k : ℕ} (hN : 1 ≤ N) (hx : x ≤ k * N) : C * x ^ 3 ≤ k * k * k * (C * N ^ 5) := by
  have h1 : x ^ 3 ≤ (k * N) ^ 3 := Nat.pow_le_pow_left hx 3
  have h2 : N ^ 3 ≤ N ^ 5 := Nat.pow_le_pow_right hN (by norm_num)
  calc C * x ^ 3 ≤ C * (k * N) ^ 3 := Nat.mul_le_mul_left _ h1
    _ = k * k * k * (C * N ^ 3) := by ring
    _ ≤ k * k * k * (C * N ^ 5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)

section Main

variable {TCG TCF TFG TFP : LProg} {Ccg Ccf Cfg Cfp : ℕ}

theorem p2_at (hCG : CGSpec TCG Ccg) (hCF : CFSpec TCF Ccf) (hFG : FGSpec TFG Cfg) (hFP : FPSpec TFP Cfp)
    (C : OracleRecords.Config) (es : ℕ → ℕ) (hQ : C.Q = 2 ^ C.prec) :
    PT (p2 TermTwin.matT (Subs.uni TCG TCF TFG TFP tagP)) (I1 C es).to2.L2 (fun _ => True) (I1 C es).to2.out2
      ((I1 C es).to2.W2 Ccg Ccf Cfg Cfp) (cF Ccg Ccf Cfg Cfp * (TermTwin.termSize C es + 1)) := by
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
  have hIcolD : I.colD = C.d₀ * 2 * 2 * (2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q) := rfl
  have hWN : I.W ≤ N := by omega
  have hdN : I.d ≤ N := by omega
  have heN : I.e ≤ N := by omega
  -- the polynomial atoms
  have hdd : I.d * I.d ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul hdN hdN
  have h1N2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN1
  have h25 : N ^ 2 ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by norm_num)
  have hdde : I.d * I.d * (I.e + 4) ≤ 5 * N ^ 3 := by
    calc I.d * I.d * (I.e + 4) ≤ N ^ 2 * (5 * N) := Nat.mul_le_mul hdd (by omega)
      _ = 5 * N ^ 3 := by ring
  have hb0 : I.b0 ≤ 14 * N ^ 5 := by
    show I.W + I.W + 2 + (I.d * I.d * (I.e + 4) + I.d * I.d * (I.e + 4)) ≤ _; omega
  have hcap : RecordRoot.cap I.d I.W I.e = I.b0 := (b0_eq C es).symm
  have hcg2 : ∀ Cx : ℕ, Cx * (I.d * I.d + 1) * (I.e + 4 + I.e + 6) ^ 3 ≤ 4394 * (Cx * N ^ 5) := fun Cx => by
    calc Cx * (I.d * I.d + 1) * (I.e + 4 + I.e + 6) ^ 3 ≤ Cx * (2 * N ^ 2) * (13 * N) ^ 3 := by
          gcongr <;> omega
      _ = 4394 * (Cx * N ^ 5) := by ring
  have hcg3 : Ccg * (I.d * I.d + 1) * (I.e + 4 + I.e + (I.e + 4) + 6) ^ 3 ≤ 9826 * (Ccg * N ^ 5) := by
    calc Ccg * (I.d * I.d + 1) * (I.e + 4 + I.e + (I.e + 4) + 6) ^ 3 ≤ Ccg * (2 * N ^ 2) * (17 * N) ^ 3 := by
          gcongr <;> omega
      _ = 9826 * (Ccg * N ^ 5) := by ring
  have hmatL : ∀ i j k, (I.P i j k).length = I.e + 4 := fun i j k => TermTwin.matrix_length _ _ _ i j k
  have hg0 : I.g0.length ≤ Ccg * (I.d * I.d + 1) * (I.e + 4 + I.e + (I.e + 4) + 6) ^ 3 :=
    lenCG hCG I.b0 I.d (I.e + 4) I.e (I.e + 4) I.P hmatL
  -- the working exponents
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
  have hreg : (regL I.W).length = I.W := by simp [regL]
  have hgJ : I.gJ.length ≤ Cfg * (I.bJ + I.W + 1) ^ 3 := by
    have := lenFG hFG I.b3 I.W I.colD I.dL (regL I.W); rw [hreg] at this; exact this
  have hgT : I.gT.length ≤ Cfg * (I.bT + I.W + 1) ^ 3 := by
    have := lenFG hFG I.b4 I.W 1 I.Q (regL I.W); rw [hreg] at this; exact this
  have hgN : I.gN.length ≤ Cfg * (I.bN + I.W + 1) ^ 3 := by
    have := lenFG hFG I.b5 I.W I.labD I.p1 (regL I.W); rw [hreg] at this; exact this
  have hfgJ := cube6 (C := Cfg) hN1 (show I.bJ + I.W + 1 ≤ 6 * N by omega)
  have hfgT := cube6 (C := Cfg) hN1 (show I.bT + I.W + 1 ≤ 6 * N by omega)
  have hfgN := cube6 (C := Cfg) hN1 (show I.bN + I.W + 1 ≤ 6 * N by omega)
  have hfpJ := cube6 (C := Cfp) hN1 (show I.bJ + I.W + 1 ≤ 6 * N by omega)
  have hfpT := cube6 (C := Cfp) hN1 (show I.bT + I.W + 1 ≤ 6 * N by omega)
  have hfpN := cube6 (C := Cfp) hN1 (show I.bN + I.W + 1 ≤ 6 * N by omega)
  -- the first wires
  have e1 : I.b1 = I.b0 + I.g0.length := rfl
  have e2 : I.b2 = I.b1 + (I.W + I.W) + 1 := rfl
  have e3 : I.b3 = I.b2 + (I.W + I.W) + 1 := rfl
  have e4 : I.b4 = I.b3 + I.gJ.length := rfl
  have e5 : I.b5 = I.b4 + I.gT.length := rfl
  have e6 : I.b6 = I.b5 + I.gN.length := rfl
  -- the constant
  set K := Kb Ccg Ccf Cfg Cfp with hK
  have hK5 : K * N ^ 5 = 10 ^ 9 * (Ccg * N ^ 5) + 10 ^ 9 * (Ccf * N ^ 5) + 10 ^ 9 * (Cfg * N ^ 5) +
      10 ^ 9 * (Cfp * N ^ 5) + 10 ^ 9 * N ^ 5 := by rw [hK, Kb]; ring
  have hK1 : K * N = 10 ^ 9 * (Ccg * N) + 10 ^ 9 * (Ccf * N) + 10 ^ 9 * (Cfg * N) +
      10 ^ 9 * (Cfp * N) + 10 ^ 9 * N := by rw [hK, Kb]; ring
  have hc : cF Ccg Ccf Cfg Cfp = 3 * K + 10 := rfl
  have hlin : ∀ Cx x k : ℕ, x ≤ k * N → Cx * x ≤ k * (Cx * N) := fun Cx x k hx => by
    calc Cx * x ≤ Cx * (k * N) := Nat.mul_le_mul_left _ hx
      _ = k * (Cx * N) := by ring
  have hlg := hlin Ccg (I.e + 2) 3 (by omega)
  have hlf := hlin Ccf (I.e + 2) 3 (by omega)
  have hlJ := hlin Cfg (I.bJ + 1) 5 (by omega)
  have hlT := hlin Cfg (I.bT + 1) 5 (by omega)
  have hlN := hlin Cfg (I.bN + 1) 5 (by omega)
  have hpJ := hlin Cfp (I.bJ + 1) 5 (by omega)
  have hpT := hlin Cfp (I.bT + 1) 5 (by omega)
  have hpN := hlin Cfp (I.bN + 1) 5 (by omega)
  have hcgB := hcg2 Ccg
  have hcfB := hcg2 Ccf
  have hBF : 10 * N ≤ (3 * K + 10) * N := Nat.mul_le_mul_right _ (by omega)
  rw [hc]
  refine p2_pt TCG TCF TFG TFP Ccg Ccf Cfg Cfp hCG hCF hFG hFP I ((3 * K + 10) * N) (by omega)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hcap]; exact fitB hN1 (by omega) (by omega)
  · have := fitB (Kb := K) (X := I.W + 2 + I.W) (Y := 0) hN1 (by omega) (by omega); omega
  · exact fitB hN1 (by omega) (by omega)
  · exact fitB hN1 (by omega) (by omega)
  · exact fitB hN1 (by omega) (by omega)
  · exact fitB hN1 (by omega) (by omega)
  · exact fitB hN1 (by omega) (by omega)
  · exact fitB hN1 (by omega) (by omega)
  · exact fitB hN1 (by omega) (by omega)
  · exact fitB hN1 (by omega) (by omega)
  · exact fitB hN1 (by omega) (by omega)
  · exact fitB hN1 (by omega) (by omega)
  · exact valB hN1 (by omega)

end Main

end PreTwin

end RandomSubcubic

end LinearQuerySynthesis
