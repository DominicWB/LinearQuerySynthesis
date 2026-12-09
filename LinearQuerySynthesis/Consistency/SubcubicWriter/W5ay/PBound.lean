import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PShape

set_option autoImplicit false

/-! # Bounds of the front numbers for `ports_twin_stmt` and `chosen_twin_pf` -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PortW

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain IBC.LP.HorE

/-! ## The bit bound -/

/--  The bit bound of the interface statements. -/
noncomputable def bB {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (C : ℕ) : ℕ :=
  (frontNum H + C * frontWork H).size + frontLit H + C

section B

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

theorem bB_ge (C : ℕ) : C ≤ bB H C := by unfold bB; omega

/-- A number at most `frontNum + M` with `M ≤ C · frontWork` fits. -/
theorem nb {P : Mem → Prop} {C M x : ℕ} (hM : M ≤ C * frontWork H) (hx : ∀ m, P m → x ≤ frontNum H + M) :
    ∀ Z m, P m → bB H C ≤ Z → MemB Z m → ((x : ℕ) : ℤ).natAbs < 2 ^ Z := by
  intro Z m hp hZ hM'
  exact natB (N := frontNum H + C * frontWork H) (B := bB H C) (by have := hx m hp; omega)
    (by unfold bB; omega) Z m hp hZ hM'

/-- A bit width `x.size + c'` with `x ≤ 2^k (frontNum + M)` is covered. -/
theorem szB {C M k c' x : ℕ} (hx : x ≤ 2 ^ k * (frontNum H + M)) (hM : M ≤ C * frontWork H)
    (hk : k + c' ≤ C) : x.size + c' ≤ bB H C := by
  have h1 := size_le_of_le_pow hx
  have h2 : (frontNum H + M).size ≤ (frontNum H + C * frontWork H).size := Nat.size_le_size (by omega)
  unfold bB; omega

/-- The same with the literal width `frontLit`. -/
theorem szBL {C M k c' x : ℕ} (hx : x ≤ 2 ^ k * (frontNum H + M)) (hM : M ≤ C * frontWork H)
    (hk : k + c' ≤ C) : x.size + frontLit H + c' ≤ bB H C := by
  have h1 := size_le_of_le_pow hx
  have h2 : (frontNum H + M).size ≤ (frontNum H + C * frontWork H).size := Nat.size_le_size (by omega)
  unfold bB; omega

end B

/-! ## Public numbers -/

section Pub

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

theorem pubs : H.d ≤ frontNum H ∧ dim H.C i ≤ frontNum H ∧ H.W ≤ frontNum H ∧ AssembledBit.D H.C ≤ frontNum H ∧
    H.e ≤ frontNum H ∧ exponent C₀ n p i ≤ frontNum H ∧ H.base ≤ frontNum H ∧ card H.C i ≤ frontNum H ∧
    WiredPhaseAddressIndex.divisor H.C i ≤ frontNum H ∧ H.C.prime ≤ frontNum H ∧
    H.C.tolerance i + 1 ≤ frontNum H ∧ H.F.layout.w ≤ frontNum H ∧ H.F.layout.outW ≤ frontNum H ∧
    H.V ≤ frontNum H ∧ H.C.K₁ + H.C.K₂ ≤ frontNum H ∧
    Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) ≤ frontNum H := by
  have h := HorW.pub_le H
  have g1 := h 1
  have g2 := h 2
  have g4 := h 4
  have g5 := h 5
  have g6 := h 6
  have g7 := h 7
  have g8 := h 8
  have g9 := h 9
  have g10 := h 10
  have g14 := h 14
  have g15 := h 15
  have g19 := h 19
  have g20 := h 20
  have g22 := h 22
  have g25 := h 25
  have g33 := h 33
  simp only [frontPub, List.getD_cons_succ, List.getD_cons_zero] at g1 g2 g4 g5 g6 g7 g8 g9 g10 g14 g15 g19 g20 g22 g25 g33
  exact ⟨g1, g2, g4, g5, g6, g7, g8, g9, g10, g14, g15, g19, g20, g22, g25, g33⟩

/-- The base of the level is the state width `2 + 2W + 2d²(e+4)`. -/
theorem base_eq : H.base = 2 + 2 * H.W + 2 * H.d * H.d * (H.e + 4) := length_formula _ _ _

theorem regW_len : H.regW.length = H.W := by rw [regW_eq_pf]; simp

end Pub

/-! ## Measures -/

section Measures

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

theorem fW1 : 1 ≤ frontWork H := HorW.one_le_work H

theorem wid_le_work {a : ℕ} (ha : a ≤ frontWid H) : a ≤ frontWork H :=
  ha.trans ((HorW.wid_le_X H).trans (HorW.X_le_work H))

theorem pow_le_work {a k : ℕ} (ha : a ≤ frontWid H) (hk : k ≤ 4) : (a + 1) ^ k ≤ frontWork H := by
  have h1 : (a + 1) ^ k ≤ (frontWid H + 1) ^ 4 :=
    (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) hk)
  have h2 : 1 ≤ frontDim H ^ 2 := Nat.one_le_pow _ _ (by unfold frontDim; omega)
  have h3 : (frontWid H + 1) ^ 4 ≤ HorW.frontX H := by
    have := Nat.mul_le_mul h2 (le_refl ((frontWid H + 1) ^ 4))
    unfold HorW.frontX; omega
  exact h1.trans (h3.trans (HorW.X_le_work H))

theorem dda_le_work {d a : ℕ} (hd : d ≤ frontDim H) (ha : a ≤ frontWid H) :
    (d * d + 1) * (a + 1) ^ 3 ≤ 2 * frontWork H := by
  have h0 : 1 ≤ frontDim H := by unfold frontDim; omega
  have h1 : d * d + 1 ≤ 2 * frontDim H ^ 2 := by nlinarith
  have h2 : (a + 1) ^ 3 ≤ (frontWid H + 1) ^ 4 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h3 : frontDim H ^ 2 * (frontWid H + 1) ^ 4 ≤ HorW.frontX H := by unfold HorW.frontX; omega
  calc (d * d + 1) * (a + 1) ^ 3 ≤ (2 * frontDim H ^ 2) * (frontWid H + 1) ^ 4 := Nat.mul_le_mul h1 h2
    _ = 2 * (frontDim H ^ 2 * (frontWid H + 1) ^ 4) := by ring
    _ ≤ 2 * frontWork H := Nat.mul_le_mul_left _ (h3.trans (HorW.X_le_work H))

theorem dd_le_work {d : ℕ} (hd : d ≤ frontDim H) : d * d ≤ frontWork H := by
  have := dda_le_work H hd (a := 0) (by omega)
  have h0 : 1 ≤ frontDim H := by unfold frontDim; omega
  have h4 := HorW.X_le_work H
  have h5 : d * d ≤ HorW.frontX H := by
    have := HorW.ddw_le H (d := d) (w := 1) hd (by unfold frontWid; omega)
    simpa using this
  omega

theorem dda'_le_work {d a : ℕ} (hd : d ≤ frontDim H) (ha : a ≤ frontWid H) : d * d * a ≤ frontWork H :=
  (HorW.ddw_le H hd ha).trans (HorW.X_le_work H)

theorem d_le_dim : H.d ≤ frontDim H := by unfold frontDim; omega

theorem di_le_dim : dim H.C i ≤ frontDim H := (HorW.dimi_le H).trans (d_le_dim H)

theorem cnt_le_work {a : ℕ} (ha : a ≤ frontCnt H) : a ≤ frontWork H := by
  have h1 := HorW.cntX_le_work H
  have h2 := HorW.frontX_pos H
  have : a ≤ frontCnt H * HorW.frontX H := ha.trans (Nat.le_mul_of_pos_right _ h2)
  omega

/-- All the measures, at once. -/
theorem meas : H.W ≤ frontWork H ∧
    H.regW.length + (H.Q.d + 1) ^ 2 ≤ 2 * frontWork H ∧ (H.Q.d + 1) ^ 3 ≤ frontWork H ∧
    H.C.K * (H.C.L + 1) ≤ 2 * frontWork H ∧ H.C.L + 1 ≤ 2 * frontWork H ∧
    H.d * H.d * 2 * (H.e + 4) + 1 ≤ 11 * frontWork H ∧
    (H.d * H.d + 1) * (H.F.layout.w + 2 + 1) ≤ 8 * frontWork H ∧
    1 + (H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW ≤ 4 * frontWork H ∧
    (dim H.C i * dim H.C i + 1) *
      (H.V + Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) + 6) ^ 3 ≤ 512 * frontWork H ∧
    (H.d * H.d + 1) * (H.e + 4 + H.e + 6) ^ 3 ≤ 2048 * frontWork H ∧
    H.regW.length + (AssembledBit.D H.C + 1) ^ 2 ≤ 2 * frontWork H ∧ (AssembledBit.D H.C + 1) ^ 3 ≤ frontWork H ∧
    dim H.C i * dim H.C i * 2 * (Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) + 4) ≤
      10 * frontWork H ∧
    dim H.C i * dim H.C i * 2 * (exponent C₀ n p i + 4) ≤ 10 * frontWork H ∧
    H.d * H.d * 2 * H.F.layout.outW ≤ 2 * frontWork H ∧ H.d * H.d * 2 ≤ 2 * frontWork H ∧
    dim H.C i * dim H.C i * 2 ≤ 2 * frontWork H := by
  have hd := d_le_dim H
  have hdi := di_le_dim H
  have hW : H.W ≤ frontWid H := by unfold frontWid; omega
  have hQ : H.Q.d ≤ frontWid H := by unfold frontWid; omega
  have hD : AssembledBit.D H.C ≤ frontWid H := by unfold frontWid; omega
  have he : H.e ≤ frontWid H := by unfold frontWid; omega
  have hex : exponent C₀ n p i ≤ frontWid H := by unfold frontWid; omega
  have hw : H.F.layout.w ≤ frontWid H := by unfold frontWid; omega
  have hVb : H.V + Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) ≤ frontWid H := by
    unfold frontWid; omega
  have hb : Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) ≤ frontWid H := by
    unfold frontWid; omega
  have hout := HorW.outW_le H
  have hrw := regW_len H
  have f1 := fW1 H
  have hWw := wid_le_work H hW
  refine ⟨hWw, ?_, pow_le_work H hQ (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, pow_le_work H hD (by norm_num),
    ?_, ?_, ?_, ?_, ?_⟩
  · have := pow_le_work H hQ (k := 2) (by norm_num); omega
  · have hK := HorW.cnt_KL H
    have h0 := HorW.cnt_four H
    have h1' : H.C.K * (H.C.L + 1) ≤ frontCnt H * (frontCnt H + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h1'' : frontCnt H * (frontCnt H + 1) ≤ 2 * (frontCnt H * frontCnt H) := by nlinarith
    have h1 : H.C.K * (H.C.L + 1) ≤ 2 * (frontCnt H * frontCnt H) := h1'.trans h1''
    have h2 := HorW.cntX_le H
    have h3 := HorW.frontX_pos H
    have h4 : frontCnt H * frontCnt H ≤ frontCnt H * frontCnt H * HorW.frontX H := Nat.le_mul_of_pos_right _ h3
    omega
  · have hK := HorW.cnt_KL H
    have := cnt_le_work H (a := H.C.L) (by omega); omega
  · have h1 := dda'_le_work H hd he
    have h2 := dd_le_work H hd
    nlinarith
  · have h1 := dda_le_work H hd (a := H.F.layout.w + 2) (by unfold frontWid; omega)
    have h2 := dda_le_work H hd (a := 0) (by omega)
    have h3 : (H.F.layout.w + 2 + 1) ≤ (H.F.layout.w + 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h4 : (H.d * H.d + 1) * (H.F.layout.w + 2 + 1) ≤ (H.d * H.d + 1) * (H.F.layout.w + 2 + 1) ^ 3 :=
      Nat.mul_le_mul_left _ h3
    omega
  · have h1 := HorW.kmm_le H
    have h2 := HorW.cntX_le_work H
    omega
  · have h1 := dda_le_work H hdi hVb
    have h2 : (H.V + Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) + 6) ^ 3 ≤
        216 * (H.V + Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) + 1) ^ 3 := by
      rw [show (216 : ℕ) = 6 ^ 3 by norm_num, ← mul_pow]
      exact Nat.pow_le_pow_left (by omega) 3
    calc _ ≤ (dim H.C i * dim H.C i + 1) *
          (216 * (H.V + Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) + 1) ^ 3) :=
          Nat.mul_le_mul_left _ h2
      _ = 216 * ((dim H.C i * dim H.C i + 1) *
          (H.V + Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) + 1) ^ 3) := by ring
      _ ≤ 512 * frontWork H := by omega
  · have h1 := dda_le_work H hd he
    have h2 : (H.e + 4 + H.e + 6) ^ 3 ≤ 1000 * (H.e + 1) ^ 3 := by
      rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, ← mul_pow]
      exact Nat.pow_le_pow_left (by omega) 3
    calc _ ≤ (H.d * H.d + 1) * (1000 * (H.e + 1) ^ 3) := Nat.mul_le_mul_left _ h2
      _ = 1000 * ((H.d * H.d + 1) * (H.e + 1) ^ 3) := by ring
      _ ≤ 2048 * frontWork H := by omega
  · have := pow_le_work H hD (k := 2) (by norm_num); omega
  · have h1 := dda'_le_work H hdi hb
    have h2 := dd_le_work H hdi
    nlinarith
  · have h1 := dda'_le_work H hdi hex
    have h2 := dd_le_work H hdi
    nlinarith
  · have h1 := dda'_le_work H hd hout
    nlinarith
  · have := dd_le_work H hd; omega
  · have := dd_le_work H hdi; omega

end Measures



end PortW

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
