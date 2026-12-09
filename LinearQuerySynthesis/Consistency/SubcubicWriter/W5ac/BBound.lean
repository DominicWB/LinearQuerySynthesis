import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ac.BDefs

set_option autoImplicit false

/-! Supporting definitions and lemmas (`arith_cand`, `dim_le`, `wires_le`, `cnt_ge`, `dim_ge`, `wid_ge`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace BuildB

open IBC IBC.LP IBC.LP.BuildB SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

noncomputable section

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

/-! ## Arithmetic -/

theorem arith_cand {g k d s a v X Y F : ℕ} (hg : g + 1 ≤ X) (hk : k ≤ X) (hd : d ≤ Y) (hs : s ≤ Y)
    (ha : a ≤ F) (hv : v ≤ F) (hY : 1 ≤ Y) :
    (g + 1) * (k + d * d + s * s + 1) * (a + v + 1) ^ 3 ≤ 32 * (X ^ 2 * (Y ^ 2 * (F + 1) ^ 4)) := by
  have hX : 1 ≤ X := le_trans (by omega) hg
  have hY2 : 1 ≤ Y ^ 2 := Nat.one_le_pow _ _ hY
  have hdd : d * d ≤ Y ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hd hd
  have hss : s * s ≤ Y ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hs hs
  have hXY : X ≤ X * Y ^ 2 := Nat.le_mul_of_pos_right _ hY2
  have hYX : Y ^ 2 ≤ X * Y ^ 2 := Nat.le_mul_of_pos_left _ hX
  have h1 : k + d * d + s * s + 1 ≤ 4 * (X * Y ^ 2) := by omega
  have h2 : (a + v + 1) ^ 3 ≤ 8 * (F + 1) ^ 4 := by
    have e : a + v + 1 ≤ 2 * (F + 1) := by omega
    calc (a + v + 1) ^ 3 ≤ (2 * (F + 1)) ^ 3 := Nat.pow_le_pow_left e 3
      _ = 8 * (F + 1) ^ 3 := by ring
      _ ≤ 8 * (F + 1) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  calc (g + 1) * (k + d * d + s * s + 1) * (a + v + 1) ^ 3 ≤ X * (4 * (X * Y ^ 2)) * (8 * (F + 1) ^ 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul hg h1) h2
    _ = 32 * (X ^ 2 * (Y ^ 2 * (F + 1) ^ 4)) := by ring

/-! ## The public numbers -/

theorem dim_le : dim H.C i ≤ H.d := Nat.le_add_right _ _

theorem wires_le : GateBank.wires H.C i ≤ H.d := Nat.log2_le_self _

theorem cnt_ge : stp H + 4 ≤ frontCnt H ∧ KK H ≤ frontCnt H ∧ power H.C i + 1 ≤ frontCnt H := by
  simp only [frontCnt, KK, stp]
  omega

theorem dim_ge : H.d + 1 ≤ frontDim H ∧ H.C.drop (i + 1) + 1 ≤ frontDim H := by
  simp only [frontDim]
  omega

/-- The widths a candidate reads, all distinct summands of `frontWid`. -/
theorem wid_ge : H.e + H.C.testBits i + H.F.layout.w + H.C.mixBits i + H.F.layout.outW + H.F.K.W +
    WiredRowsFinish.width H.F.layout.w (H.C.mixBits i) (stp H) +
    WiredScreen.width (H.C.drop (i + 1)) (WiredScreen.gramE (H.C.testBits i) (power H.C i)) (power H.C i)
      (WiredScreen.numBits (H.C.testBits i)
        (WiredRowsFinish.width H.F.layout.w (H.C.mixBits i) (stp H)) H.F.layout.c (power H.C i)) ≤ frontWid H := by
  simp only [frontWid, stp]
  omega

theorem ker_ge : (H.F.K.k ^ H.F.K.h + 1) ^ 2 * (H.F.K.W + 1) + H.F.K.gs.length ≤ frontKer H ∧
    H.F.K.cost ≤ frontKer H := by
  simp only [frontKer, Kernel.cost]
  omega

theorem candW_ge : frontCnt H ≤ candW H ∧ 1 ≤ candW H ∧ frontCnt H * frontKer H ≤ candW H ∧
    frontDim H ^ 2 * (frontWid H + 1) ^ 4 ≤ candW H := by
  have hX : 4 ≤ frontCnt H := by simp only [frontCnt]; omega
  have hY : 1 ≤ frontDim H := by simp only [frontDim]; omega
  have hY4 : 1 ≤ frontDim H ^ 2 * (frontWid H + 1) ^ 4 :=
    Nat.mul_le_mul (Nat.one_le_pow _ _ hY) (Nat.one_le_pow _ _ (by omega))
  have hXX : frontCnt H ≤ frontCnt H ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hX1 : 1 ≤ frontCnt H ^ 2 := le_trans (by omega) hXX
  unfold candW
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc frontCnt H ≤ frontCnt H ^ 2 * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · calc 1 ≤ frontCnt H ^ 2 * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · calc frontCnt H * frontKer H ≤ frontCnt H ^ 2 * frontKer H := Nat.mul_le_mul_right _ hXX
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · calc frontDim H ^ 2 * (frontWid H + 1) ^ 4 ≤ 1 * (frontDim H ^ 2 * (frontWid H + 1) ^ 4) := by omega
      _ ≤ _ := Nat.mul_le_mul hX1 (by omega)

/-! ## One candidate -/

/--  **the candidate assumptions** hold for every candidate of the level. -/
theorem candOK (b j : ℕ) :
    RowsTwin.CandOK (LL H b j) (GateBank.wires H.C i) (stp H) (H.F.layout.w + 2) H.F.layout.source where
  pow := (Nat.le_log2 (Nat.ne_of_gt (dimR_pos _ (final C₀ n p).positive (i + 1)))).mp le_rfl
  rows := rfl
  pins := fun _ _ => rfl
  width := fun j _ => pins_length _ _ _ j

theorem nr_le (b j : ℕ) : nr H b j ≤ stp H := by
  rw [nr, (candOK H b j).rows, List.length_map]
  exact GateFields.decode_length _ _ _

theorem work_eq (b j : ℕ) : H.F.layout.work (cu H j) = H.F.layout.w + H.C.mixBits i + (nr H b j + nr H b j) + 4 := by
  show WiredRowsFinish.width _ _ _ = _
  unfold WiredRowsFinish.width
  show H.F.layout.w + H.C.mixBits i + 2 * nr H b j + 4 = _
  omega

theorem work_le (b j : ℕ) : H.F.layout.work (cu H j) ≤ WiredRowsFinish.width H.F.layout.w (H.C.mixBits i) (stp H) := by
  rw [work_eq H b j]
  have := nr_le H b j
  unfold WiredRowsFinish.width
  omega

theorem screenW_mono (s e u c : ℕ) {v v' : ℕ} (h : v ≤ v') :
    WiredScreen.width s (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) ≤
      WiredScreen.width s (WiredScreen.gramE e u) u (WiredScreen.numBits e v' c u) := by
  unfold WiredScreen.width WiredScreen.numBits WiredScreen.gramMag
  have : u * (v + v + c + c) ≤ u * (v' + v' + c + c) := Nat.mul_le_mul_left _ (by omega)
  omega

/--  **The work of the candidate twins** is at most `32 candW`. -/
theorem candWork_le (b j : ℕ) : RowsTwin.candWork (LL H b j) (stp H) ≤ 32 * candW H := by
  obtain ⟨c1, c2, -⟩ := cnt_ge H
  obtain ⟨d1, d2⟩ := dim_ge H
  have w0 := wid_ge H
  have hW : H.F.layout.work (cu H j) ≤ frontWid H := (work_le H b j).trans (by omega)
  have w1 : H.F.K.W ≤ frontWid H := by omega
  have h := arith_cand (g := stp H) (k := KK H) (d := H.d) (s := H.C.drop (i + 1))
    (a := H.F.layout.work (cu H j)) (v := H.F.K.W) (X := frontCnt H) (Y := frontDim H) (F := frontWid H)
    (by omega) c2 (by omega) (by omega) hW w1 (by omega)
  have h2 : frontCnt H ^ 2 * (frontDim H ^ 2 * (frontWid H + 1) ^ 4) ≤ candW H := by
    unfold candW; exact Nat.mul_le_mul_left _ (by omega)
  exact h.trans (Nat.mul_le_mul_left _ h2)

/-- The row table has `s` entries; the coarse port `4 s² W` numbers. -/
theorem portV_le (b j : ℕ) : (portV H b j).length ≤ 4 * candW H := by
  obtain ⟨-, d2⟩ := dim_ge H
  have w1 : H.F.K.W ≤ frontWid H := by have := wid_ge H; omega
  obtain ⟨-, -, -, h4⟩ := candW_ge H
  rw [portV, encPort_length]
  have e : (LL H b j).s = H.C.drop (i + 1) := rfl
  rw [e]
  have hs : H.C.drop (i + 1) + H.C.drop (i + 1) ≤ 2 * frontDim H := by omega
  have hY : (2 * frontDim H) * ((2 * frontDim H) * H.F.K.W) ≤ 4 * (frontDim H ^ 2 * (frontWid H + 1) ^ 4) := by
    have : H.F.K.W ≤ (frontWid H + 1) ^ 4 :=
      le_trans (by omega) (Nat.le_self_pow (by norm_num) (frontWid H + 1))
    calc (2 * frontDim H) * ((2 * frontDim H) * H.F.K.W) = 4 * (frontDim H ^ 2 * H.F.K.W) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
  calc _ ≤ (2 * frontDim H) * ((2 * frontDim H) * H.F.K.W) :=
        Nat.mul_le_mul hs (Nat.mul_le_mul_right _ hs)
    _ ≤ _ := hY.trans (Nat.mul_le_mul_left _ h4)

end

end BuildB

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
