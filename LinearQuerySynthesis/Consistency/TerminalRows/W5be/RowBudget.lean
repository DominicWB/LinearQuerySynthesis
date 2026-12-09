import LinearQuerySynthesis.Consistency.TerminalRows.W5be.RowPrefix
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowTwin.ReadsR

open IBC IBC.LP SLC TwinRC OracleRecords RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin

attribute [-instance] Refined.instEnumPiFin
noncomputable section
namespace Inputs

abbrev small (x : Inputs) := tailSmall x.C₀ x.n x.p x.i + 1
abbrev dimFac (x : Inputs) := (dim x.C (x.i+1) + 1)^2
abbrev bound (x : Inputs) (c j : ℕ) := tailWork x.C₀ x.n x.p x.i c j
abbrev bit (x : Inputs) (c j : ℕ) := (x.b + x.bound c j).size + c * x.small
abbrev readWork (x : Inputs) (cr : ℕ) := (cr+16) * (x.C.L+2+1) * (x.U+x.reg.length+1)^3
abbrev pinWork (x : Inputs) (cr cp : ℕ) := (cr+cp+36) * (x.C.L+2+1)^2 * (x.U+x.reg.length+x.width+1)^3

def constant (cn ca cr cp : ℕ) := 2^40 * (cn+ca+cr+cp+37)
theorem bounds (x : Inputs) (hi : x.i < x.C.J) (cn j ca cr cp : ℕ) :
    let c := constant cn ca cr cp
    let w := x.bound c (j+8)
    let f := x.bit c (j+8)
    let wn := x.bound cn j
    wn ≤ w ∧ x.bit cn j ≤ f ∧ (2+x.U).size ≤ f ∧ (x.C.L+2).size ≤ f ∧ 1 ≤ f ∧
    (2+x.U+1*x.U).size+ca ≤ f ∧
    (x.b+x.readWork cr).size + (cr+16)*(x.U+1) ≤ f ∧
    (x.b+x.pinWork cr cp).size + (cr+cp+36)*(x.U+1) ≤ f ∧
    8*wn + 8*(ca*(x.U+1)) + x.readWork cr + 23 ≤ w ∧
    8*wn + 8*(ca*(x.U+1)) + (2+x.pinWork cr cp) + 23 ≤ w := by
  dsimp only
  have hS : 1 ≤ x.small := Nat.succ_pos _
  have hD : 1 ≤ x.dimFac := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hUF : x.U + 1 ≤ x.small := by simp only [small, tailSmall, U, C]; omega
  have hLF : x.C.L + 1 ≤ x.small := by simp only [small, tailSmall, C]; omega
  have hb0 : x.C.L + x.C.K + x.C.K₁ + x.C.K₂ + x.C.Q.size + x.C.Bbits + AssembledBit.D x.C + 1 ≤ x.small := by
    simp only [small, tailSmall, C]; omega
  let _ : NeZero x.C.Q := inferInstanceAs (NeZero (config x.n x.p).Q)
  have hWidth : x.width ≤ 500 * x.small^2 := (rowW_le x.C (RecordRowKinds.pub_final x.C₀ x.n x.p x.i hi) hi).trans
    (Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left hb0 2))
  have hSq : x.small ≤ x.small^2 := by simp [pow_two]
  have hL3 : x.C.L+2+1 ≤ 3*x.small := by omega
  have hV : x.U+x.reg.length+1 ≤ 2*x.small := by rw [reg_length]; omega
  have hVw : x.U+x.reg.length+x.width+1 ≤ 502*x.small^2 := by rw [reg_length]; omega
  have hr0 : x.readWork cr ≤ (cr+16) * (3*x.small) * (2*x.small)^3 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hL3) (Nat.pow_le_pow_left hV 3)
  have hp0 : x.pinWork cr cp ≤ (cr+cp+36) * (3*x.small)^2 * (502*x.small^2)^3 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL3 2)) (Nat.pow_le_pow_left hVw 3)
  let t := x.dimFac*x.small^(j+8)
  have hp8 : x.small^8 ≤ t :=
    (Nat.pow_le_pow_right hS (by omega)).trans (Nat.le_mul_of_pos_left _ hD)
  have hp4 : x.small^4 ≤ t := (Nat.pow_le_pow_right hS (by decide : 4 ≤ 8)).trans hp8
  have hs8 : x.small ≤ x.small^8 := by simpa using Nat.pow_le_pow_right hS (by decide : 1 ≤ 8)
  have hs : x.small ≤ t := hs8.trans hp8
  have hn : x.bound cn j ≤ cn*t := by
    change cn*x.dimFac*x.small^j ≤ cn*(x.dimFac*x.small^(j+8))
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS (by omega))
  have hA : ca * (x.U+1) ≤ ca*t := Nat.mul_le_mul_left _ (hUF.trans hs)
  have hR : x.readWork cr ≤ 24 * ((cr+16)*t) := hr0.trans (by
    calc (cr+16)*(3*x.small)*(2*x.small)^3 = 24*((cr+16)*x.small^4) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp4))
  have hP : x.pinWork cr cp ≤ 1138554072*((cr+cp+36)*t) := hp0.trans (by
    calc (cr+cp+36)*(3*x.small)^2*(502*x.small^2)^3 = 1138554072*((cr+cp+36)*x.small^8) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp8))
  have ht : 1 ≤ t := hS.trans hs
  have total : 8*x.bound cn j+8*(ca*(x.U+1))+x.readWork cr+x.pinWork cr cp+25 ≤ x.bound (constant cn ca cr cp) (j+8) := by
    change _ ≤ (2^40*(cn+ca+cr+cp+37))*x.dimFac*x.small^(j+8)
    rw [Nat.mul_assoc]
    change _ ≤ 2^40*(cn+ca+cr+cp+37)*t
    rw [Nat.mul_assoc (2^40) _ t]
    simp only [Nat.add_mul] at hR hP ⊢
    omega
  have fN := Nat.size_le_size (Nat.add_le_add_left (show x.bound cn j ≤ x.bound (constant cn ca cr cp) (j+8) by omega) x.b)
  have fR := Nat.size_le_size (Nat.add_le_add_left (show x.readWork cr ≤ x.bound (constant cn ca cr cp) (j+8) by omega) x.b)
  have fP := Nat.size_le_size (Nat.add_le_add_left (show x.pinWork cr cp ≤ x.bound (constant cn ca cr cp) (j+8) by omega) x.b)
  have hK1 : cn ≤ constant cn ca cr cp := by unfold constant; omega
  have hK2 : cr+cp+36 ≤ constant cn ca cr cp := by unfold constant; omega
  have hK3 : 2 + ca ≤ constant cn ca cr cp := by unfold constant; omega
  have nbit := Nat.mul_le_mul_right x.small hK1
  have rbit := Nat.mul_le_mul (show cr+16 ≤ constant cn ca cr cp by omega) hUF
  have pbit := Nat.mul_le_mul hK2 hUF
  have abit := Nat.mul_le_mul_right x.small hK3
  have cS := Nat.le_mul_of_pos_right ca hS
  have sizele (n : ℕ) : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  have a1 := sizele (2+x.U+1*x.U)
  have a2 := sizele (2+x.U)
  have a3 := sizele (x.C.L+2)
  unfold bit
  have abits : 2*x.small + ca*x.small ≤ constant cn ca cr cp*x.small := by simpa only [Nat.add_mul] using abit
  have aw : (2+x.U+1*x.U).size ≤ 2*x.small := a1.trans (by omega)
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
end Inputs
end
end LinearQuerySynthesis.RandomSubcubic.RowTwin.ReadsR
