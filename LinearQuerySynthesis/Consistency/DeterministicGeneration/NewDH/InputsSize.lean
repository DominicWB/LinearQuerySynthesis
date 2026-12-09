import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11t.A2D
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11t.SzRD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.TopVD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsRD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.Top
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowBounds
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowLayout
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W12h.C2All
import LinearQuerySynthesis.Consistency.Generation.Camp.W12k.HwA2
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.GenAB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.C2Inter
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.W11t

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

theorem srd_sz_le_verified (n p : ℕ) (Uin : UM n p) : SRD.sz n p Uin ≤ 2 * W1m.SRB.sz n p Uin := by
  have hL : (WireRD.progRD n p (RS.rCh n p)).length = (WireRB.progRB n p (RS.rCh n p)).length := by
    rw [WireRD.progRD_length_dh, _root_.LinearQuerySynthesis.Refined.WireRB.progRB_length]
  have hY := WireRD.progRD_ysz_le n p (RS.rCh n p)
  have hP : (YC.yletsProg (WireR.nIn n p (RS.rCh n p)) (WireRD.progRD n p (RS.rCh n p))).length ≤
      xletsSize (WireRB.progRB n p (RS.rCh n p)) + (WireRB.progRB n p (RS.rCh n p)).length := by
    rw [YC.yletsProg_length, ← hL]; exact hY
  have hX : (xletsProg (WireR.nIn n p (RS.rCh n p)) (WireRB.progRB n p (RS.rCh n p))).length =
      xletsSize (WireRB.progRB n p (RS.rCh n p)) := GenX.xletsProg_length _ _
  show (WireR.nIn n p (RS.rCh n p) +
      (YC.yletsProg (WireR.nIn n p (RS.rCh n p)) (WireRD.progRD n p (RS.rCh n p))).length +
      (WireRD.progRD n p (RS.rCh n p)).length + 1) * (WireRS.WWrS n p (RS.rCh n p) + 1) ≤
    2 * ((WireR.nIn n p (RS.rCh n p) +
      (xletsProg (WireR.nIn n p (RS.rCh n p)) (WireRB.progRB n p (RS.rCh n p))).length +
      (WireRB.progRB n p (RS.rCh n p)).length + 1) * (WireRS.WWrS n p (RS.rCh n p) + 1))
  rw [hX, hL]
  generalize WireRS.WWrS n p (RS.rCh n p) + 1 = w
  generalize (YC.yletsProg (WireR.nIn n p (RS.rCh n p)) (WireRD.progRD n p (RS.rCh n p))).length = y at hP
  generalize xletsSize (WireRB.progRB n p (RS.rCh n p)) = x at hP ⊢
  generalize (WireRB.progRB n p (RS.rCh n p)).length = l at hP ⊢
  generalize WireR.nIn n p (RS.rCh n p) = a
  have : a + y + l + 1 ≤ 2 * (a + x + l + 1) := by omega
  calc (a + y + l + 1) * w ≤ (2 * (a + x + l + 1)) * w := Nat.mul_le_mul_right _ this
    _ = 2 * ((a + x + l + 1) * w) := by ring

/-- **`HwGD ≤ 3 HwG`** at the four stages of Theorem A.2. -/
theorem HwGD_le_three_verified (n p : ℕ) (Uin : UM n p) :
    HwGD W1m.STA W1m.SCA SRD W1m.SQ n p Uin ≤ 3 * HwG W1m.STA W1m.SCA W1m.SRB W1m.SQ n p Uin := by
  have h1 := HwGD_add W1m.STA W1m.SCA SRD W1m.SRB W1m.SQ n p Uin
  have h2 := srd_sz_le_verified n p Uin
  have h3 : W1m.SRB.sz n p Uin ≤ HwG W1m.STA W1m.SCA W1m.SRB W1m.SQ n p Uin := by
    unfold HwG; omega
  omega

theorem size_of_row_gates
    {K : ℕ} (hRD : ∀ n p : ℕ, (WireRD.circRD n p (RS.rCh n p)).length ≤ K * SA2 n p) :
    ∃ C : ℕ, ∀ n p (Uin : UM n p), AddrP.AdmW n p Uin →
      (GwGD W1m.STA W1m.SCA SRD W1m.SQ n p Uin).length + HwGD W1m.STA W1m.SCA SRD W1m.SQ n p Uin ≤
        C * SA2 n p := by
  obtain ⟨C, hC⟩ := W12k.size_le_all ⟨_, WireRB.circRB_le_ch⟩ _root_.LinearQuerySynthesis.Refined.WireRB.progRB_length _root_.LinearQuerySynthesis.Refined.WireRS.progRS_length
     WireRB.xletsSize_progRB_le
  refine ⟨3*C+K, fun n p Uin hA => ?_⟩
  have old := hC n p Uin hA
  have hw := HwGD_le_three_verified n p Uin
  have row : (SRD.circ n p Uin).length ≤ K * SA2 n p := hRD n p
  rw [W12h.gwG_length] at old
  rw [W11z.GwGD_length, Nat.add_mul, Nat.mul_assoc]
  omega

end LinearQuerySynthesis.IBC.D11G.W11t
