import LinearQuerySynthesis.Consistency.SubcubicWriter.W5w.G6Core
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2Iface
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G3Iface
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G4Iface
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G5Iface

/-! Supporting definitions and lemmas (`polyN_cB`, `polyN_Kc`, `polyN_cN`, `polyN_gateCharge`, `polyN_work`, `polyN_pubB`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen OracleRecords RecursiveSchedule RecordRoot RecordDispatchStage

namespace G6

variable {f g : ℕ → ℕ → ℕ → ℕ}

theorem polyN_cB (hf : PolyN f) : PolyN (fun n p r => cB (f n p r)) :=
  ((PolyN.const 4).mul ((((PolyN.const 2).mul hf).add (PolyN.const 1)).pow 2)).mono
    fun _ _ _ => le_of_eq rfl

theorem polyN_Kc (hf : PolyN f) : PolyN (fun n p r => IBC.LP.Kc (f n p r)) :=
  (((polyN_cB hf).add ((PolyN.const 16).mul hf)).add (PolyN.const 16)).mono
    fun _ _ _ => le_of_eq rfl

theorem polyN_cN (hf : PolyN f) (hg : PolyN g) : PolyN (fun n p r => cN (f n p r) (g n p r)) :=
  ((PolyN.const 4).mul (((hf.add hg).add (PolyN.const 1)).pow 2)).mono fun n p r => by
    unfold cN
    have a := size_le_self (f n p r)
    have b := size_le_self (g n p r)
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)

theorem polyN_gateCharge (hf : PolyN f) : PolyN (fun n p r => ProductSerial.gateCharge (f n p r)) :=
  ((((PolyN.const 2).mul hf).mul (((PolyN.const 2).mul (polyN_cB hf)).add (PolyN.const 3))).add
    ((PolyN.const 3).mul (((PolyN.const 2).mul (polyN_cB (PolyN.const 3))).add (PolyN.const 3)))).mono
    fun _ _ _ => le_of_eq rfl

/-- The decoder bill of `RecordCostPoly.polynomial` is polynomial in the address width and `Z`. -/
theorem polyN_work (hZ : PolyN f) (hd : PolyN g) :
    PolyN (fun n p r => RecordCostPoly.work (f n p r) (g n p r)) := by
  have w : PolyN (fun n p r => RecordCostAddress.W (g n p r)) :=
    (((PolyN.const 11).mul hd).add (PolyN.const 1)).mono fun _ _ _ => le_of_eq rfl
  have M : PolyN (fun n p r => RecordCostFront.maxG (g n p r)) :=
    ((PolyN.const 2).add ((PolyN.const 132).mul (w.pow 2))).mono fun _ _ _ => le_of_eq rfl
  have kb : PolyN (fun n p r => RecordCostPoly.kb (g n p r)+16) :=
    ((((PolyN.const 10).mul hd).add (PolyN.const 8)).add (PolyN.const 16)).mono fun _ _ _ => le_of_eq rfl
  have iw : PolyN (fun n p r => RecordCostPoly.iw (g n p r)+RecordCostAddress.W (g n p r)+2) := by
    have ac : PolyN (fun n p r => PhysicalEmission.addressCap (RecordCostAddress.W (g n p r)) 1 22) :=
      (((((w.add (PolyN.const 1)).add (PolyN.const 22)).add ((PolyN.const 1).mul w)).add
        (((PolyN.const 6).mul (w.pow 2)).mul (PolyN.const 22))).add (PolyN.const 5)).mono
        fun _ _ _ => le_of_eq rfl
    exact (((ac.add (PolyN.const 1)).add w).add (PolyN.const 2)).mono fun _ _ _ => le_of_eq rfl
  have t1 : PolyN (fun n p r => ((6*g n p r+5)*2+4)*cB (RecordCostPoly.kb (g n p r)+16)+40) :=
    (((((((PolyN.const 6).mul hd).add (PolyN.const 5)).mul (PolyN.const 2)).add (PolyN.const 4)).mul
      (polyN_cB kb)).add (PolyN.const 40)).mono fun _ _ _ => le_of_eq rfl
  have t2 : PolyN (fun n p r => (44+RecordCostAddress.W (g n p r)+1+(RecordCostAddress.W (g n p r)+1)+
      22*(25*(RecordCostAddress.W (g n p r)+1)^2)+4)*
      cB (RecordCostPoly.iw (g n p r)+RecordCostAddress.W (g n p r)+2)) :=
    (((((((PolyN.const 44).add w).add (PolyN.const 1)).add (w.add (PolyN.const 1))).add
      ((PolyN.const 22).mul ((PolyN.const 25).mul ((w.add (PolyN.const 1)).pow 2)))).add (PolyN.const 4)).mul
      (polyN_cB iw)).mono fun _ _ _ => le_of_eq rfl
  have t3 : PolyN (fun n p r => cN 0 1+162*cB (f n p r)+
      (12+3*RecordCostFront.maxG (g n p r)+9*RecordCostAddress.W (g n p r))*cB (f n p r)+
      RecordCostFront.maxG (g n p r)+6*RecordCostAddress.W (g n p r)+1) :=
    ((((((PolyN.const (cN 0 1)).add ((PolyN.const 162).mul (polyN_cB hZ))).add
      ((((PolyN.const 12).add ((PolyN.const 3).mul M)).add ((PolyN.const 9).mul w)).mul (polyN_cB hZ))).add M).add
      ((PolyN.const 6).mul w)).add (PolyN.const 1)).mono fun _ _ _ => le_of_eq rfl
  exact ((t1.add t2).add t3).mono fun n p r => by
    unfold RecordCostPoly.work
    dsimp only
    omega

/-- The public bill `pubB` at the scheduled configuration. -/
theorem polyN_pubB (C₀ : ℕ) : PolyN (fun n p _ => pubB (final C₀ n p)) := by
  have PA := (words_polyN C₀).2.2.1
  have PD := (words_polyN C₀).2.2.2.1
  have PJ := (words_polyN C₀).2.2.2.2.2
  exact (((((PolyN.const 4).mul ((PA.add (PolyN.const 2)).pow 2)).add
    ((PolyN.const 4).mul ((((PolyN.const 2).mul PD).add (PolyN.const 3)).pow 2))).add
    ((PolyN.const 4).mul ((PJ.add (PolyN.const 2)).pow 2))).add
    ((PolyN.const 4).mul ((PJ.add (PolyN.const 6)).pow 2))).mono fun _ _ _ => le_of_eq rfl

/-- A bound `f n p ≤ K (1+n+p)^c` is a `PolyN` bound in `n, p, r`. -/
theorem polyN_of_np {h : ℕ → ℕ → ℕ} (H : ∃ K c : ℕ, ∀ n p, h n p ≤ K*(1+n+p)^c) :
    PolyN (fun n p _ => h n p) := by
  obtain ⟨K,c,hK⟩ := H
  exact ⟨K,c,fun n p r => (hK n p).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩

end G6
end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile

