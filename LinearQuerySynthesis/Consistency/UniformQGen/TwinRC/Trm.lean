import LinearQuerySynthesis.Consistency.UniformQGen.TW13.Leaf
import LinearQuerySynthesis.Consistency.UniformQGen.TW14.Leaf
import LinearQuerySynthesis.Consistency.UniformQGen.TW15.Leaf
import LinearQuerySynthesis.Consistency.UniformQGen.TW16.Leaf
import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.Trm3
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IfaceP

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.Trm` (`trm_twin_of`, `trm_twin`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP
open Elem Elem.GenQ

theorem trm_twin_of (hP : PrepLeaf) (hG : GvLeaf) (hA : AtLeaf) (hS : TswLeaf) (hR : TrLeaf) :
    ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (a : ℕ),
    IsTwin T 3 (fun xs m => xs = [(n : ℤ), (p : ℤ), (a : ℤ)] ∧ (HeapAt m a (encCF (cfE n p))))
      (fun _ _ => encNLU tgP ((e0E n p).map (EOp.num num)))
      (fun _ => 64 * wszT ((e0E n p).map (EOp.num num)) + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  obtain ⟨TP, CP, jP, hP⟩ := hP
  obtain ⟨TG, CG, jG, hG⟩ := hG
  obtain ⟨TA, CA, jA, hA⟩ := hA
  obtain ⟨TS, CS, jS, hS⟩ := hS
  obtain ⟨TR, CR, jR, hR⟩ := hR
  obtain ⟨TD, CD, jD, hD⟩ := d₀_twin
  obtain ⟨PN, hN⟩ := adjNLU_twin
  have up : ∀ (Cx jx n p : ℕ), Cx ≤ CP + CG + CA + CS + CR + CD + 30 → jx ≤ jP + jG + jA + jS + jR + jD →
      Cx * (n + p + 1) ^ jx ≤ (CP + CG + CA + CS + CR + CD + 30) * (n + p + 1) ^ (jP + jG + jA + jS + jR + jD) :=
    fun _ _ _ _ hc hj => Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hj)
  have upB : ∀ (Cx n p : ℕ), Cx ≤ CP + CG + CA + CS + CR + CD + 30 →
      Cx * (n + p + 1) ≤ (CP + CG + CA + CS + CR + CD + 30) * (n + p + 1) :=
    fun _ _ _ hc => Nat.mul_le_mul_right _ hc
  have hLv : TT.Lv TP TG TA TS TR TD PN (CP + CG + CA + CS + CR + CD + 30) (jP + jG + jA + jS + jR + jD) :=
    { hP := fun n p => (hP n p).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
        (fun _ => up _ _ n p (by omega) (by omega)) (fun _ => upB _ n p (by omega))
      hG := fun n p k => (hG n p k).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
        (fun _ => up _ _ n p (by omega) (by omega)) (fun _ => upB _ n p (by omega))
      hA := fun n p => (hA n p).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
        (fun _ => up _ _ n p (by omega) (by omega)) (fun _ => upB _ n p (by omega))
      hS := fun n p => (hS n p).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
        (fun _ => up _ _ n p (by omega) (by omega)) (fun _ => upB _ n p (by omega))
      hR := fun n p neg => (hR n p neg).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
        (fun _ => up _ _ n p (by omega) (by omega)) (fun _ => upB _ n p (by omega))
      hD := fun n p => (hD n p).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
        (fun _ => up _ _ n p (by omega) (by omega)) (fun _ => upB _ n p (by omega))
      hN := hN
      hC := by omega }
  refine ⟨TT.trmP TP TG TA TS TR TD PN, 176000 * (CP + CG + CA + CS + CR + CD + 30),
    jP + jG + jA + jS + jR + jD, fun n p a => ?_⟩
  refine (TT.trmTw n p hLv a).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => ?_) (fun _ => ?_)
  · have h1 := TT.three_gvPN_le n p
    have h2 := two_length_encNLU_le tgP (TT.tUnN n p)
    have h3 := TT.two_length_le_wszT (TT.tUnN n p)
    have h4 := TT.wszT_e0E n p
    have hQ : 1 ≤ (CP + CG + CA + CS + CR + CD + 30) * (n + p + 1) ^ (jP + jG + jA + jS + jR + jD) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    rw [show 176000 * (CP + CG + CA + CS + CR + CD + 30) * (n + p + 1) ^ (jP + jG + jA + jS + jR + jD) =
      176000 * ((CP + CG + CA + CS + CR + CD + 30) * (n + p + 1) ^ (jP + jG + jA + jS + jR + jD)) by ring]
    simp only [TT.wT]
    generalize (CP + CG + CA + CS + CR + CD + 30) * (n + p + 1) ^ (jP + jG + jA + jS + jR + jD) = Q at *
    omega
  · rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by norm_num)

/-- **Terminal-stage twin `trm_twin`**, assembled from the leaf twins of `TrmIface`. -/
theorem trm_twin : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (a : ℕ),
    IsTwin T 3 (fun xs m => xs = [(n : ℤ), (p : ℤ), (a : ℤ)] ∧ (HeapAt m a (encCF (cfE n p))))
      (fun _ _ => encNLU tgP ((e0E n p).map (EOp.num num)))
      (fun _ => 64 * wszT ((e0E n p).map (EOp.num num)) + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) :=
  trm_twin_of TW13.prepLeaf_pf TW14.gvLeaf_pf TW15.atLeaf_pf tswLeaf_pf trLeaf_pf

end GenA2

end RS

end Refined

end LinearQuerySynthesis

