import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW4Port
import LinearQuerySynthesis.Consistency.UniformQGen.TW4.AmpCore

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`amp_twin`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP

-- open `Elem Elem.GenQ` so `EOp` and `num` resolve alongside `IBC IBC.LP`
open Elem Elem.GenQ

theorem amp_twin : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ) (u : List (EOp (TgE n) (KE n p) (WL n p (i + 1)))) (a : ℕ),
    IsTwin T 5 (fun xs m => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (a : ℤ), ((encNLU tgP (u.map (EOp.num num))).length : ℤ)] ∧ (i + 1 ≤ Prm.J n) ∧ (HeapAt m a (encNLU tgP (u.map (EOp.num num)))))
      (fun _ _ => encNLU tgP ((ampE n p i u).map (EOp.num num)))
      (fun _ => 64 * wszT ((ampE n p i u).map (EOp.num num)) + C * (n + p + (encNLU tgP (u.map (EOp.num num))).length + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  obtain ⟨TP, CP, jP, hP⟩ := prmV_twin
  obtain ⟨TO, CO, jO, hO⟩ := gOutT_twin
  obtain ⟨TI, CI, jI, hI⟩ := gInT_twin
  obtain ⟨TR, CR, jR, hR⟩ := dimR_twin
  obtain ⟨TS, CS, jS, hS⟩ := s_twin
  obtain ⟨Tp, Cp, jp, hp⟩ := TwinLX.TW4.port0_twin
  obtain ⟨Ta, ha⟩ := adjNLU_twin
  refine ⟨ampP TP TO TI TR TS Tp Ta, ampCB CP CO CI CR jR CS jS Cp + ampCW CP CO CI CR CS Cp jp,
    ampJ jP jO jI jR jS jp, fun n p i u a => ?_⟩
  have hN1 : 1 ≤ n + p + 1 := by omega
  have hCB : ∀ c, c ≤ ampCB CP CO CI CR jR CS jS Cp →
      c * (n + p + 1) ≤ ampCB CP CO CI CR jR CS jS Cp * (n + p + 1) :=
    fun c hc => Nat.mul_le_mul_right _ hc
  have core := amp_core hP hO hI hR hS hp ha n p i u a (ampCB CP CO CI CR jR CS jS Cp * (n + p + 1))
    ⟨hCB _ (by unfold ampCB; omega), hCB _ (by unfold ampCB; omega), hCB _ (by unfold ampCB; omega),
      hCB _ (by unfold ampCB; omega), hCB _ (by unfold ampCB; omega),
      le_trans (by unfold ampCB; omega) (Nat.le_mul_of_pos_right _ hN1)⟩
    (fun hQ => by
      have := Prm.J_le n
      have := hCB 180 (by unfold ampCB; omega)
      nlinarith)
    (fun hQ => DIn_lt hR hS hQ (by
      rw [← Nat.add_mul]; exact hCB _ (by unfold ampCB; omega)))
  refine TW4.IsTwin.monoP core ?_ (fun _ _ _ _ => rfl) ?_ ?_
  · rintro xs m - ⟨rfl, hQ, hH⟩
    refine ⟨hQ, ?_⟩
    show TW4.SlotsOK [TW4.Slot.val n, TW4.Slot.val p, TW4.Slot.val i, TW4.Slot.adr a _, TW4.Slot.val _] _ m
    simpa [TW4.SlotsOK, TW4.Slot.ok] using hH
  · rintro xs m - ⟨-, hQ, -⟩
    have hlO : (gOutT n p i).length ≤ CO * (n + p + 1) ^ jO :=
      (TW4.twin_vals (hO n p i (by omega)) rfl).1
    have hlI : (gInT n p i).length ≤ CI * (n + p + 1) ^ jI :=
      (TW4.twin_vals (hI n p i (by omega)) rfl).1
    have hk := length_le_encNLU tgP (u.map (EOp.num num))
    have hgO := gOutT_length n p i
    have hgI := gInT_length n p i
    have := amp_W_le (CP := CP) (jP := jP) (CR := CR) (jR := jR) (CS := CS) (jS := jS) (Cp := Cp)
      (jp := jp) (N := n + p + (encNLU tgP (u.map (EOp.num num))).length + 1)
      (nOv := nO n p) (nIv := nI n p) (K := Prm.K₁ n p) (by omega) hN1 (tw4_prmV_length n p) hlO hlI
      (by omega) (by omega) (by omega) hk
    have h2 : ampCW CP CO CI CR CS Cp jp *
          (n + p + (encNLU tgP (u.map (EOp.num num))).length + 1) ^ ampJ jP jO jI jR jS jp ≤
        (ampCB CP CO CI CR jR CS jS Cp + ampCW CP CO CI CR CS Cp jp) *
          (n + p + (encNLU tgP (u.map (EOp.num num))).length + 1) ^ ampJ jP jO jI jR jS jp :=
      Nat.mul_le_mul_right _ (by omega)
    exact le_add_left (this.trans h2)
  · intro _ _ _ _
    exact Nat.mul_le_mul_right _ (by omega)

end GenA2

end RS

end Refined

end LinearQuerySynthesis
