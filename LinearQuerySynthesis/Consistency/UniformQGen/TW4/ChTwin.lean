import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW4Swp
import LinearQuerySynthesis.Consistency.UniformQGen.TW4.ChCore

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`ch_twin`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP

-- open `Elem Elem.GenQ` so `EOp` and `num` resolve alongside `IBC IBC.LP`
open Elem Elem.GenQ

theorem ch_twin : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ) (hi : i ≤ Prm.J n) (eo : List (EOp (TgE n) (KE n p) (WL n p i))) (a : ℕ),
    IsTwin T 5 (fun xs m => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (a : ℤ), ((encNLU tgP (eo.map (EOp.num fun w => num (ιChL n p i w)))).length : ℤ)] ∧ (HeapAt m a (encNLU tgP (eo.map (EOp.num fun w => num (ιChL n p i w))))))
      (fun _ _ => encNLU tgP ((chE n p i hi eo).map (EOp.num num)))
      (fun _ => 64 * wszT ((chE n p i hi eo).map (EOp.num num)) + C * (n + p + (encNLU tgP (eo.map (EOp.num fun w => num (ιChL n p i w)))).length + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  obtain ⟨TP, CP, jP, hP⟩ := prmV_twin
  obtain ⟨TW, CW, jW, hW⟩ := gSwT_twin
  obtain ⟨TR, CR, jR, hR⟩ := dimR_twin
  obtain ⟨Ts, Cs, js, hs⟩ := TwinLX.TW4.swp0_twin
  refine ⟨chP TP TW TR Ts, chCB CP CW CR Cs + chCW CP CW CR Cs js, chJ jP jW jR js,
    fun n p i hi eo a => ?_⟩
  have hN1 : 1 ≤ n + p + 1 := by omega
  have hCB : ∀ c, c ≤ chCB CP CW CR Cs → c * (n + p + 1) ≤ chCB CP CW CR Cs * (n + p + 1) :=
    fun c hc => Nat.mul_le_mul_right _ hc
  have core := ch_core hP hW hR hs n p i hi eo a (chCB CP CW CR Cs * (n + p + 1))
    ⟨hCB _ (by unfold chCB; omega), hCB _ (by unfold chCB; omega), hCB _ (by unfold chCB; omega),
      le_trans (by unfold chCB; omega) (Nat.le_mul_of_pos_right _ hN1)⟩
  refine TW4.IsTwin.monoP core ?_ (fun _ _ _ _ => rfl) ?_ ?_
  · rintro xs m - ⟨rfl, hH⟩
    refine ⟨trivial, ?_⟩
    show TW4.SlotsOK [TW4.Slot.val n, TW4.Slot.val p, TW4.Slot.val i, TW4.Slot.adr a _, TW4.Slot.val _] _ m
    simpa [TW4.SlotsOK, TW4.Slot.ok] using hH
  · intro xs m _ _
    have hlW : (gSwT n p i hi).length ≤ CW * (n + p + 1) ^ jW := (TW4.twin_vals (hW n p i hi) rfl).1
    have hg := gSwT_length n p i hi
    have := ch_W_le (CP := CP) (jP := jP) (CR := CR) (jR := jR) (Cs := Cs) (js := js)
      (N := n + p + (encNLU tgP (eo.map (EOp.num fun w => num (ιChL n p i w)))).length + 1)
      (K := Prm.K₁ n p) (len := (encNLU tgP (eo.map (EOp.num fun w => num (ιChL n p i w)))).length)
      (by omega) hN1 (show (prmV n p).length = 28 from rfl) hlW (by omega) (by omega)
    have h2 : chCW CP CW CR Cs js *
          (n + p + (encNLU tgP (eo.map (EOp.num fun w => num (ιChL n p i w)))).length + 1) ^
            chJ jP jW jR js ≤
        (chCB CP CW CR Cs + chCW CP CW CR Cs js) *
          (n + p + (encNLU tgP (eo.map (EOp.num fun w => num (ιChL n p i w)))).length + 1) ^
            chJ jP jW jR js :=
      Nat.mul_le_mul_right _ (by omega)
    exact le_add_left (this.trans h2)
  · intro _ _ _ _
    exact Nat.mul_le_mul_right _ (by omega)

end GenA2

end RS

end Refined

end LinearQuerySynthesis
