import LinearQuerySynthesis.Consistency.Generation.Camp.W1t.ObRBX
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.EnvRBb
import LinearQuerySynthesis.Refined.LinW
import LinearQuerySynthesis.Gen.ParamBnd
import LinearQuerySynthesis.Refined.GateCount

set_option autoImplicit false

/-! # The bounds of the cut environment `envWRBb` that the operation count reads -/

namespace LinearQuerySynthesis

namespace Refined

namespace WRowBT

open SLC SLC.WExp Gen RT XC

section Env

variable (n p r : ℕ)

/-- A bound of table `t` of the cut environment from a bound of its entries on the range it keeps. -/
theorem envWRBb_tnB_le {t B : ℕ} (h : ∀ y < tnRng n p r t, tnR n p r t y ≤ B) :
    (envWRBb n p r).tnB t ≤ B := by
  show lmax ((List.range (tnRng n p r t)).map (tnRb n p r t)) ≤ B
  apply lmax_le
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have hy' := List.mem_range.1 hy
  rw [tnRb_eq n p r hy']
  exact h y hy'

/-- A bound of a level table (`10 ≤ t < 98`) from a bound of its entries at the levels `y < J`. -/
theorem envWRBb_lv_le {t B : ℕ} (h1 : 10 ≤ t) (h2 : t < 98) (h : ∀ y < Prm.J n, tnN n p r t y ≤ B) :
    (envWRBb n p r).tnB t ≤ B := by
  apply envWRBb_tnB_le
  intro y hy
  rw [tnRng_lv n p r h1 h2] at hy
  have e : tnR n p r t y = tnN n p r t y := by
    unfold tnR
    rw [ite_eq_right (show ¬t = 0 by omega), ite_eq_right (show ¬t = 1 by omega), ite_eq_right (show ¬t = 2 by omega),
      ite_eq_right (show ¬t = 3 by omega), ite_eq_right (show ¬t = 4 by omega)]
  rw [e]
  exact h y hy

theorem en1 : (envWRBb n p r).en 1 = Prm.J n := rfl
theorem en3 : (envWRBb n p r).en 3 = Prm.K₁ n p := rfl
theorem en8 : (envWRBb n p r).en 8 = Prm.qQ n p := rfl

/-! ### The decoder's bounds -/

theorem tnB11 : (envWRBb n p r).tnB 11 ≤ 2 ^ n :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun y _ => by
    show Prm.s n (y + 1) ≤ 2 ^ n
    exact AsmT.s_le_top n (y + 1)

theorem tnB12 : (envWRBb n p r).tnB 12 ≤ Prm.L n p :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun _ _ => le_refl _

theorem tnB13 : (envWRBb n p r).tnB 13 ≤ fieldDeg n :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun _ _ => le_refl _

theorem tnB17 : (envWRBb n p r).tnB 17 ≤ Prm.L n p * fieldDeg n :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun _ _ => le_refl _

/-- The numbers of rows of the decoders are at most `min (2^n) L`. -/
theorem tnB3 : (envWRBb n p r).tnB 3 ≤ min (2 ^ n) (Prm.L n p) :=
  envWRBb_tnB_le n p r fun y _ => by
    show min (Dl n p r (y / (Prm.L n p + 2))).s ((Dl n p r (y / (Prm.L n p + 2))).L / 2 ^ (y % (Prm.L n p + 2)))
      ≤ min (2 ^ n) (Prm.L n p)
    exact min_le_min (AsmT.s_le_top n _) (Nat.div_le_self _ _)

/-! ### The row template's bounds -/

theorem tnB22 : (envWRBb n p r).tnB 22 ≤ 2 ^ n :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun y _ => by
    show Prm.s n (y + 1) ≤ 2 ^ n
    exact AsmT.s_le_top n (y + 1)

theorem tnB23 : (envWRBb n p r).tnB 23 ≤ Prm.L n p :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun _ _ => le_refl _

theorem tnB24 : (envWRBb n p r).tnB 24 ≤ Prm.qQ n p :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun _ _ => le_refl _

theorem tnB26 : (envWRBb n p r).tnB 26 ≤ Prm.K₁ n p :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun _ _ => le_refl _

theorem tnB27 : (envWRBb n p r).tnB 27 ≤ WireC.K2w n p r :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun _ _ => le_refl _

theorem tnB28 : (envWRBb n p r).tnB 28 ≤ Prm.Kh n p :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun _ _ => le_refl _

theorem tnB29 : (envWRBb n p r).tnB 29 ≤ 1 :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun _ _ => le_refl _

/-- The row-word block's `X = k + s + L`. -/
theorem tnB35 : (envWRBb n p r).tnB 35 ≤ 2 ^ n + Prm.L n p :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun y hy => by
    show AddrR.kL n y + AddrR.sL n y + Prm.L n p ≤ 2 ^ n + Prm.L n p
    have := AddrR.kL_le n hy
    omega

/-- The row-word block's number of words before the gate blocks, `n_Pre = 26 + L + 4 X`. -/
theorem tnB40 : (envWRBb n p r).tnB 40 ≤ 26 + Prm.L n p + 4 * (2 ^ n + Prm.L n p) :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun y hy => by
    show 15 + Prm.L n p + 2 * (AddrR.kL n y + AddrR.sL n y + Prm.L n p + 1) +
      2 * (AddrR.kL n y + AddrR.sL n y + Prm.L n p) + 9 ≤ 26 + Prm.L n p + 4 * (2 ^ n + Prm.L n p)
    have := AddrR.kL_le n hy
    omega

/-! ### The coefficient blocks' bounds -/

theorem tnB71 : (envWRBb n p r).tnB 71 ≤ Prm.qQ n p :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun _ _ => le_refl _
theorem tnB72 : (envWRBb n p r).tnB 72 ≤ r :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun _ _ => le_refl _
theorem tnB73 : (envWRBb n p r).tnB 73 ≤ Prm.bB n p :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun _ _ => le_refl _
theorem tnB74 : (envWRBb n p r).tnB 74 ≤ Prm.Kh n p :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun _ _ => le_refl _
theorem tnB81 : (envWRBb n p r).tnB 81 ≤ Prm.qQ n p :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun _ _ => le_refl _
theorem tnB82 : (envWRBb n p r).tnB 82 ≤ r :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun _ _ => le_refl _
theorem tnB83 : (envWRBb n p r).tnB 83 ≤ Prm.bB n p :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun _ _ => le_refl _
theorem tnB84 : (envWRBb n p r).tnB 84 ≤ Prm.Kh n p :=
  envWRBb_lv_le n p r (by norm_num) (by norm_num) fun _ _ => le_refl _

end Env

/-! ### The parameters against `n + p + 1` and `2^n` -/

section Params

variable (n p : ℕ)

theorem rCh_leP : RS.rCh n p ≤ 127 * (n + p + 1) := by have := RS.rCh_le n p; omega

theorem K2w_leP : WireC.K2w n p (RS.rCh n p) ≤ 66044 * (n + p + 1) := by
  have h1 := WireC.K2w_le n p (RS.rCh n p)
  have h2 := rCh_leP n p
  have h3 : WireM.V n p (RS.rCh n p) = GateX.U n p + RS.rCh n p := rfl
  unfold GateX.U at h3
  omega

/-- `J (m + 1)^4 ≤ 1382400 · 2^n` (`m = fieldDeg n`): the levels and the field products fit in `2^n`. -/
theorem J_m4_le : Prm.J n * (fieldDeg n + 1) ^ 4 ≤ 1382400 * 2 ^ n := by
  have hJ := Prm.J_le n
  have hm : fieldDeg n + 1 ≤ n + 2 := by unfold fieldDeg; omega
  have h5 := GateX.pow_le_two_pow 5 (n + 1)
  have hf : (Nat.factorial 5 * 2 ^ 5) * 2 ^ (n + 1) = 7680 * 2 ^ n := by
    rw [pow_succ]; norm_num [Nat.factorial]; ring
  rw [hf] at h5
  have e : n + 1 + 1 = n + 2 := rfl
  rw [e] at h5
  calc Prm.J n * (fieldDeg n + 1) ^ 4 ≤ (180 * n) * (n + 2) ^ 4 := by gcongr
    _ ≤ 180 * (n + 2) ^ 5 := by
      have : n * (n + 2) ^ 4 ≤ (n + 2) * (n + 2) ^ 4 := Nat.mul_le_mul_right _ (by omega)
      calc 180 * n * (n + 2) ^ 4 = 180 * (n * (n + 2) ^ 4) := by ring
        _ ≤ 180 * ((n + 2) * (n + 2) ^ 4) := by omega
        _ = 180 * (n + 2) ^ 5 := by ring
    _ ≤ 180 * (7680 * 2 ^ n) := by omega
    _ = 1382400 * 2 ^ n := by ring

end Params

end WRowBT

end Refined

end LinearQuerySynthesis
