import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Gen4

set_option autoImplicit false

/-!
With `Q = n + p + 1`, `v = vA2 n p`, `X = cB (Zi + 16 + Zs)`, `O = opC Zs` (small operation) and `Ob = opC Zb` (big
operation): `X ≤ 2148770 v² cB Zi` (`X_le`), `O ≤ 1124864000 v³` (`O_le`), `Ob ≤ 64 (KzB + 4)³ Q³` (`Ob_le`); one
entry costs at most `125000 (ops + 1) Q · O · X` at the small width (`entS_le`: the level with `J ≤ 180 n` rounds
of the schedule, two loops over at most `L + 2 ≤ 100 Q` rounds), plus its value (`BdG_ge` here; the
full writer bound `totC_le` is proved downstream in `W1ge/Cost2.lean`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ge

open Exec Gen Gen.AE Gen.PrmC SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin W1jB W1gd

theorem Zop (Z : ℕ) : Z ≤ AE.opC Z ∧ cB Z ≤ AE.opC Z ∧ 1 ≤ AE.opC Z := by
  have h1 := le_cB Z
  have h2 : cB Z ≤ cB (Z + 1) := cB_mono (by omega)
  have h3 : AE.opC Z = 4 * (Z + 2) * cB (Z + 1) := rfl
  have h4 : cB (Z + 1) ≤ 4 * (Z + 2) * cB (Z + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem OX_facts (Z Zx : ℕ) : AE.opC Z ≤ AE.opC Z * cB Zx ∧ cB Zx ≤ AE.opC Z * cB Zx ∧
    1 ≤ AE.opC Z * cB Zx := by
  obtain ⟨-, -, o3⟩ := Zop Z
  have x2 := (le_cB Zx).2
  exact ⟨Nat.le_mul_of_pos_right _ (by omega), Nat.le_mul_of_pos_left _ (by omega),
    Nat.one_le_iff_ne_zero.2 (by positivity)⟩

theorem pwXc_le (n Jv Z Zx : ℕ) : pwXc n Jv Z Zx Z ≤ (24 + 11 * n + 51 * Jv) * (AE.opC Z * cB Zx) := by
  obtain ⟨o1, o2, o3⟩ := Zop Z
  have x1 := (le_cB Zx).1
  obtain ⟨p1, p2, p3⟩ := OX_facts Z Zx
  have e1 : 2 * (8 * AE.opC Z * cB Zx) = 16 * (AE.opC Z * cB Zx) := by ring
  have e2 : (24 + 11 * n + 51 * Jv) * (AE.opC Z * cB Zx) =
      24 * (AE.opC Z * cB Zx) + 11 * (n * (AE.opC Z * cB Zx)) + 51 * (Jv * (AE.opC Z * cB Zx)) := by ring
  unfold pwXc
  rw [e1, e2]
  generalize AE.opC Z * cB Zx = P at *
  have a1 : cB Z + 3 * (Zx + Z + 1) + cB Z ≤ 11 * P := by omega
  have a2 : 6 * cB Z + 15 * (Zx + Z + 1) ≤ 51 * P := by omega
  have b1 : n * (cB Z + 3 * (Zx + Z + 1) + cB Z) ≤ 11 * (n * P) := by
    calc _ ≤ n * (11 * P) := Nat.mul_le_mul_left _ a1
      _ = _ := by ring
  have b2 : Jv * (6 * cB Z + 15 * (Zx + Z + 1)) ≤ 51 * (Jv * P) := by
    calc _ ≤ Jv * (51 * P) := Nat.mul_le_mul_left _ a2
      _ = _ := by ring
  omega

theorem rsC_le (k Z Zx : ℕ) : rsC k Z Zx ≤ (20 + 481 * k) * (AE.opC Z * cB Zx) := by
  have x1 := (le_cB Zx).1
  obtain ⟨p1, p2, p3⟩ := OX_facts Z Zx
  have hops : opsR = 60 := opsR_eq
  have e1 : 2 * (8 * AE.opC Z * cB Zx) = 16 * (AE.opC Z * cB Zx) := by ring
  have e2 : 8 * opsR * AE.opC Z * cB Zx = 480 * (AE.opC Z * cB Zx) := by rw [hops]; ring
  have e3 : (20 + 481 * k) * (AE.opC Z * cB Zx) = 20 * (AE.opC Z * cB Zx) + 481 * (k * (AE.opC Z * cB Zx)) := by
    ring
  unfold rsC
  rw [e1, e2, e3]
  generalize AE.opC Z * cB Zx = P at *
  have b1 : k * (cB Zx + 480 * P) ≤ 481 * (k * P) := by
    calc _ ≤ k * (481 * P) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  omega

theorem levC_le (eI : AE) (n p Zx : ℕ) :
    levC eI n p Zx ≤ (8 * eI.ops + 256 + 33 * n + 153 * Prm.J n) * (AE.opC (Zs n p) * cB Zx) := by
  have h := pwXc_le n (Prm.J n) (Zs n p) Zx
  have hu : AE.opsL uE = 6 := by decide
  have ha : AE.opsL amE = 2 := by decide
  unfold levC
  rw [hu, ha]
  have e : 8 * (eI.ops + 1) * AE.opC (Zs n p) * cB Zx + 8 * (6 + 3) * AE.opC (Zs n p) * cB Zx +
      3 * pwXc n (Prm.J n) (Zs n p) Zx (Zs n p) + 8 * (2 + 11) * AE.opC (Zs n p) * cB Zx =
      (8 * eI.ops + 184) * (AE.opC (Zs n p) * cB Zx) + 3 * pwXc n (Prm.J n) (Zs n p) Zx (Zs n p) := by ring
  have e2 : (8 * eI.ops + 256 + 33 * n + 153 * Prm.J n) * (AE.opC (Zs n p) * cB Zx) =
      (8 * eI.ops + 184) * (AE.opC (Zs n p) * cB Zx) + 3 * ((24 + 11 * n + 51 * Prm.J n) *
        (AE.opC (Zs n p) * cB Zx)) := by ring
  rw [e, e2]
  omega

theorem ordC_le (eJ : AE) (n p Zx : ℕ) :
    ordC eJ n p Zx ≤ (8 * eJ.ops + 136 + 962 * (Prm.L n p + 1)) * (AE.opC (Zs n p) * cB Zx) := by
  have h := rsC_le (Prm.L n p + 1) (Zs n p) Zx
  have hl : lp1E.ops = 6 := by decide
  have hc : cpyE.ops = 0 := rfl
  have h0 : AE.opsL [AE.lit 0, AE.lit 0] = 0 := rfl
  have h2 : ([AE.lit 0, AE.lit 0] : List AE).length = 2 := rfl
  unfold ordC
  rw [hl, hc, h0, h2]
  have e : 8 * (eJ.ops + 1) * AE.opC (Zs n p) * cB Zx + 8 * (0 + 2) * AE.opC (Zs n p) * cB Zx +
      8 * (6 + 1) * AE.opC (Zs n p) * cB Zx + rsC (Prm.L n p + 1) (Zs n p) Zx +
      8 * (0 + 1) * AE.opC (Zs n p) * cB Zx + rsC (Prm.L n p + 1) (Zs n p) Zx +
      8 * (0 + 1) * AE.opC (Zs n p) * cB Zx =
      (8 * eJ.ops + 96) * (AE.opC (Zs n p) * cB Zx) + 2 * rsC (Prm.L n p + 1) (Zs n p) Zx := by ring
  have e2 : (8 * eJ.ops + 136 + 962 * (Prm.L n p + 1)) * (AE.opC (Zs n p) * cB Zx) =
      (8 * eJ.ops + 96) * (AE.opC (Zs n p) * cB Zx) + 2 * ((20 + 481 * (Prm.L n p + 1)) *
        (AE.opC (Zs n p) * cB Zx)) := by ring
  rw [e, e2]
  omega

theorem L_le100 (n p : ℕ) : Prm.L n p + 2 ≤ 100 * (n + p + 1) := by
  have hJ := Prm.J_le n
  have hc := clog_le_self' (Prm.J n)
  unfold Prm.L Prm.cJ; omega

/-- **One entry at the small width.** -/
theorem entS_le (eI eJ eUpd : AE) (n p Zx : ℕ) :
    levC eI n p Zx + ordC eJ n p Zx + 8 * (eUpd.ops + 1) * AE.opC (Zs n p) * cB Zx ≤
      125000 * ((eI.ops + eJ.ops + eUpd.ops + 1) * (n + p + 1)) * (AE.opC (Zs n p) * cB Zx) := by
  have h1 := levC_le eI n p Zx
  have h2 := ordC_le eJ n p Zx
  have hJ := Prm.J_le n
  have hL := L_le100 n p
  have e : 8 * (eUpd.ops + 1) * AE.opC (Zs n p) * cB Zx = (8 * eUpd.ops + 8) * (AE.opC (Zs n p) * cB Zx) := by
    ring
  rw [e]
  have hc : (8 * eI.ops + 256 + 33 * n + 153 * Prm.J n) + (8 * eJ.ops + 136 + 962 * (Prm.L n p + 1)) +
      (8 * eUpd.ops + 8) ≤ 125000 * ((eI.ops + eJ.ops + eUpd.ops + 1) * (n + p + 1)) := by
    have : (eI.ops + eJ.ops + eUpd.ops + 1) * 1 ≤ (eI.ops + eJ.ops + eUpd.ops + 1) * (n + p + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have : 1 * (n + p + 1) ≤ (eI.ops + eJ.ops + eUpd.ops + 1) * (n + p + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have := Nat.mul_le_mul_right (AE.opC (Zs n p) * cB Zx) hc
  rw [Nat.add_mul, Nat.add_mul] at this
  omega

/-! ### The scales -/

theorem X_le (n p Zi : ℕ) : cB (Zi + 16 + Zs n p) ≤ 2148770 * (vA2 n p ^ 2 * cB Zi) := by
  have h1 := _root_.LinearQuerySynthesis.IBC.W1gb.cB_add (Zi + 16) (Zs n p)
  have h2 : cB (Zi + 16) ≤ 1089 * cB Zi := by
    unfold cB
    have : 2 * (Zi + 16) + 1 ≤ 33 * (2 * Zi + 1) := by omega
    calc 4 * (2 * (Zi + 16) + 1) ^ 2 ≤ 4 * (33 * (2 * Zi + 1)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this 2)
      _ = 1089 * (4 * (2 * Zi + 1) ^ 2) := by ring
  have h3 := cB_le_sq (Zs n p)
  have hV := V_ge n p
  have h4 : Zs n p + 1 ≤ 259 * vA2 n p := by unfold Zs; omega
  have h5 : (Zs n p + 1) ^ 2 ≤ 67081 * vA2 n p ^ 2 := by
    calc (Zs n p + 1) ^ 2 ≤ (259 * vA2 n p) ^ 2 := Nat.pow_le_pow_left h4 2
      _ = 67081 * vA2 n p ^ 2 := by ring
  have hc := (le_cB Zi).2
  have h6 : cB Zi ≤ vA2 n p ^ 2 * cB Zi := Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0 < vA2 n p) 2)
  have h7 : vA2 n p ^ 2 ≤ vA2 n p ^ 2 * cB Zi := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem O_le (n p : ℕ) : AE.opC (Zs n p) ≤ 1124864000 * vA2 n p ^ 3 := by
  have hV := V_ge n p
  have h := opC_le (Z := Zs n p) (Kz := 256) (Q := vA2 n p) (by unfold Zs; omega)
  calc AE.opC (Zs n p) ≤ 64 * ((256 + 4) ^ 3 * vA2 n p ^ 3) := h
    _ = 1124864000 * vA2 n p ^ 3 := by ring

theorem Ob_le (n p : ℕ) : AE.opC (Zb n p) ≤ 64 * (KzB + 4) ^ 3 * (n + p + 1) ^ 3 := by
  have h := opC_le (Z := Zb n p) (Kz := KzB) (Q := n + p + 1) (by rw [Zb_eq]; nlinarith)
  calc AE.opC (Zb n p) ≤ 64 * ((KzB + 4) ^ 3 * (n + p + 1) ^ 3) := h
    _ = _ := by ring

theorem BdG_ge (n p : ℕ) : (n + 1) * (n + p + 1) ^ 2 * vA2 n p ^ 5 ≤ BdG n p ∧
    (n + 1) * (n + p + 1) ^ 3 * vA2 n p ^ 2 ≤ BdG n p := by
  have hV : 1 ≤ vA2 n p := by have := V_ge n p; omega
  unfold BdG
  constructor
  · have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : n + 1 ≤ (n + 1) ^ 12 := Nat.le_self_pow (by norm_num) _
    have h3 : vA2 n p ^ 5 ≤ vA2 n p ^ 6 := Nat.pow_le_pow_right hV (by norm_num)
    have : (n + 1) * (n + p + 1) ^ 2 * vA2 n p ^ 5 ≤ 2 ^ n * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 6 := by
      calc (n + 1) * (n + p + 1) ^ 2 * vA2 n p ^ 5 = 1 * (n + 1) * (n + p + 1) ^ 2 * vA2 n p ^ 5 := by ring
        _ ≤ 2 ^ n * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 6 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)) h3
    omega
  · have h2 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have : (n + 1) * (n + p + 1) ^ 3 * vA2 n p ^ 2 ≤ (n + 1) ^ 3 * (n + p + 1) ^ 3 * vA2 n p ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
    omega

end W1ge

end IBC

end LinearQuerySynthesis
