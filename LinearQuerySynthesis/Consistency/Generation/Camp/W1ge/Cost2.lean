import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Cost

set_option autoImplicit false

/-!
The time `totC` of the writer at the index width `Zi + 16 + Zs n p` is at most `KT · BdG n p · cB Zi`,
`KT = 10^50`, whenever `M ≤ L + 2`, `M = 1` for a value at the big width, and the five expressions have at most
`4000` operations together.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ge

open Exec Gen Gen.AE Gen.PrmC SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin W1jB W1gd

/-- The constant of the time. -/
def KT : ℕ := 10 ^ 50

theorem totC_le (eLen eI eJ eV eUpd : AE) (big : Bool) (M : ℕ → ℕ → ℕ)
    (hM2 : ∀ n p, M n p ≤ Prm.L n p + 2) (hMb : big = true → ∀ n p, M n p = 1)
    (hops : eLen.ops + eI.ops + eJ.ops + eV.ops + eUpd.ops ≤ 4000) (n p Zi : ℕ) :
    totC eLen eI eJ eV eUpd big (M n p) n p (Zi + 16 + Zs n p) ≤ KT * BdG n p * cB Zi := by
  obtain ⟨hOX1, hOX2, hOX3⟩ := OX_facts (Zs n p) (Zi + 16 + Zs n p)
  obtain ⟨zb1, zb2, zb3⟩ := Zop (Zb n p)
  obtain ⟨zs1, zs2, zs3⟩ := Zop (Zs n p)
  have hZxX : Zi + 16 + Zs n p ≤ cB (Zi + 16 + Zs n p) := (le_cB _).1
  set Q := n + p + 1 with hQ
  set V := vA2 n p with hVd
  set c := cB Zi with hc
  set Zx := Zi + 16 + Zs n p with hZx
  set X := cB Zx with hXd
  set O := AE.opC (Zs n p) with hOd
  set Ob := AE.opC (Zb n p) with hObd
  have hV1 : 1 ≤ V := by have := V_ge n p; omega
  have hQ1 : 1 ≤ Q := by omega
  have hc4 : 4 ≤ c := (le_cB Zi).2
  have hX : X ≤ 2148770 * (V ^ 2 * c) := X_le n p Zi
  have hO : O ≤ 1124864000 * V ^ 3 := O_le n p
  have hOb : Ob ≤ 64 * (KzB + 4) ^ 3 * Q ^ 3 := Ob_le n p
  set U1 := (n + 1) * Q ^ 2 * V ^ 5 with hU1d
  set U2 := (n + 1) * Q ^ 3 * V ^ 2 with hU2d
  obtain ⟨hB1, hB2⟩ := BdG_ge n p
  -- the two units
  have hP : O * X ≤ (1124864000 * 2148770) * (U1 * c) := by
    have h1 : O * X ≤ (1124864000 * V ^ 3) * (2148770 * (V ^ 2 * c)) := Nat.mul_le_mul hO hX
    have h2 : V ^ 5 ≤ U1 := by
      have : 1 ≤ (n + 1) * Q ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc V ^ 5 = 1 * V ^ 5 := by ring
        _ ≤ U1 := Nat.mul_le_mul_right _ this
    calc O * X ≤ (1124864000 * V ^ 3) * (2148770 * (V ^ 2 * c)) := h1
      _ = (1124864000 * 2148770) * (V ^ 5 * c) := by ring
      _ ≤ (1124864000 * 2148770) * (U1 * c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
  have hQP : (n + 1) * Q ^ 2 * (O * X) ≤ (1124864000 * 2148770) * (U1 * c) * ((n + 1) * Q ^ 2) := by
    calc (n + 1) * Q ^ 2 * (O * X) ≤ (n + 1) * Q ^ 2 * ((1124864000 * V ^ 3) * (2148770 * (V ^ 2 * c))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hO hX)
      _ = (1124864000 * 2148770) * (U1 * c) := by rw [hU1d]; ring
      _ ≤ (1124864000 * 2148770) * (U1 * c) * ((n + 1) * Q ^ 2) :=
          Nat.le_mul_of_pos_right _ (Nat.one_le_iff_ne_zero.2 (by positivity))
  have hQP' : (n + 1) * Q ^ 2 * (O * X) ≤ (1124864000 * 2148770) * (U1 * c) := by
    calc (n + 1) * Q ^ 2 * (O * X) ≤ (n + 1) * Q ^ 2 * ((1124864000 * V ^ 3) * (2148770 * (V ^ 2 * c))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hO hX)
      _ = (1124864000 * 2148770) * (U1 * c) := by rw [hU1d]; ring
  have hObX : Ob * X ≤ 64 * (KzB + 4) ^ 3 * 2148770 * (Q ^ 3 * V ^ 2 * c) := by
    calc Ob * X ≤ (64 * (KzB + 4) ^ 3 * Q ^ 3) * (2148770 * (V ^ 2 * c)) := Nat.mul_le_mul hOb hX
      _ = _ := by ring
  have hU2c : Q ^ 3 * V ^ 2 * c ≤ U2 * c := by
    refine Nat.mul_le_mul_right _ ?_
    calc Q ^ 3 * V ^ 2 = 1 * Q ^ 3 * V ^ 2 := by ring
      _ ≤ U2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hKz : 64 * (KzB + 4) ^ 3 * 2148770 ≤ 10 ^ 37 := by unfold KzB; norm_num
  have hObU : Ob * X ≤ 10 ^ 37 * (U2 * c) :=
    hObX.trans (Nat.mul_le_mul hKz hU2c)
  have hPU : O * X ≤ 10 ^ 19 * (U1 * c) := hP.trans (Nat.mul_le_mul_right _ (by norm_num))
  -- the setup
  have A1 : 1000000 * (KzB + 4) ^ 2 * Q ^ 3 * X ≤ 10 ^ 32 * (U2 * c) := by
    calc 1000000 * (KzB + 4) ^ 2 * Q ^ 3 * X = (1000000 * (KzB + 4) ^ 2) * (Q ^ 3 * X) := by ring
      _ ≤ (1000000 * (KzB + 4) ^ 2) * (Q ^ 3 * (2148770 * (V ^ 2 * c))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hX)
      _ = (1000000 * (KzB + 4) ^ 2 * 2148770) * (Q ^ 3 * V ^ 2 * c) := by ring
      _ ≤ 10 ^ 32 * (U2 * c) := Nat.mul_le_mul (by unfold KzB; norm_num) hU2c
  have hzs : zsE.ops = 7 := by decide
  have hge : AE.opsL gE = 172 := by decide
  have hgl : gE.length = 5 := rfl
  have ha0 : (AE.atom 0).ops = 0 := rfl
  have A2 : 8 * (zsE.ops + 1) * Ob * X ≤ 64 * (10 ^ 37 * (U2 * c)) := by
    rw [hzs]
    calc 8 * (7 + 1) * Ob * X = 64 * (Ob * X) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hObU
  have A3 : 8 * (AE.opsL gE + gE.length) * O * X ≤ 1416 * (10 ^ 19 * (U1 * c)) := by
    rw [hge, hgl]
    calc 8 * (172 + 5) * O * X = 1416 * (O * X) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hPU
  have A4 : 8 * (eLen.ops + 1) * Ob * X ≤ 32008 * (10 ^ 37 * (U2 * c)) := by
    calc 8 * (eLen.ops + 1) * Ob * X = (8 * (eLen.ops + 1)) * (Ob * X) := by ring
      _ ≤ 32008 * (10 ^ 37 * (U2 * c)) := Nat.mul_le_mul (by omega) hObU
  have A5 : 8 * ((AE.atom 0).ops + 1) * O * X ≤ 8 * (10 ^ 19 * (U1 * c)) := by
    rw [ha0]
    calc 8 * (0 + 1) * O * X = 8 * (O * X) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hPU
  have A6 : 3 * Zx + 4 ≤ 7 * (10 ^ 19 * (U1 * c)) := by
    have : 3 * Zx + 4 ≤ 7 * (O * X) := by omega
    exact this.trans (Nat.mul_le_mul_left _ hPU)
  -- the entries
  have hS := entS_le eI eJ eUpd n p Zx
  have hJn := Prm.J_le n
  have hL := L_le100 n p
  have hMle := hM2 n p
  have hlen : Prm.J n * M n p ≤ 18000 * ((n + 1) * Q) := by
    calc Prm.J n * M n p ≤ (180 * (n + 1)) * (100 * Q) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hSops : eI.ops + eJ.ops + eUpd.ops + 1 ≤ 4001 := by omega
  have hEnt : levC eI n p Zx + ordC eJ n p Zx + 8 * (eUpd.ops + 1) * O * X ≤ 500125000 * (Q * (O * X)) := by
    refine hS.trans ?_
    calc 125000 * ((eI.ops + eJ.ops + eUpd.ops + 1) * Q) * (O * X) =
          125000 * (eI.ops + eJ.ops + eUpd.ops + 1) * (Q * (O * X)) := by ring
      _ ≤ 125000 * 4001 * (Q * (O * X)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hSops)
      _ = _ := by norm_num
  have hQOX : O * X ≤ Q * (O * X) := Nat.le_mul_of_pos_left _ (by omega)
  have A7 : Prm.J n * M n p * (3 * X + entC eI eJ eV eUpd big n p Zx + 10 * Zx + 2 * Zv big n p + 8) ≤
      10 ^ 39 * (U1 * c) + 10 ^ 49 * (U2 * c) := by
    unfold entC
    cases big with
    | false =>
      have hZv : Zv false n p = Zs n p := rfl
      rw [hZv]
      have hpe : 3 * X + (levC eI n p Zx + ordC eJ n p Zx + 8 * (eV.ops + 1) * O * X + 8 * (eUpd.ops + 1) * O * X) +
          10 * Zx + 2 * Zs n p + 8 ≤ 500200000 * (Q * (O * X)) := by
        have h1 : 8 * (eV.ops + 1) * O * X ≤ 32008 * (O * X) := by
          calc 8 * (eV.ops + 1) * O * X = (8 * (eV.ops + 1)) * (O * X) := by ring
            _ ≤ 32008 * (O * X) := Nat.mul_le_mul_right _ (by omega)
        omega
      calc Prm.J n * M n p * (3 * X + (levC eI n p Zx + ordC eJ n p Zx + 8 * (eV.ops + 1) * O * X +
            8 * (eUpd.ops + 1) * O * X) + 10 * Zx + 2 * Zs n p + 8) ≤
            (18000 * ((n + 1) * Q)) * (500200000 * (Q * (O * X))) := Nat.mul_le_mul hlen hpe
        _ = 18000 * 500200000 * ((n + 1) * Q ^ 2 * (O * X)) := by ring
        _ ≤ 18000 * 500200000 * ((1124864000 * 2148770) * (U1 * c)) := Nat.mul_le_mul_left _ hQP'
        _ ≤ 10 ^ 39 * (U1 * c) := by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ _ := Nat.le_add_right _ _
    | true =>
      have hM1 : M n p = 1 := hMb rfl n p
      have hZv : Zv true n p = Zb n p := rfl
      rw [hZv, hM1, Nat.mul_one]
      have hpe1 : 3 * X + (levC eI n p Zx + ordC eJ n p Zx + 8 * (eUpd.ops + 1) * O * X) + 10 * Zx + 8 ≤
          500200000 * (Q * (O * X)) := by omega
      have hpe2 : 8 * (eV.ops + 1) * AE.opC (Zb n p) * X + 2 * Zb n p ≤ 32010 * (Ob * X) := by
        have h1 : 8 * (eV.ops + 1) * AE.opC (Zb n p) * X ≤ 32008 * (Ob * X) := by
          calc 8 * (eV.ops + 1) * AE.opC (Zb n p) * X = (8 * (eV.ops + 1)) * (Ob * X) := by ring
            _ ≤ 32008 * (Ob * X) := Nat.mul_le_mul_right _ (by omega)
        have h2 : Zb n p ≤ Ob * X := zb1.trans (Nat.le_mul_of_pos_right _ (by omega))
        omega
      have hJ1 : Prm.J n ≤ 180 * (n + 1) := by omega
      have e : 3 * X + (levC eI n p Zx + ordC eJ n p Zx + 8 * (eV.ops + 1) * AE.opC (Zb n p) * X +
          8 * (eUpd.ops + 1) * O * X) + 10 * Zx + 2 * Zb n p + 8 =
          (3 * X + (levC eI n p Zx + ordC eJ n p Zx + 8 * (eUpd.ops + 1) * O * X) + 10 * Zx + 8) +
          (8 * (eV.ops + 1) * AE.opC (Zb n p) * X + 2 * Zb n p) := by ring
      rw [e, Nat.mul_add]
      have b1 : Prm.J n * (3 * X + (levC eI n p Zx + ordC eJ n p Zx + 8 * (eUpd.ops + 1) * O * X) + 10 * Zx + 8) ≤
          10 ^ 39 * (U1 * c) := by
        calc _ ≤ (180 * (n + 1)) * (500200000 * (Q * (O * X))) := Nat.mul_le_mul hJ1 hpe1
          _ = 180 * 500200000 * ((n + 1) * Q * (O * X)) := by ring
          _ ≤ 180 * 500200000 * ((n + 1) * Q ^ 2 * (O * X)) := by
              refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
              exact Nat.le_self_pow (by norm_num) Q
          _ ≤ 180 * 500200000 * ((1124864000 * 2148770) * (U1 * c)) := Nat.mul_le_mul_left _ hQP'
          _ ≤ 10 ^ 39 * (U1 * c) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
      have b2 : Prm.J n * (8 * (eV.ops + 1) * AE.opC (Zb n p) * X + 2 * Zb n p) ≤ 10 ^ 49 * (U2 * c) := by
        have hObX' : (n + 1) * (Ob * X) ≤ 64 * (KzB + 4) ^ 3 * 2148770 * (U2 * c) := by
          calc (n + 1) * (Ob * X) ≤ (n + 1) * ((64 * (KzB + 4) ^ 3 * Q ^ 3) * (2148770 * (V ^ 2 * c))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hOb hX)
            _ = 64 * (KzB + 4) ^ 3 * 2148770 * (U2 * c) := by rw [hU2d]; ring
        calc _ ≤ (180 * (n + 1)) * (32010 * (Ob * X)) := Nat.mul_le_mul hJ1 hpe2
          _ = 180 * 32010 * ((n + 1) * (Ob * X)) := by ring
          _ ≤ 180 * 32010 * (64 * (KzB + 4) ^ 3 * 2148770 * (U2 * c)) := Nat.mul_le_mul_left _ hObX'
          _ ≤ 10 ^ 49 * (U2 * c) := by
              rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by unfold KzB; norm_num)
      omega
  -- the sum
  have hT : totC eLen eI eJ eV eUpd big (M n p) n p Zx =
      1000000 * (KzB + 4) ^ 2 * Q ^ 3 * X + 8 * (zsE.ops + 1) * Ob * X + 8 * (AE.opsL gE + gE.length) * O * X +
      8 * (eLen.ops + 1) * Ob * X + 8 * ((AE.atom 0).ops + 1) * O * X +
      ((3 * Zx + 4) + Prm.J n * M n p * (3 * X + entC eI eJ eV eUpd big n p Zx + 10 * Zx + 2 * Zv big n p + 8)) :=
    rfl
  rw [hT]
  have hBc1 : U1 * c ≤ BdG n p * c := Nat.mul_le_mul_right _ hB1
  have hBc2 : U2 * c ≤ BdG n p * c := Nat.mul_le_mul_right _ hB2
  have eK : KT * BdG n p * c = 10 ^ 50 * (BdG n p * c) := by unfold KT; ring
  rw [eK]
  omega

end W1ge

end IBC

end LinearQuerySynthesis
