import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.NumsFirst
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.Tab

set_option autoImplicit false

/-!
`qP b g = nsP b g qE; revP (g + 5) …`: the seven numbers of `envQ` into array `g`, the table `n_l(i)`
(the reversed schedule, `nlq_eq`) into array `g + 5` (natural table `1`). **`genQ: W1jB.GenQ`**, constant
`KN + 10^12`; **`revCost_le`**: the table within `10^12 (n + 1)³ cB Zi`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ga

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB

set_option maxHeartbeats 1600000 in
/-- **The reversed schedule within the budget.** -/
theorem revCost_le (n Zi : ℕ) : revCost n (Zi + 12) ≤ 10 ^ 12 * ((n + 1) ^ 3 * cB Zi) := by
  set X := cB Zi with hX
  have hX4 : 4 ≤ X := by rw [hX]; exact cB_ge Zi
  have hZj : Zi + 12 ≤ 4 * X := by rw [hX]; unfold cB; nlinarith
  have hcBZj : cB (Zi + 12) ≤ 625 * X := by rw [hX]; unfold cB; nlinarith
  have hcBn : cB (n + 10) ≤ 4 * 21 ^ 2 * (n + 1) ^ 2 := cB_le_sq _ (by omega)
  have hJ := Prm.J_le n
  have hadd : cB (Zi + 12 + n + 10) ≤ cB (Zi + 12) * cB (n + 10) := by
    rw [show Zi + 12 + n + 10 = Zi + 12 + (n + 10) by omega]; exact cB_add_le _ _
  have hm : cB (Zi + 12) * cB (n + 10) ≤ (625 * X) * (4 * 21 ^ 2 * (n + 1) ^ 2) := Nat.mul_le_mul hcBZj hcBn
  have h1 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have Q2 : (n + 1) ^ 2 * X ≤ (n + 1) ^ 3 * X := Nat.mul_le_mul_right _ h1
  have Q1 : (n + 1) * X ≤ (n + 1) ^ 2 * X := Nat.mul_le_mul_right _ h2
  have Q0 : 1 * X ≤ (n + 1) * X := Nat.mul_le_mul_right _ (by omega)
  have Qn : (n + 1) * 1 ≤ (n + 1) * X := Nat.mul_le_mul_left _ (by omega)
  have Qc : (n + 1) ^ 2 * 1 ≤ (n + 1) ^ 2 * X := Nat.mul_le_mul_left _ (by omega)
  -- one entry
  have s1 : revStep n (Zi + 12) ≤ 100000 * ((n + 1) ^ 2 * X) := by
    unfold revStep; omega
  have s2 : cB (Zi + 12 + n + 10) + revStep n (Zi + 12) ≤ 2000000 * ((n + 1) ^ 2 * X) := by
    have : (625 * X) * (4 * 21 ^ 2 * (n + 1) ^ 2) = 1102500 * ((n + 1) ^ 2 * X) := by ring
    omega
  have s3 : Prm.J n * (cB (Zi + 12 + n + 10) + revStep n (Zi + 12)) ≤ 360000000 * ((n + 1) ^ 3 * X) := by
    calc Prm.J n * (cB (Zi + 12 + n + 10) + revStep n (Zi + 12)) ≤ (180 * (n + 1)) * (2000000 * ((n + 1) ^ 2 * X)) :=
          Nat.mul_le_mul (by omega) s2
      _ = 360000000 * ((n + 1) ^ 3 * X) := by ring
  have s4 : n * (cB (n + 10) + 3 * (Zi + 12 + (n + 10) + 1) + cB (n + 10)) ≤ 100000 * ((n + 1) ^ 3 * X) := by
    have : cB (n + 10) + 3 * (Zi + 12 + (n + 10) + 1) + cB (n + 10) ≤ 100000 * ((n + 1) ^ 2 * X) := by omega
    calc n * (cB (n + 10) + 3 * (Zi + 12 + (n + 10) + 1) + cB (n + 10)) ≤ (n + 1) * (100000 * ((n + 1) ^ 2 * X)) :=
          Nat.mul_le_mul (by omega) this
      _ = 100000 * ((n + 1) ^ 3 * X) := by ring
  unfold revCost
  omega

/-- **The program of `envQ`.** -/
def qP (b g : ℕ) : Prog := .seq (nsP b g qE) (revP (g + 5) (b + 20) (b + 21) (b + 22) (b + 23) (b + 24) (b + 2))

/-- **`GenQ`, stronger**: the generator needs no input promise (`EnvGenZB`), constant `KN + 10^12`. -/
theorem genQ_Z : ∀ T, 2 ≤ T → ∀ g, 4 ≤ g → EnvGenZB BdG (fun n p _ => PermQT.envQ n p) g T := by
  intro T hT g _
  refine ⟨fun b _ => qP b g, KN + 10 ^ 12, fun b a Zi hb ha hg hZ n p Uin s hs => ?_⟩
  obtain ⟨h0, h1, -, hz⟩ := hs
  obtain ⟨hbZ, hpw⟩ := pow_room b a Zi hb hZ
  obtain ⟨⟨k1, k2, -, -, kb2, -, -, -, c1, c2, c3⟩, hc⟩ :=
    nsP_ht b g (Zi + 12) (by omega) hbZ (by omega) qE qE_wf qE_mx qE_ops (by decide) n p s h0 h1 s rfl
  set s1 := ((nsP b g qE).run s).val with hs1
  let P : St → Prop := fun t => (∀ j < b, t.reg j = s.reg j) ∧ t.out = s.out ∧ t.reg (b + 2) = Prm.J n ∧
    (∀ i, t.arr g i = s1.arr g i) ∧ ∀ A, A ≠ g → A ≠ g + 5 → t.arr A = s.arr A
  have hP1 : P s1 := ⟨k1, k2, kb2, fun _ => rfl, fun A hA _ => c3 A hA⟩
  obtain ⟨⟨⟨f1, f2, -, f4, f5⟩, f6⟩, rc⟩ := revP_ht (g + 5) (b + 20) (b + 21) (b + 22) (b + 23) (b + 24) (b + 2)
    (Zi + 12) n P (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun t B i v hB ⟨q1, q2, q3, q4, q5⟩ => by
      subst hB
      refine ⟨q1, q2, q3, fun i' => ?_, fun A hA hA5 => ?_⟩
      · rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (by omega), q4]
      · rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hA5, q5 A hA hA5])
    (fun t r v hr ⟨q1, q2, q3, q4, q5⟩ =>
      ⟨fun j hj => by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), q1 j hj], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, q2],
        by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), q3], fun i => by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, q4],
        fun A hA hA5 => by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, q5 A hA hA5]⟩)
    (fun t t' ⟨q1, q2, q3, q4, q5⟩ hr ha ho =>
      ⟨fun j hj => by rw [hr j (by omega) (by omega) (by omega) (by omega), q1 j hj], by rw [ho, q2],
        by rw [hr _ (by omega) (by omega) (by omega) (by omega), q3], fun i => by rw [ha, q4],
        fun A hA hA5 => by rw [ha, q5 A hA hA5]⟩)
    (fun t ⟨q1, _, q3, _, _⟩ => ⟨by rw [q1 0 (by omega), h0], q3⟩)
    s1 ⟨hP1, fun i => by rw [c3 (g + 5) (by omega), hz (g + 5) (by omega) (by omega) i]⟩
  have hval : ((qP b g).run s).val =
      ((revP (g + 5) (b + 20) (b + 21) (b + 22) (b + 23) (b + 24) (b + 2)).run s1).val := rfl
  have hcost : ((qP b g).run s).cost = ((nsP b g qE).run s).cost +
      ((revP (g + 5) (b + 20) (b + 21) (b + 22) (b + 23) (b + 24) (b + 2)).run s1).cost := rfl
  have hz' : ∀ A, A ≠ g → A ≠ g + 5 → g ≤ A → A < g + 2 + 2 * T → ∀ i,
      ((qP b g).run s).val.arr A i = 0 := fun A hA hA5 h1 h2 i => by
    rw [hval, f5 A hA hA5, hz A h1 h2 i]
  beta_reduce
  refine ⟨⟨⟨fun i => ?_, fun i => ?_, fun t ht i => ⟨?_, ?_⟩, fun t ht i => ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [hval, f4 i]
    by_cases hi : i < qE.length
    · rw [c1 i hi, qE_val]; rfl
    · rw [c2 i (by omega), hz g le_rfl (by omega) i]
      show (0 : ℤ) = (((PermQT.prmQ n p).getD i 0 : ℕ) : ℤ)
      rw [List.getD_eq_default _ _ (by rw [← qE_val n p]; simpa using hi)]; rfl
  · rw [hz' (g + 1) (by omega) (by omega) (by omega) (by omega) i]; rfl
  · rw [hz' (g + 2 + 2 * t) (by omega) (by omega) (by omega) (by omega) i]; simp [PermQT.envQ, envG]
  · by_cases ht1 : t = 1
    · subst ht1
      rw [hval, show g + 3 + 2 * 1 = g + 5 by omega, f6 i]
      show _ = ((([[], (List.range (Prm.J n)).map (WireQ.nlq n)] : List (List ℕ)).getD 1 []).getD i 0 : ℤ)
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      by_cases hi : i < Prm.J n
      · rw [ite_eq_left hi, getD_map_range _ _ hi, nlq_eq n i hi]
      · rw [ite_eq_right hi, List.getD_eq_default _ _ (by simp; omega)]; rfl
    · rw [hz' (g + 3 + 2 * t) (by omega) (by omega) (by omega) (by omega) i]
      show (0 : ℤ) = ((([[], (List.range (Prm.J n)).map (WireQ.nlq n)] : List (List ℕ)).getD t []).getD i 0 : ℤ)
      rcases t with _ | _ | t
      · rfl
      · exact absurd rfl ht1
      · simp
  · refine ⟨by simp [PermQT.envQ, envG], ?_⟩
    show ((([[], (List.range (Prm.J n)).map (WireQ.nlq n)] : List (List ℕ)).getD t []).getD i 0 : ℕ) = 0
    rcases t with _ | _ | t
    · omega
    · omega
    · simp
  · intro j hj; rw [hval, f1 j hj]
  · intro A _ hA
    by_cases hAg : A = g
    · subst hAg; funext i; rw [hval, f4 i]
      by_cases hi : i < qE.length
      · exact absurd hA (by omega)
      · exact absurd hA (by omega)
    · rw [hval, f5 A hAg (by omega)]
  · rw [hval, f2]
  · rw [hcost]
    have e1 := nsP_budget n p Zi qE qE_ops (by decide)
    have e2 := revCost_le n Zi
    have e3 : (n + 1) ^ 3 * cB Zi ≤ BdG n p * cB Zi := Nat.mul_le_mul_right _ (BdG_ge n p).2.2
    have e4 : (KN + 10 ^ 12) * BdG n p * cB Zi = KN * BdG n p * cB Zi + 10 ^ 12 * (BdG n p * cB Zi) := by ring
    omega

/-- **`GenQ`**, proved. -/
theorem genQ : GenQ := fun T hT g hg => (genQ_Z T hT g hg).toA

end W1ga

end IBC

end LinearQuerySynthesis

