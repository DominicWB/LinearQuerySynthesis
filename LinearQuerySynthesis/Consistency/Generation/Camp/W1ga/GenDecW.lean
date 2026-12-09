import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.NumsFirst

set_option autoImplicit false

/-!
`dP b g = nsP b g decE; pwW into b + 20; W1gc.powW (g + 2) …`: the ten numbers of `envDecW` into array `g`,
the integer table `2^i, i < pwW` into array `g + 2`. **`genDecW: W1jB.GenDecW`**, constant `KN + 10^37`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ga

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB

theorem pwW_le (n p : ℕ) : FirstWT.pwW n p ≤ 3 * Prm.Tb n p + 3 := by
  obtain ⟨-, hJ, hL, -, hK, -⟩ := Prm.Tb_facts n p
  have hq := (Prm.term_params n p).2.1
  have hjW : OW.jW n ≤ Prm.J n := Nat.size_le.2 Nat.lt_two_pow_self
  have hes : estar (Prm.L n p) ≤ 2 * Prm.L n p + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold FirstWT.pwW
  omega

/-- **The program of `envDecW`.** -/
def dP (b g : ℕ) : Prog :=
  .seq (nsP b g decE) (.seq (evPL b 4 (b + 4) (b + 64) (b + 20) pwE) (W1gc.powW (g + 2) (b + 21) (b + 22) (b + 20)))

/-- The time of the power table. -/
def powCost (n p Zj : ℕ) : ℕ :=
  4 * (Zj + ZG n p + ZG n p + 1) + 2 * (Zj + ZG n p) + 2 +
    FirstWT.pwW n p * (cB (Zj + ZG n p) + (12 * (Zj + ZG n p + ZG n p + 1) + 2 * cB (ZG n p)))

set_option maxHeartbeats 1600000 in
theorem decExtra_le (n p Zi : ℕ) :
    8 * (opsL pwE + pwE.length) * AE.opC (ZG n p) * cB (Zi + 12) + powCost n p (Zi + 12) ≤
      10 ^ 37 * ((n + p + 1) ^ 3 * cB Zi) := by
  have hpw0 := pwW_le n p
  have hTb : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  have hpw : FirstWT.pwW n p ≤ 6003 * (n + p + 1) := by omega
  set X := cB Zi with hX
  set N := n + p + 1 with hN
  have hX4 : 4 ≤ X := by rw [hX]; exact cB_ge Zi
  have hN1 : 1 ≤ N := by omega
  have hZj : Zi + 12 ≤ 4 * X := by rw [hX]; unfold cB; nlinarith
  have hcBZj : cB (Zi + 12) ≤ 625 * X := by rw [hX]; unfold cB; nlinarith
  have hZG : ZG n p ≤ 100000002 * N := by rw [ZG_eq]; omega
  have hcBZG : cB (ZG n p) ≤ 4 * 300000000 ^ 2 * N ^ 2 := cB_le_sq _ (by omega)
  have hopZG : AE.opC (ZG n p) ≤ 16 * 300000000 ^ 3 * N ^ 3 := opC_le_cube _ (by omega)
  have hl1 : pwE.length = 1 := by decide
  have hops0 : opsL pwE ≤ 100 := by decide
  have hops : opsL pwE + pwE.length ≤ 1000 := by omega
  have hN2 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by norm_num)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) _
  have Q2 : N ^ 2 * X ≤ N ^ 3 * X := Nat.mul_le_mul_right _ hN2
  have Q1 : N * X ≤ N ^ 2 * X := Nat.mul_le_mul_right _ hNN
  have Q0 : 1 * X ≤ N * X := Nat.mul_le_mul_right _ hN1
  have Qn : N * 1 ≤ N * X := Nat.mul_le_mul_left _ (by omega)
  have Qc : N ^ 2 * 1 ≤ N ^ 2 * X := Nat.mul_le_mul_left _ (by omega)
  have Qd : N ^ 3 * 1 ≤ N ^ 3 * X := Nat.mul_le_mul_left _ (by omega)
  have a1 : 8 * (opsL pwE + pwE.length) * AE.opC (ZG n p) * cB (Zi + 12) ≤ 10 ^ 36 * (N ^ 3 * X) := by
    calc 8 * (opsL pwE + pwE.length) * AE.opC (ZG n p) * cB (Zi + 12) ≤
          8 * 1000 * (16 * 300000000 ^ 3 * N ^ 3) * (625 * X) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hops) hopZG) hcBZj
      _ = 8 * 1000 * (16 * 300000000 ^ 3) * 625 * (N ^ 3 * X) := by ring
      _ ≤ 10 ^ 36 * (N ^ 3 * X) := Nat.mul_le_mul_right _ (by norm_num)
  have hw : Zi + 12 + ZG n p + ZG n p + 1 ≤ 300000000 * (N * X) := by omega
  have hcw : cB (Zi + 12 + ZG n p) ≤ 10 ^ 21 * (N ^ 2 * X) := by
    have h1 := cB_add_le (Zi + 12) (ZG n p)
    have h2 : cB (Zi + 12) * cB (ZG n p) ≤ (625 * X) * (4 * 300000000 ^ 2 * N ^ 2) := Nat.mul_le_mul hcBZj hcBZG
    have h3 : (625 * X) * (4 * 300000000 ^ 2 * N ^ 2) = 625 * (4 * 300000000 ^ 2) * (N ^ 2 * X) := by ring
    have h4 : 625 * (4 * 300000000 ^ 2) * (N ^ 2 * X) ≤ 10 ^ 21 * (N ^ 2 * X) := Nat.mul_le_mul_right _ (by norm_num)
    omega
  have hin : cB (Zi + 12 + ZG n p) + (12 * (Zi + 12 + ZG n p + ZG n p + 1) + 2 * cB (ZG n p)) ≤
      2 * 10 ^ 21 * (N ^ 2 * X) := by
    have : cB (ZG n p) * 1 ≤ (4 * 300000000 ^ 2 * N ^ 2) * X := Nat.mul_le_mul hcBZG (by omega)
    have : (4 * 300000000 ^ 2 * N ^ 2) * X = 4 * 300000000 ^ 2 * (N ^ 2 * X) := by ring
    omega
  have a2 : FirstWT.pwW n p * (cB (Zi + 12 + ZG n p) + (12 * (Zi + 12 + ZG n p + ZG n p + 1) + 2 * cB (ZG n p))) ≤
      6003 * (2 * 10 ^ 21) * (N ^ 3 * X) := by
    calc FirstWT.pwW n p * (cB (Zi + 12 + ZG n p) + (12 * (Zi + 12 + ZG n p + ZG n p + 1) + 2 * cB (ZG n p))) ≤
          (6003 * N) * (2 * 10 ^ 21 * (N ^ 2 * X)) := Nat.mul_le_mul hpw hin
      _ = 6003 * (2 * 10 ^ 21) * (N ^ 3 * X) := by ring
  unfold powCost
  omega

/-- **`GenDecW`, stronger**: no input promise (`EnvGenZB`), constant `KN + 10^37`. -/
theorem genDecW_Z : ∀ T, 1 ≤ T → ∀ g, 4 ≤ g →
    EnvGenZB BdG (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) g T := by
  intro T hT g _
  refine ⟨fun b _ => dP b g, KN + 10 ^ 37, fun b a Zi hb ha hg hZ n p Uin s hs => ?_⟩
  obtain ⟨h0, h1, -, hz⟩ := hs
  obtain ⟨hbZ, hpw⟩ := pow_room b a Zi hb hZ
  have hZ2 : 2 ≤ ZG n p := by have := ZG_ge n p; omega
  have hl1 : pwE.length = 1 := by decide
  obtain ⟨⟨k1, k2, kb, kb1, kb2, kb3, kb4, -, c1, c2, c3⟩, hc⟩ :=
    nsP_ht b g (Zi + 12) (by omega) hbZ (by omega) decE decE_wf decE_mx decE_ops (by decide) n p s h0 h1 s rfl
  set s1 := ((nsP b g decE).run s).val with hs1
  obtain ⟨⟨q1, q2, q3, q4⟩, qc⟩ := evPL_spec b 4 (b + 4) (b + 64) (aG n p) (ZG n p) (Zi + 12) rfl (by omega)
    (by omega) hZ2 pwE (b + 20) (by rw [hl1]; omega) (by omega) (by omega) (ltG pwE_wf pwE_mx n p)
    (by unfold scrL; have := pwE_ops; omega) s1
    ⟨fun i hi => by
      rcases i with _ | _ | _ | _ | i
      · simpa [aG] using kb
      · simpa [aG] using kb1
      · simpa [aG] using kb2
      · simpa [aG] using kb3
      · exact absurd hi (by simp [aG]), kb4⟩
  set s2 := ((evPL b 4 (b + 4) (b + 64) (b + 20) pwE).run s1).val with hs2
  have r20 : s2.reg (b + 20) = (FirstWT.pwW n p : ℤ) := by
    have := q1 0 (by rw [hl1]; omega); rw [pwE_val] at this; simpa using this
  have hpwZ : FirstWT.pwW n p < ZG n p := by have := pwW_le n p; have := Prm.Tb_ge n p; unfold ZG; omega
  have hZw1 : 2 ^ (Zi + 12) ≤ 2 ^ (Zi + 12 + ZG n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hZw2 : 2 ^ ZG n p ≤ 2 ^ (Zi + 12 + ZG n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hZG2 : ZG n p < 2 ^ ZG n p := ZG_lt n p
  obtain ⟨w1, w2, w3, w4, wc⟩ := W1gc.powW_spec (g + 2) (b + 21) (b + 22) (b + 20) (Zi + 12 + ZG n p) (ZG n p)
    (FirstWT.pwW n p) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hpwZ (by omega) s2 (fun i => by rw [q3, c3 _ (by omega), hz _ (by omega) (by omega) i]) r20
  have hval : ((dP b g).run s).val = ((W1gc.powW (g + 2) (b + 21) (b + 22) (b + 20)).run s2).val := rfl
  have hcost : ((dP b g).run s).cost = ((nsP b g decE).run s).cost +
      (((evPL b 4 (b + 4) (b + 64) (b + 20) pwE).run s1).cost +
        ((W1gc.powW (g + 2) (b + 21) (b + 22) (b + 20)).run s2).cost) := rfl
  have harr (A : ℕ) (hA : A ≠ g) (hA2 : A ≠ g + 2) : ((dP b g).run s).val.arr A = s.arr A := by
    rw [hval, w2 A hA2, q3, c3 A hA]
  beta_reduce
  refine ⟨⟨⟨fun i => ?_, fun i => ?_, fun t ht i => ⟨?_, ?_⟩, fun t ht i => ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [hval, w2 g (by omega), q3]
    by_cases hi : i < decE.length
    · rw [c1 i hi, decE_val]; rfl
    · rw [c2 i (by omega), hz g le_rfl (by omega) i]
      show (0 : ℤ) = (((FirstWT.prmDecW n p (RS.rCh n p)).getD i 0 : ℕ) : ℤ)
      rw [List.getD_eq_default _ _ (by rw [← decE_val n p]; simpa using hi)]; rfl
  · rw [harr (g + 1) (by omega) (by omega), hz _ (by omega) (by omega) i]; rfl
  · by_cases ht0 : t = 0
    · subst ht0
      rw [hval, show g + 2 + 2 * 0 = g + 2 by omega, w1 i]; rfl
    · rw [harr _ (by omega) (by omega), hz _ (by omega) (by omega) i]
      show (0 : ℤ) = (((([FirstWT.pw2s (FirstWT.pwW n p)] : List (List ℤ)).getD t []).getD i 0 : ℤ))
      rcases t with _ | t
      · exact absurd rfl ht0
      · simp
  · rw [harr _ (by omega) (by omega), hz _ (by omega) (by omega) i]; simp [FirstWT.envDecW, envG]
  · refine ⟨?_, by simp [FirstWT.envDecW, envG]⟩
    show (((([FirstWT.pw2s (FirstWT.pwW n p)] : List (List ℤ)).getD t []).getD i 0 : ℤ)) = 0
    rcases t with _ | t
    · omega
    · simp
  · intro j hj
    rw [hval, w3 j (by omega) (by omega), q2 j (Or.inl (by omega)) (Or.inl (by omega)), k1 j hj]
  · intro A _ hA
    exact harr A (by omega) (by omega)
  · rw [hval, w4, q4, k2]
  · rw [hcost]
    have e1 := nsP_budget n p Zi decE decE_ops (by decide)
    have e2 := decExtra_le n p Zi
    have e3 : (n + p + 1) ^ 3 * cB Zi ≤ BdG n p * cB Zi := Nat.mul_le_mul_right _ (BdG_ge n p).1
    have e4 : (KN + 10 ^ 37) * BdG n p * cB Zi = KN * BdG n p * cB Zi + 10 ^ 37 * (BdG n p * cB Zi) := by ring
    unfold powCost at e2
    omega

/-- **`GenDecW`**, proved. -/
theorem genDecW : GenDecW := fun T hT g hg => (genDecW_Z T hT g hg).toA

end W1ga

end IBC

end LinearQuerySynthesis

