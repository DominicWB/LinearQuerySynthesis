import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11aa.G5P
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11aa.EnvOdd

set_option autoImplicit false

/-!
# Finite-field odd-powers generator `W11aa.g5_oddPowersA` and `W11aa.g5_oddPowersA_fits`

Proves `W11aa.g5_oddPowersA` and `W11aa.g5_oddPowersA_fits` (Appendix H.5, “Decoding at the requested depth”).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W11aa

open Exec Gen W1jB W1y Refined GF2 Refined.GenS.FieldC D12

/-! ### Arithmetic of the budget -/

theorem L_succ_le (n p : ℕ) : Prm.L n p + 1 ≤ p + 90 * n + 7 := by
  have hJ := J_le n
  have hc := clog_le_self (Prm.J n + 1)
  unfold Prm.L Prm.cJ
  omega

/-- **The width bound**: one instruction at `Z = Zi + 400 N + 200` costs at most `3208005 · cB Zi · (N + 1)²`. -/
theorem uC_le (Zi N : ℕ) : uC (Zi + 400 * N + 200) ≤ 3208005 * cB Zi * (N + 1) ^ 2 := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Zi + 400 * N + 200 := ⟨_, rfl⟩
  rw [← hZ]
  have h1 : 2 * Z + 1 ≤ 801 * ((2 * Zi + 1) * (N + 1)) := by rw [hZ]; nlinarith
  have h2 : (2 * Z + 1) ^ 2 ≤ (801 * ((2 * Zi + 1) * (N + 1))) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : uC Z ≤ 5 * (2 * Z + 1) ^ 2 := by unfold uC cB; nlinarith
  have e : 5 * (801 * ((2 * Zi + 1) * (N + 1))) ^ 2 = 3208005 * ((2 * Zi + 1) ^ 2 * (N + 1) ^ 2) := by ring
  have h4 : (2 * Zi + 1) ^ 2 * (N + 1) ^ 2 ≤ cB Zi * (N + 1) ^ 2 := by
    apply Nat.mul_le_mul_right; unfold cB; omega
  calc uC Z ≤ 5 * (2 * Z + 1) ^ 2 := h3
    _ ≤ 5 * (801 * ((2 * Zi + 1) * (N + 1))) ^ 2 := Nat.mul_le_mul_left _ h2
    _ = 3208005 * ((2 * Zi + 1) ^ 2 * (N + 1) ^ 2) := e
    _ ≤ 3208005 * (cB Zi * (N + 1) ^ 2) := Nat.mul_le_mul_left _ h4
    _ = 3208005 * cB Zi * (N + 1) ^ 2 := by ring

theorem lin_count (n A X Y W T1 T4 T6 : ℕ) (hCA : n + 1 ≤ A) (hX1 : A ≤ X) (hX3 : Y ≤ X) (hX4 : W ≤ X)
    (h1 : T1 ≤ 8 * A) (h4 : T4 ≤ 7200 * Y + 14 * A) (h6 : T6 ≤ 792 * W) :
    (8 * n + 30) + 3000 * (n + 1) + (15 * T1 + 6) + (T4 + 4) + 1 + (T6 + 3) ≤ 12000 * X := by
  omega

/-- **The instruction count** of the five phases is at most `12000 · 2^n ((n + 1)² + (n + 1)(L + 1))`: the
modulus search `O(2^m m²)`, the table `O(2^n (L + 1) m)`. -/
theorem cost_coef {n m K L : ℕ} (hmn : m ≤ n + 1) (hK : 2 * K ≤ m + 2) :
    (8 * n + 30) + 3000 * (n + 1) + (15 * (2 ^ K * 2 ^ K) + 6) + (2 ^ m * (400 * (m + 2) * (m + 2) + 7) + 4) + 1 +
      (2 ^ n * (132 * (m + 2) * (L + 1 + 1)) + 3) ≤
        12000 * (2 ^ n * ((n + 1) ^ 2 + (n + 1) * (L + 1))) := by
  have hCA : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hP : 1 ≤ (n + 1) ^ 2 + (n + 1) * (L + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hX1 : 2 ^ n ≤ 2 ^ n * ((n + 1) ^ 2 + (n + 1) * (L + 1)) := by
    calc 2 ^ n = 2 ^ n * 1 := by ring
      _ ≤ 2 ^ n * ((n + 1) ^ 2 + (n + 1) * (L + 1)) := Nat.mul_le_mul_left _ hP
  have hX3 : 2 ^ n * ((n + 1) * (n + 1)) ≤ 2 ^ n * ((n + 1) ^ 2 + (n + 1) * (L + 1)) :=
    Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.le_add_right _ _)
  have hX4 : 2 ^ n * (n + 1) * (L + 1) ≤ 2 ^ n * ((n + 1) ^ 2 + (n + 1) * (L + 1)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hKK : 2 ^ K * 2 ^ K ≤ 8 * 2 ^ n := by
    rw [← pow_add, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm2 : 2 ^ m ≤ 2 * 2 ^ n := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have a1 : m + 2 ≤ 3 * (n + 1) := by omega
  have a2 : 400 * (m + 2) * (m + 2) + 7 ≤ 3600 * ((n + 1) * (n + 1)) + 7 := by
    have e : 400 * (3 * (n + 1)) * (3 * (n + 1)) = 3600 * ((n + 1) * (n + 1)) := by ring
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 400 a1) a1
    rw [e] at this
    exact Nat.add_le_add_right this 7
  have hT4 : 2 ^ m * (400 * (m + 2) * (m + 2) + 7) ≤ 7200 * (2 ^ n * ((n + 1) * (n + 1))) + 14 * 2 ^ n := by
    calc 2 ^ m * (400 * (m + 2) * (m + 2) + 7) ≤ (2 * 2 ^ n) * (3600 * ((n + 1) * (n + 1)) + 7) :=
          Nat.mul_le_mul hm2 a2
      _ = 7200 * (2 ^ n * ((n + 1) * (n + 1))) + 14 * 2 ^ n := by ring
  have hT6 : 2 ^ n * (132 * (m + 2) * (L + 1 + 1)) ≤ 792 * (2 ^ n * (n + 1) * (L + 1)) := by
    calc 2 ^ n * (132 * (m + 2) * (L + 1 + 1)) ≤ 2 ^ n * (132 * (3 * (n + 1)) * (2 * (L + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left 132 a1) (by omega))
      _ = 792 * (2 ^ n * (n + 1) * (L + 1)) := by ring
  exact lin_count n (2 ^ n) _ _ _ _ _ _ hCA hX1 hX3 hX4 hKK hT4 hT6

/-- The sharp budget is within twice the target one. -/
theorem sharp_le (n L : ℕ) :
    2 ^ n * ((n + 1) ^ 2 + (n + 1) * (L + 1)) ≤ 2 * (2 ^ n * (L + 1) * (n + 1) ^ 2) := by
  have h1 : (n + 1) ^ 2 ≤ (L + 1) * (n + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : (n + 1) * (L + 1) ≤ (L + 1) * (n + 1) ^ 2 := by
    calc (n + 1) * (L + 1) = (L + 1) * (n + 1) * 1 := by ring
      _ ≤ (L + 1) * (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (L + 1) * (n + 1) ^ 2 := by ring
  calc 2 ^ n * ((n + 1) ^ 2 + (n + 1) * (L + 1)) ≤ 2 ^ n * (2 * ((L + 1) * (n + 1) ^ 2)) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (2 ^ n * (L + 1) * (n + 1) ^ 2) := by ring

theorem pow_mono_lt {a c : ℕ} (h : a < c) : 2 ^ a < 2 ^ c := Nat.pow_lt_pow_right (by norm_num) h

/-- **The generator meets the environment statement**, with the explicit instruction count. -/
theorem g5_main (g : ℕ) (hg : 4 ≤ g) (b a Zi : ℕ) (hb : 8 ≤ b) (ha : g + 2 + 2 * 1 ≤ a) (hZi : b + a < 2 ^ Zi)
    (n p : ℕ) (s : St) (h0 : s.reg 0 = (n : ℤ)) (h1 : s.reg 1 = (p : ℤ))
    (hz : ∀ A, g ≤ A → A < g + 2 + 2 * 1 → ∀ i, s.arr A i = 0) :
    let s' := ((g5P g b a).run s).val
    EnvAt s' g 1 (D11G.envOdd n p) ∧ (∀ j < b, s'.reg j = s.reg j) ∧
      (∀ A < a, (A < g ∨ g + 2 + 2 * 1 ≤ A) → s'.arr A = s.arr A) ∧ s'.out = s.out ∧
      ((g5P g b a).run s).cost ≤
        12000 * (2 ^ n * ((n + 1) ^ 2 + (n + 1) * (Prm.L n p + 1))) * uC (Zi + 400 * (n + p) + 200) := by
  intro s'
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = Zi + 400 * (n + p) + 200 := ⟨_, rfl⟩
  have hZ2 : 2 ≤ Z := by omega
  have hZi256 : 2 ^ Zi * 256 ≤ 2 ^ Z := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hZi1 : 1 ≤ 2 ^ Zi := Nat.one_le_two_pow
  have hbZ : b + 200 < 2 ^ Z := by omega
  have haZ : a + 200 < 2 ^ Z := by omega
  -- the numbers
  obtain ⟨m, hm⟩ : ∃ m, m = fieldDeg n := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm]; exact one_le_fieldDeg n
  have hmn : m ≤ n + 1 := by rw [hm]; unfold fieldDeg; omega
  have hL := L_succ_le n p
  have hmZ : 2 ^ (m + 1) < 2 ^ Z := pow_mono_lt (by omega)
  have hmZ' : 2 ^ m < 2 ^ Z := pow_mono_lt (by omega)
  have hQ : 2 ^ (m / 2 + 1) * 2 ^ (m / 2 + 1) < 2 ^ Z := by rw [← pow_add]; exact pow_mono_lt (by omega)
  have hidx : 2 ^ n * (Prm.L n p + 1) * fieldDeg n < 2 ^ Z := by
    rw [← hm]
    have e1 : Prm.L n p + 1 < 2 ^ (Prm.L n p + 1) := Nat.lt_two_pow_self
    have e2 : m < 2 ^ m := Nat.lt_two_pow_self
    calc 2 ^ n * (Prm.L n p + 1) * m < 2 ^ n * 2 ^ (Prm.L n p + 1) * 2 ^ m :=
          Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul_left _ e1.le) e2 (by positivity)
      _ = 2 ^ (n + (Prm.L n p + 1) + m) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- 1. `prmM`
  obtain ⟨M1, M2, M3⟩ := prmM_spec (Z := Z) (b := b) (n := n) s hb (by omega) (by omega) h0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = ((prmM b).run s).val := ⟨_, rfl⟩
  rw [← hs1] at M1 M2
  -- 2. `prmL`
  obtain ⟨L1, L2, L3⟩ := prmL_spec (Z := Z) (b := b) (n := n) (p := p) s1 hb (by omega) (by omega)
    (by rw [M2.1 0 (by omega)]; exact h0) (by rw [M2.1 1 (by omega)]; exact h1)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = ((prmL b).run s1).val := ⟨_, rfl⟩
  rw [← hs2] at L1 L2
  unfold MV at M1
  rw [← hm] at M1
  obtain ⟨v0, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := M1
  have r2 : ∀ r, r < b + 11 → s2.reg r = s1.reg r := fun r hr => L2.1 r (by omega)
  -- 3. the exclusive-or table
  obtain ⟨X1, X2, X3⟩ := xtabP_spec (Z := Z) (XA := a) (pk := b + 9) (c := b + 30) (K := m / 2 + 1) s2 hZ2
    (by omega) (by omega) (by omega) (by omega) (by omega) hQ (by rw [r2 (b + 9) (by omega)]; exact v9)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = ((xtabP a (b + 9) (b + 30)).run s2).val := ⟨_, rfl⟩
  rw [← hs3] at X1 X2
  have r3 : ∀ r, r < b + 30 → s3.reg r = s2.reg r := fun r hr => X2.1.1 r (by omega)
  -- 4. the modulus
  obtain ⟨F1, F2, F3⟩ := findT_spec (Z := Z) (XA := a) (pk := b + 9) (P := b + 2) (P2 := b + 3) (T2 := b + 4)
    (F1 := b + 5) (F2 := b + 6) (H := b + 7) (Bd := b) (c := b + 40) (K := m / 2 + 1) (d := m) s3 hZ2 (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) X1
    (by rw [r3 _ (by omega), r2 _ (by omega)]; exact v9) (by rw [r3 _ (by omega), r2 _ (by omega)]; exact v2)
    (by rw [r3 _ (by omega), r2 _ (by omega)]; exact v3) (by rw [r3 _ (by omega), r2 _ (by omega)]; exact v4)
    (by rw [r3 _ (by omega), r2 _ (by omega)]; exact v5) (by rw [r3 _ (by omega), r2 _ (by omega)]; exact v6)
    (by rw [r3 _ (by omega), r2 _ (by omega)]; exact v0) (by rw [r3 _ (by omega), r2 _ (by omega)]; exact v7)
    hm1 (by omega) (by omega) hmZ
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = ((findT a (b + 9) (b + 2) (b + 3) (b + 4) (b + 5) (b + 6) (b + 7) b (b + 40)).run
    s3).val := ⟨_, rfl⟩
  rw [← hs4] at F1 F2
  have hmod : findIrr m = modulus n := by rw [hm]; rfl
  rw [hmod] at F1
  have hmodZ : modulus n < 2 ^ Z := by
    have := Nat.lt_size_self (modulus n); rw [modulus_size', ← hm] at this; omega
  have r4 : ∀ r, r < b + 40 → s4.reg r = s3.reg r := fun r hr => F2.1 r (by omega)
  -- 5. the modulus into `b + 12`
  have E5 := evMov (Z := Z) (X := modulus n) (d := b + 12) (s := s4) (by omega)
    (AV.reg (r := b + 40) (by omega) F1 hmodZ)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = s4.setReg (b + 12) (modulus n : ℤ) := ⟨_, rfl⟩
  have r5 : ∀ r, r < b + 30 → r ≠ b + 12 → s5.reg r = s2.reg r := fun r hr hr' => by
    rw [hs5, reg_set_ne hr', r4 r (by omega), r3 r hr]
  have a5 : ∀ A, A ≠ a → s5.arr A = s.arr A := fun A hA => by
    rw [hs5, arr_set, F2.2.1, X2.2 A hA, L2.2.1, M2.2.1]
  -- 6. the table
  have hTP : TP (b + 9) (b + 12) (b + 3) (b + 4) (b + 5) b (b + 2) (b + 11) (b + 10) (m / 2 + 1) n p s5 := by
    rw [hm] at v0 v2 v3 v4 v5
    refine ⟨?_, by rw [hs5]; rg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [r5 _ (by omega) (by omega), r2 _ (by omega)]; exact v9
    · rw [r5 _ (by omega) (by omega), r2 _ (by omega)]; exact v3
    · rw [r5 _ (by omega) (by omega), r2 _ (by omega)]; exact v4
    · rw [r5 _ (by omega) (by omega), r2 _ (by omega)]; exact v5
    · rw [r5 _ (by omega) (by omega), r2 _ (by omega)]; exact v0
    · rw [r5 _ (by omega) (by omega), r2 _ (by omega)]; exact v2
    · rw [r5 _ (by omega) (by omega)]; exact L1
    · rw [r5 _ (by omega) (by omega), r2 _ (by omega)]; exact v10
  obtain ⟨T1, T2, T3⟩ := tabT_spec (Z := Z) (XA := a) (pk := b + 9) (F := b + 12) (P2 := b + 3) (T2 := b + 4)
    (F1 := b + 5) (M := b) (pw := b + 2) (L1 := b + 11) (N := b + 10) (OUT := g + 2) (c := b + 110)
    (K := m / 2 + 1) (n := n) (p := p) s5 hZ2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (X1.of_arr (by rw [hs5, arr_set, F2.2.1])) hTP (by rw [← hm]; omega) (by omega) hidx
    (fun i => by rw [a5 (g + 2) (by omega)]; exact hz (g + 2) (by omega) (by omega) i)
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = ((tabT a (b + 9) (b + 12) (b + 3) (b + 4) (b + 5) b (b + 2) (b + 11) (b + 10)
    (g + 2) (b + 110)).run s5).val := ⟨_, rfl⟩
  rw [← hs6] at T1 T2
  rw [← hm] at T3
  have E : Ev s (g5P g b a) s6 _ :=
    (Ev.mk' hs1.symm M3).seq ((Ev.mk' hs2.symm L3).seq ((Ev.mk' hs3.symm X3).seq ((Ev.mk' hs4.symm F3).seq
      ((Ev.congr_st E5 hs5.symm).seq ((Ev.mk' hs6.symm T3).seq (Ev.skip _))))))
  have a6 : ∀ A, A ≠ a → A ≠ g + 2 → s6.arr A = s.arr A := fun A h1 h2 => by rw [T2.2.1 A h2, a5 A h1]
  rw [show s' = s6 from E.1]
  refine ⟨⟨fun i => ?_, fun i => ?_, fun t ht i => ?_, fun t ht i => ?_⟩, fun j hj => ?_, fun A hA hA' => ?_,
    ?_, E.2.trans ?_⟩
  · rw [a6 g (by omega) (by omega), hz g le_rfl (by omega) i]; rfl
  · rw [a6 (g + 1) (by omega) (by omega), hz (g + 1) (by omega) (by omega) i]; rfl
  · have ht0 : t = 0 := by omega
    subst ht0
    refine ⟨by rw [show g + 2 + 2 * 0 = g + 2 by ring]; exact T1 i, ?_⟩
    rw [a6 (g + 3 + 2 * 0) (by omega) (by omega), hz _ (by omega) (by omega) i]; rfl
  · refine ⟨?_, rfl⟩
    simp only [D11G.envOdd]
    rw [ite_eq_right_iff]; intro h; omega
  · rw [T2.1 j (by omega), r5 j (by omega) (by omega), L2.1 j (by omega), M2.1 j (by omega)]
  · exact a6 A (by omega) (by omega)
  · rw [T2.2.2, hs5, out_set, F2.2.2, X2.1.2, L2.2.2, M2.2.2]
  · -- the instruction count
    have hK2 : 2 * (m / 2 + 1) ≤ m + 2 := by omega
    have hc := cost_coef (n := n) (m := m) (K := m / 2 + 1) (L := Prm.L n p) hmn hK2
    rw [← hZd]
    refine le_trans (le_of_eq (by ring : _ = ((8 * n + 30) + 3000 * (n + 1) +
      (15 * (2 ^ (m / 2 + 1) * 2 ^ (m / 2 + 1)) + 6) + (2 ^ m * (400 * (m + 2) * (m + 2) + 7) + 4) + 1 +
      (2 ^ n * (132 * (m + 2) * (Prm.L n p + 1 + 1)) + 3)) * uC Z)) ?_
    exact Nat.mul_le_mul_right _ hc

/-! ### Target theorems -/

/-- **The odd-power table within the sharp budget `2^n ((n + 1)² + (n + 1)(L + 1)) (n + p + 1)² · cB Zi`, explicit
constant** (stronger than `IBC.W11aa.g5_oddPowersA`: the budget is smaller by up to the factor
`min(L + 1, n + 1)`, the constant is explicit, and the input promise is not used). -/
theorem g5_oddPowersA_sharp (g : ℕ) (hg : 4 ≤ g) : ∀ b a Zi, 8 ≤ b → g + 2 + 2 * 1 ≤ a → 4 ≤ g →
    b + a < 2 ^ Zi → ∀ (n p : ℕ) (Uin : UM n p),
      Triple (fun s => s.reg 0 = n ∧ s.reg 1 = p ∧ (∀ i, s.arr 0 i = (matCells Uin).getD i 0) ∧
          ∀ A, g ≤ A → A < g + 2 + 2 * 1 → ∀ i, s.arr A i = 0) (g5P g b a)
        (fun s s' => EnvAt s' g 1 (D11G.envOdd n p) ∧ (∀ j < b, s'.reg j = s.reg j) ∧
          (∀ A < a, (A < g ∨ g + 2 + 2 * 1 ≤ A) → s'.arr A = s.arr A) ∧ s'.out = s.out)
        (12000 * 3208005 * (2 ^ n * ((n + 1) ^ 2 + (n + 1) * (Prm.L n p + 1)) * (n + p + 1) ^ 2) * cB Zi) := by
  intro b a Zi hb ha _ hZi n p _ s ⟨h0, h1, _, hz⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := g5_main g hg b a Zi hb ha hZi n p s h0 h1 hz
  refine ⟨⟨e1, e2, e3, e4⟩, e5.trans ?_⟩
  have hu := uC_le Zi (n + p)
  calc 12000 * (2 ^ n * ((n + 1) ^ 2 + (n + 1) * (Prm.L n p + 1))) * uC (Zi + 400 * (n + p) + 200)
      ≤ 12000 * (2 ^ n * ((n + 1) ^ 2 + (n + 1) * (Prm.L n p + 1))) * (3208005 * cB Zi * (n + p + 1) ^ 2) :=
        Nat.mul_le_mul_left _ hu
    _ = 12000 * 3208005 * (2 ^ n * ((n + 1) ^ 2 + (n + 1) * (Prm.L n p + 1)) * (n + p + 1) ^ 2) * cB Zi := by ring

/-- **The sharp form as an environment statement.** -/
theorem g5_oddPowersA_sharpE : ∀ g, 4 ≤ g →
    W1jB.EnvGenZAB (fun n p => 2 ^ n * ((n + 1) ^ 2 + (n + 1) * (Prm.L n p + 1)) * (n + p + 1) ^ 2)
      (fun n p _ => D11G.envOdd n p) g 1 := by
  intro g hg
  exact ⟨fun b a => g5P g b a, 12000 * 3208005, fun b a Zi hb ha hg' hZi n p Uin _ =>
    g5_oddPowersA_sharp g hg b a Zi hb ha hg' hZi n p Uin⟩

/-- **`W11aa.g5_oddPowersA`** (Appendix H.5, “Decoding at the requested depth”), derived from `g5_oddPowersA_sharpE`. -/
theorem g5_oddPowersA : ∀ g, 4 ≤ g →
    W1jB.EnvGenZAB (fun n p => 2 ^ n * (Prm.L n p + 1) * (n + 1) ^ 2 * (n + p + 1) ^ 2)
      (fun n p _ => D11G.envOdd n p) g 1 := by
  intro g hg
  refine W1jB.EnvGenZAB.monoC 2 (fun n p => ?_) (g5_oddPowersA_sharpE g hg)
  have := Nat.mul_le_mul_right ((n + p + 1) ^ 2) (sharp_le n (Prm.L n p))
  calc 2 ^ n * ((n + 1) ^ 2 + (n + 1) * (Prm.L n p + 1)) * (n + p + 1) ^ 2
      ≤ 2 * (2 ^ n * (Prm.L n p + 1) * (n + 1) ^ 2) * (n + p + 1) ^ 2 := this
    _ = 2 * (2 ^ n * (Prm.L n p + 1) * (n + 1) ^ 2 * (n + p + 1) ^ 2) := by ring

/-- **The machine bound fits `BdA2` with the constant `100`** (stronger: explicit constant). -/
theorem g5_fits_le (n p : ℕ) :
    2 ^ n * (Prm.L n p + 1) * (n + 1) ^ 2 * (n + p + 1) ^ 2 ≤ 100 * BdA2 n p := by
  have h1 := L_succ_le n p
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hY : 2 ^ n + p ≤ 2 ^ n * (2 ^ n + p) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos n)
  have h2 : Prm.L n p + 1 ≤ 100 * (2 ^ n * (2 ^ n + p)) := by omega
  have h3 : (n + 1) ^ 2 ≤ vA2 n p ^ 2 := Nat.pow_le_pow_left (by unfold vA2; omega) 2
  unfold BdA2 SA2
  calc 2 ^ n * (Prm.L n p + 1) * (n + 1) ^ 2 * (n + p + 1) ^ 2
      ≤ 2 ^ n * (100 * (2 ^ n * (2 ^ n + p))) * vA2 n p ^ 2 * (n + p + 1) ^ 2 := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3
    _ = 100 * ((2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2 * vA2 n p ^ 2) := by ring

/-- **`W11aa.g5_oddPowersA_fits`**: the odd-powers machine budget fits `BdA2`. -/
theorem g5_oddPowersA_fits : ∃ C : ℕ, ∀ n p : ℕ,
    2 ^ n * (Prm.L n p + 1) * (n + 1) ^ 2 * (n + p + 1) ^ 2 ≤ C * BdA2 n p :=
  ⟨100, g5_fits_le⟩

end W11aa

end IBC

end LinearQuerySynthesis
