import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.TabsB

set_option autoImplicit false

/-!
**`mgTab`**: for `X = X n p` and `len = len n p` package expressions over `[n, p, J n]`, the table
`i ↦ ⌊(X + i) / (i + 1)⌋` (`i < len`, zero beyond) has a writer at the budget `BdG`; the body is three
instructions (`v:= X + k`, `t:= k + 1`, `v:= v / t`) on numbers below `2^{Z + 1}`.
**`tab_tn0`**: `envWRb`'s natural table `0`, `mg t_D (j + 1) = ⌊(2^{t_D} + j) / (j + 1)⌋` for `j < L`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gd

open Exec Gen Gen.AE Gen.PrmC Refined W1jB

/-- The body: `v := X + k; t := k + 1; v := v / t` (`X` in register `x`, `k` in register `j`). -/
def mgB (v t j x : ℕ) : Prog :=
  .seq (.ins (.op .add (.reg v) (.reg x) (.reg j)))
    (.seq (.ins (.op .add (.reg t) (.reg j) (.imm 1))) (.ins (.op .div (.reg v) (.reg v) (.reg t))))

theorem mgB_spec (v t j x Zw D X k : ℕ) (hvt : v ≠ t) (hvj : v ≠ j)
    (hv : v < 2 ^ Zw) (ht : t < 2 ^ Zw) (hj : j < 2 ^ Zw) (hx : x < 2 ^ Zw) (hXk : X + k + 1 < 2 ^ D)
    (s : St) (hsx : s.reg x = X) (hsj : s.reg j = k) :
    ((mgB v t j x).run s).val = ((s.setReg v ((X + k : ℕ) : ℤ)).setReg t ((k + 1 : ℕ) : ℤ)).setReg v
      (((X + k) / (k + 1) : ℕ) : ℤ) ∧
    ((mgB v t j x).run s).cost ≤ 3 * (3 * (Zw + D + 1) + cB D) := by
  have hlt : ∀ {m : ℕ}, m ≤ X + k + 1 → ((m : ℕ) : ℤ).natAbs < 2 ^ D := fun hm => by
    rw [Int.natAbs_natCast]; omega
  set s1 := s.setReg v ((X + k : ℕ) : ℤ) with hs1
  set s2 := s1.setReg t ((k + 1 : ℕ) : ℤ) with hs2
  have e1 : ((Prog.ins (.op .add (.reg v) (.reg x) (.reg j))).run s).val = s1 := by
    rw [run_op_val]; show s.setReg v (s.reg x + s.reg j) = s1; rw [hsx, hsj]; rfl
  have r1j : s1.reg j = k := by rw [hs1, reg_set, ite_eq_right (Ne.symm hvj), hsj]
  have e2 : ((Prog.ins (.op .add (.reg t) (.reg j) (.imm 1))).run s1).val = s2 := by
    rw [run_op_val]; show s1.setReg t (s1.reg j + 1) = s2; rw [r1j]; rfl
  have r2v : s2.reg v = ((X + k : ℕ) : ℤ) := by rw [hs2, reg_set, ite_eq_right hvt, hs1, reg_set, ite_eq_left rfl]
  have r2t : s2.reg t = ((k + 1 : ℕ) : ℤ) := by rw [hs2, reg_set, ite_eq_left rfl]
  have hdiv : (((X + k : ℕ) : ℤ) / ((k + 1 : ℕ) : ℤ)) = (((X + k) / (k + 1) : ℕ) : ℤ) :=
    (Int.natCast_div _ _).symm
  have e3 : ((Prog.ins (.op .div (.reg v) (.reg v) (.reg t))).run s2).val =
      s2.setReg v (((X + k) / (k + 1) : ℕ) : ℤ) := by
    rw [run_op_val]; show s2.setReg v (s2.reg v / s2.reg t) = _; rw [r2v, r2t, hdiv]
  refine ⟨by simp only [mgB, run_seq_val, e1, e2, e3], ?_⟩
  simp only [mgB, run_seq_cost, e1, e2]
  have c1 := op_cost .add v (.reg x) (.reg j) s (Zi := Zw) (D := D) hv
    ⟨hx, by rw [hsx]; exact hlt (by omega)⟩ ⟨hj, by rw [hsj]; exact hlt (by omega)⟩
    (by show (s.reg x + s.reg j).natAbs < _; rw [hsx, hsj]; exact_mod_cast hlt (m := X + k) (by omega))
  have c2 := op_cost .add t (.reg j) (.imm 1) s1 (Zi := Zw) (D := D) ht
    ⟨hj, by rw [r1j]; exact hlt (by omega)⟩ (show (1 : ℤ).natAbs < 2 ^ D from hlt (m := 1) (by omega))
    (by show (s1.reg j + 1).natAbs < _; rw [r1j]; exact_mod_cast hlt (m := k + 1) (by omega))
  have c3 := op_cost .div v (.reg v) (.reg t) s2 (Zi := Zw) (D := D) hv
    ⟨hv, by rw [r2v]; exact hlt (by omega)⟩ ⟨ht, by rw [r2t]; exact hlt (by omega)⟩
    (by show (s2.reg v / s2.reg t).natAbs < _; rw [r2v, r2t, hdiv]
        exact hlt (le_trans (Nat.div_le_self _ _) (by omega)))
  omega

/-- The loop, compared with `loop_arith`. -/
theorem loop_gen {L Zi D cE : ℕ} :
    (3 * (Zi + 12 + L) + 4) + L * (3 * cB (Zi + 12 + L) + cE + 10 * (Zi + 12 + L) + 2 * D + 8) ≤
      ((3 * (Zi + 12 + L) + 4) + L * (3 * cB (Zi + 12 + L) +
        (5 * ((Zi + 12 + L) + (L + 1) + 1) + cB (L + 1)) + 10 * (Zi + 12 + L) + 2 * (L + 1) + 8)) +
      L * cE + L * (2 * D) := by
  have e1 : L * (3 * cB (Zi + 12 + L) + cE + 10 * (Zi + 12 + L) + 2 * D + 8) =
      L * (3 * cB (Zi + 12 + L) + 10 * (Zi + 12 + L) + 8) + L * cE + L * (2 * D) := by ring
  have e2 : L * (3 * cB (Zi + 12 + L) + (5 * ((Zi + 12 + L) + (L + 1) + 1) + cB (L + 1)) +
      10 * (Zi + 12 + L) + 2 * (L + 1) + 8) = L * (3 * cB (Zi + 12 + L) + 10 * (Zi + 12 + L) + 8) +
      L * (5 * ((Zi + 12 + L) + (L + 1) + 1) + cB (L + 1) + 2 * (L + 1)) := by ring
  rw [e1, e2]; omega

/-- The time of the `m_g` table. -/
theorem mgTab_arith {Kz cL opsX opsL Q L Zi Z c1 c2 c3 c4 B : ℕ} (hQ1 : 1 ≤ Q)
    (hZ : Z + 2 ≤ (Kz + 4) * Q) (hL : L + 1 ≤ (cL + 1) * Q) (hB : Q ^ 3 ≤ B)
    (h1 : c1 ≤ 1000000 * (Kz + 4) ^ 2 * Q ^ 3 * cB (Zi + 12))
    (h2 : c2 ≤ 8 * (opsX + 1) * AE.opC Z * cB (Zi + 12))
    (h3 : c3 ≤ 8 * (opsL + 1) * AE.opC Z * cB (Zi + 12))
    (h4 : c4 ≤ (3 * (Zi + 12 + L) + 4) + L * (3 * cB (Zi + 12 + L) +
      3 * (3 * ((Zi + 12 + L) + (Z + 1) + 1) + cB (Z + 1)) + 10 * (Zi + 12 + L) + 2 * (Z + 1) + 8)) :
    c1 + (c2 + (c3 + c4)) ≤
      10 ^ 12 * ((Kz + 4) ^ 3 * (opsX + opsL + 1) * (cL + 1) ^ 3) * B * cB Zi := by
  obtain ⟨hZc, h4c⟩ := le_cB Zi
  have k12 : cB (Zi + 12) ≤ 625 * cB Zi := cB_12 Zi
  have kA := opC_le (Z := Z) (Kz := Kz) (Q := Q) (by omega)
  have kL := loop_arith (L := L) (Zi := Zi) (Q := Q) (Y := cL + 1) hL hQ1 (by omega)
  have kG := loop_gen (L := L) (Zi := Zi) (D := Z + 1)
    (cE := 3 * (3 * ((Zi + 12 + L) + (Z + 1) + 1) + cB (Z + 1)))
  have kD : cB (Z + 1) ≤ 16 * (Z + 2) ^ 2 := cB_le_sq (Z + 1)
  -- one width for everything
  set W := (Kz + 4) * (cL + 1) * Q with hW
  have hKQ : (Kz + 4) * Q ≤ W := by
    rw [hW]; calc (Kz + 4) * Q = (Kz + 4) * 1 * Q := by ring
      _ ≤ (Kz + 4) * (cL + 1) * Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have hLQ : (cL + 1) * Q ≤ W := by
    rw [hW]; calc (cL + 1) * Q = 1 * (cL + 1) * Q := by ring
      _ ≤ (Kz + 4) * (cL + 1) * Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hW1 : 1 ≤ W := by omega
  have hLW : L + 1 ≤ W := by omega
  have hZW : Z + 2 ≤ W := by omega
  have hW2 : W ≤ W ^ 2 := Nat.le_self_pow (by norm_num) W
  have hW23 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right hW1 (by norm_num)
  have hW3 : (Kz + 4) ^ 3 * (cL + 1) ^ 3 * Q ^ 3 = W ^ 3 := by rw [hW]; ring
  have hKQ2 : (Kz + 4) ^ 2 * Q ^ 3 ≤ W ^ 3 := by
    rw [← hW3]
    have a : (Kz + 4) ^ 2 ≤ (Kz + 4) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have b : 1 ≤ (cL + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc (Kz + 4) ^ 2 * Q ^ 3 = (Kz + 4) ^ 2 * 1 * Q ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul a b)
  have hKQ3 : (Kz + 4) ^ 3 * Q ^ 3 ≤ W ^ 3 := by
    rw [← hW3]
    calc (Kz + 4) ^ 3 * Q ^ 3 = (Kz + 4) ^ 3 * 1 * Q ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega)))
  have hcQ3 : (cL + 1) ^ 3 * Q ^ 3 ≤ W ^ 3 := by
    rw [← hW3]
    calc (cL + 1) ^ 3 * Q ^ 3 = 1 * (cL + 1) ^ 3 * Q ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega)))
  generalize hX : cB Zi = X at *
  have hX1 : 1 ≤ X := by omega
  have hW3X : W ^ 3 ≤ W ^ 3 * X := Nat.le_mul_of_pos_right _ (by omega)
  -- the parts
  have g1 : 1000000 * (Kz + 4) ^ 2 * Q ^ 3 * cB (Zi + 12) ≤ 625000000 * (W ^ 3 * X) := by
    calc 1000000 * (Kz + 4) ^ 2 * Q ^ 3 * cB (Zi + 12) ≤ 1000000 * ((Kz + 4) ^ 2 * Q ^ 3) * (625 * X) := by
          rw [← Nat.mul_assoc 1000000]; exact Nat.mul_le_mul_left _ k12
      _ ≤ 1000000 * W ^ 3 * (625 * X) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hKQ2)
      _ = 625000000 * (W ^ 3 * X) := by ring
  have gev : ∀ o, 8 * (o + 1) * AE.opC Z * cB (Zi + 12) ≤ 320000 * (o + 1) * (W ^ 3 * X) := by
    intro o
    calc 8 * (o + 1) * AE.opC Z * cB (Zi + 12) ≤ 8 * (o + 1) * (64 * ((Kz + 4) ^ 3 * Q ^ 3)) * (625 * X) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ kA) k12
      _ ≤ 8 * (o + 1) * (64 * W ^ 3) * (625 * X) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hKQ3))
      _ = 320000 * (o + 1) * (W ^ 3 * X) := by ring
  have g2 := gev opsX
  have g3 := gev opsL
  have g4 : 5000 * ((cL + 1) ^ 3 * Q ^ 3 * X) ≤ 5000 * (W ^ 3 * X) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcQ3)
  have hcE : 3 * (3 * ((Zi + 12 + L) + (Z + 1) + 1) + cB (Z + 1)) ≤ 9 * X + 144 * W ^ 2 := by
    have : (Z + 2) ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have g5 : L * (3 * (3 * ((Zi + 12 + L) + (Z + 1) + 1) + cB (Z + 1))) + L * (2 * (Z + 1)) ≤
      200 * (W ^ 3 * X) := by
    have a : L * (3 * (3 * ((Zi + 12 + L) + (Z + 1) + 1) + cB (Z + 1))) ≤ W * (9 * X + 144 * W ^ 2) :=
      Nat.mul_le_mul (by omega) hcE
    have b : L * (2 * (Z + 1)) ≤ W * (2 * W) := Nat.mul_le_mul (by omega) (by omega)
    have c : W * (9 * X + 144 * W ^ 2) + W * (2 * W) = 9 * (W * X) + 144 * W ^ 3 + 2 * W ^ 2 := by ring
    have d : W * X ≤ W ^ 3 * X := Nat.mul_le_mul_right _ (hW2.trans hW23)
    omega
  have hfin : 10 ^ 12 * ((Kz + 4) ^ 3 * (opsX + opsL + 1) * (cL + 1) ^ 3) * B * X ≥
      10 ^ 12 * (opsX + opsL + 1) * (W ^ 3 * X) := by
    rw [← hW3]
    have := Nat.mul_le_mul_left ((Kz + 4) ^ 3 * (cL + 1) ^ 3) hB
    calc 10 ^ 12 * (opsX + opsL + 1) * ((Kz + 4) ^ 3 * (cL + 1) ^ 3 * Q ^ 3 * X) =
          10 ^ 12 * (opsX + opsL + 1) * ((Kz + 4) ^ 3 * (cL + 1) ^ 3 * Q ^ 3) * X := by ring
      _ ≤ 10 ^ 12 * (opsX + opsL + 1) * ((Kz + 4) ^ 3 * (cL + 1) ^ 3 * B) * X :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
      _ = _ := by ring
  have e10 : (10 : ℕ) ^ 12 = 1000000000000 := by norm_num
  rw [e10] at hfin ⊢
  have e2 : 320000 * (opsX + 1) * (W ^ 3 * X) + 320000 * (opsL + 1) * (W ^ 3 * X) ≤
      640000 * (opsX + opsL + 1) * (W ^ 3 * X) := by
    have : 320000 * (opsX + 1) + 320000 * (opsL + 1) ≤ 640000 * (opsX + opsL + 1) := by omega
    calc 320000 * (opsX + 1) * (W ^ 3 * X) + 320000 * (opsL + 1) * (W ^ 3 * X) =
          (320000 * (opsX + 1) + 320000 * (opsL + 1)) * (W ^ 3 * X) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ this
  have e3 : 625000000 * (W ^ 3 * X) + 5000 * (W ^ 3 * X) + 200 * (W ^ 3 * X) ≤
      625005200 * (opsX + opsL + 1) * (W ^ 3 * X) := by
    calc 625000000 * (W ^ 3 * X) + 5000 * (W ^ 3 * X) + 200 * (W ^ 3 * X) = 625005200 * 1 * (W ^ 3 * X) := by
          ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have e4 : 640000 * (opsX + opsL + 1) * (W ^ 3 * X) + 625005200 * (opsX + opsL + 1) * (W ^ 3 * X) ≤
      1000000000000 * (opsX + opsL + 1) * (W ^ 3 * X) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  omega

/-! ### The table -/

/-- The program: setup, `X`, `len`, then the table writer with the body `mgB`. -/
def mgP (Kz : ℕ) (eX el : AE) (A b : ℕ) : Prog :=
  .seq (setupP b Kz)
    (.seq (W1ga.evP b 3 (b + 7) (b + 16) (b + 12) eX)
      (.seq (W1ga.evP b 3 (b + 7) (b + 16) (b + 8) el)
        (wrLoop A (b + 10) (b + 9) (b + 8) (mgB (b + 9) (b + 11) (b + 10) (b + 12)))))

/-- **The table `i ↦ ⌊(X + i)/(i + 1)⌋` has a writer.** -/
theorem mgTab (eX el : AE) (X len : ℕ → ℕ → ℕ) (Kz cL : ℕ)
    (hXv : ∀ n p, eX.eval [n, p, Prm.J n] = X n p) (hl : ∀ n p, el.eval [n, p, Prm.J n] = len n p)
    (hLX : ∀ n p, eX.Lt [n, p, Prm.J n] (Kz * (n + p + 1) + 2))
    (hLl : ∀ n p, el.Lt [n, p, Prm.J n] (Kz * (n + p + 1) + 2))
    (hlen : ∀ n p, len n p ≤ cL * (n + p + 1)) (hs1 : W1ga.scr eX ≤ 4000) (hs2 : W1ga.scr el ≤ 4000) :
    TabW (fun n p i => if i < len n p then (((X n p + i) / (i + 1) : ℕ) : ℤ) else 0) := by
  refine ⟨fun A b _ => mgP Kz eX el A b,
    10 ^ 12 * ((Kz + 4) ^ 3 * (eX.ops + el.ops + 1) * (cL + 1) ^ 3),
    fun A b a Zi hb hA hZ n p s hs => ?_⟩
  obtain ⟨h0, h1, hA0⟩ := hs
  set Q := n + p + 1 with hQ
  set L := len n p with hLdef
  set XX := X n p with hXdef
  set Z := Kz * Q + 2 with hZdef
  have hbig : 4096 * 2 ^ Zi = 2 ^ (Zi + 12) := by rw [pow_add]; ring
  have hb12 : ∀ j, j ≤ b + 5000 → j < 2 ^ (Zi + 12) := fun j hj => by omega
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := setupP_spec n p b Kz (Zi + 12) hb (hb12 _ (by omega)) s h0 h1
  set s1 := ((setupP b Kz).run s).val with hs1
  have hAt1 : W1ga.AtomsAt s1 b [n, p, Prm.J n] (b + 7) Z := by
    refine ⟨fun i hi => ?_, by rw [u4]⟩
    simp only [List.length_cons, List.length_nil] at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · simpa using u1
    · simpa using u2
    · simpa using u3
  obtain ⟨⟨v1, v2, v3, v4⟩, vc⟩ := W1ga.evP_spec b 3 (b + 7) (b + 16) (b + 12) eX [n, p, Prm.J n] Z (Zi + 12)
    rfl (by omega) (by omega) (by omega) (hLX n p) (hb12 _ (by omega)) (hb12 _ (by omega)) s1 hAt1
  set s2 := ((W1ga.evP b 3 (b + 7) (b + 16) (b + 12) eX).run s1).val with hs2
  have hAt2 : W1ga.AtomsAt s2 b [n, p, Prm.J n] (b + 7) Z := by
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil] at hi
      rw [v2 (b + i) (by omega) (Or.inl (by omega))]; exact hAt1.1 i (by simpa using hi)
    · rw [v2 (b + 7) (by omega) (Or.inl (by omega))]; exact hAt1.2
  obtain ⟨⟨x1, x2, x3, x4⟩, xc⟩ := W1ga.evP_spec b 3 (b + 7) (b + 16) (b + 8) el [n, p, Prm.J n] Z (Zi + 12)
    rfl (by omega) (by omega) (by omega) (hLl n p) (hb12 _ (by omega)) (hb12 _ (by omega)) s2 hAt2
  set s3 := ((W1ga.evP b 3 (b + 7) (b + 16) (b + 8) el).run s2).val with hs3
  have s3_8 : s3.reg (b + 8) = (L : ℤ) := by rw [x1, hl]
  have s3_12 : s3.reg (b + 12) = (XX : ℤ) := by
    rw [x2 (b + 12) (by omega) (Or.inl (by omega)), v1, hXv]
  have s3r : ∀ j, j < b → s3.reg j = s.reg j := fun j hj => by
    rw [x2 j (by omega) (Or.inl (by omega)), v2 j (by omega) (Or.inl (by omega)), u5 j (Or.inl hj)]
  have s3a : s3.arr = s.arr := by rw [x3, v3, u6]
  have s3o : s3.out = s.out := by rw [x4, v4, u7]
  have hXZ : XX < 2 ^ Z := by rw [hXdef, ← hXv]; exact lt_of_Lt (by omega) eX (hLX n p)
  have hLZ : L < 2 ^ Z := by rw [hLdef, ← hl]; exact lt_of_Lt (by omega) el (hLl n p)
  have hZ1 : 2 ^ (Z + 1) = 2 * 2 ^ Z := by rw [pow_succ]; ring
  -- the loop
  let I : ℕ → St → Prop := fun _ t => t.reg (b + 12) = XX ∧
    (∀ j < b, t.reg j = s.reg j) ∧ (∀ B, B ≠ A → t.arr B = s.arr B) ∧ t.out = s.out
  have hLlt : L < 2 ^ L := Nat.lt_two_pow_self
  have hZw : ∀ j, j ≤ b + 5000 → j < 2 ^ (Zi + 12 + L) := fun j hj =>
    lt_of_lt_of_le (hb12 j hj) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hloop := wrLoopI_spec A (b + 10) (b + 9) (b + 8) (mgB (b + 9) (b + 11) (b + 10) (b + 12)) L
    (Zi + 12 + L) (Z + 1) (3 * (3 * ((Zi + 12 + L) + (Z + 1) + 1) + cB (Z + 1)))
    (fun k => (((XX + k) / (k + 1) : ℕ) : ℤ)) I (by omega)
    (lt_of_lt_of_le (show A < 2 ^ Zi by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (hZw _ (by omega)) (hZw _ (by omega)) (hZw _ (by omega))
    (lt_of_lt_of_le hLlt (Nat.pow_le_pow_right (by norm_num) (by omega))) (by omega)
    (fun k hk => by rw [Int.natAbs_natCast]; have := Nat.div_le_self (XX + k) (k + 1); omega)
    (fun k hk t ⟨⟨it1, it2, it3, it4⟩, itj⟩ => by
      obtain ⟨d1, d2⟩ := mgB_spec (b + 9) (b + 11) (b + 10) (b + 12) (Zi + 12 + L) (Z + 1) XX k (by omega)
        (by omega) (hZw _ (by omega)) (hZw _ (by omega)) (hZw _ (by omega)) (hZw _ (by omega)) (by omega)
        t it1 itj
      rw [d1]
      refine ⟨⟨?_, ?_, rfl, ?_, ?_, ?_, ?_⟩, d2⟩
      · rw [reg_set, ite_eq_right (by omega), reg_set, ite_eq_right (by omega), reg_set, ite_eq_right (by omega),
          itj]
      · rw [reg_set, ite_eq_left rfl]
      · show (Function.update _ (b + 10) _) (b + 12) = _
        rw [Function.update_of_ne (by omega)]
        show ((((t.setReg (b + 9) _).setReg (b + 11) _).setReg (b + 9) _).reg (b + 12)) = _
        rw [reg_set, ite_eq_right (by omega), reg_set, ite_eq_right (by omega), reg_set, ite_eq_right (by omega),
          it1]
      · intro j hj
        show (Function.update _ (b + 10) _) j = _
        rw [Function.update_of_ne (by omega)]
        show ((((t.setReg (b + 9) _).setReg (b + 11) _).setReg (b + 9) _).reg j) = _
        rw [reg_set, ite_eq_right (by omega), reg_set, ite_eq_right (by omega), reg_set, ite_eq_right (by omega),
          it2 j hj]
      · intro B hB
        show (Function.update _ A _) B = _
        rw [Function.update_of_ne hB]; exact it3 B hB
      · exact it4)
  have hpre : I 0 (s3.setReg (b + 10) 0) ∧ s3.reg (b + 8) = L ∧ ∀ i, s3.arr A i = 0 := by
    refine ⟨⟨?_, fun j hj => ?_, fun B _ => ?_, s3o⟩, s3_8, fun i => ?_⟩
    · rw [reg_set, ite_eq_right (by omega)]; exact s3_12
    · rw [reg_set, ite_eq_right (by omega)]; exact s3r j hj
    · show s3.arr B = s.arr B; rw [s3a]
    · rw [s3a]; exact hA0 i
  obtain ⟨⟨⟨_, z2, z3, z4⟩, z5⟩, zc⟩ := hloop s3 hpre
  have hrun : ((mgP Kz eX el A b).run s).val =
      ((wrLoop A (b + 10) (b + 9) (b + 8) (mgB (b + 9) (b + 11) (b + 10) (b + 12))).run s3).val := by
    simp only [mgP, run_seq_val, ← hs1, ← hs2, ← hs3]
  refine ⟨⟨fun i => by rw [hrun, z5 i], fun j hj => by rw [hrun]; exact z2 j hj,
    fun B _ hB => by rw [hrun]; exact z3 B hB, by rw [hrun]; exact z4⟩, ?_⟩
  simp only [mgP, run_seq_cost, ← hs1, ← hs2, ← hs3]
  have hQ1 : 1 ≤ Q := by omega
  have hZ2 : Z + 2 ≤ (Kz + 4) * Q := by rw [hZdef, add_mul]; omega
  have hL1 : L + 1 ≤ (cL + 1) * Q := by
    have h := hlen n p
    rw [← hQ, ← hLdef] at h
    rw [add_one_mul]; omega
  exact mgTab_arith hQ1 hZ2 hL1 (Q3_le_BdG n p) u8 vc xc zc

ae_def mgX (n p : ℕ) : ([n, p, Prm.J n]) ↦ (2 ^ WireR.tDw n p (RS.rCh n p))

theorem mgX_wf : mgX.wf 1 ca0 = true := by decide
theorem mgX_mx : mgX.mx ca0 ≤ 788796 := by decide
theorem mgX_scr : W1ga.scr mgX ≤ 4000 := by decide

/-- **`envWRb`'s natural table `0`** (`mg t_D (j + 1)`, `j < L`). -/
theorem tab_tn0 : TabW (fun n p i => (((EWR n p).tn 0 i : ℕ) : ℤ)) := by
  have h := mgTab mgX lL (fun n p => 2 ^ WireR.tDw n p (RS.rCh n p)) (fun n p => Prm.L n p) (2000 * 788796)
    (2000 * 13) (fun n p => mgX_val n p) (fun n p => lL_val n p) (lt_of_static0 mgX mgX_wf mgX_mx)
    (lt_of_static0 lL lL_wf (K := 788796) (lL_mx.trans (by norm_num)))
    (fun n p => by rw [← lL_val n p]; exact le_of_static0 lL lL_st n p) mgX_scr lL_scr
  have e : (fun n p i => (((EWR n p).tn 0 i : ℕ) : ℤ)) =
      (fun n p i => if i < Prm.L n p then
        (((2 ^ WireR.tDw n p (RS.rCh n p) + i) / (i + 1) : ℕ) : ℤ) else 0) := by
    funext n p i
    show ((WRowT.tnRb n p (RS.rCh n p) 0 i : ℕ) : ℤ) = _
    unfold WRowT.tnRb WRowT.tnRng WRowT.tnR
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hlen : (RowT.mgL (WRowT.Rl n p (RS.rCh n p) 0)).length = Prm.L n p := by
      simp [RowT.mgL, WireR.rP]
    rw [hlen]
    by_cases hi : i < Prm.L n p
    · rw [ite_eq_left hi, ite_eq_left hi]
      unfold RowT.mgL
      rw [getD_map_range _ _ (by simpa [WireR.rP] using hi)]
      show (((2 ^ WireR.tDw n p (RS.rCh n p) + (i + 1) - 1) / (i + 1) : ℕ) : ℤ) = _
      have hy : ∀ y : ℕ, y + (i + 1) - 1 = y + i := fun y => by omega
      rw [hy]
    · rw [ite_eq_right hi, ite_eq_right hi]; rfl
  rw [e]; exact h

end W1gd

end IBC

end LinearQuerySynthesis

