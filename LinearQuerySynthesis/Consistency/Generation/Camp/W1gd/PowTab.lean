import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.Setup

set_option autoImplicit false

/-!
**`powTab`**: for a length `len n p` given by a package expression `e` over the atoms `[n, p, J n]` (value
width `Kz (n + p + 1) + 2`, `len ≤ cL (n + p + 1)`), the table `i ↦ 2^i` (`i < len`, zero beyond) has a writer
(`TabW`) at the budget `BdG`. The program: the setup (atoms and width), the evaluator `evP` for the length,
then the indexed table writer whose body copies the running power `w` and doubles it.

* `loop_arith`, `opC_le`: the polynomial bounds of the loop and of the evaluator's node charge.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gd

open Exec Gen W1jB

/-! ### Arithmetic -/

theorem opC_le {Z Kz Q : ℕ} (hZ : Z + 2 ≤ (Kz + 4) * Q) : AE.opC Z ≤ 64 * ((Kz + 4) ^ 3 * Q ^ 3) := by
  have h1 : cB (Z + 1) ≤ 16 * (Z + 2) ^ 2 := cB_le_sq (Z + 1)
  have h2 : AE.opC Z = 4 * (Z + 2) * cB (Z + 1) := rfl
  have h3 : (Z + 2) ^ 3 ≤ ((Kz + 4) * Q) ^ 3 := Nat.pow_le_pow_left hZ 3
  calc AE.opC Z = 4 * (Z + 2) * cB (Z + 1) := h2
    _ ≤ 4 * (Z + 2) * (16 * (Z + 2) ^ 2) := Nat.mul_le_mul_left _ h1
    _ = 64 * (Z + 2) ^ 3 := by ring
    _ ≤ 64 * ((Kz + 4) * Q) ^ 3 := Nat.mul_le_mul_left _ h3
    _ = 64 * ((Kz + 4) ^ 3 * Q ^ 3) := by ring

/-- The time of the table writer at width `Zi + 12 + L`, data width `L + 1`. -/
theorem loop_arith {L Zi Q Y : ℕ} (hL : L + 1 ≤ Y * Q) (hQ : 1 ≤ Q) (hY : 1 ≤ Y) :
    (3 * (Zi + 12 + L) + 4) + L * (3 * cB (Zi + 12 + L) +
      (5 * ((Zi + 12 + L) + (L + 1) + 1) + cB (L + 1)) + 10 * (Zi + 12 + L) + 2 * (L + 1) + 8) ≤
      5000 * (Y ^ 3 * Q ^ 3 * cB Zi) := by
  obtain ⟨hZc, h4c⟩ := le_cB Zi
  set X := cB Zi with hX
  have c1 : cB (Zi + 12 + L) ≤ 1250 * X + 32 * (L + 1) ^ 2 := by
    have a := _root_.LinearQuerySynthesis.IBC.W1gb.cB_add (Zi + 12) L
    have b := cB_12 Zi
    have c := cB_le_sq L
    omega
  have c2 : cB (L + 1) ≤ 16 * (L + 2) ^ 2 := cB_le_sq (L + 1)
  set P := Y * Q with hP
  have hP1 : 1 ≤ P := Nat.one_le_iff_ne_zero.2 (by positivity)
  have q1 : (L + 1) ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hL 2
  have q2 : (L + 2) ^ 2 ≤ 4 * P ^ 2 := by
    have := Nat.pow_le_pow_left (show L + 2 ≤ 2 * P by omega) 2
    calc (L + 2) ^ 2 ≤ (2 * P) ^ 2 := this
      _ = 4 * P ^ 2 := by ring
  have hPP : P ≤ P ^ 2 := Nat.le_self_pow (by norm_num) P
  have hP2X : P ^ 2 ≤ P ^ 2 * X := Nat.le_mul_of_pos_right _ (by omega)
  have hXP : X ≤ P ^ 2 * X := Nat.le_mul_of_pos_left _ (by positivity)
  have inner : 3 * cB (Zi + 12 + L) + (5 * ((Zi + 12 + L) + (L + 1) + 1) + cB (L + 1)) +
      10 * (Zi + 12 + L) + 2 * (L + 1) + 8 ≤ 4200 * (P ^ 2 * X) := by
    omega
  have outer : 3 * (Zi + 12 + L) + 4 ≤ 50 * (P ^ 2 * X) := by omega
  have hP3 : P ^ 3 = Y ^ 3 * Q ^ 3 := by rw [hP]; ring
  have h3 : L * (4200 * (P ^ 2 * X)) ≤ P * (4200 * (P ^ 2 * X)) := Nat.mul_le_mul_right _ (by omega)
  have h4 : P * (4200 * (P ^ 2 * X)) = 4200 * (P ^ 3 * X) := by ring
  have h5 : 50 * (P ^ 2 * X) ≤ 50 * (P ^ 3 * X) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hP1 (by norm_num)))
  have h6 : Y ^ 3 * Q ^ 3 * X = P ^ 3 * X := by rw [hP3]
  rw [h6]
  have := Nat.mul_le_mul_left L inner
  omega

/-- The time of the power table. -/
theorem powTab_arith {Kz cL ops Q L Zi Z c1 c2 c3 c4 B : ℕ} (hQ1 : 1 ≤ Q) (hZ : Z + 2 ≤ (Kz + 4) * Q)
    (hL : L + 1 ≤ (cL + 1) * Q) (hB : Q ^ 3 ≤ B)
    (h1 : c1 ≤ 1000000 * (Kz + 4) ^ 2 * Q ^ 3 * cB (Zi + 12))
    (h2 : c2 ≤ 8 * (ops + 1) * AE.opC Z * cB (Zi + 12))
    (h3 : c3 ≤ Zi + 16)
    (h4 : c4 ≤ (3 * (Zi + 12 + L) + 4) + L * (3 * cB (Zi + 12 + L) +
      (5 * ((Zi + 12 + L) + (L + 1) + 1) + cB (L + 1)) + 10 * (Zi + 12 + L) + 2 * (L + 1) + 8)) :
    c1 + (c2 + (c3 + c4)) ≤ 1000000000 * ((Kz + 4) ^ 3 * (ops + 1) * (cL + 1) ^ 3) * B * cB Zi := by
  obtain ⟨hZc, h4c⟩ := le_cB Zi
  have k12 : cB (Zi + 12) ≤ 625 * cB Zi := cB_12 Zi
  have kA := opC_le (Z := Z) (Kz := Kz) (Q := Q) hZ
  have kL := loop_arith (L := L) (Zi := Zi) (Q := Q) (Y := cL + 1) hL hQ1 (by omega)
  have f1 : 1 ≤ (Kz + 4) ^ 3 * (ops + 1) * (cL + 1) ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
  generalize hX : cB Zi = X at *
  generalize hF : (Kz + 4) ^ 3 * (ops + 1) * (cL + 1) ^ 3 = F at *
  have hM : F * Q ^ 3 * X ≤ F * B * X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB)
  have g1 : 1000000 * (Kz + 4) ^ 2 * Q ^ 3 * cB (Zi + 12) ≤ 625000000 * (F * Q ^ 3 * X) := by
    have a : (Kz + 4) ^ 2 ≤ F := by
      rw [← hF]
      have : (Kz + 4) ^ 2 ≤ (Kz + 4) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      calc (Kz + 4) ^ 2 ≤ (Kz + 4) ^ 3 * 1 * 1 := by simpa using this
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.one_le_pow _ _ (by omega))
    calc 1000000 * (Kz + 4) ^ 2 * Q ^ 3 * cB (Zi + 12) ≤ 1000000 * F * Q ^ 3 * (625 * X) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)) k12
      _ = 625000000 * (F * Q ^ 3 * X) := by ring
  have g2 : 8 * (ops + 1) * AE.opC Z * cB (Zi + 12) ≤ 320000 * (F * Q ^ 3 * X) := by
    have a : (ops + 1) * (Kz + 4) ^ 3 ≤ F := by
      rw [← hF]
      calc (ops + 1) * (Kz + 4) ^ 3 = (Kz + 4) ^ 3 * (ops + 1) * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    calc 8 * (ops + 1) * AE.opC Z * cB (Zi + 12) ≤ 8 * (ops + 1) * (64 * ((Kz + 4) ^ 3 * Q ^ 3)) * (625 * X) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ kA) k12
      _ = 320000 * (((ops + 1) * (Kz + 4) ^ 3) * Q ^ 3 * X) := by ring
      _ ≤ 320000 * (F * Q ^ 3 * X) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a))
  have hXM : X ≤ F * Q ^ 3 * X := by
    calc X = 1 * 1 * X := by ring
      _ ≤ F * Q ^ 3 * X := Nat.mul_le_mul_right _ (Nat.mul_le_mul f1 (Nat.one_le_pow _ _ hQ1))
  have g4 : 5000 * ((cL + 1) ^ 3 * Q ^ 3 * X) ≤ 5000 * (F * Q ^ 3 * X) := by
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
    rw [← hF]
    calc (cL + 1) ^ 3 = 1 * (cL + 1) ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.2 (by positivity))
  have e1 : 1000000000 * F * B * X = 1000000000 * (F * B * X) := by ring
  rw [e1]
  omega

/-! ### The doubling body -/

/-- The body: `v := w; w := w + w`. -/
def dblB (v w : ℕ) : Prog := .seq (.ins (.mov (.reg v) (.reg w))) (.ins (.op .add (.reg w) (.reg w) (.reg w)))

theorem dblB_spec (v w Zw D k : ℕ) (hvw : v ≠ w) (hv : v < 2 ^ Zw) (hw : w < 2 ^ Zw) (hkD : k + 1 < D)
    (s : St) (hk : s.reg w = (2 : ℤ) ^ k) :
    ((dblB v w).run s).val = (s.setReg v ((2 : ℤ) ^ k)).setReg w ((2 : ℤ) ^ (k + 1)) ∧
    ((dblB v w).run s).cost ≤ 5 * (Zw + D + 1) + cB D := by
  have hpk : ((2 : ℤ) ^ k).natAbs < 2 ^ D := by
    rw [Int.natAbs_pow]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpk1 : ((2 : ℤ) ^ (k + 1)).natAbs < 2 ^ D := by
    rw [Int.natAbs_pow]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  set s1 := s.setReg v ((2 : ℤ) ^ k) with hs1
  have e1 : ((Prog.ins (.mov (.reg v) (.reg w))).run s).val = s1 := by
    rw [(run_movRR v w s).1, hk]
  have r1 : s1.reg w = (2 : ℤ) ^ k := by rw [hs1, reg_set, ite_eq_right (Ne.symm hvw), hk]
  have e2 : ((Prog.ins (.op .add (.reg w) (.reg w) (.reg w))).run s1).val =
      s1.setReg w ((2 : ℤ) ^ (k + 1)) := by
    rw [run_op_val]; show s1.setReg w (s1.reg w + s1.reg w) = _; rw [r1, pow_succ]; ring_nf
  refine ⟨by simp only [dblB, run_seq_val, e1, e2], ?_⟩
  simp only [dblB, run_seq_cost, e1]
  have c1 : ((Prog.ins (.mov (.reg v) (.reg w))).run s).cost ≤ 2 * (Zw + D + 1) := by
    rw [(run_movRR v w s).2, hk]
    have := acc_le hw hpk; have := acc_le hv hpk; omega
  have hr : (s1.reg w + s1.reg w).natAbs < 2 ^ D := by
    rw [r1, ← two_mul, ← pow_succ']; exact hpk1
  have c2 := op_cost .add w (.reg w) (.reg w) s1 (Zi := Zw) (D := D) hw ⟨hw, by rw [r1]; exact hpk⟩
    ⟨hw, by rw [r1]; exact hpk⟩ hr
  omega

/-! ### The table of powers -/

/-- The program of the power table: setup, length, `w := 1`, the table writer with the doubling body. -/
def powP (Kz : ℕ) (e : AE) (A b : ℕ) : Prog :=
  .seq (setupP b Kz)
    (.seq (W1ga.evP b 3 (b + 7) (b + 16) (b + 8) e)
      (.seq (.ins (.mov (.reg (b + 11)) (.imm 1)))
        (wrLoop A (b + 10) (b + 9) (b + 8) (dblB (b + 9) (b + 11)))))

/-- **A table of powers of two of an expression length has a writer.** -/
theorem powTab (e : AE) (len : ℕ → ℕ → ℕ) (Kz cL : ℕ)
    (hval : ∀ n p, e.eval [n, p, Prm.J n] = len n p)
    (hLt : ∀ n p, e.Lt [n, p, Prm.J n] (Kz * (n + p + 1) + 2))
    (hlen : ∀ n p, len n p ≤ cL * (n + p + 1)) (hscr : W1ga.scr e ≤ 4000) :
    TabW (fun n p i => if i < len n p then (2 : ℤ) ^ i else 0) := by
  refine ⟨fun A b _ => powP Kz e A b,
    1000000000 * ((Kz + 4) ^ 3 * (e.ops + 1) * (cL + 1) ^ 3), fun A b a Zi hb hA hZ n p s hs => ?_⟩
  obtain ⟨h0, h1, hA0⟩ := hs
  set Q := n + p + 1 with hQ
  set L := len n p with hLdef
  set Z := Kz * Q + 2 with hZdef
  have hZi1 : b + 1 ≤ 2 ^ Zi := by omega
  have hbig : 4096 * 2 ^ Zi = 2 ^ (Zi + 12) := by rw [pow_add]; ring
  have hb12 : ∀ j, j ≤ b + 5000 → j < 2 ^ (Zi + 12) := fun j hj => by omega
  -- the setup
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := setupP_spec n p b Kz (Zi + 12) hb (hb12 _ (by omega)) s h0 h1
  set s1 := ((setupP b Kz).run s).val with hs1
  -- the length
  have hAt : W1ga.AtomsAt s1 b [n, p, Prm.J n] (b + 7) Z := by
    refine ⟨fun i hi => ?_, by rw [u4]⟩
    simp only [List.length_cons, List.length_nil] at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · simpa using u1
    · simpa using u2
    · simpa using u3
  obtain ⟨⟨v1, v2, v3, v4⟩, vc⟩ := W1ga.evP_spec b 3 (b + 7) (b + 16) (b + 8) e [n, p, Prm.J n] Z (Zi + 12)
    rfl (by omega) (by omega) (by omega) (hLt n p) (hb12 _ (by omega)) (hb12 _ (by omega)) s1 hAt
  set s2 := ((W1ga.evP b 3 (b + 7) (b + 16) (b + 8) e).run s1).val with hs2
  have s2_8 : s2.reg (b + 8) = (L : ℤ) := by rw [v1, hval]
  -- `w := 1`
  set s3 := s2.setReg (b + 11) 1 with hs3
  have e3 : ((Prog.ins (.mov (.reg (b + 11)) (.imm 1))).run s2).val = s3 := rfl
  have c3 : ((Prog.ins (.mov (.reg (b + 11)) (.imm 1))).run s2).cost ≤ Zi + 16 := by
    show (1 : ℤ).natAbs.size + 1 + acc (b + 11) 1 ≤ _
    have := acc_le (hb12 (b + 11) (by omega)) (show (1 : ℤ).natAbs < 2 ^ 1 by decide)
    have : (1 : ℤ).natAbs.size + 1 = 2 := by decide
    omega
  have s3r : ∀ j, j < b → s3.reg j = s.reg j := fun j hj => by
    rw [hs3, reg_set, ite_eq_right (by omega), v2 j (by omega) (Or.inl (by omega)), u5 j (Or.inl hj)]
  have s3a : s3.arr = s.arr := by
    show s2.arr = s.arr; rw [v3, u6]
  have s3o : s3.out = s.out := by
    show s2.out = s.out; rw [v4, u7]
  -- the loop
  let I : ℕ → St → Prop := fun k t => t.reg (b + 11) = (2 : ℤ) ^ k ∧ (∀ j < b, t.reg j = s.reg j) ∧
    (∀ B, B ≠ A → t.arr B = s.arr B) ∧ t.out = s.out
  have hLlt : L < 2 ^ L := Nat.lt_two_pow_self
  have hZw : ∀ j, j ≤ b + 5000 → j < 2 ^ (Zi + 12 + L) := fun j hj =>
    lt_of_lt_of_le (hb12 j hj) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hloop := wrLoopI_spec A (b + 10) (b + 9) (b + 8) (dblB (b + 9) (b + 11)) L (Zi + 12 + L) (L + 1)
    (5 * ((Zi + 12 + L) + (L + 1) + 1) + cB (L + 1)) (fun k => (2 : ℤ) ^ k) I (by omega)
    (lt_of_lt_of_le (show A < 2 ^ Zi by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (hZw _ (by omega)) (hZw _ (by omega)) (hZw _ (by omega))
    (lt_of_lt_of_le hLlt (Nat.pow_le_pow_right (by norm_num) (by omega))) (by omega)
    (fun k hk => by rw [Int.natAbs_pow]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
    (fun k hk t ⟨⟨it1, it2, it3, it4⟩, itj⟩ => by
      obtain ⟨d1, d2⟩ := dblB_spec (b + 9) (b + 11) (Zi + 12 + L) (L + 1) k (by omega) (hZw _ (by omega))
        (hZw _ (by omega)) (by omega) t it1
      rw [d1]
      refine ⟨⟨?_, ?_, rfl, ?_, ?_, ?_, ?_⟩, d2⟩
      · rw [reg_set, ite_eq_right (by omega), reg_set, ite_eq_right (by omega), itj]
      · rw [reg_set, ite_eq_right (by omega), reg_set, ite_eq_left rfl]
      · show (Function.update _ (b + 10) _) (b + 11) = _
        rw [Function.update_of_ne (by omega)]
        show (((t.setReg (b + 9) _).setReg (b + 11) ((2 : ℤ) ^ (k + 1))).reg (b + 11)) = _
        rw [reg_set, ite_eq_left rfl]
      · intro j hj
        show (Function.update _ (b + 10) _) j = _
        rw [Function.update_of_ne (by omega)]
        show (((t.setReg (b + 9) _).setReg (b + 11) _).reg j) = _
        rw [reg_set, ite_eq_right (by omega), reg_set, ite_eq_right (by omega), it2 j hj]
      · intro B hB
        show (Function.update _ A _) B = _
        rw [Function.update_of_ne hB]; exact it3 B hB
      · exact it4)
  have hpre : I 0 (s3.setReg (b + 10) 0) ∧ s3.reg (b + 8) = L ∧ ∀ i, s3.arr A i = 0 := by
    refine ⟨⟨?_, fun j hj => ?_, fun B _ => ?_, s3o⟩, ?_, fun i => ?_⟩
    · rw [reg_set, ite_eq_right (by omega), hs3, reg_set, ite_eq_left rfl]; norm_num
    · rw [reg_set, ite_eq_right (by omega)]; exact s3r j hj
    · show s3.arr B = s.arr B; rw [s3a]
    · rw [hs3, reg_set, ite_eq_right (by omega)]; exact s2_8
    · rw [s3a]; exact hA0 i
  obtain ⟨⟨⟨_, w2, w3, w4⟩, w5⟩, wc⟩ := hloop s3 hpre
  -- assembling
  have hrun : ((powP Kz e A b).run s).val =
      ((wrLoop A (b + 10) (b + 9) (b + 8) (dblB (b + 9) (b + 11))).run s3).val := by
    simp only [powP, run_seq_val, ← hs1, ← hs2, e3]
  refine ⟨⟨fun i => by rw [hrun, w5 i], fun j hj => by rw [hrun]; exact w2 j hj,
    fun B _ hB => by rw [hrun]; exact w3 B hB, by rw [hrun]; exact w4⟩, ?_⟩
  -- the time
  simp only [powP, run_seq_cost, ← hs1, ← hs2, e3]
  have hQ1 : 1 ≤ Q := by omega
  have hZ2 : Z + 2 ≤ (Kz + 4) * Q := by rw [hZdef, add_mul]; omega
  have hL1 : L + 1 ≤ (cL + 1) * Q := by
    have hl := hlen n p
    rw [← hQ, ← hLdef] at hl
    rw [add_one_mul]; omega
  exact powTab_arith hQ1 hZ2 hL1 (Q3_le_BdG n p) u8 vc c3 wc

end W1gd

end IBC

end LinearQuerySynthesis

