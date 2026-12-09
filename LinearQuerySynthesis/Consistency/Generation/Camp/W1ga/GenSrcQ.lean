import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Arith
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.SrcLoop
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.GenQ

set_option autoImplicit false

/-!
`sP b g = nsP b g srcE; revP (g + 3) …; (level registers by one evaluation of setE);
rep J (lvB (b + 100) (b + 4) (g + 5) (g + 7))`: the five numbers of `envSrcQ` into array `g`, its three natural
tables `n_l(i)`, `bL J (i + 1)`, `o_C(i)` into arrays `g + 3`, `g + 5`, `g + 7`. **`genSrcQ: W1jB.GenSrcQ`**.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ga

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB

/-- The level registers before the first level, over the atoms `n, p, J, gS, ZG, d₀`. -/
def setE : List AE :=
  [.atom 0, .atom 1, .atom 2, .lit 0, .atom 5, .sub (.atom 2) (.lit 1), .lit 0, .lit 0, .lit 0, .lit 0, .lit 0,
    .pw2 (.atom 0), .pw2 (.atom 0), .lit 0, .lit 0]

/-- The atoms of `setE`. -/
def aS (n p : ℕ) : List ℕ := [n, p, Prm.J n, gS n p, ZG n p, Prm.d₀ n]

theorem setE_lt (n p : ℕ) : ∀ e ∈ setE, e.Lt (aS n p) (ZG n p) := by
  have hZ := le_ZG n p
  have hZE := ZG_eq n p
  have hZ1 : 100000002 ≤ ZG n p := ZG_ge n p
  have hJ : Prm.J n + 1 ≤ Prm.Tb n p := (Prm.Tb_facts n p).2.1
  have hg := gS_le n p
  have hL := _root_.LinearQuerySynthesis.Prm.L1_le_T n p
  have hT : Prm.Tb n p ≤ ZG n p := by unfold ZG; omega
  have hd := PrmC.d0_lt n
  have hlt (x : ℕ) (h : x ≤ ZG n p) : x < 2 ^ ZG n p := lt_pow_ZG h
  have hgZ : gS n p ≤ ZG n p * ZG n p := hg.trans (Nat.mul_le_mul (by omega) (by omega))
  have hn : n < 2 ^ ZG n p := hlt n (by omega)
  intro e he
  simp only [setE, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hn
  · exact hlt p (by omega)
  · show Prm.J n < 2 ^ ZG n p; exact hlt _ (by omega)
  · exact Nat.two_pow_pos _
  · show Prm.d₀ n < 2 ^ ZG n p; exact hlt _ (by omega)
  · exact ⟨show Prm.J n < 2 ^ ZG n p from hlt _ (by omega), hlt 1 (by omega)⟩
  all_goals first
    | exact Nat.two_pow_pos _
    | exact ⟨hn, show n + 1 < ZG n p by omega⟩

theorem setE_val (n p : ℕ) : setE.map (AE.eval (aS n p)) =
    [n, p, Prm.J n, 0, Prm.d₀ n, Prm.J n - 1, 0, 0, 0, 0, 0, 2 ^ n, 2 ^ n, 0, 0] := rfl

theorem setE_ops : opsL setE ≤ 100 := by decide

/-- **The program of `envSrcQ`.** -/
def sP (b g : ℕ) : Prog :=
  .seq (nsP b g srcE) (.seq (revP (g + 3) (b + 20) (b + 21) (b + 22) (b + 23) (b + 24) (b + 2))
    (.seq (evPL b 6 (b + 4) (b + 200) (b + 100) setE) (.rep (.reg (b + 102)) (lvB (b + 100) (b + 4) (g + 5) (g + 7)))))

theorem pow_room2 (b a Zi : ℕ) (hb : 8 ≤ b) (ha : 12 ≤ a) (hZ : b + a < 2 ^ Zi) : b + 60000 < 2 ^ (Zi + 12) := by
  have e : 2 ^ (Zi + 12) = 2 ^ Zi * 4096 := by rw [pow_add]; norm_num
  rw [e]; omega

/-- The time of the level stage. -/
def lvCost (n p Zj : ℕ) : ℕ :=
  8 * (opsL setE + setE.length) * AE.opC (ZG n p) * cB Zj +
    (2 * (Zj + DL n p) + 2 + Prm.J n * (cB (Zj + DL n p) + lvStepCost n p Zj))

theorem BdG_ge2 (n p : ℕ) : (n + 1) * (n + p + 1) ^ 3 ≤ BdG n p := by
  have hV := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have hv2 : 1 ≤ vA2 n p ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hn : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  unfold BdG
  have : (n + 1) * (n + p + 1) ^ 3 ≤ (n + 1) ^ 3 * (n + p + 1) ^ 3 * vA2 n p ^ 2 := by
    calc (n + 1) * (n + p + 1) ^ 3 = (n + 1) * (n + p + 1) ^ 3 * 1 := by ring
      _ ≤ (n + 1) ^ 3 * (n + p + 1) ^ 3 * vA2 n p ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hn) hv2
  omega

set_option maxHeartbeats 2000000 in
theorem lvCost_le (n p Zi : ℕ) : lvCost n p (Zi + 12) ≤ 10 ^ 45 * ((n + 1) * (n + p + 1) ^ 3 * cB Zi) := by
  have hJ := Prm.J_le n
  set X := cB Zi with hX
  set N := n + p + 1 with hN
  have hX4 : 4 ≤ X := by rw [hX]; exact cB_ge Zi
  have hN1 : 1 ≤ N := by omega
  have hZj : Zi + 12 ≤ 4 * X := by rw [hX]; unfold cB; nlinarith
  have hcBZj : cB (Zi + 12) ≤ 625 * X := by rw [hX]; unfold cB; nlinarith
  have hZG : ZG n p ≤ 100000002 * N := by rw [ZG_eq]; omega
  have hDL : DL n p ≤ 100000012 * N := by show ZG n p + n + 10 ≤ _; omega
  have hcBDL : cB (DL n p) ≤ 4 * 300000000 ^ 2 * N ^ 2 := cB_le_sq _ (by omega)
  have hopZG : AE.opC (ZG n p) ≤ 16 * 300000000 ^ 3 * N ^ 3 := opC_le_cube _ (by omega)
  have hops2 : opsL [eOC, eC] + [eOC, eC].length ≤ 3000 := by
    have := eOC_ops; have := eC_ops
    have : opsL [eOC, eC] = eOC.ops + eC.ops := by simp [opsL]
    simp only [List.length_cons, List.length_nil]; omega
  have hopsS : opsL setE + setE.length ≤ 200 := by have := setE_ops; have : setE.length = 15 := rfl; omega
  have hN2 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by norm_num)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) _
  have Q2 : N ^ 2 * X ≤ N ^ 3 * X := Nat.mul_le_mul_right _ hN2
  have Q1 : N * X ≤ N ^ 2 * X := Nat.mul_le_mul_right _ hNN
  have Q0 : 1 * X ≤ N * X := Nat.mul_le_mul_right _ hN1
  have Qc : N ^ 2 * 1 ≤ N ^ 2 * X := Nat.mul_le_mul_left _ (by omega)
  have Qn : N * 1 ≤ N * X := Nat.mul_le_mul_left _ (by omega)
  -- one level
  have e1 : Zi + 12 + DL n p + 1 ≤ 200000000 * (N * X) := by omega
  have e2 : 3 * (Zi + 12 + DL n p + 1) + cB (DL n p) ≤ 10 ^ 18 * (N ^ 2 * X) := by
    have : cB (DL n p) * 1 ≤ (4 * 300000000 ^ 2 * N ^ 2) * X := Nat.mul_le_mul hcBDL (by omega)
    have : (4 * 300000000 ^ 2 * N ^ 2) * X = 4 * 300000000 ^ 2 * (N ^ 2 * X) := by ring
    omega
  have e3 : 8 * (opsL [eOC, eC] + [eOC, eC].length) * AE.opC (ZG n p) * cB (Zi + 12) ≤ 10 ^ 36 * (N ^ 3 * X) := by
    calc 8 * (opsL [eOC, eC] + [eOC, eC].length) * AE.opC (ZG n p) * cB (Zi + 12) ≤
          8 * 3000 * (16 * 300000000 ^ 3 * N ^ 3) * (625 * X) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hops2) hopZG) hcBZj
      _ = 8 * 3000 * (16 * 300000000 ^ 3) * 625 * (N ^ 3 * X) := by ring
      _ ≤ 10 ^ 36 * (N ^ 3 * X) := Nat.mul_le_mul_right _ (by norm_num)
  have e4 : Zi + 12 + DL n p + DL n p + 1 ≤ 300000000 * (N * X) := by omega
  have s1 : lvStepCost n p (Zi + 12) ≤ 2 * 10 ^ 36 * (N ^ 3 * X) := by
    unfold lvStepCost; omega
  have s2 : cB (Zi + 12 + DL n p) ≤ 10 ^ 21 * (N ^ 2 * X) := by
    have h1 := cB_add_le (Zi + 12) (DL n p)
    have h2 : cB (Zi + 12) * cB (DL n p) ≤ (625 * X) * (4 * 300000000 ^ 2 * N ^ 2) := Nat.mul_le_mul hcBZj hcBDL
    have h3 : (625 * X) * (4 * 300000000 ^ 2 * N ^ 2) = 625 * (4 * 300000000 ^ 2) * (N ^ 2 * X) := by ring
    have h4 : 625 * (4 * 300000000 ^ 2) * (N ^ 2 * X) ≤ 10 ^ 21 * (N ^ 2 * X) := Nat.mul_le_mul_right _ (by norm_num)
    omega
  have s3 : Prm.J n * (cB (Zi + 12 + DL n p) + lvStepCost n p (Zi + 12)) ≤ 10 ^ 39 * ((n + 1) * N ^ 3 * X) := by
    calc Prm.J n * (cB (Zi + 12 + DL n p) + lvStepCost n p (Zi + 12)) ≤
          (180 * (n + 1)) * (3 * 10 ^ 36 * (N ^ 3 * X)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 540 * 10 ^ 36 * ((n + 1) * N ^ 3 * X) := by ring
      _ ≤ 10 ^ 39 * ((n + 1) * N ^ 3 * X) := Nat.mul_le_mul_right _ (by norm_num)
  have s4 : 8 * (opsL setE + setE.length) * AE.opC (ZG n p) * cB (Zi + 12) ≤ 10 ^ 36 * (N ^ 3 * X) := by
    calc 8 * (opsL setE + setE.length) * AE.opC (ZG n p) * cB (Zi + 12) ≤
          8 * 3000 * (16 * 300000000 ^ 3 * N ^ 3) * (625 * X) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hopZG) hcBZj
      _ = 8 * 3000 * (16 * 300000000 ^ 3) * 625 * (N ^ 3 * X) := by ring
      _ ≤ 10 ^ 36 * (N ^ 3 * X) := Nat.mul_le_mul_right _ (by norm_num)
  have s5 : N ^ 3 * X ≤ (n + 1) * N ^ 3 * X := by
    calc N ^ 3 * X = 1 * N ^ 3 * X := by ring
      _ ≤ (n + 1) * N ^ 3 * X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have s6 : N * X ≤ N ^ 3 * X := Q1.trans Q2
  unfold lvCost
  omega

/-- **`GenSrcQ`, stronger**: no input promise (`EnvGenZB`), constant `KN + 10^12 + 10^45`. -/
theorem genSrcQ_Z : ∀ T, 3 ≤ T → ∀ g, 4 ≤ g →
    EnvGenZB BdG (fun n p _ => PermQT.envSrcQ n p (RS.rCh n p)) g T := by
  intro T hT g _
  refine ⟨fun b _ => sP b g, KN + 10 ^ 12 + 10 ^ 45, fun b a Zi hb ha hg hZ n p Uin s hs => ?_⟩
  obtain ⟨h0, h1, -, hz⟩ := hs
  obtain ⟨hbZ, hpw⟩ := pow_room b a Zi hb hZ
  have hbZ2 := pow_room2 b a Zi hb (by omega) hZ
  set Zj := Zi + 12 with hZj
  have hZ2 : 2 ≤ ZG n p := by have := ZG_ge n p; omega
  obtain ⟨⟨k1, k2, kb, kb1, kb2, kb3, kb4, kb5, c1, c2, c3⟩, hc⟩ :=
    nsP_ht b g Zj (by omega) hbZ (by omega) srcE srcE_wf srcE_mx srcE_ops (by decide) n p s h0 h1 s rfl
  set s1 := ((nsP b g srcE).run s).val with hs1
  -- the table n_l into g + 3
  let P1 : St → Prop := fun t => (∀ j < b + 6, t.reg j = s1.reg j) ∧ t.out = s.out ∧
    (∀ i, t.arr g i = s1.arr g i) ∧ ∀ A, A ≠ g → A ≠ g + 3 → t.arr A = s.arr A
  obtain ⟨⟨⟨f1, f2, f4, f5⟩, f6⟩, rc⟩ := revP_ht (g + 3) (b + 20) (b + 21) (b + 22) (b + 23) (b + 24) (b + 2)
    Zj n P1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun t B i v hB ⟨q1, q2, q4, q5⟩ => by
      subst hB
      refine ⟨q1, q2, fun i' => ?_, fun A hA hA3 => ?_⟩
      · rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (by omega), q4]
      · rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hA3, q5 A hA hA3])
    (fun t r v hr ⟨q1, q2, q4, q5⟩ =>
      ⟨fun j hj => by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), q1 j hj], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, q2],
        fun i => by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, q4], fun A hA hA3 => by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, q5 A hA hA3]⟩)
    (fun t t' ⟨q1, q2, q4, q5⟩ hr ha ho =>
      ⟨fun j hj => by rw [hr j (by omega) (by omega) (by omega) (by omega), q1 j hj], by rw [ho, q2],
        fun i => by rw [ha, q4], fun A hA hA3 => by rw [ha, q5 A hA hA3]⟩)
    (fun t ⟨q1, _, _, _⟩ => ⟨by rw [q1 0 (by omega), k1 0 (by omega), h0], by rw [q1 _ (by omega), kb2]⟩)
    s1 ⟨⟨fun _ _ => rfl, k2, fun _ => rfl, fun A hA _ => c3 A hA⟩,
      fun i => by rw [c3 (g + 3) (by omega), hz (g + 3) (by omega) (by omega) i]⟩
  set s2 := ((revP (g + 3) (b + 20) (b + 21) (b + 22) (b + 23) (b + 24) (b + 2)).run s1).val with hs2
  -- the level registers
  have hscr : b + 200 + scrL setE < 2 ^ Zj := by have := setE_ops; unfold scrL; omega
  obtain ⟨⟨v1, v2, v3, v4⟩, vc⟩ := evPL_spec b 6 (b + 4) (b + 200) (aS n p) (ZG n p) Zj rfl (by omega) (by omega)
    hZ2 setE (b + 100) (by simp [setE]) (by simp [setE]) (by simp [setE]) (setE_lt n p) hscr s2
    ⟨fun i hi => by
      rw [f1 _ (by simp [aS] at hi; omega)]
      rcases i with _ | _ | _ | _ | _ | _ | i
      · simpa [aS] using kb
      · simpa [aS] using kb1
      · simpa [aS] using kb2
      · simpa [aS] using kb3
      · simpa [aS] using kb4
      · simpa [aS] using kb5
      · exact absurd hi (by simp [aS]),
     by rw [f1 _ (by omega), kb4]⟩
  set s3 := ((evPL b 6 (b + 4) (b + 200) (b + 100) setE).run s2).val with hs3
  have hset (i : ℕ) (hi : i < 15) : s3.reg (b + 100 + i) =
      (([n, p, Prm.J n, 0, Prm.d₀ n, Prm.J n - 1, 0, 0, 0, 0, 0, 2 ^ n, 2 ^ n, 0, 0] : List ℕ).getD i 0 : ℤ) := by
    rw [v1 i (by simpa [setE] using hi), setE_val]
  -- the level loop
  let P : St → Prop := fun t => (∀ j < b, t.reg j = s.reg j) ∧ t.out = s.out ∧ (∀ i, t.arr g i = s1.arr g i) ∧
    (∀ i, t.arr (g + 3) i = s2.arr (g + 3) i) ∧
    ∀ A, A ≠ g → A ≠ g + 3 → A ≠ g + 5 → A ≠ g + 7 → t.arr A = s.arr A
  have hP3 : P s3 := ⟨fun j hj => by rw [v2 j (Or.inl (by omega)) (Or.inl (by omega)), f1 j (by omega), k1 j hj],
    by rw [v4, f2], fun i => by rw [v3, f4], fun i => by rw [v3],
    fun A hA hA3 _ _ => by rw [v3, f5 A hA hA3]⟩
  have hI0 : LvInv (b + 100) (b + 4) (g + 5) (g + 7) n p P 0 s3 := by
    refine ⟨hP3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_⟩
    · simpa using hset 0 (by omega)
    · simpa using hset 1 (by omega)
    · simpa using hset 2 (by omega)
    · simpa using hset 3 (by omega)
    · simpa using hset 4 (by omega)
    · simpa using hset 10 (by omega)
    · rw [v2 _ (Or.inl (by omega)) (Or.inl (by omega)), f1 _ (by omega), kb4]
    · simpa using hset 5 (by omega)
    · rw [hset 11 (by omega)]; rfl
    · rw [hset 12 (by omega)]; rfl
    · simpa using hset 14 (by omega)
    · simpa using hset 13 (by omega)
    · rw [ite_eq_right (by omega), v3, f5 _ (by omega) (by omega), hz _ (by omega) (by omega) i]
    · rw [ite_eq_right (by omega), v3, f5 _ (by omega) (by omega), hz _ (by omega) (by omega) i]
  have hDL : 2 ^ DL n p ≤ 2 ^ (Zj + DL n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hZw : 2 ^ Zj ≤ 2 ^ (Zj + DL n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hJD := (DL_facts n p).2.1
  obtain ⟨g1, g2⟩ := _root_.LinearQuerySynthesis.IBC.W12m.rep_spec (b + 102) (lvB (b + 100) (b + 4) (g + 5) (g + 7)) (Prm.J n) (Zj + DL n p)
    (lvStepCost n p Zj) (LvInv (b + 100) (b + 4) (g + 5) (g + 7) n p P) (by omega) (by omega) (by omega)
    (fun k hk u hu => lvB_step (b + 100) (b + 4) (g + 5) (g + 7) Zj n p P (by omega) (by omega) (by omega) (by omega)
      (by omega)
      (fun t j v hj ⟨q1, q2, q3, q4, q5⟩ => ⟨fun j' hj' => by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), q1 j' hj'],
        by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, q2], fun i => by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, q3], fun i => by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, q4],
        fun A h1 h2 h3 h4 => by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, q5 A h1 h2 h3 h4]⟩)
      (fun t B i v hB ⟨q1, q2, q3, q4, q5⟩ => by
        refine ⟨q1, q2, fun i' => ?_, fun i' => ?_, fun A h1 h2 h3 h4 => ?_⟩
        · rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (by rcases hB with rfl | rfl <;> omega), q3]
        · rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (by rcases hB with rfl | rfl <;> omega), q4]
        · rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (by rcases hB with rfl | rfl <;> omega), q5 A h1 h2 h3 h4])
      (fun t t' ⟨q1, q2, q3, q4, q5⟩ hr ha ho => ⟨fun j hj => by rw [hr j (by omega), q1 j hj], by rw [ho, q2],
        fun i => by rw [ha, q3], fun i => by rw [ha, q4], fun A h1 h2 h3 h4 => by rw [ha, q5 A h1 h2 h3 h4]⟩)
      k hk u hu) s3 hI0 hI0.2.2.2.1
  obtain ⟨⟨l1, l2, l3, l4, l5⟩, -, -, -, -, -, -, -, -, -, -, -, -, la5, la7⟩ := g1
  set s4 := ((Prog.rep (.reg (b + 102)) (lvB (b + 100) (b + 4) (g + 5) (g + 7))).run s3).val with hs4
  have hval : ((sP b g).run s).val = s4 := rfl
  have hcost : ((sP b g).run s).cost = ((nsP b g srcE).run s).cost +
      (((revP (g + 3) (b + 20) (b + 21) (b + 22) (b + 23) (b + 24) (b + 2)).run s1).cost +
        (((evPL b 6 (b + 4) (b + 200) (b + 100) setE).run s2).cost +
          ((Prog.rep (.reg (b + 102)) (lvB (b + 100) (b + 4) (g + 5) (g + 7))).run s3).cost)) := rfl
  have harr (A : ℕ) (h1 : A ≠ g) (h2 : A ≠ g + 3) (h3 : A ≠ g + 5) (h4 : A ≠ g + 7) :
      ((sP b g).run s).val.arr A = s.arr A := by rw [hval]; exact l5 A h1 h2 h3 h4
  beta_reduce
  refine ⟨⟨⟨fun i => ?_, fun i => ?_, fun t ht i => ⟨?_, ?_⟩, fun t ht i => ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [hval, l3 i]
    by_cases hi : i < srcE.length
    · rw [c1 i hi, srcE_val]; rfl
    · rw [c2 i (by omega), hz g le_rfl (by omega) i]
      show (0 : ℤ) = (((PermQT.prmSrcQ n p (RS.rCh n p)).getD i 0 : ℕ) : ℤ)
      rw [List.getD_eq_default _ _ (by rw [← srcE_val n p]; simpa using hi)]; rfl
  · rw [harr _ (by omega) (by omega) (by omega) (by omega), hz _ (by omega) (by omega) i]; rfl
  · rw [harr _ (by omega) (by omega) (by omega) (by omega), hz _ (by omega) (by omega) i]
    simp [PermQT.envSrcQ, envG]
  · show _ = ((((PermQT.tabSrcQ n p).getD t []).getD i 0 : ℕ) : ℤ)
    rcases t with _ | _ | _ | t
    · rw [hval, show g + 3 + 2 * 0 = g + 3 by omega, l4 i, f6 i]
      show _ = ((((List.range (Prm.J n)).map (WireQ.nlq n)).getD i 0 : ℕ) : ℤ)
      by_cases hi : i < Prm.J n
      · rw [ite_eq_left hi, getD_map_range _ _ hi, nlq_eq n i hi]
      · rw [ite_eq_right hi, List.getD_eq_default _ _ (by simp; omega)]; rfl
    · rw [hval, show g + 3 + 2 * (0 + 1) = g + 5 by omega, la5 i]
      show _ = ((((List.range (Prm.J n)).map fun i => AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n)
        (Bin.PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (Bin.PrmB.Kf n) (Bin.PrmB.eS n p) (Prm.J n) (i + 1)).getD i 0 : ℕ) : ℤ)
      by_cases hi : i < Prm.J n
      · rw [ite_eq_left ⟨by omega, hi⟩, getD_map_range _ _ hi, bL_sum _ _ _ _ _ _ _ _ _ _ (by omega)]
        unfold bLv cv
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [PrmC.PL_length]
      · rw [ite_eq_right (by omega), List.getD_eq_default _ _ (by simp; omega)]; rfl
    · rw [hval, show g + 3 + 2 * (0 + 1 + 1) = g + 7 by omega, la7 i]
      show _ = ((((List.range (Prm.J n)).map fun i => SelC.oC (dimR (Prm.d₀ n) (Prm.s n) i)
        (Prm.s n (i + 1))).getD i 0 : ℕ) : ℤ)
      by_cases hi : i < Prm.J n
      · rw [ite_eq_left ⟨by omega, hi⟩, getD_map_range _ _ hi]; rfl
      · rw [ite_eq_right (by omega), List.getD_eq_default _ _ (by simp; omega)]; rfl
    · rw [harr _ (by omega) (by omega) (by omega) (by omega), hz _ (by omega) (by omega) i]
      simp [PermQT.tabSrcQ]
  · refine ⟨by simp [PermQT.envSrcQ, envG], ?_⟩
    show (((PermQT.tabSrcQ n p).getD t []).getD i 0 : ℕ) = 0
    rcases t with _ | _ | _ | t
    · omega
    · omega
    · omega
    · simp [PermQT.tabSrcQ]
  · intro j hj; rw [hval, l1 j hj]
  · intro A _ hA; exact harr A (by omega) (by omega) (by omega) (by omega)
  · rw [hval, l2]
  · rw [hcost]
    have e1 := nsP_budget n p Zi srcE srcE_ops (by decide)
    have e2 := revCost_le n Zi
    have e3 := lvCost_le n p Zi
    have e4 : (n + 1) ^ 3 * cB Zi ≤ BdG n p * cB Zi := Nat.mul_le_mul_right _ (BdG_ge n p).2.2
    have e5 : (n + 1) * (n + p + 1) ^ 3 * cB Zi ≤ BdG n p * cB Zi := Nat.mul_le_mul_right _ (BdG_ge2 n p)
    have e6 : (KN + 10 ^ 12 + 10 ^ 45) * BdG n p * cB Zi =
        KN * BdG n p * cB Zi + 10 ^ 12 * (BdG n p * cB Zi) + 10 ^ 45 * (BdG n p * cB Zi) := by ring
    unfold lvCost at e3
    rw [← hZj] at e1 e2 e3
    omega

/-- **`GenSrcQ`**, proved. -/
theorem genSrcQ : GenSrcQ := fun T hT g hg => (genSrcQ_Z T hT g hg).toA

end W1ga

end IBC

end LinearQuerySynthesis

