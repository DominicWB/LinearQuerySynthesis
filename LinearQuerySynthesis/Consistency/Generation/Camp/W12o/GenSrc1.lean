import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12o.LoopS
import LinearQuerySynthesis.Consistency.Generation.Camp.W12o.NumsS
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.GenSrcQ
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.SrcTR

set_option autoImplicit false

/-!
`W1kSrc.envSrc1 n p (rCh n p)` holds five numbers, the last `o_A + b_0`, where the frame base
`b_0 = bL J 0 = ∑_{j < J} (inCh (j+1) + lvLen j)` (`b0_sum`) is no closed form over the atoms. The program

 `s1P b g a = atP b; (K_M, n_in, m_B, p_Lb, o_A into b+40 … b+44); (level registers);`
 `rep J (lvB (b+100) (b+4) a (a+1)); b+44 += b+113; (b+40 … b+44 into cells 0 … 4 of array g)`

runs the level loop (`LoopS.lean`: register invariant, its two tables into the scratch arrays `a`, `a + 1`
above every protected array) for the running sum, adds it, and writes the five numbers.
**`genSrc1S`**: `EnvGenZB BdS1` of `envSrc1` (no input promise), every `g`, `T`, with
`BdS1 = (n+1)(n+p+1)³ + (n+p+1) vA2³`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12o

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

/-- **The budget of the terminal source generator**: `(n+1)(n+p+1)³ + (n+p+1) vA2³` (the level loop adds
`J` levels of cost `(n+p+1)³` to `BdS`). -/
def BdS1 (n p : ℕ) : ℕ := (n + 1) * (n + p + 1) ^ 3 + (n + p + 1) * vA2 n p ^ 3

theorem BdS_le_BdS1 (n p : ℕ) : BdS n p ≤ BdS1 n p := by
  have : (n + p + 1) ^ 3 ≤ (n + 1) * (n + p + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
  unfold BdS BdS1
  omega

/-- **The numbers of `envSrc1` without the frame base**: `K_M, n_in, m_B, p_Lb, o_A` over `aG n p`. -/
aeL_def s1E (n p : ℕ) : (aG n p) ↦ [OW.KM n p (RS.rCh n p), WireP.nIn n p (RS.rCh n p),
  WireT.mB n p (RS.rCh n p), OW.pLb n p (RS.rCh n p), WireP.oA n p (RS.rCh n p)]

theorem s1E_wf : wfL 1 caG s1E = true := by decide
theorem s1E_mx : mxL caG s1E ≤ 50000 := by decide
theorem s1E_ops : opsL s1E ≤ 1000 := by decide
theorem s1E_len : s1E.length = 5 := rfl

/-- **The frame base of level `0` is the sum of the level frames.** -/
theorem b0_sum (n p : ℕ) : AddrT.b0 n p = ∑ j ∈ Finset.Ico 0 (Prm.J n), cv n p j := by
  show AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
    (PrmB.eS n p) (Prm.J n) 0 = _
  rw [bL_sum _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold cv
  rw [PrmC.PL_length]

/-- **The program of `envSrc1`.** -/
def s1P (b g a : ℕ) : Prog :=
  .seq (atP b) (.seq (evPL b 4 (b + 4) (b + 64) (b + 40) s1E)
    (.seq (evPL b 6 (b + 4) (b + 200) (b + 100) setE)
      (.seq (.rep (.reg (b + 102)) (lvB (b + 100) (b + 4) a (a + 1)))
        (.seq (.ins (.op .add (.reg (b + 44)) (.reg (b + 44)) (.reg (b + 113))))
          (W1gc.wrRegs g (b + 30) (b + 40) 5)))))

/-- The time of the addition and the five writes. -/
theorem tailCost_le (n p Zi : ℕ) :
    3 * (Zi + 12 + (DL n p + 1) + 1) + cB (DL n p + 1) + 5 * (7 * (Zi + 12 + (DL n p + 1) + 1)) ≤
      10 ^ 18 * ((n + p + 1) ^ 2 * cB Zi) := by
  set X := cB Zi with hX
  set N := n + p + 1 with hN
  have hX4 : 4 ≤ X := by rw [hX]; exact cB_ge Zi
  have hN1 : 1 ≤ N := by omega
  have hZj : Zi + 12 ≤ 4 * X := by rw [hX]; unfold cB; nlinarith
  have hZG : ZG n p ≤ 100000002 * N := by rw [ZG_eq]; omega
  have hDL : DL n p + 2 ≤ 100000014 * N := by show ZG n p + n + 10 + 2 ≤ _; omega
  have hcB : cB (DL n p + 1) ≤ 4 * 300000000 ^ 2 * N ^ 2 := cB_le_sq _ (by omega)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) _
  have P1 : N * 1 ≤ N ^ 2 * X := Nat.mul_le_mul hNN (by omega)
  have P0 : 1 * X ≤ N ^ 2 * X := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hN1)
  have P2 : N ^ 2 * 1 ≤ N ^ 2 * X := Nat.mul_le_mul_left _ (by omega)
  omega

set_option maxHeartbeats 2000000 in
/-- **The terminal source environment at `BdS1`**, unconditional (no input promise), every `g`, `T`. -/
theorem genSrc1S (g T : ℕ) : EnvGenZB BdS1 (fun n p _ => W1kSrc.envSrc1 n p (RS.rCh n p)) g T := by
  refine ⟨fun b a => s1P b g a, KN + 10 ^ 45 + 10 ^ 18, fun b a Zi hb ha hg hZ n p Uin s hs => ?_⟩
  obtain ⟨h0, h1, -, hz⟩ := hs
  obtain ⟨hbZ, hpw⟩ := pow_roomS b a Zi hb hZ
  set Zj := Zi + 12 with hZj
  have hZ2 : 2 ≤ ZG n p := by have := ZG_ge n p; omega
  have hl1 : s1E.length = 5 := s1E_len
  obtain ⟨D1, D2, D3, D4, D5, D6⟩ := DL_facts n p
  -- 1. the atoms
  obtain ⟨⟨⟨k1, ka, ko⟩, kb, kb1, kb2, kb3, kb4, kb5⟩, kc⟩ :=
    atP_ht b Zj (by omega) (by omega) n p s h0 h1 s rfl
  set s1 := ((atP b).run s).val with hs1
  -- 2. `K_M, n_in, m_B, p_Lb, o_A` into `b + 40 … b + 44`
  have hscr1 : b + 64 + scrL s1E < 2 ^ Zj := by have := s1E_ops; unfold scrL; omega
  obtain ⟨⟨q1, q2, q3, q4⟩, qc⟩ := evPL_spec b 4 (b + 4) (b + 64) (aG n p) (ZG n p) Zj rfl (by omega)
    (by omega) hZ2 s1E (b + 40) (by omega) (by omega) (by omega) (ltG s1E_wf s1E_mx n p) hscr1 s1
    ⟨fun i hi => by
      rcases i with _ | _ | _ | _ | i
      · simpa [aG] using kb
      · simpa [aG] using kb1
      · simpa [aG] using kb2
      · simpa [aG] using kb3
      · exact absurd hi (by simp [aG]), kb4⟩
  set s2 := ((evPL b 4 (b + 4) (b + 64) (b + 40) s1E).run s1).val with hs2
  have k2 (j : ℕ) (hj : j < b + 40) : s2.reg j = s1.reg j := q2 j (Or.inl hj) (Or.inl (by omega))
  -- 3. the level registers
  have hscr : b + 200 + scrL setE < 2 ^ Zj := by have := setE_ops; unfold scrL; omega
  obtain ⟨⟨v1, v2, v3, v4⟩, vc⟩ := evPL_spec b 6 (b + 4) (b + 200) (aS n p) (ZG n p) Zj rfl (by omega) (by omega)
    hZ2 setE (b + 100) (by simp [setE]) (by simp [setE]) (by simp [setE]) (setE_lt n p) hscr s2
    ⟨fun i hi => by
      have hi' : i < 6 := by simpa [aS] using hi
      rw [k2 _ (by omega)]
      rcases i with _ | _ | _ | _ | _ | _ | i
      · simpa [aS] using kb
      · simpa [aS] using kb1
      · simpa [aS] using kb2
      · simpa [aS] using kb3
      · simpa [aS] using kb4
      · simpa [aS] using kb5
      · omega,
     by rw [k2 _ (by omega), kb4]⟩
  set s3 := ((evPL b 6 (b + 4) (b + 200) (b + 100) setE).run s2).val with hs3
  have hset (i : ℕ) (hi : i < 15) : s3.reg (b + 100 + i) =
      (([n, p, Prm.J n, 0, Prm.d₀ n, Prm.J n - 1, 0, 0, 0, 0, 0, 2 ^ n, 2 ^ n, 0, 0] : List ℕ).getD i 0 : ℤ) := by
    rw [v1 i (by simpa [setE] using hi), setE_val]
  have k3 (j : ℕ) (hj : j < b + 100) : s3.reg j = s2.reg j := v2 j (Or.inl hj) (Or.inl (by omega))
  -- 4. the level loop, its two tables into the scratch arrays `a`, `a + 1`
  let P : St → Prop := fun t => (∀ j < b + 100, t.reg j = s3.reg j) ∧ t.out = s.out ∧ ∀ A < a, t.arr A = s.arr A
  have hP3 : P s3 := ⟨fun j _ => rfl, by rw [v4, q4, ko], fun A _ => by rw [v3, q3, ka]⟩
  have hI0 : LvInvS (b + 100) (b + 4) n p P 0 s3 := by
    refine ⟨hP3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hset 0 (by omega)
    · simpa using hset 1 (by omega)
    · simpa using hset 2 (by omega)
    · simpa using hset 3 (by omega)
    · simpa using hset 4 (by omega)
    · simpa using hset 10 (by omega)
    · rw [k3 _ (by omega), k2 _ (by omega), kb4]
    · simpa using hset 5 (by omega)
    · rw [hset 11 (by omega)]; rfl
    · rw [hset 12 (by omega)]; rfl
    · simpa using hset 14 (by omega)
    · simpa using hset 13 (by omega)
  have hDw : 2 ^ DL n p ≤ 2 ^ (Zj + DL n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hZw : 2 ^ Zj ≤ 2 ^ (Zj + DL n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- the side conditions; `b + 100 + 10000 < 2^Zj` is given by `hbZ` after reassociating with `Nat.add_assoc`, never kept in the context
  -- (omega's normal form of `b + 100 + 10000` is checked by unary unfolding in the kernel)
  have hcnt : b + 102 < 2 ^ (Zj + DL n p) := lt_of_lt_of_le (by omega) hZw
  have hlenJ : Prm.J n < 2 ^ (Zj + DL n p) := lt_of_lt_of_le (by omega) hDw
  have hZ1 : 1 ≤ Zj + DL n p := by omega
  have hzr : b + 4 < b + 100 := by omega
  have hA5 : a < 2 ^ Zj := by omega
  have hA7 : a + 1 < 2 ^ Zj := by omega
  have hPr : ∀ t j v, b + 100 ≤ j → P t → P (t.setReg j v) :=
    fun t j v hj ⟨p1, p2, p3⟩ => ⟨fun j' hj' => by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), p1 j' hj'],
      by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, p2], fun A hA => by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, p3 A hA]⟩
  have hPa : ∀ t B i v, (B = a ∨ B = a + 1) → P t → P (t.setArr B i v) :=
    fun t B i v hB ⟨p1, p2, p3⟩ => ⟨p1, p2, fun A hA => by
      rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (by rcases hB with h | h <;> omega), p3 A hA]⟩
  have hPb : ∀ t t', P t → (∀ j < b + 100, t'.reg j = t.reg j) → t'.arr = t.arr → t'.out = t.out → P t' :=
    fun t t' ⟨p1, p2, p3⟩ hr ha ho => ⟨fun j hj => by rw [hr j hj, p1 j hj], by rw [ho, p2],
      fun A hA => by rw [ha, p3 A hA]⟩
  obtain ⟨g1, g2⟩ := _root_.LinearQuerySynthesis.IBC.W12m.rep_spec (b + 102) (lvB (b + 100) (b + 4) a (a + 1)) (Prm.J n) (Zj + DL n p)
    (lvStepCost n p Zj) (LvInvS (b + 100) (b + 4) n p P) hcnt hlenJ hZ1
    (fun k hk u hu => lvB_stepS (b + 100) (b + 4) a (a + 1) Zj n p P hzr
      (by rw [Nat.add_assoc]; exact hbZ) hA5 hA7 hPr hPa hPb k hk u hu)
    s3 hI0 hI0.2.2.2.1
  obtain ⟨⟨l1, l2, l3⟩, -, -, -, -, -, -, -, -, -, -, -, lS⟩ := g1
  set s4 := ((Prog.rep (.reg (b + 102)) (lvB (b + 100) (b + 4) a (a + 1))).run s3).val with hs4
  have hb0 : s4.reg (b + 113) = (AddrT.b0 n p : ℤ) := by
    rw [b0_sum]
    have e := lS
    rw [Nat.sub_self] at e
    exact e
  have hv (i : ℕ) (hi : i < 5) : s4.reg (b + 40 + i) = (((s1E.map (AE.eval (aG n p))).getD i 0 : ℕ) : ℤ) := by
    rw [l1 _ (by omega), k3 _ (by omega), q1 i (by omega)]
  -- 5. `o_A + b_0` into `b + 44`
  have hoA : (s1E.map (AE.eval (aG n p))).getD 4 0 = WireP.oA n p (RS.rCh n p) := by simp [s1E_val]
  have hv4 : s4.reg (b + 44) = (WireP.oA n p (RS.rCh n p) : ℤ) := by
    have := hv 4 (by omega)
    rw [hoA] at this
    exact this
  have hoA_lt : WireP.oA n p (RS.rCh n p) < 2 ^ ZG n p := by
    have := vals_lt s1E_wf s1E_mx n p 4
    rwa [hoA] at this
  have hb0_lt : AddrT.b0 n p < 2 ^ DL n p := by
    have e1 := sum_cv_le n p 0
    rw [Nat.sub_zero] at e1
    rw [b0_sum]
    omega
  have hD1 : 2 ^ (DL n p + 1) = 2 ^ DL n p + 2 ^ DL n p := by rw [pow_succ]; ring
  obtain ⟨e5, c5⟩ := opReg (o := .add) (d := b + 44) (x := b + 44) (a := .reg (b + 113)) (s := s4) (Zj := Zj)
    (D := DL n p + 1) (vx := WireP.oA n p (RS.rCh n p)) (va := AddrT.b0 n p)
    (r := WireP.oA n p (RS.rCh n p) + AddrT.b0 n p) (by omega) (by omega) hv4 hb0
    ⟨by omega, by rw [hb0]; exact W1gc.natAbs_cast_lt (by omega)⟩ (by simp only [Op.app]; push_cast; ring)
    (by omega) (by omega)
  set s5 := s4.setReg (b + 44) ((WireP.oA n p (RS.rCh n p) + AddrT.b0 n p : ℕ) : ℤ) with hs5
  have hne (i : ℕ) (h : i < 4) : s5.reg (b + 40 + i) = s4.reg (b + 40 + i) := by
    rw [hs5]; exact _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)
  have hw5 (i : ℕ) (hi : i < 5) :
      s5.reg (b + 40 + i) = (((W1kSrc.prmSrc1 n p (RS.rCh n p)).getD i 0 : ℕ) : ℤ) := by
    by_cases h4 : i < 4
    · rw [hne i h4, hv i hi, s1E_val]
      interval_cases i <;> simp [W1kSrc.prmSrc1]
    · obtain rfl : i = 4 := by omega
      rw [show b + 40 + 4 = b + 44 by omega, hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
      simp [W1kSrc.prmSrc1]
  have hw5lt (i : ℕ) (hi : i < 5) : (s5.reg (b + 40 + i)).natAbs < 2 ^ (DL n p + 1) := by
    by_cases h4 : i < 4
    · rw [hne i h4, hv i hi]
      have := vals_lt s1E_wf s1E_mx n p i
      exact W1gc.natAbs_cast_lt (by omega)
    · obtain rfl : i = 4 := by omega
      rw [show b + 40 + 4 = b + 44 by omega, hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
      exact W1gc.natAbs_cast_lt (by omega)
  -- 6. the five numbers into cells `0 … 4` of array `g`
  obtain ⟨w1, w2, w3, w4, w5, wc⟩ := W1gc.wrRegs_spec g (b + 30) (b + 40) Zj (DL n p + 1) (by omega) (by omega) 5 s5
    (fun i _ => by omega) (by omega) (by omega) (by omega) hw5lt
  set s6 := ((W1gc.wrRegs g (b + 30) (b + 40) 5).run s5).val with hs6
  have hval : ((s1P b g a).run s).val = s6 := by
    rw [s1P, run_seq_val, run_seq_val, run_seq_val, run_seq_val, run_seq_val, ← hs1, ← hs2, ← hs3, ← hs4, e5]
  have hcost : ((s1P b g a).run s).cost = ((atP b).run s).cost +
      (((evPL b 4 (b + 4) (b + 64) (b + 40) s1E).run s1).cost +
        (((evPL b 6 (b + 4) (b + 200) (b + 100) setE).run s2).cost +
          (((Prog.rep (.reg (b + 102)) (lvB (b + 100) (b + 4) a (a + 1))).run s3).cost +
            (((Prog.ins (.op .add (.reg (b + 44)) (.reg (b + 44)) (.reg (b + 113)))).run s4).cost +
              ((W1gc.wrRegs g (b + 30) (b + 40) 5).run
                ((Prog.ins (.op .add (.reg (b + 44)) (.reg (b + 44)) (.reg (b + 113)))).run s4).val).cost)))) := by
    rw [s1P, run_seq_cost, run_seq_cost, run_seq_cost, run_seq_cost, run_seq_cost, ← hs1, ← hs2, ← hs3,
      ← hs4]
  have harr (A : ℕ) (hA : A < a) (hAg : A ≠ g) : s6.arr A = s.arr A := by
    rw [w3 A hAg, hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, l3 A hA]
  have hg5 (i : ℕ) (hi : 5 ≤ i) : s6.arr g i = s.arr g i := by
    rw [w2 i hi, hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, l3 g (by omega)]
  beta_reduce
  rw [hval]
  refine ⟨⟨⟨fun i => ?_, fun i => ?_, fun t ht i => ⟨?_, ?_⟩, fun t _ i => ?_⟩, fun j hj => ?_, fun A hA hA' => ?_,
    ?_⟩, ?_⟩
  · by_cases hi : i < 5
    · rw [w1 i hi, hw5 i hi]; rfl
    · rw [hg5 i (by omega), hz g le_rfl (by omega) i]
      show (0 : ℤ) = (((W1kSrc.prmSrc1 n p (RS.rCh n p)).getD i 0 : ℕ) : ℤ)
      rw [List.getD_eq_default _ _ (by simp [W1kSrc.prmSrc1]; omega)]; rfl
  · rw [harr _ (by omega) (by omega), hz _ (by omega) (by omega) i]; rfl
  · rw [harr _ (by omega) (by omega), hz _ (by omega) (by omega) i]; simp [W1kSrc.envSrc1, envG]
  · rw [harr _ (by omega) (by omega), hz _ (by omega) (by omega) i]; simp [W1kSrc.envSrc1, envG]
  · simp [W1kSrc.envSrc1, envG]
  · rw [w4 j (by omega), hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), l1 j (by omega), k3 j (by omega), k2 j (by omega),
      k1 j hj]
  · exact harr A hA (by omega)
  · rw [w5, hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, l2]
  · rw [hcost, e5]
    have E1 := nsP_budgetS n p Zi s1E (by have := s1E_ops; omega) (by omega)
    have E2 := lvCost_le n p Zi
    have E3 := tailCost_le n p Zi
    have E4 : KN * BdS n p * cB Zi ≤ KN * BdS1 n p * cB Zi :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (BdS_le_BdS1 n p))
    have E5 : (n + 1) * (n + p + 1) ^ 3 * cB Zi ≤ BdS1 n p * cB Zi := by
      apply Nat.mul_le_mul_right; unfold BdS1; omega
    have E6 : (n + p + 1) ^ 2 * cB Zi ≤ BdS1 n p * cB Zi := by
      apply Nat.mul_le_mul_right
      have : (n + p + 1) ^ 2 ≤ (n + 1) * (n + p + 1) ^ 3 := by
        calc (n + p + 1) ^ 2 = 1 * (n + p + 1) ^ 2 * 1 := by ring
          _ ≤ (n + 1) * (n + p + 1) ^ 2 * (n + p + 1) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
              (by omega)
          _ = (n + 1) * (n + p + 1) ^ 3 := by ring
      unfold BdS1; omega
    have E7 : (KN + 10 ^ 45 + 10 ^ 18) * BdS1 n p * cB Zi =
        KN * BdS1 n p * cB Zi + 10 ^ 45 * (BdS1 n p * cB Zi) + 10 ^ 18 * (BdS1 n p * cB Zi) := by ring
    unfold nsQCost at E1
    unfold lvCost at E2
    rw [← hZj] at E1 E2 E3
    omega

end W12o

end IBC

end LinearQuerySynthesis

