import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.NumStage

set_option autoImplicit false

/-!
`revP A x c t q idx Jr`, from `n` in register `0` and `J n` in register `Jr`: cell `i` of array `A` gets
`scheduleNext^[J - 1 - i] (2^n)` for `i < J` (one schedule step per entry, written from the top index down);
**`revP_ht`** with the explicit time `revCost`; **`nlq_eq`**: that is the table `n_l(i)` of `envQ` and `envSrcQ`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ga

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB

/-- One entry: `A[idx] := x`, `x := scheduleNext x` (counter in `c`), `idx := idx ∸ 1`. -/
def revB (A x c t q idx : ℕ) : Prog :=
  .seq (.ins (.mov (.idx A idx) (.reg x))) (.seq (bodyS x c t q) (.ins (.op .monus (.reg idx) (.reg idx) (.imm 1))))

/-- **The reversed schedule** into array `A` (count in register `Jr`). -/
def revP (A x c t q idx Jr : ℕ) : Prog :=
  .seq (.ins (.mov (.reg x) (.imm 1)))
    (.seq (dblS x)
      (.seq (.ins (.mov (.reg c) (.imm 0)))
        (.seq (.ins (.op .monus (.reg idx) (.reg Jr) (.imm 1))) (.rep (.reg Jr) (revB A x c t q idx)))))

/-- The time of one entry. -/
def revStep (n Zj : ℕ) : ℕ :=
  5 * (Zj + n + 10 + (n + 10) + 1) + 5 * (3 * (Zj + (n + 10) + 1) + cB (n + 10)) +
    (3 * (Zj + (n + 10) + 1) + cB (n + 10))

/-- **The time of `revP`.** -/
def revCost (n Zj : ℕ) : ℕ :=
  2 * (Zj + (n + 10) + 1) + ((Zj + (n + 10) + 2) + n * (cB (n + 10) + 3 * (Zj + (n + 10) + 1) + cB (n + 10)) +
    (2 * (Zj + (n + 10) + 1) + (3 * (Zj + (n + 10) + 1) + cB (n + 10) +
      (2 * (Zj + n + 10) + 2 + Prm.J n * (cB (Zj + n + 10) + revStep n Zj)))))

/-- The state of the loop after `k` entries. -/
def RevInv (A x c idx n : ℕ) (P : St → Prop) (k : ℕ) (s : St) : Prop :=
  P s ∧ s.reg x = (itS n k : ℤ) ∧ s.reg c = (k : ℤ) ∧ s.reg idx = ((Prm.J n - 1 - k : ℕ) : ℤ) ∧
    ∀ i, s.arr A i = if Prm.J n - k ≤ i ∧ i < Prm.J n then (itS n (Prm.J n - 1 - i) : ℤ) else 0

set_option maxHeartbeats 1600000 in
theorem revB_step (A x c t q idx Zj n : ℕ) (P : St → Prop) (hxc : x ≠ c) (hxt : x ≠ t) (hxq : x ≠ q)
    (hct : c ≠ t) (hcq : c ≠ q) (htq : t ≠ q) (hix : idx ≠ x) (hic : idx ≠ c) (hit : idx ≠ t) (hiq : idx ≠ q)
    (hx : x < 2 ^ Zj) (hc : c < 2 ^ Zj) (ht : t < 2 ^ Zj) (hq : q < 2 ^ Zj) (hi : idx < 2 ^ Zj) (hA : A < 2 ^ Zj)
    (hPa : ∀ s B i v, B = A → P s → P (s.setArr B i v))
    (hPr : ∀ s r v, (r = x ∨ r = c ∨ r = t ∨ r = q ∨ r = idx) → P s → P (s.setReg r v))
    (hPb : ∀ s s', P s → (∀ r, r ≠ x → r ≠ c → r ≠ t → r ≠ q → s'.reg r = s.reg r) → s'.arr = s.arr →
      s'.out = s.out → P s')
    (k : ℕ) (hk : k < Prm.J n) (s : St) (hs : RevInv A x c idx n P k s) :
    RevInv A x c idx n P (k + 1) ((revB A x c t q idx).run s).val ∧ ((revB A x c t q idx).run s).cost ≤ revStep n Zj := by
  obtain ⟨hP, rx, rc, ri, ra⟩ := hs
  obtain ⟨hb1, hb2, hb3⟩ := two_pow_big n
  have hJ := Prm.J_le n
  have hXle : itS n k ≤ 2 ^ n := itS_le n k
  have hpw : 2 ^ n < 2 ^ (n + 10) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hZw : 2 ^ Zj ≤ 2 ^ (Zj + n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnw : 2 ^ (n + 10) ≤ 2 ^ (Zj + n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- the write
  obtain ⟨w1, wc⟩ := _root_.LinearQuerySynthesis.IBC.W12m.wrA_spec A idx x (Zj + n + 10) (n + 10) (by omega) (by omega) (by omega) s
    (Prm.J n - 1 - k) ri (by omega) (by rw [rx]; simpa using (show itS n k < 2 ^ (n + 10) by omega))
  set s1 := s.setArr A (Prm.J n - 1 - k) (s.reg x) with hs1
  have r1x : s1.reg x = (itS n k : ℤ) := by rw [hs1, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, rx]
  have r1c : s1.reg c = (k : ℤ) := by rw [hs1, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, rc]
  -- the schedule step
  obtain ⟨b1, b2, b3, b4, b5, bc⟩ := body_spec x c t q Zj (n + 10) hxc hxt hxq hct hcq htq hx hc ht hq s1
    (itS n k) k r1x r1c (by omega) (by omega) hb3
  set s2 := ((bodyS x c t q).run s1).val with hs2
  have r2i : s2.reg idx = ((Prm.J n - 1 - k : ℕ) : ℤ) := by
    rw [b3 idx hix hic hit hiq, hs1, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, ri]
  -- the decrement
  obtain ⟨e3, c3⟩ := opReg (o := .monus) (d := idx) (x := idx) (a := .imm 1) (s := s2) (Zj := Zj) (D := n + 10)
    (vx := Prm.J n - 1 - k) (va := 1) (r := Prm.J n - 1 - (k + 1)) hi hi r2i rfl
    (show (1 : ℤ).natAbs < 2 ^ (n + 10) by rw [Int.natAbs_one]; exact Nat.one_lt_two_pow (by omega)) (by simp only [Op.app]; omega) (by omega) (by omega)
  have hval : ((revB A x c t q idx).run s).val = s2.setReg idx ((Prm.J n - 1 - (k + 1) : ℕ) : ℤ) := by
    rw [revB, run_seq_val, w1, run_seq_val, ← hs2, e3]
  have hcost : ((revB A x c t q idx).run s).cost = ((Prog.ins (.mov (.idx A idx) (.reg x))).run s).cost +
      (((bodyS x c t q).run s1).cost + ((Prog.ins (.op .monus (.reg idx) (.reg idx) (.imm 1))).run s2).cost) := by
    rw [revB, run_seq_cost, w1, run_seq_cost, ← hs2]
  have h256 : 256 ≤ itS n k := (ge256_iff n k).2 hk
  refine ⟨?_, ?_⟩
  · rw [hval]
    refine ⟨?_, ?_, ?_, ?_, fun i => ?_⟩
    · refine hPr _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (hPb s1 s2 (hPa s A _ _ rfl hP) (fun r h1 h2 h3 h4 => b3 r h1 h2 h3 h4) b4 b5)
    · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (Ne.symm hix), b1]
      show ((scheduleNext (itS n k) : ℕ) : ℤ) = ((scheduleNext^[k + 1] (2 ^ n) : ℕ) : ℤ)
      rw [Function.iterate_succ_apply']
    · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (Ne.symm hic), b2, ite_eq_left h256]
    · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
    · show (s2.setReg idx _).arr A i = _
      rw [W1gc.setReg_arr, b4, hs1, _root_.LinearQuerySynthesis.IBC.W12m.setArr_arr_self, ra i]
      by_cases hik : i = Prm.J n - 1 - k
      · rw [ite_eq_left hik, ite_eq_left (by omega), rx, hik]
        congr 1; congr 1; omega
      · rw [ite_eq_right hik]
        by_cases hin : Prm.J n - k ≤ i ∧ i < Prm.J n
        · rw [ite_eq_left hin, ite_eq_left (by omega)]
        · rw [ite_eq_right hin, ite_eq_right (by omega)]
  · rw [hcost]; unfold revStep; omega

set_option maxHeartbeats 1600000 in
theorem revP_ht (A x c t q idx Jr Zj n : ℕ) (P : St → Prop) (hxc : x ≠ c) (hxt : x ≠ t) (hxq : x ≠ q)
    (hct : c ≠ t) (hcq : c ≠ q) (htq : t ≠ q) (hix : idx ≠ x) (hic : idx ≠ c) (hit : idx ≠ t) (hiq : idx ≠ q)
    (hJx : Jr ≠ x) (hJc : Jr ≠ c) (hJi : Jr ≠ idx) (hx0 : x ≠ 0)
    (hx : x < 2 ^ Zj) (hc : c < 2 ^ Zj) (ht : t < 2 ^ Zj) (hq : q < 2 ^ Zj) (hi : idx < 2 ^ Zj) (hA : A < 2 ^ Zj)
    (hJr : Jr < 2 ^ Zj) (hZ : 1 ≤ Zj)
    (hPa : ∀ s B i v, B = A → P s → P (s.setArr B i v))
    (hPr : ∀ s r v, (r = x ∨ r = c ∨ r = t ∨ r = q ∨ r = idx) → P s → P (s.setReg r v))
    (hPb : ∀ s s', P s → (∀ r, r ≠ x → r ≠ c → r ≠ t → r ≠ q → s'.reg r = s.reg r) → s'.arr = s.arr →
      s'.out = s.out → P s')
    (hP0 : ∀ s, P s → s.reg 0 = n ∧ s.reg Jr = Prm.J n) :
    W1gc.HT (fun s => P s ∧ ∀ i, s.arr A i = 0) (revP A x c t q idx Jr)
      (fun s => P s ∧ ∀ i, s.arr A i = if i < Prm.J n then (itS n (Prm.J n - 1 - i) : ℤ) else 0)
      (revCost n Zj) := by
  intro s ⟨hP, h0⟩
  obtain ⟨hb1, hb2, hb3⟩ := two_pow_big n
  have hJ := Prm.J_le n
  have hpw : 2 ^ Zj ≤ 2 ^ (Zj + n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnw : 2 ^ (n + 10) ≤ 2 ^ (Zj + n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h0Z : 0 < 2 ^ Zj := Nat.two_pow_pos _
  obtain ⟨hn0, hJ0⟩ := hP0 s hP
  -- x := 1
  obtain ⟨e1, c1⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movI_spec x 1 Zj (n + 10) hx (by rw [Int.natAbs_one]; exact Nat.one_lt_two_pow (by omega)) s
  set s1 := s.setReg x 1 with hs1
  have hP1 : P s1 := hPr _ _ _ (Or.inl rfl) hP
  -- x := 2^n
  obtain ⟨d1, d2, d3, d4, d5⟩ := dblS_spec n x Zj (n + 10) hx h0Z hb2 (by omega) s1
    (by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (Ne.symm hx0), hn0]) (by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same])
  set s2 := ((dblS x).run s1).val with hs2
  have hP2 : P s2 := hPb s1 s2 hP1 (fun r h1 _ _ _ => d2 r h1) d3 d4
  -- c := 0
  obtain ⟨e3, c3⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movI_spec c 0 Zj (n + 10) hc (by simp) s2
  set s3 := s2.setReg c 0 with hs3
  have hP3 : P s3 := hPr _ _ _ (Or.inr (Or.inl rfl)) hP2
  have r3J : s3.reg Jr = Prm.J n := by
    rw [hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hJc, d2 Jr hJx, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hJx, hJ0]
  -- idx := J ∸ 1
  obtain ⟨e4, c4⟩ := opReg (o := .monus) (d := idx) (x := Jr) (a := .imm 1) (s := s3) (Zj := Zj) (D := n + 10)
    (vx := Prm.J n) (va := 1) (r := Prm.J n - 1) hi hJr r3J rfl
    (show (1 : ℤ).natAbs < 2 ^ (n + 10) by rw [Int.natAbs_one]; exact Nat.one_lt_two_pow (by omega)) (by simp only [Op.app]; omega) (by omega) (by omega)
  set s4 := s3.setReg idx ((Prm.J n - 1 : ℕ) : ℤ) with hs4
  have hP4 : P s4 := hPr _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hP3
  have hI0 : RevInv A x c idx n P 0 s4 := by
    refine ⟨hP4, ?_, ?_, ?_, fun i => ?_⟩
    · rw [hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (Ne.symm hix), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hxc, d1]; rfl
    · rw [hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (Ne.symm hic), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; simp
    · rw [ite_eq_right (by omega)]
      show (s3.setReg idx _).arr A i = 0
      rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, d3, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, h0]
  have r4J : s4.reg Jr = Prm.J n := by rw [hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hJi, r3J]
  obtain ⟨f1, f2⟩ := _root_.LinearQuerySynthesis.IBC.W12m.rep_spec Jr (revB A x c t q idx) (Prm.J n) (Zj + n + 10) (revStep n Zj)
    (RevInv A x c idx n P) (by omega) (by omega) (by omega)
    (fun k hk u hu => revB_step A x c t q idx Zj n P hxc hxt hxq hct hcq htq hix hic hit hiq hx hc ht hq hi hA
      hPa hPr hPb k hk u hu) s4 hI0 r4J
  have hval : ((revP A x c t q idx Jr).run s).val = ((Prog.rep (.reg Jr) (revB A x c t q idx)).run s4).val := by
    rw [revP, run_seq_val, e1, run_seq_val, ← hs2, run_seq_val, e3, run_seq_val, e4]
  have hcost : ((revP A x c t q idx Jr).run s).cost = ((Prog.ins (.mov (.reg x) (.imm 1))).run s).cost +
      (((dblS x).run s1).cost + (((Prog.ins (.mov (.reg c) (.imm 0))).run s2).cost +
        (((Prog.ins (.op .monus (.reg idx) (.reg Jr) (.imm 1))).run s3).cost +
          ((Prog.rep (.reg Jr) (revB A x c t q idx)).run s4).cost))) := by
    rw [revP, run_seq_cost, e1, run_seq_cost, ← hs2, run_seq_cost, e3, run_seq_cost, e4]
  obtain ⟨g1, -, -, -, g5⟩ := f1
  refine ⟨⟨by rw [hval]; exact g1, fun i => ?_⟩, ?_⟩
  · rw [hval, g5 i]
    by_cases hi' : i < Prm.J n
    · rw [ite_eq_left ⟨by omega, hi'⟩, ite_eq_left hi']
    · rw [ite_eq_right (by omega), ite_eq_right hi']
  · rw [hcost]; unfold revCost; omega

/-- **The table `n_l(i)` is the reversed schedule.** -/
theorem nlq_eq (n i : ℕ) (hi : i < Prm.J n) : WireQ.nlq n i = itS n (Prm.J n - 1 - i) := by
  show dimR (Prm.d₀ n) (Prm.s n) (i + 1) = _
  rw [Prm.dimR_eq n (i + 1) (by omega)]
  show scheduleNext^[Prm.J n - (i + 1)] (2 ^ n) = _
  congr 1; omega

end W1ga

end IBC

end LinearQuerySynthesis

