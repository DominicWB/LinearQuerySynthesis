import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.Nums

set_option autoImplicit false

/-!
# The numbers of a stage from level sums

`stP e₀ e₁ fs A b = lvRunP b (preS b) [e₀, e₁] (uS b); postS A b fs`:
* `preS`: the accumulators `S₁ = S₂ = 0` (registers `b + 140`, `b + 141`) and `D = 2^n` (register `b + 142`);
* `uS`: per level `S₁ += e₀`, `S₂ += e₁`, `D:=` the schedule iterate `itS n k` (atom `8` of the level);
* `postS`: `itS n (J - 1)` next to atoms (register `b + 6`), the three expressions `fs` over `aG7`, then
 `[f₀, f₁ + S₁, f₂ + S₁ + S₂]` into cells `0, 1, 2` of array `A`.

**`stW`**: this is a writer (`TabW`, at `BdG`) of the list `stF e₀ e₁ fs n p`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

/-- The sum of a per-level expression over the levels `a … J - 1`. -/
def lsum (e : AE) (n p a : ℕ) : ℕ := ∑ j ∈ Finset.Ico a (Prm.J n), e.eval (PrmC.aMr n p j)

theorem lsum_succ (e : AE) (n p k : ℕ) (hk : k < Prm.J n) :
    lsum e n p (Prm.J n - (k + 1)) = lsum e n p (Prm.J n - k) + e.eval (PrmC.aMr n p (Prm.J n - 1 - k)) := by
  unfold lsum
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : Prm.J n - (k + 1) < Prm.J n),
    show Prm.J n - (k + 1) + 1 = Prm.J n - k by omega, show Prm.J n - (k + 1) = Prm.J n - 1 - k by omega]; ring

theorem lsum_le {e : AE} (hw : e.wf 1 PrmC.caM = true) (hm : e.mx PrmC.caM ≤ 50000) (n p a : ℕ) :
    lsum e n p a ≤ (Prm.J n - a) * 2 ^ ZG n p := by
  have hZ2 : 2 ≤ ZG n p := by have := ZG_ge n p; omega
  calc lsum e n p a ≤ ∑ _j ∈ Finset.Ico a (Prm.J n), 2 ^ ZG n p :=
        Finset.sum_le_sum fun j hj => (lt_of_Lt hZ2 e (ltLv hw hm n p j (Finset.mem_Ico.1 hj).2.le)).le
    _ = (Prm.J n - a) * 2 ^ ZG n p := by simp

theorem lsum_lt {e : AE} (hw : e.wf 1 PrmC.caM = true) (hm : e.mx PrmC.caM ≤ 50000) (n p a : ℕ) :
    lsum e n p a < 2 ^ DL n p := by
  have h := lsum_le hw hm n p a
  have h4 := (DL_facts n p).2.2.2.1
  have : (Prm.J n - a) * 2 ^ ZG n p ≤ Prm.J n * 2 ^ ZG n p := Nat.mul_le_mul_right _ (by omega)
  omega

/-- The numbers written. -/
def stF (e0 e1 : AE) (fs : List AE) (n p : ℕ) : List ℕ :=
  [(fs.map (AE.eval (aG7 n p))).getD 0 0, (fs.map (AE.eval (aG7 n p))).getD 1 0 + lsum e0 n p 0,
    (fs.map (AE.eval (aG7 n p))).getD 2 0 + lsum e0 n p 0 + lsum e1 n p 0]

/-! ### The programs -/

def preS (b : ℕ) : Prog :=
  .seq (.ins (.mov (.reg (b + 140)) (.imm 0))) (.seq (.ins (.mov (.reg (b + 141)) (.imm 0)))
    (.seq (.ins (.mov (.reg (b + 142)) (.imm 1))) (dblS (b + 142))))

def uS (b : ℕ) : Prog :=
  .seq (.ins (.op .add (.reg (b + 140)) (.reg (b + 140)) (.reg (b + 120))))
    (.seq (.ins (.op .add (.reg (b + 141)) (.reg (b + 141)) (.reg (b + 121))))
      (.ins (.mov (.reg (b + 142)) (.reg (b + 108)))))

def postS (A b : ℕ) (fs : List AE) : Prog :=
  .seq (.ins (.mov (.reg (b + 6)) (.reg (b + 142))))
  (.seq (evPL b 7 (b + 4) (b + 300) (b + 60) fs)
  (.seq (.ins (.op .add (.reg (b + 61)) (.reg (b + 61)) (.reg (b + 140))))
  (.seq (.ins (.op .add (.reg (b + 62)) (.reg (b + 62)) (.reg (b + 140))))
  (.seq (.ins (.op .add (.reg (b + 62)) (.reg (b + 62)) (.reg (b + 141))))
    (W1gc.wrRegs A (b + 90) (b + 60) 3)))))

def stP (e0 e1 : AE) (fs : List AE) (A b : ℕ) : Prog := .seq (lvRunP b (preS b) [e0, e1] (uS b)) (postS A b fs)

/-- The state of the loop. -/
def StInv (e0 e1 : AE) (b n p : ℕ) (s0 : St) (k : ℕ) (s : St) : Prop :=
  (∀ j < b, s.reg j = s0.reg j) ∧ s.arr = s0.arr ∧ s.out = s0.out ∧ At6 b n p s ∧
    s.reg (b + 140) = lsum e0 n p (Prm.J n - k) ∧ s.reg (b + 141) = lsum e1 n p (Prm.J n - k) ∧
    s.reg (b + 142) = (itS n (k - 1) : ℤ)

def preCost (n p Zj : ℕ) : ℕ :=
  3 * (2 * (Zj + DL n p + 1)) + ((Zj + DL n p + 2) + n * (cB (DL n p) + 3 * (Zj + DL n p + 1) + cB (DL n p)))

def uCost (n p Zj : ℕ) : ℕ := 2 * (3 * (Zj + DL n p + 1) + cB (DL n p)) + 2 * (Zj + DL n p + 1)

def postCost (n p Zj : ℕ) (fs : List AE) : ℕ :=
  2 * (Zj + DL n p + 1) + (8 * (AE.opsL fs + fs.length) * AE.opC (ZG n p) * cB Zj +
    (3 * (3 * (Zj + (DL n p + 2) + 1) + cB (DL n p + 2)) + 3 * (7 * (Zj + (DL n p + 2) + 1))))

/-! ### The three parts -/

theorem preS_ht (b Zj n p : ℕ) (s0 : St) (hb : 8 ≤ b) (hbZ : b + 20000 < 2 ^ Zj) (h0 : s0.reg 0 = n) :
    W1gc.HT (AtOK b n p s0) (preS b) (fun s => At6 b n p s ∧ ((∀ j < b, s.reg j = s0.reg j) ∧ s.arr = s0.arr ∧
      s.out = s0.out ∧ s.reg (b + 140) = 0 ∧ s.reg (b + 141) = 0 ∧ s.reg (b + 142) = ((2 ^ n : ℕ) : ℤ)))
      (preCost n p Zj) := by
  intro s ⟨⟨kr, ka, ko⟩, rb, rb1, rb2, rb3, rb4, rb5⟩
  obtain ⟨D1, D2, D3, D4, D5, D6⟩ := DL_facts n p
  have hnD : 2 ^ (n + 1) < 2 ^ DL n p := Nat.pow_lt_pow_right (by norm_num) (by show n + 1 < ZG n p + n + 10; omega)
  have hn : n < 2 ^ DL n p := lt_of_lt_of_le Nat.lt_two_pow_self (by omega)
  obtain ⟨e1, c1⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movI_spec (b + 140) 0 Zj (DL n p) (by omega) (by simp) s
  set s1 := s.setReg (b + 140) 0 with hs1
  obtain ⟨e2, c2⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movI_spec (b + 141) 0 Zj (DL n p) (by omega) (by simp) s1
  set s2 := s1.setReg (b + 141) 0 with hs2
  obtain ⟨e3, c3⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movI_spec (b + 142) 1 Zj (DL n p) (by omega) (by rw [Int.natAbs_one]; omega) s2
  set s3 := s2.setReg (b + 142) 1 with hs3
  have q3 (i : ℕ) (h0 : i ≠ b + 140) (h1 : i ≠ b + 141) (h2 : i ≠ b + 142) : s3.reg i = s.reg i := by
    rw [hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h2, hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h1, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h0]
  have r30 : s3.reg 0 = n := by rw [q3 0 (by omega) (by omega) (by omega), kr 0 (by omega), h0]
  obtain ⟨d1, d2, d3, d4, dc⟩ := dblS_spec n (b + 142) Zj (DL n p) (by omega) (by positivity) hnD hn s3 r30
    (by rw [hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same])
  set s4 := ((dblS (b + 142)).run s3).val with hs4
  have hval : ((preS b).run s).val = s4 := by
    rw [preS, run_seq_val, e1, run_seq_val, e2, run_seq_val, e3]
  have hcost : ((preS b).run s).cost = ((Prog.ins (.mov (.reg (b + 140)) (.imm 0))).run s).cost +
      (((Prog.ins (.mov (.reg (b + 141)) (.imm 0))).run s1).cost +
        (((Prog.ins (.mov (.reg (b + 142)) (.imm 1))).run s2).cost + ((dblS (b + 142)).run s3).cost)) := by
    rw [preS, run_seq_cost, e1, run_seq_cost, e2, run_seq_cost, e3]
  have q4 (i : ℕ) (h0 : i ≠ b + 140) (h1 : i ≠ b + 141) (h2 : i ≠ b + 142) : s4.reg i = s.reg i := by
    rw [d2 i h2, q3 i h0 h1 h2]
  rw [hval]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun j hj => by rw [q4 j (by omega) (by omega) (by omega), kr j hj],
    by rw [d3, hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ka],
    by rw [d4, hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ko], ?_, ?_, d1⟩,
    by rw [hcost]; unfold preCost; omega⟩
  · rw [q4 _ (by omega) (by omega) (by omega), rb]
  · rw [q4 _ (by omega) (by omega) (by omega), rb1]
  · rw [q4 _ (by omega) (by omega) (by omega), rb2]
  · rw [q4 _ (by omega) (by omega) (by omega), rb3]
  · rw [q4 _ (by omega) (by omega) (by omega), rb4]
  · rw [q4 _ (by omega) (by omega) (by omega), rb5]
  · rw [d2 _ (by omega), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs1,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  · rw [d2 _ (by omega), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]

set_option maxHeartbeats 1000000 in
theorem uS_step (e0 e1 : AE) (hw0 : e0.wf 1 PrmC.caM = true) (hm0 : e0.mx PrmC.caM ≤ 50000)
    (hw1 : e1.wf 1 PrmC.caM = true) (hm1 : e1.mx PrmC.caM ≤ 50000) (b Zj n p : ℕ) (s0 : St)
    (hbZ : b + 20000 < 2 ^ Zj) (k : ℕ) (hk : k < Prm.J n) (s : St) (hs : StInv e0 e1 b n p s0 k s)
    (hat : AtomsAt s (b + 100) (PrmC.aMr n p (Prm.J n - 1 - k)) (b + 4) (ZG n p))
    (hv : ValsAt (b + 100) [e0, e1] (PrmC.aMr n p (Prm.J n - 1 - k)) s) :
    StInv e0 e1 b n p s0 (k + 1) ((uS b).run s).val ∧ (∀ i < b + 120, ((uS b).run s).val.reg i = s.reg i) ∧
      ((uS b).run s).cost ≤ uCost n p Zj := by
  obtain ⟨kr, ka, ko, ⟨rb, rb1, rb2, rb3, rb4, rb5⟩, rS1, rS2, rD⟩ := hs
  obtain ⟨D1, D2, D3, D4, D5, D6⟩ := DL_facts n p
  have hZ2 : 2 ≤ ZG n p := by have := ZG_ge n p; omega
  have hj : Prm.J n - 1 - k ≤ Prm.J n := by omega
  have v0 : s.reg (b + 120) = ((e0.eval (PrmC.aMr n p (Prm.J n - 1 - k)) : ℕ) : ℤ) := by
    have := hv 0 (by simp); simpa using this
  have v1 : s.reg (b + 121) = ((e1.eval (PrmC.aMr n p (Prm.J n - 1 - k)) : ℕ) : ℤ) := by
    have := hv 1 (by simp); simpa using this
  have l0 := lt_of_Lt hZ2 e0 (ltLv hw0 hm0 n p _ hj)
  have l1 := lt_of_Lt hZ2 e1 (ltLv hw1 hm1 n p _ hj)
  have a8 : s.reg (b + 108) = (itS n k : ℤ) := by
    have := hat.1 8 (by simp [PrmC.aMr]); rw [aMr_eq n p k hk] at this; simpa using this
  have S0 := lsum_lt hw0 hm0 n p (Prm.J n - (k + 1))
  have S1 := lsum_lt hw1 hm1 n p (Prm.J n - (k + 1))
  have e0s := lsum_succ e0 n p k hk
  have e1s := lsum_succ e1 n p k hk
  obtain ⟨f1, c1⟩ := opReg (o := .add) (d := b + 140) (x := b + 140) (a := .reg (b + 120)) (s := s) (Zj := Zj)
    (D := DL n p) (vx := lsum e0 n p (Prm.J n - k)) (va := e0.eval (PrmC.aMr n p (Prm.J n - 1 - k)))
    (r := lsum e0 n p (Prm.J n - (k + 1))) (by omega) (by omega) rS1 v0
    ⟨by omega, by rw [v0]; simpa using (show e0.eval (PrmC.aMr n p (Prm.J n - 1 - k)) < 2 ^ DL n p by omega)⟩
    (by simp only [Op.app]; rw [e0s]; push_cast; ring) (by omega) S0
  set s1 := s.setReg (b + 140) ((lsum e0 n p (Prm.J n - (k + 1)) : ℕ) : ℤ) with hs1
  have q1 (i : ℕ) (h : i ≠ b + 140) : s1.reg i = s.reg i := _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h
  obtain ⟨f2, c2⟩ := opReg (o := .add) (d := b + 141) (x := b + 141) (a := .reg (b + 121)) (s := s1) (Zj := Zj)
    (D := DL n p) (vx := lsum e1 n p (Prm.J n - k)) (va := e1.eval (PrmC.aMr n p (Prm.J n - 1 - k)))
    (r := lsum e1 n p (Prm.J n - (k + 1))) (by omega) (by omega) (by rw [q1 _ (by omega), rS2])
    (by show s1.reg (b + 121) = _; rw [q1 _ (by omega), v1])
    ⟨by omega, by rw [q1 _ (by omega), v1]; simpa using
      (show e1.eval (PrmC.aMr n p (Prm.J n - 1 - k)) < 2 ^ DL n p by omega)⟩
    (by simp only [Op.app]; rw [e1s]; push_cast; ring) (by omega) S1
  set s2 := s1.setReg (b + 141) ((lsum e1 n p (Prm.J n - (k + 1)) : ℕ) : ℤ) with hs2
  have q2 (i : ℕ) (h : i ≠ b + 141) (h' : i ≠ b + 140) : s2.reg i = s.reg i := by
    rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h, q1 i h']
  obtain ⟨f3, c3⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (b + 142) (b + 108) Zj (DL n p) (by omega) (by omega) s2
    (by rw [q2 _ (by omega) (by omega), a8]; simpa using (show itS n k < 2 ^ DL n p from
      lt_of_le_of_lt (itS_le n k) D1))
  have hval : ((uS b).run s).val = s2.setReg (b + 142) (s2.reg (b + 108)) := by
    rw [uS, run_seq_val, f1, run_seq_val, f2, f3]
  have hcost : ((uS b).run s).cost = ((Prog.ins (.op .add (.reg (b + 140)) (.reg (b + 140)) (.reg (b + 120)))).run s).cost +
      (((Prog.ins (.op .add (.reg (b + 141)) (.reg (b + 141)) (.reg (b + 121)))).run s1).cost +
        ((Prog.ins (.mov (.reg (b + 142)) (.reg (b + 108)))).run s2).cost) := by
    rw [uS, run_seq_cost, f1, run_seq_cost, f2]
  have fr (i : ℕ) (h0 : i ≠ b + 140) (h1 : i ≠ b + 141) (h2 : i ≠ b + 142) :
      (s2.setReg (b + 142) (s2.reg (b + 108))).reg i = s.reg i := by
    rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h2, q2 i h1 h0]
  rw [hval]
  refine ⟨⟨fun j hj => by rw [fr j (by omega) (by omega) (by omega), kr j hj],
    by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ka],
    by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ko],
    ⟨by rw [fr _ (by omega) (by omega) (by omega), rb], by rw [fr _ (by omega) (by omega) (by omega), rb1],
      by rw [fr _ (by omega) (by omega) (by omega), rb2], by rw [fr _ (by omega) (by omega) (by omega), rb3],
      by rw [fr _ (by omega) (by omega) (by omega), rb4], by rw [fr _ (by omega) (by omega) (by omega), rb5]⟩,
    by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same],
    by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same],
    by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, q2 _ (by omega) (by omega), a8, show k + 1 - 1 = k by omega]⟩,
    fun i hi => fr i (by omega) (by omega) (by omega), by rw [hcost]; unfold uCost; omega⟩

end W12p

end IBC

end LinearQuerySynthesis

