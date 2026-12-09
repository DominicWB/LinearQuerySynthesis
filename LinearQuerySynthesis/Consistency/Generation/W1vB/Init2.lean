import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.Mach
import LinearQuerySynthesis.Consistency.Generation.W1vB.Init

set_option autoImplicit false

/-! Supporting definitions and lemmas (`pow2P`, `pow2P_spec`, `initA`, `initB`, `initC`, `initP`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1v

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin
open W1k

/-! ### `2^W` -/

/-- `68 := 2^(reg 18)` by doubling. -/
def pow2P : Prog :=
  .seq (.ins (.mov (.reg 68) (.imm 1))) (.rep (.reg 18) (.ins (.op .add (.reg 68) (.reg 68) (.reg 68))))

theorem pow2P_spec {Z W : ℕ} (hWZ : W < Z) (h68 : 68 < 2 ^ Z) :
    Triple (fun s => s.reg 18 = W) pow2P (fun s s' => s' = s.setReg 68 ((2 ^ W : ℕ) : ℤ))
      (2 * cB Z + (acc 18 W + 1 + W * (cN W 1 + 2 * cB Z))) := by
  intro s hs
  have hpow : ∀ k ≤ W, 2 ^ k < 2 ^ Z := fun k hk =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hk) (Nat.pow_lt_pow_right (by norm_num) hWZ)
  set s₀ := ((Prog.ins (.mov (.reg 68) (.imm 1))).run s).val with hs₀
  have e₀ : s₀ = s.setReg 68 1 := rfl
  have c₀ := (tr_movI 68 Z 1 h68 (natAbs_lt (x := 1) (by omega)) s trivial).2
  let I : ℕ → St → Prop := fun i t => i ≤ W ∧ t = s.setReg 68 ((2 ^ (W - i) : ℕ) : ℤ)
  have hstep : ∀ i t, i < W → I (i + 1) t →
      I i ((Prog.ins (.op .add (.reg 68) (.reg 68) (.reg 68))).run t).val ∧
        ((Prog.ins (.op .add (.reg 68) (.reg 68) (.reg 68))).run t).cost ≤ 2 * cB Z := by
    intro i t hi ⟨_, ht⟩
    have hr : t.reg 68 = ((2 ^ (W - (i + 1)) : ℕ) : ℤ) := by rw [ht, setReg_eq]
    have e2 : (2 : ℕ) ^ (W - i) = 2 ^ (W - (i + 1)) + 2 ^ (W - (i + 1)) := by
      rw [show W - i = W - (i + 1) + 1 by omega, pow_succ]; ring
    have h1 := hpow (W - (i + 1)) (by omega)
    have h2 := hpow (W - i) (by omega)
    obtain ⟨p1, p2⟩ := tr_opR .add 68 68 68 Z h68 h68 h68 t
      ⟨by rw [hr]; exact natAbs_lt h1, by rw [hr]; exact natAbs_lt h1, by
        rw [hr]; show (((2 ^ (W - (i + 1)) : ℕ) : ℤ) + ((2 ^ (W - (i + 1)) : ℕ) : ℤ)).natAbs < _
        rw [← Nat.cast_add, ← e2]; exact natAbs_lt h2⟩
    refine ⟨⟨by omega, ?_⟩, p2⟩
    rw [p1, hr, ht, setReg_setReg]
    show s.setReg 68 (((2 ^ (W - (i + 1)) : ℕ) : ℤ) + ((2 ^ (W - (i + 1)) : ℕ) : ℤ)) = _
    rw [← Nat.cast_add, ← e2]
  obtain ⟨⟨-, hf⟩, hcost⟩ := rep_sum (x := 18) (body := .ins (.op .add (.reg 68) (.reg 68) (.reg 68))) (I := I)
    (B := fun _ => 2 * cB Z) (m := W) hstep s₀
    ⟨⟨le_rfl, by rw [e₀, Nat.sub_self, pow_zero]; rfl⟩, by rw [e₀, setReg_ne _ _ (by omega)]; exact hs⟩
  refine ⟨?_, ?_⟩
  · rw [pow2P, run_seq_val, ← hs₀, hf, Nat.sub_zero]
  · rw [pow2P, run_seq_cost, ← hs₀]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hcost
    omega

/-! ### The initialisation -/

/-- `kr := n_in · W` (register `1`), `B := n_in` (register `2`). -/
def initA : Prog := .seq (.ins (.op .mul (.reg 1) (.reg 19) (.reg 18))) (.ins (.mov (.reg 2) (.reg 19)))

/-- Array `1` the identity on `[0, kr)`, array `0` the table `tab1`. -/
def initB : Prog := .seq (fillP 1 46 1 (.reg 46)) fillTabP

/-- The compile-state registers `64 … 70` and register `62 := 0`. -/
def initC : Prog :=
  .seq (.ins (.op .add (.reg 64) (.reg 1) (.imm 2))) (.seq (.ins (.mov (.reg 65) (.reg 18)))
    (.seq (.ins (.mov (.reg 66) (.reg 1))) (.seq (.ins (.op .add (.reg 67) (.reg 1) (.imm 1)))
      (.seq pow2P (.seq (.ins (.mov (.reg 69) (.reg 19))) (.seq (.ins (.mov (.reg 70) (.reg 19)))
        (.ins (.mov (.reg 62) (.imm 0)))))))))

/-- **The initialisation of the first stage.** -/
def initP : Prog := .seq initA (.seq initB initC)

/-- The state `initC` leaves. -/
def initCSt (s : St) (W nI : ℕ) : St :=
  (((((((s.setReg 64 ((nI * W + 2 : ℕ) : ℤ)).setReg 65 (W : ℤ)).setReg 66 ((nI * W : ℕ) : ℤ)).setReg 67
    ((nI * W + 1 : ℕ) : ℤ)).setReg 68 ((2 ^ W : ℕ) : ℤ)).setReg 69 (nI : ℤ)).setReg 70 (nI : ℤ)).setReg 62 0

theorem initC_spec {Z W nI : ℕ} (hW1 : 1 ≤ W) (hWZ : W < Z) (hkZ : nI * W + 2 < 2 ^ Z) (h128 : 128 < 2 ^ Z) :
    Triple (fun s => s.reg 1 = ((nI * W : ℕ) : ℤ) ∧ s.reg 18 = W ∧ s.reg 19 = nI) initC
      (fun s s' => s' = initCSt s W nI) (14 * cB Z + (2 * cB Z + (acc 18 W + 1 + W * (cN W 1 + 2 * cB Z)))) := by
  have hW : W < 2 ^ Z := lt_of_lt_of_le hWZ (Nat.lt_two_pow_self).le
  have hnI : nI < 2 ^ Z := by
    have : nI ≤ nI * W := Nat.le_mul_of_pos_right _ hW1; omega
  let Q : St → Prop := fun s => s.reg 1 = ((nI * W : ℕ) : ℤ) ∧ s.reg 18 = W ∧ s.reg 19 = nI
  have hQ : ∀ (s : St) (d : ℕ) (x : ℤ), d ≠ 1 → d ≠ 18 → d ≠ 19 → Q s → Q (s.setReg d x) :=
    fun s d x h1 h2 h3 hs => ⟨by rw [setReg_ne _ _ (Ne.symm h1)]; exact hs.1,
      by rw [setReg_ne _ _ (Ne.symm h2)]; exact hs.2.1, by rw [setReg_ne _ _ (Ne.symm h3)]; exact hs.2.2⟩
  have t1 : Triple Q (.ins (.op .add (.reg 64) (.reg 1) (.imm 2)))
      (fun s s' => s' = s.setReg 64 ((nI * W + 2 : ℕ) : ℤ)) (2 * cB Z) :=
    Triple.weaken (tr_opI .add 64 1 Z 2 (by omega) (by omega) (natAbs_lt (x := 2) (by omega)))
      (fun s hs => ⟨by rw [hs.1]; exact natAbs_lt (by omega), by
        rw [hs.1]; show (((nI * W : ℕ) : ℤ) + 2).natAbs < _; omega⟩)
      (fun s s' hs h => by rw [h, hs.1]; push_cast; rfl) le_rfl
  have t2 : Triple Q (.ins (.mov (.reg 65) (.reg 18))) (fun s s' => s' = s.setReg 65 (W : ℤ)) (2 * cB Z) :=
    Triple.weaken (tr_movR 65 18 Z (by omega) (by omega)) (fun s hs => by rw [hs.2.1]; exact natAbs_lt hW)
      (fun s s' hs h => by rw [h, hs.2.1]) le_rfl
  have t3 : Triple Q (.ins (.mov (.reg 66) (.reg 1))) (fun s s' => s' = s.setReg 66 ((nI * W : ℕ) : ℤ))
      (2 * cB Z) :=
    Triple.weaken (tr_movR 66 1 Z (by omega) (by omega)) (fun s hs => by rw [hs.1]; exact natAbs_lt (by omega))
      (fun s s' hs h => by rw [h, hs.1]) le_rfl
  have t4 : Triple Q (.ins (.op .add (.reg 67) (.reg 1) (.imm 1)))
      (fun s s' => s' = s.setReg 67 ((nI * W + 1 : ℕ) : ℤ)) (2 * cB Z) :=
    Triple.weaken (tr_opI .add 67 1 Z 1 (by omega) (by omega) (natAbs_lt (x := 1) (by omega)))
      (fun s hs => ⟨by rw [hs.1]; exact natAbs_lt (by omega), by
        rw [hs.1]; show (((nI * W : ℕ) : ℤ) + 1).natAbs < _; omega⟩)
      (fun s s' hs h => by rw [h, hs.1]; push_cast; rfl) le_rfl
  have t5 : Triple Q pow2P (fun s s' => s' = s.setReg 68 ((2 ^ W : ℕ) : ℤ))
      (2 * cB Z + (acc 18 W + 1 + W * (cN W 1 + 2 * cB Z))) :=
    Triple.weaken (pow2P_spec hWZ (by omega)) (fun s hs => hs.2.1) (fun _ _ _ h => h) le_rfl
  have t6 : Triple Q (.ins (.mov (.reg 69) (.reg 19))) (fun s s' => s' = s.setReg 69 (nI : ℤ)) (2 * cB Z) :=
    Triple.weaken (tr_movR 69 19 Z (by omega) (by omega)) (fun s hs => by rw [hs.2.2]; exact natAbs_lt hnI)
      (fun s s' hs h => by rw [h, hs.2.2]) le_rfl
  have t7 : Triple Q (.ins (.mov (.reg 70) (.reg 19))) (fun s s' => s' = s.setReg 70 (nI : ℤ)) (2 * cB Z) :=
    Triple.weaken (tr_movR 70 19 Z (by omega) (by omega)) (fun s hs => by rw [hs.2.2]; exact natAbs_lt hnI)
      (fun s s' hs h => by rw [h, hs.2.2]) le_rfl
  have t8 : Triple Q (.ins (.mov (.reg 62) (.imm 0))) (fun s s' => s' = s.setReg 62 0) (2 * cB Z) :=
    Triple.weaken (tr_movI 62 Z 0 (by omega) (natAbs_lt (x := 0) (by omega))) (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl
  have h := Triple.seqEq t1 (fun s hs => hQ s _ _ (by omega) (by omega) (by omega) hs)
    (Triple.seqEq t2 (fun s hs => hQ s _ _ (by omega) (by omega) (by omega) hs)
    (Triple.seqEq t3 (fun s hs => hQ s _ _ (by omega) (by omega) (by omega) hs)
    (Triple.seqEq t4 (fun s hs => hQ s _ _ (by omega) (by omega) (by omega) hs)
    (Triple.seqEq t5 (fun s hs => hQ s _ _ (by omega) (by omega) (by omega) hs)
    (Triple.seqEq t6 (fun s hs => hQ s _ _ (by omega) (by omega) (by omega) hs)
    (Triple.seqEq t7 (fun s hs => hQ s _ _ (by omega) (by omega) (by omega) hs) t8))))))
  exact Triple.weaken h (fun s hs => hs) (fun s s' _ e => e) (by omega)

/-- **The initialisation of the first stage.** -/
theorem initP_spec {Z W nI : ℕ} (hW1 : 1 ≤ W) (hWZ : W < Z) (hkZ : nI * W + 2 < 2 ^ Z) (h128 : 128 < 2 ^ Z) :
    Triple (fun s => s.reg 18 = W ∧ s.reg 19 = nI) initP
      (fun s s' => s'.reg 1 = ((nI * W : ℕ) : ℤ) ∧ s'.reg 2 = nI ∧ s'.reg 62 = 0 ∧
        s'.reg 64 = ((nI * W + 2 : ℕ) : ℤ) ∧ s'.reg 65 = W ∧ s'.reg 66 = ((nI * W : ℕ) : ℤ) ∧
        s'.reg 67 = ((nI * W + 1 : ℕ) : ℤ) ∧ s'.reg 68 = ((2 ^ W : ℕ) : ℤ) ∧ s'.reg 69 = nI ∧ s'.reg 70 = nI ∧
        (∀ i < nI * W, s'.arr 1 i = (i : ℤ)) ∧ (∀ t < nI * W, s'.arr 0 t = ((tab1 W nI t : ℕ) : ℤ)) ∧
        (∀ A, A ≠ 0 → A ≠ 1 → s'.arr A = s.arr A) ∧
        (∀ j < 64, j ≠ 1 → j ≠ 2 → j ≠ 46 → j ≠ 47 → j ≠ 62 → s'.reg j = s.reg j) ∧ s'.out = s.out)
      (100 * (nI * W + W + 1) * cB Z) := by
  rintro s ⟨h18, h19⟩
  have hW : W < 2 ^ Z := lt_of_lt_of_le hWZ (Nat.lt_two_pow_self).le
  have hnI : nI < 2 ^ Z := by
    have : nI ≤ nI * W := Nat.le_mul_of_pos_right _ hW1; omega
  have hB := cB_ge Z
  -- A
  have tA := Triple.seqEq (tr_opR .mul 1 19 18 Z (by omega) (by omega) (by omega))
    (pre₂ := fun s => (s.reg 19).natAbs < 2 ^ Z)
    (fun s hs => by rw [setReg_ne _ _ (by omega)]; exact hs.1) (tr_movR 2 19 Z (by omega) (by omega))
  obtain ⟨eA, cA⟩ := tA s ⟨by rw [h19]; exact natAbs_lt hnI, by rw [h18]; exact natAbs_lt hW, by
    rw [h19, h18]; show ((nI : ℤ) * (W : ℤ)).natAbs < _; rw [← Nat.cast_mul]; exact natAbs_lt (by omega)⟩
  set sA := (initA.run s).val with hsA
  have hsA' : sA = (s.setReg 1 ((nI * W : ℕ) : ℤ)).setReg 2 (nI : ℤ) := by
    rw [hsA, initA, eA]; simp only [Op.app, h19, h18, setReg_ne _ _ (show (19 : ℕ) ≠ 1 by omega)]; push_cast; rfl
  have hsA1 : sA.reg 1 = ((nI * W : ℕ) : ℤ) := by rw [hsA', setReg_ne _ _ (by omega), setReg_eq]
  have hsA2 : sA.reg 2 = (nI : ℤ) := by rw [hsA', setReg_eq]
  have rA : ∀ j, j ≠ 1 → j ≠ 2 → sA.reg j = s.reg j := fun j h1 h2 => by
    rw [hsA', setReg_ne _ _ h2, setReg_ne _ _ h1]
  -- B: the two fills
  obtain ⟨⟨f1, -, f3, f4, f5⟩, cB1⟩ := fillP_spec (A := 1) (c := 46) (d := 1) (Z := Z) (L := nI * W)
    (x := .reg 46) (f := fun i => (i : ℤ)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun t i h => h) (fun t i h hi => by show acc 46 (t.reg 46) ≤ _; rw [h]; exact acc_le' (by omega) (natAbs_lt (by omega)))
    (fun i hi => natAbs_lt (by omega)) sA hsA1
  set sB1 := ((fillP 1 46 1 (.reg 46)).run sA).val with hsB1
  have rB1 : ∀ j, j ≠ 46 → sB1.reg j = sA.reg j := f4
  obtain ⟨⟨g1, g2, g3, g4⟩, cB2⟩ := fillTabP_spec (Z := Z) (L := nI * W) (W := W) (K := nI) (by omega) hW hnI
    (by omega) sB1 ⟨(by rw [rB1 1 (by omega), hsA1]), (by
      rw [rB1 18 (by omega), rA 18 (by omega) (by omega)]; exact h18), (by
      rw [rB1 19 (by omega), rA 19 (by omega) (by omega)]; exact h19)⟩
  set sB := (fillTabP.run sB1).val with hsB
  have rB : ∀ j, j ≠ 46 → j ≠ 47 → sB.reg j = sA.reg j := fun j h1 h2 => (g3 j h1 h2).trans (rB1 j h1)
  -- C
  obtain ⟨eC, cC⟩ := initC_spec (Z := Z) (W := W) (nI := nI) hW1 hWZ hkZ h128 sB
    ⟨(by rw [rB 1 (by omega) (by omega), hsA1]), (by
      rw [rB 18 (by omega) (by omega), rA 18 (by omega) (by omega)]; exact h18), (by
      rw [rB 19 (by omega) (by omega), rA 19 (by omega) (by omega)]; exact h19)⟩
  have eP : (initP.run s).val = initCSt sB W nI := by
    rw [initP, run_seq_val, run_seq_val, ← hsA]
    show (initC.run (initB.run sA).val).val = _
    rw [initB, run_seq_val, ← hsB1, ← hsB, eC]
  have cP : (initP.run s).cost = (initA.run s).cost + ((fillP 1 46 1 (.reg 46)).run sA).cost +
      (fillTabP.run sB1).cost + (initC.run sB).cost := by
    simp only [initP, initB, run_seq_cost, run_seq_val]
    rw [← hsA, ← hsB1, ← hsB]
    omega
  rw [eP, cP]
  have v62 : (initCSt sB W nI).reg 62 = 0 := by simp only [initCSt, setReg_eq]
  have cR : ∀ j, j ≠ 62 → (j < 64 ∨ 70 < j) → (initCSt sB W nI).reg j = sB.reg j := fun j h62 hj => by
    unfold initCSt
    rw [setReg_ne _ _ h62, setReg_ne _ _ (by omega), setReg_ne _ _ (by omega), setReg_ne _ _ (by omega),
      setReg_ne _ _ (by omega), setReg_ne _ _ (by omega), setReg_ne _ _ (by omega), setReg_ne _ _ (by omega)]
  refine ⟨⟨?_, ?_, v62, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [cR 1 (by omega) (by omega), rB 1 (by omega) (by omega), hsA1]
  · rw [cR 2 (by omega) (by omega), rB 2 (by omega) (by omega), hsA2]
  · simp only [initCSt, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg]; norm_num
  · simp only [initCSt, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg]; norm_num
  · simp only [initCSt, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg]; norm_num
  · simp only [initCSt, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg]; norm_num
  · simp only [initCSt, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg]; norm_num
  · simp only [initCSt, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg]; norm_num
  · simp only [initCSt, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg]; norm_num
  · intro i hi; simp only [initCSt, setReg_arr]; rw [g2 1 (by omega)]; exact f1 i hi
  · intro t ht; simp only [initCSt, setReg_arr]; exact g1 t ht
  · intro A h0 h1; simp only [initCSt, setReg_arr]; rw [g2 A h0, f3 A h1, hsA']; rfl
  · intro j hj h1 h2 h46 h47 h62
    rw [cR j h62 (by omega), rB j h46 h47, rA j h1 h2]
  · simp only [initCSt, setReg_out]; rw [g4, f5, hsA']; rfl
  · -- the cost
    have hacc : acc 18 W ≤ 2 * Z + 1 := acc_le' (by omega) (natAbs_lt hW)
    have hcN : cN W 1 ≤ cB Z := cN_le_cB hW (by omega)
    have hacc1 : acc 1 ((nI * W : ℕ) : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (natAbs_lt (by omega))
    have hcN2 : cN (nI * W) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e1 : nI * W * (6 * cB Z) = 6 * (nI * W * cB Z) := by ring
    have e2 : nI * W * (cN (nI * W) 1 + 10 * cB Z) ≤ 11 * (nI * W * cB Z) :=
      calc _ ≤ nI * W * (11 * cB Z) := Nat.mul_le_mul_left _ (by omega)
        _ = 11 * (nI * W * cB Z) := by ring
    have e3 : W * (cN W 1 + 2 * cB Z) ≤ 3 * (W * cB Z) :=
      calc _ ≤ W * (3 * cB Z) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * (W * cB Z) := by ring
    have e4 : 100 * (nI * W + W + 1) * cB Z = 100 * (nI * W * cB Z) + 100 * (W * cB Z) + 100 * cB Z := by ring
    have cA' : (initA.run s).cost ≤ 2 * cB Z + 2 * cB Z := cA
    rw [e4]
    rw [e1] at cB1
    omega

/-! ### The two constant gates -/

/-- The six emissions of the two constant gates. -/
def emitP : Prog :=
  .seq (.ins (.emit (.imm 3) (.imm 0))) (.seq (.ins (.emit (.reg 0) (.imm 0))) (.seq (.ins (.emit (.reg 0) (.imm 0)))
    (.seq (.ins (.emit (.imm 3) (.imm 1))) (.seq (.ins (.emit (.reg 0) (.imm 0))) (.ins (.emit (.reg 0) (.imm 0)))))))

/-- **The two constant gates**: emitted in emit mode (register `3` nonzero), nothing in count mode. -/
def constP : Prog := .ite (.reg 3) emitP .skip

theorem emitP_run (s : St) (v : ℕ) (hv : s.reg 0 = v) :
    (emitP.run s).val = { s with out := s.out ++ (Kill.gateBits v (Gt.const 0) ++ Kill.gateBits v (Gt.const 1)) } ∧
      (emitP.run s).cost ≤ 4 * acc 0 v + 4 * v + 30 := by
  have hv' : (s.reg 0).toNat = v := by rw [hv]; simp
  refine ⟨?_, ?_⟩
  · simp only [emitP, run_seq_val, run_ins, Ins.run, Arg.val, hv']
    simp only [Kill.gateBits, ProductSerial.fields, List.append_assoc]
    rfl
  · simp only [emitP, run_seq_cost, run_ins, Ins.run, Arg.val, Arg.cost, hv]
    simp only [Int.toNat_natCast]
    have h3 : Nat.size 3 ≤ 2 := Nat.size_le.2 (by norm_num)
    norm_num
    omega

theorem tapeOf_consts (e : Bool) (v kr B : ℕ) (tab : ℕ → ℕ) :
    tapeOf e v kr B tab [Gt.const 0, Gt.const 1] =
      if e then Kill.gateBits v (Gt.const 0) ++ Kill.gateBits v (Gt.const 1) else [] := by
  cases e <;> simp [tapeOf, Gt.reloc]

/-- **The two constant gates.** -/
theorem constP_spec {Z v : ℕ} (e : Bool) (kr B : ℕ) (tab : ℕ → ℕ) (hv : v < 2 ^ Z) :
    Triple (fun s => s.reg 0 = v ∧ s.reg 3 = (if e then 1 else 0)) constP
      (fun s s' => s' = { s with out := s.out ++ tapeOf e v kr B tab [Gt.const 0, Gt.const 1] })
      (10 * (v + cB Z)) := by
  have hB := cB_ge Z
  have ha0 : acc 0 v ≤ 2 * Z + 1 := acc_le' (Nat.one_le_two_pow) (natAbs_lt hv)
  refine Triple.weaken (Triple.iteR (Tx := 4) (T₁ := 4 * acc 0 v + 4 * v + 30) (T₂ := 0)
    (post := fun s s' => s' = { s with out := s.out ++ tapeOf e v kr B tab [Gt.const 0, Gt.const 1] }) ?_ ?_ ?_)
    (fun s hs => hs) (fun _ _ _ h => h) ?_
  · rintro s ⟨⟨h0, h3⟩, hne⟩
    have he : e = true := by cases e <;> simp_all
    obtain ⟨r1, r2⟩ := emitP_run s v h0
    exact ⟨by rw [r1, tapeOf_consts, he]; rfl, r2⟩
  · rintro s ⟨⟨h0, h3⟩, hz⟩
    have he : e = false := by cases e <;> simp_all
    refine ⟨?_, by simp⟩
    rw [run_skip, tapeOf_consts, he]
    cases s; simp
  · rintro s ⟨-, h3⟩
    show (3 : ℕ).size + (s.reg 3).natAbs.size + 1 ≤ 4
    rw [h3]; split_ifs <;> decide
  · simp only [Nat.max_def]; split_ifs <;> omega

end W1v

end IBC

end LinearQuerySynthesis
