import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.Cost

set_option autoImplicit false

/-!
# The writers of the arrays of `envCA` at the budget `BdA2` (level tables, numbers, powers)

`TabW F` (the writer of one array, at `BdA2`, `Frame.lean`) for:

* **`lvTab_W`**: every level table `lvF e c` (`e` over the level atoms with `e.Lt` at every level, `|c| ≤ 1`,
 at most 1100 operations);
* **`en_W`**: the numbers `prmG` of the stage (array `g`), by the list evaluator on `cgE` and
`wrRegs`;
* **`pow_W`**: the integer table `0`, the powers `2^j`, `j < BWA` (`powW`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12n

open Exec Gen Refined W1jB W1ga W12m D12

/-- **Every level table has a writer at `BdA2`.** -/
theorem lvTab_W (e : AE) (c : ℤ) (hc : c.natAbs ≤ 1) (hops : e.ops ≤ 1100)
    (he : ∀ n p i, i < Prm.J n → e.Lt (asLA n p i) (ZT n p)) : TabW (fun n p i => lvF e c n p i) := by
  refine ⟨fun A b _ => lvTabP b A e c, 2 ^ 99 * 1681, fun A b a Zi hb hA hZ n p s ⟨h0, h1, hA0⟩ => ?_⟩
  obtain ⟨⟨r1, r2, r3, r4⟩, rc⟩ := lvTab_run A b a Zi n p e c hc hops (he n p) hb hA hZ s h0 h1 hA0
  refine ⟨⟨r1, r2, r3, r4⟩, ?_⟩
  have := to_bd n p Zi (2 ^ 99) _ (rc.trans (lvTab_cost n p (Zi + 20) e hops))
  simpa [Nat.mul_assoc] using this

theorem evL_le (n p Y o : ℕ) : 8 * o * AE.opC (ZT n p) * cB Y ≤ 8 * o * 2 ^ 71 * Vu n p Y := by
  have h := opC_ZT n p
  calc 8 * o * AE.opC (ZT n p) * cB Y ≤ 8 * o * (2 ^ 71 * (n + p + 1) ^ 3) * cB Y :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = 8 * o * 2 ^ 71 * Vu n p Y := by unfold Vu; ring

theorem cgE_opsL : AE.opsL cgE ≤ 1000 := by decide

theorem asGA_eq (n p : ℕ) : asGA n p = [n, p, RS.rCh n p, Prm.J n, WireC.iB n p (RS.rCh n p) (Prm.J n)] := rfl

theorem cgE_get (n p j : ℕ) (hj : j < 8) :
    (cgE.map (AE.eval (asGA n p))).getD j 0 = (WCA9.prmG n p (RS.rCh n p)).getD j 0 := by
  rw [asGA_eq, cgE_val, List.getD_append _ _ _ _ (by rw [WCA9.prmG]; simp; omega)]

theorem cg_eval (n p j : ℕ) (hj : j < 16) : (ge cgE j).eval (asGA n p) = (cgE.map (AE.eval (asGA n p))).getD j 0 :=
  ge_eval _ _ (by rw [cgE_length]; exact hj)

/-- The numbers: setup, the global atoms, `cgE`, the first eight into the array. -/
def enP (b A : ℕ) : Prog := Prog.seqs [
  stP b, .ins (.mov (.reg (b + 4)) (.reg (b + 12))),
  evPL b 5 (b + 13) (b + 128) (b + 32) cgE, wrRegs A (b + 24) (b + 32) 8]

/-- From the setup to the global atoms in `b … b + 4` (the move of `nC`). -/
theorem glob_at (b Y n p : ℕ) (hY : b + 5000 < 2 ^ Y) (s0 t : St)
    (ht : LvSt b n p (WireC.iB n p (RS.rCh n p) 0) (WireCA.oc n p (RS.rCh n p) 0)
      (WireC.iB n p (RS.rCh n p) (Prm.J n)) (WireC.iB n p (RS.rCh n p) 0) s0 t) :
    let t' := t.setReg (b + 4) (t.reg (b + 12))
    ((Prog.ins (.mov (.reg (b + 4)) (.reg (b + 12)))).run t).val = t' ∧
      ((Prog.ins (.mov (.reg (b + 4)) (.reg (b + 12)))).run t).cost ≤ 2 * (Y + ZT n p + 1) ∧
      AtomsAt t' b (asGA n p) (b + 13) (ZT n p) ∧ (∀ j, j ≠ b + 4 → t'.reg j = t.reg j) ∧
      t'.arr = t.arr ∧ t'.out = t.out := by
  obtain ⟨_, h0, h1, h2, h3, _, _, h12, h13, _⟩ := ht
  have hR : ∀ m, m ≤ 4999 → b + m < 2 ^ Y := fun m hm => by omega
  obtain ⟨e1, c1⟩ := movR_spec (b + 4) (b + 12) Y (ZT n p) (hR 4 (by omega)) (hR 12 (by omega)) t
    (by rw [h12]; exact natAbs_cast_lt (iB_lt n p _ le_rfl))
  refine ⟨e1, c1, ⟨fun m hm => ?_, by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), h13]⟩, fun j hj => _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hj,
    rfl, rfl⟩
  rw [asGA_eq] at hm ⊢
  simp only [List.length_cons, List.length_nil] at hm
  rcases m with _ | _ | _ | _ | _ | m
  · show (t.setReg (b + 4) (t.reg (b + 12))).reg b = _
    rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), h0]; rfl
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), h1]; rfl
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), h2]; rfl
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), h3]; rfl
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, h12]; rfl
  · omega

/-- **The numbers of the stage have a writer at `BdA2`.** -/
theorem en_W : TabW (fun n p i => ((WCA9.envCA n p (RS.rCh n p)).en i : ℤ)) := by
  refine ⟨fun A b _ => enP b A, 2 ^ 100 * 1681, fun A b a Zi hb hA hZi n p s ⟨h0, h1, hA0⟩ => ?_⟩
  set Y := Zi + 20 with hYdef
  have hpow : 2 ^ Y = 2 ^ Zi * 1048576 := by rw [hYdef, pow_add]; norm_num
  have h1Z : 1 ≤ 2 ^ Zi := Nat.one_le_two_pow
  have hY : b + 5000 < 2 ^ Y := by omega
  have hAY : A < 2 ^ Y := by omega
  have hR : ∀ m, m ≤ 4999 → b + m < 2 ^ Y := fun m hm => by omega
  have hZ := two_le_ZT n p
  -- step 1: the setup
  obtain ⟨⟨l1, l2, l3, l4, l5⟩, c1⟩ := stP_spec b Y n p hb hY s h0 h1
  set t1 := ((stP b).run s).val with ht1
  -- step 2: the global atoms
  obtain ⟨e2, c2, hAt, k2, a2, o2⟩ := glob_at b Y n p hY s t1 l1
  set t2 := t1.setReg (b + 4) (t1.reg (b + 12)) with ht2
  -- step 3: the numbers
  have hw : b + 128 + scrL cgE < 2 ^ Y := by
    unfold scrL; have := cgE_opsL
    exact lt_of_le_of_lt (show b + 128 + (4 * AE.opsL cgE + 8) ≤ b + 4999 by omega) (hR 4999 le_rfl)
  obtain ⟨⟨f1, f2, f3, f4⟩, c3⟩ := evPL_spec b 5 (b + 13) (b + 128) (asGA n p) (ZT n p) Y rfl (by omega)
    (by omega) hZ cgE (b + 32) (by rw [cgE_length]; omega) (Or.inr (by omega)) (Or.inl (by omega))
    (cgE_lt n p) hw t2 hAt
  set t3 := ((evPL b 5 (b + 13) (b + 128) (b + 32) cgE).run t2).val with ht3
  -- step 4: into the array
  have hv : ∀ i < 8, (t3.reg (b + 32 + i)).natAbs < 2 ^ ZT n p := fun i hi => by
    rw [f1 i (by rw [cgE_length]; omega), ← cg_eval n p i (by omega)]
    exact natAbs_cast_lt (AE.lt_of_Lt hZ _ (cgE_lt n p _ (ge_mem (by rw [cgE_length]; omega))))
  obtain ⟨w1, w2, w3, w4, w5, c4⟩ := wrRegs_spec A (b + 24) (b + 32) Y (ZT n p) hAY (hR 24 (by omega)) 8 t3
    (fun i _ => by omega) (by have := hR 40 (by omega); omega)
    (by have := Nat.lt_two_pow_self (n := ZT n p); unfold ZT at this ⊢; simp only [pow_one] at this ⊢; omega)
    (by have := hR 4999 (by omega); omega) hv
  set t4 := ((wrRegs A (b + 24) (b + 32) 8).run t3).val with ht4
  -- the final state
  let Qf : St → Prop := fun t => ((∀ i, t.arr A i = ((WCA9.envCA n p (RS.rCh n p)).en i : ℤ)) ∧
      (∀ j < b, t.reg j = s.reg j) ∧ (∀ B < a, B ≠ A → t.arr B = s.arr B) ∧ t.out = s.out)
  have hfin : Qf t4 := by
    refine ⟨fun i => ?_, fun j hj => ?_, fun B _ hB => ?_, ?_⟩
    · show t4.arr A i = (((WCA9.prmG n p (RS.rCh n p)).getD i 0 : ℕ) : ℤ)
      by_cases hi : i < 8
      · rw [w1 i hi, f1 i (by rw [cgE_length]; omega), cgE_get n p i hi]
      · rw [w2 i (by omega), f3, a2, l4, hA0 i, List.getD_eq_default _ _ (by rw [WCA9.prmG]; simp; omega)]
        rfl
    · rw [w4 j (by omega), f2 j (Or.inl (by omega)) (Or.inl (by omega)), k2 j (by omega), l1.1 j hj]
    · rw [w3 B hB, f3, a2, l4]
    · rw [w5, f4, o2, l5]
  have key := chain (Q := Qf) rfl c1 <| chain (Q := Qf) e2 c2 <| chain (Q := Qf) rfl c3 <|
    chain (Q := Qf) rfl c4 <| chain_nil (Q := Qf) hfin
  refine ⟨key.1, key.2.trans ?_⟩
  apply to_bd n p Zi (2 ^ 100)
  rw [← hYdef]
  obtain ⟨u1, u2, u3, u4, u5, _⟩ := units n p Y
  have hc1 := cSt_le n p Y
  have hx := (cB_ge1 Y).1
  have hz := ZT_le' n p
  have hzW : ZT n p ≤ 2 ^ 21 * Wu n p Y := by
    have : n + p + 1 ≤ Wu n p Y := u3.trans u2
    omega
  have e3 := evL_le n p Y (AE.opsL cgE + cgE.length)
  have m3 : 8 * (AE.opsL cgE + cgE.length) * 2 ^ 71 * Vu n p Y ≤ 8 * 1016 * 2 ^ 71 * Vu n p Y :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by
      rw [cgE_length]; have := cgE_opsL; omega)))
  omega

/--  The powers: setup, the global atoms, the length `BWA`, the table of powers. -/
def powP (b A : ℕ) : Prog := Prog.seqs [
  stP b, .ins (.mov (.reg (b + 4)) (.reg (b + 12))),
  evP b 5 (b + 13) (b + 128) (b + 24) (ge cgE 8), powW A (b + 25) (b + 26) (b + 24)]

theorem cg_val (n p j : ℕ) (hj : j < 16) : (ge cgE j).eval (asGA n p) =
    (WCA9.prmG n p (RS.rCh n p) ++ [WCA9.BWA n p (RS.rCh n p), Bin.PrmB.bZ n p, AddrC.eK n p, AddrC.eK n p - 3,
      2 ^ Bin.PrmB.bZ n p, 2 ^ WCA9.BWA n p (RS.rCh n p), 2 ^ (Bin.PrmB.bZ n p + 3), 2 ^ AddrC.eK n p]).getD j 0 := by
  rw [cg_eval n p j hj, asGA_eq, cgE_val]

theorem cg_lt (n p j : ℕ) (hj : j < 16) : (ge cgE j).eval (asGA n p) < 2 ^ ZT n p :=
  AE.lt_of_Lt (two_le_ZT n p) _ (cgE_lt n p _ (ge_mem (by rw [cgE_length]; exact hj)))

theorem BWA_lt (n p : ℕ) : WCA9.BWA n p (RS.rCh n p) < ZT n p := by
  have h := cg_lt n p 13 (by norm_num)
  rw [cg_val n p 13 (by norm_num)] at h
  exact (pow_lt_pow_iff_right₀ (by norm_num : 1 < 2)).1 h


/--  The integer table `0` of `envCA` is the table of powers `powL BWA`. -/
theorem tz0_eq (n p i : ℕ) :
    (WCA9.envCA n p (RS.rCh n p)).tz 0 i = (AsmT.powL (WCA9.BWA n p (RS.rCh n p))).getD i 0 := by
  show WCA9.tzCA n p (RS.rCh n p) 0 i = _
  unfold WCA9.tzCA WCA9.tabCA
  rw [ite_eq_left (by norm_num : 0 % 2 = 0)]
  by_cases hi : i < WCA9.BWA n p (RS.rCh n p)
  · rw [AsmT.powL_get hi, ite_eq_left ⟨by norm_num, hi⟩]
  · rw [List.getD_eq_default _ _ (by simp [AsmT.powL]; omega), ite_eq_right (fun h => hi h.2)]

/-- **The table of powers has a writer at `BdA2`.** -/
theorem pow_W : TabW (fun n p i => (WCA9.envCA n p (RS.rCh n p)).tz 0 i) := by
  refine ⟨fun A b _ => powP b A, 2 ^ 100 * 1681, fun A b a Zi hb hA hZi n p s ⟨h0, h1, hA0⟩ => ?_⟩
  set Y := Zi + 20 with hYdef
  have hpow : 2 ^ Y = 2 ^ Zi * 1048576 := by rw [hYdef, pow_add]; norm_num
  have h1Z : 1 ≤ 2 ^ Zi := Nat.one_le_two_pow
  have hY : b + 5000 < 2 ^ Y := by omega
  have hR : ∀ m, m ≤ 4999 → b + m < 2 ^ Y := fun m hm => by omega
  have hZ := two_le_ZT n p
  set L := WCA9.BWA n p (RS.rCh n p) with hL
  have hLZ := BWA_lt n p
  have hAY : A < 2 ^ Y := by omega
  have hYW : 2 ^ Y ≤ 2 ^ (Y + ZT n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLW : L < 2 ^ (Y + ZT n p) :=
    lt_of_lt_of_le (lt_of_lt_of_le hLZ Nat.lt_two_pow_self.le) (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- steps 1, 2
  obtain ⟨⟨l1, l2, l3, l4, l5⟩, c1⟩ := stP_spec b Y n p hb hY s h0 h1
  set t1 := ((stP b).run s).val with ht1
  obtain ⟨e2, c2, hAt, k2, a2, o2⟩ := glob_at b Y n p hY s t1 l1
  set t2 := t1.setReg (b + 4) (t1.reg (b + 12)) with ht2
  -- step 3: the length
  have ops8 : (ge cgE 8).ops ≤ 1000 := by decide
  have hw : b + 128 + scr (ge cgE 8) < 2 ^ Y := by
    unfold scr
    exact lt_of_le_of_lt (show b + 128 + (4 * (ge cgE 8).ops + 8) ≤ b + 4999 by omega) (hR 4999 le_rfl)
  obtain ⟨⟨f1, f2, f3, f4⟩, c3⟩ := evP_spec b 5 (b + 13) (b + 128) (b + 24) (ge cgE 8) (asGA n p) (ZT n p) Y rfl
    (by omega) (by omega) hZ (cgE_lt n p _ (ge_mem (by rw [cgE_length]; norm_num))) (hR 24 (by omega)) hw t2 hAt
  rw [cg_val n p 8 (by norm_num)] at f1
  set t3 := ((evP b 5 (b + 13) (b + 128) (b + 24) (ge cgE 8)).run t2).val with ht3
  -- step 4: the powers
  obtain ⟨w1, w2, w3, w4, c4⟩ := powW_spec A (b + 25) (b + 26) (b + 24) (Y + ZT n p) (ZT n p) L (by omega)
    (by omega) (by omega) (lt_of_lt_of_le hAY hYW) (lt_of_lt_of_le (hR 25 (by omega)) hYW)
    (lt_of_lt_of_le (hR 26 (by omega)) hYW)
    (lt_of_lt_of_le (hR 24 (by omega)) hYW) hLW hLZ (by omega) t3
    (fun i => by rw [f3, a2, l4, hA0 i]) (by rw [f1]; rfl)
  set t4 := ((powW A (b + 25) (b + 26) (b + 24)).run t3).val with ht4
  -- the final state
  let Qf : St → Prop := fun t => ((∀ i, t.arr A i = (WCA9.envCA n p (RS.rCh n p)).tz 0 i) ∧
      (∀ j < b, t.reg j = s.reg j) ∧ (∀ B < a, B ≠ A → t.arr B = s.arr B) ∧ t.out = s.out)
  have hfin : Qf t4 := by
    refine ⟨fun i => ?_, fun j hj => ?_, fun B _ hB => ?_, ?_⟩
    · rw [w1 i, tz0_eq]
    · rw [w3 j (by omega) (by omega), f2 j (by omega) (Or.inl (by omega)), k2 j (by omega), l1.1 j hj]
    · rw [w2 B hB, f3, a2, l4]
    · rw [w4, f4, o2, l5]
  have key := chain (Q := Qf) rfl c1 <| chain (Q := Qf) e2 c2 <| chain (Q := Qf) rfl c3 <|
    chain (Q := Qf) rfl c4 <| chain_nil (Q := Qf) hfin
  refine ⟨key.1, key.2.trans ?_⟩
  apply to_bd n p Zi (2 ^ 100)
  rw [← hYdef]
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := units n p Y
  have hc1 := cSt_le n p Y
  have hx := (cB_ge1 Y).1
  have hz := ZT_le' n p
  have hzW : ZT n p ≤ 2 ^ 21 * Wu n p Y := by
    have : n + p + 1 ≤ Wu n p Y := u3.trans u2
    omega
  have e3 := ev_le n p Y (ge cgE 8).ops
  have m3 : 8 * ((ge cgE 8).ops + 1) * 2 ^ 71 * Vu n p Y ≤ 8 * 1001 * 2 ^ 71 * Vu n p Y :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  -- the loop of powers: L ≤ 2^21 Q, each round at most 2^52 Wu
  have hcB1 : cB (Y + ZT n p) ≤ 2 * cB Y + 2 * cB (ZT n p) := _root_.LinearQuerySynthesis.IBC.W1gb.cB_add Y (ZT n p)
  have hcz := cBZ0 n p
  have hround : cB (Y + ZT n p) + (12 * (Y + ZT n p + ZT n p + 1) + 2 * cB (ZT n p)) ≤ 2 ^ 52 * Wu n p Y := by
    omega
  have hloop : L * (cB (Y + ZT n p) + (12 * (Y + ZT n p + ZT n p + 1) + 2 * cB (ZT n p))) ≤
      2 ^ 21 * 2 ^ 52 * Vu n p Y := prod_le n p Y (by omega) hround
  omega

end W12n

end IBC

end LinearQuerySynthesis

