import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.Setup

set_option autoImplicit false

/-!
# A table of level numbers on the machine

For an expression `e` over the 13 level atoms and an integer offset `c` (`|c| ≤ 1`), the table
`lvF e c n p i = e(asLA n p i) - c` for `i < J n` (zero beyond) is written by the setup `stP` and the level loop
with the body `tabBody` (the evaluator on `e`, the offset, the write into cell `i`).

* **`tabBody_ok`**: the body meets `LvBody` (the table filled below the level, every other array and the tape
 kept), time `cTab n p Y e`;
* **`lvTab_run`**: the writer `lvTabP b A e c = stP b; lvLoop b (tabBody b A e c)` writes `lvF e c n p` into
 array `A` (zero on entry), keeps the registers below `b`, every other array and the tape, within
 `cSt n p Y + cLoop n p Y (cTab n p Y e)` at `Y = Zi + 20`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12n

open Exec Gen Refined W1jB W1ga W12m

/-- The body of a level table. -/
def tabBody (B A : ℕ) (e : AE) (c : ℤ) : Prog := Prog.seqs [
  evP B 13 (B + 13) (B + 128) (B + 23) e,
  .ins (.op .sub (.reg (B + 23)) (.reg (B + 23)) (.imm c)),
  .ins (.mov (.idx A (B + 4)) (.reg (B + 23)))]

/-- The time of the body. -/
def cTab (n p Y : ℕ) (e : AE) : ℕ :=
  8 * (e.ops + 1) * AE.opC (ZT n p) * cB Y + sc Y (ZT n p + 1) + 5 * (Y + n + 10 + (ZT n p + 1) + 1)

/-- **The content of a level table.** -/
def lvF (e : AE) (c : ℤ) (n p i : ℕ) : ℤ := if i < Prm.J n then ((e.eval (asLA n p i) : ℕ) : ℤ) - c else 0

/-- The writer of a level table. -/
def lvTabP (b A : ℕ) (e : AE) (c : ℤ) : Prog := .seq (stP b) (lvLoop b (tabBody b A e c))

theorem asLA_split (n p k : ℕ) :
    asP n p k ++ [WireC.iB n p (RS.rCh n p) k, WireCA.oc n p (RS.rCh n p) k, WireC.iB n p (RS.rCh n p) (Prm.J n)] =
      asLA n p k := rfl

theorem natAbs_sub_lt {v : ℕ} {c : ℤ} {Z : ℕ} (hv : v < 2 ^ Z) (hc : c.natAbs ≤ 1) :
    ((v : ℤ) - c).natAbs < 2 ^ (Z + 1) := by
  rw [pow_succ]; omega

/-- **The body of a level table.** -/
theorem tabBody_ok (B Y n p A : ℕ) (e : AE) (c : ℤ) (hc : c.natAbs ≤ 1) (hY : B + 5000 < 2 ^ Y)
    (hA : A < 2 ^ Y) (hops : e.ops ≤ 1100) (he : ∀ i < Prm.J n, e.Lt (asLA n p i) (ZT n p)) (s0 : St) :
    LvBody B n p (WireC.iB n p (RS.rCh n p) 0) (WireCA.oc n p (RS.rCh n p) 0)
      (WireC.iB n p (RS.rCh n p) (Prm.J n)) s0
      (fun k arr out => (∀ x, arr A x = if x < k then ((e.eval (asLA n p x) : ℕ) : ℤ) - c else 0) ∧
        (∀ A', A' ≠ A → arr A' = s0.arr A') ∧ out = s0.out)
      (tabBody B A e c) (cTab n p Y e) := by
  intro k hk t hAt h4 hlo ⟨u1, u2, u3⟩
  rw [← iB_acc, ← oc_acc, asLA_split] at hAt
  have hJ := Prm.J_le n
  have hR : ∀ m, m ≤ 4999 → B + m < 2 ^ Y := fun m hm => by omega
  have hZ := two_le_ZT n p
  have hZn : 180 * n + 2 ≤ ZT n p := by unfold ZT; simp only [pow_one]; omega
  -- step 1: the value
  have hw : B + 128 + scr e < 2 ^ Y := by
    unfold scr
    exact lt_of_le_of_lt (show B + 128 + (4 * e.ops + 8) ≤ B + 4999 by omega) (hR 4999 le_rfl)
  obtain ⟨⟨f1, f2, f3, f4⟩, c1⟩ := evP_spec B 13 (B + 13) (B + 128) (B + 23) e (asLA n p k) (ZT n p) Y rfl
    (by omega) (by omega) hZ (he k hk) (hR 23 (by omega)) hw t hAt
  set t1 := ((evP B 13 (B + 13) (B + 128) (B + 23) e).run t).val with ht1
  have hv : e.eval (asLA n p k) < 2 ^ ZT n p := AE.lt_of_Lt hZ _ (he k hk)
  -- step 2: the offset
  obtain ⟨e2, c2⟩ := opR_spec .sub (B + 23) (.reg (B + 23)) (.imm c) t1 (Y := Y) (D := ZT n p + 1)
    (hR 23 (by omega)) ⟨hR 23 (by omega), by rw [f1]; exact natAbs_cast_lt (lt_of_lt_of_le hv
      (Nat.pow_le_pow_right (by norm_num) (by omega)))⟩
    (show c.natAbs < 2 ^ (ZT n p + 1) from lt_of_le_of_lt hc (by
      have := Nat.one_lt_two_pow_iff.2 (show ZT n p + 1 ≠ 0 by omega); omega))
    (by show (t1.reg (B + 23) - c).natAbs < _; rw [f1]; exact natAbs_sub_lt hv hc)
  set t2 := t1.setReg (B + 23) (Op.app .sub (Arg.val t1 (.reg (B + 23))) (Arg.val t1 (.imm c))) with ht2
  have v2 : t2.reg (B + 23) = ((e.eval (asLA n p k) : ℕ) : ℤ) - c := by
    rw [ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; show t1.reg (B + 23) - c = _; rw [f1]
  -- step 3: the write
  have hW : 2 ^ Y ≤ 2 ^ (Y + n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hkW : k < 2 ^ (Y + n + 10) := lt_of_lt_of_le (show k < 2 ^ (n + 10) by
    have := (two_pow_big n).1; omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have t2_4 : t2.reg (B + 4) = (k : ℤ) := by
    rw [ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), f2 _ (by omega) (Or.inl (by omega)), h4]
  obtain ⟨e3, c3⟩ := wrA_spec A (B + 4) (B + 23) (Y + n + 10) (ZT n p + 1) (by omega) (by omega) (by omega) t2 k
    t2_4 hkW (by rw [v2]; exact natAbs_sub_lt hv hc)
  set t3 := t2.setArr A k (t2.reg (B + 23)) with ht3
  -- the final state
  let Qf : St → Prop := fun t' =>
    ((∀ x, t'.arr A x = if x < k + 1 then ((e.eval (asLA n p x) : ℕ) : ℤ) - c else 0) ∧
      (∀ A', A' ≠ A → t'.arr A' = s0.arr A') ∧ t'.out = s0.out) ∧ (∀ j < B + 23, t'.reg j = t.reg j)
  have hfin : Qf t3 := by
    have ea : t2.arr = t.arr := by rw [ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, f3]
    refine ⟨⟨fun x => ?_, fun A' hA' => ?_, ?_⟩, fun j hj => ?_⟩
    · rw [ht3, setArr_arr_self, v2, ea, u1 x]
      by_cases hxk : x = k
      · subst hxk; simp
      · rw [itF hxk]
        by_cases hx : x < k
        · rw [itT hx, itT (by omega)]
        · rw [itF hx, itF (by omega)]
    · rw [ht3, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hA', ea, u2 A' hA']
    · rw [ht3, _root_.LinearQuerySynthesis.IBC.B1a.out_setArr, ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, f4, u3]
    · rw [ht3, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), f2 j (by omega) (Or.inl (by omega))]
  have key := chain (Q := Qf) rfl c1 <| chain (Q := Qf) e2 c2 <| chain (Q := Qf) e3 c3 <| chain_nil (Q := Qf) hfin
  refine ⟨key.1.1, key.1.2, key.2.trans ?_⟩
  unfold cTab
  simp only [sc]
  omega

/-- **The writer of a level table on the machine.** -/
theorem lvTab_run (A b a Zi n p : ℕ) (e : AE) (c : ℤ) (hc : c.natAbs ≤ 1) (hops : e.ops ≤ 1100)
    (he : ∀ i < Prm.J n, e.Lt (asLA n p i) (ZT n p)) (hb : 8 ≤ b) (hA : A < a) (hZi : b + a < 2 ^ Zi)
    (s : St) (h0 : s.reg 0 = n) (h1 : s.reg 1 = p) (hA0 : ∀ i, s.arr A i = 0) :
    ((∀ i, ((lvTabP b A e c).run s).val.arr A i = lvF e c n p i) ∧
      (∀ j < b, ((lvTabP b A e c).run s).val.reg j = s.reg j) ∧
      (∀ B < a, B ≠ A → ((lvTabP b A e c).run s).val.arr B = s.arr B) ∧
      ((lvTabP b A e c).run s).val.out = s.out) ∧
    ((lvTabP b A e c).run s).cost ≤ cSt n p (Zi + 20) + cLoop n p (Zi + 20) (cTab n p (Zi + 20) e) := by
  have hpow : 2 ^ (Zi + 20) = 2 ^ Zi * 1048576 := by rw [pow_add]; norm_num
  have h1Z : 1 ≤ 2 ^ Zi := Nat.one_le_two_pow
  have hY : b + 5000 < 2 ^ (Zi + 20) := by omega
  have hAY : A < 2 ^ (Zi + 20) := by omega
  obtain ⟨⟨l1, l2, l3, l4, l5⟩, c1⟩ := stP_spec b (Zi + 20) n p hb hY s h0 h1
  set t1 := ((stP b).run s).val with ht1
  obtain ⟨⟨m1, m2, m3⟩, c2⟩ := lvLoop_spec b (Zi + 20) n p _ _ _ _ s _ (tabBody b A e c) _ hY (by omega) h0
    (fun k hk => by rw [← iB_acc]; exact iB_lt n p k hk) (fun k hk => by rw [← oc_acc]; exact ocA_lt n p k hk)
    (tabBody_ok b (Zi + 20) n p A e c hc hY hAY hops he s) t1 l1 l2 l3
    ⟨fun x => by rw [l4, hA0 x, itF (Nat.not_lt_zero x)], fun A' _ => by rw [l4], l5⟩
  have hrun : ((lvTabP b A e c).run s).val = ((lvLoop b (tabBody b A e c)).run t1).val := rfl
  have hcost : ((lvTabP b A e c).run s).cost = ((stP b).run s).cost + ((lvLoop b (tabBody b A e c)).run t1).cost :=
    rfl
  obtain ⟨u1, u2, u3⟩ := m3
  refine ⟨⟨fun i => ?_, fun j hj => ?_, fun B hB hBA => ?_, ?_⟩, ?_⟩
  · rw [hrun, u1 i]; rfl
  · rw [hrun, m1.1 j hj]
  · rw [hrun, u2 B hBA]
  · rw [hrun, u3]
  · rw [hcost]; omega

end W12n

end IBC

end LinearQuerySynthesis

