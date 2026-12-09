import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.AEMD
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.AEvalStmt

set_option autoImplicit false

/-! Supporting definitions and lemmas (`oc`, `nd`, `acc2`, `cB_ge`, `small_le_oc`, `nd_eq`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ga

open Exec Gen Gen.AE

/-! ### Charges with two widths -/

/-- One operation: three accesses (indices below `2^Zi`, values below `2^Z`) and the arithmetic charge. -/
def oc (Z Zi : ℕ) : ℕ := 3 * (Zi + Z + 1) + cB Z

/-- The charge of one node of an expression. -/
def nd (Z Zi : ℕ) : ℕ := (4 * Z + 12) * oc Z Zi

theorem acc2 {r Zi Z : ℕ} {x : ℤ} (hr : r < 2 ^ Zi) (hx : x.natAbs < 2 ^ Z) : acc r x ≤ Zi + Z + 1 :=
  acc_le hr hx

theorem cB_ge (Z : ℕ) : 4 ≤ cB Z := by
  unfold cB; have : 1 ≤ (2 * Z + 1) ^ 2 := Nat.one_le_pow _ _ (by omega); omega

theorem small_le_oc (Z Zi : ℕ) : 2 * (Zi + Z + 1) + 4 ≤ oc Z Zi := by
  have := cB_ge Z; unfold oc; omega

theorem nd_eq (Z Zi : ℕ) : nd Z Zi = 4 * (Z * oc Z Zi) + 12 * oc Z Zi := by unfold nd; ring

theorem oc_le_nd (Z Zi : ℕ) : 12 * oc Z Zi ≤ nd Z Zi := by rw [nd_eq]; omega

theorem opRR_cost2 {o : Op} {d x y Z Zi : ℕ} {s : St} (hd : d < 2 ^ Zi) (hx : x < 2 ^ Zi) (hy : y < 2 ^ Zi)
    (hvx : (s.reg x).natAbs < 2 ^ Z) (hvy : (s.reg y).natAbs < 2 ^ Z)
    (hvz : (o.app (s.reg x) (s.reg y)).natAbs < 2 ^ Z) :
    ((Prog.ins (.op o (.reg d) (.reg x) (.reg y))).run s).cost ≤ oc Z Zi := by
  rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_opRR]; dsimp only
  have := acc2 hx hvx; have := acc2 hy hvy; have := acc2 hd hvz; have := cI_le_cB hvx hvy
  unfold oc; omega

theorem opRI_cost2 {o : Op} {d x Z Zi : ℕ} {k : ℤ} {s : St} (hd : d < 2 ^ Zi) (hx : x < 2 ^ Zi)
    (hvx : (s.reg x).natAbs < 2 ^ Z) (hk : k.natAbs < 2 ^ Z)
    (hvz : (o.app (s.reg x) k).natAbs < 2 ^ Z) :
    ((Prog.ins (.op o (.reg d) (.reg x) (.imm k))).run s).cost ≤ oc Z Zi := by
  rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_opRI]; dsimp only
  have := acc2 hx hvx; have := acc2 hd hvz; have := cI_le_cB hvx hk
  have := Nat.size_le.2 hk
  unfold oc; omega

/-! ### The loop of products -/

theorem mul_iter2 (d b Z Zi : ℕ) (hbd : b ≠ d) (hd : d < 2 ^ Zi) (hb : b < 2 ^ Zi) (y : ℕ) (hy : y < 2 ^ Z)
    (κ : ℕ) :
    ∀ (m : ℕ) (s : St) (x : ℕ), s.reg d = x → s.reg b = y → (∀ j ≤ m, x * y ^ j < 2 ^ Z) →
      (iter (Prog.ins (.op .mul (.reg d) (.reg d) (.reg b))).run κ m s).val.reg d = ((x * y ^ m : ℕ) : ℤ) ∧
      (∀ r, r ≠ d → (iter (Prog.ins (.op .mul (.reg d) (.reg d) (.reg b))).run κ m s).val.reg r = s.reg r) ∧
      (iter (Prog.ins (.op .mul (.reg d) (.reg d) (.reg b))).run κ m s).cost ≤ m * (κ + oc Z Zi)
  | 0, s, x, hx, _, _ => ⟨by simp [iter, hx], fun _ _ => rfl, by simp [iter]⟩
  | m + 1, s, x, hx, hyb, hB => by
    have e1 : ((Prog.ins (.op .mul (.reg d) (.reg d) (.reg b))).run s).val = s.setReg d ((x * y : ℕ) : ℤ) := by
      rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_opRR, hx, hyb]; push_cast; rfl
    have c1 : ((Prog.ins (.op .mul (.reg d) (.reg d) (.reg b))).run s).cost ≤ oc Z Zi := by
      refine opRR_cost2 hd hd hb (by rw [hx]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt (by simpa using hB 0 (by omega)))
        (by rw [hyb]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hy) ?_
      rw [hx, hyb]
      have := hB 1 (by omega)
      show ((x : ℤ) * y).natAbs < _
      rw [← Nat.cast_mul, Int.natAbs_natCast]; simpa using this
    obtain ⟨i1, i2, i3⟩ := mul_iter2 d b Z Zi hbd hd hb y hy κ m
      ((Prog.ins (.op .mul (.reg d) (.reg d) (.reg b))).run s).val (x * y) (by rw [e1]; simp)
      (by rw [e1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hbd]; exact hyb)
      (fun j hj => by
        have := hB (j + 1) (by omega); rw [pow_succ] at this; rw [Nat.mul_assoc, Nat.mul_comm y]; exact this)
    refine ⟨?_, fun r hr => ?_, ?_⟩
    · rw [iter_succ_val, i1, Nat.mul_assoc, ← pow_succ']
    · rw [iter_succ_val, i2 r hr, e1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hr]
    · rw [iter_succ_cost, Nat.succ_mul]; omega

theorem powLoop_spec2 {d b c Z Zi : ℕ} (hZ : 2 ≤ Z) (hbd : b ≠ d) (hcd : c ≠ d) (hd : d < 2 ^ Zi)
    (hb : b < 2 ^ Zi) (hc : c < 2 ^ Zi) {s : St} {y m : ℕ} (hy : s.reg b = y) (hm : s.reg c = m)
    (hyZ : y < 2 ^ Z) (hmZ : m < Z) (hpow : y ^ m < 2 ^ Z) :
    ((powLoop d b c).run s).val.reg d = ((y ^ m : ℕ) : ℤ) ∧
      (∀ r, r ≠ d → ((powLoop d b c).run s).val.reg r = s.reg r) ∧
      ((powLoop d b c).run s).cost ≤ nd Z Zi := by
  set s1 := s.setReg d 1 with hs1
  have hB : ∀ j ≤ m, 1 * y ^ j < 2 ^ Z := by
    intro j hj
    rw [one_mul]
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · subst h0; rcases j with _ | j
      · rw [pow_zero]; exact Nat.one_lt_two_pow (by omega)
      · rw [zero_pow (by omega)]; positivity
    · exact lt_of_le_of_lt (Nat.pow_le_pow_right h0 hj) hpow
  have hmv : (Arg.reg c).val s1 = (m : ℤ) := by show s1.reg c = _; rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hcd, hm]
  obtain ⟨i1, i2, i3⟩ := mul_iter2 d b Z Zi hbd hd hb y hyZ (cN m 1) m s1 1 (by rw [hs1]; simp)
    (by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hbd, hy]) hB
  have hrun : (powLoop d b c).run s = ⟨(iter (Prog.ins (.op .mul (.reg d) (.reg d) (.reg b))).run (cN m 1) m s1).val,
      ((1 : ℤ).natAbs.size + 1 + acc d 1) + ((Arg.reg c).cost s1 + 1 +
        (iter (Prog.ins (.op .mul (.reg d) (.reg d) (.reg b))).run (cN m 1) m s1).cost)⟩ := by
    show Prog.run (.seq _ _) s = _
    simp only [Prog.run, Ins.run, Arg.val, Arg.cost, Dst.put, Dst.cost]
    rw [show s.setReg d (1 : ℤ) = s1 from rfl]
    rw [show (s1.reg c) = (m : ℤ) from hmv, Int.toNat_natCast]
  rw [hrun]
  refine ⟨by simpa using i1, fun r hr => by simp only; rw [i2 r hr, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hr], ?_⟩
  simp only
  have hmZ' : m < 2 ^ Z := lt_of_lt_of_le hmZ (_root_.LinearQuerySynthesis.IBC.AEMz.lt_two_pow_self' Z).le
  have h1Z : (1 : ℤ).natAbs < 2 ^ Z := by simpa using Nat.one_lt_two_pow (by omega : Z ≠ 0)
  have a1 : acc d 1 ≤ Zi + Z + 1 := acc2 hd h1Z
  have a2 : (Arg.reg c).cost s1 ≤ Zi + Z + 1 := by
    show acc c (s1.reg c) ≤ _
    rw [show s1.reg c = (m : ℤ) from hmv]; exact acc2 hc (_root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hmZ')
  have a3 : cN m 1 ≤ cB Z := cN_le_cB hmZ' (Nat.one_lt_two_pow (by omega))
  have a4 := small_le_oc Z Zi
  have a6 : cN m 1 + oc Z Zi ≤ 2 * oc Z Zi := by unfold oc at a4 ⊢; omega
  have a5 : m * (cN m 1 + oc Z Zi) ≤ Z * (2 * oc Z Zi) := Nat.mul_le_mul (by omega) a6
  have e1 : Z * (2 * oc Z Zi) = 2 * (Z * oc Z Zi) := by ring
  have e2 := nd_eq Z Zi
  have h1s : (1 : ℤ).natAbs.size = 1 := by decide
  rw [h1s]
  omega

/-! ### The bit length -/

theorem sz_iter2 (x d Z Zi : ℕ) (hZ : 2 ≤ Z) (hxd : x ≠ d) (hx : x < 2 ^ Zi) (hd : d < 2 ^ Zi) (κ : ℕ) :
    ∀ (m : ℕ) (s : St) (w c : ℕ), s.reg x = w → s.reg d = c → w < 2 ^ Z → c + w.size ≤ Z →
      (iter (szBody x d).run κ m s).val.reg d = ((c + min m w.size : ℕ) : ℤ) ∧
      (∀ r, r ≠ x → r ≠ d → (iter (szBody x d).run κ m s).val.reg r = s.reg r) ∧
      (iter (szBody x d).run κ m s).cost ≤ m * (κ + 3 * oc Z Zi)
  | 0, s, w, c, _, hc, _, _ => ⟨by simp [iter, hc], fun _ _ _ => rfl, by simp [iter]⟩
  | m + 1, s, w, c, hw, hc, hwZ, hcZ => by
    have h2 : (2 : ℤ).natAbs < 2 ^ Z := lt_of_lt_of_le (by decide) (_root_.LinearQuerySynthesis.IBC.AEMz.two_le_pow hZ)
    have h1 : (1 : ℤ).natAbs < 2 ^ Z := lt_of_lt_of_le (by decide) (_root_.LinearQuerySynthesis.IBC.AEMz.two_le_pow hZ)
    have hsm := small_le_oc Z Zi
    by_cases hw0 : w = 0
    · subst hw0
      have e0 : (szBody x d).run s = ⟨s, acc x 0 + 1⟩ := by
        have hv : ¬ (Arg.reg x).val s ≠ 0 := by simp [Arg.val, hw]
        rw [szBody, run_ite_neg _ _ _ _ hv]; simp [Arg.cost, hw]
      obtain ⟨i1, i2, i3⟩ := sz_iter2 x d Z Zi hZ hxd hx hd κ m s 0 c hw hc hwZ hcZ
      refine ⟨?_, fun r hr1 hr2 => ?_, ?_⟩
      · rw [iter_succ_val, e0]; simpa using i1
      · rw [iter_succ_val, e0]; exact i2 r hr1 hr2
      · rw [iter_succ_cost, e0]
        have : acc x 0 ≤ Zi + Z + 1 := acc2 hx (by simp)
        simp only at i3 ⊢
        rw [Nat.succ_mul]; omega
    · have hsz : w.size = (w / 2).size + 1 := Gen.size_eq_div_two hw0
      set s1 := s.setReg x ((w / 2 : ℕ) : ℤ) with hs1
      set s2 := s1.setReg d ((c + 1 : ℕ) : ℤ) with hs2
      have hv : (Arg.reg x).val s ≠ 0 := by simp [Arg.val, hw]; omega
      have e1 : ((Prog.ins (.op .div (.reg x) (.reg x) (.imm 2))).run s).val = s1 := by
        rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_opRI, hw]; simp only [Op.app]; rw [hs1]; push_cast; rfl
      have c1 : ((Prog.ins (.op .div (.reg x) (.reg x) (.imm 2))).run s).cost ≤ oc Z Zi := by
        refine opRI_cost2 hx hx (by rw [hw]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hwZ) h2 ?_
        rw [hw]; show ((w : ℤ) / 2).natAbs < _
        rw [show ((w : ℤ) / 2) = ((w / 2 : ℕ) : ℤ) by push_cast; rfl]
        exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hwZ)
      have hcd : s1.reg d = c := by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (Ne.symm hxd), hc]
      have e2 : ((Prog.ins (.op .add (.reg d) (.reg d) (.imm 1))).run s1).val = s2 := by
        rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_opRI, hcd]; simp only [Op.app]; rw [hs2]; push_cast; rfl
      have hcZ' : c + 1 < 2 ^ Z := lt_of_le_of_lt (by omega) (_root_.LinearQuerySynthesis.IBC.AEMz.lt_two_pow_self' Z)
      have c2 : ((Prog.ins (.op .add (.reg d) (.reg d) (.imm 1))).run s1).cost ≤ oc Z Zi := by
        refine opRI_cost2 hd hd (by rw [hcd]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt (by omega)) h1 ?_
        rw [hcd]; show ((c : ℤ) + 1).natAbs < _
        rw [show ((c : ℤ) + 1) = ((c + 1 : ℕ) : ℤ) by push_cast; rfl]
        exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hcZ'
      have eB : (szBody x d).run s = ⟨s2, acc x (s.reg x) + 1 +
          (((Prog.ins (.op .div (.reg x) (.reg x) (.imm 2))).run s).cost +
            ((Prog.ins (.op .add (.reg d) (.reg d) (.imm 1))).run s1).cost)⟩ := by
        rw [szBody, run_ite_pos _ _ _ _ hv]
        simp only [Arg.cost, run_seq_val, run_seq_cost, e1, e2]
      have hw2 : s2.reg x = ((w / 2 : ℕ) : ℤ) := by rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hxd, hs1]; simp
      have hc2 : s2.reg d = ((c + 1 : ℕ) : ℤ) := by rw [hs2]; simp
      obtain ⟨i1, i2, i3⟩ := sz_iter2 x d Z Zi hZ hxd hx hd κ m s2 (w / 2) (c + 1) hw2 hc2
        (lt_of_le_of_lt (Nat.div_le_self _ _) hwZ) (by omega)
      refine ⟨?_, fun r hr1 hr2 => ?_, ?_⟩
      · rw [iter_succ_val, eB]; simp only; rw [i1]; congr 1; rw [hsz]; omega
      · rw [iter_succ_val, eB]; simp only; rw [i2 r hr1 hr2, hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hr2, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hr1]
      · rw [iter_succ_cost, eB]; simp only
        have a0 : acc x (s.reg x) ≤ Zi + Z + 1 := acc2 hx (by rw [hw]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hwZ)
        rw [Nat.succ_mul]; omega

theorem sizeLoop_spec2 {zr x d Z Zi : ℕ} (hZ : 2 ≤ Z) (hxd : x ≠ d) (hzd : zr ≠ d) (hx : x < 2 ^ Zi)
    (hd : d < 2 ^ Zi) (hzr : zr < 2 ^ Zi) {s : St} {w : ℕ} (hw : s.reg x = w) (hz : s.reg zr = Z)
    (hwZ : w < 2 ^ Z) :
    ((sizeLoop zr x d).run s).val.reg d = (w.size : ℤ) ∧
      (∀ r, r ≠ x → r ≠ d → ((sizeLoop zr x d).run s).val.reg r = s.reg r) ∧
      ((sizeLoop zr x d).run s).cost ≤ nd Z Zi := by
  set s1 := s.setReg d 0 with hs1
  have hzv : (Arg.reg zr).val s1 = (Z : ℤ) := by show s1.reg zr = _; rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hzd, hz]
  have hsz := Nat.size_le.2 hwZ
  obtain ⟨i1, i2, i3⟩ := sz_iter2 x d Z Zi hZ hxd hx hd (cN Z 1) Z s1 w 0 (by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hxd, hw])
    (by rw [hs1]; simp) hwZ (by omega)
  have hrun : (sizeLoop zr x d).run s = ⟨(iter (szBody x d).run (cN Z 1) Z s1).val,
      ((0 : ℤ).natAbs.size + 1 + acc d 0) + ((Arg.reg zr).cost s1 + 1 +
        (iter (szBody x d).run (cN Z 1) Z s1).cost)⟩ := by
    show Prog.run (.seq _ _) s = _
    simp only [Prog.run, Ins.run, Arg.val, Arg.cost, Dst.put, Dst.cost]
    rw [show s.setReg d (0 : ℤ) = s1 from rfl]
    rw [show (s1.reg zr) = (Z : ℤ) from hzv, Int.toNat_natCast]
  rw [hrun]
  refine ⟨by simp only; rw [i1]; congr 1; omega, fun r hr1 hr2 => by simp only; rw [i2 r hr1 hr2, hs1,
    _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hr2], ?_⟩
  simp only
  have a1 : acc d 0 ≤ Zi + Z + 1 := acc2 hd (by simp)
  have a2 : (Arg.reg zr).cost s1 ≤ Zi + Z + 1 := by
    show acc zr (s1.reg zr) ≤ _
    rw [show s1.reg zr = (Z : ℤ) from hzv]; exact acc2 hzr (_root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt (_root_.LinearQuerySynthesis.IBC.AEMz.lt_two_pow_self' Z))
  have a3 : cN Z 1 ≤ cB Z := cN_le_cB (_root_.LinearQuerySynthesis.IBC.AEMz.lt_two_pow_self' Z) (Nat.one_lt_two_pow (by omega))
  have a4 := small_le_oc Z Zi
  have a6 : cN Z 1 + 3 * oc Z Zi ≤ 4 * oc Z Zi := by unfold oc at a4 ⊢; omega
  have a5 : Z * (cN Z 1 + 3 * oc Z Zi) ≤ Z * (4 * oc Z Zi) := Nat.mul_le_mul le_rfl a6
  have e1 : Z * (4 * oc Z Zi) = 4 * (Z * oc Z Zi) := by ring
  have e2 := nd_eq Z Zi
  have h0s : (0 : ℤ).natAbs.size = 0 := by decide
  rw [h0s]
  omega

/-! ### Two operands and one operation -/

theorem bin_spec2 (o : Op) {A B : Prog} {d Z Zi va vb vz TA TB : ℕ} {s : St}
    (hA : Spec A d va TA s) (hB : ∀ t : St, (∀ r < d, t.reg r = s.reg r) → Spec B (d + 1) vb TB t)
    (hz : o.app (va : ℤ) (vb : ℤ) = (vz : ℤ)) (hd : d + 1 < 2 ^ Zi) (hva : va < 2 ^ Z) (hvb : vb < 2 ^ Z)
    (hvz : vz < 2 ^ Z) :
    Spec (.seq A (.seq B (.ins (.op o (.reg d) (.reg d) (.reg (d + 1)))))) d vz (TA + TB + oc Z Zi) s := by
  obtain ⟨a1, a2, a3⟩ := hA
  obtain ⟨b1, b2, b3⟩ := hB _ a2
  have bd : (B.run (A.run s).val).val.reg d = va := by rw [b2 d (by omega), a1]
  refine ⟨?_, fun r hr => ?_, ?_⟩
  · simp only [run_seq_val, _root_.LinearQuerySynthesis.IBC.AEMz.run_opRR, bd, b1, hz, setReg_same]
  · simp only [run_seq_val, _root_.LinearQuerySynthesis.IBC.AEMz.run_opRR]
    rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), b2 r (by omega), a2 r hr]
  · simp only [run_seq_cost]
    have := opRR_cost2 (o := o) (s := (B.run (A.run s).val).val) (Z := Z) (by omega : d < 2 ^ Zi)
      (by omega : d < 2 ^ Zi) hd
      (by rw [bd]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hva) (by rw [b1]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hvb) (by rw [bd, b1, hz]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hvz)
    omega

/-! ### The node budgets -/

theorem key1 (a N : ℕ) : (4 * (a + 1) + 1) * N = (4 * a + 1) * N + 4 * N := by ring

theorem key2 (a b N : ℕ) : (4 * (a + b + 1) + 1) * N = (4 * a + 1) * N + (4 * b + 1) * N + 3 * N := by ring

theorem key4a (x y a b N : ℕ) : (4 * (x + y + a + b + 1) + 1) * N =
    (4 * x + 1) * N + (4 * y + 1) * N + (4 * a + 1) * N + 4 * (b * N) + 2 * N := by ring

theorem key4b (x y a b N : ℕ) : (4 * (x + y + a + b + 1) + 1) * N =
    (4 * x + 1) * N + (4 * y + 1) * N + (4 * b + 1) * N + 4 * (a * N) + 2 * N := by ring

/-! ### The program of an expression, two widths -/

set_option maxHeartbeats 1600000 in
/-- **The program of an expression computes its value** (registers below `2^Zi`, values below `2^Z`),
keeps the registers below `d`, and costs at most `(4 ops + 1) · nd Z Zi`. -/
theorem code_spec2 (as : List ℕ) (ra zr Z Zi : ℕ) (hZ : 2 ≤ Z) :
    ∀ (e : AE) (d : ℕ) (s : St), ra + as.length ≤ d → zr < d → d + 4 * e.ops + 4 < 2 ^ Zi →
      Good as ra zr Z s → e.Lt as Z →
      Spec (code ra as.length zr e d) d (e.eval as) ((4 * e.ops + 1) * nd Z Zi) s
  | .lit k, d, s, _, _, hdZ, _, hL => by
    have hk : k < 2 ^ Z := hL
    refine ⟨by simp [code, _root_.LinearQuerySynthesis.IBC.AEMz.run_movI, eval], fun r hr => by simp only [code, _root_.LinearQuerySynthesis.IBC.AEMz.run_movI]; rw [setReg_ne _ _ (by omega)],
      ?_⟩
    simp only [code, _root_.LinearQuerySynthesis.IBC.AEMz.run_movI, ops]
    have := acc2 (x := (k : ℤ)) (by omega : d < 2 ^ Zi) (_root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hk)
    have := Nat.size_le.2 (show (k : ℤ).natAbs < 2 ^ Z from _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hk)
    have := small_le_oc Z Zi; have := oc_le_nd Z Zi
    omega
  | .atom i, d, s, hra, _, hdZ, hG, hL => by
    have hv : as.getD i 0 < 2 ^ Z := hL
    by_cases hi : i < as.length
    · have e1 : code ra as.length zr (.atom i) d = .ins (.mov (.reg d) (.reg (ra + i))) := by simp [code, hi]
      rw [e1]
      refine ⟨?_, fun r hr => ?_, ?_⟩
      · rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_movR]; simp [hG.1 i hi, eval]
      · rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_movR]; dsimp only; rw [setReg_ne _ _ (by omega)]
      · rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_movR]; simp only [ops]
        rw [hG.1 i hi]
        have := acc2 (x := ((as.getD i 0 : ℕ) : ℤ)) (by omega : d < 2 ^ Zi) (_root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hv)
        have := acc2 (x := ((as.getD i 0 : ℕ) : ℤ)) (by omega : ra + i < 2 ^ Zi) (_root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hv)
        have := small_le_oc Z Zi; have := oc_le_nd Z Zi
        omega
    · have e1 : code ra as.length zr (.atom i) d = .ins (.mov (.reg d) (.imm 0)) := by simp [code, hi]
      have e2 : as.getD i 0 = 0 := List.getD_eq_default _ _ (by omega)
      rw [e1]
      refine ⟨?_, fun r hr => ?_, ?_⟩
      · rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_movI]; show (s.setReg d (0 : ℤ)).reg d = ((as.getD i 0 : ℕ) : ℤ); rw [e2, setReg_same]; rfl
      · rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_movI]; dsimp only; rw [setReg_ne _ _ (by omega)]
      · rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_movI]; simp only [ops]
        have := acc2 (x := (0 : ℤ)) (Z := Z) (by omega : d < 2 ^ Zi) (by simp)
        have h0 : (0 : ℤ).natAbs.size = 0 := by decide
        rw [h0]
        have := small_le_oc Z Zi; have := oc_le_nd Z Zi
        omega
  | .add a b, d, s, hra, hzr, hdZ, hG, hL => by
    have ia := code_spec2 as ra zr Z Zi hZ a d s hra hzr (by simp only [ops] at hdZ; omega) hG hL.1
    have ib : ∀ t : St, (∀ r < d, t.reg r = s.reg r) → Spec (code ra as.length zr b (d + 1)) (d + 1)
        (b.eval as) ((4 * b.ops + 1) * nd Z Zi) t := fun t ht =>
      code_spec2 as ra zr Z Zi hZ b (d + 1) t (by omega) (by omega) (by simp only [ops] at hdZ; omega)
        (hG.of_agree hra hzr ht) hL.2.1
    have := bin_spec2 (Zi := Zi) .add ia ib (vz := a.eval as + b.eval as) (by simp [Op.app])
      (by simp only [ops] at hdZ; omega) (lt_of_Lt hZ a hL.1) (lt_of_Lt hZ b hL.2.1) hL.2.2
    refine this.mono ?_
    simp only [ops]; have := oc_le_nd Z Zi; have := key2 a.ops b.ops (nd Z Zi)
    omega
  | .sub a b, d, s, hra, hzr, hdZ, hG, hL => by
    have ia := code_spec2 as ra zr Z Zi hZ a d s hra hzr (by simp only [ops] at hdZ; omega) hG hL.1
    have ib : ∀ t : St, (∀ r < d, t.reg r = s.reg r) → Spec (code ra as.length zr b (d + 1)) (d + 1)
        (b.eval as) ((4 * b.ops + 1) * nd Z Zi) t := fun t ht =>
      code_spec2 as ra zr Z Zi hZ b (d + 1) t (by omega) (by omega) (by simp only [ops] at hdZ; omega)
        (hG.of_agree hra hzr ht) hL.2
    have := bin_spec2 (Zi := Zi) .monus ia ib (vz := a.eval as - b.eval as) (by simp [Op.app]; omega)
      (by simp only [ops] at hdZ; omega) (lt_of_Lt hZ a hL.1) (lt_of_Lt hZ b hL.2)
      (lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_Lt hZ a hL.1))
    refine this.mono ?_
    simp only [ops]; have := oc_le_nd Z Zi; have := key2 a.ops b.ops (nd Z Zi)
    omega
  | .mul a b, d, s, hra, hzr, hdZ, hG, hL => by
    have ia := code_spec2 as ra zr Z Zi hZ a d s hra hzr (by simp only [ops] at hdZ; omega) hG hL.1
    have ib : ∀ t : St, (∀ r < d, t.reg r = s.reg r) → Spec (code ra as.length zr b (d + 1)) (d + 1)
        (b.eval as) ((4 * b.ops + 1) * nd Z Zi) t := fun t ht =>
      code_spec2 as ra zr Z Zi hZ b (d + 1) t (by omega) (by omega) (by simp only [ops] at hdZ; omega)
        (hG.of_agree hra hzr ht) hL.2.1
    have := bin_spec2 (Zi := Zi) .mul ia ib (vz := a.eval as * b.eval as) (by simp [Op.app])
      (by simp only [ops] at hdZ; omega) (lt_of_Lt hZ a hL.1) (lt_of_Lt hZ b hL.2.1) hL.2.2
    refine this.mono ?_
    simp only [ops]; have := oc_le_nd Z Zi; have := key2 a.ops b.ops (nd Z Zi)
    omega
  | .div a b, d, s, hra, hzr, hdZ, hG, hL => by
    have ia := code_spec2 as ra zr Z Zi hZ a d s hra hzr (by simp only [ops] at hdZ; omega) hG hL.1
    have ib : ∀ t : St, (∀ r < d, t.reg r = s.reg r) → Spec (code ra as.length zr b (d + 1)) (d + 1)
        (b.eval as) ((4 * b.ops + 1) * nd Z Zi) t := fun t ht =>
      code_spec2 as ra zr Z Zi hZ b (d + 1) t (by omega) (by omega) (by simp only [ops] at hdZ; omega)
        (hG.of_agree hra hzr ht) hL.2
    have := bin_spec2 (Zi := Zi) .div ia ib (vz := a.eval as / b.eval as) (by simp [Op.app])
      (by simp only [ops] at hdZ; omega) (lt_of_Lt hZ a hL.1) (lt_of_Lt hZ b hL.2)
      (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_Lt hZ a hL.1))
    refine this.mono ?_
    simp only [ops]; have := oc_le_nd Z Zi; have := key2 a.ops b.ops (nd Z Zi)
    omega
  | .mod a b, d, s, hra, hzr, hdZ, hG, hL => by
    have ia := code_spec2 as ra zr Z Zi hZ a d s hra hzr (by simp only [ops] at hdZ; omega) hG hL.1
    have ib : ∀ t : St, (∀ r < d, t.reg r = s.reg r) → Spec (code ra as.length zr b (d + 1)) (d + 1)
        (b.eval as) ((4 * b.ops + 1) * nd Z Zi) t := fun t ht =>
      code_spec2 as ra zr Z Zi hZ b (d + 1) t (by omega) (by omega) (by simp only [ops] at hdZ; omega)
        (hG.of_agree hra hzr ht) hL.2
    have := bin_spec2 (Zi := Zi) .mod ia ib (vz := a.eval as % b.eval as) (by simp [Op.app])
      (by simp only [ops] at hdZ; omega) (lt_of_Lt hZ a hL.1) (lt_of_Lt hZ b hL.2)
      (lt_of_le_of_lt (Nat.mod_le _ _) (lt_of_Lt hZ a hL.1))
    refine this.mono ?_
    simp only [ops]; have := oc_le_nd Z Zi; have := key2 a.ops b.ops (nd Z Zi)
    omega
  | .min a b, d, s, hra, hzr, hdZ, hG, hL => by
    simp only [ops] at hdZ
    obtain ⟨a1, a2, a3⟩ := code_spec2 as ra zr Z Zi hZ a d s hra hzr (by omega) hG hL.1
    set s1 := ((code ra as.length zr a d).run s).val
    obtain ⟨b1, b2, b3⟩ := code_spec2 as ra zr Z Zi hZ b (d + 1) s1 (by omega) (by omega) (by omega)
      (hG.of_agree hra hzr a2) hL.2
    set s2 := ((code ra as.length zr b (d + 1)).run s1).val
    have bd : s2.reg d = (a.eval as : ℤ) := by rw [b2 d (by omega), a1]
    have hva := lt_of_Lt hZ a hL.1
    have hvb := lt_of_Lt hZ b hL.2
    set t := if b.eval as < a.eval as then (1 : ℤ) else 0 with ht
    set s3 := s2.setReg (d + 2) t
    have e3 : ((Prog.ins (.op .lt (.reg (d + 2)) (.reg (d + 1)) (.reg d))).run s2).val = s3 := by
      rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_opRR, b1, bd]; simp [Op.app, s3, ht]
    have c3 : ((Prog.ins (.op .lt (.reg (d + 2)) (.reg (d + 1)) (.reg d))).run s2).cost ≤ oc Z Zi :=
      opRR_cost2 (by omega) (by omega) (by omega) (by rw [b1]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hvb)
        (by rw [bd]; exact natAbs_lt hva) (by rw [b1, bd]; simp only [Op.app]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_ite_lt hZ _)
    have s3d : s3.reg d = (a.eval as : ℤ) := by simp only [s3]; rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), bd]
    have s3d1 : s3.reg (d + 1) = (b.eval as : ℤ) := by simp only [s3]; rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), b1]
    have s3t : s3.reg (d + 2) = t := by simp [s3]
    have hrun : ((code ra as.length zr (.min a b) d).run s) =
        ⟨((Prog.ite (.reg (d + 2)) (.ins (.mov (.reg d) (.reg (d + 1)))) .skip).run s3).val,
          ((code ra as.length zr a d).run s).cost + (((code ra as.length zr b (d + 1)).run s1).cost +
            (((Prog.ins (.op .lt (.reg (d + 2)) (.reg (d + 1)) (.reg d))).run s2).cost +
              ((Prog.ite (.reg (d + 2)) (.ins (.mov (.reg d) (.reg (d + 1)))) .skip).run s3).cost))⟩ := by
      simp only [code, Prog.run]; rw [← e3]; rfl
    unfold Spec; rw [hrun]
    have hk := key2 a.ops b.ops (nd Z Zi)
    have := small_le_oc Z Zi; have := oc_le_nd Z Zi
    by_cases hlt : b.eval as < a.eval as
    · have htv : (Arg.reg (d + 2)).val s3 ≠ 0 := by simp [Arg.val, s3t, ht, hlt]
      rw [run_ite_pos _ _ _ _ htv]
      refine ⟨?_, fun r hr => ?_, ?_⟩
      · simp only [_root_.LinearQuerySynthesis.IBC.AEMz.run_movR, setReg_same, s3d1, eval]; congr 1; omega
      · simp only [_root_.LinearQuerySynthesis.IBC.AEMz.run_movR]; rw [setReg_ne _ _ (by omega)]; simp only [s3]
        rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), b2 r (by omega), a2 r hr]
      · simp only [_root_.LinearQuerySynthesis.IBC.AEMz.run_movR, Arg.cost, ops]
        rw [s3t, s3d1]
        have := acc2 (x := t) (Z := Z) (by omega : d + 2 < 2 ^ Zi) (by rw [ht]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_ite_lt hZ _)
        have := acc2 (x := (b.eval as : ℤ)) (by omega : d + 1 < 2 ^ Zi) (_root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hvb)
        have := acc2 (x := (b.eval as : ℤ)) (by omega : d < 2 ^ Zi) (_root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hvb)
        omega
    · have htv : ¬ (Arg.reg (d + 2)).val s3 ≠ 0 := by simp [Arg.val, s3t, ht, hlt]
      rw [run_ite_neg _ _ _ _ htv]
      refine ⟨?_, fun r hr => ?_, ?_⟩
      · simp only [run_skip, val_pure, s3d, eval]; congr 1; omega
      · simp only [run_skip, val_pure]; simp only [s3]
        rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), b2 r (by omega), a2 r hr]
      · simp only [run_skip, cost_pure, Arg.cost, ops]
        rw [s3t]
        have := acc2 (x := t) (Z := Z) (by omega : d + 2 < 2 ^ Zi) (by rw [ht]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_ite_lt hZ _)
        omega
  | .max a b, d, s, hra, hzr, hdZ, hG, hL => by
    simp only [ops] at hdZ
    obtain ⟨a1, a2, a3⟩ := code_spec2 as ra zr Z Zi hZ a d s hra hzr (by omega) hG hL.1
    set s1 := ((code ra as.length zr a d).run s).val
    obtain ⟨b1, b2, b3⟩ := code_spec2 as ra zr Z Zi hZ b (d + 1) s1 (by omega) (by omega) (by omega)
      (hG.of_agree hra hzr a2) hL.2
    set s2 := ((code ra as.length zr b (d + 1)).run s1).val
    have bd : s2.reg d = (a.eval as : ℤ) := by rw [b2 d (by omega), a1]
    have hva := lt_of_Lt hZ a hL.1
    have hvb := lt_of_Lt hZ b hL.2
    set t := if a.eval as < b.eval as then (1 : ℤ) else 0 with ht
    set s3 := s2.setReg (d + 2) t
    have e3 : ((Prog.ins (.op .lt (.reg (d + 2)) (.reg d) (.reg (d + 1)))).run s2).val = s3 := by
      rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_opRR, b1, bd]; simp [Op.app, s3, ht]
    have c3 : ((Prog.ins (.op .lt (.reg (d + 2)) (.reg d) (.reg (d + 1)))).run s2).cost ≤ oc Z Zi :=
      opRR_cost2 (by omega) (by omega) (by omega) (by rw [bd]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hva)
        (by rw [b1]; exact natAbs_lt hvb) (by rw [b1, bd]; simp only [Op.app]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_ite_lt hZ _)
    have s3d : s3.reg d = (a.eval as : ℤ) := by simp only [s3]; rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), bd]
    have s3d1 : s3.reg (d + 1) = (b.eval as : ℤ) := by simp only [s3]; rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), b1]
    have s3t : s3.reg (d + 2) = t := by simp [s3]
    have hrun : ((code ra as.length zr (.max a b) d).run s) =
        ⟨((Prog.ite (.reg (d + 2)) (.ins (.mov (.reg d) (.reg (d + 1)))) .skip).run s3).val,
          ((code ra as.length zr a d).run s).cost + (((code ra as.length zr b (d + 1)).run s1).cost +
            (((Prog.ins (.op .lt (.reg (d + 2)) (.reg d) (.reg (d + 1)))).run s2).cost +
              ((Prog.ite (.reg (d + 2)) (.ins (.mov (.reg d) (.reg (d + 1)))) .skip).run s3).cost))⟩ := by
      simp only [code, Prog.run]; rw [← e3]; rfl
    unfold Spec; rw [hrun]
    have hk := key2 a.ops b.ops (nd Z Zi)
    have := small_le_oc Z Zi; have := oc_le_nd Z Zi
    by_cases hlt : a.eval as < b.eval as
    · have htv : (Arg.reg (d + 2)).val s3 ≠ 0 := by simp [Arg.val, s3t, ht, hlt]
      rw [run_ite_pos _ _ _ _ htv]
      refine ⟨?_, fun r hr => ?_, ?_⟩
      · simp only [_root_.LinearQuerySynthesis.IBC.AEMz.run_movR, setReg_same, s3d1, eval]; congr 1; omega
      · simp only [_root_.LinearQuerySynthesis.IBC.AEMz.run_movR]; rw [setReg_ne _ _ (by omega)]; simp only [s3]
        rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), b2 r (by omega), a2 r hr]
      · simp only [_root_.LinearQuerySynthesis.IBC.AEMz.run_movR, Arg.cost, ops]
        rw [s3t, s3d1]
        have := acc2 (x := t) (Z := Z) (by omega : d + 2 < 2 ^ Zi) (by rw [ht]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_ite_lt hZ _)
        have := acc2 (x := (b.eval as : ℤ)) (by omega : d + 1 < 2 ^ Zi) (_root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hvb)
        have := acc2 (x := (b.eval as : ℤ)) (by omega : d < 2 ^ Zi) (_root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hvb)
        omega
    · have htv : ¬ (Arg.reg (d + 2)).val s3 ≠ 0 := by simp [Arg.val, s3t, ht, hlt]
      rw [run_ite_neg _ _ _ _ htv]
      refine ⟨?_, fun r hr => ?_, ?_⟩
      · simp only [run_skip, val_pure, s3d, eval]; congr 1; omega
      · simp only [run_skip, val_pure]; simp only [s3]
        rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), b2 r (by omega), a2 r hr]
      · simp only [run_skip, cost_pure, Arg.cost, ops]
        rw [s3t]
        have := acc2 (x := t) (Z := Z) (by omega : d + 2 < 2 ^ Zi) (by rw [ht]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_ite_lt hZ _)
        omega
  | .pw2 e, d, s, hra, hzr, hdZ, hG, hL => by
    simp only [ops] at hdZ
    obtain ⟨a1, a2, a3⟩ := code_spec2 as ra zr Z Zi hZ e (d + 1) s (by omega) (by omega) (by omega) hG hL.1
    set s1 := ((code ra as.length zr e (d + 1)).run s).val
    set s2 := s1.setReg (d + 2) 2
    have hv : e.eval as + 1 < Z := hL.2
    obtain ⟨p1, p2, p3⟩ := powLoop_spec2 (s := s2) (y := 2) (m := e.eval as) hZ (by omega : d + 2 ≠ d)
      (by omega : d + 1 ≠ d) (by omega : d < 2 ^ Zi) (by omega) (by omega) (by simp [s2])
      (by simp only [s2]; rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), a1]) (by have := _root_.LinearQuerySynthesis.IBC.AEMz.two_le_pow hZ; omega) (by omega)
      (Nat.pow_lt_pow_right (by norm_num) (by omega))
    refine ⟨?_, fun r hr => ?_, ?_⟩
    · simp only [code, run_seq_val, _root_.LinearQuerySynthesis.IBC.AEMz.run_movI]; exact p1
    · simp only [code, run_seq_val, _root_.LinearQuerySynthesis.IBC.AEMz.run_movI]; rw [p2 r (by omega)]; simp only [s2]
      rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), a2 r (by omega)]
    · simp only [code, run_seq_cost, _root_.LinearQuerySynthesis.IBC.AEMz.run_movI]
      have := acc2 (x := (2 : ℤ)) (Z := Z) (by omega : d + 2 < 2 ^ Zi) (by have := _root_.LinearQuerySynthesis.IBC.AEMz.two_le_pow hZ; simp; omega)
      have h2s : (2 : ℤ).natAbs.size = 2 := by decide
      rw [h2s]
      have := small_le_oc Z Zi; have := oc_le_nd Z Zi; have := key1 e.ops (nd Z Zi)
      simp only [ops]; nlinarith
  | .pw4 e, d, s, hra, hzr, hdZ, hG, hL => by
    simp only [ops] at hdZ
    obtain ⟨a1, a2, a3⟩ := code_spec2 as ra zr Z Zi hZ e (d + 1) s (by omega) (by omega) (by omega) hG hL.1
    set s1 := ((code ra as.length zr e (d + 1)).run s).val
    set s2 := s1.setReg (d + 2) 2
    have hv : 2 * e.eval as + 1 < Z := hL.2
    have h4 : (2 : ℕ) ^ e.eval as * 2 ^ e.eval as < 2 ^ Z := by
      rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h2e : (2 : ℕ) ^ e.eval as < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    obtain ⟨p1, p2, p3⟩ := powLoop_spec2 (s := s2) (y := 2) (m := e.eval as) hZ (by omega : d + 2 ≠ d)
      (by omega : d + 1 ≠ d) (by omega : d < 2 ^ Zi) (by omega) (by omega) (by simp [s2])
      (by simp only [s2]; rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), a1]) (by have := _root_.LinearQuerySynthesis.IBC.AEMz.two_le_pow hZ; omega) (by omega) h2e
    set s3 := ((powLoop d (d + 2) (d + 1)).run s2).val
    have e4 : ((Prog.ins (.op .mul (.reg d) (.reg d) (.reg d))).run s3).val =
        s3.setReg d (((2 ^ e.eval as * 2 ^ e.eval as : ℕ) : ℤ)) := by
      rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_opRR, p1]; simp only [Op.app]; push_cast; rfl
    have c4 : ((Prog.ins (.op .mul (.reg d) (.reg d) (.reg d))).run s3).cost ≤ oc Z Zi :=
      opRR_cost2 (by omega) (by omega) (by omega) (by rw [p1]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt h2e)
        (by rw [p1]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt h2e)
        (by rw [p1]; simp only [Op.app]; rw [← Nat.cast_mul]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt h4)
    have hrun : (code ra as.length zr (.pw4 e) d).run s =
        ⟨((Prog.ins (.op .mul (.reg d) (.reg d) (.reg d))).run s3).val,
          ((code ra as.length zr e (d + 1)).run s).cost + (((2 : ℤ).natAbs.size + 1 + acc (d + 2) 2) +
            (((powLoop d (d + 2) (d + 1)).run s2).cost +
              ((Prog.ins (.op .mul (.reg d) (.reg d) (.reg d))).run s3).cost))⟩ := rfl
    unfold Spec; rw [hrun, e4]
    refine ⟨?_, fun r hr => ?_, ?_⟩
    · simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, eval]; congr 1; rw [← pow_add, ← two_mul, pow_mul]; norm_num
    · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]; simp only [s3]; rw [p2 r (by omega)]; simp only [s2]
      rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), a2 r (by omega)]
    · try dsimp only
      have := acc2 (x := (2 : ℤ)) (Z := Z) (by omega : d + 2 < 2 ^ Zi) (by have := _root_.LinearQuerySynthesis.IBC.AEMz.two_le_pow hZ; simp; omega)
      have h2s : (2 : ℤ).natAbs.size = 2 := by decide
      rw [h2s]
      have := small_le_oc Z Zi; have := oc_le_nd Z Zi; have := key1 e.ops (nd Z Zi)
      simp only [ops]; omega
  | .pow a b, d, s, hra, hzr, hdZ, hG, hL => by
    simp only [ops] at hdZ
    obtain ⟨a1, a2, a3⟩ := code_spec2 as ra zr Z Zi hZ a (d + 1) s (by omega) (by omega) (by omega) hG hL.1
    set s1 := ((code ra as.length zr a (d + 1)).run s).val
    obtain ⟨b1, b2, b3⟩ := code_spec2 as ra zr Z Zi hZ b (d + 2) s1 (by omega) (by omega) (by omega)
      (hG.of_agree hra hzr (fun r hr => a2 r (by omega))) hL.2.1
    set s2 := ((code ra as.length zr b (d + 2)).run s1).val
    obtain ⟨p1, p2, p3⟩ := powLoop_spec2 (s := s2) (y := a.eval as) (m := b.eval as) hZ (by omega : d + 1 ≠ d)
      (by omega : d + 2 ≠ d) (by omega : d < 2 ^ Zi) (by omega) (by omega) (by rw [b2 (d + 1) (by omega), a1]) b1
      (lt_of_Lt hZ a hL.1) (by have := hL.2.2.1; omega) hL.2.2.2
    refine ⟨?_, fun r hr => ?_, ?_⟩
    · simp only [code, run_seq_val]; exact p1
    · simp only [code, run_seq_val]; rw [p2 r (by omega), b2 r (by omega), a2 r (by omega)]
    · simp only [code, run_seq_cost]
      have := key2 a.ops b.ops (nd Z Zi)
      simp only [ops]; nlinarith
  | .size e, d, s, hra, hzr, hdZ, hG, hL => by
    simp only [ops] at hdZ
    obtain ⟨a1, a2, a3⟩ := code_spec2 as ra zr Z Zi hZ e (d + 1) s (by omega) (by omega) (by omega) hG hL
    set s1 := ((code ra as.length zr e (d + 1)).run s).val
    obtain ⟨p1, p2, p3⟩ := sizeLoop_spec2 (s := s1) (w := e.eval as) hZ (by omega : d + 1 ≠ d)
      (by omega : zr ≠ d) (by omega : d + 1 < 2 ^ Zi) (by omega) (by omega) a1
      (by rw [a2 zr (by omega)]; exact hG.2) (lt_of_Lt hZ e hL)
    refine ⟨?_, fun r hr => ?_, ?_⟩
    · simp only [code, run_seq_val]; rw [p1]; rfl
    · simp only [code, run_seq_val]; rw [p2 r (by omega) (by omega), a2 r (by omega)]
    · simp only [code, run_seq_cost]
      have := key1 e.ops (nd Z Zi)
      simp only [ops]; nlinarith
  | .clog e, d, s, hra, hzr, hdZ, hG, hL => by
    simp only [ops] at hdZ
    obtain ⟨a1, a2, a3⟩ := code_spec2 as ra zr Z Zi hZ e (d + 1) s (by omega) (by omega) (by omega) hG hL
    set s1 := ((code ra as.length zr e (d + 1)).run s).val
    have hv := lt_of_Lt hZ e hL
    set s2 := s1.setReg (d + 1) ((e.eval as - 1 : ℕ) : ℤ)
    have e2 : ((Prog.ins (.op .monus (.reg (d + 1)) (.reg (d + 1)) (.imm 1))).run s1).val = s2 := by
      rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_opRI, a1]; simp only [Op.app, s2]; congr 1; omega
    have c2 : ((Prog.ins (.op .monus (.reg (d + 1)) (.reg (d + 1)) (.imm 1))).run s1).cost ≤ oc Z Zi := by
      refine opRI_cost2 (by omega) (by omega) (by rw [a1]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hv)
        (by have := _root_.LinearQuerySynthesis.IBC.AEMz.two_le_pow hZ; simp; omega) ?_
      rw [a1]; simp only [Op.app]
      rw [show max ((e.eval as : ℤ) - 1) 0 = ((e.eval as - 1 : ℕ) : ℤ) by omega]
      exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt (lt_of_le_of_lt (Nat.sub_le _ _) hv)
    obtain ⟨p1, p2, p3⟩ := sizeLoop_spec2 (s := s2) (w := e.eval as - 1) hZ (by omega : d + 1 ≠ d)
      (by omega : zr ≠ d) (by omega : d + 1 < 2 ^ Zi) (by omega) (by omega) (by simp [s2])
      (by simp only [s2]; rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), a2 zr (by omega)]; exact hG.2)
      (lt_of_le_of_lt (Nat.sub_le _ _) hv)
    refine ⟨?_, fun r hr => ?_, ?_⟩
    · simp only [code, run_seq_val]; rw [e2, p1, eval, clog_eq_size]
    · simp only [code, run_seq_val]; rw [e2, p2 r (by omega) (by omega)]; simp only [s2]
      rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), a2 r (by omega)]
    · simp only [code, run_seq_cost]; rw [e2]
      have := oc_le_nd Z Zi; have := key1 e.ops (nd Z Zi)
      simp only [ops]; nlinarith
  | .ite c x y a b, d, s, hra, hzr, hdZ, hG, hL => by
    simp only [ops] at hdZ
    obtain ⟨x1, x2, x3⟩ := code_spec2 as ra zr Z Zi hZ x (d + 1) s (by omega) (by omega) (by omega) hG hL.1
    set s1 := ((code ra as.length zr x (d + 1)).run s).val
    obtain ⟨y1, y2, y3⟩ := code_spec2 as ra zr Z Zi hZ y (d + 2) s1 (by omega) (by omega) (by omega)
      (hG.of_agree hra hzr (fun r hr => x2 r (by omega))) hL.2.1
    set s2 := ((code ra as.length zr y (d + 2)).run s1).val
    have hvx := lt_of_Lt hZ x hL.1
    have hvy := lt_of_Lt hZ y hL.2.1
    have s2x : s2.reg (d + 1) = (x.eval as : ℤ) := by rw [y2 (d + 1) (by omega), x1]
    set t : ℤ := if c.test (x.eval as) (y.eval as) then 1 else 0 with ht
    set s3 := s2.setReg (d + 3) t
    have e3 : ((Prog.ins (.op (cmpOp c) (.reg (d + 3)) (.reg (d + 1)) (.reg (d + 2)))).run s2).val = s3 := by
      rw [_root_.LinearQuerySynthesis.IBC.AEMz.run_opRR, s2x, y1, cmpOp_app]
    have htZ : t.natAbs < 2 ^ Z := by
      rw [ht]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_ite_lt hZ _
    have c3 : ((Prog.ins (.op (cmpOp c) (.reg (d + 3)) (.reg (d + 1)) (.reg (d + 2)))).run s2).cost ≤
        oc Z Zi :=
      opRR_cost2 (by omega) (by omega) (by omega) (by rw [s2x]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hvx)
        (by rw [y1]; exact _root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hvy) (by rw [s2x, y1, cmpOp_app]; exact htZ)
    have hG3 : Good as ra zr Z s3 := hG.of_agree hra hzr (fun r hr => by
      simp only [s3]; rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), y2 r (by omega), x2 r (by omega)])
    have hrun : ((code ra as.length zr (.ite c x y a b) d).run s) =
        ⟨((Prog.ite (.reg (d + 3)) (code ra as.length zr a d) (code ra as.length zr b d)).run s3).val,
          ((code ra as.length zr x (d + 1)).run s).cost + (((code ra as.length zr y (d + 2)).run s1).cost +
            (((Prog.ins (.op (cmpOp c) (.reg (d + 3)) (.reg (d + 1)) (.reg (d + 2)))).run s2).cost +
              ((Prog.ite (.reg (d + 3)) (code ra as.length zr a d) (code ra as.length zr b d)).run s3).cost))⟩ := by
      simp only [code, Prog.run]; rw [← e3]; rfl
    unfold Spec; rw [hrun]
    have s3t : s3.reg (d + 3) = t := by simp [s3]
    have hagree : ∀ r < d, s3.reg r = s.reg r := fun r hr => by
      simp only [s3]; rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), y2 r (by omega), x2 r (by omega)]
    have hacc : (Arg.reg (d + 3)).cost s3 ≤ Zi + Z + 1 := by
      show acc (d + 3) (s3.reg (d + 3)) ≤ _; rw [s3t]; exact acc2 (by omega) htZ
    have := small_le_oc Z Zi; have := oc_le_nd Z Zi
    by_cases hc : c.test (x.eval as) (y.eval as) = true
    · have htv : (Arg.reg (d + 3)).val s3 ≠ 0 := by simp [Arg.val, s3t, ht, hc]
      rw [run_ite_pos _ _ _ _ htv]
      obtain ⟨a1, a2, a3⟩ := code_spec2 as ra zr Z Zi hZ a d s3 hra hzr (by omega) hG3 hL.2.2.1
      refine ⟨?_, fun r hr => ?_, ?_⟩
      · simp only; rw [a1, eval, selN_eq, Cmp.sel, hc]; rfl
      · simp only; rw [a2 r hr, hagree r hr]
      · have := key4a x.ops y.ops a.ops b.ops (nd Z Zi)
        simp only [ops]; omega
    · have htv : ¬ (Arg.reg (d + 3)).val s3 ≠ 0 := by simp [Arg.val, s3t, ht, hc]
      rw [run_ite_neg _ _ _ _ htv]
      obtain ⟨a1, a2, a3⟩ := code_spec2 as ra zr Z Zi hZ b d s3 hra hzr (by omega) hG3 hL.2.2.2
      refine ⟨?_, fun r hr => ?_, ?_⟩
      · simp only; rw [a1, eval, selN_eq, Cmp.sel]; simp only [Bool.not_eq_true] at hc; rw [hc]; rfl
      · simp only; rw [a2 r hr, hagree r hr]
      · have := key4b x.ops y.ops a.ops b.ops (nd Z Zi)
        simp only [ops]; omega

/-! ### The write footprint -/

/-- **The program of `e` at `d` writes only registers in `[d, d + 4 ops + 4)`.** -/
theorem code_wregs (ra na zr : ℕ) : ∀ (e : AE) (d r : ℕ), r ∈ wR (code ra na zr e d) →
    d ≤ r ∧ r < d + 4 * e.ops + 4
  | .lit _, d, r, h => by
    simp [code, wR, iR, dR] at h; simp only [ops]; omega
  | .atom i, d, r, h => by
    unfold code at h; split at h <;> simp [wR, iR, dR] at h <;> simp only [ops] <;> omega
  | .add a b, d, r, h => by
    simp only [code, wR, iR, dR, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    simp only [ops]
    rcases h with h | h | h
    · have := code_wregs ra na zr a d r h; omega
    · have := code_wregs ra na zr b (d + 1) r h; omega
    · omega
  | .sub a b, d, r, h => by
    simp only [code, wR, iR, dR, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    simp only [ops]
    rcases h with h | h | h
    · have := code_wregs ra na zr a d r h; omega
    · have := code_wregs ra na zr b (d + 1) r h; omega
    · omega
  | .mul a b, d, r, h => by
    simp only [code, wR, iR, dR, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    simp only [ops]
    rcases h with h | h | h
    · have := code_wregs ra na zr a d r h; omega
    · have := code_wregs ra na zr b (d + 1) r h; omega
    · omega
  | .div a b, d, r, h => by
    simp only [code, wR, iR, dR, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    simp only [ops]
    rcases h with h | h | h
    · have := code_wregs ra na zr a d r h; omega
    · have := code_wregs ra na zr b (d + 1) r h; omega
    · omega
  | .mod a b, d, r, h => by
    simp only [code, wR, iR, dR, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    simp only [ops]
    rcases h with h | h | h
    · have := code_wregs ra na zr a d r h; omega
    · have := code_wregs ra na zr b (d + 1) r h; omega
    · omega
  | .min a b, d, r, h => by
    simp only [code, wR, iR, dR, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    simp only [ops]
    rcases h with h | h | h | h
    · have := code_wregs ra na zr a d r h; omega
    · have := code_wregs ra na zr b (d + 1) r h; omega
    · omega
    · omega
  | .max a b, d, r, h => by
    simp only [code, wR, iR, dR, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    simp only [ops]
    rcases h with h | h | h | h
    · have := code_wregs ra na zr a d r h; omega
    · have := code_wregs ra na zr b (d + 1) r h; omega
    · omega
    · omega
  | .pw2 e, d, r, h => by
    simp only [code, powLoop, wR, iR, dR, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at h
    simp only [ops]
    rcases h with h | h | h | h
    · have := code_wregs ra na zr e (d + 1) r h; omega
    · omega
    · omega
    · omega
  | .pw4 e, d, r, h => by
    simp only [code, powLoop, wR, iR, dR, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at h
    simp only [ops]
    rcases h with h | h | h | h
    · have := code_wregs ra na zr e (d + 1) r h; omega
    · omega
    · omega
    · omega
  | .pow a b, d, r, h => by
    simp only [code, powLoop, wR, iR, dR, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at h
    simp only [ops]
    rcases h with h | h | h | h
    · have := code_wregs ra na zr a (d + 1) r h; omega
    · have := code_wregs ra na zr b (d + 2) r h; omega
    · omega
    · omega
  | .size e, d, r, h => by
    simp only [code, sizeLoop, szBody, wR, iR, dR, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at h
    simp only [ops]
    rcases h with h | h | h | h
    · have := code_wregs ra na zr e (d + 1) r h; omega
    · omega
    · omega
    · omega
  | .clog e, d, r, h => by
    simp only [code, sizeLoop, szBody, wR, iR, dR, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at h
    simp only [ops]
    rcases h with h | h | h | h | h
    · have := code_wregs ra na zr e (d + 1) r h; omega
    · omega
    · omega
    · omega
    · omega
  | .ite c x y a b, d, r, h => by
    simp only [code, wR, iR, dR, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    simp only [ops]
    rcases h with h | h | h | h | h
    · have := code_wregs ra na zr x (d + 1) r h; omega
    · have := code_wregs ra na zr y (d + 2) r h; omega
    · omega
    · have := code_wregs ra na zr a d r h; omega
    · have := code_wregs ra na zr b d r h; omega

end W1ga

end IBC

end LinearQuerySynthesis

