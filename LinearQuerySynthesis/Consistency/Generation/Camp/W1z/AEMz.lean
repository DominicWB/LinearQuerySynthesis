import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Gen.AExpr

set_option autoImplicit false

/-!
Original header:

The closed-form numbers of the environments are reflected by the package into expressions `Gen.AE` over a
list of atoms (`ae%`, `aeL_def`, `Gen/AERefl.lean`), with a static analysis bounding every intermediate
number (`AE.Lt`, `AE.lt_of_static`). This file compiles an `AE` into a machine program:

* `AEMz.code ra na zr e d`: evaluates `e` into register `d`, the atoms in registers `ra, …, ra + na - 1`, the
 bound `Z` in register `zr` (the loop count of the bit length), scratch registers `d + 1, d + 2, …`;
* **`AEMz.code_spec`**: under `e.Lt as Z` the program leaves `e.eval as` in register `d`, keeps every register
 below `d`, and costs at most `(4 ops(e) + 1) · 64 (Z + 3)³` in the machine (every access, operation and
 loop iteration charged by the interpreter);
* `code_noWA`, `code_noEmit`: the program writes no array and no tape bit.

Powers are loops of products, the bit length and `⌈log₂⌉` loops of halvings (`Z` iterations).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace AEMz

open Exec Gen Gen.AE

/-! ### Run lemmas -/

@[simp] theorem setReg_same (s : St) (d : ℕ) (x : ℤ) : (s.setReg d x).reg d = x := by
  simp [St.setReg]

theorem setReg_ne (s : St) {d r : ℕ} (x : ℤ) (h : r ≠ d) : (s.setReg d x).reg r = s.reg r := by
  simp [St.setReg, Function.update_of_ne h]

@[simp] theorem setReg_arr (s : St) (d : ℕ) (x : ℤ) : (s.setReg d x).arr = s.arr := rfl
@[simp] theorem setReg_out (s : St) (d : ℕ) (x : ℤ) : (s.setReg d x).out = s.out := rfl

theorem run_movI (d : ℕ) (k : ℤ) (s : St) :
    (Prog.ins (.mov (.reg d) (.imm k))).run s = ⟨s.setReg d k, k.natAbs.size + 1 + acc d k⟩ := rfl

theorem run_movR (d r : ℕ) (s : St) :
    (Prog.ins (.mov (.reg d) (.reg r))).run s = ⟨s.setReg d (s.reg r), acc r (s.reg r) + acc d (s.reg r)⟩ :=
  rfl

theorem run_opRR (o : Op) (d x y : ℕ) (s : St) :
    (Prog.ins (.op o (.reg d) (.reg x) (.reg y))).run s =
      ⟨s.setReg d (o.app (s.reg x) (s.reg y)),
        acc x (s.reg x) + acc y (s.reg y) + cI (s.reg x) (s.reg y) + acc d (o.app (s.reg x) (s.reg y))⟩ := rfl

theorem run_opRI (o : Op) (d x : ℕ) (k : ℤ) (s : St) :
    (Prog.ins (.op o (.reg d) (.reg x) (.imm k))).run s =
      ⟨s.setReg d (o.app (s.reg x) k),
        acc x (s.reg x) + (k.natAbs.size + 1) + cI (s.reg x) k + acc d (o.app (s.reg x) k)⟩ := rfl

/-! ### Charges -/

/-- The charge of one operation on registers and values below `2^Z`. -/
def opc (Z : ℕ) : ℕ := 3 * (2 * Z + 1) + 4 * (2 * Z + 1) ^ 2

/-- **The machine charge of one node of an expression.** -/
def opM (Z : ℕ) : ℕ := 64 * (Z + 3) ^ 3

theorem accZ {r Z : ℕ} {x : ℤ} (hr : r < 2 ^ Z) (hx : x.natAbs < 2 ^ Z) : acc r x ≤ 2 * Z + 1 := by
  have := acc_le hr hx; omega

theorem cIZ {Z : ℕ} {x y : ℤ} (hx : x.natAbs < 2 ^ Z) (hy : y.natAbs < 2 ^ Z) :
    cI x y ≤ 4 * (2 * Z + 1) ^ 2 := cI_le_cB hx hy

theorem natAbs_lt {Z v : ℕ} (h : v < 2 ^ Z) : ((v : ℤ)).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]; exact h

theorem opRR_cost {o : Op} {d x y Z : ℕ} {s : St} (hd : d < 2 ^ Z) (hx : x < 2 ^ Z) (hy : y < 2 ^ Z)
    (hvx : (s.reg x).natAbs < 2 ^ Z) (hvy : (s.reg y).natAbs < 2 ^ Z)
    (hvz : (o.app (s.reg x) (s.reg y)).natAbs < 2 ^ Z) :
    ((Prog.ins (.op o (.reg d) (.reg x) (.reg y))).run s).cost ≤ opc Z := by
  rw [run_opRR]; dsimp only
  have := accZ hx hvx; have := accZ hy hvy; have := accZ hd hvz; have := cIZ hvx hvy
  unfold opc; omega

theorem opRI_cost {o : Op} {d x Z : ℕ} {k : ℤ} {s : St} (hd : d < 2 ^ Z) (hx : x < 2 ^ Z)
    (hvx : (s.reg x).natAbs < 2 ^ Z) (hk : k.natAbs < 2 ^ Z)
    (hvz : (o.app (s.reg x) k).natAbs < 2 ^ Z) :
    ((Prog.ins (.op o (.reg d) (.reg x) (.imm k))).run s).cost ≤ opc Z := by
  rw [run_opRI]; dsimp only
  have := accZ hx hvx; have := accZ hd hvz; have := cIZ hvx hk
  have := Nat.size_le.2 hk
  unfold opc; omega

theorem opc_le (Z : ℕ) : opc Z ≤ 18 * (Z + 3) ^ 2 := by unfold opc; nlinarith

theorem cube_facts (Z : ℕ) : Z + 3 ≤ (Z + 3) ^ 2 ∧ (Z + 3) ^ 3 = Z * (Z + 3) ^ 2 + 3 * (Z + 3) ^ 2 :=
  ⟨by nlinarith, by ring⟩

theorem small_le_opM (Z : ℕ) : 18 * (Z + 3) ^ 2 + 8 * Z + 8 ≤ opM Z := by
  obtain ⟨h1, h2⟩ := cube_facts Z
  unfold opM; omega

/-- The slack of one node charge. -/
theorem node_le_opM (Z : ℕ) : 45 * (Z + 3) ^ 3 + 18 * (Z + 3) ^ 2 + 18 * (Z + 3) ^ 2 + 8 * Z + 8 ≤ opM Z := by
  obtain ⟨h1, h2⟩ := cube_facts Z
  unfold opM; omega

theorem cN_le {m Z : ℕ} (hm : m < 2 ^ Z) : cN m 1 ≤ 4 * (Z + 3) ^ 2 := by
  have := Nat.size_le.2 hm
  have h1 : (1 : ℕ).size = 1 := by decide
  unfold cN; rw [h1]
  have : m.size + 1 + 1 ≤ Z + 3 := by omega
  nlinarith

theorem two_le_pow {Z : ℕ} (hZ : 2 ≤ Z) : 4 ≤ 2 ^ Z :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ

theorem lt_two_pow_self' (Z : ℕ) : Z < 2 ^ Z := Nat.lt_two_pow_self

theorem natAbs_ite_lt {Z : ℕ} (hZ : 2 ≤ Z) (p : Prop) [Decidable p] :
    (if p then (1 : ℤ) else 0).natAbs < 2 ^ Z := by
  have := two_le_pow hZ
  split <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega

theorem natAbs_small_lt {Z : ℕ} (hZ : 2 ≤ Z) {k : ℤ} (hk : k.natAbs ≤ 4) (h8 : 8 ≤ 2 ^ Z ∨ k.natAbs < 4) :
    k.natAbs < 2 ^ Z := by
  have := two_le_pow hZ; omega

/-! ### The loop of products: `d := 1; repeat (reg c) times d := d * (reg b)` -/

theorem mul_iter (d b Z : ℕ) (hbd : b ≠ d) (hd : d < 2 ^ Z) (hb : b < 2 ^ Z) (y : ℕ) (hy : y < 2 ^ Z) (κ : ℕ) :
    ∀ (m : ℕ) (s : St) (x : ℕ), s.reg d = x → s.reg b = y → (∀ j ≤ m, x * y ^ j < 2 ^ Z) →
      (iter (Prog.ins (.op .mul (.reg d) (.reg d) (.reg b))).run κ m s).val.reg d = ((x * y ^ m : ℕ) : ℤ) ∧
      (∀ r, r ≠ d → (iter (Prog.ins (.op .mul (.reg d) (.reg d) (.reg b))).run κ m s).val.reg r = s.reg r) ∧
      (iter (Prog.ins (.op .mul (.reg d) (.reg d) (.reg b))).run κ m s).cost ≤ m * (κ + opc Z)
  | 0, s, x, hx, _, _ => ⟨by simp [iter, hx], fun _ _ => rfl, by simp [iter]⟩
  | m + 1, s, x, hx, hyb, hB => by
    have e1 : ((Prog.ins (.op .mul (.reg d) (.reg d) (.reg b))).run s).val = s.setReg d ((x * y : ℕ) : ℤ) := by
      rw [run_opRR, hx, hyb]; push_cast; rfl
    have c1 : ((Prog.ins (.op .mul (.reg d) (.reg d) (.reg b))).run s).cost ≤ opc Z := by
      refine opRR_cost hd hd hb (by rw [hx]; exact natAbs_lt (by simpa using hB 0 (by omega)))
        (by rw [hyb]; exact natAbs_lt hy) ?_
      rw [hx, hyb]
      have := hB 1 (by omega)
      show ((x : ℤ) * y).natAbs < _
      rw [← Nat.cast_mul, Int.natAbs_natCast]; simpa using this
    obtain ⟨i1, i2, i3⟩ := mul_iter d b Z hbd hd hb y hy κ m
      ((Prog.ins (.op .mul (.reg d) (.reg d) (.reg b))).run s).val (x * y) (by rw [e1]; simp)
      (by rw [e1, setReg_ne _ _ hbd]; exact hyb)
      (fun j hj => by have := hB (j + 1) (by omega); rw [pow_succ] at this; rw [Nat.mul_assoc, Nat.mul_comm y]; exact this)
    refine ⟨?_, fun r hr => ?_, ?_⟩
    · rw [iter_succ_val, i1, Nat.mul_assoc, ← pow_succ']
    · rw [iter_succ_val, i2 r hr, e1, setReg_ne _ _ hr]
    · rw [iter_succ_cost, Nat.succ_mul]; omega

/-- `d := 1`, then `reg c` multiplications by `reg b`. -/
def powLoop (d b c : ℕ) : Prog :=
  .seq (.ins (.mov (.reg d) (.imm 1))) (.rep (.reg c) (.ins (.op .mul (.reg d) (.reg d) (.reg b))))

theorem powLoop_spec {d b c Z : ℕ} (hZ : 2 ≤ Z) (hbd : b ≠ d) (hcd : c ≠ d) (hd : d < 2 ^ Z) (hb : b < 2 ^ Z)
    (hc : c < 2 ^ Z) {s : St} {y m : ℕ} (hy : s.reg b = y) (hm : s.reg c = m) (hyZ : y < 2 ^ Z) (hmZ : m < Z)
    (hpow : y ^ m < 2 ^ Z) :
    ((powLoop d b c).run s).val.reg d = ((y ^ m : ℕ) : ℤ) ∧
      (∀ r, r ≠ d → ((powLoop d b c).run s).val.reg r = s.reg r) ∧
      ((powLoop d b c).run s).cost ≤ 23 * (Z + 3) ^ 3 := by
  set s1 := s.setReg d 1 with hs1
  have e1 : ((Prog.ins (.mov (.reg d) (.imm 1))).run s) = ⟨s1, (1 : ℤ).natAbs.size + 1 + acc d 1⟩ := rfl
  have hB : ∀ j ≤ m, 1 * y ^ j < 2 ^ Z := by
    intro j hj
    rw [one_mul]
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · subst h0; rcases j with _ | j
      · rw [pow_zero]; exact Nat.one_lt_two_pow (by omega)
      · rw [zero_pow (by omega)]; positivity
    · exact lt_of_le_of_lt (Nat.pow_le_pow_right h0 hj) hpow
  have hmv : (Arg.reg c).val s1 = (m : ℤ) := by show s1.reg c = _; rw [hs1, setReg_ne _ _ hcd, hm]
  obtain ⟨i1, i2, i3⟩ := mul_iter d b Z hbd hd hb y hyZ (cN m 1) m s1 1 (by rw [hs1]; simp)
    (by rw [hs1, setReg_ne _ _ hbd, hy]) hB
  have hrun : (powLoop d b c).run s = ⟨(iter (Prog.ins (.op .mul (.reg d) (.reg d) (.reg b))).run (cN m 1) m s1).val,
      ((1 : ℤ).natAbs.size + 1 + acc d 1) + ((Arg.reg c).cost s1 + 1 +
        (iter (Prog.ins (.op .mul (.reg d) (.reg d) (.reg b))).run (cN m 1) m s1).cost)⟩ := by
    show Prog.run (.seq _ _) s = _
    simp only [Prog.run, Ins.run, Arg.val, Arg.cost, Dst.put, Dst.cost]
    rw [show s.setReg d (1 : ℤ) = s1 from rfl]
    rw [show (s1.reg c) = (m : ℤ) from hmv, Int.toNat_natCast]
  rw [hrun]
  refine ⟨by simpa using i1, fun r hr => by simp only; rw [i2 r hr, hs1, setReg_ne _ _ hr], ?_⟩
  simp only
  have a1 : acc d 1 ≤ 2 * Z + 1 := accZ hd (by simpa using Nat.one_lt_two_pow (by omega : Z ≠ 0))
  have a2 : (Arg.reg c).cost s1 ≤ 2 * Z + 1 := by
    show acc c (s1.reg c) ≤ _
    rw [show s1.reg c = (m : ℤ) from hmv]; exact accZ hc (natAbs_lt (lt_of_lt_of_le hmZ (lt_two_pow_self' Z).le))
  have a3 := cN_le (Z := Z) (lt_of_lt_of_le hmZ (lt_two_pow_self' Z).le)
  have a4 := opc_le Z
  have a5 : m * (cN m 1 + opc Z) ≤ Z * (22 * (Z + 3) ^ 2) := Nat.mul_le_mul (by omega) (by omega)
  rw [show Z * (22 * (Z + 3) ^ 2) = 22 * (Z * (Z + 3) ^ 2) by ring] at a5
  have h1s : (1 : ℤ).natAbs.size = 1 := by decide
  rw [h1s]
  obtain ⟨f1, f2⟩ := cube_facts Z
  omega

/-! ### The bit length: `d := 0; repeat (reg zr) times: if reg x ≠ 0 then x := x / 2; d := d + 1` -/

/-- One halving step. -/
def szBody (x d : ℕ) : Prog :=
  .ite (.reg x) (.seq (.ins (.op .div (.reg x) (.reg x) (.imm 2))) (.ins (.op .add (.reg d) (.reg d) (.imm 1))))
    .skip

theorem sz_iter (x d Z : ℕ) (hZ : 2 ≤ Z) (hxd : x ≠ d) (hx : x < 2 ^ Z) (hd : d < 2 ^ Z) (κ : ℕ) :
    ∀ (m : ℕ) (s : St) (w c : ℕ), s.reg x = w → s.reg d = c → w < 2 ^ Z → c + w.size ≤ Z →
      (iter (szBody x d).run κ m s).val.reg d = ((c + min m w.size : ℕ) : ℤ) ∧
      (∀ r, r ≠ x → r ≠ d → (iter (szBody x d).run κ m s).val.reg r = s.reg r) ∧
      (iter (szBody x d).run κ m s).cost ≤ m * (κ + 40 * (Z + 3) ^ 2)
  | 0, s, w, c, _, hc, _, _ => ⟨by simp [iter, hc], fun _ _ _ => rfl, by simp [iter]⟩
  | m + 1, s, w, c, hw, hc, hwZ, hcZ => by
    have h2 : (2 : ℤ).natAbs < 2 ^ Z := lt_of_lt_of_le (by decide) (two_le_pow hZ)
    have h1 : (1 : ℤ).natAbs < 2 ^ Z := lt_of_lt_of_le (by decide) (two_le_pow hZ)
    by_cases hw0 : w = 0
    · subst hw0
      have e0 : (szBody x d).run s = ⟨s, acc x 0 + 1⟩ := by
        have hv : ¬ (Arg.reg x).val s ≠ 0 := by simp [Arg.val, hw]
        rw [szBody, run_ite_neg _ _ _ _ hv]; simp [Arg.cost, hw]
      obtain ⟨i1, i2, i3⟩ := sz_iter x d Z hZ hxd hx hd κ m s 0 c hw hc hwZ hcZ
      refine ⟨?_, fun r hr1 hr2 => ?_, ?_⟩
      · rw [iter_succ_val, e0]; simpa using i1
      · rw [iter_succ_val, e0]; exact i2 r hr1 hr2
      · rw [iter_succ_cost, e0]
        have : acc x 0 ≤ 2 * Z + 1 := accZ hx (by simp)
        simp only at i3 ⊢
        have : 2 * Z + 2 ≤ 40 * (Z + 3) ^ 2 := by nlinarith
        rw [Nat.succ_mul]; omega
    · have hsz : w.size = (w / 2).size + 1 := Gen.size_eq_div_two hw0
      set s1 := s.setReg x ((w / 2 : ℕ) : ℤ) with hs1
      set s2 := s1.setReg d ((c + 1 : ℕ) : ℤ) with hs2
      have hv : (Arg.reg x).val s ≠ 0 := by simp [Arg.val, hw]; omega
      have e1 : ((Prog.ins (.op .div (.reg x) (.reg x) (.imm 2))).run s).val = s1 := by
        rw [run_opRI, hw]; simp only [Op.app]; rw [hs1]; push_cast; rfl
      have c1 : ((Prog.ins (.op .div (.reg x) (.reg x) (.imm 2))).run s).cost ≤ opc Z := by
        refine opRI_cost hx hx (by rw [hw]; exact natAbs_lt hwZ) h2 ?_
        rw [hw]; show ((w : ℤ) / 2).natAbs < _
        rw [show ((w : ℤ) / 2) = ((w / 2 : ℕ) : ℤ) by push_cast; rfl]
        exact natAbs_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hwZ)
      have hcd : s1.reg d = c := by rw [hs1, setReg_ne _ _ (Ne.symm hxd), hc]
      have e2 : ((Prog.ins (.op .add (.reg d) (.reg d) (.imm 1))).run s1).val = s2 := by
        rw [run_opRI, hcd]; simp only [Op.app]; rw [hs2]; push_cast; rfl
      have hcZ' : c + 1 < 2 ^ Z := lt_of_le_of_lt (by omega) (lt_two_pow_self' Z)
      have c2 : ((Prog.ins (.op .add (.reg d) (.reg d) (.imm 1))).run s1).cost ≤ opc Z := by
        refine opRI_cost hd hd (by rw [hcd]; exact natAbs_lt (by omega)) h1 ?_
        rw [hcd]; show ((c : ℤ) + 1).natAbs < _
        rw [show ((c : ℤ) + 1) = ((c + 1 : ℕ) : ℤ) by push_cast; rfl]
        exact natAbs_lt hcZ'
      have eB : (szBody x d).run s = ⟨s2, acc x (s.reg x) + 1 +
          (((Prog.ins (.op .div (.reg x) (.reg x) (.imm 2))).run s).cost +
            ((Prog.ins (.op .add (.reg d) (.reg d) (.imm 1))).run s1).cost)⟩ := by
        rw [szBody, run_ite_pos _ _ _ _ hv]
        simp only [Arg.cost, run_seq_val, run_seq_cost, e1, e2]
      have hw2 : s2.reg x = ((w / 2 : ℕ) : ℤ) := by rw [hs2, setReg_ne _ _ hxd, hs1]; simp
      have hc2 : s2.reg d = ((c + 1 : ℕ) : ℤ) := by rw [hs2]; simp
      obtain ⟨i1, i2, i3⟩ := sz_iter x d Z hZ hxd hx hd κ m s2 (w / 2) (c + 1) hw2 hc2
        (lt_of_le_of_lt (Nat.div_le_self _ _) hwZ) (by omega)
      refine ⟨?_, fun r hr1 hr2 => ?_, ?_⟩
      · rw [iter_succ_val, eB]; simp only; rw [i1]; congr 1; rw [hsz]; omega
      · rw [iter_succ_val, eB]; simp only; rw [i2 r hr1 hr2, hs2, setReg_ne _ _ hr2, hs1, setReg_ne _ _ hr1]
      · rw [iter_succ_cost, eB]; simp only
        have a0 : acc x (s.reg x) ≤ 2 * Z + 1 := accZ hx (by rw [hw]; exact natAbs_lt hwZ)
        have a1 := opc_le Z
        have : 2 * Z + 2 + 2 * (18 * (Z + 3) ^ 2) ≤ 40 * (Z + 3) ^ 2 := by nlinarith
        rw [Nat.succ_mul]; omega

/-- The bit length of `reg x` into `reg d` (destroys `reg x`), `reg zr` iterations. -/
def sizeLoop (zr x d : ℕ) : Prog := .seq (.ins (.mov (.reg d) (.imm 0))) (.rep (.reg zr) (szBody x d))

theorem sizeLoop_spec {zr x d Z : ℕ} (hZ : 2 ≤ Z) (hxd : x ≠ d) (hzd : zr ≠ d) (hx : x < 2 ^ Z)
    (hd : d < 2 ^ Z) (hzr : zr < 2 ^ Z) {s : St} {w : ℕ} (hw : s.reg x = w) (hz : s.reg zr = Z)
    (hwZ : w < 2 ^ Z) :
    ((sizeLoop zr x d).run s).val.reg d = (w.size : ℤ) ∧
      (∀ r, r ≠ x → r ≠ d → ((sizeLoop zr x d).run s).val.reg r = s.reg r) ∧
      ((sizeLoop zr x d).run s).cost ≤ 45 * (Z + 3) ^ 3 := by
  set s1 := s.setReg d 0 with hs1
  have hzv : (Arg.reg zr).val s1 = (Z : ℤ) := by show s1.reg zr = _; rw [hs1, setReg_ne _ _ hzd, hz]
  have hsz := Nat.size_le.2 hwZ
  obtain ⟨i1, i2, i3⟩ := sz_iter x d Z hZ hxd hx hd (cN Z 1) Z s1 w 0 (by rw [hs1, setReg_ne _ _ hxd, hw])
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
    setReg_ne _ _ hr2], ?_⟩
  simp only
  have a1 : acc d 0 ≤ 2 * Z + 1 := accZ hd (by simp)
  have a2 : (Arg.reg zr).cost s1 ≤ 2 * Z + 1 := by
    show acc zr (s1.reg zr) ≤ _
    rw [show s1.reg zr = (Z : ℤ) from hzv]; exact accZ hzr (natAbs_lt (lt_two_pow_self' Z))
  have a3 := cN_le (lt_two_pow_self' Z)
  have a5 : Z * (cN Z 1 + 40 * (Z + 3) ^ 2) ≤ Z * (44 * (Z + 3) ^ 2) := Nat.mul_le_mul le_rfl (by omega)
  rw [show Z * (44 * (Z + 3) ^ 2) = 44 * (Z * (Z + 3) ^ 2) by ring] at a5
  have h0s : (0 : ℤ).natAbs.size = 0 := by decide
  rw [h0s]
  obtain ⟨f1, f2⟩ := cube_facts Z
  omega

/-! ### The compiler -/

/-- The comparison as a machine operation (`1` for true). -/
def cmpOp : Cmp → Op
  | .lt => .lt
  | .le => .le
  | .eq => .eq

theorem cmpOp_app (c : Cmp) (x y : ℕ) :
    (cmpOp c).app (x : ℤ) (y : ℤ) = if c.test x y then 1 else 0 := by
  cases c <;> simp [cmpOp, Op.app, Cmp.test]

/-- **The machine program of an expression**: atoms in registers `ra + i` (`i < na`), the bound `Z` in
register `zr`, the value into register `d`, scratch from `d + 1`. -/
def code (ra na zr : ℕ) : AE → ℕ → Prog
  | .lit k, d => .ins (.mov (.reg d) (.imm k))
  | .atom i, d => if i < na then .ins (.mov (.reg d) (.reg (ra + i))) else .ins (.mov (.reg d) (.imm 0))
  | .add a b, d => .seq (code ra na zr a d) (.seq (code ra na zr b (d + 1))
      (.ins (.op .add (.reg d) (.reg d) (.reg (d + 1)))))
  | .sub a b, d => .seq (code ra na zr a d) (.seq (code ra na zr b (d + 1))
      (.ins (.op .monus (.reg d) (.reg d) (.reg (d + 1)))))
  | .mul a b, d => .seq (code ra na zr a d) (.seq (code ra na zr b (d + 1))
      (.ins (.op .mul (.reg d) (.reg d) (.reg (d + 1)))))
  | .div a b, d => .seq (code ra na zr a d) (.seq (code ra na zr b (d + 1))
      (.ins (.op .div (.reg d) (.reg d) (.reg (d + 1)))))
  | .mod a b, d => .seq (code ra na zr a d) (.seq (code ra na zr b (d + 1))
      (.ins (.op .mod (.reg d) (.reg d) (.reg (d + 1)))))
  | .min a b, d => .seq (code ra na zr a d) (.seq (code ra na zr b (d + 1))
      (.seq (.ins (.op .lt (.reg (d + 2)) (.reg (d + 1)) (.reg d)))
        (.ite (.reg (d + 2)) (.ins (.mov (.reg d) (.reg (d + 1)))) .skip)))
  | .max a b, d => .seq (code ra na zr a d) (.seq (code ra na zr b (d + 1))
      (.seq (.ins (.op .lt (.reg (d + 2)) (.reg d) (.reg (d + 1))))
        (.ite (.reg (d + 2)) (.ins (.mov (.reg d) (.reg (d + 1)))) .skip)))
  | .pw2 e, d => .seq (code ra na zr e (d + 1)) (.seq (.ins (.mov (.reg (d + 2)) (.imm 2)))
      (powLoop d (d + 2) (d + 1)))
  | .pw4 e, d => .seq (code ra na zr e (d + 1)) (.seq (.ins (.mov (.reg (d + 2)) (.imm 2)))
      (.seq (powLoop d (d + 2) (d + 1)) (.ins (.op .mul (.reg d) (.reg d) (.reg d)))))
  | .pow a b, d => .seq (code ra na zr a (d + 1)) (.seq (code ra na zr b (d + 2)) (powLoop d (d + 1) (d + 2)))
  | .size e, d => .seq (code ra na zr e (d + 1)) (sizeLoop zr (d + 1) d)
  | .clog e, d => .seq (code ra na zr e (d + 1))
      (.seq (.ins (.op .monus (.reg (d + 1)) (.reg (d + 1)) (.imm 1))) (sizeLoop zr (d + 1) d))
  | .ite c x y a b, d => .seq (code ra na zr x (d + 1)) (.seq (code ra na zr y (d + 2))
      (.seq (.ins (.op (cmpOp c) (.reg (d + 3)) (.reg (d + 1)) (.reg (d + 2))))
        (.ite (.reg (d + 3)) (code ra na zr a d) (code ra na zr b d))))

/-- The atoms in their registers and the bound in its register. -/
def Good (as : List ℕ) (ra zr Z : ℕ) (s : St) : Prop :=
  (∀ i < as.length, s.reg (ra + i) = (as.getD i 0 : ℤ)) ∧ s.reg zr = (Z : ℤ)

theorem Good.of_agree {as : List ℕ} {ra zr Z d : ℕ} {s t : St} (h : Good as ra zr Z s)
    (hd : ra + as.length ≤ d) (hz : zr < d) (ht : ∀ r < d, t.reg r = s.reg r) : Good as ra zr Z t :=
  ⟨fun i hi => by rw [ht _ (by omega)]; exact h.1 i hi, by rw [ht _ hz]; exact h.2⟩

/-- The specification of the program of an expression at register `d`. -/
def Spec (P : Prog) (d v T : ℕ) (s : St) : Prop :=
  (P.run s).val.reg d = (v : ℤ) ∧ (∀ r < d, (P.run s).val.reg r = s.reg r) ∧ (P.run s).cost ≤ T

theorem Spec.mono {P : Prog} {d v T T' : ℕ} {s : St} (h : Spec P d v T s) (hT : T ≤ T') : Spec P d v T' s :=
  ⟨h.1, h.2.1, h.2.2.trans hT⟩

/-- **Two operands and one operation.** -/
theorem bin_spec (o : Op) {A B : Prog} {d Z va vb vz TA TB : ℕ} {s : St}
    (hA : Spec A d va TA s) (hB : ∀ t : St, (∀ r < d, t.reg r = s.reg r) → Spec B (d + 1) vb TB t)
    (hz : o.app (va : ℤ) (vb : ℤ) = (vz : ℤ)) (hd : d + 1 < 2 ^ Z) (hva : va < 2 ^ Z) (hvb : vb < 2 ^ Z)
    (hvz : vz < 2 ^ Z) :
    Spec (.seq A (.seq B (.ins (.op o (.reg d) (.reg d) (.reg (d + 1)))))) d vz (TA + TB + opc Z) s := by
  obtain ⟨a1, a2, a3⟩ := hA
  obtain ⟨b1, b2, b3⟩ := hB _ a2
  have bd : (B.run (A.run s).val).val.reg d = va := by rw [b2 d (by omega), a1]
  refine ⟨?_, fun r hr => ?_, ?_⟩
  · simp only [run_seq_val, run_opRR, bd, b1, hz, setReg_same]
  · simp only [run_seq_val, run_opRR]
    rw [setReg_ne _ _ (by omega), b2 r (by omega), a2 r hr]
  · simp only [run_seq_cost]
    have := opRR_cost (o := o) (s := (B.run (A.run s).val).val) (by omega : d < 2 ^ Z) (by omega : d < 2 ^ Z) hd
      (by rw [bd]; exact natAbs_lt hva) (by rw [b1]; exact natAbs_lt hvb) (by rw [bd, b1, hz]; exact natAbs_lt hvz)
    omega

theorem ops_pos_lt {a b : ℕ} : a ≤ a + b := Nat.le_add_right a b

set_option maxHeartbeats 1600000 in
/-- **The program of an expression computes its value**, keeps the registers below `d`, and costs at most
`(4 ops + 1) opM Z`. -/
theorem code_spec (as : List ℕ) (ra zr Z : ℕ) (hZ : 2 ≤ Z) :
    ∀ (e : AE) (d : ℕ) (s : St), ra + as.length ≤ d → zr < d → d + 4 * e.ops + 4 < 2 ^ Z →
      Good as ra zr Z s → e.Lt as Z →
      Spec (code ra as.length zr e d) d (e.eval as) ((4 * e.ops + 1) * opM Z) s
  | .lit k, d, s, _, _, hdZ, _, hL => by
    have hk : k < 2 ^ Z := hL
    refine ⟨by simp [code, run_movI, eval], fun r hr => by simp only [code, run_movI]; rw [setReg_ne _ _ (by omega)],
      ?_⟩
    simp only [code, run_movI, ops]
    have := accZ (x := (k : ℤ)) (by omega : d < 2 ^ Z) (natAbs_lt hk)
    have := Nat.size_le.2 (show (k : ℤ).natAbs < 2 ^ Z from natAbs_lt hk)
    have := small_le_opM Z
    omega
  | .atom i, d, s, hra, _, hdZ, hG, hL => by
    have hv : as.getD i 0 < 2 ^ Z := hL
    by_cases hi : i < as.length
    · have e1 : code ra as.length zr (.atom i) d = .ins (.mov (.reg d) (.reg (ra + i))) := by simp [code, hi]
      rw [e1]
      refine ⟨?_, fun r hr => ?_, ?_⟩
      · rw [run_movR]; simp [hG.1 i hi, eval]
      · rw [run_movR]; dsimp only; rw [setReg_ne _ _ (by omega)]
      · rw [run_movR]; simp only [ops]
        rw [hG.1 i hi]
        have := accZ (x := ((as.getD i 0 : ℕ) : ℤ)) (by omega : d < 2 ^ Z) (natAbs_lt hv)
        have := accZ (x := ((as.getD i 0 : ℕ) : ℤ)) (by omega : ra + i < 2 ^ Z) (natAbs_lt hv)
        have := small_le_opM Z
        omega
    · have e1 : code ra as.length zr (.atom i) d = .ins (.mov (.reg d) (.imm 0)) := by simp [code, hi]
      have e2 : as.getD i 0 = 0 := List.getD_eq_default _ _ (by omega)
      rw [e1]
      refine ⟨?_, fun r hr => ?_, ?_⟩
      · rw [run_movI]; show (s.setReg d (0 : ℤ)).reg d = ((as.getD i 0 : ℕ) : ℤ); rw [e2, setReg_same]; rfl
      · rw [run_movI]; dsimp only; rw [setReg_ne _ _ (by omega)]
      · rw [run_movI]; simp only [ops]
        have := accZ (x := (0 : ℤ)) (by omega : d < 2 ^ Z) (by simp)
        have h0 : (0 : ℤ).natAbs.size = 0 := by decide
        rw [h0]
        have := small_le_opM Z
        omega
  | .add a b, d, s, hra, hzr, hdZ, hG, hL => by
    have ia := code_spec as ra zr Z hZ a d s hra hzr (by simp only [ops] at hdZ; omega) hG hL.1
    have ib : ∀ t : St, (∀ r < d, t.reg r = s.reg r) → Spec (code ra as.length zr b (d + 1)) (d + 1)
        (b.eval as) ((4 * b.ops + 1) * opM Z) t := fun t ht =>
      code_spec as ra zr Z hZ b (d + 1) t (by omega) (by omega) (by simp only [ops] at hdZ; omega)
        (hG.of_agree hra hzr ht) hL.2.1
    have := bin_spec .add ia ib (vz := a.eval as + b.eval as) (by simp [Op.app]) (by simp only [ops] at hdZ; omega)
      (lt_of_Lt hZ a hL.1) (lt_of_Lt hZ b hL.2.1) hL.2.2
    refine this.mono ?_
    simp only [ops]; have := opc_le Z; have := node_le_opM Z
    nlinarith
  | .sub a b, d, s, hra, hzr, hdZ, hG, hL => by
    have ia := code_spec as ra zr Z hZ a d s hra hzr (by simp only [ops] at hdZ; omega) hG hL.1
    have ib : ∀ t : St, (∀ r < d, t.reg r = s.reg r) → Spec (code ra as.length zr b (d + 1)) (d + 1)
        (b.eval as) ((4 * b.ops + 1) * opM Z) t := fun t ht =>
      code_spec as ra zr Z hZ b (d + 1) t (by omega) (by omega) (by simp only [ops] at hdZ; omega)
        (hG.of_agree hra hzr ht) hL.2
    have := bin_spec .monus ia ib (vz := a.eval as - b.eval as) (by simp [Op.app]; omega)
      (by simp only [ops] at hdZ; omega) (lt_of_Lt hZ a hL.1) (lt_of_Lt hZ b hL.2)
      (lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_Lt hZ a hL.1))
    refine this.mono ?_
    simp only [ops]; have := opc_le Z; have := node_le_opM Z
    nlinarith
  | .mul a b, d, s, hra, hzr, hdZ, hG, hL => by
    have ia := code_spec as ra zr Z hZ a d s hra hzr (by simp only [ops] at hdZ; omega) hG hL.1
    have ib : ∀ t : St, (∀ r < d, t.reg r = s.reg r) → Spec (code ra as.length zr b (d + 1)) (d + 1)
        (b.eval as) ((4 * b.ops + 1) * opM Z) t := fun t ht =>
      code_spec as ra zr Z hZ b (d + 1) t (by omega) (by omega) (by simp only [ops] at hdZ; omega)
        (hG.of_agree hra hzr ht) hL.2.1
    have := bin_spec .mul ia ib (vz := a.eval as * b.eval as) (by simp [Op.app]) (by simp only [ops] at hdZ; omega)
      (lt_of_Lt hZ a hL.1) (lt_of_Lt hZ b hL.2.1) hL.2.2
    refine this.mono ?_
    simp only [ops]; have := opc_le Z; have := node_le_opM Z
    nlinarith
  | .div a b, d, s, hra, hzr, hdZ, hG, hL => by
    have ia := code_spec as ra zr Z hZ a d s hra hzr (by simp only [ops] at hdZ; omega) hG hL.1
    have ib : ∀ t : St, (∀ r < d, t.reg r = s.reg r) → Spec (code ra as.length zr b (d + 1)) (d + 1)
        (b.eval as) ((4 * b.ops + 1) * opM Z) t := fun t ht =>
      code_spec as ra zr Z hZ b (d + 1) t (by omega) (by omega) (by simp only [ops] at hdZ; omega)
        (hG.of_agree hra hzr ht) hL.2
    have := bin_spec .div ia ib (vz := a.eval as / b.eval as) (by simp [Op.app])
      (by simp only [ops] at hdZ; omega) (lt_of_Lt hZ a hL.1) (lt_of_Lt hZ b hL.2)
      (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_Lt hZ a hL.1))
    refine this.mono ?_
    simp only [ops]; have := opc_le Z; have := node_le_opM Z
    nlinarith
  | .mod a b, d, s, hra, hzr, hdZ, hG, hL => by
    have ia := code_spec as ra zr Z hZ a d s hra hzr (by simp only [ops] at hdZ; omega) hG hL.1
    have ib : ∀ t : St, (∀ r < d, t.reg r = s.reg r) → Spec (code ra as.length zr b (d + 1)) (d + 1)
        (b.eval as) ((4 * b.ops + 1) * opM Z) t := fun t ht =>
      code_spec as ra zr Z hZ b (d + 1) t (by omega) (by omega) (by simp only [ops] at hdZ; omega)
        (hG.of_agree hra hzr ht) hL.2
    have := bin_spec .mod ia ib (vz := a.eval as % b.eval as) (by simp [Op.app])
      (by simp only [ops] at hdZ; omega) (lt_of_Lt hZ a hL.1) (lt_of_Lt hZ b hL.2)
      (lt_of_le_of_lt (Nat.mod_le _ _) (lt_of_Lt hZ a hL.1))
    refine this.mono ?_
    simp only [ops]; have := opc_le Z; have := node_le_opM Z
    nlinarith
  | .min a b, d, s, hra, hzr, hdZ, hG, hL => by
    simp only [ops] at hdZ
    obtain ⟨a1, a2, a3⟩ := code_spec as ra zr Z hZ a d s hra hzr (by omega) hG hL.1
    set s1 := ((code ra as.length zr a d).run s).val
    obtain ⟨b1, b2, b3⟩ := code_spec as ra zr Z hZ b (d + 1) s1 (by omega) (by omega) (by omega)
      (hG.of_agree hra hzr a2) hL.2
    set s2 := ((code ra as.length zr b (d + 1)).run s1).val
    have bd : s2.reg d = (a.eval as : ℤ) := by rw [b2 d (by omega), a1]
    have hva := lt_of_Lt hZ a hL.1
    have hvb := lt_of_Lt hZ b hL.2
    set t := if b.eval as < a.eval as then (1 : ℤ) else 0 with ht
    set s3 := s2.setReg (d + 2) t
    have e3 : ((Prog.ins (.op .lt (.reg (d + 2)) (.reg (d + 1)) (.reg d))).run s2).val = s3 := by
      rw [run_opRR, b1, bd]; simp [Op.app, s3, ht]
    have c3 : ((Prog.ins (.op .lt (.reg (d + 2)) (.reg (d + 1)) (.reg d))).run s2).cost ≤ opc Z :=
      opRR_cost (by omega) (by omega) (by omega) (by rw [b1]; exact natAbs_lt hvb)
        (by rw [bd]; exact natAbs_lt hva) (by rw [b1, bd]; simp only [Op.app]; exact natAbs_ite_lt hZ _)
    have s3d : s3.reg d = (a.eval as : ℤ) := by simp only [s3]; rw [setReg_ne _ _ (by omega), bd]
    have s3d1 : s3.reg (d + 1) = (b.eval as : ℤ) := by simp only [s3]; rw [setReg_ne _ _ (by omega), b1]
    have s3t : s3.reg (d + 2) = t := by simp [s3]
    have hrun : ((code ra as.length zr (.min a b) d).run s) =
        ⟨((Prog.ite (.reg (d + 2)) (.ins (.mov (.reg d) (.reg (d + 1)))) .skip).run s3).val,
          ((code ra as.length zr a d).run s).cost + (((code ra as.length zr b (d + 1)).run s1).cost +
            (((Prog.ins (.op .lt (.reg (d + 2)) (.reg (d + 1)) (.reg d))).run s2).cost +
              ((Prog.ite (.reg (d + 2)) (.ins (.mov (.reg d) (.reg (d + 1)))) .skip).run s3).cost))⟩ := by
      simp only [code, Prog.run]; rw [← e3]; rfl
    unfold Spec; rw [hrun]
    by_cases hlt : b.eval as < a.eval as
    · have htv : (Arg.reg (d + 2)).val s3 ≠ 0 := by simp [Arg.val, s3t, ht, hlt]
      rw [run_ite_pos _ _ _ _ htv]
      refine ⟨?_, fun r hr => ?_, ?_⟩
      · simp only [run_movR, setReg_same, s3d1, eval]; congr 1; omega
      · simp only [run_movR]; rw [setReg_ne _ _ (by omega)]; simp only [s3]
        rw [setReg_ne _ _ (by omega), b2 r (by omega), a2 r hr]
      · simp only [run_movR, Arg.cost, ops]
        rw [s3t, s3d1]
        have := accZ (x := t) (by omega : d + 2 < 2 ^ Z) (by rw [ht]; exact natAbs_ite_lt hZ _)
        have := accZ (x := (b.eval as : ℤ)) (by omega : d + 1 < 2 ^ Z) (natAbs_lt hvb)
        have := accZ (x := (b.eval as : ℤ)) (by omega : d < 2 ^ Z) (natAbs_lt hvb)
        have := opc_le Z; have := node_le_opM Z
        nlinarith
    · have htv : ¬ (Arg.reg (d + 2)).val s3 ≠ 0 := by simp [Arg.val, s3t, ht, hlt]
      rw [run_ite_neg _ _ _ _ htv]
      refine ⟨?_, fun r hr => ?_, ?_⟩
      · simp only [run_skip, val_pure, s3d, eval]; congr 1; omega
      · simp only [run_skip, val_pure]; simp only [s3]
        rw [setReg_ne _ _ (by omega), b2 r (by omega), a2 r hr]
      · simp only [run_skip, cost_pure, Arg.cost, ops]
        rw [s3t]
        have := accZ (x := t) (by omega : d + 2 < 2 ^ Z) (by rw [ht]; exact natAbs_ite_lt hZ _)
        have := opc_le Z; have := node_le_opM Z
        nlinarith
  | .max a b, d, s, hra, hzr, hdZ, hG, hL => by
    simp only [ops] at hdZ
    obtain ⟨a1, a2, a3⟩ := code_spec as ra zr Z hZ a d s hra hzr (by omega) hG hL.1
    set s1 := ((code ra as.length zr a d).run s).val
    obtain ⟨b1, b2, b3⟩ := code_spec as ra zr Z hZ b (d + 1) s1 (by omega) (by omega) (by omega)
      (hG.of_agree hra hzr a2) hL.2
    set s2 := ((code ra as.length zr b (d + 1)).run s1).val
    have bd : s2.reg d = (a.eval as : ℤ) := by rw [b2 d (by omega), a1]
    have hva := lt_of_Lt hZ a hL.1
    have hvb := lt_of_Lt hZ b hL.2
    set t := if a.eval as < b.eval as then (1 : ℤ) else 0 with ht
    set s3 := s2.setReg (d + 2) t
    have e3 : ((Prog.ins (.op .lt (.reg (d + 2)) (.reg d) (.reg (d + 1)))).run s2).val = s3 := by
      rw [run_opRR, b1, bd]; simp [Op.app, s3, ht]
    have c3 : ((Prog.ins (.op .lt (.reg (d + 2)) (.reg d) (.reg (d + 1)))).run s2).cost ≤ opc Z :=
      opRR_cost (by omega) (by omega) (by omega) (by rw [bd]; exact natAbs_lt hva)
        (by rw [b1]; exact natAbs_lt hvb) (by rw [b1, bd]; simp only [Op.app]; exact natAbs_ite_lt hZ _)
    have s3d : s3.reg d = (a.eval as : ℤ) := by simp only [s3]; rw [setReg_ne _ _ (by omega), bd]
    have s3d1 : s3.reg (d + 1) = (b.eval as : ℤ) := by simp only [s3]; rw [setReg_ne _ _ (by omega), b1]
    have s3t : s3.reg (d + 2) = t := by simp [s3]
    have hrun : ((code ra as.length zr (.max a b) d).run s) =
        ⟨((Prog.ite (.reg (d + 2)) (.ins (.mov (.reg d) (.reg (d + 1)))) .skip).run s3).val,
          ((code ra as.length zr a d).run s).cost + (((code ra as.length zr b (d + 1)).run s1).cost +
            (((Prog.ins (.op .lt (.reg (d + 2)) (.reg d) (.reg (d + 1)))).run s2).cost +
              ((Prog.ite (.reg (d + 2)) (.ins (.mov (.reg d) (.reg (d + 1)))) .skip).run s3).cost))⟩ := by
      simp only [code, Prog.run]; rw [← e3]; rfl
    unfold Spec; rw [hrun]
    by_cases hlt : a.eval as < b.eval as
    · have htv : (Arg.reg (d + 2)).val s3 ≠ 0 := by simp [Arg.val, s3t, ht, hlt]
      rw [run_ite_pos _ _ _ _ htv]
      refine ⟨?_, fun r hr => ?_, ?_⟩
      · simp only [run_movR, setReg_same, s3d1, eval]; congr 1; omega
      · simp only [run_movR]; rw [setReg_ne _ _ (by omega)]; simp only [s3]
        rw [setReg_ne _ _ (by omega), b2 r (by omega), a2 r hr]
      · simp only [run_movR, Arg.cost, ops]
        rw [s3t, s3d1]
        have := accZ (x := t) (by omega : d + 2 < 2 ^ Z) (by rw [ht]; exact natAbs_ite_lt hZ _)
        have := accZ (x := (b.eval as : ℤ)) (by omega : d + 1 < 2 ^ Z) (natAbs_lt hvb)
        have := accZ (x := (b.eval as : ℤ)) (by omega : d < 2 ^ Z) (natAbs_lt hvb)
        have := opc_le Z; have := node_le_opM Z
        nlinarith
    · have htv : ¬ (Arg.reg (d + 2)).val s3 ≠ 0 := by simp [Arg.val, s3t, ht, hlt]
      rw [run_ite_neg _ _ _ _ htv]
      refine ⟨?_, fun r hr => ?_, ?_⟩
      · simp only [run_skip, val_pure, s3d, eval]; congr 1; omega
      · simp only [run_skip, val_pure]; simp only [s3]
        rw [setReg_ne _ _ (by omega), b2 r (by omega), a2 r hr]
      · simp only [run_skip, cost_pure, Arg.cost, ops]
        rw [s3t]
        have := accZ (x := t) (by omega : d + 2 < 2 ^ Z) (by rw [ht]; exact natAbs_ite_lt hZ _)
        have := opc_le Z; have := node_le_opM Z
        nlinarith
  | .pw2 e, d, s, hra, hzr, hdZ, hG, hL => by
    simp only [ops] at hdZ
    obtain ⟨a1, a2, a3⟩ := code_spec as ra zr Z hZ e (d + 1) s (by omega) (by omega) (by omega) hG hL.1
    set s1 := ((code ra as.length zr e (d + 1)).run s).val
    set s2 := s1.setReg (d + 2) 2
    have hv : e.eval as + 1 < Z := hL.2
    obtain ⟨p1, p2, p3⟩ := powLoop_spec (s := s2) (y := 2) (m := e.eval as) hZ (by omega : d + 2 ≠ d)
      (by omega : d + 1 ≠ d) (by omega) (by omega) (by omega) (by simp [s2])
      (by simp only [s2]; rw [setReg_ne _ _ (by omega), a1]) (by have := two_le_pow hZ; omega) (by omega)
      (Nat.pow_lt_pow_right (by norm_num) (by omega))
    refine ⟨?_, fun r hr => ?_, ?_⟩
    · simp only [code, run_seq_val, run_movI]; exact p1
    · simp only [code, run_seq_val, run_movI]; rw [p2 r (by omega)]; simp only [s2]
      rw [setReg_ne _ _ (by omega), a2 r (by omega)]
    · simp only [code, run_seq_cost, run_movI]
      have := accZ (x := (2 : ℤ)) (by omega : d + 2 < 2 ^ Z) (by have := two_le_pow hZ; simp; omega)
      have h2s : (2 : ℤ).natAbs.size = 2 := by decide
      rw [h2s]
      have := node_le_opM Z
      simp only [ops]; nlinarith
  | .pw4 e, d, s, hra, hzr, hdZ, hG, hL => by
    simp only [ops] at hdZ
    obtain ⟨a1, a2, a3⟩ := code_spec as ra zr Z hZ e (d + 1) s (by omega) (by omega) (by omega) hG hL.1
    set s1 := ((code ra as.length zr e (d + 1)).run s).val
    set s2 := s1.setReg (d + 2) 2
    have hv : 2 * e.eval as + 1 < Z := hL.2
    have h4 : (2 : ℕ) ^ e.eval as * 2 ^ e.eval as < 2 ^ Z := by
      rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h2e : (2 : ℕ) ^ e.eval as < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    obtain ⟨p1, p2, p3⟩ := powLoop_spec (s := s2) (y := 2) (m := e.eval as) hZ (by omega : d + 2 ≠ d)
      (by omega : d + 1 ≠ d) (by omega) (by omega) (by omega) (by simp [s2])
      (by simp only [s2]; rw [setReg_ne _ _ (by omega), a1]) (by have := two_le_pow hZ; omega) (by omega) h2e
    set s3 := ((powLoop d (d + 2) (d + 1)).run s2).val
    have e4 : ((Prog.ins (.op .mul (.reg d) (.reg d) (.reg d))).run s3).val =
        s3.setReg d (((2 ^ e.eval as * 2 ^ e.eval as : ℕ) : ℤ)) := by
      rw [run_opRR, p1]; simp only [Op.app]; push_cast; rfl
    have c4 : ((Prog.ins (.op .mul (.reg d) (.reg d) (.reg d))).run s3).cost ≤ opc Z :=
      opRR_cost (by omega) (by omega) (by omega) (by rw [p1]; exact natAbs_lt h2e)
        (by rw [p1]; exact natAbs_lt h2e)
        (by rw [p1]; simp only [Op.app]; rw [← Nat.cast_mul]; exact natAbs_lt h4)
    have hrun : (code ra as.length zr (.pw4 e) d).run s =
        ⟨((Prog.ins (.op .mul (.reg d) (.reg d) (.reg d))).run s3).val,
          ((code ra as.length zr e (d + 1)).run s).cost + (((2 : ℤ).natAbs.size + 1 + acc (d + 2) 2) +
            (((powLoop d (d + 2) (d + 1)).run s2).cost +
              ((Prog.ins (.op .mul (.reg d) (.reg d) (.reg d))).run s3).cost))⟩ := rfl
    unfold Spec; rw [hrun, e4]
    refine ⟨?_, fun r hr => ?_, ?_⟩
    · simp only [setReg_same, eval]; congr 1; rw [← pow_add, ← two_mul, pow_mul]; norm_num
    · rw [setReg_ne _ _ (by omega)]; simp only [s3]; rw [p2 r (by omega)]; simp only [s2]
      rw [setReg_ne _ _ (by omega), a2 r (by omega)]
    · try dsimp only
      have := accZ (x := (2 : ℤ)) (by omega : d + 2 < 2 ^ Z) (by have := two_le_pow hZ; simp; omega)
      have h2s : (2 : ℤ).natAbs.size = 2 := by decide
      rw [h2s]
      have := opc_le Z; have := node_le_opM Z
      simp only [ops]; nlinarith
  | .pow a b, d, s, hra, hzr, hdZ, hG, hL => by
    simp only [ops] at hdZ
    obtain ⟨a1, a2, a3⟩ := code_spec as ra zr Z hZ a (d + 1) s (by omega) (by omega) (by omega) hG hL.1
    set s1 := ((code ra as.length zr a (d + 1)).run s).val
    obtain ⟨b1, b2, b3⟩ := code_spec as ra zr Z hZ b (d + 2) s1 (by omega) (by omega) (by omega)
      (hG.of_agree hra hzr (fun r hr => a2 r (by omega))) hL.2.1
    set s2 := ((code ra as.length zr b (d + 2)).run s1).val
    obtain ⟨p1, p2, p3⟩ := powLoop_spec (s := s2) (y := a.eval as) (m := b.eval as) hZ (by omega : d + 1 ≠ d)
      (by omega : d + 2 ≠ d) (by omega) (by omega) (by omega) (by rw [b2 (d + 1) (by omega), a1]) b1
      (lt_of_Lt hZ a hL.1) (by have := hL.2.2.1; omega) hL.2.2.2
    refine ⟨?_, fun r hr => ?_, ?_⟩
    · simp only [code, run_seq_val]; exact p1
    · simp only [code, run_seq_val]; rw [p2 r (by omega), b2 r (by omega), a2 r (by omega)]
    · simp only [code, run_seq_cost]
      have := node_le_opM Z
      simp only [ops]; nlinarith
  | .size e, d, s, hra, hzr, hdZ, hG, hL => by
    simp only [ops] at hdZ
    obtain ⟨a1, a2, a3⟩ := code_spec as ra zr Z hZ e (d + 1) s (by omega) (by omega) (by omega) hG hL
    set s1 := ((code ra as.length zr e (d + 1)).run s).val
    obtain ⟨p1, p2, p3⟩ := sizeLoop_spec (s := s1) (w := e.eval as) hZ (by omega : d + 1 ≠ d)
      (by omega : zr ≠ d) (by omega) (by omega) (by omega) a1 (by rw [a2 zr (by omega)]; exact hG.2)
      (lt_of_Lt hZ e hL)
    refine ⟨?_, fun r hr => ?_, ?_⟩
    · simp only [code, run_seq_val]; rw [p1]; rfl
    · simp only [code, run_seq_val]; rw [p2 r (by omega) (by omega), a2 r (by omega)]
    · simp only [code, run_seq_cost]
      have := node_le_opM Z
      simp only [ops]; nlinarith
  | .clog e, d, s, hra, hzr, hdZ, hG, hL => by
    simp only [ops] at hdZ
    obtain ⟨a1, a2, a3⟩ := code_spec as ra zr Z hZ e (d + 1) s (by omega) (by omega) (by omega) hG hL
    set s1 := ((code ra as.length zr e (d + 1)).run s).val
    have hv := lt_of_Lt hZ e hL
    set s2 := s1.setReg (d + 1) ((e.eval as - 1 : ℕ) : ℤ)
    have e2 : ((Prog.ins (.op .monus (.reg (d + 1)) (.reg (d + 1)) (.imm 1))).run s1).val = s2 := by
      rw [run_opRI, a1]; simp only [Op.app, s2]; congr 1; omega
    have c2 : ((Prog.ins (.op .monus (.reg (d + 1)) (.reg (d + 1)) (.imm 1))).run s1).cost ≤ opc Z := by
      refine opRI_cost (by omega) (by omega) (by rw [a1]; exact natAbs_lt hv)
        (by have := two_le_pow hZ; simp; omega) ?_
      rw [a1]; simp only [Op.app]
      rw [show max ((e.eval as : ℤ) - 1) 0 = ((e.eval as - 1 : ℕ) : ℤ) by omega]
      exact natAbs_lt (lt_of_le_of_lt (Nat.sub_le _ _) hv)
    obtain ⟨p1, p2, p3⟩ := sizeLoop_spec (s := s2) (w := e.eval as - 1) hZ (by omega : d + 1 ≠ d)
      (by omega : zr ≠ d) (by omega) (by omega) (by omega) (by simp [s2])
      (by simp only [s2]; rw [setReg_ne _ _ (by omega), a2 zr (by omega)]; exact hG.2)
      (lt_of_le_of_lt (Nat.sub_le _ _) hv)
    refine ⟨?_, fun r hr => ?_, ?_⟩
    · simp only [code, run_seq_val]; rw [e2, p1, eval, clog_eq_size]
    · simp only [code, run_seq_val]; rw [e2, p2 r (by omega) (by omega)]; simp only [s2]
      rw [setReg_ne _ _ (by omega), a2 r (by omega)]
    · simp only [code, run_seq_cost]; rw [e2]
      have := opc_le Z
      have := node_le_opM Z
      simp only [ops]; nlinarith
  | .ite c x y a b, d, s, hra, hzr, hdZ, hG, hL => by
    simp only [ops] at hdZ
    obtain ⟨x1, x2, x3⟩ := code_spec as ra zr Z hZ x (d + 1) s (by omega) (by omega) (by omega) hG hL.1
    set s1 := ((code ra as.length zr x (d + 1)).run s).val
    obtain ⟨y1, y2, y3⟩ := code_spec as ra zr Z hZ y (d + 2) s1 (by omega) (by omega) (by omega)
      (hG.of_agree hra hzr (fun r hr => x2 r (by omega))) hL.2.1
    set s2 := ((code ra as.length zr y (d + 2)).run s1).val
    have hvx := lt_of_Lt hZ x hL.1
    have hvy := lt_of_Lt hZ y hL.2.1
    have s2x : s2.reg (d + 1) = (x.eval as : ℤ) := by rw [y2 (d + 1) (by omega), x1]
    set t : ℤ := if c.test (x.eval as) (y.eval as) then 1 else 0 with ht
    set s3 := s2.setReg (d + 3) t
    have e3 : ((Prog.ins (.op (cmpOp c) (.reg (d + 3)) (.reg (d + 1)) (.reg (d + 2)))).run s2).val = s3 := by
      rw [run_opRR, s2x, y1, cmpOp_app]
    have htZ : t.natAbs < 2 ^ Z := by
      rw [ht]; exact natAbs_ite_lt hZ _
    have c3 : ((Prog.ins (.op (cmpOp c) (.reg (d + 3)) (.reg (d + 1)) (.reg (d + 2)))).run s2).cost ≤ opc Z :=
      opRR_cost (by omega) (by omega) (by omega) (by rw [s2x]; exact natAbs_lt hvx)
        (by rw [y1]; exact natAbs_lt hvy) (by rw [s2x, y1, cmpOp_app]; exact htZ)
    have hG3 : Good as ra zr Z s3 := hG.of_agree hra hzr (fun r hr => by
      simp only [s3]; rw [setReg_ne _ _ (by omega), y2 r (by omega), x2 r (by omega)])
    have hrun : ((code ra as.length zr (.ite c x y a b) d).run s) =
        ⟨((Prog.ite (.reg (d + 3)) (code ra as.length zr a d) (code ra as.length zr b d)).run s3).val,
          ((code ra as.length zr x (d + 1)).run s).cost + (((code ra as.length zr y (d + 2)).run s1).cost +
            (((Prog.ins (.op (cmpOp c) (.reg (d + 3)) (.reg (d + 1)) (.reg (d + 2)))).run s2).cost +
              ((Prog.ite (.reg (d + 3)) (code ra as.length zr a d) (code ra as.length zr b d)).run s3).cost))⟩ := by
      simp only [code, Prog.run]; rw [← e3]; rfl
    unfold Spec; rw [hrun]
    have s3t : s3.reg (d + 3) = t := by simp [s3]
    have hagree : ∀ r < d, s3.reg r = s.reg r := fun r hr => by
      simp only [s3]; rw [setReg_ne _ _ (by omega), y2 r (by omega), x2 r (by omega)]
    have hacc : (Arg.reg (d + 3)).cost s3 ≤ 2 * Z + 1 := by
      show acc (d + 3) (s3.reg (d + 3)) ≤ _; rw [s3t]; exact accZ (by omega) htZ
    have := opc_le Z; have := node_le_opM Z
    by_cases hc : c.test (x.eval as) (y.eval as) = true
    · have htv : (Arg.reg (d + 3)).val s3 ≠ 0 := by simp [Arg.val, s3t, ht, hc]
      rw [run_ite_pos _ _ _ _ htv]
      obtain ⟨a1, a2, a3⟩ := code_spec as ra zr Z hZ a d s3 hra hzr (by omega) hG3 hL.2.2.1
      refine ⟨?_, fun r hr => ?_, ?_⟩
      · simp only; rw [a1, eval, selN_eq, Cmp.sel, hc]; rfl
      · simp only; rw [a2 r hr, hagree r hr]
      · simp only [ops]; nlinarith
    · have htv : ¬ (Arg.reg (d + 3)).val s3 ≠ 0 := by simp [Arg.val, s3t, ht, hc]
      rw [run_ite_neg _ _ _ _ htv]
      obtain ⟨a1, a2, a3⟩ := code_spec as ra zr Z hZ b d s3 hra hzr (by omega) hG3 hL.2.2.2
      refine ⟨?_, fun r hr => ?_, ?_⟩
      · simp only; rw [a1, eval, selN_eq, Cmp.sel]; simp only [Bool.not_eq_true] at hc; rw [hc]; rfl
      · simp only; rw [a2 r hr, hagree r hr]
      · simp only [ops]; nlinarith

/-! ### No array writes, no tape bits -/

/-- A program without `emit`. -/
def noEmit : Prog → Bool
  | .ins (.emit _ _) => false
  | .ins _ => true
  | .skip => true
  | .seq p q => noEmit p && noEmit q
  | .ite _ p q => noEmit p && noEmit q
  | .rep _ p => noEmit p

theorem iter_out_eq (f : St → Cnt St) (c : ℕ) (h : ∀ s, (f s).val.out = s.out) :
    ∀ m s, (iter f c m s).val.out = s.out
  | 0, _ => rfl
  | m + 1, s => by rw [iter_succ_val, iter_out_eq f c h m, h]

theorem out_of_noEmit : ∀ (P : Prog), noEmit P = true → ∀ s, (P.run s).val.out = s.out
  | .ins (.mov d x), _, s => by cases d <;> rfl
  | .ins (.op o d x y), _, s => by cases d <;> rfl
  | .ins (.emit _ _), h, _ => by simp [noEmit] at h
  | .skip, _, _ => rfl
  | .seq p q, h, s => by
    simp only [noEmit, Bool.and_eq_true] at h
    rw [run_seq_val, out_of_noEmit q h.2, out_of_noEmit p h.1]
  | .ite c p q, h, s => by
    simp only [noEmit, Bool.and_eq_true] at h
    by_cases hc : c.val s ≠ 0
    · rw [run_ite_pos c p q s hc]; exact out_of_noEmit p h.1 s
    · rw [run_ite_neg c p q s hc]; exact out_of_noEmit q h.2 s
  | .rep k p, h, s => by
    rw [run_rep_val]; exact iter_out_eq p.run _ (out_of_noEmit p h) _ s

/-- No destination is an array cell. -/
def noWA : Prog → Bool
  | .ins (.mov (.idx _ _) _) => false
  | .ins (.op _ (.idx _ _) _ _) => false
  | .ins _ => true
  | .skip => true
  | .seq p q => noWA p && noWA q
  | .ite _ p q => noWA p && noWA q
  | .rep _ p => noWA p

theorem iter_arr_eq (f : St → Cnt St) (c : ℕ) (h : ∀ s, (f s).val.arr = s.arr) :
    ∀ m s, (iter f c m s).val.arr = s.arr
  | 0, _ => rfl
  | m + 1, s => by rw [iter_succ_val, iter_arr_eq f c h m, h]

theorem arr_of_noWA : ∀ (P : Prog), noWA P = true → ∀ s, (P.run s).val.arr = s.arr
  | .ins (.mov (.reg _) _), _, _ => rfl
  | .ins (.mov (.idx _ _) _), h, _ => by simp [noWA] at h
  | .ins (.op _ (.reg _) _ _), _, _ => rfl
  | .ins (.op _ (.idx _ _) _ _), h, _ => by simp [noWA] at h
  | .ins (.emit _ _), _, _ => rfl
  | .skip, _, _ => rfl
  | .seq p q, h, s => by
    simp only [noWA, Bool.and_eq_true] at h
    rw [run_seq_val, arr_of_noWA q h.2, arr_of_noWA p h.1]
  | .ite c p q, h, s => by
    simp only [noWA, Bool.and_eq_true] at h
    by_cases hc : c.val s ≠ 0
    · rw [run_ite_pos c p q s hc]; exact arr_of_noWA p h.1 s
    · rw [run_ite_neg c p q s hc]; exact arr_of_noWA q h.2 s
  | .rep k p, h, s => by
    rw [run_rep_val]; exact iter_arr_eq p.run _ (arr_of_noWA p h) _ s

theorem code_noWA (ra na zr : ℕ) : ∀ (e : AE) (d : ℕ), noWA (code ra na zr e d) = true
  | .lit _, _ => rfl
  | .atom i, d => by unfold code; split <;> rfl
  | .add a b, d => by simp [code, noWA, code_noWA ra na zr a, code_noWA ra na zr b]
  | .sub a b, d => by simp [code, noWA, code_noWA ra na zr a, code_noWA ra na zr b]
  | .mul a b, d => by simp [code, noWA, code_noWA ra na zr a, code_noWA ra na zr b]
  | .div a b, d => by simp [code, noWA, code_noWA ra na zr a, code_noWA ra na zr b]
  | .mod a b, d => by simp [code, noWA, code_noWA ra na zr a, code_noWA ra na zr b]
  | .min a b, d => by simp [code, noWA, code_noWA ra na zr a, code_noWA ra na zr b]
  | .max a b, d => by simp [code, noWA, code_noWA ra na zr a, code_noWA ra na zr b]
  | .pw2 e, d => by simp [code, noWA, code_noWA ra na zr e, powLoop]
  | .pw4 e, d => by simp [code, noWA, code_noWA ra na zr e, powLoop]
  | .pow a b, d => by simp [code, noWA, code_noWA ra na zr a, code_noWA ra na zr b, powLoop]
  | .size e, d => by simp [code, noWA, code_noWA ra na zr e, sizeLoop, szBody]
  | .clog e, d => by simp [code, noWA, code_noWA ra na zr e, sizeLoop, szBody]
  | .ite c x y a b, d => by
    simp [code, noWA, code_noWA ra na zr x, code_noWA ra na zr y, code_noWA ra na zr a,
      code_noWA ra na zr b]

theorem code_noEmit (ra na zr : ℕ) : ∀ (e : AE) (d : ℕ), noEmit (code ra na zr e d) = true
  | .lit _, _ => rfl
  | .atom i, d => by unfold code; split <;> rfl
  | .add a b, d => by simp [code, noEmit, code_noEmit ra na zr a, code_noEmit ra na zr b]
  | .sub a b, d => by simp [code, noEmit, code_noEmit ra na zr a, code_noEmit ra na zr b]
  | .mul a b, d => by simp [code, noEmit, code_noEmit ra na zr a, code_noEmit ra na zr b]
  | .div a b, d => by simp [code, noEmit, code_noEmit ra na zr a, code_noEmit ra na zr b]
  | .mod a b, d => by simp [code, noEmit, code_noEmit ra na zr a, code_noEmit ra na zr b]
  | .min a b, d => by simp [code, noEmit, code_noEmit ra na zr a, code_noEmit ra na zr b]
  | .max a b, d => by simp [code, noEmit, code_noEmit ra na zr a, code_noEmit ra na zr b]
  | .pw2 e, d => by simp [code, noEmit, code_noEmit ra na zr e, powLoop]
  | .pw4 e, d => by simp [code, noEmit, code_noEmit ra na zr e, powLoop]
  | .pow a b, d => by simp [code, noEmit, code_noEmit ra na zr a, code_noEmit ra na zr b, powLoop]
  | .size e, d => by simp [code, noEmit, code_noEmit ra na zr e, sizeLoop, szBody]
  | .clog e, d => by simp [code, noEmit, code_noEmit ra na zr e, sizeLoop, szBody]
  | .ite c x y a b, d => by
    simp [code, noEmit, code_noEmit ra na zr x, code_noEmit ra na zr y, code_noEmit ra na zr a,
      code_noEmit ra na zr b]

end AEMz

end IBC

end LinearQuerySynthesis

