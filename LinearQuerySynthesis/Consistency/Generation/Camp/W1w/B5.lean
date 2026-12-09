import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Blocks

set_option autoImplicit false

/-!
* **`widthStmt: WidthStmt`**: `widthP` computes `v = 3 + ⌈log₂ (x + 4)⌉` from `x` in `rB` into `rV` by a
 loop of `x + 3` halvings (`Nat.clog 2 (x + 4) = (x + 3).size`, `clog_eq_size`), scratch registers `4, 5, 6`,
 within `30 (x + 1) cB Z`;
* **`xorStmt: XorStmt`**: `xorP`, nine `emit`s and one addition, writes
 `serial v [xor (o 0) (o 1), xor x (o 2), xor (x + 1) (o 3)]` (`serial = flatMap gateBits`, `Kill.emit_val`;
 tag `4`, `ProductSerial.fields`) within `40 (v + 1) cB Z`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

namespace W1wB5

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-! ### Arithmetic -/

theorem clog_eq_size (x : ℕ) : Nat.clog 2 (x + 4) = (x + 3).size := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have := Nat.lt_size_self (x + 3)
    omega
  · rw [Nat.size_le]
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (x + 4)
    omega

/-- The bit `[0 < y]`. -/
def posBit (y : ℕ) : ℕ := if 0 < y then 1 else 0

theorem posBit_le (y : ℕ) : posBit y ≤ 1 := by unfold posBit; split <;> omega

/-- One halving removes one bit. -/
theorem size_half (y : ℕ) : (y / 2).size + posBit y = y.size := by
  unfold posBit
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  · simp only [hy, ↓reduceIte]
    have h1 : 0 < y.size := Nat.lt_size.2 (by rw [pow_zero]; omega)
    apply le_antisymm
    · have : (y / 2).size ≤ y.size - 1 := by
        rw [Nat.size_le]
        have h2 := Nat.lt_size_self y
        have h3 : 2 ^ y.size = 2 * 2 ^ (y.size - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
      omega
    · have : y.size ≤ (y / 2).size + 1 := by
        rw [Nat.size_le, pow_succ]
        have := Nat.lt_size_self (y / 2)
        omega
      exact this


theorem size_le' {x Z : ℕ} (h : x < 2 ^ Z) : x.size ≤ Z  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Dense.size_le_of_lt, *]


theorem Z_ge {Z x : ℕ} (h : 4 * (x + 64) < 2 ^ Z) : 9 ≤ Z := by
  by_contra hc
  have : 2 ^ Z ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem big {Z : ℕ} (hZ : 9 ≤ Z) : 2 * Z ≤ 2 ^ Z ∧ 512 ≤ 2 ^ Z := by
  have h := Nat.lt_two_pow_self (n := Z - 1)
  have e : 2 ^ Z = 2 * 2 ^ (Z - 1) := by rw [← pow_succ']; congr 1; omega
  have h9 : 2 ^ 9 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  constructor <;> omega

/-- An access to a register below `2^Z` holding a natural number below `2^Z`. -/
theorem accN {a n Z : ℕ} (ha : a < 2 ^ Z) (hn : n < 2 ^ Z) : acc a (n : ℤ) ≤ 2 * Z + 1 :=
  acc_le' ha (by rw [Int.natAbs_natCast]; exact hn)

theorem cIN {a b Z : ℕ} (ha : a < 2 ^ Z) (hb : b < 2 ^ Z) : cI (a : ℤ) (b : ℤ) ≤ cB Z :=
  cI_le_cB (by rw [Int.natAbs_natCast]; exact ha) (by rw [Int.natAbs_natCast]; exact hb)

/-! ### The width -/

/-- The halving step: `r6 := 0 < r4; r5 := r5 + r6; r4 := r4 / 2`. -/
def halfB : Prog :=
  .seq (.ins (.op .lt (.reg 6) (.imm 0) (.reg 4)))
    (.seq (.ins (.op .add (.reg 5) (.reg 5) (.reg 6))) (.ins (.op .div (.reg 4) (.reg 4) (.imm 2))))

/-- **The width program**: `r4 := rB + 3; r5 := 0`; `r4` halvings; `rV := r5 + 3`. -/
def widthP : Prog :=
  .seq (.ins (.op .add (.reg 4) (.reg 40) (.imm 3)))
    (.seq (.ins (.mov (.reg 5) (.imm 0)))
      (.seq (.rep (.reg 4) halfB) (.ins (.op .add (.reg 41) (.reg 5) (.imm 3)))))

theorem halfB_spec (s : St) (y c Z : ℕ) (h4 : s.reg 4 = y) (h5 : s.reg 5 = c) (hyZ : y < 2 ^ Z)
    (hcZ : c + 1 < 2 ^ Z) (hZ : 9 ≤ Z) :
    (halfB.run s).val = ⟨Function.update (Function.update (Function.update s.reg 6 ((posBit y : ℕ) : ℤ))
        5 ((c + posBit y : ℕ) : ℤ)) 4 ((y / 2 : ℕ) : ℤ), s.arr, s.out⟩ ∧
    (halfB.run s).cost ≤ 6 * cB Z := by
  have e1 : Op.app .lt (0 : ℤ) (y : ℤ) = ((posBit y : ℕ) : ℤ) := by
    unfold posBit; by_cases hy : 0 < y <;> simp [Op.app, hy]
  have e2 : Op.app .add (c : ℤ) ((posBit y : ℕ) : ℤ) = ((c + posBit y : ℕ) : ℤ) := by
    simp only [Op.app]; push_cast; rfl
  have e3 : Op.app .div (y : ℤ) 2 = ((y / 2 : ℕ) : ℤ) := by simp only [Op.app]; push_cast; rfl
  have n0 : Int.natAbs 0 = 0 := rfl
  have n2 : Int.natAbs 2 = 2 := rfl
  have hb := posBit_le y
  have hbig := big hZ
  refine ⟨?_, ?_⟩
  · simp (config := { decide := true }) only [halfB, run_seq_val, run_ins, Ins.run, Arg.val, Dst.put,
      St.setReg, Function.update_apply, h4, h5, ↓reduceIte, e1, e2, e3]
  · simp (config := { decide := true }) only [halfB, run_seq_cost, run_ins, Ins.run, Arg.val,
      Arg.cost, Dst.put, Dst.cost, St.setReg, Function.update_apply, h4, h5, ↓reduceIte, e1, e2, e3, n0, n2]
    have hB := _root_.LinearQuerySynthesis.IBC.W1k.cB_ge Z
    have a1 : acc 4 (y : ℤ) ≤ 2 * Z + 1 := accN (by omega) hyZ
    have a2 : acc 6 ((posBit y : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) (by omega)
    have a3 : acc 5 (c : ℤ) ≤ 2 * Z + 1 := accN (by omega) (by omega)
    have a4 : acc 5 ((c + posBit y : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) (by omega)
    have a5 : acc 4 ((y / 2 : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) (by omega)
    have i1 : cI 0 (y : ℤ) ≤ cB Z := cI_le_cB (by rw [n0]; omega) (by rw [Int.natAbs_natCast]; exact hyZ)
    have i2 : cI (c : ℤ) ((posBit y : ℕ) : ℤ) ≤ cB Z := cIN (by omega) (by omega)
    have i3 : cI (y : ℤ) 2 ≤ cB Z := cI_le_cB (by rw [Int.natAbs_natCast]; exact hyZ) (by rw [n2]; omega)
    have s0 : Nat.size 0 = 0 := Nat.size_zero
    have s2 : Nat.size 2 ≤ Z := _root_.LinearQuerySynthesis.IBC.Kill.lit_size (by omega) (by norm_num)
    omega

/-- The invariant of the halving loop, `m` iterations left. -/
def WInv (s : St) (y₀ m : ℕ) (t : St) : Prop :=
  ∃ y c : ℕ, t.reg 4 = y ∧ t.reg 5 = c ∧ c + y.size = y₀.size ∧ y < 2 ^ m ∧ y ≤ y₀ ∧
    (∀ j, j ≠ 4 → j ≠ 5 → j ≠ 6 → t.reg j = s.reg j) ∧ t.arr = s.arr ∧ t.out = s.out

theorem winv_step (s : St) (y₀ Z : ℕ) (hy₀ : y₀ < 2 ^ Z) (hZ : 9 ≤ Z) :
    ∀ m t, WInv s y₀ (m + 1) t → WInv s y₀ m (halfB.run t).val ∧ (halfB.run t).cost ≤ 6 * cB Z := by
  rintro m t ⟨y, c, h4, h5, hsz, hym, hyy, hr, ha, ho⟩
  have hsy := size_half y
  have hyZ : y < 2 ^ Z := by omega
  have hs0 : y₀.size ≤ Z := size_le' hy₀
  have hZl : Z < 2 ^ Z := Nat.lt_two_pow_self
  have hbig := big hZ
  obtain ⟨v1, c1⟩ := halfB_spec t y c Z h4 h5 hyZ (by omega) hZ
  refine ⟨⟨y / 2, c + posBit y, ?_, ?_, ?_, ?_, ?_, fun j j4 j5 j6 => ?_, ?_, ?_⟩, c1⟩
  · rw [v1]; simp (config := { decide := true }) only [Function.update_apply, ↓reduceIte]
  · rw [v1]; simp (config := { decide := true }) only [Function.update_apply, ↓reduceIte]
  · omega
  · rw [pow_succ] at hym; omega
  · omega
  · rw [v1]; simp only [Function.update_of_ne j4, Function.update_of_ne j5, Function.update_of_ne j6]
    exact hr j j4 j5 j6
  · rw [v1]; exact ha
  · rw [v1]; exact ho

theorem widthStmt : WidthStmt := by
  refine ⟨widthP, 30, fun Z x hZx => ?_⟩
  rintro s hs
  have hs' : s.reg 40 = x := hs
  have hZ := Z_ge hZx
  have hB := _root_.LinearQuerySynthesis.IBC.W1k.cB_ge Z
  have hyZ : x + 3 < 2 ^ Z := by omega
  have hsz : (x + 3).size ≤ Z := size_le' hyZ
  have hZl : Z < 2 ^ Z := Nat.lt_two_pow_self
  have hbig := big hZ
  have n0 : Int.natAbs 0 = 0 := rfl
  have n3 : Int.natAbs 3 = 3 := rfl
  -- the first two instructions
  have e1 : Op.app .add (x : ℤ) 3 = ((x + 3 : ℕ) : ℤ) := by simp only [Op.app]; push_cast; rfl
  have r1 : (Prog.ins (.op .add (.reg 4) (.reg 40) (.imm 3))).run s =
      ⟨s.setReg 4 ((x + 3 : ℕ) : ℤ),
        acc 40 (x : ℤ) + (Nat.size 3 + 1) + cI (x : ℤ) 3 + acc 4 ((x + 3 : ℕ) : ℤ)⟩ := by
    simp only [run_ins, Ins.run, Arg.val, Arg.cost, Dst.put, Dst.cost, hs', e1, n3]
  have r2 : (Prog.ins (.mov (.reg 5) (.imm 0))).run (s.setReg 4 ((x + 3 : ℕ) : ℤ)) =
      ⟨(s.setReg 4 ((x + 3 : ℕ) : ℤ)).setReg 5 0, (Nat.size 0 + 1) + acc 5 0⟩ := by
    simp only [run_ins, Ins.run, Arg.val, Arg.cost, Dst.put, Dst.cost, n0]
  set s₂ := (s.setReg 4 ((x + 3 : ℕ) : ℤ)).setReg 5 0 with hs₂
  -- the loop
  have hI : WInv s (x + 3) (x + 3) s₂ := by
    refine ⟨x + 3, 0, ?_, ?_, by omega, Nat.lt_two_pow_self, le_rfl, fun j h4 h5 _ => ?_, rfl, rfl⟩
    · rw [hs₂]; simp [St.setReg]
    · rw [hs₂]; simp [St.setReg]
    · rw [hs₂]; simp only [St.setReg, Function.update_of_ne h5, Function.update_of_ne h4]
  have h4₂ : s₂.reg 4 = ((x + 3 : ℕ) : ℤ) := by rw [hs₂]; simp [St.setReg]
  have hloop := rep_sum (x := 4) (body := halfB) (I := WInv s (x + 3)) (B := fun _ => 6 * cB Z)
    (m := x + 3) (fun i t _ h => winv_step s (x + 3) Z hyZ hZ i t h)
  obtain ⟨⟨y, c, f4, f5, fsz, fy, -, fr, fa, fo⟩, fcost⟩ := hloop s₂ ⟨hI, h4₂⟩
  set s₃ := ((Prog.rep (.reg 4) halfB).run s₂).val with hs₃
  have hy0 : y = 0 := by simpa using fy
  subst hy0
  have hc : c = (x + 3).size := by simpa using fsz
  subst hc
  -- the last instruction
  have e4 : Op.app .add (((x + 3).size : ℕ) : ℤ) 3 = ((3 + Nat.clog 2 (x + 4) : ℕ) : ℤ) := by
    simp only [Op.app]; rw [clog_eq_size]; push_cast; ring
  have r4 : (Prog.ins (.op .add (.reg 41) (.reg 5) (.imm 3))).run s₃ =
      ⟨s₃.setReg 41 ((3 + Nat.clog 2 (x + 4) : ℕ) : ℤ),
        acc 5 (((x + 3).size : ℕ) : ℤ) + (Nat.size 3 + 1) + cI (((x + 3).size : ℕ) : ℤ) 3 +
          acc 41 ((3 + Nat.clog 2 (x + 4) : ℕ) : ℤ)⟩ := by
    simp only [run_ins, Ins.run, Arg.val, Arg.cost, Dst.put, Dst.cost, f5, e4, n3]
  have hval : (widthP.run s).val = s₃.setReg 41 ((3 + Nat.clog 2 (x + 4) : ℕ) : ℤ) := by
    simp only [widthP, run_seq_val, r1, r2, ← hs₃, r4]
  have hcost : (widthP.run s).cost = (acc 40 (x : ℤ) + (Nat.size 3 + 1) + cI (x : ℤ) 3 + acc 4 ((x + 3 : ℕ) : ℤ)) +
      ((Nat.size 0 + 1 + acc 5 0) + (((Prog.rep (.reg 4) halfB).run s₂).cost +
        (acc 5 (((x + 3).size : ℕ) : ℤ) + (Nat.size 3 + 1) + cI (((x + 3).size : ℕ) : ℤ) 3 +
          acc 41 ((3 + Nat.clog 2 (x + 4) : ℕ) : ℤ)))) := by
    simp only [widthP, run_seq_cost, r1, r2, ← hs₃, r4]
  have hcl : 3 + Nat.clog 2 (x + 4) < 2 ^ Z := by rw [clog_eq_size]; omega
  refine ⟨⟨?_, ?_, fun j hj hj' => ?_, fun A => ?_⟩, ?_⟩
  · rw [hval]; simp [St.setReg, Lay.rV]
  · rw [hval]; exact fo
  · rw [hval]
    show Function.update s₃.reg 41 _ j = _
    rw [Function.update_of_ne (show j ≠ 41 from hj')]
    apply fr j <;> rcases hj with h | h | h <;> omega
  · rw [hval]; exact congrFun fa A
  · rw [hcost]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at fcost
    have hN : cN (x + 3) 1 ≤ cB Z := cN_le_cB hyZ (by omega)
    have a1 : acc 40 (x : ℤ) ≤ 2 * Z + 1 := accN (by omega) (by omega)
    have a2 : acc 4 ((x + 3 : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) hyZ
    have a3 : acc 5 (0 : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp)
    have a4 : acc 5 (((x + 3).size : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) (by omega)
    have a5 : acc 41 ((3 + Nat.clog 2 (x + 4) : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) hcl
    have i1 : cI (x : ℤ) 3 ≤ cB Z := cI_le_cB (by rw [Int.natAbs_natCast]; omega) (by rw [n3]; omega)
    have i2 : cI (((x + 3).size : ℕ) : ℤ) 3 ≤ cB Z :=
      cI_le_cB (by rw [Int.natAbs_natCast]; omega) (by rw [n3]; omega)
    have s3 : Nat.size 3 ≤ Z := _root_.LinearQuerySynthesis.IBC.Kill.lit_size (by omega) (by norm_num)
    have s0 : Nat.size 0 = 0 := Nat.size_zero
    have hm : (x + 3) * (cN (x + 3) 1 + 6 * cB Z) ≤ (x + 3) * (7 * cB Z) := Nat.mul_le_mul_left _ (by omega)
    have hfin : 30 * (x + 1) * cB Z = 30 * (x * cB Z) + 30 * cB Z := by ring
    have hy7 : (x + 3) * (7 * cB Z) = 7 * (x * cB Z) + 21 * cB Z := by ring
    omega

/-! ### The three exclusive-or gates -/

/-- **The exclusive-or program**: per gate the tag `4` and the two fields. -/
def xorP : Prog := Prog.block [
  .emit (.imm 3) (.imm 4), .emit (.reg 0) (.reg 27), .emit (.reg 0) (.reg 31),
  .emit (.imm 3) (.imm 4), .emit (.reg 0) (.reg 40), .emit (.reg 0) (.reg 35),
  .op .add (.reg 4) (.reg 40) (.imm 1),
  .emit (.imm 3) (.imm 4), .emit (.reg 0) (.reg 4), .emit (.reg 0) (.reg 39)]

theorem xorStmt : XorStmt := by
  refine ⟨xorP, 40, fun Z v x o hZ => ?_⟩
  rintro s ⟨h0, hx, hO⟩
  have h27 : s.reg 27 = o 0 := hO 0 (by norm_num)
  have h31 : s.reg 31 = o 1 := hO 1 (by norm_num)
  have h35 : s.reg 35 = o 2 := hO 2 (by norm_num)
  have h39 : s.reg 39 = o 3 := hO 3 (by norm_num)
  have h40 : s.reg 40 = x := hx
  have e1 : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by push_cast; rfl
  have t3 : Int.toNat 3 = 3 := rfl
  have t4 : Int.toNat 4 = 4 := rfl
  have n3 : Int.natAbs 3 = 3 := rfl
  have n4 : Int.natAbs 4 = 4 := rfl
  have n1 : Int.natAbs 1 = 1 := rfl
  refine ⟨?_, ?_⟩
  · simp (config := { decide := true }) only [xorP, Prog.block, run_seq_val, run_ins, Ins.run, Arg.val,
      Dst.put, St.setReg, Op.app, Function.update_apply, h0, h27, h31, h35, h39, h40, e1, ↓reduceIte,
      Int.toNat_natCast, t3, t4, run_skip, val_pure]
    simp only [serial, Kill.emit_val, List.flatMap_cons, List.flatMap_nil, Kill.gateBits,
      ProductSerial.fields, List.append_assoc, List.append_nil]
  · have hZ9 := Z_ge (x := v + x + o 0 + o 1 + o 2 + o 3) hZ
    have hB := _root_.LinearQuerySynthesis.IBC.W1k.cB_ge Z
    simp (config := { decide := true }) only [xorP, Prog.block, run_seq_cost, run_ins, Ins.run,
      Arg.val, Arg.cost, Dst.put, Dst.cost, St.setReg, Op.app, Function.update_apply, h0, h27, h31, h35, h39,
      h40, e1, ↓reduceIte, Int.toNat_natCast, t3, t4, n3, n4, n1, run_skip, cost_pure]
    have av : acc 0 (v : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have a27 : acc 27 (o 0 : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have a31 : acc 31 (o 1 : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have a35 : acc 35 (o 2 : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have a39 : acc 39 (o 3 : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have a40 : acc 40 (x : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have a4 : acc 4 ((x + 1 : ℕ) : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have i1 : cI (x : ℤ) 1 ≤ cB Z := cI_le_cB (by simp; omega) (by simp; omega)
    have s1 : Nat.size 1 ≤ Z := _root_.LinearQuerySynthesis.IBC.Kill.lit_size (by omega) (by norm_num)
    have s3 : Nat.size 3 ≤ Z := _root_.LinearQuerySynthesis.IBC.Kill.lit_size (by omega) (by norm_num)
    have s4 : Nat.size 4 ≤ Z := _root_.LinearQuerySynthesis.IBC.Kill.lit_size (by omega) (by norm_num)
    have hfin : 40 * (v + 1) * cB Z = 40 * v * cB Z + 40 * cB Z := by ring
    have hv : v ≤ v * cB Z := Nat.le_mul_of_pos_right v (by omega)
    nlinarith

/-- **B5** (the last two components of `BlocksHold`). -/
theorem b5 : WidthStmt ∧ XorStmt := ⟨widthStmt, xorStmt⟩

end W1wB5

end W1k

end IBC

end LinearQuerySynthesis

