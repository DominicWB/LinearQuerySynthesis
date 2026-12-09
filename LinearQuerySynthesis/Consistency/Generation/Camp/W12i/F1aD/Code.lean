import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Gen.Tmpl

set_option autoImplicit false

/-! # The F1a template code and the proofs of `prim_nat`, `prim_int`, on the machine -/

namespace LinearQuerySynthesis

namespace IBC

namespace F1aD

open Exec Gen

/-- **The package's counted primitives on natural numbers are the machine's operations** (values and
charges): `addN`, `subN` (`monus`), `mulN`, `divN`, `modN`, and the tests `ltN`, `eqN` (`1` for true). -/
theorem prim_nat (a b : ℕ) :
    (addN a b).cost = cI (a : ℤ) b ∧ (((addN a b).val : ℕ) : ℤ) = Op.app .add a b ∧
    (subN a b).cost = cI (a : ℤ) b ∧ (((subN a b).val : ℕ) : ℤ) = Op.app .monus a b ∧
    (mulN a b).cost = cI (a : ℤ) b ∧ (((mulN a b).val : ℕ) : ℤ) = Op.app .mul a b ∧
    (divN a b).cost = cI (a : ℤ) b ∧ (((divN a b).val : ℕ) : ℤ) = Op.app .div a b ∧
    (modN a b).cost = cI (a : ℤ) b ∧ (((modN a b).val : ℕ) : ℤ) = Op.app .mod a b ∧
    (ltN a b).cost = cI (a : ℤ) b ∧ (if (ltN a b).val then (1 : ℤ) else 0) = Op.app .lt a b ∧
    (eqN a b).cost = cI (a : ℤ) b ∧ (if (eqN a b).val then (1 : ℤ) else 0) = Op.app .eq a b := by
  have hc : cI (a : ℤ) b = cN a b := by simp only [cI, Int.natAbs_natCast]
  refine ⟨hc.symm, ?_, hc.symm, ?_, hc.symm, ?_, hc.symm, ?_, hc.symm, ?_, hc.symm, ?_, hc.symm, ?_⟩
  · simp only [addN_val, Op.app, Nat.cast_add]
  · simp only [subN_val, Op.app]
    rcases le_total b a with h | h
    · rw [Nat.cast_sub h, max_eq_left (by omega)]
    · rw [Nat.sub_eq_zero_of_le h, max_eq_right (by omega), Nat.cast_zero]
  · simp only [mulN_val, Op.app, Nat.cast_mul]
  · simp only [divN_val, Op.app, Int.natCast_div]
  · simp only [modN_val, Op.app, Int.natCast_mod]
  · simp only [ltN_val, Op.app, decide_eq_true_eq, Nat.cast_lt]
  · simp only [eqN_val, Op.app, decide_eq_true_eq, Nat.cast_inj]

/-- **The package's counted primitives on integers are the machine's operations.** -/
theorem prim_int (a b : ℤ) :
    addI a b = ⟨Op.app .add a b, cI a b⟩ ∧ subI a b = ⟨Op.app .sub a b, cI a b⟩ ∧
    mulI a b = ⟨Op.app .mul a b, cI a b⟩ ∧ emodI a b = ⟨Op.app .mod a b, cI a b⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## The template size -/

/-- **The size of a natural-number template**: one per node, plus the bit length of every parameter
index. -/
def neSz : NE → ℕ
  | .lit _ => 1
  | .prm i => i.size + 1
  | .lv _ => 1
  | .tab _ i => neSz i + 1
  | .add x y => neSz x + neSz y + 1
  | .sub x y => neSz x + neSz y + 1
  | .mul x y => neSz x + neSz y + 1
  | .div x y => neSz x + neSz y + 1
  | .mod x y => neSz x + neSz y + 1
  | .min x y => neSz x + neSz y + 1
  | .ite _ x y a b => neSz x + neSz y + neSz a + neSz b + 1

/-- **The size of an integer template**: one per node, plus the bit length of every parameter index. -/
def zeSz : ZE → ℕ
  | .ofN a => neSz a
  | .prm i => i.size + 1
  | .tab _ i => neSz i + 1
  | .add x y => zeSz x + zeSz y + 1
  | .sub x y => zeSz x + zeSz y + 1
  | .mul x y => zeSz x + zeSz y + 1
  | .ite _ x y a b => neSz x + neSz y + zeSz a + zeSz b + 1

theorem one_le_neSz : ∀ t : NE, 1 ≤ neSz t := by
  intro t; cases t <;> simp only [neSz] <;> omega

theorem one_le_zeSz : ∀ t : ZE, 1 ≤ zeSz t := by
  intro t; cases t <;> simp only [zeSz] <;> first | omega | exact one_le_neSz _

namespace TmplM

/-! ## The code -/

/-- A comparison of a template as a machine operation. -/
def cmpOp : Cmp → Op
  | .lt => .lt
  | .le => .le
  | .eq => .eq

/-- `P` into `d`, `Q` into `d + 1`, then `d := o d (d + 1)`. -/
def bin (o : Op) (P Q : Prog) (d : ℕ) : Prog :=
  .seq P (.seq Q (.ins (.op o (.reg d) (.reg d) (.reg (d + 1)))))

/-- `P` into `d` (an index), then `d := A[d]`. -/
def rd (P : Prog) (A d : ℕ) : Prog := .seq P (.ins (.mov (.reg d) (.idx A d)))

/-- `P` into `d`, `Q` into `d + 1`, then `d := min d (d + 1)` by one comparison into `d + 2`. -/
def minP (P Q : Prog) (d : ℕ) : Prog :=
  .seq P (.seq Q (.seq (.ins (.op .lt (.reg (d + 2)) (.reg d) (.reg (d + 1))))
    (.ite (.reg (d + 2)) .skip (.ins (.mov (.reg d) (.reg (d + 1)))))))

/-- `P` into `d`, `Q` into `d + 1`, the comparison into `d`, then `A` or `B` into `d`. -/
def iteP (cm : Cmp) (P Q A B : Prog) (d : ℕ) : Prog :=
  .seq P (.seq Q (.seq (.ins (.op (cmpOp cm) (.reg d) (.reg d) (.reg (d + 1)))) (.ite (.reg d) A B)))

/-- The constant `k` into `d`. -/
def ldI (k : ℤ) (d : ℕ) : Prog := .ins (.mov (.reg d) (.imm k))

/-- **The code of a natural-number template**: evaluates `t` into register `d`; scratch above `d`. -/
def neP (g T L c : ℕ) : NE → ℕ → Prog
  | .lit k, d => ldI k d
  | .prm i, d => rd (ldI i d) g d
  | .lv i, d => if i < L then .ins (.mov (.reg d) (.reg (c + i))) else ldI 0 d
  | .tab t i, d => if t < T then rd (neP g T L c i d) (g + 3 + 2 * t) d else ldI 0 d
  | .add x y, d => bin .add (neP g T L c x d) (neP g T L c y (d + 1)) d
  | .sub x y, d => bin .monus (neP g T L c x d) (neP g T L c y (d + 1)) d
  | .mul x y, d => bin .mul (neP g T L c x d) (neP g T L c y (d + 1)) d
  | .div x y, d => bin .div (neP g T L c x d) (neP g T L c y (d + 1)) d
  | .mod x y, d => bin .mod (neP g T L c x d) (neP g T L c y (d + 1)) d
  | .min x y, d => minP (neP g T L c x d) (neP g T L c y (d + 1)) d
  | .ite cm x y a b, d =>
      iteP cm (neP g T L c x d) (neP g T L c y (d + 1)) (neP g T L c a d) (neP g T L c b d) d

/-- **The code of an integer template**: evaluates `t` into register `d`; scratch above `d`. -/
def zeP (g T L c : ℕ) : ZE → ℕ → Prog
  | .ofN a, d => neP g T L c a d
  | .prm i, d => rd (ldI i d) (g + 1) d
  | .tab t i, d => if t < T then rd (neP g T L c i d) (g + 2 + 2 * t) d else ldI 0 d
  | .add x y, d => bin .add (zeP g T L c x d) (zeP g T L c y (d + 1)) d
  | .sub x y, d => bin .sub (zeP g T L c x d) (zeP g T L c y (d + 1)) d
  | .mul x y, d => bin .mul (zeP g T L c x d) (zeP g T L c y (d + 1)) d
  | .ite cm x y a b, d =>
      iteP cm (neP g T L c x d) (neP g T L c y (d + 1)) (zeP g T L c a d) (zeP g T L c b d) d

/-! ## Runs of the pieces -/

/-- **`P` evaluates `v` into `d`** at cost at most `C`: registers below `d`, the arrays and the tape kept. -/
def Ev (P : Prog) (d : ℕ) (s : St) (v : ℤ) (C : ℕ) : Prop :=
  (P.run s).val.reg d = v ∧ (∀ j < d, (P.run s).val.reg j = s.reg j) ∧ (P.run s).val.arr = s.arr ∧
    (P.run s).val.out = s.out ∧ (P.run s).cost ≤ C

theorem Ev.mono {P : Prog} {d : ℕ} {s : St} {v v' : ℤ} {C C' : ℕ} (h : Ev P d s v C) (hv : v = v')
    (hC : C ≤ C') : Ev P d s v' C' :=
  ⟨hv ▸ h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hC⟩

@[simp] theorem setReg_arr (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).arr = s.arr  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, *]
@[simp] theorem setReg_out (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).out = s.out  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, *]
@[simp] theorem setReg_self (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).reg r = x  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, *]
theorem setReg_ne (s : St) {r j : ℕ} (x : ℤ) (h : j ≠ r) : (s.setReg r x).reg j = s.reg j  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, *]

/-- The per-access charge with register names at most `R` and values below `2^Z`. -/
theorem acc_le_Q {r R Z : ℕ} {x : ℤ} (hr : r ≤ R) (hx : x.natAbs < 2 ^ Z) :
    acc r x ≤ R.size + Z + 1 := by
  have h1 := Nat.size_le_size hr
  have h2 := Nat.size_le.2 hx
  unfold acc; omega

theorem ev_ldI (k : ℤ) (d : ℕ) (s : St) : Ev (ldI k d) d s k ((k.natAbs.size + 1) + acc d k) :=
  ⟨setReg_self s d k, fun j hj => setReg_ne s k (by omega), rfl, rfl, le_rfl⟩

theorem ev_movReg (d r : ℕ) (s : St) :
    Ev (.ins (.mov (.reg d) (.reg r))) d s (s.reg r) (acc r (s.reg r) + acc d (s.reg r)) :=
  ⟨setReg_self s d _, fun j hj => setReg_ne s _ (by omega), rfl, rfl, le_rfl⟩

theorem ev_rd {P : Prog} {A d : ℕ} {s : St} {j C : ℕ} (hP : Ev P d s (j : ℤ) C) :
    Ev (rd P A d) d s (s.arr A j)
      (C + ((acc d j + (A.size + acc j (s.arr A j))) + acc d (s.arr A j))) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hP
  have e : ((Prog.ins (.mov (.reg d) (.idx A d))).run (P.run s).val) =
      ⟨(P.run s).val.setReg d (s.arr A j), (acc d j + (A.size + acc j (s.arr A j))) + acc d (s.arr A j)⟩ := by
    simp only [Prog.run, Ins.run, Arg.val, Arg.cost, Dst.put, Dst.cost, p1, p3, Int.toNat_natCast]
  refine ⟨?_, fun i hi => ?_, ?_, ?_, ?_⟩
  · rw [rd, run_seq_val, e]; exact setReg_self _ _ _
  · rw [rd, run_seq_val, e]; rw [setReg_ne _ _ (by omega)]; exact p2 i hi
  · rw [rd, run_seq_val, e]; simp only [setReg_arr, p3]
  · rw [rd, run_seq_val, e]; simp only [setReg_out, p4]
  · rw [rd, run_seq_cost, e]; simp only; omega

theorem ev_bin {o : Op} {P Q : Prog} {d : ℕ} {s : St} {u v : ℤ} {Cu Cv : ℕ}
    (hP : Ev P d s u Cu) (hQ : Ev Q (d + 1) (P.run s).val v Cv) :
    Ev (bin o P Q d) d s (o.app u v)
      (Cu + Cv + (acc d u + acc (d + 1) v + cI u v + acc d (o.app u v))) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hP
  obtain ⟨q1, q2, q3, q4, q5⟩ := hQ
  have r1 : (Q.run (P.run s).val).val.reg d = u := by rw [q2 d (by omega), p1]
  have e : (Prog.ins (.op o (.reg d) (.reg d) (.reg (d + 1)))).run (Q.run (P.run s).val).val =
      ⟨(Q.run (P.run s).val).val.setReg d (o.app u v),
        acc d u + acc (d + 1) v + cI u v + acc d (o.app u v)⟩ := by
    simp only [Prog.run, Ins.run, Arg.val, Arg.cost, Dst.put, Dst.cost, r1, q1]
  refine ⟨?_, fun i hi => ?_, ?_, ?_, ?_⟩
  · rw [bin, run_seq_val, run_seq_val, e]; exact setReg_self _ _ _
  · rw [bin, run_seq_val, run_seq_val, e, setReg_ne _ _ (by omega), q2 i (by omega), p2 i hi]
  · rw [bin, run_seq_val, run_seq_val, e]; simp only [setReg_arr, q3, p3]
  · rw [bin, run_seq_val, run_seq_val, e]; simp only [setReg_out, q4, p4]
  · rw [bin, run_seq_cost, run_seq_cost, e]; simp only; omega

theorem ev_min {P Q : Prog} {d : ℕ} {s : St} {u v : ℕ} {Cu Cv : ℕ}
    (hP : Ev P d s u Cu) (hQ : Ev Q (d + 1) (P.run s).val v Cv) :
    Ev (minP P Q d) d s ((min u v : ℕ) : ℤ)
      (Cu + Cv + (acc d u + acc (d + 1) v + cI u v + acc (d + 2) (Op.app .lt u v)) +
        (acc (d + 2) (Op.app .lt u v) + 1) + (acc (d + 1) v + acc d v)) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hP
  obtain ⟨q1, q2, q3, q4, q5⟩ := hQ
  have r1 : (Q.run (P.run s).val).val.reg d = u := by rw [q2 d (by omega), p1]
  have e : (Prog.ins (.op .lt (.reg (d + 2)) (.reg d) (.reg (d + 1)))).run (Q.run (P.run s).val).val =
      ⟨(Q.run (P.run s).val).val.setReg (d + 2) (Op.app .lt u v),
        acc d u + acc (d + 1) v + cI u v + acc (d + 2) (Op.app .lt u v)⟩ := by
    simp only [Prog.run, Ins.run, Arg.val, Arg.cost, Dst.put, Dst.cost, r1, q1]
  have r3d : ((Q.run (P.run s).val).val.setReg (d + 2) (Op.app .lt u v)).reg d = u := by
    rw [setReg_ne _ _ (by omega), r1]
  have r3d1 : ((Q.run (P.run s).val).val.setReg (d + 2) (Op.app .lt u v)).reg (d + 1) = v := by
    rw [setReg_ne _ _ (by omega), q1]
  have r3j : ∀ j < d, ((Q.run (P.run s).val).val.setReg (d + 2) (Op.app .lt u v)).reg j = s.reg j :=
    fun j hj => by rw [setReg_ne _ _ (by omega), q2 j (by omega), p2 j hj]
  have r3a : ((Q.run (P.run s).val).val.setReg (d + 2) (Op.app .lt u v)).arr = s.arr := by
    rw [setReg_arr, q3, p3]
  have r3o : ((Q.run (P.run s).val).val.setReg (d + 2) (Op.app .lt u v)).out = s.out := by
    rw [setReg_out, q4, p4]
  have hf3 : Arg.val ((Q.run (P.run s).val).val.setReg (d + 2) (Op.app .lt u v)) (.reg (d + 2)) =
      Op.app .lt u v := by simp only [Arg.val, setReg_self]
  have hfc : Arg.cost ((Q.run (P.run s).val).val.setReg (d + 2) (Op.app .lt u v)) (.reg (d + 2)) =
      acc (d + 2) (Op.app .lt u v) := by simp only [Arg.cost, setReg_self]
  generalize hs3 : (Q.run (P.run s).val).val.setReg (d + 2) (Op.app .lt (u : ℤ) v) = s3 at e r3d r3d1 r3j r3a r3o hf3 hfc
  unfold Ev minP
  simp only [run_seq_val, run_seq_cost, e]
  by_cases hlt : u < v
  · have hne : Arg.val s3 (.reg (d + 2)) ≠ 0 := by
      rw [hf3]; simp only [Op.app, Nat.cast_lt, hlt, ↓reduceIte]; omega
    rw [run_ite_pos _ _ _ _ hne]
    simp only [run_skip, val_pure, cost_pure, hfc]
    refine ⟨by rw [r3d, min_eq_left hlt.le], r3j, r3a, r3o, by omega⟩
  · have hne : ¬ Arg.val s3 (.reg (d + 2)) ≠ 0 := by
      rw [hf3]; simp only [Op.app, Nat.cast_lt, hlt, ↓reduceIte, ne_eq, not_true_eq_false,
        not_false_eq_true]
    rw [run_ite_neg _ _ _ _ hne]
    have em : (Prog.ins (.mov (.reg d) (.reg (d + 1)))).run s3 =
        ⟨s3.setReg d v, acc (d + 1) v + acc d v⟩ := by
      simp only [Prog.run, Ins.run, Arg.val, Arg.cost, Dst.put, Dst.cost, r3d1]
    rw [em]
    simp only [hfc, setReg_self, setReg_arr, setReg_out]
    refine ⟨by rw [min_eq_right (by omega)], fun j hj => ?_, r3a, r3o, by omega⟩
    rw [setReg_ne _ _ (by omega), r3j j hj]

/-- The comparison flag. -/
theorem cmp_flag (cm : Cmp) (u v : ℕ) :
    ((cmpOp cm).app (u : ℤ) v ≠ 0 ↔ cm.test u v = true) ∧ ((cmpOp cm).app (u : ℤ) v).natAbs ≤ 1 := by
  cases cm <;> simp only [cmpOp, Op.app, Cmp.test, Nat.cast_lt, Nat.cast_le, Nat.cast_inj,
    decide_eq_true_eq] <;> split_ifs <;> simp_all

theorem ev_ite {cm : Cmp} {P Q A B : Prog} {d : ℕ} {s : St} {u v : ℕ} {Cu Cv C : ℕ} {w : ℤ}
    (hP : Ev P d s u Cu) (hQ : Ev Q (d + 1) (P.run s).val v Cv)
    (hX : Ev (if cm.test u v then A else B) d
      ((Q.run (P.run s).val).val.setReg d ((cmpOp cm).app u v)) w C) :
    Ev (iteP cm P Q A B d) d s w
      (Cu + Cv + (acc d u + acc (d + 1) v + cI u v + acc d ((cmpOp cm).app u v)) +
        (acc d ((cmpOp cm).app u v) + 1) + C) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hP
  obtain ⟨q1, q2, q3, q4, q5⟩ := hQ
  have r1 : (Q.run (P.run s).val).val.reg d = u := by rw [q2 d (by omega), p1]
  have e : (Prog.ins (.op (cmpOp cm) (.reg d) (.reg d) (.reg (d + 1)))).run (Q.run (P.run s).val).val =
      ⟨(Q.run (P.run s).val).val.setReg d ((cmpOp cm).app u v),
        acc d u + acc (d + 1) v + cI u v + acc d ((cmpOp cm).app u v)⟩ := by
    simp only [Prog.run, Ins.run, Arg.val, Arg.cost, Dst.put, Dst.cost, r1, q1]
  have r3j : ∀ j < d, ((Q.run (P.run s).val).val.setReg d ((cmpOp cm).app u v)).reg j = s.reg j :=
    fun j hj => by rw [setReg_ne _ _ (by omega), q2 j (by omega), p2 j hj]
  have r3a : ((Q.run (P.run s).val).val.setReg d ((cmpOp cm).app u v)).arr = s.arr := by
    rw [setReg_arr, q3, p3]
  have r3o : ((Q.run (P.run s).val).val.setReg d ((cmpOp cm).app u v)).out = s.out := by
    rw [setReg_out, q4, p4]
  have hf3 : Arg.val ((Q.run (P.run s).val).val.setReg d ((cmpOp cm).app u v)) (.reg d) =
      (cmpOp cm).app u v := by simp only [Arg.val, setReg_self]
  have hfc : Arg.cost ((Q.run (P.run s).val).val.setReg d ((cmpOp cm).app u v)) (.reg d) =
      acc d ((cmpOp cm).app u v) := by simp only [Arg.cost, setReg_self]
  generalize hs3 : (Q.run (P.run s).val).val.setReg d ((cmpOp cm).app (u : ℤ) v) = s3 at e r3j r3a r3o hf3 hfc hX
  have hflag := (cmp_flag cm u v).1
  obtain ⟨x1, x2, x3, x4, x5⟩ := hX
  unfold Ev iteP
  simp only [run_seq_val, run_seq_cost, e]
  by_cases ht : cm.test u v = true
  · have hne : Arg.val s3 (.reg d) ≠ 0 := by rw [hf3]; exact hflag.2 ht
    rw [run_ite_pos _ _ _ _ hne]
    simp only [ht, ↓reduceIte] at x1 x2 x3 x4 x5
    simp only [hfc]
    refine ⟨x1, fun j hj => by rw [x2 j hj, r3j j hj], by rw [x3, r3a], by rw [x4, r3o], by omega⟩
  · have hne : ¬ Arg.val s3 (.reg d) ≠ 0 := by rw [hf3]; exact fun h => ht (hflag.1 h)
    rw [run_ite_neg _ _ _ _ hne]
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at x1 x2 x3 x4 x5
    simp only [hfc]
    refine ⟨x1, fun j hj => by rw [x2 j hj, r3j j hj], by rw [x3, r3a], by rw [x4, r3o], by omega⟩

end TmplM

end F1aD

end IBC

end LinearQuerySynthesis
