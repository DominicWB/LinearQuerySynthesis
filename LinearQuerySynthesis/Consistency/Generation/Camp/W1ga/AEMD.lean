import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Gen.AExpr

set_option autoImplicit false

/-! Supporting definitions and lemmas (`dA`, `dR`, `iR`, `iA`, `wR`, `wA`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ga

open Exec Gen Gen.AE

/-!  ### Write footprints and frames -/

/-- The arrays a destination can write. -/
def dA : Dst → List ℕ
  | .reg _ => []
  | .idx A _ => [A]

/-- The registers a destination can write. -/
def dR : Dst → List ℕ
  | .reg r => [r]
  | .idx _ _ => []

/-- The registers an instruction can write. -/
def iR : Ins → List ℕ
  | .mov d _ => dR d
  | .op _ d _ _ => dR d
  | .emit _ _ => []

/-- The arrays an instruction can write. -/
def iA : Ins → List ℕ
  | .mov d _ => dA d
  | .op _ d _ _ => dA d
  | .emit _ _ => []

/-- **The write footprint on registers.** -/
def wR : Prog → List ℕ
  | .ins i => iR i
  | .skip => []
  | .seq p q => wR p ++ wR q
  | .ite _ p q => wR p ++ wR q
  | .rep _ p => wR p

/-- **The write footprint on arrays.** -/
def wA : Prog → List ℕ
  | .ins i => iA i
  | .skip => []
  | .seq p q => wA p ++ wA q
  | .ite _ p q => wA p ++ wA q
  | .rep _ p => wA p

theorem iter_frameW {β : Type} (g : St → β) (f : St → Cnt St) (c : ℕ) (h : ∀ s, g (f s).val = g s) :
    ∀ m s, g (iter f c m s).val = g s
  | 0, _ => rfl
  | m + 1, s => by rw [iter_succ_val, iter_frameW g f c h m, h]

theorem put_outW (d : Dst) (s : St) (x : ℤ) : (d.put s x).out = s.out := by cases d <;> rfl

theorem ins_reg_frameW (i : Ins) (s : St) (r : ℕ) (h : r ∉ iR i) : (i.run s).val.reg r = s.reg r := by
  cases i with
  | mov d x =>
    cases d with
    | reg d =>
      have hr : r ≠ d := by simpa [iR, dR] using h
      simp [Ins.run, Dst.put, St.setReg, Function.update_of_ne hr]
    | idx A j => rfl
  | op o d x y =>
    cases d with
    | reg d =>
      have hr : r ≠ d := by simpa [iR, dR] using h
      simp [Ins.run, Dst.put, St.setReg, Function.update_of_ne hr]
    | idx A j => rfl
  | emit w x => rfl

theorem ins_arr_frameW (i : Ins) (s : St) (A : ℕ) (h : A ∉ iA i) : (i.run s).val.arr A = s.arr A := by
  cases i with
  | mov d x =>
    cases d with
    | reg d => rfl
    | idx B j =>
      have hA : A ≠ B := by simpa [iA, dA] using h
      simp [Ins.run, Dst.put, St.setArr, Function.update_of_ne hA]
  | op o d x y =>
    cases d with
    | reg d => rfl
    | idx B j =>
      have hA : A ≠ B := by simpa [iA, dA] using h
      simp [Ins.run, Dst.put, St.setArr, Function.update_of_ne hA]
  | emit w x => rfl

/-- **Frame, registers**: a register outside the write footprint is unchanged. -/
theorem reg_frameW : ∀ (P : Prog) (s : St) (r : ℕ), r ∉ wR P → (P.run s).val.reg r = s.reg r
  | .ins i, s, r, h => ins_reg_frameW i s r h
  | .skip, _, _, _ => rfl
  | .seq p q, s, r, h => by
    simp only [wR, List.mem_append, not_or] at h
    rw [run_seq_val, reg_frameW q _ r h.2, reg_frameW p s r h.1]
  | .ite c p q, s, r, h => by
    simp only [wR, List.mem_append, not_or] at h
    by_cases hc : c.val s ≠ 0
    · rw [run_ite_pos c p q s hc]; exact reg_frameW p s r h.1
    · rw [run_ite_neg c p q s hc]; exact reg_frameW q s r h.2
  | .rep k p, s, r, h => by
    rw [run_rep_val]
    exact iter_frameW (fun t => t.reg r) p.run _ (fun t => reg_frameW p t r h) _ s

/-- **Frame, arrays**: an array outside the write footprint is unchanged. -/
theorem arr_frameW : ∀ (P : Prog) (s : St) (A : ℕ), A ∉ wA P → (P.run s).val.arr A = s.arr A
  | .ins i, s, A, h => ins_arr_frameW i s A h
  | .skip, _, _, _ => rfl
  | .seq p q, s, A, h => by
    simp only [wA, List.mem_append, not_or] at h
    rw [run_seq_val, arr_frameW q _ A h.2, arr_frameW p s A h.1]
  | .ite c p q, s, A, h => by
    simp only [wA, List.mem_append, not_or] at h
    by_cases hc : c.val s ≠ 0
    · rw [run_ite_pos c p q s hc]; exact arr_frameW p s A h.1
    · rw [run_ite_neg c p q s hc]; exact arr_frameW q s A h.2
  | .rep k p, s, A, h => by
    rw [run_rep_val]
    exact iter_frameW (fun t => t.arr A) p.run _ (fun t => arr_frameW p t A h) _ s


/-! ### Run lemmas -/

@[simp] theorem setReg_same : type_of% @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same :=
  @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same

theorem setReg_ne : type_of% @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne :=
  @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne

@[simp] theorem setReg_arr : type_of% @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr :=
  @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr
@[simp] theorem setReg_out : type_of% @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out :=
  @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out





theorem natAbs_lt : type_of% @_root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt :=
  @_root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt




/-- `d := 1`, then `reg c` multiplications by `reg b`. -/
def powLoop (d b c : ℕ) : Prog :=
  .seq (.ins (.mov (.reg d) (.imm 1))) (.rep (.reg c) (.ins (.op .mul (.reg d) (.reg d) (.reg b))))

/-- One halving step. -/
def szBody (x d : ℕ) : Prog :=
  .ite (.reg x) (.seq (.ins (.op .div (.reg x) (.reg x) (.imm 2))) (.ins (.op .add (.reg d) (.reg d) (.imm 1))))
    .skip

/-- The bit length of `reg x` into `reg d` (destroys `reg x`), `reg zr` iterations. -/
def sizeLoop (zr x d : ℕ) : Prog := .seq (.ins (.mov (.reg d) (.imm 0))) (.rep (.reg zr) (szBody x d))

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

/-! ### No array writes, no tape bits -/

/-- A program without `emit`. -/
def noEmit : Prog → Bool
  | .ins (.emit _ _) => false
  | .ins _ => true
  | .skip => true
  | .seq p q => noEmit p && noEmit q
  | .ite _ p q => noEmit p && noEmit q
  | .rep _ p => noEmit p


theorem out_of_noEmit : ∀ (P : Prog), noEmit P = true → ∀ s, (P.run s).val.out = s.out
  | .ins (.mov d x), _, s => put_outW d s _
  | .ins (.op o d x y), _, s => put_outW d s _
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
    rw [run_rep_val]; exact _root_.LinearQuerySynthesis.IBC.AEMz.iter_out_eq p.run _ (out_of_noEmit p h) _ s

theorem arr_of_wA (P : Prog) (h : wA P = []) (s : St) : (P.run s).val.arr = s.arr :=
  funext fun A => arr_frameW P s A (by rw [h]; simp)

theorem powLoop_warrs (d b c : ℕ) : wA (powLoop d b c) = [] := rfl
theorem sizeLoop_warrs (zr x d : ℕ) : wA (sizeLoop zr x d) = [] := rfl

theorem code_warrs (ra na zr : ℕ) : ∀ (e : AE) (d : ℕ), wA (code ra na zr e d) = []
  | .lit _, _ => rfl
  | .atom i, d => by unfold code; split <;> rfl
  | .add a b, d => by simp [code, wA, code_warrs ra na zr a, code_warrs ra na zr b, iA, dA]
  | .sub a b, d => by simp [code, wA, code_warrs ra na zr a, code_warrs ra na zr b, iA, dA]
  | .mul a b, d => by simp [code, wA, code_warrs ra na zr a, code_warrs ra na zr b, iA, dA]
  | .div a b, d => by simp [code, wA, code_warrs ra na zr a, code_warrs ra na zr b, iA, dA]
  | .mod a b, d => by simp [code, wA, code_warrs ra na zr a, code_warrs ra na zr b, iA, dA]
  | .min a b, d => by simp [code, wA, code_warrs ra na zr a, code_warrs ra na zr b, iA, dA]
  | .max a b, d => by simp [code, wA, code_warrs ra na zr a, code_warrs ra na zr b, iA, dA]
  | .pw2 e, d => by simp [code, wA, code_warrs ra na zr e, iA, dA, powLoop]
  | .pw4 e, d => by simp [code, wA, code_warrs ra na zr e, iA, dA, powLoop]
  | .pow a b, d => by simp [code, wA, code_warrs ra na zr a, code_warrs ra na zr b, iA, dA,
      powLoop]
  | .size e, d => by simp [code, wA, code_warrs ra na zr e, iA, dA, sizeLoop, szBody]
  | .clog e, d => by simp [code, wA, code_warrs ra na zr e, iA, dA, sizeLoop, szBody]
  | .ite c x y a b, d => by
    simp [code, wA, code_warrs ra na zr x, code_warrs ra na zr y, code_warrs ra na zr a,
      code_warrs ra na zr b, iA, dA]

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

end W1ga

end IBC

end LinearQuerySynthesis

