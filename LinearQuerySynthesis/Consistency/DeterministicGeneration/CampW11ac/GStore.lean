import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Tool
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.B2VBase
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

/-!
# The gate store and the machine steps of the GL interpreter

GL-independent layer of the machine interpreter of the gate-loop language GL:

* **charges at one index width `Z`** (`accZ`, `cIZ`): every register name, array name, index and value below
  `2^Z` makes an access cost at most `cB Z` and an operation at most `cB Z` more (the package's `cN_le_cB`);
* the instructions used (`mv`, `mvi`, `opr`, `opi`, `rdA`, `wrA`) with their exact runs and a uniform bound
  `4 cB Z` per instruction (`*_cost_le`);
* **the gate store** `GStore s A k0 gs`: the gate `j` of `gs` (the gate writing virtual wire `k0 + j`) held in
  the cells `k0 + j` of the arrays `A`, `A + 1`, `A + 2` as its fields (`ProductSerial.fields`: tag, wire,
  wire); `fields` is injective (`fields_inj` in `CampW11ae/BcDefs.lean`), so a stored list determines its gates;
* **`gateM`**: one gate of a builder, `gs ↦ gs ++ [g]`, the next wire in a register advanced by one, the wire
  of the gate into a destination register (`gateM_spec`: exact frame, cost `≤ 20 cB Z`);
* **list values** `LStore s A o xs`: the list `xs` in the cells `o, o + 1, …` of array `A`, with the write of one
  cell (`wrA_spec`) and the read of one (`rdA_spec`).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined RandomSubcubic

/-! ## Charges at one width -/

theorem acc_le : type_of% @_root_.LinearQuerySynthesis.IBC.B2V.acc_le_cB :=
  @_root_.LinearQuerySynthesis.IBC.B2V.acc_le_cB

theorem size_le_cB {n Z : ℕ} (h : n < 2 ^ Z) : n.size + 1 ≤ cB Z := by
  have := Nat.size_le.2 h
  unfold cB; nlinarith

theorem one_le_cB (Z : ℕ) : 1 ≤ cB Z := by unfold cB; have := Nat.one_le_pow 2 (2 * Z + 1) (by omega); omega

/-! ## States -/

@[simp] theorem sR_self (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).reg r = x := by simp [St.setReg]
theorem sR_ne (s : St) {r j : ℕ} (x : ℤ) (h : j ≠ r) : (s.setReg r x).reg j = s.reg j := by
  simp [St.setReg, Function.update_of_ne h]
@[simp] theorem sR_arr (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).arr = s.arr := rfl
@[simp] theorem sR_out (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).out = s.out := rfl
theorem sA_ne : type_of% @_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other :=
  @_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other
export _root_.LinearQuerySynthesis.IBC.CstW12a (sA_self_ne)
@[simp] theorem sA_self (s : St) (A i : ℕ) (x : ℤ) : (s.setArr A i x).arr A i = x := by simp [St.setArr]

/-! ## Instructions -/

/-- `d := x` (registers). -/
def mv (d x : ℕ) : Prog := .ins (.mov (.reg d) (.reg x))
/-- `d := k`. -/
def mvi (d : ℕ) (k : ℤ) : Prog := .ins (.mov (.reg d) (.imm k))
/-- `d := o x y` (registers). -/
def opr (o : Op) (d x y : ℕ) : Prog := .ins (.op o (.reg d) (.reg x) (.reg y))
/-- `d := o x k`. -/
def opi (o : Op) (d x : ℕ) (k : ℤ) : Prog := .ins (.op o (.reg d) (.reg x) (.imm k))
/-- `d := A[r]`. -/
def rdA (d A r : ℕ) : Prog := .ins (.mov (.reg d) (.idx A r))
/-- `A[r] := x` (register). -/
def wrA (A r x : ℕ) : Prog := .ins (.mov (.idx A r) (.reg x))

theorem mv_run (d x : ℕ) (s : St) :
    (mv d x).run s = ⟨s.setReg d (s.reg x), acc x (s.reg x) + acc d (s.reg x)⟩ := rfl

theorem mvi_run (d : ℕ) (k : ℤ) (s : St) : (mvi d k).run s = ⟨s.setReg d k, (k.natAbs.size + 1) + acc d k⟩ :=
  rfl

theorem opr_run (o : Op) (d x y : ℕ) (s : St) :
    (opr o d x y).run s = ⟨s.setReg d (o.app (s.reg x) (s.reg y)),
      acc x (s.reg x) + acc y (s.reg y) + cI (s.reg x) (s.reg y) + acc d (o.app (s.reg x) (s.reg y))⟩ := rfl

theorem opi_run (o : Op) (d x : ℕ) (k : ℤ) (s : St) :
    (opi o d x k).run s = ⟨s.setReg d (o.app (s.reg x) k),
      acc x (s.reg x) + (k.natAbs.size + 1) + cI (s.reg x) k + acc d (o.app (s.reg x) k)⟩ := rfl

theorem rdA_run (d A r : ℕ) (s : St) :
    (rdA d A r).run s = ⟨s.setReg d (s.arr A (s.reg r).toNat),
      acc r (s.reg r) + (A.size + acc (s.reg r).toNat (s.arr A (s.reg r).toNat)) +
        acc d (s.arr A (s.reg r).toNat)⟩ := rfl

theorem wrA_run (A r x : ℕ) (s : St) :
    (wrA A r x).run s = ⟨s.setArr A (s.reg r).toNat (s.reg x),
      acc x (s.reg x) + (acc r (s.reg r) + (A.size + acc (s.reg r).toNat (s.reg x)))⟩ := rfl


section Costs

variable {Z : ℕ}

theorem mv_cost_le {d x : ℕ} {s : St} (hd : d < 2 ^ Z) (hx : x < 2 ^ Z)
    (hv : (s.reg x).natAbs < 2 ^ Z) : ((mv d x).run s).cost ≤ 4 * cB Z := by
  rw [mv_run]; have := acc_le hx hv; have := acc_le hd hv; simp only; omega

theorem mvi_cost_le {d : ℕ} {k : ℤ} {s : St} (hd : d < 2 ^ Z) (hk : k.natAbs < 2 ^ Z) :
    ((mvi d k).run s).cost ≤ 4 * cB Z := by
  rw [mvi_run]; have := acc_le hd hk; have := size_le_cB hk; simp only; omega

theorem opr_cost_le {o : Op} {d x y : ℕ} {s : St} (hd : d < 2 ^ Z) (hx : x < 2 ^ Z)
    (hy : y < 2 ^ Z) (hvx : (s.reg x).natAbs < 2 ^ Z) (hvy : (s.reg y).natAbs < 2 ^ Z)
    (hr : (o.app (s.reg x) (s.reg y)).natAbs < 2 ^ Z) : ((opr o d x y).run s).cost ≤ 4 * cB Z := by
  rw [opr_run]
  have := acc_le hx hvx; have := acc_le hy hvy; have := acc_le hd hr; have := cI_le_cB hvx hvy
  simp only; omega

theorem opi_cost_le {o : Op} {d x : ℕ} {k : ℤ} {s : St} (hd : d < 2 ^ Z)
    (hx : x < 2 ^ Z) (hk : k.natAbs < 2 ^ Z) (hvx : (s.reg x).natAbs < 2 ^ Z)
    (hr : (o.app (s.reg x) k).natAbs < 2 ^ Z) : ((opi o d x k).run s).cost ≤ 4 * cB Z := by
  rw [opi_run]
  have := acc_le hx hvx; have := size_le_cB hk; have := acc_le hd hr; have := cI_le_cB hvx hk
  have := one_le_cB Z
  simp only; omega

theorem rdA_cost_le {d A r : ℕ} {s : St} (hd : d < 2 ^ Z) (hA : A < 2 ^ Z) (hr : r < 2 ^ Z)
    (hvr : (s.reg r).natAbs < 2 ^ Z) (hv : (s.arr A (s.reg r).toNat).natAbs < 2 ^ Z) :
    ((rdA d A r).run s).cost ≤ 4 * cB Z := by
  rw [rdA_run]
  have h1 : (s.reg r).toNat < 2 ^ Z := by omega
  have := acc_le hr hvr; have := size_le_cB hA; have := acc_le h1 hv; have := acc_le hd hv
  simp only; omega

theorem wrA_cost_le {A r x : ℕ} {s : St} (hA : A < 2 ^ Z) (hr : r < 2 ^ Z) (hx : x < 2 ^ Z)
    (hvr : (s.reg r).natAbs < 2 ^ Z) (hvx : (s.reg x).natAbs < 2 ^ Z) :
    ((wrA A r x).run s).cost ≤ 4 * cB Z := by
  rw [wrA_run]
  have h1 : (s.reg r).toNat < 2 ^ Z := by omega
  have := acc_le hx hvx; have := acc_le hr hvr; have := size_le_cB hA; have := acc_le h1 hvx
  simp only; omega


end Costs

/-! ## The gate store -/

/-- The fields of a gate (`ProductSerial.fields`: tag `0/1` constant, `2` not, `3` and, `4` xor; two wires). -/
def fT (g : Gt) : ℕ := (ProductSerial.fields g).1
def fX (g : Gt) : ℕ := (ProductSerial.fields g).2.1
def fY (g : Gt) : ℕ := (ProductSerial.fields g).2.2


/-- **The gate store**: gate `j` of `gs` (it writes the virtual wire `k0 + j`) in the cells `k0 + j` of the
arrays `A`, `A + 1`, `A + 2`, as its tag and its two wires. -/
def GStore (s : St) (A k0 : ℕ) (gs : List Gt) : Prop :=
  ∀ (j : ℕ) (hj : j < gs.length), s.arr A (k0 + j) = (fT gs[j] : ℤ) ∧ s.arr (A + 1) (k0 + j) = (fX gs[j] : ℤ) ∧
    s.arr (A + 2) (k0 + j) = (fY gs[j] : ℤ)


/-- **One gate of a builder**: the tag `t` and the wires `x`, `y` (operands) written at the cell `reg rk` of
the store `A`, the wire `reg rk` into `rd`, then `rk := rk + 1`. -/
def gateM (A rk rd : ℕ) (t x y : Arg) : Prog :=
  .seq (.ins (.mov (.idx A rk) t)) (.seq (.ins (.mov (.idx (A + 1) rk) x))
    (.seq (.ins (.mov (.idx (A + 2) rk) y)) (.seq (mv rd rk) (opi .add rk rk 1))))

/-- **A simple operand**: a literal or a register, name and value below `2^Z`. -/
def ASimple (Z : ℕ) (s : St) : Arg → Prop
  | .imm k => k.natAbs < 2 ^ Z
  | .reg r => r < 2 ^ Z ∧ (s.reg r).natAbs < 2 ^ Z
  | .idx _ _ => False

theorem ASimple.val_arr {Z : ℕ} {s : St} {x : Arg} (h : ASimple Z s x) (A i : ℕ) (v : ℤ) :
    x.val (s.setArr A i v) = x.val s := by
  cases x with
  | imm k => rfl
  | reg r => rfl
  | idx _ _ => exact absurd h id

theorem ASimple.cost_le {Z : ℕ} {s : St} {x : Arg} (h : ASimple Z s x) : x.cost s ≤ cB Z := by
  cases x with
  | imm k => simp only [Arg.cost]; exact size_le_cB h
  | reg r => simp only [Arg.cost]; exact acc_le h.1 h.2
  | idx _ _ => exact absurd h id

theorem ASimple.cost_arr {Z : ℕ} {s : St} {x : Arg} (h : ASimple Z s x) (A i : ℕ) (v : ℤ) :
    x.cost (s.setArr A i v) = x.cost s := by
  cases x with
  | imm k => rfl
  | reg r => rfl
  | idx _ _ => exact absurd h id

theorem ASimple.arr {Z : ℕ} {s : St} {x : Arg} (h : ASimple Z s x) (A i : ℕ) (v : ℤ) :
    ASimple Z (s.setArr A i v) x := by
  cases x with
  | imm k => exact h
  | reg r => exact h
  | idx _ _ => exact absurd h id

theorem fT_le (g : Gt) : fT g ≤ 4 := by
  cases g with
  | const b =>
    simp only [fT, ProductSerial.fields]
    have := ZMod.val_lt b; omega
  | not _ => simp [fT, ProductSerial.fields]
  | and _ _ => simp [fT, ProductSerial.fields]
  | xor _ _ => simp [fT, ProductSerial.fields]

/-- **The gate macro** (exact frame): with operands whose values are the fields of `g`, the store gains `g`
at index `k = k0 + |gs|`, `rd` holds `k`, `rk` holds `k + 1`; every other register, every other array, every
other cell and the tape are kept; cost `≤ 20 cB Z` when the names, the operands and `k + 1` are below
`2^Z`. -/
theorem gateM_spec {Z A rk rd k0 : ℕ} {gs : List Gt} {s : St} (g : Gt) {t x y : Arg} (hZ : 3 ≤ Z)
    (hA : A + 2 < 2 ^ Z) (hrk : rk < 2 ^ Z) (hrd : rd < 2 ^ Z) (hdk : rd ≠ rk)
    (ht : t.val s = (fT g : ℤ)) (hx : x.val s = (fX g : ℤ)) (hy : y.val s = (fY g : ℤ))
    (st : ASimple Z s t) (sx : ASimple Z s x) (sy : ASimple Z s y)
    (hS : GStore s A k0 gs) (hk : s.reg rk = (k0 + gs.length : ℕ)) (hk1 : k0 + gs.length + 1 < 2 ^ Z) :
    let s' := (gateM A rk rd t x y).run s
    GStore s'.val A k0 (gs ++ [g]) ∧ s'.val.reg rk = (k0 + gs.length + 1 : ℕ) ∧
      s'.val.reg rd = (k0 + gs.length : ℕ) ∧ (∀ r, r ≠ rk → r ≠ rd → s'.val.reg r = s.reg r) ∧
      (∀ B, B ≠ A → B ≠ A + 1 → B ≠ A + 2 → s'.val.arr B = s.arr B) ∧
      (∀ B i, i ≠ k0 + gs.length → s'.val.arr B i = s.arr B i) ∧ s'.val.out = s.out ∧ s'.cost ≤ 20 * cB Z := by
  intro s'
  set k := k0 + gs.length with hkdef
  have hkn : (s.reg rk).toNat = k := by rw [hk]; simp
  set s1 := s.setArr A k (t.val s) with hs1
  have hx1 : x.val s1 = x.val s := sx.val_arr _ _ _
  set s2 := s1.setArr (A + 1) k (x.val s) with hs2
  have hy2 : y.val s2 = y.val s := by rw [hs2, (sy.arr A k _).val_arr, sy.val_arr]
  set s3 := s2.setArr (A + 2) k (y.val s) with hs3
  set s4 := s3.setReg rd (k : ℤ) with hs4
  set s5 := s4.setReg rk ((k : ℤ) + 1) with hs5
  have r3 : s3.reg = s.reg := rfl
  have e1 : ((Prog.ins (.mov (.idx A rk) t)).run s).val = s1 := by
    simp only [Prog.run, Ins.run, Dst.put, hkn, hs1]
  have hrk1 : s1.reg rk = (k : ℤ) := hk
  have hrk2 : s2.reg rk = (k : ℤ) := hk
  have e2 : ((Prog.ins (.mov (.idx (A + 1) rk) x)).run s1).val = s2 := by
    simp only [Prog.run, Ins.run, Dst.put, hrk1, hx1, hs2]; simp
  have e3 : ((Prog.ins (.mov (.idx (A + 2) rk) y)).run s2).val = s3 := by
    simp only [Prog.run, Ins.run, Dst.put, hrk2, hs3]
    rw [hy2]; simp
  have e4 : ((mv rd rk).run s3).val = s4 := by
    rw [mv_run]; simp only [hs4, r3, hk]
  have hrk4 : s4.reg rk = (k : ℤ) := by rw [hs4, sR_ne _ _ (Ne.symm hdk)]; exact hk
  have e5 : ((opi .add rk rk 1).run s4).val = s5 := by
    rw [opi_run]; simp only [hrk4, Op.app, hs5]
  have hval : s'.val = s5 := by
    show ((gateM A rk rd t x y).run s).val = s5
    simp only [gateM, run_seq_val]
    rw [e1, e2, e3, e4, e5]
  have harr : s5.arr = s3.arr := rfl
  have a3A : s3.arr A = Function.update (s.arr A) k (t.val s) := by
    simp [hs3, hs2, hs1, St.setArr]
  have a3A1 : s3.arr (A + 1) = Function.update (s.arr (A + 1)) k (x.val s) := by
    simp [hs3, hs2, hs1, St.setArr]
  have a3A2 : s3.arr (A + 2) = Function.update (s.arr (A + 2)) k (y.val s) := by
    simp [hs3, hs2, hs1, St.setArr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hval]
    intro j hj
    rw [List.length_append, List.length_singleton] at hj
    rw [harr, a3A, a3A1, a3A2]
    rcases Nat.lt_or_ge j gs.length with hj' | hj'
    · have hne : k0 + j ≠ k := by omega
      rw [Function.update_of_ne hne, Function.update_of_ne hne, Function.update_of_ne hne,
        List.getElem_append_left hj']
      exact hS j hj'
    · have hjj : j = gs.length := by omega
      subst hjj
      rw [← hkdef, Function.update_self, Function.update_self, Function.update_self]
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
      exact ⟨ht, hx, hy⟩
  · rw [hval, hs5, sR_self]; push_cast; ring
  · rw [hval, hs5, sR_ne _ _ hdk, hs4, sR_self]
  · intro r h1 h2
    rw [hval, hs5, sR_ne _ _ h1, hs4, sR_ne _ _ h2]; rfl
  · intro B h1 h2 h3
    rw [hval, harr, hs3, sA_ne _ _ _ h3, hs2, sA_ne _ _ _ h2, hs1, sA_ne _ _ _ h1]
  · intro B i hi
    rw [hval, harr, hs3]
    by_cases b3 : B = A + 2
    · subst b3; rw [sA_self_ne _ _ _ hi, hs2, sA_ne _ _ _ (by omega), hs1, sA_ne _ _ _ (by omega)]
    rw [sA_ne _ _ _ b3, hs2]
    by_cases b2 : B = A + 1
    · subst b2; rw [sA_self_ne _ _ _ hi, hs1, sA_ne _ _ _ (by omega)]
    rw [sA_ne _ _ _ b2, hs1]
    by_cases b1 : B = A
    · subst b1; rw [sA_self_ne _ _ _ hi]
    rw [sA_ne _ _ _ b1]
  · rw [hval]; rfl
  · have hP8 : (8 : ℕ) ≤ 2 ^ Z := by
      calc (8 : ℕ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
    have hkZ : k < 2 ^ Z := by omega
    have hkZ' : ((k : ℤ)).natAbs < 2 ^ Z := by simpa using hkZ
    have hkt : (k : ℤ).toNat < 2 ^ Z := by simpa using hkZ
    have htv : (t.val s).natAbs < 2 ^ Z := by rw [ht]; have := fT_le g; simp; omega
    have hxv : (x.val s).natAbs < 2 ^ Z := by
      rw [hx]; cases x with
      | imm k' => simp only [Arg.val] at hx; simp only [ASimple] at sx; rw [hx] at sx; simpa using sx
      | reg r => simp only [Arg.val] at hx; have := sx.2; rw [hx] at this; simpa using this
      | idx _ _ => exact absurd sx id
    have hyv : (y.val s).natAbs < 2 ^ Z := by
      rw [hy]; cases y with
      | imm k' => simp only [Arg.val] at hy; simp only [ASimple] at sy; rw [hy] at sy; simpa using sy
      | reg r => simp only [Arg.val] at hy; have := sy.2; rw [hy] at this; simpa using this
      | idx _ _ => exact absurd sy id
    have hA0 : A < 2 ^ Z := by omega
    have hA1 : A + 1 < 2 ^ Z := by omega
    have c1 : ((Prog.ins (.mov (.idx A rk) t)).run s).cost ≤ 4 * cB Z := by
      simp only [Prog.run, Ins.run, Dst.cost, hkn]
      rw [hk]
      have := st.cost_le; have := acc_le hrk hkZ'
      have := size_le_cB hA0; have := acc_le hkZ htv
      omega
    have c2 : ((Prog.ins (.mov (.idx (A + 1) rk) x)).run s1).cost ≤ 4 * cB Z := by
      simp only [Prog.run, Ins.run, Dst.cost, hrk1, hx1]
      have := acc_le hrk hkZ'; have := size_le_cB hA1; have := acc_le hkt hxv
      have h1 : x.cost s1 ≤ cB Z := by rw [hs1, sx.cost_arr]; exact sx.cost_le
      omega
    have c3 : ((Prog.ins (.mov (.idx (A + 2) rk) y)).run s2).cost ≤ 4 * cB Z := by
      simp only [Prog.run, Ins.run, Dst.cost, hrk2, hy2]
      have := acc_le hrk hkZ'; have := size_le_cB hA; have := acc_le hkt hyv
      have h1 : y.cost s2 ≤ cB Z := by
        rw [hs2, (sy.arr A k _).cost_arr, sy.cost_arr]; exact sy.cost_le
      omega
    have c4 : ((mv rd rk).run s3).cost ≤ 4 * cB Z :=
      mv_cost_le hrd hrk (by show (s.reg rk).natAbs < 2 ^ Z; rw [hk]; exact hkZ')
    have c5 : ((opi .add rk rk 1).run s4).cost ≤ 4 * cB Z :=
      opi_cost_le hrk hrk (by simp only [Int.natAbs_one]; omega) (by rw [hrk4]; exact hkZ')
        (by rw [hrk4]; simp only [Op.app]
            rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; omega)
    have hcost : s'.cost = ((Prog.ins (.mov (.idx A rk) t)).run s).cost +
        (((Prog.ins (.mov (.idx (A + 1) rk) x)).run s1).cost + (((Prog.ins (.mov (.idx (A + 2) rk) y)).run s2).cost +
          (((mv rd rk).run s3).cost + ((opi .add rk rk 1).run s4).cost))) := by
      show ((gateM A rk rd t x y).run s).cost = _
      simp only [gateM, run_seq_cost]
      rw [e1, e2, e3, e4]
    omega

/-! ## List values -/

/-- **A list value in an array**: `xs` in the cells `o, o + 1, …` of array `A`. -/
def LStore (s : St) (A o : ℕ) (xs : List ℕ) : Prop :=
  ∀ (j : ℕ) (hj : j < xs.length), s.arr A (o + j) = (xs[j] : ℤ)


/-- Appending one cell. -/
theorem LStore.snoc {s : St} {A o : ℕ} {xs : List ℕ} (h : LStore s A o xs) (x : ℕ) :
    LStore (s.setArr A (o + xs.length) x) A o (xs ++ [x]) := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j xs.length with hj' | hj'
  · rw [sA_self_ne _ _ _ (by omega), List.getElem_append_left hj']; exact h j hj'
  · have : j = xs.length := by omega
    subst this
    simp


theorem GStore.of_eq {s s' : St} {A k0 : ℕ} {gs : List Gt} (h : GStore s A k0 gs)
    (he : ∀ j < gs.length, s'.arr A (k0 + j) = s.arr A (k0 + j) ∧ s'.arr (A + 1) (k0 + j) = s.arr (A + 1) (k0 + j) ∧
      s'.arr (A + 2) (k0 + j) = s.arr (A + 2) (k0 + j)) : GStore s' A k0 gs :=
  fun j hj => by
    obtain ⟨e1, e2, e3⟩ := he j hj
    rw [e1, e2, e3]; exact h j hj

end GLM

end D11G

end IBC

end LinearQuerySynthesis
