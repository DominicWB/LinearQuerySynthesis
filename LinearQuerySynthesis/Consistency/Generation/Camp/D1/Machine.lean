import LinearQuerySynthesis.Gen.Basic

set_option autoImplicit false

/-!
# The indexed bit-cost model: a deep-embedded machine

The manuscript's model for classical times ("Charging indexing, reads and writes by the lengths of the
indices and values, as well as the time to write the gate identifiers (we call this the indexed bit-cost
model)", `oracle_synthesis_10-12-26.tex:1947`), as a machine whose programs are first-order syntax and whose
cost is assigned by the interpreter alone.

* **State** (`IBC.St`): registers `reg : ℕ → ℤ`, indexed arrays `arr : ℕ → ℕ → ℤ` (array `A`, index `i`) of
  integer cells, and an append-only output tape of bits `out`. A program names finitely many registers and
  arrays; the input is given in registers and arrays, everything else is zero.
* **Operands** (`IBC.Arg`): a literal of the program text, a register (`reg r`), or the cell of an array at
  the index held in a register (`idx A r`: one level of indexing).
* **Instructions** (`IBC.Ins`): a move, an arithmetic operation or comparison on two operands, and the
  writing of the `w` low bits of an operand to the tape.
* **Programs** (`IBC.Prog`): instructions, sequencing, a conditional on an operand, and a counted loop
  whose count is an operand read once at entry. A program contains no Lean function: it cannot compute
  anything except by its instructions.
* **Charges** (`IBC.Prog.run : Prog → St → Cnt St`): every access to a register or to an array cell costs
  the length of its name or index plus the length of the value read or written plus one (`acc`; an array
  access also pays the length of the array's name and the access to the index register); a literal costs
  its length plus one; an arithmetic operation or comparison on `x`, `y` costs
  `Gen.cI x y = 4 (|x|.size + |y|.size + 1)²` on top of its three accesses; writing `w` bits to the tape
  costs `w + 1` on top of its two accesses; a conditional costs the access to its operand plus one; a loop
  costs the access to its count plus one, and `cN count 1` per iteration (the counter).

Nothing is free: `IBC.Prog.out_le_cost` (every bit written to the tape is charged) and
`IBC.Prog.steps_le_cost` (every executed instruction, test and iteration is charged at least one unit).
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen

/-! ### State, operands, instructions -/

/-- **The charge of one indexed access**: the length of the address, the length of the value, and one. -/
def acc (a : ℕ) (x : ℤ) : ℕ := a.size + x.natAbs.size + 1

/-- **The state**: the registers, the indexed arrays and the output tape. -/
structure St where
  reg : ℕ → ℤ
  arr : ℕ → ℕ → ℤ
  out : List Bool

/-- The state with register `r` set to `x`. -/
def St.setReg (s : St) (r : ℕ) (x : ℤ) : St := { s with reg := Function.update s.reg r x }

/-- The state with cell `i` of array `A` set to `x`. -/
def St.setArr (s : St) (A i : ℕ) (x : ℤ) : St :=
  { s with arr := Function.update s.arr A (Function.update (s.arr A) i x) }

/-- **An operand**: a literal, a register, or the cell of array `A` at the index held in register `r`. -/
inductive Arg where
  | imm : ℤ → Arg
  | reg : ℕ → Arg
  | idx : ℕ → ℕ → Arg

/-- The value of an operand. -/
def Arg.val (s : St) : Arg → ℤ
  | .imm k => k
  | .reg r => s.reg r
  | .idx A r => s.arr A (s.reg r).toNat

/-- The charge of reading an operand. -/
def Arg.cost (s : St) : Arg → ℕ
  | .imm k => k.natAbs.size + 1
  | .reg r => acc r (s.reg r)
  | .idx A r => acc r (s.reg r) + (A.size + acc (s.reg r).toNat (s.arr A (s.reg r).toNat))

/-- **A destination**: a register, or the cell of array `A` at the index held in register `r`. -/
inductive Dst where
  | reg : ℕ → Dst
  | idx : ℕ → ℕ → Dst

/-- The state after writing `x` at a destination. -/
def Dst.put (s : St) (x : ℤ) : Dst → St
  | .reg r => s.setReg r x
  | .idx A r => s.setArr A (s.reg r).toNat x

/-- The charge of writing `x` at a destination. -/
def Dst.cost (s : St) (x : ℤ) : Dst → ℕ
  | .reg r => acc r x
  | .idx A r => acc r (s.reg r) + (A.size + acc (s.reg r).toNat x)

/-- The arithmetic operations and comparisons. `monus` is the truncated difference of natural numbers. -/
inductive Op where
  | add | sub | mul | div | mod | monus | lt | le | eq

/-- The result of an operation. -/
def Op.app : Op → ℤ → ℤ → ℤ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .monus, a, b => max (a - b) 0
  | .lt, a, b => if a < b then 1 else 0
  | .le, a, b => if a ≤ b then 1 else 0
  | .eq, a, b => if a = b then 1 else 0

/-- The `w` low bits of `x`, least significant first. -/
def bitsN : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, x => decide (x % 2 = 1) :: bitsN w (x / 2)

@[simp] theorem bitsN_length : ∀ w x : ℕ, (bitsN w x).length = w
  | 0, _ => rfl
  | w + 1, x => by simp [bitsN, bitsN_length w]

/-- **An instruction.** -/
inductive Ins where
  /-- `d := x`. -/
  | mov (d : Dst) (x : Arg)
  /-- `d := o x y`. -/
  | op (o : Op) (d : Dst) (x y : Arg)
  /-- Append the `w` low bits of `x` to the tape. -/
  | emit (w x : Arg)

/-- **One instruction, with its charge.** (For `.emit w x`, `(w.val s).toNat` and `(x.val s).toNat`
clamp negative integers to `0`, so callers pass nonnegative widths and values.) -/
def Ins.run (s : St) : Ins → Cnt St
  | .mov d x => ⟨d.put s (x.val s), x.cost s + d.cost s (x.val s)⟩
  | .op o d x y => ⟨d.put s (o.app (x.val s) (y.val s)),
      x.cost s + y.cost s + cI (x.val s) (y.val s) + d.cost s (o.app (x.val s) (y.val s))⟩
  | .emit w x => ⟨{ s with out := s.out ++ bitsN (w.val s).toNat (x.val s).toNat },
      w.cost s + x.cost s + ((w.val s).toNat + 1)⟩

/-! ### Programs -/

/-- **A program.** -/
inductive Prog where
  | ins : Ins → Prog
  | skip : Prog
  | seq : Prog → Prog → Prog
  /-- `ite c p q`: `p` if the operand `c` is nonzero, `q` otherwise. -/
  | ite : Arg → Prog → Prog → Prog
  /-- `rep k p`: `p`, as many times as the value of `k` at entry. -/
  | rep : Arg → Prog → Prog

/-- A charge without effect. -/
def tick (c : ℕ) : Cnt PUnit := ⟨⟨⟩, c⟩

/-- `m` iterations of `f`, each preceded by the charge `c`. -/
def iter (f : St → Cnt St) (c : ℕ) : ℕ → St → Cnt St
  | 0, s => pure s
  | m + 1, s => ⟨(iter f c m (f s).val).val, c + (f s).cost + (iter f c m (f s).val).cost⟩

/-- **The interpreter**: the final state and the cost. -/
def Prog.run : Prog → St → Cnt St
  | .ins i => fun s => i.run s
  | .skip => fun s => pure s
  | .seq p q => fun s => ⟨(q.run (p.run s).val).val, (p.run s).cost + (q.run (p.run s).val).cost⟩
  | .ite c p q => fun s =>
      ⟨(if c.val s ≠ 0 then p.run s else q.run s).val,
        c.cost s + 1 + (if c.val s ≠ 0 then p.run s else q.run s).cost⟩
  | .rep k p => fun s =>
      ⟨(iter p.run (cN (k.val s).toNat 1) (k.val s).toNat s).val,
        k.cost s + 1 + (iter p.run (cN (k.val s).toNat 1) (k.val s).toNat s).cost⟩

/-- A block of instructions. -/
def Prog.block : List Ins → Prog
  | [] => .skip
  | i :: is => .seq (.ins i) (Prog.block is)

/-- The sequence of a list of programs. -/
def Prog.seqs : List Prog → Prog
  | [] => .skip
  | p :: ps => .seq p (Prog.seqs ps)

@[simp] theorem run_skip (s : St) : Prog.skip.run s = pure s := rfl
theorem run_seq_val (p q : Prog) (s : St) : ((Prog.seq p q).run s).val = (q.run (p.run s).val).val := rfl
theorem run_seq_cost (p q : Prog) (s : St) :
    ((Prog.seq p q).run s).cost = (p.run s).cost + (q.run (p.run s).val).cost := rfl
theorem run_ite_pos (c : Arg) (p q : Prog) (s : St) (h : c.val s ≠ 0) :
    (Prog.ite c p q).run s = ⟨(p.run s).val, c.cost s + 1 + (p.run s).cost⟩ := by
  simp only [Prog.run, h, ne_eq, not_false_eq_true, ↓reduceIte]
theorem run_ite_neg (c : Arg) (p q : Prog) (s : St) (h : ¬ c.val s ≠ 0) :
    (Prog.ite c p q).run s = ⟨(q.run s).val, c.cost s + 1 + (q.run s).cost⟩ := by
  simp only [Prog.run, h, ↓reduceIte]
theorem run_ins (i : Ins) (s : St) : (Prog.ins i).run s = i.run s := rfl
theorem run_rep_val (k : Arg) (p : Prog) (s : St) :
    ((Prog.rep k p).run s).val = (iter p.run (cN (k.val s).toNat 1) (k.val s).toNat s).val := rfl
theorem run_rep_cost (k : Arg) (p : Prog) (s : St) :
    ((Prog.rep k p).run s).cost =
      k.cost s + 1 + (iter p.run (cN (k.val s).toNat 1) (k.val s).toNat s).cost := rfl
theorem iter_succ_val (f : St → Cnt St) (c m : ℕ) (s : St) :
    (iter f c (m + 1) s).val = (iter f c m (f s).val).val := rfl
theorem iter_succ_cost (f : St → Cnt St) (c m : ℕ) (s : St) :
    (iter f c (m + 1) s).cost = c + (f s).cost + (iter f c m (f s).val).cost := rfl

/-! ### The shared interface: a generator and its time -/

/-- **An input**: the initial contents of the registers and of the arrays. -/
structure Input where
  reg : ℕ → ℤ
  arr : ℕ → ℕ → ℤ

/-- The initial state on an input: the input in the registers and the arrays, the tape empty. -/
def St.init (inp : Input) : St := ⟨inp.reg, inp.arr, []⟩

/-- **`P` writes `bits` from the input `inp` in time at most `T`** in the indexed bit-cost model. -/
def Writes (P : Prog) (inp : Input) (bits : List Bool) (T : ℕ) : Prop :=
  (P.run (St.init inp)).val.out = bits ∧ (P.run (St.init inp)).cost ≤ T

theorem Writes.mono {P : Prog} {inp : Input} {bits : List Bool} {T T' : ℕ} (h : Writes P inp bits T)
    (hT : T ≤ T') : Writes P inp bits T' := ⟨h.1, h.2.trans hT⟩

/-- A Hoare triple with a time bound: from every state satisfying `pre`, the program reaches a state
related to the initial one by `post`, at a cost of at most `T`. -/
def Triple (pre : St → Prop) (P : Prog) (post : St → St → Prop) (T : ℕ) : Prop :=
  ∀ s, pre s → post s (P.run s).val ∧ (P.run s).cost ≤ T

theorem Triple.seq {pre mid : St → Prop} {P Q : Prog} {post₁ post₂ post : St → St → Prop} {T₁ T₂ : ℕ}
    (h₁ : Triple pre P post₁ T₁) (hm : ∀ s s', pre s → post₁ s s' → mid s')
    (h₂ : Triple mid Q post₂ T₂) (hp : ∀ s s' s'', pre s → post₁ s s' → post₂ s' s'' → post s s'') :
    Triple pre (.seq P Q) post (T₁ + T₂) := by
  intro s hs
  obtain ⟨a1, a2⟩ := h₁ s hs
  obtain ⟨b1, b2⟩ := h₂ _ (hm s _ hs a1)
  exact ⟨hp s _ _ hs a1 b1, by rw [run_seq_cost]; omega⟩

/-- The loop rule: an invariant indexed by the number of iterations left, a bound per iteration. -/
theorem iter_rule (f : St → Cnt St) (c B : ℕ) (I : ℕ → St → Prop)
    (hstep : ∀ m s, I (m + 1) s → I m (f s).val ∧ (f s).cost ≤ B) :
    ∀ (m : ℕ) (s : St), I m s → I 0 (iter f c m s).val ∧ (iter f c m s).cost ≤ m * (c + B)
  | 0, s, h => ⟨h, by simp [iter]⟩
  | m + 1, s, h => by
    obtain ⟨h1, h2⟩ := hstep m s h
    obtain ⟨i1, i2⟩ := iter_rule f c B I hstep m _ h1
    refine ⟨i1, ?_⟩
    rw [iter_succ_cost, Nat.succ_mul]
    omega

/-! ### Nothing is free -/

/-- The number of instructions, tests and iterations executed. -/
def iterSteps (f : St → Cnt St) (g : St → ℕ) : ℕ → St → ℕ
  | 0, _ => 0
  | m + 1, s => 1 + g s + iterSteps f g m (f s).val

/-- **The number of steps of a run**: executed instructions, tests and loop iterations. -/
def Prog.steps : Prog → St → ℕ
  | .ins _ => fun _ => 1
  | .skip => fun _ => 0
  | .seq p q => fun s => p.steps s + q.steps (p.run s).val
  | .ite c p q => fun s => 1 + (if c.val s ≠ 0 then p.steps s else q.steps s)
  | .rep k p => fun s => 1 + iterSteps p.run p.steps (k.val s).toNat s

theorem cN_pos (a b : ℕ) : 1 ≤ cN a b := by
  unfold cN
  have : 1 ≤ (a.size + b.size + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

theorem Ins.one_le_cost (s : St) (i : Ins) : 1 ≤ (i.run s).cost := by
  cases i with
  | mov d x => cases d <;> simp only [Ins.run, Dst.cost, acc] <;> omega
  | op o d x y => cases d <;> simp only [Ins.run, Dst.cost, acc] <;> omega
  | emit w x => simp only [Ins.run]; omega

theorem iter_steps_le (f : St → Cnt St) (g : St → ℕ) (c : ℕ) (hc : 1 ≤ c)
    (h : ∀ s, g s ≤ (f s).cost) : ∀ (m : ℕ) (s : St), iterSteps f g m s ≤ (iter f c m s).cost
  | 0, _ => Nat.zero_le _
  | m + 1, s => by
    have h1 := h s
    have h2 := iter_steps_le f g c hc h m (f s).val
    rw [iter_succ_cost]
    simp only [iterSteps]
    omega

/-- **Every executed instruction, test and iteration is charged**: the number of steps is at most the
cost. -/
theorem Prog.steps_le_cost : ∀ (P : Prog) (s : St), P.steps s ≤ (P.run s).cost
  | .ins i, s => Ins.one_le_cost s i
  | .skip, _ => Nat.zero_le _
  | .seq p q, s => by
    have h1 := Prog.steps_le_cost p s
    have h2 := Prog.steps_le_cost q (p.run s).val
    simp only [Prog.steps, run_seq_cost]
    omega
  | .ite c p q, s => by
    have h1 := Prog.steps_le_cost p s
    have h2 := Prog.steps_le_cost q s
    simp only [Prog.steps, Prog.run]
    split <;> omega
  | .rep k p, s => by
    have h := iter_steps_le p.run p.steps (cN (k.val s).toNat 1) (cN_pos _ _)
      (fun s => Prog.steps_le_cost p s) (k.val s).toNat s
    simp only [Prog.steps, run_rep_cost]
    omega

theorem iter_out (f : St → Cnt St) (c : ℕ)
    (h : ∀ s, ∃ w : List Bool, (f s).val.out = s.out ++ w ∧ w.length ≤ (f s).cost) :
    ∀ (m : ℕ) (s : St), ∃ w : List Bool, (iter f c m s).val.out = s.out ++ w ∧
      w.length ≤ (iter f c m s).cost
  | 0, s => ⟨[], by simp [iter], Nat.zero_le _⟩
  | m + 1, s => by
    obtain ⟨w1, a1, a2⟩ := h s
    obtain ⟨w2, b1, b2⟩ := iter_out f c h m (f s).val
    refine ⟨w1 ++ w2, ?_, ?_⟩
    · rw [iter_succ_val, b1, a1, List.append_assoc]
    · rw [iter_succ_cost, List.length_append]
      omega

/-- **Every bit written to the tape is charged**: a run only appends to the tape, and the number of bits
it appends is at most its cost. -/
theorem Prog.out_le_cost : ∀ (P : Prog) (s : St),
    ∃ w : List Bool, (P.run s).val.out = s.out ++ w ∧ w.length ≤ (P.run s).cost
  | .ins i, s => by
    cases i with
    | mov d x => exact ⟨[], by cases d <;> simp [Prog.run, Ins.run, Dst.put, St.setReg, St.setArr], Nat.zero_le _⟩
    | op o d x y =>
      exact ⟨[], by cases d <;> simp [Prog.run, Ins.run, Dst.put, St.setReg, St.setArr], Nat.zero_le _⟩
    | emit w x =>
      refine ⟨bitsN (w.val s).toNat (x.val s).toNat, rfl, ?_⟩
      simp only [Prog.run, Ins.run, bitsN_length]
      omega
  | .skip, s => ⟨[], by simp, Nat.zero_le _⟩
  | .seq p q, s => by
    obtain ⟨w1, a1, a2⟩ := Prog.out_le_cost p s
    obtain ⟨w2, b1, b2⟩ := Prog.out_le_cost q (p.run s).val
    refine ⟨w1 ++ w2, ?_, ?_⟩
    · rw [run_seq_val, b1, a1, List.append_assoc]
    · rw [run_seq_cost, List.length_append]
      omega
  | .ite c p q, s => by
    obtain ⟨w1, a1, a2⟩ := Prog.out_le_cost p s
    obtain ⟨w2, b1, b2⟩ := Prog.out_le_cost q s
    by_cases hc : c.val s ≠ 0
    · exact ⟨w1, by rw [run_ite_pos c p q s hc]; exact a1, by rw [run_ite_pos c p q s hc]; show _ ≤ _ + 1 + _; omega⟩
    · exact ⟨w2, by rw [run_ite_neg c p q s hc]; exact b1, by rw [run_ite_neg c p q s hc]; show _ ≤ _ + 1 + _; omega⟩
  | .rep k p, s => by
    obtain ⟨w, a1, a2⟩ := iter_out p.run (cN (k.val s).toNat 1) (fun s => Prog.out_le_cost p s)
      (k.val s).toNat s
    exact ⟨w, by rw [run_rep_val]; exact a1, by rw [run_rep_cost]; omega⟩

/-- A program that writes `bits` takes at least `bits.length` units of time. -/
theorem Writes.length_le {P : Prog} {inp : Input} {bits : List Bool} {T : ℕ} (h : Writes P inp bits T) :
    bits.length ≤ T := by
  obtain ⟨w, a1, a2⟩ := Prog.out_le_cost P (St.init inp)
  obtain ⟨h1, h2⟩ := h
  rw [h1] at a1
  have : bits = w := by simpa [St.init] using a1
  subst this
  omega

/-! ### Bounds on the charges -/

theorem acc_le {a : ℕ} {x : ℤ} {A Z : ℕ} (ha : a < 2 ^ A) (hx : x.natAbs < 2 ^ Z) : acc a x ≤ A + Z + 1 := by
  have h1 := Nat.size_le.2 ha
  have h2 := Nat.size_le.2 hx
  unfold acc
  omega

end IBC

end LinearQuerySynthesis

