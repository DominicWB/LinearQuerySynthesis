import LinearQuerySynthesis.DenseState
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Gen.CompileCost
import LinearQuerySynthesis.RandomSubcubic.ProductSerial

set_option autoImplicit false

/-!
# Standalone check: a generator of the package, end to end in the indexed bit-cost machine

The package's counted generator `Gen.addWC k as bs c` (the gates of the ripple-carry adder `SLC.addW`, used
for every `add` and `sub` instruction of every compiled word program) as a program `addWP` of the machine
`IBC`: the wire identifiers of the two words are read from two arrays by indexed accesses, the identifiers
of the new gates are computed by charged additions, and the gates are written to the tape in the
serialisation `ProductSerial.emit v` that the indexed evaluator `BitEval.evalBits` reads.

* `IBC.Kill.addWP_sim`: **the transfer form**. The machine writes exactly
  `(ProductSerial.emit v (addWC k as bs c).val).val`, at a cost of at most the package's own counted cost
  `(addWC k as bs c).cost` plus the charged traffic `len (10 v + 3 cB Z + 100 Z + 300) + 2 Z + 4` (reads,
  writes, indices, tape bits, pointer increments and the loop counter). Every addition the package charges
  is executed by one `op add` instruction whose arithmetic charge `cI` is the package's `cN` of the same
  operands, so the package's cost bound transfers unchanged.
* `IBC.Kill.addWP_writes`: with the package's bound `Gen.addWC_cost_le`, the absolute bound
  `len (10 v + 7 cB Z + 100 Z + 300) + 2 Z + 4`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace Kill

open Exec Gen SLC RandomSubcubic

/-! ### The serialisation as a flat list -/

/-- The bits of one gate: the three-bit tag and the two `v`-bit fields. -/
def gateBits (v : ℕ) (g : Gt) : List Bool :=
  bitsN 3 (ProductSerial.fields g).1 ++ (bitsN v (ProductSerial.fields g).2.1 ++
    bitsN v (ProductSerial.fields g).2.2)

theorem bitsC_val : ∀ (w x : ℕ) (tail : List Bool), (ProductSerial.bitsC w x tail).val = bitsN w x ++ tail
  | 0, _, _ => rfl
  | w + 1, x, tail => by
    simp only [ProductSerial.bitsC, ProductSerial.bitsC.pureB, val_bind, modN_val, divN_val, bitsN,
      bitsC_val w (x / 2) tail, List.cons_append]
    rfl

theorem emit_val (v : ℕ) : ∀ gs : List Gt, (ProductSerial.emit v gs).val = gs.flatMap (gateBits v)
  | [] => rfl
  | g :: gs => by
    simp only [ProductSerial.emit, ProductSerial.emitGate, val_bind, bitsC_val, emit_val v gs,
      List.flatMap_cons, gateBits, List.append_assoc]

/-! ### The program

Registers: `0` the first free wire `k`, `1` the carry `c`, `2` and `3` the position in the two words,
`4` the length, `5` the field width `v`, `6` and `7` scratch. Arrays: `0` the word `as`, `1` the word `bs`. -/

/-- The four gates on the wires `a = as[i]`, `b = bs[i]`, `k` and the carry `c`. -/
def body1 : Prog := Prog.block [
  .emit (.imm 3) (.imm 4), .emit (.reg 5) (.idx 0 2), .emit (.reg 5) (.idx 1 3),
  .emit (.imm 3) (.imm 4), .emit (.reg 5) (.reg 0), .emit (.reg 5) (.reg 1),
  .emit (.imm 3) (.imm 3), .emit (.reg 5) (.idx 0 2), .emit (.reg 5) (.idx 1 3),
  .emit (.imm 3) (.imm 3), .emit (.reg 5) (.reg 0), .emit (.reg 5) (.reg 1)]

/-- The identifiers `k + 2`, `k + 3` and the fifth gate. -/
def body2 : Prog := Prog.block [
  .op .add (.reg 6) (.reg 0) (.imm 2), .op .add (.reg 7) (.reg 0) (.imm 3),
  .emit (.imm 3) (.imm 4), .emit (.reg 5) (.reg 6), .emit (.reg 5) (.reg 7)]

/-- The carry, the free wire and the two positions advance. -/
def body3 : Prog := Prog.block [
  .op .add (.reg 1) (.reg 0) (.imm 4), .op .add (.reg 0) (.reg 0) (.imm 5),
  .op .add (.reg 2) (.reg 2) (.imm 1), .op .add (.reg 3) (.reg 3) (.imm 1)]

/-- One position of the adder. -/
def body : Prog := .seq body1 (.seq body2 body3)

/-- **The generator of the ripple-carry adder**: as many positions as register `4` says. -/
def addWP : Prog := .rep (.reg 4) body

theorem size_le_of_lt {x Z : ℕ} (h : x < 2 ^ Z) : x.size ≤ Z  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Dense.size_le_of_lt, *]

theorem acc_nat (a x : ℕ) : acc a (x : ℤ) = a.size + x.size + 1 := by simp [acc]

theorem lit_size {Z : ℕ} (hZ : 3 ≤ Z) {m : ℕ} (hm : m ≤ 7) : m.size ≤ Z :=
  size_le_of_lt (lt_of_lt_of_le (by omega : m < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hZ))

theorem body1_val (s : St) (k c i j v a b : ℕ) (h0 : s.reg 0 = k) (h1 : s.reg 1 = c) (h2 : s.reg 2 = i)
    (h3 : s.reg 3 = j) (h5 : s.reg 5 = v) (ha : s.arr 0 i = a) (hb : s.arr 1 j = b) :
    (body1.run s).val = ⟨s.reg, s.arr, s.out ++ (bitsN 3 4 ++ (bitsN v a ++ (bitsN v b ++ (bitsN 3 4 ++
      (bitsN v k ++ (bitsN v c ++ (bitsN 3 3 ++ (bitsN v a ++ (bitsN v b ++ (bitsN 3 3 ++ (bitsN v k ++
        bitsN v c)))))))))))⟩ := by
  simp only [body1, Prog.block, run_seq_val, run_ins, Ins.run, Arg.val, h0, h1, h2, h3, h5,
    Int.toNat_natCast, ha, hb, run_skip, val_pure, List.append_assoc]
  rfl

theorem body1_cost (s : St) (k c i j v a b Z : ℕ) (h0 : s.reg 0 = k) (h1 : s.reg 1 = c) (h2 : s.reg 2 = i)
    (h3 : s.reg 3 = j) (h5 : s.reg 5 = v) (ha : s.arr 0 i = a) (hb : s.arr 1 j = b)
    (hZ : 3 ≤ Z) (hk : k < 2 ^ Z) (hc : c < 2 ^ Z) (hi : i < 2 ^ Z) (hj : j < 2 ^ Z)
    (hv : v < 2 ^ Z) (haZ : a < 2 ^ Z) (hbZ : b < 2 ^ Z) :
    (body1.run s).cost ≤ 8 * v + 60 * Z + 200 := by
  have t3 : Int.toNat 3 = 3 := rfl
  have n3 : Int.natAbs 3 = 3 := rfl
  have n4 : Int.natAbs 4 = 4 := rfl
  simp only [body1, Prog.block, run_seq_cost, run_ins, Ins.run, Arg.val, Arg.cost, h0, h1, h2,
    h3, h5, Int.toNat_natCast, ha, hb, acc_nat, run_skip, cost_pure, t3, n3, n4]
  have z0 := lit_size hZ (m := 0) (by norm_num)
  have z1 := lit_size hZ (m := 1) (by norm_num)
  have z2 := lit_size hZ (m := 2) (by norm_num)
  have z3 := lit_size hZ (m := 3) (by norm_num)
  have z4 := lit_size hZ (m := 4) (by norm_num)
  have z5 := lit_size hZ (m := 5) (by norm_num)
  have sk : k.size ≤ Z := size_le_of_lt hk
  have sc : c.size ≤ Z := size_le_of_lt hc
  have sv : v.size ≤ Z := size_le_of_lt hv
  have sa : a.size ≤ Z := size_le_of_lt haZ
  have sb : b.size ≤ Z := size_le_of_lt hbZ
  have si : i.size ≤ Z := size_le_of_lt hi
  have sj : j.size ≤ Z := size_le_of_lt hj
  omega

theorem body2_val (s : St) (k v : ℕ) (h0 : s.reg 0 = k) (h5 : s.reg 5 = v) :
    (body2.run s).val = ⟨Function.update (Function.update s.reg 6 ((k + 2 : ℕ) : ℤ)) 7 ((k + 3 : ℕ) : ℤ),
      s.arr, s.out ++ (bitsN 3 4 ++ (bitsN v (k + 2) ++ bitsN v (k + 3)))⟩ := by
  have e2 : (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) := by push_cast; rfl
  have e3 : (k : ℤ) + 3 = ((k + 3 : ℕ) : ℤ) := by push_cast; rfl
  simp (config := { decide := true }) only [body2, Prog.block, run_seq_val, run_ins, Ins.run, Arg.val,
    Dst.put, St.setReg, Op.app, Function.update_apply, h0, h5, e2, e3, Int.toNat_natCast, run_skip, val_pure,
    ↓reduceIte, List.append_assoc]
  rfl

theorem body2_cost (s : St) (k v Z : ℕ) (h0 : s.reg 0 = k) (h5 : s.reg 5 = v) (hZ : 3 ≤ Z)
    (hk : k + 3 < 2 ^ Z) (hv : v < 2 ^ Z) :
    (body2.run s).cost ≤ cN k 2 + cN k 3 + (2 * v + 30 * Z + 60) := by
  have e2 : (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) := by push_cast; rfl
  have e3 : (k : ℤ) + 3 = ((k + 3 : ℕ) : ℤ) := by push_cast; rfl
  have t3 : Int.toNat 3 = 3 := rfl
  have n2 : Int.natAbs 2 = 2 := rfl
  have n3 : Int.natAbs 3 = 3 := rfl
  have n4 : Int.natAbs 4 = 4 := rfl
  simp (config := { decide := true }) only [body2, Prog.block, run_seq_cost, run_ins, Ins.run,
    Arg.val, Arg.cost, Dst.put, Dst.cost, St.setReg, Op.app, Function.update_apply, h0, h5, e2, e3,
    Int.toNat_natCast, acc_nat, run_skip, cost_pure, cI, Int.natAbs_natCast, ↓reduceIte, t3, n2, n3, n4]
  have z0 := lit_size hZ (m := 0) (by norm_num)
  have z2 := lit_size hZ (m := 2) (by norm_num)
  have z3 := lit_size hZ (m := 3) (by norm_num)
  have z4 := lit_size hZ (m := 4) (by norm_num)
  have z5 := lit_size hZ (m := 5) (by norm_num)
  have z6 := lit_size hZ (m := 6) (by norm_num)
  have z7 := lit_size hZ (m := 7) (by norm_num)
  have sk : k.size ≤ Z := size_le_of_lt (by omega)
  have sk2 : (k + 2).size ≤ Z := size_le_of_lt (by omega)
  have sk3 : (k + 3).size ≤ Z := size_le_of_lt (by omega)
  have sv : v.size ≤ Z := size_le_of_lt hv
  omega

theorem body3_val (s : St) (k i j : ℕ) (h0 : s.reg 0 = k) (h2 : s.reg 2 = i) (h3 : s.reg 3 = j) :
    (body3.run s).val = ⟨Function.update (Function.update (Function.update (Function.update s.reg
      1 ((k + 4 : ℕ) : ℤ)) 0 ((k + 5 : ℕ) : ℤ)) 2 ((i + 1 : ℕ) : ℤ)) 3 ((j + 1 : ℕ) : ℤ), s.arr, s.out⟩ := by
  have e4 : (k : ℤ) + 4 = ((k + 4 : ℕ) : ℤ) := by push_cast; rfl
  have e5 : (k : ℤ) + 5 = ((k + 5 : ℕ) : ℤ) := by push_cast; rfl
  have ea : (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) := by push_cast; rfl
  have eb : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by push_cast; rfl
  simp (config := { decide := true }) only [body3, Prog.block, run_seq_val, run_ins, Ins.run, Arg.val,
    Dst.put, St.setReg, Op.app, Function.update_apply, h0, h2, h3, e4, e5, ea, eb, run_skip, val_pure,
    ↓reduceIte]

theorem body3_cost (s : St) (k i j Z : ℕ) (h0 : s.reg 0 = k) (h2 : s.reg 2 = i) (h3 : s.reg 3 = j)
    (hZ : 3 ≤ Z) (hk : k + 5 < 2 ^ Z) (hi : i + 1 < 2 ^ Z) (hj : j + 1 < 2 ^ Z) :
    (body3.run s).cost ≤ cN k 4 + cN k 5 + (2 * cB Z + 30 * Z + 60) := by
  have e4 : (k : ℤ) + 4 = ((k + 4 : ℕ) : ℤ) := by push_cast; rfl
  have e5 : (k : ℤ) + 5 = ((k + 5 : ℕ) : ℤ) := by push_cast; rfl
  have ea : (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) := by push_cast; rfl
  have eb : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by push_cast; rfl
  have n1 : Int.natAbs 1 = 1 := rfl
  have n4 : Int.natAbs 4 = 4 := rfl
  have n5 : Int.natAbs 5 = 5 := rfl
  simp (config := { decide := true }) only [body3, Prog.block, run_seq_cost, run_ins, Ins.run,
    Arg.val, Arg.cost, Dst.put, Dst.cost, St.setReg, Op.app, Function.update_apply, h0, h2, h3, e4, e5, ea, eb,
    acc_nat, run_skip, cost_pure, cI, Int.natAbs_natCast, ↓reduceIte, n1, n4, n5]
  have z0 := lit_size hZ (m := 0) (by norm_num)
  have z1 := lit_size hZ (m := 1) (by norm_num)
  have z2 := lit_size hZ (m := 2) (by norm_num)
  have z3 := lit_size hZ (m := 3) (by norm_num)
  have z4 := lit_size hZ (m := 4) (by norm_num)
  have z5 := lit_size hZ (m := 5) (by norm_num)
  have sk : k.size ≤ Z := size_le_of_lt (by omega)
  have sk4 : (k + 4).size ≤ Z := size_le_of_lt (by omega)
  have sk5 : (k + 5).size ≤ Z := size_le_of_lt (by omega)
  have si : i.size ≤ Z := size_le_of_lt (by omega)
  have sj : j.size ≤ Z := size_le_of_lt (by omega)
  have si1 : (i + 1).size ≤ Z := size_le_of_lt hi
  have sj1 : (j + 1).size ≤ Z := size_le_of_lt hj
  have ca : cN i 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have cb : cN j 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  omega

/-- The registers after one position. -/
def regAfter (r : ℕ → ℤ) (k i : ℕ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update r
    6 ((k + 2 : ℕ) : ℤ)) 7 ((k + 3 : ℕ) : ℤ)) 1 ((k + 4 : ℕ) : ℤ)) 0 ((k + 5 : ℕ) : ℤ)) 2 ((i + 1 : ℕ) : ℤ))
    3 ((i + 1 : ℕ) : ℤ)

/-- The state after one position. -/
theorem body_val (s : St) (k c i v a b : ℕ) (h0 : s.reg 0 = k) (h1 : s.reg 1 = c) (h2 : s.reg 2 = i)
    (h3 : s.reg 3 = i) (h5 : s.reg 5 = v) (ha : s.arr 0 i = a) (hb : s.arr 1 i = b) :
    (body.run s).val = ⟨regAfter s.reg k i, s.arr, s.out ++ (fullAdd k a b c).flatMap (gateBits v)⟩ := by
  have v1 := body1_val s k c i i v a b h0 h1 h2 h3 h5 ha hb
  have v2 := body2_val (body1.run s).val k v (by rw [v1]; exact h0) (by rw [v1]; exact h5)
  have v3 := body3_val (body2.run (body1.run s).val).val k i i
    (by rw [v2, v1]; simp (config := { decide := true }) only [Function.update_apply, ↓reduceIte]; exact h0)
    (by rw [v2, v1]; simp (config := { decide := true }) only [Function.update_apply, ↓reduceIte]; exact h2)
    (by rw [v2, v1]; simp (config := { decide := true }) only [Function.update_apply, ↓reduceIte]; exact h3)
  rw [body, run_seq_val, run_seq_val, v3, v2, v1]
  simp only [regAfter, fullAdd, gateBits, ProductSerial.fields, List.flatMap_cons, List.flatMap_nil,
    List.append_assoc, List.append_nil]

/-- The cost of one position: the four additions the package charges, plus the traffic. -/
theorem body_cost (s : St) (k c i v a b Z : ℕ) (h0 : s.reg 0 = k) (h1 : s.reg 1 = c) (h2 : s.reg 2 = i)
    (h3 : s.reg 3 = i) (h5 : s.reg 5 = v) (ha : s.arr 0 i = a) (hb : s.arr 1 i = b)
    (hZ : 3 ≤ Z) (hk : k + 5 < 2 ^ Z) (hc : c < 2 ^ Z) (hi : i + 1 < 2 ^ Z)
    (hv : v < 2 ^ Z) (haZ : a < 2 ^ Z) (hbZ : b < 2 ^ Z) :
    (body.run s).cost ≤ cN k 2 + cN k 3 + cN k 5 + cN k 4 + (10 * v + 2 * cB Z + 120 * Z + 320) := by
  have v1 := body1_val s k c i i v a b h0 h1 h2 h3 h5 ha hb
  have v2 := body2_val (body1.run s).val k v (by rw [v1]; exact h0) (by rw [v1]; exact h5)
  have c1 := body1_cost s k c i i v a b Z h0 h1 h2 h3 h5 ha hb hZ (by omega) hc (by omega) (by omega) hv
    haZ hbZ
  have c2 := body2_cost (body1.run s).val k v Z (by rw [v1]; exact h0) (by rw [v1]; exact h5) hZ (by omega) hv
  have c3 := body3_cost (body2.run (body1.run s).val).val k i i Z
    (by rw [v2, v1]; simp (config := { decide := true }) only [Function.update_apply, ↓reduceIte]; exact h0)
    (by rw [v2, v1]; simp (config := { decide := true }) only [Function.update_apply, ↓reduceIte]; exact h2)
    (by rw [v2, v1]; simp (config := { decide := true }) only [Function.update_apply, ↓reduceIte]; exact h3)
    hZ hk hi hi
  rw [body, run_seq_cost, run_seq_cost]
  omega

/-! ### The loop -/

/-- The words `as`, `bs` from the position `i` of the two arrays, and the registers of the generator. -/
structure Inv (s : St) (as bs : List ℕ) (k c i v : ℕ) : Prop where
  h0 : s.reg 0 = k
  h1 : s.reg 1 = c
  h2 : s.reg 2 = i
  h3 : s.reg 3 = i
  h5 : s.reg 5 = v
  ha : ∀ j (h : j < as.length), s.arr 0 (i + j) = (as[j] : ℕ)
  hb : ∀ j (h : j < bs.length), s.arr 1 (i + j) = (bs[j] : ℕ)

/-- The package's counted cost of one position of the adder. -/
theorem addWC_cost_cons (k a b c : ℕ) (as bs : List ℕ) :
    (addWC k (a :: as) (b :: bs) c).cost =
      cN k 2 + cN k 3 + cN k 5 + cN k 4 + (addWC (k + 5) as bs (k + 4)).cost := by
  simp only [addWC, fullAddC, cost_bind, addN_cost, addN_val, cost_pure]
  omega

/-- **The loop writes the adder, at the package's cost plus the traffic.** -/
theorem iter_addW (cst Z : ℕ) (hZ : 3 ≤ Z) : ∀ (as bs : List ℕ) (s : St) (k c i v : ℕ),
    as.length = bs.length → Inv s as bs k c i v →
    k + 5 * as.length < 2 ^ Z → c < 2 ^ Z → i + as.length < 2 ^ Z → v < 2 ^ Z →
    (∀ x ∈ as, x < 2 ^ Z) → (∀ x ∈ bs, x < 2 ^ Z) →
    (iter body.run cst as.length s).val.out = s.out ++ (addW k as bs c).flatMap (gateBits v) ∧
      (iter body.run cst as.length s).cost ≤
        (addWC k as bs c).cost + as.length * (cst + (10 * v + 2 * cB Z + 120 * Z + 320))
  | [], [], s, k, c, i, v, _, _, _, _, _, _, _, _ => by simp [iter, addW, addWC]
  | [], _ :: _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp at h
  | a :: as, b :: bs, s, k, c, i, v, hl, I, hk, hc, hi, hv, has, hbs => by
    have hl' : as.length = bs.length := by simpa using hl
    simp only [List.length_cons] at hk hi
    have ha0 : s.arr 0 i = a := I.ha 0 (by simp)
    have hb0 : s.arr 1 i = b := I.hb 0 (by simp)
    have hv' := body_val s k c i v a b I.h0 I.h1 I.h2 I.h3 I.h5 ha0 hb0
    have hc' := body_cost s k c i v a b Z I.h0 I.h1 I.h2 I.h3 I.h5 ha0 hb0 hZ (by omega) hc (by omega)
      hv (has a (by simp)) (hbs b (by simp))
    have I' : Inv (body.run s).val as bs (k + 5) (k + 4) (i + 1) v := by
      rw [hv']
      refine ⟨?_, ?_, ?_, ?_, ?_, fun j h => ?_, fun j h => ?_⟩
      · simp (config := { decide := true }) only [regAfter, Function.update_apply, ↓reduceIte]
      · simp (config := { decide := true }) only [regAfter, Function.update_apply, ↓reduceIte]
      · simp (config := { decide := true }) only [regAfter, Function.update_apply, ↓reduceIte]
      · simp (config := { decide := true }) only [regAfter, Function.update_apply, ↓reduceIte]
      · simp (config := { decide := true }) only [regAfter, Function.update_apply, ↓reduceIte]
        exact I.h5
      · have := I.ha (j + 1) (by simp; omega)
        rw [show i + (j + 1) = i + 1 + j by omega] at this
        simpa using this
      · have := I.hb (j + 1) (by simp; omega)
        rw [show i + (j + 1) = i + 1 + j by omega] at this
        simpa using this
    obtain ⟨i1, i2⟩ := iter_addW cst Z hZ as bs (body.run s).val (k + 5) (k + 4) (i + 1) v hl' I'
      (by omega) (by omega) (by omega) hv (fun x hx => has x (by simp [hx]))
      (fun x hx => hbs x (by simp [hx]))
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, iter_succ_val, i1, hv']
      simp only [addW, List.flatMap_append, List.append_assoc]
    · rw [List.length_cons, iter_succ_cost, Nat.succ_mul, addWC_cost_cons]
      omega

/-! ### The generator from its input -/

/-- **The input of the generator**: `k`, `c`, the length and `v` in the registers `0`, `1`, `4`, `5`; the
words `as`, `bs` in the arrays `0`, `1`. -/
def addWIn (k c v : ℕ) (as bs : List ℕ) : Input where
  reg := fun j => if j = 0 then (k : ℤ) else if j = 1 then (c : ℤ) else if j = 4 then (as.length : ℤ)
    else if j = 5 then (v : ℤ) else 0
  arr := fun A j => if A = 0 then ((as.getD j 0 : ℕ) : ℤ) else if A = 1 then ((bs.getD j 0 : ℕ) : ℤ) else 0

/-- **The adder generator of the package in the indexed bit-cost model, transfer form**: from the input
`addWIn`, the program `addWP` writes the serialised gate list of the package's counted generator
`Gen.addWC`, in time at most the package's counted cost plus `len (10 v + 3 cB Z + 100 Z + 250) + 2 Z + 4`. -/
theorem addWP_sim (Z : ℕ) (hZ : 3 ≤ Z) (as bs : List ℕ) (k c v : ℕ) (hl : as.length = bs.length)
    (hk : k + 5 * as.length < 2 ^ Z) (hc : c < 2 ^ Z) (hlen : as.length < 2 ^ Z) (hv : v < 2 ^ Z)
    (has : ∀ x ∈ as, x < 2 ^ Z) (hbs : ∀ x ∈ bs, x < 2 ^ Z) :
    Writes addWP (addWIn k c v as bs) (ProductSerial.emit v (addWC k as bs c).val).val
      ((addWC k as bs c).cost + as.length * (10 * v + 3 * cB Z + 120 * Z + 320) + (2 * Z + 4)) := by
  have I : Inv (St.init (addWIn k c v as bs)) as bs k c 0 v := by
    refine ⟨by simp [St.init, addWIn], by simp [St.init, addWIn], by simp [St.init, addWIn],
      by simp [St.init, addWIn], by simp [St.init, addWIn], fun j h => ?_, fun j h => ?_⟩
    · simp [St.init, addWIn, List.getElem?_eq_getElem h]
    · simp [St.init, addWIn, List.getElem?_eq_getElem h]
  have h4 : (St.init (addWIn k c v as bs)).reg 4 = (as.length : ℤ) := by simp [St.init, addWIn]
  have hc1 : cN as.length 1 ≤ cB Z := cN_le_cB hlen (by
    have : (2 : ℕ) ^ 3 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
    omega)
  obtain ⟨i1, i2⟩ := iter_addW (cN as.length 1) Z hZ as bs _ k c 0 v hl I hk hc (by omega) hv has hbs
  have hsz : (as.length).size ≤ Z := size_le_of_lt hlen
  have h4s : Nat.size 4 ≤ Z := lit_size hZ (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [addWP, run_rep_val, addWC_val, emit_val]
    simp only [Arg.val, h4, Int.toNat_natCast]
    simpa [St.init] using i1
  · rw [addWP, run_rep_cost]
    simp only [Arg.val, Arg.cost, h4, Int.toNat_natCast, acc_nat]
    have : as.length * (cN as.length 1 + (10 * v + 2 * cB Z + 120 * Z + 320)) ≤
        as.length * (10 * v + 3 * cB Z + 120 * Z + 320) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- **The adder generator, absolute bound**: with the package's bound `Gen.addWC_cost_le`, at most
`len (10 v + 7 cB Z + 100 Z + 250) + 2 Z + 4`. -/
theorem addWP_writes (Z : ℕ) (hZ : 3 ≤ Z) (as bs : List ℕ) (k c v : ℕ) (hl : as.length = bs.length)
    (hk : k + 5 * as.length < 2 ^ Z) (hc : c < 2 ^ Z) (hlen : as.length < 2 ^ Z) (hv : v < 2 ^ Z)
    (has : ∀ x ∈ as, x < 2 ^ Z) (hbs : ∀ x ∈ bs, x < 2 ^ Z) :
    Writes addWP (addWIn k c v as bs) (ProductSerial.emit v (addWC k as bs c).val).val
      (as.length * (10 * v + 7 * cB Z + 120 * Z + 320) + (2 * Z + 4)) := by
  refine (addWP_sim Z hZ as bs k c v hl hk hc hlen hv has hbs).mono ?_
  have h := addWC_cost_le (Z := Z) k as bs c hk
  have e : as.length * (10 * v + 7 * cB Z + 120 * Z + 320) =
      as.length * (4 * cB Z) + as.length * (10 * v + 3 * cB Z + 120 * Z + 320) := by ring
  omega

end Kill

end IBC

end LinearQuerySynthesis

