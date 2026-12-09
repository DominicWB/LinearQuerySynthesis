/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Combined.SerialEvaluation

set_option autoImplicit false

/-!
# Evaluating the serialised gate list in `O((A + G) v)` indexed bit operations

(`evalBits` loads all `A` address-input bits before the `G`-gate pass, giving `O((A + G) v)`
overall and `O(G v)` for the gate pass or whenever `A = O(G)`.)

`SerialEval.evalRun` runs the serialised refined oracle circuit with a generic interpreter that rebuilds every
`v`-bit wire identifier by repeated arithmetic, at `O(v³)` per gate. Here the reader instead takes the `v` bits of a
wire field off the tape and uses them, as they stand, as the address of an indexed access.

**The model.** A memory of one-bit cells indexed by bit strings (cells start at `0`), and a tape of bits. The
primitive operations and their charges:

* consuming one bit of the tape: `1` (`takeC`);
* an indexed read or write of a cell, the address given as a string of `v` bits: `v + 1`, one unit per address bit
  and one for the access (`rdC`, `wrC`);
* incrementing the write cursor, a string of `v` bits kept little-endian: one unit per bit visited, at most `v + 1`
  (`incC`);
* the Boolean operation of a gate on two bits, selected by its three-bit tag: `1`.

Numeric decoding (`num addr` in `rdC`/`wrC`) defines the semantics of primitive bit-string cell access at assigned charge `addr.length + 1` (no arithmetic wire-number reconstruction is performed by the gate loop); loop control over the `G` gates, delivering and traversing the `A`-bit address input list, and the initialized `v`-bit zero cursor are evaluator-model primitives, and nothing else is uncharged.

* `BitEval.stream_spec`, `BitEval.stream_cost`: for `num cur + G < 2 ^ cur.length` (preventing cursor wraparound) and
  `cur.length = v`, the `G` gates on the tape are executed exactly (`SLC.run`), at most `6 v + 8` per gate;
* `BitEval.evalBits_spec`: for a nonempty gate list (`0 < G`) with `2 < 2^v`, `A + G < 2^v`, and every gate reading below `2^v`, with the `A` input bits loaded first (`2 v + 2` per bit), the evaluator returns the value
  of wire `A + G - 1` (the last gate), at a cost of at most `A (2 v + 2) + G (6 v + 8)`;
* **`BitEval.refined_val`, `BitEval.refined_cost`**: for every admissible input (`AddrP.Adm n p U_in`), on the
  serialised refined oracle circuit `SerialEval.bits` (`v = 3 + ⌈log₂(A + G + 1)⌉`) the evaluator returns
  `PrmB.oracleBit n p U_in a` at every address, at a cost of at most `A (2 v + 2) + G (6 v + 8)` indexed bit operations;
* `BitEval.refined_cost_fixed`: at fixed `p` and for every admissible input (`AddrP.Adm n p U_in`), the cost is `O(N³ (n + 1)³)`.

The evaluation starts from the written bit string; the cost of constructing the gate list and of writing it is not
counted here.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace BitEval

open SLC Gen Exec RandomSubcubic

/-! ### Bit strings -/

/-- The number of a little-endian bit string. -/
def num : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * num bs

theorem num_lt : ∀ bs : List Bool, num bs < 2 ^ bs.length
  | [] => by simp [num]
  | b :: bs => by
    have := num_lt bs
    rw [List.length_cons, pow_succ]
    simp only [num]
    split <;> omega

theorem num_replicate : ∀ v : ℕ, num (List.replicate v false) = 0
  | 0 => rfl
  | v + 1 => by simp [List.replicate_succ, num, num_replicate v]

/-- The fixed-width reader of the serialisation reads the number of the first `v` bits. -/
theorem readWord_eq : ∀ (v : ℕ) (xs : List Bool),
    ProductSerial.readWord v xs = (num (xs.take v), xs.drop v)
  | 0, xs => by simp [ProductSerial.readWord, num]
  | _ + 1, [] => by simp [ProductSerial.readWord, num]
  | v + 1, x :: xs => by
    simp only [ProductSerial.readWord, readWord_eq v xs, List.take_succ_cons, List.drop_succ_cons, num]

/-! ### The primitive operations -/

/-- The memory: one bit per cell. -/
abbrev Mem := ℕ → ZMod 2

/-- **Consuming `v` bits of the tape**: one unit per bit consumed, plus one unit if end of tape is encountered while bits are still requested (e.g. `takeC 1 []` costs `1`; the serialized-circuit bound is unaffected). -/
def takeC : ℕ → List Bool → Cnt (List Bool × List Bool)
  | 0, bs => ⟨([], bs), 0⟩
  | _ + 1, [] => ⟨([], []), 1⟩
  | v + 1, b :: bs => do
    let r ← takeC v bs
    (⟨(b :: r.1, r.2), 1⟩ : Cnt (List Bool × List Bool))

theorem takeC_val : ∀ (v : ℕ) (bs : List Bool), (takeC v bs).val = (bs.take v, bs.drop v)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | v + 1, b :: bs => by simp [takeC, takeC_val v bs]

theorem takeC_cost : ∀ (v : ℕ) (bs : List Bool), (takeC v bs).cost ≤ v
  | 0, _ => le_rfl
  | _ + 1, [] => by simp only [takeC, cost_mk']; omega
  | v + 1, b :: bs => by
    have := takeC_cost v bs
    simp only [takeC, cost_bind]
    omega

/-- **An indexed read**: the cell at the address spelled by the bits `addr`; one unit per address bit and one for
the access. -/
def rdC (m : Mem) (addr : List Bool) : Cnt (ZMod 2) := ⟨m (num addr), addr.length + 1⟩

/-- **An indexed write.** -/
def wrC (m : Mem) (addr : List Bool) (b : ZMod 2) : Cnt Mem := ⟨Function.update m (num addr) b, addr.length + 1⟩

/-- **Incrementing the cursor** (little-endian), one unit per bit visited. -/
def incC : List Bool → Cnt (List Bool)
  | [] => ⟨[], 1⟩
  | false :: bs => ⟨true :: bs, 1⟩
  | true :: bs => do
    let r ← incC bs
    (⟨false :: r, 1⟩ : Cnt (List Bool))

theorem incC_length : ∀ bs : List Bool, (incC bs).val.length = bs.length
  | [] => rfl
  | false :: _ => rfl
  | true :: bs => by simp [incC, incC_length bs]

theorem incC_num : ∀ bs : List Bool, num bs + 1 < 2 ^ bs.length → num (incC bs).val = num bs + 1
  | [] => fun h => by simp [num] at h
  | false :: bs => fun _ => by simp [incC, num]; omega
  | true :: bs => fun h => by
    have hb : num bs + 1 < 2 ^ bs.length := by
      simp [num, pow_succ] at h; omega
    simp [incC, num, incC_num bs hb]
    omega

theorem incC_cost : ∀ bs : List Bool, (incC bs).cost ≤ bs.length + 1
  | [] => le_rfl
  | false :: _ => by simp [incC]
  | true :: bs => by
    have := incC_cost bs
    simp only [incC, cost_bind, List.length_cons]
    omega

/-- The Boolean operation of a gate with tag `t` on the bits at its two fields (as `ProductSerial.make`). -/
def opB : ℕ → ZMod 2 → ZMod 2 → ZMod 2
  | 0, _, _ => 0
  | 1, _, _ => 1
  | 2, x, _ => 1 + x
  | 3, x, y => x * y
  | _ + 4, x, y => x + y

theorem opB_make (m : Mem) (t l r : ℕ) : opB t (m l) (m r) = (ProductSerial.make t l r).val m := by
  match t with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

/-! ### One gate, and the stream of gates -/

/-- **One gate**: the tag and the two wire fields off the tape, two indexed reads at the fields as addresses, the
operation, an indexed write at the cursor and the increment of the cursor. The state is the memory, the cursor, the
rest of the tape and the value just written. -/
def stepC (v : ℕ) (m : Mem) (cur bs : List Bool) : Cnt (Mem × List Bool × List Bool × ZMod 2) := do
  let t ← takeC 3 bs
  let l ← takeC v t.2
  let r ← takeC v l.2
  let x ← rdC m l.1
  let y ← rdC m r.1
  let z ← (⟨opB (num t.1) x y, 1⟩ : Cnt (ZMod 2))
  let m' ← wrC m cur z
  let c' ← incC cur
  pure (m', c', r.2, z)

theorem stepC_val (v : ℕ) (m : Mem) (cur bs : List Bool) :
    (stepC v m cur bs).val = (Function.update m (num cur) ((ProductSerial.parseGate v bs).1.val m),
      (incC cur).val, (ProductSerial.parseGate v bs).2, (ProductSerial.parseGate v bs).1.val m) := by
  simp only [stepC, val_bind, takeC_val, rdC, wrC, val_pure, ProductSerial.parseGate, readWord_eq, opB_make]

theorem stepC_cost (v : ℕ) (m : Mem) (cur bs : List Bool) (hc : cur.length = v) :
    (stepC v m cur bs).cost ≤ 6 * v + 8 := by
  have h1 := takeC_cost 3 bs
  have h2 := takeC_cost v (takeC 3 bs).val.2
  have h3 := takeC_cost v (takeC v (takeC 3 bs).val.2).val.2
  have h4 := incC_cost cur
  have l1 : ((takeC v (takeC 3 bs).val.2).val.1).length ≤ v := by
    rw [takeC_val]; exact List.length_take_le _ _
  have l2 : ((takeC v (takeC v (takeC 3 bs).val.2).val.2).val.1).length ≤ v := by
    rw [takeC_val]; exact List.length_take_le _ _
  simp only [stepC, cost_bind, rdC, wrC, cost_pure]
  omega

/-- **The stream of `G` gates.** -/
def streamC (v : ℕ) : ℕ → Mem → List Bool → List Bool → ZMod 2 → Cnt (Mem × List Bool × List Bool × ZMod 2)
  | 0, m, cur, bs, z => pure (m, cur, bs, z)
  | G + 1, m, cur, bs, _ => do
    let s ← stepC v m cur bs
    streamC v G s.1 s.2.1 s.2.2.1 s.2.2.2

/-- **The stream executes the parsed gates**: gate `j` writes wire `num cur + j`, and the last value is that of
the last gate. -/
theorem stream_spec (v : ℕ) : ∀ (G : ℕ) (m : Mem) (cur bs : List Bool) (z : ZMod 2),
    num cur + G < 2 ^ cur.length →
    (streamC v G m cur bs z).val.1 = run m (num cur) (ProductSerial.parse v G bs).1 ∧
      (streamC v G m cur bs z).val.2.2.1 = (ProductSerial.parse v G bs).2 ∧
      (0 < G → (streamC v G m cur bs z).val.2.2.2 =
        run m (num cur) (ProductSerial.parse v G bs).1 (num cur + G - 1))
  | 0, m, cur, bs, z, _ => ⟨rfl, rfl, fun h => absurd h (lt_irrefl 0)⟩
  | G + 1, m, cur, bs, z, h => by
    have hn := incC_num cur (by omega)
    have hl := incC_length cur
    obtain ⟨i1, i2, i3⟩ := stream_spec v G (Function.update m (num cur)
      ((ProductSerial.parseGate v bs).1.val m)) (incC cur).val (ProductSerial.parseGate v bs).2
      ((ProductSerial.parseGate v bs).1.val m) (by rw [hn, hl]; omega)
    rw [hn] at i1 i3
    have hp : ProductSerial.parse v (G + 1) bs = ((ProductSerial.parseGate v bs).1 ::
        (ProductSerial.parse v G (ProductSerial.parseGate v bs).2).1,
        (ProductSerial.parse v G (ProductSerial.parseGate v bs).2).2) := rfl
    simp only [streamC, val_bind, stepC_val, hp]
    refine ⟨by rw [i1, run_cons], i2, fun _ => ?_⟩
    rcases Nat.eq_zero_or_pos G with hG | hG
    · subst hG
      show (ProductSerial.parseGate v bs).1.val m = _
      rw [show num cur + (0 + 1) - 1 = num cur by omega]
      simp only [ProductSerial.parse, run_cons, run_nil, Function.update_self]
    · rw [i3 hG, run_cons]
      congr 1
      omega

theorem stream_cost (v : ℕ) : ∀ (G : ℕ) (m : Mem) (cur bs : List Bool) (z : ZMod 2), cur.length = v →
    (streamC v G m cur bs z).cost ≤ G * (6 * v + 8)
  | 0, _, _, _, _, _ => by simp [streamC]
  | G + 1, m, cur, bs, z, hc => by
    have h1 := stepC_cost v m cur bs hc
    have h2 := stream_cost v G (stepC v m cur bs).val.1 (stepC v m cur bs).val.2.1 (stepC v m cur bs).val.2.2.1
      (stepC v m cur bs).val.2.2.2 (by rw [stepC_val, incC_length, hc])
    simp only [streamC, cost_bind]
    rw [Nat.succ_mul]
    omega

/-! ### Loading the input -/

/-- **Loading the input bits** at the cursor, one indexed write and one increment per bit. -/
def loadC : List (ZMod 2) → Mem → List Bool → Cnt (Mem × List Bool)
  | [], m, cur => pure (m, cur)
  | x :: xs, m, cur => do
    let m' ← wrC m cur x
    let c' ← incC cur
    loadC xs m' c'

/-- Loading is running the constant gates of the input bits. -/
theorem load_spec : ∀ (xs : List (ZMod 2)) (m : Mem) (cur : List Bool), num cur + xs.length < 2 ^ cur.length →
    (loadC xs m cur).val.1 = run m (num cur) (xs.map Gt.const) ∧
      num (loadC xs m cur).val.2 = num cur + xs.length ∧ (loadC xs m cur).val.2.length = cur.length
  | [], m, cur, _ => ⟨rfl, rfl, rfl⟩
  | x :: xs, m, cur, h => by
    have hn := incC_num cur (by simp at h; omega)
    have hl := incC_length cur
    obtain ⟨i1, i2, i3⟩ := load_spec xs (Function.update m (num cur) x) (incC cur).val
      (by rw [hn, hl]; simp at h; omega)
    simp only [loadC, val_bind, wrC, List.map_cons, run_cons, List.length_cons]
    rw [hn] at i1 i2
    refine ⟨i1, by rw [i2]; ring, by rw [i3, hl]⟩

theorem load_cost (v : ℕ) : ∀ (xs : List (ZMod 2)) (m : Mem) (cur : List Bool), cur.length = v →
    (loadC xs m cur).cost ≤ xs.length * (2 * v + 2)
  | [], _, _, _ => by simp [loadC]
  | x :: xs, m, cur, hc => by
    have h1 := incC_cost cur
    have h2 := load_cost v xs (Function.update m (num cur) x) (incC cur).val (by rw [incC_length, hc])
    simp only [loadC, cost_bind, wrC, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- The constant gates of the input bits, run from zero, give the input bits at wires `0, …, K - 1` and zero
above. -/
theorem run_inputs {K : ℕ} (a : Fin K → ZMod 2) :
    run (fun _ => 0) 0 ((List.ofFn a).map Gt.const) = fun t => if h : t < K then a ⟨t, h⟩ else 0 := by
  funext t
  set L := (List.ofFn a).map Gt.const with hL
  have hlen : L.length = K := by simp [L]
  by_cases ht : t < K
  · have htl : t < L.length := by omega
    have hsplit : L = L.take t ++ L[t] :: L.drop (t + 1) := by
      rw [← List.drop_eq_getElem_cons htl, List.take_append_drop]
    have hg := run_get (fun _ => 0) 0 (L.take t) (L.drop (t + 1)) L[t]
    rw [← hsplit, List.length_take, Nat.min_eq_left htl.le, Nat.zero_add] at hg
    rw [hg]
    simp [L, ht, Gt.val]
  · rw [run_ge _ 0 L (by omega)]
    simp [ht]

/-! ### The evaluator -/

/-- **The evaluator**: load the input at wires `0, …, A - 1`, execute the `G` gates on the tape, return the value
of the last gate. The memory starts at zero and the cursor at the string of `v` zeros. -/
def evalBits (v G : ℕ) (inp : List (ZMod 2)) (code : List Bool) : Cnt (ZMod 2) := do
  let s ← loadC inp (fun _ => 0) (List.replicate v false)
  let t ← streamC v G s.1 s.2 code 0
  pure t.2.2.2

/-- **The evaluator on a serialised gate list** (`0 < G`, `2 < 2^v`, `A + G < 2^v`, every gate reading below `2^v`):
returns wire `A + G - 1` (the last gate) at cost at most `A (2 v + 2) + G (6 v + 8)`. -/
theorem evalBits_spec (v : ℕ) (inp : List (ZMod 2)) (gs : List Gt) (hfit : inp.length + gs.length < 2 ^ v)
    (hg : ∀ g ∈ gs, g.Reads (2 ^ v)) (hv : 2 < 2 ^ v) (hG : 0 < gs.length) :
    (evalBits v gs.length inp (ProductSerial.emit v gs).val).val =
        run (run (fun _ => 0) 0 (inp.map Gt.const)) inp.length gs (inp.length + gs.length - 1) ∧
      (evalBits v gs.length inp (ProductSerial.emit v gs).val).cost ≤
        inp.length * (2 * v + 2) + gs.length * (6 * v + 8) := by
  have hz := num_replicate v
  have hlz : (List.replicate v false).length = v := List.length_replicate
  obtain ⟨l1, l2, l3⟩ := load_spec inp (fun _ => 0) (List.replicate v false) (by rw [hz, hlz]; omega)
  rw [hz] at l1 l2
  have hround := (ProductSerial.serialises v gs hv hg).1
  obtain ⟨-, -, s3⟩ := stream_spec v gs.length (loadC inp (fun _ => 0) (List.replicate v false)).val.1
    (loadC inp (fun _ => 0) (List.replicate v false)).val.2 (ProductSerial.emit v gs).val 0
    (by rw [l2, l3, hlz]; omega)
  rw [hround, l2] at s3
  have c1 := load_cost v inp (fun _ => 0) (List.replicate v false) hlz
  have c2 := stream_cost v gs.length (loadC inp (fun _ => 0) (List.replicate v false)).val.1
    (loadC inp (fun _ => 0) (List.replicate v false)).val.2 (ProductSerial.emit v gs).val 0 (by rw [l3, hlz])
  refine ⟨?_, ?_⟩
  · simp only [evalBits, val_bind, val_pure]
    rw [s3 hG, l1]
    simp only [Nat.zero_add]
  · simp only [evalBits, cost_bind, cost_pure, Nat.add_zero]
    omega

/-! ### The charge of an indexed access, realised by a binary trie

The memory of the cells `0, …, 2^v - 1` as a binary trie of depth `v`, branching on the address bits from the least
significant. Reading or writing a cell walks the `v` levels, one unit per level and one at the leaf: exactly the
charge `v + 1` of `rdC` and `wrC`. -/

/-- A binary trie of bits. -/
inductive Trie
  | lf : ZMod 2 → Trie
  | nd : Trie → Trie → Trie

namespace Trie

/-- The trie of depth `v` holding the cells `m 0, …, m (2^v - 1)`. -/
def ofMem : ℕ → Mem → Trie
  | 0, m => lf (m 0)
  | v + 1, m => nd (ofMem v fun i => m (2 * i)) (ofMem v fun i => m (2 * i + 1))

/-- **Reading a cell**: one unit per level and one at the leaf. -/
def getC : Trie → List Bool → Cnt (ZMod 2)
  | lf b, _ => ⟨b, 1⟩
  | nd _ _, [] => ⟨0, 1⟩
  | nd l r, x :: xs => do
    let y ← (if x then r else l).getC xs
    (⟨y, 1⟩ : Cnt (ZMod 2))

/-- **Writing a cell**: one unit per level and one at the leaf. -/
def setC : Trie → List Bool → ZMod 2 → Cnt Trie
  | lf _, _, b => ⟨lf b, 1⟩
  | nd l r, [], _ => ⟨nd l r, 1⟩
  | nd l r, true :: xs, b => do
    let r' ← r.setC xs b
    (⟨nd l r', 1⟩ : Cnt Trie)
  | nd l r, false :: xs, b => do
    let l' ← l.setC xs b
    (⟨nd l' r, 1⟩ : Cnt Trie)

theorem getC_ofMem : ∀ (v : ℕ) (m : Mem) (addr : List Bool), addr.length = v →
    ((ofMem v m).getC addr).val = m (num addr) ∧ ((ofMem v m).getC addr).cost = addr.length + 1
  | 0, m, [], _ => ⟨rfl, rfl⟩
  | v + 1, m, x :: xs, h => by
    have hx : xs.length = v := by simpa using h
    cases x with
    | true =>
      obtain ⟨h1, h2⟩ := getC_ofMem v (fun i => m (2 * i + 1)) xs hx
      have e : (ofMem (v + 1) m).getC (true :: xs) =
          ((ofMem v fun i => m (2 * i + 1)).getC xs >>= fun y => (⟨y, 1⟩ : Cnt (ZMod 2))) := rfl
      rw [e, val_bind, cost_bind, h1, cost_mk', h2]
      refine ⟨?_, by simp⟩
      congr 1
      simp only [num, ↓reduceIte]
      omega
    | false =>
      obtain ⟨h1, h2⟩ := getC_ofMem v (fun i => m (2 * i)) xs hx
      have e : (ofMem (v + 1) m).getC (false :: xs) =
          ((ofMem v fun i => m (2 * i)).getC xs >>= fun y => (⟨y, 1⟩ : Cnt (ZMod 2))) := rfl
      rw [e, val_bind, cost_bind, h1, cost_mk', h2]
      refine ⟨?_, by simp⟩
      congr 1
      simp [num]

/-- **The indexed read is the walk of the trie**, value and cost. -/
theorem rdC_eq (v : ℕ) (m : Mem) (addr : List Bool) (h : addr.length = v) :
    (ofMem v m).getC addr = rdC m addr := by
  obtain ⟨h1, h2⟩ := getC_ofMem v m addr h
  show (⟨((ofMem v m).getC addr).val, ((ofMem v m).getC addr).cost⟩ : Cnt (ZMod 2)) = _
  rw [h1, h2]; rfl

theorem setC_ofMem : ∀ (v : ℕ) (m : Mem) (addr : List Bool) (b : ZMod 2), addr.length = v →
    ((ofMem v m).setC addr b).val = ofMem v (Function.update m (num addr) b) ∧
      ((ofMem v m).setC addr b).cost = addr.length + 1
  | 0, m, [], b, _ => ⟨by simp [ofMem, setC, num], rfl⟩
  | v + 1, m, x :: xs, b, h => by
    have hx : xs.length = v := by simpa using h
    cases x with
    | true =>
      obtain ⟨h1, h2⟩ := setC_ofMem v (fun i => m (2 * i + 1)) xs b hx
      have e : (ofMem (v + 1) m).setC (true :: xs) b =
          ((ofMem v fun i => m (2 * i + 1)).setC xs b >>= fun r' =>
            (⟨nd (ofMem v fun i => m (2 * i)) r', 1⟩ : Cnt Trie)) := rfl
      rw [e, val_bind, cost_bind, h1, val_mk', cost_mk', h2]
      refine ⟨?_, by simp⟩
      have hn : num (true :: xs) = 2 * num xs + 1 := by simp only [num, ↓reduceIte]; omega
      rw [hn]
      show nd _ _ = nd _ _
      congr 1
      · congr 1; funext i; rw [Function.update_of_ne (by omega)]
      · congr 1; funext i
        simp only [Function.update_apply]
        split_ifs with e1 e2 e2 <;> first | rfl | omega
    | false =>
      obtain ⟨h1, h2⟩ := setC_ofMem v (fun i => m (2 * i)) xs b hx
      have e : (ofMem (v + 1) m).setC (false :: xs) b =
          ((ofMem v fun i => m (2 * i)).setC xs b >>= fun l' =>
            (⟨nd l' (ofMem v fun i => m (2 * i + 1)), 1⟩ : Cnt Trie)) := rfl
      rw [e, val_bind, cost_bind, h1, val_mk', cost_mk', h2]
      refine ⟨?_, by simp⟩
      have hn : num (false :: xs) = 2 * num xs := by simp [num]
      rw [hn]
      show nd _ _ = nd _ _
      congr 1
      · congr 1; funext i
        simp only [Function.update_apply]
        split_ifs with e1 e2 e2 <;> first | rfl | omega
      · congr 1; funext i; rw [Function.update_of_ne (by omega)]

/-- **The indexed write is the walk of the trie**: the trie of the updated memory, at the cost of `wrC`. -/
theorem wrC_eq (v : ℕ) (m : Mem) (addr : List Bool) (b : ZMod 2) (h : addr.length = v) :
    ((ofMem v m).setC addr b).val = ofMem v (wrC m addr b).val ∧
      ((ofMem v m).setC addr b).cost = (wrC m addr b).cost := by
  obtain ⟨h1, h2⟩ := setC_ofMem v m addr b h
  exact ⟨h1, h2⟩

end Trie

/-! ### The refined oracle circuit -/

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

section Defs

variable (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))

/-- **The serialised refined oracle circuit, evaluated in the indexed bit-cost model** at the address `a`. -/
noncomputable def refinedEval (a : Fin (Bin.PrmB.width n p) → ZMod 2) : Cnt (ZMod 2) :=
  evalBits (SerialEval.width n p Uin) (AddrM.oracleCircR n p Uin).gates.length (List.ofFn a)
    (SerialEval.bits n p Uin).val

end Defs

theorem gates_pos : 0 < (AddrM.oracleCircR n p Uin).gates.length := by
  simp only [AddrM.oracleCircR, List.length_append, List.length_map, List.length_singleton]
  omega

theorem fit_width : Bin.PrmB.width n p + (AddrM.oracleCircR n p Uin).gates.length < 2 ^ SerialEval.width n p Uin := by
  have hh := Nat.le_pow_clog (by decide : 1 < 2)
    (Bin.PrmB.width n p + (AddrM.oracleCircR n p Uin).gates.length + 1)
  have hm : 2 ^ Nat.clog 2 (Bin.PrmB.width n p + (AddrM.oracleCircR n p Uin).gates.length + 1) ≤
      2 ^ SerialEval.width n p Uin :=
    Nat.pow_le_pow_right (by decide) (by unfold SerialEval.width EvaluateBit.width; omega)
  omega

theorem two_lt_width : 2 < 2 ^ SerialEval.width n p Uin :=
  lt_of_lt_of_le (by decide : 2 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) SerialEval.three_le_width)

/-- **The evaluator returns the refined oracle bit** at every address. -/
theorem refined_val (hA : AddrP.Adm n p Uin) (a : Fin (Bin.PrmB.width n p) → ZMod 2) :
    (refinedEval n p Uin a).val = Bin.PrmB.oracleBit n p Uin a := by
  obtain ⟨h1, -⟩ := evalBits_spec (SerialEval.width n p Uin) (List.ofFn a) (AddrM.oracleCircR n p Uin).gates
    (by rw [List.length_ofFn]; exact fit_width) (SerialEval.reads_fit hA) two_lt_width gates_pos
  unfold refinedEval SerialEval.bits
  rw [h1, run_inputs, List.length_ofFn, ← refined_oracle_circuit n p Uin hA a, BCirc.eval, SerialEval.out_eq]

/-- **The cost of the evaluation**: at most `A (2 v + 2) + G (6 v + 8)` indexed bit operations, `A` the address
bits, `G` the gates and `v` the field width of the serialisation. -/
theorem refined_cost (hA : AddrP.Adm n p Uin) (a : Fin (Bin.PrmB.width n p) → ZMod 2) :
    (refinedEval n p Uin a).cost ≤
      Bin.PrmB.width n p * (2 * SerialEval.width n p Uin + 2) +
        (AddrM.oracleCircR n p Uin).gates.length * (6 * SerialEval.width n p Uin + 8) := by
  obtain ⟨-, h2⟩ := evalBits_spec (SerialEval.width n p Uin) (List.ofFn a) (AddrM.oracleCircR n p Uin).gates
    (by rw [List.length_ofFn]; exact fit_width) (SerialEval.reads_fit hA) two_lt_width gates_pos
  rw [List.length_ofFn] at h2
  exact h2

/-- **At fixed `p` the evaluation costs `O(N³ (n + 1)³)`** indexed bit operations. -/
theorem refined_cost_fixed (p : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      AddrP.Adm n p Uin → ∀ a : Fin (Bin.PrmB.width n p) → ZMod 2,
        (refinedEval n p Uin a).cost ≤ C * ((2 ^ n) ^ 3 * (n + 1) ^ 3) := by
  obtain ⟨C₁, CG, K, h⟩ := SerialEval.fixed_sizes p
  refine ⟨8 * C₁ * K, fun n Uin hA a => (refined_cost hA a).trans ?_⟩
  obtain ⟨h1, -, h3⟩ := h n Uin hA
  have hw := SerialEval.three_le_width (n := n) (p := p) (Uin := Uin)
  have hK : 4 ≤ K * (n + 1) := by omega
  set A := Bin.PrmB.width n p
  set G := (AddrM.oracleCircR n p Uin).gates.length
  set v := SerialEval.width n p Uin
  set m := (2 ^ n) ^ 3 * (n + 1) ^ 2
  have e1 : A * (2 * v + 2) + G * (6 * v + 8) ≤ (A + G + 4) * (6 * v + 8) := by nlinarith
  have e2 : 6 * v + 8 ≤ 8 * (K * (n + 1)) := by omega
  calc A * (2 * v + 2) + G * (6 * v + 8) ≤ (A + G + 4) * (6 * v + 8) := e1
    _ ≤ (C₁ * m) * (8 * (K * (n + 1))) := Nat.mul_le_mul h1 e2
    _ = 8 * C₁ * K * ((2 ^ n) ^ 3 * (n + 1) ^ 3) := by simp only [m]; ring

end BitEval

end Refined

end LinearQuerySynthesis
