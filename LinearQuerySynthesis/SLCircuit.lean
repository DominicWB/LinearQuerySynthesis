/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.BoolFormula
import Mathlib.Tactic.Linarith

/-!
# Straight-line Boolean circuits with sharing

The circuit model for generated Boolean circuits of the classical oracle, and the first gadgets of
the row-selection stage. A **straight-line circuit** is a list of gates of fan-in at most two
(`NOT`, `AND`, `XOR`, constants); gate `j` writes wire `k + j` and reads earlier wires by number,
so a wire may feed any number of later gates (unbounded fan-out, sharing). Unlike the formulas of
`BoolFormula.lean`, a value computed once can be read many times, which the row-selection stage
needs (the same Gram matrix and inverses are read for every candidate row).

* `Gt`, `Gt.val`, `run`: gates and the wire values after running a list of gates on the first `k`
  wires; `run_lt` (earlier wires are unchanged), `run_append`, and `run_spec`: in a well-formed
  list (`WF`: every gate reads only earlier wires) wire `k + j` holds the value of gate `j` on the
  final wire values.
* `numW w ws`: the number with little-endian bits on the wires `ws` (`numW_lt`, `numW_run`).
* Gadgets, each a function of the first free wire `k` and its input wires, with **correctness**
  (`*_spec`) and **size** (`*_length`, the number of gates):
  * `fullAdd` (5 gates: `sum + 2 carry = a + b + c`), `addW` (ripple-carry addition of two `n`-bit
    words and a carry, `5n` gates: `sum + 2^n carry = a + b + c`);
  * `notW` (`n` gates: `¬a + a + 1 = 2^n`), `leW` (the comparison `[a ≤ b]` as the carry of
    `b + ¬a + 1`, `6n + 1` gates);
  * `muxW` (the word `a` or `b` by a control bit, `3n` gates);
  * `firstW` (the one-hot indicator `ohf` of the first raised flag among `d`, `5d` gates;
    `ohf_eq_one_iff`: output `i` is `1` exactly when flag `i` is the first raised flag), and
    `selBit` (the parity `⊕_i g_i b_i`, i.e. the bit of the candidate picked by a one-hot vector,
    `2d` gates).

These are the access patterns of the greedy row choice: a comparison of a score with a threshold
per candidate, the first accepted candidate, and the reading of its row.
-/

namespace LinearQuerySynthesis

namespace SLC

/-- A gate of a straight-line circuit, reading earlier wires by number. -/
inductive Gt where
  | const : ZMod 2 → Gt
  | not : ℕ → Gt
  | and : ℕ → ℕ → Gt
  | xor : ℕ → ℕ → Gt

/-- The value of a gate on the wire values `w`. -/
def Gt.val (w : ℕ → ZMod 2) : Gt → ZMod 2
  | const b => b
  | not i => 1 + w i
  | and i j => w i * w j
  | xor i j => w i + w j

/-- The wires read by a gate are below `k`. -/
def Gt.Reads (k : ℕ) : Gt → Prop
  | const _ => True
  | not i => i < k
  | and i j => i < k ∧ j < k
  | xor i j => i < k ∧ j < k

/-- **Running gates**: gate `j` of the list writes wire `k + j`. -/
def run (w : ℕ → ZMod 2) (k : ℕ) : List Gt → ℕ → ZMod 2
  | [] => w
  | g :: gs => run (Function.update w k (g.val w)) (k + 1) gs

theorem run_nil (w : ℕ → ZMod 2) (k : ℕ) : run w k [] = w := rfl

theorem run_cons (w : ℕ → ZMod 2) (k : ℕ) (g : Gt) (gs : List Gt) :
    run w k (g :: gs) = run (Function.update w k (g.val w)) (k + 1) gs := rfl

theorem run_append (w : ℕ → ZMod 2) (k : ℕ) (gs hs : List Gt) :
    run w k (gs ++ hs) = run (run w k gs) (k + gs.length) hs := by
  induction gs generalizing w k with
  | nil => simp [run]
  | cons g gs ih =>
    rw [List.cons_append, run_cons, ih, run_cons, List.length_cons]
    congr 1; omega

/-- **Earlier wires are unchanged.** -/
theorem run_lt (w : ℕ → ZMod 2) (k : ℕ) (gs : List Gt) {i : ℕ} (hi : i < k) :
    run w k gs i = w i := by
  induction gs generalizing w k with
  | nil => rfl
  | cons g gs ih =>
    rw [run_cons, ih _ _ (by omega), Function.update_of_ne (by omega)]

/-- The value written by the first gate. -/
theorem run_cons_self (w : ℕ → ZMod 2) (k : ℕ) (g : Gt) (gs : List Gt) :
    run w k (g :: gs) k = g.val w := by
  rw [run_cons, run_lt _ _ _ (by omega), Function.update_self]

/-- The value of wire `k + j` written by gate `j` of a list, if the later gates leave it. -/
theorem run_get (w : ℕ → ZMod 2) (k : ℕ) (gs hs : List Gt) (g : Gt) :
    run w k (gs ++ g :: hs) (k + gs.length) = g.val (run w k gs) := by
  rw [run_append, run_cons_self]

theorem Gt.val_congr {k : ℕ} {g : Gt} (hg : g.Reads k) {w w' : ℕ → ZMod 2}
    (h : ∀ i < k, w i = w' i) : g.val w = g.val w' := by
  cases g with
  | const b => rfl
  | not i => simp only [Gt.val]; rw [h i hg]
  | and i j => simp only [Gt.val]; rw [h i hg.1, h j hg.2]
  | xor i j => simp only [Gt.val]; rw [h i hg.1, h j hg.2]

/-- Every gate reads only wires before its own. -/
def WF (k : ℕ) (gs : List Gt) : Prop := ∀ (j : ℕ) (hj : j < gs.length), (gs[j]).Reads (k + j)

/-- **The wires of a run satisfy their gates**: wire `k + j` holds the value of gate `j` on the
final wire values (gates read only earlier wires). -/
theorem run_spec (w : ℕ → ZMod 2) : ∀ (k : ℕ) (gs : List Gt), WF k gs →
    ∀ (j : ℕ) (hj : j < gs.length), run w k gs (k + j) = (gs[j]).val (run w k gs)
  | k, [], _, j, hj => absurd hj (by simp)
  | k, g :: gs, hwf, 0, _ => by
    simp only [add_zero, List.getElem_cons_zero]
    rw [run_cons_self]
    have h0 := hwf 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at h0
    refine Gt.val_congr (k := k) h0 fun i hi => ?_
    rw [run_lt _ _ _ hi]
  | k, g :: gs, hwf, j + 1, hj => by
    simp only [List.getElem_cons_succ]
    have hwf' : WF (k + 1) gs := fun j' hj' => by
      have := hwf (j' + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this
    have := run_spec (Function.update w k (g.val w)) (k + 1) gs hwf' j (by simpa using hj)
    rw [run_cons, show k + (j + 1) = k + 1 + j by omega]
    exact this

theorem WF_append {k : ℕ} {gs hs : List Gt} (h1 : WF k gs) (h2 : WF (k + gs.length) hs) :
    WF k (gs ++ hs) := by
  intro j hj
  by_cases hj1 : j < gs.length
  · rw [List.getElem_append_left hj1]; exact h1 j hj1
  · rw [List.getElem_append_right (by omega)]
    have := h2 (j - gs.length) (by simp at hj; omega)
    rwa [show k + gs.length + (j - gs.length) = k + j by omega] at this

/-- **The number on a list of wires** (little-endian). -/
def numW (w : ℕ → ZMod 2) : List ℕ → ℕ
  | [] => 0
  | i :: is => (w i).val + 2 * numW w is

theorem numW_congr {w w' : ℕ → ZMod 2} : ∀ {ws : List ℕ}, (∀ i ∈ ws, w i = w' i) →
    numW w ws = numW w' ws
  | [], _ => rfl
  | i :: is, h => by
    simp only [numW]
    rw [h i List.mem_cons_self, numW_congr fun j hj => h j (List.mem_cons_of_mem _ hj)]

theorem numW_lt (w : ℕ → ZMod 2) : ∀ ws : List ℕ, numW w ws < 2 ^ ws.length
  | [] => by simp [numW]
  | i :: is => by
    have h1 := numW_lt w is
    have h2 : (w i).val < 2 := ZMod.val_lt (w i)
    simp only [numW, List.length_cons, pow_succ]
    omega

/-- All wires of a list are below `k`. -/
def Below (k : ℕ) (ws : List ℕ) : Prop := ∀ i ∈ ws, i < k

theorem Below.mono {k k' : ℕ} {ws : List ℕ} (h : Below k ws) (hk : k ≤ k') : Below k' ws :=
  fun i hi => lt_of_lt_of_le (h i hi) hk

/-- Running more gates does not change the number on earlier wires. -/
theorem numW_run (w : ℕ → ZMod 2) {k : ℕ} (gs : List Gt) {ws : List ℕ} (h : Below k ws) :
    numW (run w k gs) ws = numW w ws :=
  numW_congr fun i hi => run_lt w k gs (h i hi)

/-! ### Addition -/

/-- **A full adder** at the first free wire `k` on the wires `a, b, c`: the sum on wire `k + 1`
and the carry on wire `k + 4`. -/
def fullAdd (k a b c : ℕ) : List Gt :=
  [.xor a b, .xor k c, .and a b, .and k c, .xor (k + 2) (k + 3)]

theorem fullAdd_length (k a b c : ℕ) : (fullAdd k a b c).length = 5 := rfl

theorem fullAdd_WF {k a b c : ℕ} (ha : a < k) (hb : b < k) (hc : c < k) :
    WF k (fullAdd k a b c) := by
  intro j hj
  match j, hj with
  | 0, _ => show (a < k + 0 ∧ b < k + 0); omega
  | 1, _ => show (k < k + 1 ∧ c < k + 1); omega
  | 2, _ => show (a < k + 2 ∧ b < k + 2); omega
  | 3, _ => show (k < k + 3 ∧ c < k + 3); omega
  | 4, _ => show (k + 2 < k + 4 ∧ k + 3 < k + 4); omega
  | n + 5, h => exact absurd h (by simp [fullAdd])

/-- The full adder: `sum + 2 carry = a + b + c`. -/
theorem fullAdd_spec (w : ℕ → ZMod 2) {k a b c : ℕ} (ha : a < k) (hb : b < k) (hc : c < k) :
    (run w k (fullAdd k a b c) (k + 1)).val + 2 * (run w k (fullAdd k a b c) (k + 4)).val =
      (w a).val + (w b).val + (w c).val := by
  have hwf := fullAdd_WF ha hb hc
  set W := run w k (fullAdd k a b c) with hW
  have r0 : W (k + 0) = W a + W b := run_spec w k _ hwf 0 (by simp [fullAdd])
  have r1 : W (k + 1) = W k + W c := run_spec w k _ hwf 1 (by simp [fullAdd])
  have r2 : W (k + 2) = W a * W b := run_spec w k _ hwf 2 (by simp [fullAdd])
  have r3 : W (k + 3) = W k * W c := run_spec w k _ hwf 3 (by simp [fullAdd])
  have r4 : W (k + 4) = W (k + 2) + W (k + 3) := run_spec w k _ hwf 4 (by simp [fullAdd])
  rw [add_zero] at r0
  have wa : W a = w a := run_lt w k _ ha
  have wb : W b = w b := run_lt w k _ hb
  have wc : W c = w c := run_lt w k _ hc
  rw [r1, r4, r2, r3, r0, wa, wb, wc]
  have e : ∀ x y z : ZMod 2, (x + y + z).val + 2 * (x * y + (x + y) * z).val =
      x.val + y.val + z.val := by decide
  exact e _ _ _

/-- **Ripple-carry addition** of the words `as` and `bs` (equal lengths) and the carry wire `c`,
at the first free wire `k`: one full adder per bit. -/
def addW : ℕ → List ℕ → List ℕ → ℕ → List Gt
  | k, a :: as, b :: bs, c => fullAdd k a b c ++ addW (k + 5) as bs (k + 4)
  | _, _, _, _ => []

/-- The sum wires of `addW`. -/
def addSum : ℕ → List ℕ → List ℕ → ℕ → List ℕ
  | k, _ :: as, _ :: bs, _ => (k + 1) :: addSum (k + 5) as bs (k + 4)
  | _, _, _, _ => []

/-- The carry wire of `addW`. -/
def addCarry : ℕ → List ℕ → List ℕ → ℕ → ℕ
  | k, _ :: as, _ :: bs, _ => addCarry (k + 5) as bs (k + 4)
  | _, _, _, c => c

theorem addW_length : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), as.length = bs.length →
    (addW k as bs c).length = 5 * as.length
  | k, a :: as, b :: bs, c, h => by
    simp only [addW, List.length_append, fullAdd_length, List.length_cons]
    rw [addW_length (k + 5) as bs (k + 4) (by simpa using h)]; ring
  | k, [], _, c, _ => by simp [addW]
  | k, _ :: _, [], c, h => by simp at h

theorem addW_WF : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), Below k as → Below k bs → c < k →
    WF k (addW k as bs c)
  | k, a :: as, b :: bs, c, ha, hb, hc => by
    simp only [addW]
    refine WF_append (fullAdd_WF (ha a List.mem_cons_self) (hb b List.mem_cons_self) hc) ?_
    rw [fullAdd_length]
    exact addW_WF (k + 5) as bs (k + 4)
      (Below.mono (ws := as) (fun i hi => ha i (List.mem_cons_of_mem _ hi)) (by omega))
      (Below.mono (ws := bs) (fun i hi => hb i (List.mem_cons_of_mem _ hi)) (by omega)) (by omega)
  | k, [], _, c, _, _, _ => by intro j hj; simp [addW] at hj
  | k, _ :: _, [], c, _, _, _ => by intro j hj; simp [addW] at hj

theorem addSum_length : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), as.length = bs.length →
    (addSum k as bs c).length = as.length
  | k, a :: as, b :: bs, c, h => by
    simp only [addSum, List.length_cons]
    rw [addSum_length (k + 5) as bs (k + 4) (by simpa using h)]
  | k, [], _, c, _ => by simp [addSum]
  | k, _ :: _, [], c, h => by simp at h

theorem addSum_ge : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), ∀ i ∈ addSum k as bs c, k ≤ i
  | k, a :: as, b :: bs, c, i, hi => by
    simp only [addSum, List.mem_cons] at hi
    rcases hi with h | h
    · omega
    · have := addSum_ge (k + 5) as bs (k + 4) i h; omega
  | k, [], _, c, i, hi => by simp [addSum] at hi
  | k, _ :: _, [], c, i, hi => by simp [addSum] at hi

/-- **The adder**: `sum + 2^n carry = a + b + c` for `n`-bit words on wires below `k`. -/
theorem addW_spec (w : ℕ → ZMod 2) : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), as.length = bs.length →
    Below k as → Below k bs → c < k →
    numW (run w k (addW k as bs c)) (addSum k as bs c) +
        2 ^ as.length * (run w k (addW k as bs c) (addCarry k as bs c)).val =
      numW w as + numW w bs + (w c).val
  | k, a :: as, b :: bs, c, hl, ha, hb, hc => by
    have ha0 : a < k := ha a List.mem_cons_self
    have hb0 : b < k := hb b List.mem_cons_self
    have has : Below k as := fun i hi => ha i (List.mem_cons_of_mem _ hi)
    have hbs : Below k bs := fun i hi => hb i (List.mem_cons_of_mem _ hi)
    have hl' : as.length = bs.length := by simpa using hl
    set W1 := run w k (fullAdd k a b c) with hW1
    have ih := addW_spec W1 (k + 5) as bs (k + 4) hl' (has.mono (by omega)) (hbs.mono (by omega))
      (by omega)
    have hf := fullAdd_spec w ha0 hb0 hc
    simp only [addW, addSum, addCarry, run_append, fullAdd_length, numW, List.length_cons]
    rw [← hW1] at hf ⊢
    rw [run_lt W1 (k + 5) _ (show k + 1 < k + 5 by omega)]
    have h1 : numW W1 as = numW w as := by rw [hW1]; exact numW_run w _ has
    have h2 : numW W1 bs = numW w bs := by rw [hW1]; exact numW_run w _ hbs
    rw [h1, h2] at ih
    rw [pow_succ]
    linarith
  | k, [], [], c, _, _, _, _ => by simp [addW, addSum, addCarry, numW, run]
  | k, [], _ :: _, c, hl, _, _, _ => by simp at hl
  | k, _ :: _, [], c, hl, _, _, _ => by simp at hl

/-! ### Negation and comparison -/

/-- **Bitwise negation** of the word `as` onto the wires `k, …, k + n - 1`. -/
def notW : ℕ → List ℕ → List Gt
  | _, [] => []
  | k, a :: as => .not a :: notW (k + 1) as

theorem notW_length : ∀ (k : ℕ) (as : List ℕ), (notW k as).length = as.length
  | _, [] => rfl
  | k, a :: as => by simp [notW, notW_length (k + 1) as]

theorem notW_WF : ∀ (k : ℕ) (as : List ℕ), Below k as → WF k (notW k as)
  | _, [], _ => fun j hj => by simp [notW] at hj
  | k, a :: as, ha => by
    intro j hj
    match j, hj with
    | 0, _ => show a < k + 0; have := ha a List.mem_cons_self; omega
    | j + 1, hj =>
      have := notW_WF (k + 1) as (Below.mono (ws := as)
        (fun i hi => ha i (List.mem_cons_of_mem _ hi)) (by omega)) j (by simpa [notW] using hj)
      simpa [notW, Nat.add_assoc, Nat.add_comm 1 j] using this

/-- **Negation**: `¬a + a = 2^n - 1`. -/
theorem notW_spec (w : ℕ → ZMod 2) : ∀ (k : ℕ) (as : List ℕ), Below k as →
    numW (run w k (notW k as)) (List.range' k as.length) + numW w as + 1 = 2 ^ as.length
  | _, [], _ => by simp [notW, numW, run]
  | k, a :: as, ha => by
    have ha0 : a < k := ha a List.mem_cons_self
    have has : Below k as := fun i hi => ha i (List.mem_cons_of_mem _ hi)
    set w' := Function.update w k ((Gt.not a).val w) with hw'
    have ih := notW_spec w' (k + 1) as (has.mono (by omega))
    have hk : run w' (k + 1) (notW (k + 1) as) k = 1 + w a := by
      rw [run_lt _ _ _ (by omega), hw', Function.update_self]; rfl
    have hn : numW w' as = numW w as :=
      numW_congr fun i hi => by rw [hw', Function.update_of_ne (by have := has i hi; omega)]
    simp only [notW, List.length_cons, List.range'_succ, numW, run_cons]
    rw [← hw', hk, pow_succ]
    rw [hn] at ih
    have e : ∀ x : ZMod 2, (1 + x).val + x.val = 1 := by decide
    have := e (w a)
    linarith

/-- **The comparison** `[a ≤ b]` of two `n`-bit words: the carry of `b + ¬a + 1`. Gates: the
negation of `a` on `k, …, k + n - 1`, the constant `1` on `k + n`, the adder from `k + n + 1`. -/
def leW (k : ℕ) (as bs : List ℕ) : List Gt :=
  notW k as ++ .const 1 :: addW (k + as.length + 1) bs (List.range' k as.length) (k + as.length)

/-- The output wire of `leW`. -/
def leOut (k : ℕ) (as bs : List ℕ) : ℕ :=
  addCarry (k + as.length + 1) bs (List.range' k as.length) (k + as.length)

theorem leW_length (k : ℕ) (as bs : List ℕ) (h : as.length = bs.length) :
    (leW k as bs).length = 6 * as.length + 1 := by
  rw [leW, List.length_append, notW_length, List.length_cons, addW_length _ _ _ _ (by simp [h]),
    ← h]
  ring

theorem below_range' (k n : ℕ) : Below (k + n) (List.range' k n) := fun i hi => by
  rw [List.mem_range'] at hi; omega

theorem addCarry_mem : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ),
    addCarry k as bs c = c ∨ (k ≤ addCarry k as bs c ∧
      addCarry k as bs c < k + (addW k as bs c).length)
  | k, _ :: as, _ :: bs, c => by
    simp only [addCarry, addW, List.length_append, fullAdd_length]
    rcases addCarry_mem (k + 5) as bs (k + 4) with h | h
    · right; rw [h]; omega
    · right; omega
  | _, [], _, _ => by simp [addCarry]
  | _, _ :: _, [], _ => by simp [addCarry]

/-- The carry wire of an adder holds a bit `0` or `1`, and the adder bound gives the comparison. -/
theorem leW_spec (w : ℕ → ZMod 2) (k : ℕ) (as bs : List ℕ) (h : as.length = bs.length)
    (ha : Below k as) (hb : Below k bs) :
    (run w k (leW k as bs) (leOut k as bs)).val = if numW w as ≤ numW w bs then 1 else 0 := by
  set W1 := run w k (notW k as) with hW1
  set W2 := run W1 (k + as.length) [Gt.const 1] with hW2
  have hnot := notW_spec w k as ha
  rw [← hW1] at hnot
  have hW2k : W2 (k + as.length) = 1 := by rw [hW2, run_cons_self]; rfl
  have hW2r : numW W2 (List.range' k as.length) = numW W1 (List.range' k as.length) :=
    numW_run W1 _ (below_range' k as.length)
  have hW2b : numW W2 bs = numW w bs := by
    rw [hW2, numW_run W1 _ (hb.mono (by omega)), hW1, numW_run w _ hb]
  have hadd := addW_spec W2 (k + as.length + 1) bs (List.range' k as.length) (k + as.length)
    (by simp [h]) (hb.mono (by omega)) (below_range' k as.length |>.mono (by omega)) (by omega)
  rw [hW2k, hW2r, hW2b] at hadd
  have hrun : run w k (leW k as bs) = run W2 (k + as.length + 1)
      (addW (k + as.length + 1) bs (List.range' k as.length) (k + as.length)) := by
    rw [leW, run_append, notW_length, ← hW1, show Gt.const 1 :: addW (k + as.length + 1) bs
      (List.range' k as.length) (k + as.length) = [Gt.const 1] ++ addW (k + as.length + 1) bs
      (List.range' k as.length) (k + as.length) from rfl, run_append, ← hW2]
    rfl
  rw [hrun, leOut]
  have hsum := numW_lt (run W2 (k + as.length + 1)
    (addW (k + as.length + 1) bs (List.range' k as.length) (k + as.length)))
    (addSum (k + as.length + 1) bs (List.range' k as.length) (k + as.length))
  rw [addSum_length _ _ _ _ (by simp [h]), ← h] at hsum
  rw [← h] at hadd
  set C := (run W2 (k + as.length + 1) (addW (k + as.length + 1) bs (List.range' k as.length)
    (k + as.length)) (addCarry (k + as.length + 1) bs (List.range' k as.length)
      (k + as.length))).val with hC
  have hC2 : C < 2 := ZMod.val_lt _
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rw [h1] at hadd
  have hp : 0 < 2 ^ as.length := Nat.two_pow_pos _
  split_ifs with hle
  · by_contra hC1
    have : C = 0 := by omega
    rw [this] at hadd
    omega
  · by_contra hC0
    have : C = 1 := by omega
    rw [this] at hadd
    omega

/-! ### Selection -/

/-- **The multiplexer**: the word `as` if the control wire `c` is `1`, the word `bs` if it is `0`;
three gates per bit (`b + c (a + b)`). -/
def muxW : ℕ → ℕ → List ℕ → List ℕ → List Gt
  | k, c, a :: as, b :: bs => [.xor a b, .and c k, .xor b (k + 1)] ++ muxW (k + 3) c as bs
  | _, _, _, _ => []

/-- The output wires of `muxW`. -/
def muxOut : ℕ → List ℕ → List ℕ → List ℕ
  | k, _ :: as, _ :: bs => (k + 2) :: muxOut (k + 3) as bs
  | _, _, _ => []

theorem muxW_length : ∀ (k c : ℕ) (as bs : List ℕ), as.length = bs.length →
    (muxW k c as bs).length = 3 * as.length
  | k, c, a :: as, b :: bs, h => by
    simp only [muxW, List.length_append, List.length_cons, List.length_nil]
    rw [muxW_length (k + 3) c as bs (by simpa using h)]; ring
  | _, _, [], _, _ => by simp [muxW]
  | _, _, _ :: _, [], h => by simp at h

/-- **The multiplexer**: the output word is `as` or `bs` according to the control bit. -/
theorem muxW_spec (w : ℕ → ZMod 2) : ∀ (k c : ℕ) (as bs : List ℕ), as.length = bs.length →
    Below k as → Below k bs → c < k →
    numW (run w k (muxW k c as bs)) (muxOut k as bs) =
      if w c = 1 then numW w as else numW w bs
  | k, c, a :: as, b :: bs, hl, ha, hb, hc => by
    have ha0 : a < k := ha a List.mem_cons_self
    have hb0 : b < k := hb b List.mem_cons_self
    have has : Below k as := fun i hi => ha i (List.mem_cons_of_mem _ hi)
    have hbs : Below k bs := fun i hi => hb i (List.mem_cons_of_mem _ hi)
    set W1 := run w k [Gt.xor a b, Gt.and c k, Gt.xor b (k + 1)] with hW1
    have ih := muxW_spec W1 (k + 3) c as bs (by simpa using hl) (has.mono (by omega))
      (hbs.mono (by omega)) (by omega)
    have hwf : WF k [Gt.xor a b, Gt.and c k, Gt.xor b (k + 1)] := by
      intro j hj
      match j, hj with
      | 0, _ => show (a < k + 0 ∧ b < k + 0); omega
      | 1, _ => show (c < k + 1 ∧ k < k + 1); omega
      | 2, _ => show (b < k + 2 ∧ k + 1 < k + 2); omega
      | n + 3, h => exact absurd h (by simp)
    have r0 : W1 (k + 0) = W1 a + W1 b := run_spec w k _ hwf 0 (by simp)
    have r1 : W1 (k + 1) = W1 c * W1 k := run_spec w k _ hwf 1 (by simp)
    have r2 : W1 (k + 2) = W1 b + W1 (k + 1) := run_spec w k _ hwf 2 (by simp)
    rw [add_zero] at r0
    have wa : W1 a = w a := run_lt w k _ ha0
    have wb : W1 b = w b := run_lt w k _ hb0
    have wc : W1 c = w c := run_lt w k _ hc
    have h1 : numW W1 as = numW w as := numW_run w _ has
    have h2 : numW W1 bs = numW w bs := numW_run w _ hbs
    simp only [muxW, muxOut, run_append, List.length_cons, List.length_nil, numW]
    rw [← hW1, run_lt W1 (k + 3) _ (show k + 2 < k + 3 by omega), ih, h1, h2, r2, r1, r0, wa, wb,
      wc]
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (w c) with hc0 | hc1
    · rw [hc0]; simp
    · rw [hc1]
      have e : ∀ x y : ZMod 2, y + 1 * (x + y) = x := by decide
      rw [e]; simp
  | _, c, [], [], _, _, _, _ => by simp [muxW, muxOut, numW]
  | _, _, [], _ :: _, hl, _, _, _ => by simp at hl
  | _, _, _ :: _, [], hl, _, _, _ => by simp at hl

/-! ### The first raised flag, and selection by a one-hot vector -/

/-- The one-hot indicator of the first raised flag after the flags already seen (`p = 1` if a flag
was raised before), and the updated `p`. -/
def ohf : ZMod 2 → List (ZMod 2) → List (ZMod 2)
  | _, [] => []
  | p, f :: fs => f * (1 + p) :: ohf (p + f + p * f) fs

/-- **The first raised flag**: gate group per flag `f` with the running "seen" wire `p`:
`¬p`, the output `f ∧ ¬p`, and `p ∨ f = (p ⊕ f) ⊕ (p ∧ f)`; five gates per flag. -/
def firstW : ℕ → ℕ → List ℕ → List Gt
  | _, _, [] => []
  | k, p, f :: fs =>
    [.not p, .and f k, .xor p f, .and p f, .xor (k + 2) (k + 3)] ++ firstW (k + 5) (k + 4) fs

/-- The one-hot output wires of `firstW`. -/
def firstOut : ℕ → List ℕ → List ℕ
  | _, [] => []
  | k, _ :: fs => (k + 1) :: firstOut (k + 5) fs

theorem firstW_length : ∀ (k p : ℕ) (fs : List ℕ), (firstW k p fs).length = 5 * fs.length
  | _, _, [] => rfl
  | k, p, f :: fs => by
    simp only [firstW, List.length_append, List.length_cons, List.length_nil]
    rw [firstW_length (k + 5) (k + 4) fs]; ring

/-- **The first raised flag (`firstW_spec`)**: the outputs are `ohf`, the one-hot indicator of the
first raised flag (characterized by `ohf_eq_one_iff`). -/
theorem firstW_spec (w : ℕ → ZMod 2) : ∀ (k p : ℕ) (fs : List ℕ), Below k fs → p < k →
    (firstOut k fs).map (run w k (firstW k p fs)) = ohf (w p) (fs.map w)
  | _, _, [], _, _ => rfl
  | k, p, f :: fs, hf, hp => by
    have hf0 : f < k := hf f List.mem_cons_self
    have hfs : Below k fs := fun i hi => hf i (List.mem_cons_of_mem _ hi)
    set G := [Gt.not p, Gt.and f k, Gt.xor p f, Gt.and p f, Gt.xor (k + 2) (k + 3)] with hG
    set W1 := run w k G with hW1
    have hwf : WF k G := by
      intro j hj
      match j, hj with
      | 0, _ => show p < k + 0; omega
      | 1, _ => show (f < k + 1 ∧ k < k + 1); omega
      | 2, _ => show (p < k + 2 ∧ f < k + 2); omega
      | 3, _ => show (p < k + 3 ∧ f < k + 3); omega
      | 4, _ => show (k + 2 < k + 4 ∧ k + 3 < k + 4); omega
      | n + 5, h => exact absurd h (by simp [hG])
    have r0 : W1 (k + 0) = 1 + W1 p := run_spec w k _ hwf 0 (by simp [hG])
    have r1 : W1 (k + 1) = W1 f * W1 k := run_spec w k _ hwf 1 (by simp [hG])
    have r2 : W1 (k + 2) = W1 p + W1 f := run_spec w k _ hwf 2 (by simp [hG])
    have r3 : W1 (k + 3) = W1 p * W1 f := run_spec w k _ hwf 3 (by simp [hG])
    have r4 : W1 (k + 4) = W1 (k + 2) + W1 (k + 3) := run_spec w k _ hwf 4 (by simp [hG])
    rw [add_zero] at r0
    have wp : W1 p = w p := run_lt w k _ hp
    have wf : W1 f = w f := run_lt w k _ hf0
    have ih := firstW_spec W1 (k + 5) (k + 4) fs (hfs.mono (by omega)) (by omega)
    have hmap : fs.map W1 = fs.map w := List.map_congr_left fun i hi => run_lt w k _ (hfs i hi)
    have hGl : G.length = 5 := by rw [hG]; rfl
    simp only [firstW, firstOut, run_append, List.map_cons, ohf]
    rw [← hG, ← hW1, hGl, run_lt W1 (k + 5) _ (show k + 1 < k + 5 by omega), ih, hmap, r4, r2, r3,
      r1, r0, wp, wf]

/-- **The one-hot property**: with no flag raised before, output `i` is `1` exactly when flag `i`
is the first raised flag. -/
theorem ohf_eq_one_iff : ∀ (p : ZMod 2) (vs : List (ZMod 2)) (i : ℕ) (hi : i < (ohf p vs).length),
    (ohf p vs)[i] = 1 ↔ p = 0 ∧ ∃ hv : i < vs.length, vs[i] = 1 ∧
      ∀ (j : ℕ) (hj : j < i), vs[j]'(lt_trans hj hv) = 0
  | _, [], i, hi => by simp [ohf] at hi
  | p, f :: fs, 0, _ => by
    simp only [ohf, List.getElem_cons_zero, List.length_cons]
    constructor
    · intro h
      have e : ∀ x y : ZMod 2, x * (1 + y) = 1 → y = 0 ∧ x = 1 := by decide
      exact ⟨(e f p h).1, by omega, (e f p h).2, fun j hj => absurd hj (by omega)⟩
    · rintro ⟨hp, _, hf, _⟩
      rw [hp, hf]; decide
  | p, f :: fs, i + 1, hi => by
    simp only [ohf, List.getElem_cons_succ, List.length_cons]
    have hi' : i < (ohf (p + f + p * f) fs).length := by simpa [ohf] using hi
    rw [ohf_eq_one_iff (p + f + p * f) fs i hi']
    have e : ∀ x y : ZMod 2, x + y + x * y = 0 ↔ x = 0 ∧ y = 0 := by decide
    rw [e]
    constructor
    · rintro ⟨⟨hp, hf⟩, hv, h1, h2⟩
      refine ⟨hp, by omega, h1, fun j hj => ?_⟩
      match j, hj with
      | 0, _ => simpa using hf
      | j + 1, hj => simpa using h2 j (by omega)
    · rintro ⟨hp, hv, h1, h2⟩
      refine ⟨⟨hp, by simpa using h2 0 (by omega)⟩, by omega, h1, fun j hj => ?_⟩
      simpa using h2 (j + 1) (by omega)

theorem ohf_length : ∀ (p : ZMod 2) (vs : List (ZMod 2)), (ohf p vs).length = vs.length
  | _, [] => rfl
  | p, f :: fs => by simp [ohf, ohf_length (p + f + p * f) fs]

/-- **Selection of one bit by a one-hot vector**: the accumulated parity `acc ⊕ ⊕_i (g_i ∧ b_i)`,
two gates per candidate. -/
def selBit : ℕ → ℕ → List ℕ → List ℕ → List Gt
  | k, acc, g :: gs, b :: bs => [.and g b, .xor acc k] ++ selBit (k + 2) (k + 1) gs bs
  | _, _, _, _ => []

/-- The output wire of `selBit`. -/
def selOut : ℕ → ℕ → List ℕ → List ℕ → ℕ
  | k, _, _ :: gs, _ :: bs => selOut (k + 2) (k + 1) gs bs
  | _, acc, _, _ => acc

theorem selBit_length : ∀ (k acc : ℕ) (gs bs : List ℕ), gs.length = bs.length →
    (selBit k acc gs bs).length = 2 * gs.length
  | k, acc, g :: gs, b :: bs, h => by
    simp only [selBit, List.length_append, List.length_cons, List.length_nil]
    rw [selBit_length (k + 2) (k + 1) gs bs (by simpa using h)]; ring
  | _, _, [], _, _ => by simp [selBit]
  | _, _, _ :: _, [], h => by simp at h

/-- **The selected bit**: `acc + ∑_i g_i b_i` in `ZMod 2`. -/
theorem selBit_spec (w : ℕ → ZMod 2) : ∀ (k acc : ℕ) (gs bs : List ℕ), gs.length = bs.length →
    Below k gs → Below k bs → acc < k →
    run w k (selBit k acc gs bs) (selOut k acc gs bs) =
      w acc + ((List.zip gs bs).map fun p => w p.1 * w p.2).sum
  | k, acc, g :: gs, b :: bs, hl, hg, hb, hacc => by
    have hg0 : g < k := hg g List.mem_cons_self
    have hb0 : b < k := hb b List.mem_cons_self
    have hgs : Below k gs := fun i hi => hg i (List.mem_cons_of_mem _ hi)
    have hbs : Below k bs := fun i hi => hb i (List.mem_cons_of_mem _ hi)
    set W1 := run w k [Gt.and g b, Gt.xor acc k] with hW1
    have hwf : WF k [Gt.and g b, Gt.xor acc k] := by
      intro j hj
      match j, hj with
      | 0, _ => show (g < k + 0 ∧ b < k + 0); omega
      | 1, _ => show (acc < k + 1 ∧ k < k + 1); omega
      | n + 2, h => exact absurd h (by simp)
    have r0 : W1 (k + 0) = W1 g * W1 b := run_spec w k _ hwf 0 (by simp)
    have r1 : W1 (k + 1) = W1 acc + W1 k := run_spec w k _ hwf 1 (by simp)
    rw [add_zero] at r0
    have ih := selBit_spec W1 (k + 2) (k + 1) gs bs (by simpa using hl) (hgs.mono (by omega))
      (hbs.mono (by omega)) (by omega)
    have hz : (List.zip gs bs).map (fun p => W1 p.1 * W1 p.2) =
        (List.zip gs bs).map fun p => w p.1 * w p.2 := by
      refine List.map_congr_left fun q hq => ?_
      have h1 := List.of_mem_zip hq
      have e1 : W1 q.1 = w q.1 := run_lt w k _ (hgs _ h1.1)
      have e2 : W1 q.2 = w q.2 := run_lt w k _ (hbs _ h1.2)
      rw [e1, e2]
    simp only [selBit, selOut, run_append, List.length_cons, List.length_nil, List.zip_cons_cons,
      List.map_cons, List.sum_cons]
    have wg : W1 g = w g := run_lt w k _ hg0
    have wb : W1 b = w b := run_lt w k _ hb0
    have wacc : W1 acc = w acc := run_lt w k _ hacc
    rw [← hW1, ih, hz, r1, r0, wg, wb, wacc]
    ring
  | _, acc, [], [], _, _, _, _ => by simp [selBit, selOut, run]
  | _, _, [], _ :: _, hl, _, _, _ => by simp at hl
  | _, _, _ :: _, [], hl, _, _, _ => by simp at hl

end SLC


end LinearQuerySynthesis
