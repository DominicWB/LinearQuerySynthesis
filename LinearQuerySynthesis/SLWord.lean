/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.SLCircuit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD

/-!
# Word programs and their compilation to straight-line circuits

The row-selection stage is integer arithmetic on fixed-width words. Instead of proving each stage
circuit gate by gate, the stage is written as a **word program** (registers holding integers,
instructions `cst`, `add`, `sub`, `mul`, `sar`), and one compiler, proved once, turns any word
program into a straight-line Boolean circuit (`SLCircuit.lean`).

* Registers hold integers; a register is stored on `W` wires in two's complement. Addition,
  subtraction and multiplication are computed modulo `2^W`; `sar i c` is the arithmetic shift
  `⌊r_i / 2^c⌋` (rewiring only, no gates).
* `wexec`: the integer semantics of a word program (register `n + j` is written by instruction
  `j`, as gate `j` writes wire `k + j` in `run`).
* Gadgets: `natG` (a constant), `addW` (from `SLCircuit.lean`), `subG`, `mulG` (schoolbook,
  `W(W+1)/2 + 5W²` gates), `sarW` (rewiring).
* **`comp_spec`**: if every register value of the program lies in `[-2^{W-1}, 2^{W-1})`, every
  register word of the compiled circuit holds its value modulo `2^W`, and the circuit is well
  formed. **`comp_length`**: at most `6W²` gates per instruction.

A comparison is a sign: `[a < b] = -⌊(a - b) / 2^{W-1}⌋` when `a - b` is in range, so the
compiler needs no comparison gadget; a division by a constant fixed at generation time is a
multiplication by a constant and a shift.
-/

namespace LinearQuerySynthesis

namespace SLC

/-! ### Words -/

theorem numW_append (w : ℕ → ZMod 2) :
    ∀ l₁ l₂ : List ℕ, numW w (l₁ ++ l₂) = numW w l₁ + 2 ^ l₁.length * numW w l₂
  | [], l₂ => by simp [numW]
  | i :: is, l₂ => by
    simp only [List.cons_append, numW, numW_append w is l₂, List.length_cons, pow_succ]
    ring

theorem numW_replicate (w : ℕ → ZMod 2) (i : ℕ) :
    ∀ n : ℕ, numW w (List.replicate n i) + (w i).val = (w i).val * 2 ^ n
  | 0 => by simp [numW]
  | n + 1 => by
    have ih := numW_replicate w i n
    simp only [List.replicate_succ, numW, pow_succ]
    nlinarith

theorem numW_take (w : ℕ → ZMod 2) :
    ∀ (m : ℕ) (l : List ℕ), numW w (l.take m) = numW w l % 2 ^ m
  | 0, l => by simp [numW, Nat.mod_one]
  | m + 1, [] => by simp [numW]
  | m + 1, i :: is => by
    have ih := numW_take w m is
    have hb : (w i).val < 2 := ZMod.val_lt _
    simp only [List.take_succ_cons, numW, pow_succ]
    rw [ih]
    have hr := Nat.mod_lt (numW w is) (Nat.two_pow_pos m)
    have hdm := Nat.div_add_mod (numW w is) (2 ^ m)
    have e : (w i).val + 2 * numW w is = ((w i).val + 2 * (numW w is % 2 ^ m)) +
        (2 ^ m * 2) * (numW w is / 2 ^ m) := by
      nlinarith [hdm]
    rw [e, Nat.add_mul_mod_self_left]
    exact (Nat.mod_eq_of_lt (by omega)).symm

theorem numW_drop (w : ℕ → ZMod 2) :
    ∀ (m : ℕ) (l : List ℕ), numW w (l.drop m) = numW w l / 2 ^ m
  | 0, l => by simp
  | m + 1, [] => by simp [numW]
  | m + 1, i :: is => by
    have ih := numW_drop w m is
    have hb : (w i).val < 2 := ZMod.val_lt _
    simp only [List.drop_succ_cons, numW, ih, pow_succ]
    rw [Nat.mul_comm (2 ^ m) 2, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by norm_num),
      Nat.div_eq_of_lt hb, zero_add]

/-- The wire values of the first `k` wires do not depend on later gates; the number on wires
`range' k n` written by `n` gates. -/
theorem numW_range'_succ (w : ℕ → ZMod 2) (k n : ℕ) :
    numW w (List.range' k (n + 1)) = (w k).val + 2 * numW w (List.range' (k + 1) n) := by
  rw [List.range'_succ, numW]

/-- **A word holds a value**: `W` wires whose number is the value modulo `2^W`. -/
def Holds (w : ℕ → ZMod 2) (ws : List ℕ) (W : ℕ) (v : ℤ) : Prop :=
  ws.length = W ∧ (numW w ws : ℤ) = v % 2 ^ W

theorem Holds.congr {w w' : ℕ → ZMod 2} {ws : List ℕ} {W : ℕ} {v : ℤ} (h : Holds w ws W v)
    (hw : ∀ i ∈ ws, w i = w' i) : Holds w' ws W v :=
  ⟨h.1, by rw [← numW_congr hw]; exact h.2⟩

theorem Holds.run {w : ℕ → ZMod 2} {ws : List ℕ} {W : ℕ} {v : ℤ} (h : Holds w ws W v)
    {k : ℕ} (hk : Below k ws) (gs : List Gt) : Holds (run w k gs) ws W v :=
  h.congr fun i hi => (run_lt w k gs (hk i hi)).symm

/-- Values in the range of `W`-bit two's complement. -/
def InRange (W : ℕ) (v : ℤ) : Prop := -2 ^ (W - 1) ≤ v ∧ v < 2 ^ (W - 1)

/-! ### Constants -/

/-- The gates writing the low `W` bits of `m` on `W` new wires. -/
def natG : ℕ → ℕ → List Gt
  | 0, _ => []
  | W + 1, m => .const (m % 2 : ℕ) :: natG W (m / 2)

theorem natG_length : ∀ (W m : ℕ), (natG W m).length = W
  | 0, _ => rfl
  | W + 1, m => by simp [natG, natG_length W (m / 2)]

theorem natG_WF : ∀ (k W m : ℕ), WF k (natG W m)
  | _, 0, _ => fun j hj => by simp [natG] at hj
  | k, W + 1, m => by
    intro j hj
    match j, hj with
    | 0, _ => trivial
    | j + 1, hj =>
      have := natG_WF (k + 1) W (m / 2) j (by simpa [natG] using hj)
      simpa [natG, Nat.add_assoc, Nat.add_comm 1 j] using this

theorem natG_spec (w : ℕ → ZMod 2) : ∀ (k W m : ℕ),
    numW (run w k (natG W m)) (List.range' k W) = m % 2 ^ W
  | _, 0, m => by simp [numW, Nat.mod_one]
  | k, W + 1, m => by
    have ih := natG_spec (Function.update w k ((Gt.const (m % 2 : ℕ)).val w)) (k + 1) W (m / 2)
    rw [numW_range'_succ, natG, run_cons, run_lt _ _ _ (by omega), Function.update_self, ih]
    simp only [Gt.val]
    rw [ZMod.val_natCast, Nat.mod_mod, pow_succ, Nat.mul_comm (2 ^ W) 2, Nat.mod_mul]

/-! ### Addition and subtraction modulo `2^W` -/

theorem addW_mod (w : ℕ → ZMod 2) {k z0 W : ℕ} {as bs : List ℕ} {a b : ℤ}
    (ha : Holds w as W a) (hb : Holds w bs W b) (hak : Below k as) (hbk : Below k bs)
    (hz : z0 < k) (hz0 : w z0 = 0) :
    Holds (run w k (addW k as bs z0)) (addSum k as bs z0) W (a + b) := by
  have hlen : as.length = bs.length := by rw [ha.1, hb.1]
  have hs := addW_spec w k as bs z0 hlen hak hbk hz
  have hlt := numW_lt (run w k (addW k as bs z0)) (addSum k as bs z0)
  rw [addSum_length _ _ _ _ hlen, ha.1] at hlt
  rw [ha.1, hz0] at hs
  refine ⟨by rw [addSum_length _ _ _ _ hlen, ha.1], ?_⟩
  set S := numW (run w k (addW k as bs z0)) (addSum k as bs z0)
  set C := (run w k (addW k as bs z0) (addCarry k as bs z0)).val
  have hS : (S : ℤ) + 2 ^ W * C = numW w as + numW w bs := by
    have : S + 2 ^ W * C = numW w as + numW w bs + (0 : ZMod 2).val := hs
    simp at this
    exact_mod_cast this
  rw [Int.add_emod, ← ha.2, ← hb.2, ← hS, Int.add_mul_emod_self_left]
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]

theorem addSum_lt : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), as.length = bs.length →
    ∀ i ∈ addSum k as bs c, i < k + 5 * as.length
  | k, a :: as, b :: bs, c, h, i, hi => by
    simp only [addSum, List.mem_cons] at hi
    rcases hi with h' | h'
    · simp only [List.length_cons]; omega
    · have := addSum_lt (k + 5) as bs (k + 4) (by simpa using h) i h'
      simp only [List.length_cons]; omega
  | k, [], _, c, _, i, hi => by simp [addSum] at hi
  | k, _ :: _, [], c, h, i, hi => by simp at h

/-- **Subtraction**: `a + ¬b + 1`, the negation on `k, …, k + W - 1`, the adder from `k + W`. -/
def subG (k : ℕ) (as bs : List ℕ) (z1 : ℕ) : List Gt :=
  notW k bs ++ addW (k + bs.length) as (List.range' k bs.length) z1

def subOut (k : ℕ) (as bs : List ℕ) (z1 : ℕ) : List ℕ :=
  addSum (k + bs.length) as (List.range' k bs.length) z1

theorem subG_length (k : ℕ) (as bs : List ℕ) (z1 : ℕ) (h : as.length = bs.length) :
    (subG k as bs z1).length = 6 * bs.length := by
  rw [subG, List.length_append, notW_length, addW_length _ _ _ _ (by simp [h]), h]; ring

theorem subG_WF {k z1 : ℕ} {as bs : List ℕ} (ha : Below k as) (hb : Below k bs) (hz : z1 < k) :
    WF k (subG k as bs z1) := by
  refine WF_append (notW_WF k bs hb) ?_
  rw [notW_length]
  exact addW_WF _ _ _ _ (ha.mono (by omega)) (below_range' k bs.length) (by omega)

theorem subOut_below {k z1 : ℕ} {as bs : List ℕ} (h : as.length = bs.length) :
    Below (k + (subG k as bs z1).length) (subOut k as bs z1) := by
  intro i hi
  rw [subG, List.length_append, notW_length, addW_length _ _ _ _ (by simp [h])]
  have := addSum_lt (k + bs.length) as (List.range' k bs.length) z1 (by simp [h]) i hi
  rw [← h] at this
  rw [← h]; omega


theorem Holds.of_emod {w : ℕ → ZMod 2} {ws : List ℕ} {W : ℕ} {v v' : ℤ} (h : Holds w ws W v)
    (hv : v % 2 ^ W = v' % 2 ^ W) : Holds w ws W v' := ⟨h.1, h.2.trans hv⟩

/-- A word of `W` wires holds its own number. -/
theorem holds_numW (w : ℕ → ZMod 2) {ws : List ℕ} {W : ℕ} (h : ws.length = W) :
    Holds w ws W (numW w ws) := by
  refine ⟨h, ?_⟩
  have := numW_lt w ws
  rw [h] at this
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast this)]

theorem subG_mod (w : ℕ → ZMod 2) {k z1 W : ℕ} {as bs : List ℕ} {a b : ℤ}
    (ha : Holds w as W a) (hb : Holds w bs W b) (hak : Below k as) (hbk : Below k bs)
    (hz : z1 < k) (hz1 : w z1 = 1) :
    Holds (run w k (subG k as bs z1)) (subOut k as bs z1) W (a - b) := by
  obtain ⟨hbl, hbv⟩ := hb
  subst hbl
  have hlen : as.length = bs.length := ha.1
  set W1 := run w k (notW k bs) with hW1
  have hnot := notW_spec w k bs hbk
  rw [← hW1] at hnot
  have hadd := addW_spec W1 (k + bs.length) as (List.range' k bs.length) z1 (by simp [hlen])
    (hak.mono (by omega)) (below_range' k bs.length) (by omega)
  have h1 : numW W1 as = numW w as := by rw [hW1]; exact numW_run w _ hak
  have h2 : W1 z1 = 1 := by rw [hW1, run_lt _ _ _ hz, hz1]
  rw [h1, h2, hlen] at hadd
  have hrun : run w k (subG k as bs z1) =
      run W1 (k + bs.length) (addW (k + bs.length) as (List.range' k bs.length) z1) := by
    rw [subG, run_append, notW_length]
  have hlt := numW_lt (run W1 (k + bs.length) (addW (k + bs.length) as
    (List.range' k bs.length) z1)) (addSum (k + bs.length) as (List.range' k bs.length) z1)
  rw [addSum_length _ _ _ _ (by simp [hlen]), hlen] at hlt
  refine ⟨by rw [subOut, addSum_length _ _ _ _ (by simp [hlen]), hlen], ?_⟩
  rw [hrun, subOut]
  generalize numW (run W1 (k + bs.length) (addW (k + bs.length) as (List.range' k bs.length) z1))
    (addSum (k + bs.length) as (List.range' k bs.length) z1) = S at hadd hlt ⊢
  generalize (run W1 (k + bs.length) (addW (k + bs.length) as (List.range' k bs.length) z1)
    (addCarry (k + bs.length) as (List.range' k bs.length) z1)).val = C at hadd
  have e1 : (1 : ZMod 2).val = 1 := rfl
  rw [e1] at hadd
  have hZ : (S : ℤ) = ((numW w as : ℤ) - numW w bs) + 2 ^ bs.length * (1 - (C : ℤ)) := by
    have hadd' : (S : ℤ) + 2 ^ bs.length * C =
        numW w as + numW W1 (List.range' k bs.length) + 1 := by exact_mod_cast hadd
    have hnot' : (numW W1 (List.range' k bs.length) : ℤ) + numW w bs + 1 = 2 ^ bs.length := by
      exact_mod_cast hnot
    linarith
  have hmod : (S : ℤ) % 2 ^ bs.length = (a - b) % 2 ^ bs.length := by
    rw [hZ, Int.add_mul_emod_self_left, Int.sub_emod a b, ← ha.2, ← hbv]
  rw [← hmod, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]

/-! ### Multiplication modulo `2^W` -/

/-- AND gates of the wires `as` with the wire `b`. -/
def andG (b : ℕ) (as : List ℕ) : List Gt := as.map fun a => Gt.and a b

theorem andG_length (b : ℕ) (as : List ℕ) : (andG b as).length = as.length := by simp [andG]

theorem andG_WF {k b : ℕ} {as : List ℕ} (ha : Below k as) (hb : b < k) : WF k (andG b as) := by
  intro j hj
  simp only [andG, List.getElem_map]
  have := ha (as[j]'(by simpa [andG] using hj)) (List.getElem_mem _)
  exact ⟨by omega, by omega⟩

theorem zmod2_val_mul (x y : ZMod 2) : (x * y).val = x.val * y.val := by
  revert x y; decide

theorem andG_spec (w : ℕ → ZMod 2) : ∀ (k b : ℕ) (as : List ℕ), Below k as → b < k →
    numW (run w k (andG b as)) (List.range' k as.length) = numW w as * (w b).val
  | _, _, [], _, _ => by simp [andG, numW]
  | k, b, a :: as, ha, hb => by
    have ha0 : a < k := ha a List.mem_cons_self
    have has : Below k as := fun i hi => ha i (List.mem_cons_of_mem _ hi)
    set w' := Function.update w k ((Gt.and a b).val w) with hw'
    have ih := andG_spec w' (k + 1) b as (has.mono (by omega)) (by omega)
    have hn : numW w' as = numW w as :=
      numW_congr fun i hi => by rw [hw', Function.update_of_ne (by have := has i hi; omega)]
    have hb' : w' b = w b := by rw [hw', Function.update_of_ne (by omega)]
    have hk : run w' (k + 1) (andG b as) k = w a * w b := by
      rw [run_lt _ _ _ (by omega), hw', Function.update_self]; rfl
    simp only [andG, List.map_cons, List.length_cons, numW_range'_succ, run_cons] at ih ⊢
    rw [← hw']
    simp only [andG] at ih hk
    rw [hk, ih, hn, hb', zmod2_val_mul, numW]
    ring

/-- One row of the schoolbook product: the partial product `a b_j 2^j`, truncated to `W` bits
(`j` zero wires, then the AND gates of `a_i` and `b_j` for `i < W - j`), added to `acc`. -/
def mulStep (W z0 : ℕ) (as : List ℕ) (k : ℕ) (acc : List ℕ) (j b : ℕ) : List Gt × List ℕ :=
  (andG b (as.take (W - j)) ++
      addW (k + (W - j)) acc (List.replicate j z0 ++ List.range' k (W - j)) z0,
    addSum (k + (W - j)) acc (List.replicate j z0 ++ List.range' k (W - j)) z0)

/-- The rows of the schoolbook product for the bits `b_j, b_{j+1}, …`. -/
def mulAux (W z0 : ℕ) (as : List ℕ) : ℕ → List ℕ → ℕ → List ℕ → List Gt × List ℕ
  | _, acc, _, [] => ([], acc)
  | k, acc, j, b :: bs =>
    ((mulStep W z0 as k acc j b).1 ++
        (mulAux W z0 as (k + (mulStep W z0 as k acc j b).1.length) (mulStep W z0 as k acc j b).2
          (j + 1) bs).1,
      (mulAux W z0 as (k + (mulStep W z0 as k acc j b).1.length) (mulStep W z0 as k acc j b).2
          (j + 1) bs).2)

/-- **The schoolbook multiplier** modulo `2^W`. -/
def mulG (W z0 k : ℕ) (as bs : List ℕ) : List Gt × List ℕ :=
  mulAux W z0 as k (List.replicate W z0) 0 bs

theorem mulStep_length {W z0 : ℕ} {as : List ℕ} (k : ℕ) {acc : List ℕ} {j b : ℕ}
    (has : as.length = W) (hacc : acc.length = W) (hj : j ≤ W) :
    (mulStep W z0 as k acc j b).1.length = (W - j) + 5 * W := by
  simp only [mulStep, List.length_append, andG_length, List.length_take, has,
    addW_length _ _ _ _ (show acc.length = (List.replicate j z0 ++ List.range' k (W - j)).length
      by simp [hacc]; omega), hacc]
  rw [min_eq_left (Nat.sub_le W j)]

theorem mulStep_spec (w : ℕ → ZMod 2) {W z0 k : ℕ} {as acc : List ℕ} {j b : ℕ} {a x : ℤ}
    (ha : Holds w as W a) (hacc : Holds w acc W x) (hak : Below k as) (hacck : Below k acc)
    (hb : b < k) (hz : z0 < k) (hz0 : w z0 = 0) (hj : j < W) :
    WF k (mulStep W z0 as k acc j b).1 ∧
      Below (k + (mulStep W z0 as k acc j b).1.length) (mulStep W z0 as k acc j b).2 ∧
      Holds (run w k (mulStep W z0 as k acc j b).1) (mulStep W z0 as k acc j b).2 W
        (x + a * (w b).val * 2 ^ j) := by
  have hasW := ha.1
  have htake : (as.take (W - j)).length = W - j := by simp [hasW]
  set W1 := run w k (andG b (as.take (W - j))) with hW1
  set pp := List.replicate j z0 ++ List.range' k (W - j) with hpp
  have hppl : pp.length = W := by simp [hpp]; omega
  have hand := andG_spec w k b (as.take (W - j))
    (fun i hi => hak i (List.mem_of_mem_take hi)) hb
  rw [← hW1, htake] at hand
  -- the partial product
  have hz0' : W1 z0 = 0 := by rw [hW1, run_lt _ _ _ hz, hz0]
  have hrep : numW W1 (List.replicate j z0) = 0 := by
    have := numW_replicate W1 z0 j
    rw [hz0'] at this
    simpa using this
  have hppv : numW W1 pp = 2 ^ j * (numW w as % 2 ^ (W - j) * (w b).val) := by
    rw [hpp, numW_append, hrep, List.length_replicate, hand, numW_take]
    ring
  have hppH : Holds W1 pp W ((2 ^ j * (numW w as % 2 ^ (W - j) * (w b).val) : ℕ) : ℤ) := by
    rw [← hppv]; exact holds_numW W1 hppl
  have hppk : Below (k + (W - j)) pp := by
    intro i hi
    rw [hpp, List.mem_append] at hi
    rcases hi with h | h
    · rw [List.eq_of_mem_replicate h]; omega
    · rw [List.mem_range'_1] at h; omega
  have haccW1 : Holds W1 acc W x := hacc.run hacck _
  have hadd := addW_mod W1 haccW1 hppH (hacck.mono (by omega)) hppk (by omega) hz0'
  have hrun : run w k (mulStep W z0 as k acc j b).1 =
      run W1 (k + (W - j)) (addW (k + (W - j)) acc pp z0) := by
    rw [mulStep, run_append, andG_length, htake]
  refine ⟨?_, ?_, ?_⟩
  · refine WF_append (andG_WF (fun i hi => hak i (List.mem_of_mem_take hi)) hb) ?_
    rw [andG_length, htake]
    exact addW_WF _ _ _ _ (hacck.mono (by omega)) hppk (by omega)
  · intro i hi
    have hl : acc.length = pp.length := by rw [hacc.1, hppl]
    have := addSum_lt (k + (W - j)) acc pp z0 hl i hi
    rw [mulStep_length k hasW hacc.1 hj.le]
    rw [hacc.1] at this
    omega
  · rw [hrun]
    refine hadd.of_emod ?_
    -- `2^j (A mod 2^(W-j)) b ≡ 2^j a b (mod 2^W)`
    have hA : ((numW w as : ℕ) : ℤ) % 2 ^ W = a % 2 ^ W := by rw [ha.2, Int.emod_emod_of_dvd _ (dvd_refl _)]
    have hsplit : (2 : ℤ) ^ W = 2 ^ j * 2 ^ (W - j) := by
      rw [← pow_add]; congr 1; omega
    have hdm := Nat.div_add_mod (numW w as) (2 ^ (W - j))
    have e : ((2 ^ j * (numW w as % 2 ^ (W - j) * (w b).val) : ℕ) : ℤ) =
        2 ^ j * (numW w as : ℤ) * (w b).val - 2 ^ W * ((numW w as / 2 ^ (W - j) : ℕ) * (w b).val) := by
      rw [hsplit]
      have hdm' : ((2 ^ (W - j) * (numW w as / 2 ^ (W - j)) : ℕ) : ℤ) +
          ((numW w as % 2 ^ (W - j) : ℕ) : ℤ) = (numW w as : ℤ) := by exact_mod_cast hdm
      push_cast at hdm' ⊢
      linear_combination (2 ^ j * ((w b).val : ℤ)) * hdm'
    rw [e, Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hdvd : (2 : ℤ) ^ W ∣ (numW w as : ℤ) - a := (Int.ModEq.symm hA).dvd
    have e2 : x + (2 ^ j * (numW w as : ℤ) * (w b).val -
        2 ^ W * (((numW w as / 2 ^ (W - j) : ℕ) : ℤ) * (w b).val)) - (x + a * (w b).val * 2 ^ j) =
        2 ^ j * (w b).val * ((numW w as : ℤ) - a) -
          2 ^ W * (((numW w as / 2 ^ (W - j) : ℕ) : ℤ) * (w b).val) := by ring
    rw [e2]
    exact Int.emod_eq_zero_of_dvd (dvd_sub (dvd_mul_of_dvd_right hdvd _) (dvd_mul_right _ _))

theorem mulAux_spec {W z0 : ℕ} {as : List ℕ} {a : ℤ} :
    ∀ (bs : List ℕ) (w : ℕ → ZMod 2) (k : ℕ) (acc : List ℕ) (j : ℕ) (x : ℤ),
      Holds w as W a → w z0 = 0 → Below k as → Below k bs → z0 < k →
      Holds w acc W x → Below k acc → j + bs.length ≤ W →
      WF k (mulAux W z0 as k acc j bs).1 ∧
        Below (k + (mulAux W z0 as k acc j bs).1.length) (mulAux W z0 as k acc j bs).2 ∧
        Holds (run w k (mulAux W z0 as k acc j bs).1) (mulAux W z0 as k acc j bs).2 W
          (x + a * numW w bs * 2 ^ j) ∧
        (mulAux W z0 as k acc j bs).1.length ≤ 6 * W * bs.length
  | [], w, k, acc, j, x, _, _, _, _, _, hacc, hacck, _ => by
    refine ⟨fun j hj => by simp [mulAux] at hj, by simpa [mulAux] using hacck, ?_, by simp [mulAux]⟩
    simpa [mulAux, numW, run] using hacc
  | b :: bs, w, k, acc, j, x, ha, hz0, hak, hbk, hz, hacc, hacck, hj => by
    have hb0 : b < k := hbk b List.mem_cons_self
    have hbs : Below k bs := fun i hi => hbk i (List.mem_cons_of_mem _ hi)
    have hjW : j < W := by simp at hj; omega
    obtain ⟨hwf1, hbel1, hhol1⟩ := mulStep_spec w ha hacc hak hacck hb0 hz hz0 hjW
    set p := mulStep W z0 as k acc j b with hp
    set w₁ := run w k p.1 with hw₁
    have hl1 : p.1.length = (W - j) + 5 * W := mulStep_length k ha.1 hacc.1 hjW.le
    obtain ⟨hwf2, hbel2, hhol2, hlen2⟩ := mulAux_spec bs w₁ (k + p.1.length) p.2 (j + 1)
      (x + a * (w b).val * 2 ^ j) (ha.run hak _) (by rw [hw₁, run_lt _ _ _ hz, hz0])
      (hak.mono (by omega)) (hbs.mono (by omega)) (by omega) hhol1 hbel1 (by simp at hj; omega)
    have hnb : numW w₁ bs = numW w bs := by rw [hw₁]; exact numW_run w _ hbs
    rw [hnb] at hhol2
    have hrun : run w k (mulAux W z0 as k acc j (b :: bs)).1 =
        run w₁ (k + p.1.length) (mulAux W z0 as (k + p.1.length) p.2 (j + 1) bs).1 := by
      simp only [mulAux, ← hp]; rw [run_append, ← hw₁]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [mulAux, ← hp]; exact WF_append hwf1 hwf2
    · simp only [mulAux, ← hp, List.length_append]
      rw [← Nat.add_assoc]; exact hbel2
    · rw [hrun]
      simp only [mulAux, ← hp]
      refine hhol2.of_emod ?_
      congr 1
      simp only [numW]
      push_cast
      ring
    · simp only [mulAux, ← hp, List.length_append, List.length_cons]
      have hsub : W - j ≤ W := Nat.sub_le W j
      have h6 : 6 * W * (bs.length + 1) = 6 * W * bs.length + 6 * W := by ring
      linarith [hl1, hlen2, hsub, h6]

/-- **The multiplier**: the product modulo `2^W` of the words `as`, `bs`, with at most `6W²`
gates. -/
theorem mulG_spec (w : ℕ → ZMod 2) {W z0 k : ℕ} {as bs : List ℕ} {a b : ℤ}
    (ha : Holds w as W a) (hb : Holds w bs W b) (hak : Below k as) (hbk : Below k bs)
    (hz : z0 < k) (hz0 : w z0 = 0) :
    WF k (mulG W z0 k as bs).1 ∧ Below (k + (mulG W z0 k as bs).1.length) (mulG W z0 k as bs).2 ∧
      Holds (run w k (mulG W z0 k as bs).1) (mulG W z0 k as bs).2 W (a * b) ∧
      (mulG W z0 k as bs).1.length ≤ 6 * W ^ 2 := by
  have hacc : Holds w (List.replicate W z0) W 0 := by
    refine ⟨by simp, ?_⟩
    have := numW_replicate w z0 W
    rw [hz0] at this
    simp at this
    simp [this]
  have hacck : Below k (List.replicate W z0) := fun i hi => by
    rw [List.eq_of_mem_replicate hi]; exact hz
  obtain ⟨h1, h2, h3, h4⟩ := mulAux_spec bs w k (List.replicate W z0) 0 0 ha hz0 hak hbk hz
    hacc hacck (by rw [hb.1]; omega)
  refine ⟨h1, h2, h3.of_emod ?_, by unfold mulG; rw [hb.1] at h4; nlinarith⟩
  rw [zero_add, pow_zero, mul_one, Int.mul_emod, hb.2, Int.emod_emod_of_dvd _ (dvd_refl _),
    ← Int.mul_emod]

/-! ### Arithmetic shift -/

/-- The top wire of a word. -/
def topW (as : List ℕ) : ℕ := as.getD (as.length - 1) 0

/-- **The arithmetic shift** `⌊a / 2^c⌋`: sign extension by `c` copies of the top wire, then the
low `c` wires dropped. No gates. -/
def sarW (as : List ℕ) (c : ℕ) : List ℕ := (as ++ List.replicate c (topW as)).drop c

theorem sarW_length (as : List ℕ) (c : ℕ) : (sarW as c).length = as.length := by
  simp [sarW]

theorem topW_mem {as : List ℕ} (h : as ≠ []) : topW as ∈ as := by
  rw [topW, List.getD_eq_getElem _ _ (by
    have := List.length_pos_of_ne_nil h; omega)]
  exact List.getElem_mem _

theorem sarW_below {k : ℕ} {as : List ℕ} (h : as ≠ []) (hk : Below k as) (c : ℕ) :
    Below k (sarW as c) := by
  intro i hi
  have := List.mem_of_mem_drop hi
  rw [List.mem_append] at this
  rcases this with h' | h'
  · exact hk i h'
  · rw [List.eq_of_mem_replicate h']; exact hk _ (topW_mem h)

theorem drop_length_sub_one : ∀ (l : List ℕ), l ≠ [] → l.drop (l.length - 1) = [topW l]
  | [a], _ => rfl
  | a :: b :: l, _ => by
    have ih := drop_length_sub_one (b :: l) (by simp)
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    rw [List.drop_succ_cons, ih]
    simp [topW]

/-- **The top wire of a word in range is its sign**: `A = a + 2^W t` with `t = [a < 0]`. -/
theorem holds_top (w : ℕ → ZMod 2) {as : List ℕ} {W : ℕ} {a : ℤ} (ha : Holds w as W a)
    (hr : InRange W a) (hW : 1 ≤ W) :
    (numW w as : ℤ) = a + 2 ^ W * (w (topW as)).val ∧
      (w (topW as)).val = if a < 0 then 1 else 0 := by
  have hne : as ≠ [] := fun h => by rw [h] at ha; simp [Holds] at ha; omega
  have hdrop := drop_length_sub_one as hne
  rw [ha.1] at hdrop
  have ht : (w (topW as)).val = numW w as / 2 ^ (W - 1) := by
    rw [← numW_drop, hdrop]; simp [numW]
  have hW2 : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hW2n : (2 : ℕ) ^ W = 2 * 2 ^ (W - 1) := by
    rw [← pow_succ']; congr 1; omega
  obtain ⟨hlo, hhi⟩ := hr
  by_cases hneg : a < 0
  · have hA : (numW w as : ℤ) = a + 2 ^ W := by
      rw [ha.2, ← Int.add_emod_right a (2 ^ W), Int.emod_eq_of_lt (by linarith) (by linarith)]
    have hAn : numW w as = (a + 2 ^ W).toNat := by omega
    have h1 : 2 ^ (W - 1) ≤ numW w as := by
      have : (2 : ℤ) ^ (W - 1) ≤ numW w as := by rw [hA]; linarith
      exact_mod_cast this
    have h2 : numW w as < 2 * 2 ^ (W - 1) := by
      have : (numW w as : ℤ) < 2 * 2 ^ (W - 1) := by rw [hA]; linarith
      exact_mod_cast this
    have ht1 : (w (topW as)).val = 1 := by
      rw [ht]; exact Nat.div_eq_of_lt_le (by simpa using h1) (by simpa using h2)
    rw [ht1, ite_eq_left hneg]
    exact ⟨by rw [hA]; ring, rfl⟩
  · push Not at hneg
    have hA : (numW w as : ℤ) = a := by
      rw [ha.2, Int.emod_eq_of_lt hneg (by linarith)]
    have h2 : numW w as < 2 ^ (W - 1) := by
      have : (numW w as : ℤ) < 2 ^ (W - 1) := by rw [hA]; exact hhi
      exact_mod_cast this
    have ht0 : (w (topW as)).val = 0 := by rw [ht]; exact Nat.div_eq_of_lt h2
    rw [ht0, ite_eq_right (not_lt.2 hneg)]
    exact ⟨by rw [hA]; ring, rfl⟩

/-- **The shift**: for a word in range, `sarW` holds `⌊a / 2^c⌋`. -/
theorem sarW_spec (w : ℕ → ZMod 2) {as : List ℕ} {W : ℕ} {a : ℤ} (ha : Holds w as W a)
    (hr : InRange W a) (hW : 1 ≤ W) (c : ℕ) : Holds w (sarW as c) W (a / 2 ^ c) := by
  obtain ⟨hA, -⟩ := holds_top w ha hr hW
  set t := (w (topW as)).val with ht
  have hrep := numW_replicate w (topW as) c
  rw [← ht] at hrep
  have hlen : (sarW as c).length = W := by rw [sarW_length, ha.1]
  have hval : (numW w (sarW as c) : ℤ) = a / 2 ^ c + 2 ^ W * t := by
    rw [sarW, numW_drop, numW_append, ha.1]
    have e : ((numW w as + 2 ^ W * numW w (List.replicate c (topW as)) : ℕ) : ℤ) =
        a + 2 ^ c * (2 ^ W * t) := by
      have hrep' : (numW w (List.replicate c (topW as)) : ℤ) + t = t * 2 ^ c := by
        exact_mod_cast hrep
      push_cast
      rw [hA]
      linear_combination (2 : ℤ) ^ W * hrep'
    rw [Int.natCast_div, e, Nat.cast_pow, Nat.cast_ofNat, Int.add_mul_ediv_left _ _
      (by positivity)]
  refine ⟨hlen, ?_⟩
  have hlt := numW_lt w (sarW as c)
  rw [hlen] at hlt
  calc (numW w (sarW as c) : ℤ) = (numW w (sarW as c) : ℤ) % 2 ^ W :=
        (Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)).symm
    _ = (a / 2 ^ c + 2 ^ W * t) % 2 ^ W := by rw [hval]
    _ = a / 2 ^ c % 2 ^ W := Int.add_mul_emod_self_left _ _ _

/-! ### Word programs -/

/-- An instruction of a word program; register `n + j` is written by instruction `j`. -/
inductive WIns where
  | cst : ℤ → WIns
  | add : ℕ → ℕ → WIns
  | sub : ℕ → ℕ → WIns
  | mul : ℕ → ℕ → WIns
  | sar : ℕ → ℕ → WIns

namespace WIns

/-- The value of an instruction on the register values `r`. -/
def val (r : ℕ → ℤ) : WIns → ℤ
  | cst c => c
  | add i j => r i + r j
  | sub i j => r i - r j
  | mul i j => r i * r j
  | sar i c => r i / 2 ^ c

/-- The registers read are below `n`. -/
def Reads (n : ℕ) : WIns → Prop
  | cst _ => True
  | add i j => i < n ∧ j < n
  | sub i j => i < n ∧ j < n
  | mul i j => i < n ∧ j < n
  | sar i _ => i < n

theorem val_congr {n : ℕ} {ins : WIns} (h : ins.Reads n) {r r' : ℕ → ℤ}
    (hr : ∀ i < n, r i = r' i) : ins.val r = ins.val r' := by
  cases ins with
  | cst c => rfl
  | add i j => simp only [val]; rw [hr i h.1, hr j h.2]
  | sub i j => simp only [val]; rw [hr i h.1, hr j h.2]
  | mul i j => simp only [val]; rw [hr i h.1, hr j h.2]
  | sar i c => simp only [val]; rw [hr i h]

end WIns

/-- **The integer semantics** of a word program: instruction `j` writes register `n + j`. -/
def wexec (r : ℕ → ℤ) (n : ℕ) : List WIns → ℕ → ℤ
  | [] => r
  | ins :: is => wexec (Function.update r n (ins.val r)) (n + 1) is

theorem wexec_lt (r : ℕ → ℤ) (n : ℕ) (prog : List WIns) {i : ℕ} (hi : i < n) :
    wexec r n prog i = r i := by
  induction prog generalizing r n with
  | nil => rfl
  | cons ins is ih => rw [wexec, ih _ _ (by omega), Function.update_of_ne (by omega)]

theorem wexec_append (r : ℕ → ℤ) (n : ℕ) (p q : List WIns) :
    wexec r n (p ++ q) = wexec (wexec r n p) (n + p.length) q := by
  induction p generalizing r n with
  | nil => simp [wexec]
  | cons ins is ih =>
    rw [List.cons_append, wexec, ih, wexec, List.length_cons]
    congr 1; omega

/-- Every instruction reads only earlier registers. -/
def WWF (n : ℕ) (prog : List WIns) : Prop :=
  ∀ (j : ℕ) (hj : j < prog.length), (prog[j]).Reads (n + j)

theorem WWF_append {n : ℕ} {p q : List WIns} (h1 : WWF n p) (h2 : WWF (n + p.length) q) :
    WWF n (p ++ q) := by
  intro j hj
  by_cases hj1 : j < p.length
  · rw [List.getElem_append_left hj1]; exact h1 j hj1
  · rw [List.getElem_append_right (by omega)]
    have := h2 (j - p.length) (by simp at hj; omega)
    rwa [show n + p.length + (j - p.length) = n + j by omega] at this

/-- **The register written by an instruction**: register `n + j` holds instruction `j` on the
final register values. -/
theorem wexec_spec (r : ℕ → ℤ) : ∀ (n : ℕ) (prog : List WIns), WWF n prog →
    ∀ (j : ℕ) (hj : j < prog.length), wexec r n prog (n + j) = (prog[j]).val (wexec r n prog)
  | n, [], _, j, hj => absurd hj (by simp)
  | n, ins :: is, hwf, 0, _ => by
    simp only [add_zero, List.getElem_cons_zero]
    rw [wexec, wexec_lt _ _ _ (by omega), Function.update_self]
    have h0 := hwf 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at h0
    refine WIns.val_congr h0 fun i hi => ?_
    rw [wexec_lt _ _ _ (by omega), Function.update_of_ne (by omega)]
  | n, ins :: is, hwf, j + 1, hj => by
    simp only [List.getElem_cons_succ]
    have hwf' : WWF (n + 1) is := fun j' hj' => by
      have := hwf (j' + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this
    have := wexec_spec (Function.update r n (ins.val r)) (n + 1) is hwf' j (by simpa using hj)
    rw [wexec, show n + (j + 1) = n + 1 + j by omega]
    exact this

/-! ### The compiler -/

/-- The gates of one instruction at the first free wire `k`, with the register words `R` and the
constant wires `z0` (zero) and `z1` (one), and the word of its result. -/
def compIns (W z0 z1 k : ℕ) (R : ℕ → List ℕ) : WIns → List Gt × List ℕ
  | .cst c => (natG W (c % 2 ^ W).toNat, List.range' k W)
  | .add i j => (addW k (R i) (R j) z0, addSum k (R i) (R j) z0)
  | .sub i j => (subG k (R i) (R j) z1, subOut k (R i) (R j) z1)
  | .mul i j => mulG W z0 k (R i) (R j)
  | .sar i c => ([], sarW (R i) c)

/-- **The compiler**: the gates of a word program and the final register words. -/
def comp (W z0 z1 : ℕ) : ℕ → (ℕ → List ℕ) → ℕ → List WIns → List Gt × (ℕ → List ℕ)
  | _, R, _, [] => ([], R)
  | k, R, n, ins :: is =>
    ((compIns W z0 z1 k R ins).1 ++
        (comp W z0 z1 (k + (compIns W z0 z1 k R ins).1.length)
          (Function.update R n (compIns W z0 z1 k R ins).2) (n + 1) is).1,
      (comp W z0 z1 (k + (compIns W z0 z1 k R ins).1.length)
          (Function.update R n (compIns W z0 z1 k R ins).2) (n + 1) is).2)

theorem compIns_spec (w : ℕ → ZMod 2) {W z0 z1 k n : ℕ} {R : ℕ → List ℕ} {r : ℕ → ℤ}
    (hW : 1 ≤ W) (hz0 : z0 < k) (hz1 : z1 < k) (hw0 : w z0 = 0) (hw1 : w z1 = 1)
    (hR : ∀ i < n, Holds w (R i) W (r i) ∧ Below k (R i) ∧ InRange W (r i))
    {ins : WIns} (hins : ins.Reads n) :
    WF k (compIns W z0 z1 k R ins).1 ∧
      Below (k + (compIns W z0 z1 k R ins).1.length) (compIns W z0 z1 k R ins).2 ∧
      Holds (run w k (compIns W z0 z1 k R ins).1) (compIns W z0 z1 k R ins).2 W (ins.val r) ∧
      (compIns W z0 z1 k R ins).1.length ≤ 6 * W ^ 2 := by
  have hW2 : W ≤ W ^ 2 := by nlinarith
  cases ins with
  | cst c =>
    refine ⟨natG_WF k W _, ?_, ?_, ?_⟩
    · intro i hi; simp only [compIns, natG_length] at hi ⊢; rw [List.mem_range'_1] at hi; omega
    · refine ⟨by simp [compIns], ?_⟩
      simp only [compIns, WIns.val]
      rw [natG_spec]
      have h0 : 0 ≤ c % 2 ^ W := Int.emod_nonneg _ (by positivity)
      push_cast
      rw [Int.toNat_of_nonneg h0, Int.emod_emod_of_dvd _ (dvd_refl _)]
    · simp only [compIns, natG_length]; nlinarith
  | add i j =>
    obtain ⟨hi, hj⟩ := hins
    obtain ⟨hRi, hRik, -⟩ := hR i hi
    obtain ⟨hRj, hRjk, -⟩ := hR j hj
    have hl : (R i).length = (R j).length := by rw [hRi.1, hRj.1]
    refine ⟨addW_WF _ _ _ _ hRik hRjk hz0, ?_, addW_mod w hRi hRj hRik hRjk hz0 hw0, ?_⟩
    · intro x hx
      simp only [compIns, addW_length _ _ _ _ hl] at hx ⊢
      have := addSum_lt k (R i) (R j) z0 hl x hx; omega
    · simp only [compIns, addW_length _ _ _ _ hl, hRi.1]; nlinarith
  | sub i j =>
    obtain ⟨hi, hj⟩ := hins
    obtain ⟨hRi, hRik, -⟩ := hR i hi
    obtain ⟨hRj, hRjk, -⟩ := hR j hj
    have hl : (R i).length = (R j).length := by rw [hRi.1, hRj.1]
    refine ⟨subG_WF hRik hRjk hz1, subOut_below hl, subG_mod w hRi hRj hRik hRjk hz1 hw1, ?_⟩
    simp only [compIns, subG_length _ _ _ _ hl, hRj.1]; nlinarith
  | mul i j =>
    obtain ⟨hi, hj⟩ := hins
    obtain ⟨hRi, hRik, -⟩ := hR i hi
    obtain ⟨hRj, hRjk, -⟩ := hR j hj
    exact mulG_spec w hRi hRj hRik hRjk hz0 hw0
  | sar i c =>
    obtain ⟨hRi, hRik, hRr⟩ := hR i hins
    have hne : R i ≠ [] := fun h => by rw [h] at hRi; simp [Holds] at hRi; omega
    refine ⟨fun j hj => by simp [compIns] at hj, ?_, ?_, by simp [compIns]⟩
    · simpa [compIns] using sarW_below hne hRik c
    · simpa [compIns, run, WIns.val] using sarW_spec w hRi hRr hW c

/-- **The compiler is correct.** If every register value of the program lies in the range of
`W`-bit two's complement, every register word of the compiled circuit holds its value. The
circuit is well formed and has at most `6W²` gates per instruction. -/
theorem comp_spec {W z0 z1 : ℕ} (hW : 1 ≤ W) : ∀ (prog : List WIns) (w : ℕ → ZMod 2) (k : ℕ)
    (R : ℕ → List ℕ) (n : ℕ) (r : ℕ → ℤ), WWF n prog → z0 < k → z1 < k → w z0 = 0 → w z1 = 1 →
    (∀ i < n, Holds w (R i) W (r i) ∧ Below k (R i)) →
    (∀ m < n + prog.length, InRange W (wexec r n prog m)) →
    WF k (comp W z0 z1 k R n prog).1 ∧
      (∀ m < n + prog.length,
        Holds (run w k (comp W z0 z1 k R n prog).1) ((comp W z0 z1 k R n prog).2 m) W
          (wexec r n prog m) ∧
        Below (k + (comp W z0 z1 k R n prog).1.length) ((comp W z0 z1 k R n prog).2 m)) ∧
      (comp W z0 z1 k R n prog).1.length ≤ 6 * W ^ 2 * prog.length
  | [], w, k, R, n, r, _, _, _, _, _, hR, _ => by
    refine ⟨fun j hj => by simp [comp] at hj, fun m hm => ?_, by simp [comp]⟩
    simp only [List.length_nil, add_zero] at hm
    simpa [comp, run, wexec] using hR m hm
  | ins :: is, w, k, R, n, r, hwf, hz0, hz1, hw0, hw1, hR, hrange => by
    have hins : ins.Reads n := by
      have := hwf 0 (by simp)
      simp only [List.getElem_cons_zero, add_zero] at this
      exact this
    have hwf' : WWF (n + 1) is := fun j' hj' => by
      have := hwf (j' + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this
    have hRr : ∀ i < n, Holds w (R i) W (r i) ∧ Below k (R i) ∧ InRange W (r i) := by
      intro i hi
      have := hrange i (by simp; omega)
      rw [wexec, wexec_lt _ _ _ (by omega), Function.update_of_ne (by omega)] at this
      exact ⟨(hR i hi).1, (hR i hi).2, this⟩
    obtain ⟨hwf1, hbel1, hhol1, hlen1⟩ := compIns_spec w hW hz0 hz1 hw0 hw1 hRr hins
    set p := compIns W z0 z1 k R ins with hp
    set w₁ := run w k p.1 with hw₁
    have hR' : ∀ i < n + 1, Holds w₁ (Function.update R n p.2 i) W
        (Function.update r n (ins.val r) i) ∧ Below (k + p.1.length) (Function.update R n p.2 i) := by
      intro i hi
      by_cases hin : i = n
      · subst hin
        simp only [Function.update_self]
        exact ⟨hhol1, hbel1⟩
      · rw [Function.update_of_ne hin, Function.update_of_ne hin]
        have hi' : i < n := by omega
        exact ⟨(hR i hi').1.run (hR i hi').2 _, (hR i hi').2.mono (by omega)⟩
    obtain ⟨hwf2, hspec2, hlen2⟩ := comp_spec (z0 := z0) (z1 := z1) hW is w₁ (k + p.1.length) (Function.update R n p.2)
      (n + 1) (Function.update r n (ins.val r)) hwf' (by omega) (by omega)
      (by rw [hw₁, run_lt _ _ _ hz0, hw0]) (by rw [hw₁, run_lt _ _ _ hz1, hw1]) hR'
      (fun m hm => by have := hrange m (by simp; omega); rwa [wexec] at this)
    refine ⟨?_, fun m hm => ?_, ?_⟩
    · simp only [comp, ← hp]; exact WF_append hwf1 hwf2
    · obtain ⟨h1, h2⟩ := hspec2 m (by simp at hm; omega)
      simp only [comp, ← hp, wexec, List.length_append]
      refine ⟨?_, by rw [← Nat.add_assoc]; exact h2⟩
      rw [run_append, ← hw₁]; exact h1
    · simp only [comp, ← hp, List.length_append, List.length_cons]
      have h6 : 6 * W ^ 2 * (is.length + 1) = 6 * W ^ 2 * is.length + 6 * W ^ 2 := by ring
      linarith [hlen1, hlen2, h6]

/-! ### The circuit of a word program -/

/-- The input wires: register `i < nIn` on the wires `iW, …, iW + W - 1`. -/
def inWords (W : ℕ) (i : ℕ) : List ℕ := List.range' (i * W) W

/-- **The circuit of a word program** with `nIn` input registers: the inputs on the wires
`0, …, nIn W - 1`, a constant `0` on wire `nIn W` and a constant `1` on wire `nIn W + 1`, then the
compiled instructions. -/
def wcirc (W nIn : ℕ) (prog : List WIns) : List Gt :=
  Gt.const 0 :: Gt.const 1 ::
    (comp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn prog).1

/-- The words of the registers in `wcirc`. -/
def wout (W nIn : ℕ) (prog : List WIns) (m : ℕ) : List ℕ :=
  (comp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn prog).2 m

/-- The input assignment: the low `W` bits of the integers `x i`, two's complement. -/
def inBits (W nIn : ℕ) (x : ℕ → ℤ) (t : ℕ) : ZMod 2 :=
  if t < nIn * W then (((x (t / W) % 2 ^ W).toNat / 2 ^ (t % W) % 2 : ℕ) : ZMod 2) else 0

theorem numW_bits (w : ℕ → ZMod 2) (k : ℕ) (N : ℕ) : ∀ (W : ℕ),
    (∀ t < W, (w (k + t)).val = N / 2 ^ t % 2) → numW w (List.range' k W) = N % 2 ^ W
  | 0, _ => by simp [numW, Nat.mod_one]
  | W + 1, h => by
    rw [List.range'_succ, numW]
    have h0 := h 0 (by omega)
    simp only [add_zero, pow_zero, Nat.div_one] at h0
    have ih := numW_bits w (k + 1) (N / 2) W fun t ht => by
      have := h (t + 1) (by omega)
      rw [show k + (t + 1) = k + 1 + t by omega, pow_succ', ← Nat.div_div_eq_div_mul] at this
      exact this
    rw [h0, ih, pow_succ, Nat.mul_comm (2 ^ W) 2, Nat.mod_mul]

theorem inBits_holds (W nIn : ℕ) (x : ℕ → ℤ) {i : ℕ} (hi : i < nIn) (hW : 1 ≤ W) :
    Holds (inBits W nIn x) (inWords W i) W (x i) := by
  refine ⟨by simp [inWords], ?_⟩
  have h0 : 0 ≤ x i % 2 ^ W := Int.emod_nonneg _ (by positivity)
  rw [inWords, numW_bits _ _ ((x i % 2 ^ W).toNat) W fun t ht => ?_]
  · push_cast
    rw [Int.toNat_of_nonneg h0, Int.emod_emod_of_dvd _ (dvd_refl _)]
  · have hlt : i * W + t < nIn * W := by nlinarith
    have hdiv : (i * W + t) / W = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, zero_add]
    have hmod : (i * W + t) % W = t := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
    rw [inBits, ite_eq_left hlt, hdiv, hmod, ZMod.val_natCast, Nat.mod_mod]

/-- **The circuit of a word program is correct.** For inputs `x` and a program reading only
earlier registers whose register values all lie in the range of `W`-bit two's complement, after
running `wcirc` on the input bits every register word holds its value. The circuit is well
formed and has at most `2 + 6 W² ℓ` gates for `ℓ` instructions. -/
theorem wcirc_spec {W nIn : ℕ} (hW : 1 ≤ W) {prog : List WIns} (hwf : WWF nIn prog)
    (x : ℕ → ℤ) (hrange : ∀ m < nIn + prog.length, InRange W (wexec x nIn prog m)) :
    WF (nIn * W) (wcirc W nIn prog) ∧
      (∀ m < nIn + prog.length,
        Holds (run (inBits W nIn x) (nIn * W) (wcirc W nIn prog)) (wout W nIn prog m) W
          (wexec x nIn prog m)) ∧
      (wcirc W nIn prog).length ≤ 2 + 6 * W ^ 2 * prog.length := by
  set w₀ := inBits W nIn x
  set w₂ := run w₀ (nIn * W) [Gt.const 0, Gt.const 1] with hw₂
  have hz0 : w₂ (nIn * W) = 0 := by
    rw [hw₂, run_cons, run_cons, run_nil, Function.update_of_ne (by omega), Function.update_self]
    rfl
  have hz1 : w₂ (nIn * W + 1) = 1 := by
    rw [hw₂, run_cons, run_cons, run_nil, Function.update_self]; rfl
  have hR : ∀ i < nIn, Holds w₂ (inWords W i) W (x i) ∧ Below (nIn * W + 2) (inWords W i) := by
    intro i hi
    have hb : Below (nIn * W) (inWords W i) := by
      intro t ht
      rw [inWords, List.mem_range'_1] at ht
      nlinarith
    exact ⟨(inBits_holds W nIn x hi hW).run hb _, hb.mono (by omega)⟩
  obtain ⟨hwf2, hspec, hlen⟩ := comp_spec hW prog w₂ (nIn * W + 2) (inWords W) nIn x hwf
    (by omega) (by omega) hz0 hz1 hR hrange
  have hrun : run w₀ (nIn * W) (wcirc W nIn prog) =
      run w₂ (nIn * W + 2) (comp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn prog).1 := by
    rw [wcirc, show Gt.const 0 :: Gt.const 1 :: (comp W (nIn * W) (nIn * W + 1) (nIn * W + 2)
      (inWords W) nIn prog).1 = [Gt.const 0, Gt.const 1] ++ (comp W (nIn * W) (nIn * W + 1)
      (nIn * W + 2) (inWords W) nIn prog).1 from rfl, run_append, ← hw₂]
    rfl
  refine ⟨?_, fun m hm => ?_, ?_⟩
  · rw [wcirc, show Gt.const 0 :: Gt.const 1 :: (comp W (nIn * W) (nIn * W + 1) (nIn * W + 2)
      (inWords W) nIn prog).1 = [Gt.const 0, Gt.const 1] ++ (comp W (nIn * W) (nIn * W + 1)
      (nIn * W + 2) (inWords W) nIn prog).1 from rfl]
    refine WF_append (fun j hj => ?_) hwf2
    match j, hj with
    | 0, _ => trivial
    | 1, _ => trivial
  · rw [hrun, wout]; exact (hspec m hm).1
  · rw [wcirc, List.length_cons, List.length_cons]; omega

end SLC

end LinearQuerySynthesis
