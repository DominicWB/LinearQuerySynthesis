/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.DenseState
import LinearQuerySynthesis.BoolFormula

/-!
# The Boolean circuit of the dense-state oracle

A uniform construction of the classical oracle of Corollary D.2: a generator that, given the
supplied vector `y`, computes the `D` interval endpoints and phase records **once** and emits one
Boolean circuit (a formula, `BoolFormula.lean`) that computes the oracle bit `Dense.oracle y a` from
the binary encoding of the address `a`. On an address the circuit locates the interval that contains
the supplied offset, or selects the record of the supplied label, by a fixed scan over the `D`
records (comparators and equality tests with constants), and computes the requested parity; it does
not enumerate the `2^q` possible offsets.

**Encoding** (`inBits`, `nIn = 5⌈log₂ D⌉ + 7e + 32` bits): the mask `m` (`K₁ + K₂` bits), the tag in
two bits (present, value), the label word of the register (`K₁` bits) and the binary digits of the
offset (`q` bits). The other fields of the register are not read by the oracle.

**The circuit** (`form`): with `t` the offset and `lb` the label word,

* `P₁ = ⊕_x [lo_x ≤ t < hi_x] · (w₁(x) · m)` for the intervals `[lo_x, hi_x)` of the labels and the
  first words `w₁(x)` (label code and record code), if the lengths sum to `Q` (else `0`);
* `P₂ = ⊕_x [lb = x] · (w₂(x) · m) ⊕ [lb is no label] · (w₂(0) · m)` for the second words
  `w₂(x)` (the record code): the decoder sends a word that is no label's code to the label `0`;
* the output is `[tag present] · ([tag = false] P₁ ⊕ [tag = true] P₂)`.

**Results.**

* `eval_form`: the circuit of the exact entries computes `Dense.oracle y` on every encoded address.
* `genC`: the counted generator (the total mass, the masses and lengths of all labels in one pass,
  the entries of all labels in one pass with the running left end, and the emission: the three
  comparisons of each selector, the binary digits of the constants and one index operation per
  node); `genC_val`: it emits that circuit.
* **`generator`**: the emitted circuit computes `Dense.oracle y` on every encoded address, reads
  only the `nIn` input bits, has at most `224 D (⌈log₂ D⌉ + e + 1)` nodes, and the generation costs
  at most `cGen · D · W⁵` bit operations, `W = ⌈log₂ D⌉ + e + bi + 1`, for an input with
  denominators `2^{bi}` and entries of modulus at most `2`; **`generator_round`** for the rounded
  unit vector of Corollary D.2.
-/

open scoped Matrix

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Exec

namespace Dense

variable (D e : ℕ)

/-! ### The input layout -/

/-- The position of the tag-present bit; the mask occupies the positions `0, …, K₁ + K₂ - 1`, the
tag value is at `pT + 1`. -/
abbrev pT : ℕ := K₁ D + K₂ D e

/-- The first position of the label word. -/
abbrev pL : ℕ := K₁ D + K₂ D e + 2

/-- The first position of the offset. -/
abbrev pO : ℕ := K₁ D + K₂ D e + 2 + K₁ D

/-- The number of input bits. -/
abbrev nIn : ℕ := K₁ D + K₂ D e + 2 + K₁ D + q D e

theorem nIn_eq : nIn D e = 5 * Nat.clog 2 D + 7 * e + 32 := by
  unfold nIn K₁ K₂ q bP; ring

/-- **The binary encoding of an address** `(m, (t, r))`: the mask `m` at `0, …, K₁ + K₂ - 1`; the
tag at `pT` (present) and `pT + 1` (its value); the label word of `r` at `pL, …, pL + K₁ - 1`;
the binary digits of the offset of `r` at `pO, …, pO + q - 1`; `0` elsewhere. -/
def inBits (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) (i : ℕ) : ZMod 2 :=
  if h : i < K₁ D + K₂ D e then a.1 ⟨i, h⟩
  else if hP : i = K₁ D + K₂ D e then (if a.2.1 = none then 0 else 1)
  else if hV : i = K₁ D + K₂ D e + 1 then (if a.2.1 = some true then 1 else 0)
  else if h2 : i < K₁ D + K₂ D e + 2 + K₁ D then
    a.2.2.1.2.1 ⟨i - (K₁ D + K₂ D e + 2), by omega⟩
  else if i < K₁ D + K₂ D e + 2 + K₁ D + q D e then
    (((a.2.2.2 : ℕ) / 2 ^ (i - (K₁ D + K₂ D e + 2 + K₁ D)) % 2 : ℕ) : ZMod 2)
  else 0

variable {D e}

theorem inBits_mask (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) (i : Fin (K₁ D + K₂ D e)) :
    inBits D e a (0 + i) = a.1 i := by
  have hi := i.2
  simp only [inBits, zero_add, hi, ↓reduceDIte]

theorem inBits_tagP (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) :
    inBits D e a (pT D e) = if a.2.1 = none then 0 else 1 := by
  simp only [inBits, pT, lt_irrefl, ↓reduceDIte]

theorem inBits_tagV (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) :
    inBits D e a (pT D e + 1) = if a.2.1 = some true then 1 else 0 := by
  have h1 : ¬ K₁ D + K₂ D e + 1 < K₁ D + K₂ D e := by omega
  have h2 : ¬ K₁ D + K₂ D e + 1 = K₁ D + K₂ D e := by omega
  simp only [inBits, pT, h1, h2, ↓reduceDIte]

theorem inBits_lb (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) (j : ℕ) (hj : j < K₁ D) :
    inBits D e a (pL D e + j) = a.2.2.1.2.1 ⟨j, hj⟩ := by
  have h1 : ¬ K₁ D + K₂ D e + 2 + j < K₁ D + K₂ D e := by omega
  have h2 : ¬ K₁ D + K₂ D e + 2 + j = K₁ D + K₂ D e := by omega
  have h3 : ¬ K₁ D + K₂ D e + 2 + j = K₁ D + K₂ D e + 1 := by omega
  have h4 : K₁ D + K₂ D e + 2 + j < K₁ D + K₂ D e + 2 + K₁ D := by omega
  simp only [inBits, pL, h1, h2, h3, h4, ↓reduceDIte]
  exact congrArg a.2.2.1.2.1 (Fin.ext (Nat.add_sub_cancel_left _ _))

theorem inBits_off (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) (j : ℕ) (hj : j < q D e) :
    inBits D e a (pO D e + j) = (((a.2.2.2 : ℕ) / 2 ^ j % 2 : ℕ) : ZMod 2) := by
  have h1 : ¬ K₁ D + K₂ D e + 2 + K₁ D + j < K₁ D + K₂ D e := by omega
  have h2 : ¬ K₁ D + K₂ D e + 2 + K₁ D + j = K₁ D + K₂ D e := by omega
  have h3 : ¬ K₁ D + K₂ D e + 2 + K₁ D + j = K₁ D + K₂ D e + 1 := by omega
  have h4 : ¬ K₁ D + K₂ D e + 2 + K₁ D + j < K₁ D + K₂ D e + 2 + K₁ D := by omega
  have h5 : K₁ D + K₂ D e + 2 + K₁ D + j < K₁ D + K₂ D e + 2 + K₁ D + q D e := by omega
  simp only [inBits, pO, h1, h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte]
  rw [Nat.add_sub_cancel_left]

variable (D e)

/-! ### The circuit -/

/-- An entry of the emitted circuit: the label number, the interval `[lo, hi)` of offsets, the
word of the first lookup (label code and record code) and the word of the second lookup (the record
code). -/
abbrev Ent : Type :=
  ℕ × ℕ × ℕ × (Fin (K₁ D + K₂ D e) → ZMod 2) × (Fin (K₁ D + K₂ D e) → ZMod 2)

/-- The selector `[lo ≤ t < hi]` of the offset `t` (inputs `pO, …, pO + q - 1`). -/
def selF (lo hi : ℕ) : BF :=
  if lo < hi ∧ lo < 2 ^ q D e then
    .and (.not (BF.ltF (pO D e) lo (q D e)))
      (if 2 ^ q D e ≤ hi then .const 1 else BF.ltF (pO D e) hi (q D e))
  else .const 0

/-- The first part: the parity of the first word of the interval that contains the offset. -/
def part₁ (es : List (Ent D e)) (vd : Bool) : BF :=
  if vd then BF.xorL (es.map fun en => .and (selF D e en.2.1 en.2.2.1) (BF.parF 0 en.2.2.2.1))
  else .const 0

/-- The second part: the parity of the second word of the label whose code is the label word, and
of the label `0` (the first entry) if the label word is no label's code. -/
def part₂ (es : List (Ent D e)) : BF :=
  .xor (BF.xorL (es.map fun en => .and (BF.eqF (pL D e) en.1 (K₁ D)) (BF.parF 0 en.2.2.2.2)))
    (.and (.not (BF.xorL (es.map fun en => BF.eqF (pL D e) en.1 (K₁ D))))
      (BF.parF 0 (es.getD 0 default).2.2.2.2))

/-- **The emitted circuit**: `[tag present] · ([tag = false] P₁ ⊕ [tag = true] P₂)`. -/
def form (es : List (Ent D e)) (vd : Bool) : BF :=
  .and (.var (pT D e))
    (.xor (.and (.not (.var (pT D e + 1))) (part₁ D e es vd))
      (.and (.var (pT D e + 1)) (part₂ D e es)))

/-! ### The gates on encoded addresses -/

variable {D e}

theorem eval_parF_mask (w : Fin (K₁ D + K₂ D e) → ZMod 2)
    (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) :
    (BF.parF 0 w).eval (inBits D e a) = dot w a.1 := by
  rw [BF.eval_parF, dot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inBits_mask]

theorem natBits_bit {K c : ℕ} (hc : c < 2 ^ K) (j : Fin K) :
    natBits K c j = ((c / 2 ^ (j : ℕ) % 2 : ℕ) : ZMod 2) := by
  rw [← ZMod.natCast_zmod_val (natBits K c j), natBits_apply, Nat.mod_eq_of_lt hc]

theorem natBits_zero (K : ℕ) : natBits K 0 = 0 := by
  funext j
  apply ZMod.val_injective
  rw [natBits_apply]
  simp

/-- The equality test with a number `c < 2^{K₁}`. -/
theorem eval_eqF_lb (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) {c : ℕ} (hc' : c < 2 ^ K₁ D) :
    (BF.eqF (pL D e) c (K₁ D)).eval (inBits D e a) =
      if bitsNat a.2.2.1.2.1 = c then 1 else 0 := by
  rw [BF.eval_eqF]
  congr 1
  apply propext
  constructor
  · intro h
    have hw : a.2.2.1.2.1 = natBits (K₁ D) c := by
      funext j
      rw [natBits_bit hc' j, ← h j j.2, inBits_lb a j j.2]
    rw [hw, bitsNat_natBits hc']
  · intro h j hj
    rw [inBits_lb a j hj, ← natBits_bitsNat a.2.2.1.2.1, h, natBits_bit hc' ⟨j, hj⟩]

/-- The selector of an interval. -/
theorem eval_selF (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) (lo hi : ℕ) :
    (selF D e lo hi).eval (inBits D e a) =
      if lo ≤ (a.2.2.2 : ℕ) ∧ (a.2.2.2 : ℕ) < hi then 1 else 0 := by
  have ht : (a.2.2.2 : ℕ) < 2 ^ q D e := a.2.2.2.2
  have hx : ∀ j < q D e, inBits D e a (pO D e + j) = (((a.2.2.2 : ℕ) / 2 ^ j % 2 : ℕ) : ZMod 2) :=
    fun j hj => inBits_off a j hj
  unfold selF
  by_cases hlh : lo < hi ∧ lo < 2 ^ q D e
  · simp only [hlh, and_self, ↓reduceIte, BF.eval]
    rw [BF.eval_ltF _ _ _ _ _ hx, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hlh.2]
    by_cases hq : 2 ^ q D e ≤ hi
    · simp only [hq, ↓reduceIte, BF.eval]
      split_ifs <;> first | decide | omega
    · have hhi' : hi < 2 ^ q D e := by omega
      simp only [hq, ↓reduceIte]
      rw [BF.eval_ltF _ _ _ _ _ hx, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hhi']
      split_ifs <;> first | decide | omega
  · have : ¬ (lo ≤ (a.2.2.2 : ℕ) ∧ (a.2.2.2 : ℕ) < hi) := fun h => hlh ⟨by omega, by omega⟩
    simp only [hlh, this, ↓reduceIte, BF.eval]

/-- Sums of indicators of the label number. -/
theorem sum_lb {D : ℕ} (b : ℕ) (f : Fin D → ZMod 2) :
    ∑ x : Fin D, (if b = (x : ℕ) then (1 : ZMod 2) else 0) * f x =
      if h : b < D then f ⟨b, h⟩ else 0 := by
  by_cases h : b < D
  · simp only [h, ↓reduceDIte]
    have e1 : ∀ x : Fin D, (if b = (x : ℕ) then (1 : ZMod 2) else 0) * f x =
        if x = ⟨b, h⟩ then f x else 0 := by
      intro x
      by_cases hx : x = ⟨b, h⟩
      · subst hx; simp
      · have : b ≠ (x : ℕ) := fun h' => hx (Fin.ext h'.symm)
        simp [this, hx]
    rw [Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_ite_eq']
    simp
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    have : b ≠ (x : ℕ) := fun h' => h (h' ▸ x.2)
    simp [this]

/-! ### The entries of the supplied vector -/

variable (D e) [NeZero D]

/-- The record of the label `x` with the left end `lo`. -/
def recAt (y : Fin D → QC) (x : Fin D) (lo : ℕ) : RecT (Qn D e) (Bn e) :=
  (Fin.ofNat (Qn D e + 1) lo, Fin.ofNat (Qn D e + 1) ((recs D e y).len x),
    Fin.ofNat (Bn e) ((recs D e y).ph x))

/-- The entry of the label `x` with the left end `lo`. -/
def entAt (y : Fin D → QC) (x : Fin D) (lo : ℕ) : Ent D e :=
  (x.val, lo, lo + (recs D e y).len x,
    Fin.append (code D x) (recCode (K₂ D e) (Qn D e) (Bn e) (recAt D e y x lo)),
    Fin.append 0 (recCode (K₂ D e) (Qn D e) (Bn e) (recAt D e y x lo)))

/-- The left end of the interval of the label `x`. -/
def lo (y : Fin D → QC) (x : Fin D) : ℕ := ivLeft Enum.equiv (recs D e y).len (Enum.equiv x)

/-- **The entries of all labels**, in the order of the labels. -/
def ents (y : Fin D → QC) : List (Ent D e) :=
  (List.finRange D).map fun x => entAt D e y x (lo D e y x)

/-- Whether the interval lengths sum to `Q`. -/
def valid (y : Fin D → QC) : Bool := decide (∑ x, (recs D e y).len x = Qn D e)

variable {D e}

theorem dec_eq (w : Fin (K₁ D) → ZMod 2) :
    dec D w = if h : bitsNat w < D then ⟨bitsNat w, h⟩ else 0 := by
  have hz : enumCode (Fin D) (K₁ D) (0 : Fin D) = 0 := by
    rw [enumCode]; exact natBits_zero _
  simp only [dec, zdec, hz, add_zero, edec]
  by_cases h : bitsNat w < D
  · have h' : bitsNat w < Enum.card (Fin D) := h
    simp only [h', ↓reduceDIte, Option.getD_some, h]
    rfl
  · have h' : ¬ bitsNat w < Enum.card (Fin D) := h
    simp only [h', ↓reduceDIte, Option.getD_none, h]

omit [NeZero D] in
/-- **The interval of an offset**: when the lengths sum to `Q`, the offset `t` lies in the interval
of the label `x` exactly when `x` is the label of `t`. -/
theorem iv_iff (y : Fin D → QC) (h : ∑ x, (recs D e y).len x = Qn D e) (t : Fin (Qn D e))
    (x : Fin D) :
    (lo D e y x ≤ (t : ℕ) ∧ (t : ℕ) < lo D e y x + (recs D e y).len x) ↔
      x = ivLabel Enum.equiv (recs D e y).len h t := by
  constructor
  · rintro ⟨h1, h2⟩
    have := ivLabel_eq_of Enum.equiv (recs D e y).len h t x.val x.isLt h1 h2
    rw [this]; rfl
  · intro hx
    obtain ⟨⟨i, j⟩, hp⟩ : ∃ p, (ivEquiv Enum.equiv (recs D e y).len h).symm t = p := ⟨_, rfl⟩
    have htt : ivEquiv Enum.equiv (recs D e y).len h ⟨i, j⟩ = t := by
      rw [← hp, Equiv.apply_symm_apply]
    have ht : (t : ℕ) = ivLeft Enum.equiv (recs D e y).len i + j := by
      have := ivEquiv_val Enum.equiv (recs D e y).len h ⟨i, j⟩
      rw [htt] at this
      exact this
    have hlab : ivLabel Enum.equiv (recs D e y).len h t = Enum.equiv.symm i := by
      unfold ivLabel; rw [hp]
    rw [hlab] at hx
    rw [hx]
    have hj := j.2
    have hl : lo D e y (Enum.equiv.symm i) = ivLeft Enum.equiv (recs D e y).len i := by
      unfold lo; rw [Equiv.apply_symm_apply]
    rw [hl]
    exact ⟨by omega, by omega⟩

theorem ents_getD (y : Fin D → QC) : (ents D e y).getD 0 default = entAt D e y 0 (lo D e y 0) := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  rw [List.getD_eq_getElem _ _ (by simp [ents, hD])]
  simp only [ents, List.getElem_map, List.getElem_finRange]
  rfl

theorem eval_part₁ (y : Fin D → QC) (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) :
    (part₁ D e (ents D e y) (valid D e y)).eval (inBits D e a) =
      dot (wordR₁ (K₁ D) (K₂ D e) (Qn D e) (Bn e) (code D) (recs D e y) id a.2.2.2) a.1 := by
  unfold part₁ valid
  by_cases h : ∑ x, (recs D e y).len x = Qn D e
  · simp only [h, decide_true, ↓reduceIte]
    rw [BF.eval_xorL, ents, List.map_map, List.map_map, ← Fin.sum_univ_def]
    simp only [Function.comp_apply, entAt, BF.eval, eval_selF, eval_parF_mask, iv_iff y h a.2.2.2,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, wordR₁, h, ↓reduceDIte, id]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, BF.eval, wordR₁, ↓reduceDIte,
      dot_zero_left]

theorem eval_part₂ (y : Fin D → QC) (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) :
    (part₂ D e (ents D e y)).eval (inBits D e a) =
      dot (wordR₂ (K₁ D) (K₂ D e) (Qn D e) (Bn e) (dec D) (recs D e y) a.2.2.1.2.1) a.1 := by
  have hK : ∀ x : Fin D, (x : ℕ) < 2 ^ K₁ D := fun x => lt_of_lt_of_le x.2 (card_le D)
  unfold part₂
  rw [ents_getD]
  simp only [BF.eval, BF.eval_xorL, ents, List.map_map, ← Fin.sum_univ_def, Function.comp_apply,
    entAt, eval_parF_mask, eval_eqF_lb a (hK _)]
  have hs := sum_lb (D := D) (bitsNat a.2.2.1.2.1) fun _ => 1
  simp only [mul_one] at hs
  rw [sum_lb, hs, wordR₂, dec_eq]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases h : bitsNat a.2.2.1.2.1 < D
  · simp only [h, ↓reduceDIte, h11, zero_mul, add_zero]
    rfl
  · simp only [h, ↓reduceDIte, add_zero, one_mul, zero_add]
    rfl

/-- **The circuit of the exact entries computes the oracle** on every encoded address. -/
theorem eval_form (y : Fin D → QC) (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) :
    (form D e (ents D e y) (valid D e y)).eval (inBits D e a) = oracle D e y a := by
  have hP := inBits_tagP (D := D) (e := e) a
  have hV := inBits_tagV (D := D) (e := e) a
  have h1 := eval_part₁ y a
  have h2 := eval_part₂ y a
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [form, BF.eval, hP, hV, h1, h2]
  obtain ⟨m, ot, r⟩ := a
  cases ot with
  | none => simp [oracle, tagOracle, wordFn, tagWord, dot]
  | some t =>
    cases t
    · simp [oracle, tagOracle, wordFn, tagWord, words]
    · simp [oracle, tagOracle, wordFn, tagWord, words, h11]

/-! ### The counted generator -/

variable (D e)

/-- **The counted entries in one pass** over the labels `xs` and their lengths `ls`, with the
running left end `lo`: per label its phase residue, its record (left end and length below `Q + 1`,
residue below `B`), the record code, the code of the label and the next left end. -/
def entsC (y : Fin D → QC) : List (Fin D) → List ℕ → ℕ → Cnt (List (Ent D e))
  | x :: xs, l :: ls, lo =>
    let ph := phC D e y x
    let rc : RecT (Qn D e) (Bn e) :=
      (Fin.ofNat (Qn D e + 1) lo, Fin.ofNat (Qn D e + 1) l, Fin.ofNat (Bn e) ph.val)
    let cd := codeC D x
    let rest := entsC y xs ls (lo + l)
    ⟨(x.val, lo, lo + l, Fin.append cd.val (recCode (K₂ D e) (Qn D e) (Bn e) rc),
        Fin.append 0 (recCode (K₂ D e) (Qn D e) (Bn e) rc)) :: rest.val,
      ph.cost + cN lo (Qn D e + 1) + cN l (Qn D e + 1) + cN ph.val (Bn e) +
        enumCodeCost (RecT (Qn D e) (Bn e)) (K₂ D e) rc + cd.cost + cN lo l + rest.cost⟩
  | _, _, _ => ⟨[], 0⟩

/-- **The cost of the emission** of a formula `f` from the entries `es`: per entry the three
comparisons of the selector (`lo < hi`, `lo < Q`, `Q ≤ hi`) and the binary digits of the two ends of
the interval and of the label number, and one index operation per node. -/
def emitCost (es : List (Ent D e)) (f : BF) : ℕ :=
  (es.map fun en => cN en.2.1 en.2.2.1 + cN en.2.1 (Qn D e) + cN en.2.2.1 (Qn D e) +
    natBitsCost (q D e) en.2.1 + natBitsCost (q D e) en.2.2.1 + natBitsCost (K₁ D) en.1).sum +
    f.size * cN (nIn D e) (nIn D e)

/-- **The counted generator of the Boolean circuit** of the dense oracle of `y`: the total mass,
the masses and the interval lengths of all labels (one pass), their sum, the entries of all labels
(one pass), and the emission of the formula. -/
def genC (y : Fin D → QC) : Cnt BF :=
  let S := totC D y
  let ms := (Enum.labels (Fin D)).map fun x => massC D y S.val x
  let ls := lensC (Qn D e) (ms.map Cnt.val) 0
  let tl := sumNC ls.val 0
  let es := entsC D e y (Enum.labels (Fin D)) ls.val 0
  let f := form D e es.val (decide (tl.val = Qn D e))
  ⟨f, S.cost + (ms.map Cnt.cost).sum + ls.cost + tl.cost + cN tl.val (Qn D e) + es.cost +
    emitCost D e es.val f⟩

/-- The entries of a scan with the running left end `lo`. -/
def scanEnts (y : Fin D → QC) : List (Fin D) → ℕ → List (Ent D e)
  | [], _ => []
  | x :: xs, lo => entAt D e y x lo :: scanEnts y xs (lo + (recs D e y).len x)

variable {D e}

theorem entsC_val (y : Fin D → QC) : ∀ (xs : List (Fin D)) (lo : ℕ),
    (entsC D e y xs (xs.map (recs D e y).len) lo).val = scanEnts D e y xs lo
  | [], _ => rfl
  | x :: xs, lo => by
    simp only [List.map_cons, entsC, scanEnts, entsC_val y xs]
    congr 1
    simp only [entAt, recAt, codeC, phC, angleIdxC_val]
    rfl

theorem scanEnts_length (y : Fin D → QC) :
    ∀ (xs : List (Fin D)) (lo : ℕ), (scanEnts D e y xs lo).length = xs.length
  | [], _ => rfl
  | x :: xs, lo => by simp [scanEnts, scanEnts_length y xs]

theorem scanEnts_getElem (y : Fin D → QC) : ∀ (xs : List (Fin D)) (lo k : ℕ)
    (hk : k < (scanEnts D e y xs lo).length),
    (scanEnts D e y xs lo)[k] = entAt D e y (xs[k]'(by rwa [scanEnts_length] at hk))
      (lo + ((xs.take k).map (recs D e y).len).sum)
  | [], _, _, hk => absurd hk (by simp [scanEnts])
  | x :: xs, lo, 0, _ => by simp [scanEnts]
  | x :: xs, lo, k + 1, hk => by
    simp only [scanEnts, List.getElem_cons_succ, List.take_succ_cons, List.map_cons,
      List.sum_cons]
    rw [scanEnts_getElem y xs _ k]
    congr 1
    ring

omit [NeZero D] in
theorem lo_eq_take (y : Fin D → QC) (x : Fin D) :
    lo D e y x = (((List.finRange D).map (recs D e y).len).take x).sum := by
  unfold lo
  rw [ivLeft_eq_take]
  rfl

theorem scanEnts_finRange (y : Fin D → QC) : scanEnts D e y (List.finRange D) 0 = ents D e y := by
  apply List.ext_getElem
  · simp [scanEnts_length, ents]
  · intro k h1 h2
    rw [scanEnts_getElem]
    simp only [ents, List.getElem_map, List.getElem_finRange, zero_add]
    congr 1
    rw [lo_eq_take, List.map_take]
    rfl

theorem genC_ls (y : Fin D → QC) :
    (lensC (Qn D e) (((Enum.labels (Fin D)).map fun x => massC D y (totC D y).val x).map Cnt.val)
      0).val = (Enum.labels (Fin D)).map (recs D e y).len := by
  rw [totC_val, List.map_map]
  have : (Cnt.val ∘ fun x => massC D y (tot D y) x) = mass D y := rfl
  rw [this, lensC_val _ _ _ _ Enum.labels_nodup]
  rfl

/-- **The generator emits the circuit of the exact entries.** -/
theorem genC_val (y : Fin D → QC) : (genC D e y).val = form D e (ents D e y) (valid D e y) := by
  simp only [genC, Cnt.val_mk]
  rw [genC_ls, sumNC_val, entsC_val, labels_fin, scanEnts_finRange]
  congr 1
  simp only [valid, zero_add, Fin.sum_univ_def]

/-! ### The size of the circuit and its inputs -/

omit [NeZero D] in
theorem size_selF (lo hi : ℕ) : (selF D e lo hi).size ≤ 8 * q D e + 4 := by
  unfold selF
  have h1 := BF.size_ltF (pO D e) lo (q D e)
  have h2 := BF.size_ltF (pO D e) hi (q D e)
  split_ifs <;> simp only [BF.size] <;> omega

omit [NeZero D] in
theorem size_part₁ (es : List (Ent D e)) (vd : Bool) :
    (part₁ D e es vd).size ≤ es.length * (8 * q D e + 2 * (K₁ D + K₂ D e) + 7) + 1 := by
  unfold part₁
  split_ifs
  · rw [BF.size_xorL, List.map_map, List.length_map]
    have h := list_sum_map_le es
      (BF.size ∘ fun en => BF.and (selF D e en.2.1 en.2.2.1) (BF.parF 0 en.2.2.2.1))
      (8 * q D e + 2 * (K₁ D + K₂ D e) + 6) (fun en _ => by
        simp only [Function.comp_apply, BF.size, BF.size_parF]
        have := size_selF (D := D) (e := e) en.2.1 en.2.2.1
        omega)
    have e1 : es.length * (8 * q D e + 2 * (K₁ D + K₂ D e) + 7) =
        es.length * (8 * q D e + 2 * (K₁ D + K₂ D e) + 6) + es.length := by ring
    omega
  · simp only [BF.size]; omega

omit [NeZero D] in
theorem size_part₂ (es : List (Ent D e)) :
    (part₂ D e es).size ≤ es.length * (6 * K₁ D + 2 * (K₁ D + K₂ D e) + 6) +
      2 * (K₁ D + K₂ D e) + 6 := by
  unfold part₂
  simp only [BF.size, BF.size_xorL, List.map_map, List.length_map, BF.size_parF]
  have h1 := list_sum_map_le es
    (BF.size ∘ fun en => BF.and (BF.eqF (pL D e) en.1 (K₁ D)) (BF.parF 0 en.2.2.2.2))
    (3 * K₁ D + 2 * (K₁ D + K₂ D e) + 3) (fun en _ => by
      simp only [Function.comp_apply, BF.size, BF.size_parF]
      have := BF.size_eqF (pL D e) en.1 (K₁ D)
      omega)
  have h2 := list_sum_map_le es (BF.size ∘ fun en => BF.eqF (pL D e) en.1 (K₁ D))
    (3 * K₁ D + 1) (fun en _ => by
      simp only [Function.comp_apply]
      exact BF.size_eqF (pL D e) en.1 (K₁ D))
  have e1 : es.length * (6 * K₁ D + 2 * (K₁ D + K₂ D e) + 6) =
      es.length * (3 * K₁ D + 2 * (K₁ D + K₂ D e) + 3) + es.length * (3 * K₁ D + 1) +
        2 * es.length := by ring
  omega

omit [NeZero D] in
/-- **The size of the emitted circuit**: `O(1)` comparators, equality tests and parities per
entry. -/
theorem size_form (es : List (Ent D e)) (vd : Bool) :
    (form D e es vd).size ≤ es.length * (8 * q D e + 6 * K₁ D + 4 * (K₁ D + K₂ D e) + 13) +
      2 * (K₁ D + K₂ D e) + 15 := by
  have h1 := size_part₁ es vd
  have h2 := size_part₂ es
  simp only [form, BF.size]
  have e1 : es.length * (8 * q D e + 6 * K₁ D + 4 * (K₁ D + K₂ D e) + 13) =
      es.length * (8 * q D e + 2 * (K₁ D + K₂ D e) + 7) +
        es.length * (6 * K₁ D + 2 * (K₁ D + K₂ D e) + 6) := by ring
  omega

omit [NeZero D] in
theorem varsLt_selF (lo hi : ℕ) : (selF D e lo hi).VarsLt (nIn D e) := by
  unfold selF
  split_ifs
  · exact ⟨BF.varsLt_ltF lo le_rfl, trivial⟩
  · exact ⟨BF.varsLt_ltF lo le_rfl, BF.varsLt_ltF hi le_rfl⟩
  · trivial

omit [NeZero D] in
/-- **The emitted circuit reads only the `nIn` input bits.** -/
theorem varsLt_form (es : List (Ent D e)) (vd : Bool) : (form D e es vd).VarsLt (nIn D e) := by
  have hpar : ∀ w : Fin (K₁ D + K₂ D e) → ZMod 2, (BF.parF 0 w).VarsLt (nIn D e) := fun w =>
    BF.varsLt_parF w (by simp only [nIn]; omega)
  have heq : ∀ c, (BF.eqF (pL D e) c (K₁ D)).VarsLt (nIn D e) := fun c =>
    BF.varsLt_eqF c (by simp only [pL, nIn]; omega)
  have h0 : K₁ D + K₂ D e < nIn D e := by simp only [nIn]; omega
  have h1 : K₁ D + K₂ D e + 1 < nIn D e := by simp only [nIn]; omega
  refine ⟨h0, ⟨⟨h1, ?_⟩, ⟨h1, ?_⟩⟩⟩
  · unfold part₁
    split_ifs
    · refine BF.varsLt_xorL fun f hf => ?_
      obtain ⟨en, -, rfl⟩ := List.mem_map.1 hf
      exact ⟨varsLt_selF _ _, hpar _⟩
    · trivial
  · refine ⟨BF.varsLt_xorL fun f hf => ?_, ⟨BF.varsLt_xorL fun f hf => ?_, hpar _⟩⟩
    · obtain ⟨en, -, rfl⟩ := List.mem_map.1 hf
      exact ⟨heq _, hpar _⟩
    · obtain ⟨en, -, rfl⟩ := List.mem_map.1 hf
      exact heq _

/-! ### The cost of the generator -/

set_option maxHeartbeats 800000 in
/-- The facts of the counted pieces of the dense evaluator, for an input with denominators
dividing `2^{bi}` and entries of modulus at most `2` (as in the proof of `bitC_cost`). -/
theorem cost_facts (y : Fin D → QC) (bi : ℕ) (hy : ∀ x, Bd (2 ^ bi) 2 (y x)) :
    ∃ Dm : ℕ, 0 < Dm ∧ (totC D y).cost ≤ 4 * D * uN (Zd D e bi) ∧
      (∀ x, ((massC D y (tot D y) x).val).den ∣ Dm) ∧
      (∀ x, |(massC D y (tot D y) x).val| ≤ ((1 : ℕ) : ℚ)) ∧
      (∀ x, (massC D y (tot D y) x).cost ≤ 4 * uN (Zd D e bi)) ∧
      (∀ x, (phC D e y x).cost ≤ angCost (prec e) (bP e) (2 ^ bi) 2) ∧
      (∀ x, (phC D e y x).val < Bn e) ∧
      (∀ g, (codeC D g).cost ≤ 5 * K₁ D * uN (Zd D e bi)) ∧
      Zof ((Qn D e + 1) * (Enum.card (Fin D) * 1 + 1)) Dm ≤ Zd D e bi ∧
      (Enum.card (Fin D) * (Qn D e * (Enum.card (Fin D) * 1 + 1)) + Qn D e + Bn e +
        Enum.card (Fin D) + 2).size ≤ Zd D e bi ∧
      (Enum.card (Fin D)).size ≤ Zd D e bi ∧
      (Enum.card (RecT (Qn D e) (Bn e))).size ≤ Zd D e bi ∧ 2 ≤ Zd D e bi := by
  set Z := Zd D e bi with hZ
  set M := 2 ^ bi * 2 ^ bi with hMdef
  have hM0 : 0 < M := by positivity
  have hD1 : 1 ≤ D := NeZero.one_le
  have hK := card_le D
  have hP1 : 1 ≤ 2 ^ K₁ D := Nat.one_le_two_pow
  -- sizes
  have hsD : D.size ≤ K₁ D + 1 := size_le_of_lt (by rw [pow_succ]; omega)
  have hsM : M.size ≤ 2 * bi + 1 := by rw [hMdef, ← pow_add, size_two_pow]; omega
  have h4DM : 4 * D * M < 2 ^ (K₁ D + 2 * bi + 3) := by
    have a1 : D * M ≤ 2 ^ K₁ D * M := Nat.mul_le_mul_right _ hK
    have e1 : 2 ^ (K₁ D + 2 * bi + 3) = 8 * (2 ^ K₁ D * M) := by
      rw [hMdef, ← pow_add]; rw [show K₁ D + 2 * bi + 3 = 3 + (K₁ D + (bi + bi)) by ring, pow_add,
        pow_add]; norm_num
    have a2 : 0 < 2 ^ K₁ D * M := by positivity
    rw [e1, show 4 * D * M = 4 * (D * M) by ring]
    omega
  have hs4DM : (4 * D * M).size ≤ K₁ D + 2 * bi + 3 := size_le_of_lt h4DM
  have hZf : Zof (4 * D) M ≤ Z := by
    unfold Zof
    rw [hZ, Zd, K₁] at *
    omega
  have h2Z : 2 ≤ Z := by rw [hZ, Zd]; omega
  -- the entries
  have hq : ∀ x, _ := fun x => qc_facts (D := 2 ^ bi) (Mo := 2) (hy x).1 (by exact_mod_cast (hy x).2)
  have hbiM : 2 ^ bi ∣ M := Dvd.intro _ rfl
  have h4D : ((2 ^ 2 : ℕ) : ℚ) ≤ ((4 * D : ℕ) : ℚ) := by push_cast; norm_num; exact_mod_cast hD1
  have h2D : ((2 : ℕ) : ℚ) ≤ ((4 * D : ℕ) : ℚ) := by
    push_cast; linarith [show (1 : ℚ) ≤ D by exact_mod_cast hD1]
  have zz : ∀ q : ℚ, q.den ∣ M → |q| ≤ ((4 * D : ℕ) : ℚ) → szQ q ≤ Z :=
    fun q hq ha => (szQ_le_of hq hM0 ha).trans hZf
  have hnsq : ∀ x, (nsqC (y x)).cost ≤ 3 * uN Z := by
    intro x
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hq x
    have z1 := zz _ ((hy x).1.1.trans hbiM) (h4.trans h2D)
    have z2 := zz _ ((hy x).1.2.trans hbiM) (h5.trans h2D)
    have z3 := zz _ h1 (h6.trans h4D)
    have z4 := zz _ h2 (h7.trans h4D)
    have c1 := cQ_le_uN z1 z1
    have c2 := cQ_le_uN z2 z2
    have c3 := cQ_le_uN z3 z4
    simp only [nsqC]
    omega
  -- the total
  have hlist : ∀ v ∈ (Enum.labels (Fin D)).map (fun x => QC.normSq (y x)), v.den ∣ M := by
    intro v hv
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
    exact (hq x).2.2.1
  have hlsum : (((Enum.labels (Fin D)).map (fun x => QC.normSq (y x))).map fun v => |v|).sum ≤
      ((4 * D : ℕ) : ℚ) := by
    have := List.sum_le_length_nsmul (((Enum.labels (Fin D)).map (fun x => QC.normSq (y x))).map
      fun v => |v|) (4 : ℚ) (fun v hv => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hu
        have := (hq x).2.2.2.2.2.2.2
        push_cast at this; exact this)
    simp only [List.length_map, labels_length, nsmul_eq_mul] at this
    push_cast
    have hc : (Enum.card (Fin D) : ℚ) = D := by rfl
    rw [hc] at this; linarith
  have htot_eq : tot D y = ((Enum.labels (Fin D)).map fun x => QC.normSq (y x)).sum := by
    rw [tot, sum_eq_labels]
  have htd : (tot D y).den ∣ M := by rw [htot_eq]; exact den_sum_dvd _ hlist
  have hta : |tot D y| ≤ ((4 * D : ℕ) : ℚ) := by rw [htot_eq]; exact (abs_sum_le' _).trans hlsum
  have htot : (totC D y).cost ≤ 3 * D * uN Z + D * uN Z := by
    simp only [totC, Cnt.cost_mk]
    have c1 := list_sum_map_le (Enum.labels (Fin D)) (fun x => (nsqC (y x)).cost) (3 * uN Z)
      (fun x _ => hnsq x)
    have c2 := sumQC_cost_le hM0 hZf ((Enum.labels (Fin D)).map fun x => QC.normSq (y x)) 0
      (by simp) hlist (by simpa using hlsum)
    simp only [List.length_map, labels_length] at c1 c2
    have hc : Enum.card (Fin D) = D := rfl
    rw [hc] at c1 c2
    have e : D * (3 * uN Z) = 3 * D * uN Z := by ring
    omega
  -- the masses
  set Dm := max 1 (tot D y * M).num.toNat with hDm
  have hDm0 : 0 < Dm := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hNle : (tot D y * M).num.toNat ≤ 4 * D * M := by
    obtain ⟨Bz, hB⟩ := mul_eq_int htd
    have hB0 : 0 ≤ Bz := by
      have : (0 : ℚ) ≤ Bz := by rw [← hB]; exact mul_nonneg (tot_nonneg D y) (Nat.cast_nonneg _)
      exact_mod_cast this
    rw [hB, Rat.num_intCast]
    have h1 : (Bz : ℚ) ≤ ((4 * D * M : ℕ) : ℚ) := by
      rw [← hB]; push_cast
      have := (le_abs_self (tot D y)).trans hta
      push_cast at this
      exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
    have h2 : Bz ≤ ((4 * D * M : ℕ) : ℤ) := by exact_mod_cast h1
    omega
  have hsDm : Dm.size ≤ K₁ D + 2 * bi + 3 := by
    rw [hDm]
    rcases le_total 1 (tot D y * M).num.toNat with h | h
    · rw [max_eq_right h]; exact (Nat.size_le_size hNle).trans hs4DM
    · rw [max_eq_left h]; exact (Nat.size_le_size (le_refl 1)).trans (by norm_num)
  have hmd : ∀ x, ((massC D y (tot D y) x).val).den ∣ Dm := fun x =>
    mass_den D y hM0 (fun x => (hq x).2.2.1) htd x
  have hma : ∀ x, |(massC D y (tot D y) x).val| ≤ ((1 : ℕ) : ℚ) := by
    intro x
    show |QC.normSq (y x) / tot D y| ≤ ((1 : ℕ) : ℚ)
    have h0 := normSq_nonneg' (y x)
    have h1 : QC.normSq (y x) ≤ tot D y :=
      Finset.single_le_sum (f := fun x => QC.normSq (y x)) (fun j _ => normSq_nonneg' _)
        (Finset.mem_univ x)
    rw [abs_of_nonneg (div_nonneg h0 (tot_nonneg D y))]
    push_cast
    exact div_le_one_of_le₀ h1 (tot_nonneg D y)
  have hmc : ∀ x, (massC D y (tot D y) x).cost ≤ 4 * uN Z := by
    intro x
    obtain ⟨-, -, h3, -, -, -, -, h8⟩ := hq x
    have c1 := hnsq x
    have c2 := cQ_le_uN (zz _ h3 (h8.trans h4D)) (zz _ htd hta)
    simp only [massC, Cnt.cost_mk]
    omega
  have hph : ∀ x, (phC D e y x).cost ≤ angCost (prec e) (bP e) (2 ^ bi) 2 := fun x =>
    angleIdxC_cost (by unfold prec; omega) (by positivity) le_rfl (by exact_mod_cast hy x)
  have hphv : ∀ x, (phC D e y x).val < Bn e := fun x => by
    simp only [phC]; rw [angleIdxC_val]; exact Nat.mod_lt _ (by positivity)
  have hcX : (Enum.card (Fin D)).size ≤ Z := by
    show D.size ≤ Z; rw [hZ, Zd, K₁] at *; omega
  have hK1Z : K₁ D + 1 ≤ Z := by rw [hZ, Zd, K₁]; omega
  have hcd : ∀ g, (codeC D g).cost ≤ 5 * K₁ D * uN Z := by
    intro g
    have := zcodeCost_le (α := Fin D) (K₁ D) 0 g hcX h2Z
    simp only [codeC, Cnt.cost_mk]
    have hds : CEnum.dsteps (Fin D) = 0 := rfl
    rw [hds] at this; simpa using this
  have hdc : ∀ w, (decC D w).cost ≤ (5 * K₁ D + 1) * uN Z := by
    intro w
    have := zdecCost_le (α := Fin D) (K₁ D) 0 w hcX hK1Z h2Z
    simp only [decC, Cnt.cost_mk]
    have hds : CEnum.dsteps (Fin D) = 0 := rfl
    rw [hds] at this; simpa using this
  -- the sizes of the record lookups
  have hQs : (Qn D e + 1).size ≤ q D e + 1 := size_le_of_lt (by
    unfold Qn; rw [pow_succ]
    have : 2 ≤ 2 ^ q D e := by
      have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show 1 ≤ q D e by unfold q; omega)
      simpa using this
    omega)
  have hD1s : (D + 1).size ≤ K₁ D + 2 := size_le_of_lt (by
    rw [pow_succ, pow_succ]; omega)
  have hZ1 : Zof ((Qn D e + 1) * (Enum.card (Fin D) * 1 + 1)) Dm ≤ Z := by
    have hc : Enum.card (Fin D) * 1 + 1 = D + 1 := by rw [mul_one]; rfl
    rw [hc]
    unfold Zof
    have h1 := size_mul_le ((Qn D e + 1) * (D + 1)) Dm
    have h2 := size_mul_le (Qn D e + 1) (D + 1)
    rw [hZ, Zd, q, K₁] at *
    omega
  have hZ2 : (Enum.card (Fin D) * (Qn D e * (Enum.card (Fin D) * 1 + 1)) + Qn D e + Bn e +
      Enum.card (Fin D) + 2).size ≤ Z := by
    have hc : Enum.card (Fin D) = D := rfl
    rw [hc]
    have hB1 : 1 ≤ Bn e := Nat.one_le_two_pow
    have hQ1 : 1 ≤ Qn D e := Nat.one_le_two_pow
    have hlt : D * (Qn D e * (D * 1 + 1)) + Qn D e + Bn e + D + 2 <
        2 ^ (2 * K₁ D + q D e + bP e + 4) := by
      have e1 : 2 ^ (2 * K₁ D + q D e + bP e + 4) = 16 * (2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e) := by
        rw [Qn, Bn, ← pow_add, ← pow_add, ← pow_add]
        rw [show 2 * K₁ D + q D e + bP e + 4 = 4 + (K₁ D + K₁ D + q D e + bP e) by ring, pow_add]
        norm_num
      rw [e1]
      have a1 : D * (Qn D e * (D * 1 + 1)) ≤ 2 ^ K₁ D * (Qn D e * (2 ^ K₁ D + 1)) := by
        rw [mul_one]; gcongr
      have a2 : 2 ^ K₁ D * (Qn D e * (2 ^ K₁ D + 1)) ≤ 2 * (2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e) := by
        have : 2 ^ K₁ D + 1 ≤ 2 * 2 ^ K₁ D := by omega
        calc 2 ^ K₁ D * (Qn D e * (2 ^ K₁ D + 1)) ≤ 2 ^ K₁ D * (Qn D e * (2 * 2 ^ K₁ D)) := by gcongr
          _ = 2 * (2 ^ K₁ D * 2 ^ K₁ D * Qn D e * 1) := by ring
          _ ≤ 2 * (2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e) := by gcongr
      have hP : 1 ≤ 2 ^ K₁ D * 2 ^ K₁ D := Nat.one_le_iff_ne_zero.2 (by positivity)
      have a3 : Qn D e ≤ 2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e := by
        calc Qn D e = 1 * Qn D e * 1 := by ring
          _ ≤ 2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e := by gcongr
      have a4 : Bn e ≤ 2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e := by
        calc Bn e = 1 * 1 * Bn e := by ring
          _ ≤ 2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e := by gcongr
      have a5 : D ≤ 2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e := by
        calc D ≤ 2 ^ K₁ D * 1 * 1 * 1 := by simpa using hK
          _ ≤ 2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e := by gcongr
      have a6 : 1 ≤ 2 ^ K₁ D * 2 ^ K₁ D * Qn D e * Bn e := le_trans hD1 a5
      omega
    have := size_le_of_lt hlt
    rw [hZ, Zd]
    unfold q bP K₁ at this
    omega
  have hcR : (Enum.card (RecT (Qn D e) (Bn e))).size ≤ Z := by
    have hc : Enum.card (RecT (Qn D e) (Bn e)) = (Qn D e + 1) * ((Qn D e + 1) * Bn e) := rfl
    rw [hc]
    have h1 := size_mul_le (Qn D e + 1) ((Qn D e + 1) * Bn e)
    have h2 := size_mul_le (Qn D e + 1) (Bn e)
    have h3 : (Bn e).size = bP e + 1 := size_two_pow _
    rw [hZ, Zd]
    unfold q bP at *
    omega
  have e4 : 3 * D * uN Z + D * uN Z = 4 * D * uN Z := by ring
  exact ⟨Dm, hDm0, by omega, hmd, hma, hmc, hph, hphv, hcd, hZ1, hZ2, hcX, hcR, h2Z⟩

theorem entsC_cost_le (y : Fin D → QC) {X0 Z Aph Acd : ℕ} (hX : X0.size ≤ Z)
    (hQB : Qn D e + 1 + Bn e ≤ X0) (hcR : (Enum.card (RecT (Qn D e) (Bn e))).size ≤ Z)
    (hZ : 2 ≤ Z) (hph : ∀ x, (phC D e y x).cost ≤ Aph) (hphv : ∀ x, (phC D e y x).val < Bn e)
    (hcd : ∀ g, (codeC D g).cost ≤ Acd) :
    ∀ (xs : List (Fin D)) (ls : List ℕ) (lo : ℕ), lo + ls.sum ≤ X0 →
      (entsC D e y xs ls lo).cost ≤ xs.length * (Aph + Acd + (2 * K₂ D e + 8) * uN Z)
  | [], _, _, _ => by simp [entsC]
  | _ :: _, [], _, _ => by simp [entsC]
  | x :: xs, l :: ls, lo, h => by
    simp only [List.sum_cons] at h
    have ih := entsC_cost_le y hX hQB hcR hZ hph hphv hcd xs ls (lo + l) (by omega)
    have c1 : cN lo (Qn D e + 1) ≤ uN Z := cN_le_of (by omega) (by omega) hX
    have c2 : cN l (Qn D e + 1) ≤ uN Z := cN_le_of (by omega) (by omega) hX
    have c3 : cN (phC D e y x).val (Bn e) ≤ uN Z :=
      cN_le_of (by have := hphv x; omega) (by omega) hX
    have c4 := enumCodeCost_le (RecT (Qn D e) (Bn e)) (K₂ D e)
      (Fin.ofNat (Qn D e + 1) lo, Fin.ofNat (Qn D e + 1) l, Fin.ofNat (Bn e) (phC D e y x).val)
      hcR hZ
    have hdR : CEnum.dsteps (RecT (Qn D e) (Bn e)) = 4 := dsteps_RecT _ _
    rw [hdR] at c4
    have c5 : cN lo l ≤ uN Z := cN_le_of (by omega) (by omega) hX
    have h1 := hph x
    have h2 := hcd x
    simp only [entsC, List.length_cons]
    have e1 : (xs.length + 1) * (Aph + Acd + (2 * K₂ D e + 8) * uN Z) =
        xs.length * (Aph + Acd + (2 * K₂ D e + 8) * uN Z) +
          (Aph + Acd + ((4 + 2 * K₂ D e) * uN Z + 4 * uN Z)) := by ring
    omega

theorem entsC_mem (y : Fin D → QC) {X0 : ℕ} : ∀ (xs : List (Fin D)) (ls : List ℕ) (lo : ℕ),
    lo + ls.sum ≤ X0 → ∀ en ∈ (entsC D e y xs ls lo).val, en.1 < D ∧ en.2.1 ≤ X0 ∧ en.2.2.1 ≤ X0
  | [], _, _, _ => by simp [entsC]
  | _ :: _, [], _, _ => by simp [entsC]
  | x :: xs, l :: ls, lo, h => by
    simp only [List.sum_cons] at h
    intro en hen
    simp only [entsC, List.mem_cons] at hen
    rcases hen with rfl | hen
    · exact ⟨x.2, show lo ≤ X0 by omega, show lo + l ≤ X0 by omega⟩
    · exact entsC_mem y xs ls (lo + l) (by omega) en hen

theorem entsC_length_le (y : Fin D → QC) : ∀ (xs : List (Fin D)) (ls : List ℕ) (lo : ℕ),
    (entsC D e y xs ls lo).val.length ≤ xs.length
  | [], _, _ => by simp [entsC]
  | _ :: _, [], _ => by simp [entsC]
  | x :: xs, l :: ls, lo => by
    simp only [entsC, List.length_cons]
    have := entsC_length_le y xs ls (lo + l)
    omega

omit [NeZero D] in
theorem emitCost_le (es : List (Ent D e)) (f : BF) {X0 Z : ℕ} (hX : X0.size ≤ Z) (h2 : 2 ≤ X0)
    (hes : ∀ en ∈ es, en.1 < D ∧ en.2.1 ≤ X0 ∧ en.2.2.1 ≤ X0) (hD : D ≤ X0) (hQ : Qn D e ≤ X0)
    (hn : (nIn D e).size ≤ Z) :
    emitCost D e es f ≤ es.length * ((4 * q D e + 2 * K₁ D + 3) * uN Z) + f.size * uN Z := by
  unfold emitCost
  have h1 := list_sum_map_le es (fun en => cN en.2.1 en.2.2.1 + cN en.2.1 (Qn D e) +
    cN en.2.2.1 (Qn D e) + natBitsCost (q D e) en.2.1 + natBitsCost (q D e) en.2.2.1 +
    natBitsCost (K₁ D) en.1) ((4 * q D e + 2 * K₁ D + 3) * uN Z)
    (fun en hen => by
      obtain ⟨a1, a2, a3⟩ := hes en hen
      unfold natBitsCost
      have b1 : cN en.2.1 2 ≤ uN Z := cN_le_of a2 h2 hX
      have b2 : cN en.2.2.1 2 ≤ uN Z := cN_le_of a3 h2 hX
      have b3 : cN en.1 2 ≤ uN Z := cN_le_of (by omega) h2 hX
      have b4 : cN en.2.1 en.2.2.1 ≤ uN Z := cN_le_of a2 a3 hX
      have b5 : cN en.2.1 (Qn D e) ≤ uN Z := cN_le_of a2 hQ hX
      have b6 : cN en.2.2.1 (Qn D e) ≤ uN Z := cN_le_of a3 hQ hX
      have d1 := Nat.mul_le_mul_left (2 * q D e) b1
      have d2 := Nat.mul_le_mul_left (2 * q D e) b2
      have d3 := Nat.mul_le_mul_left (2 * K₁ D) b3
      have e1 : (4 * q D e + 2 * K₁ D + 3) * uN Z =
          2 * q D e * uN Z + 2 * q D e * uN Z + 2 * K₁ D * uN Z + 3 * uN Z := by ring
      omega)
  have h3 : f.size * cN (nIn D e) (nIn D e) ≤ f.size * uN Z :=
    Nat.mul_le_mul_left _ (cN_le_uN hn hn)
  omega

/-- **The cost of the generator**: the records of all labels (`D` phase-residue searches and
`O(D (K₁ + K₂ + q))` operations on numbers of `Zd` bits) and the emission. -/
theorem genC_cost (y : Fin D → QC) (bi : ℕ) (hy : ∀ x, Bd (2 ^ bi) 2 (y x)) :
    (genC D e y).cost ≤ D * angCost (prec e) (bP e) (2 ^ bi) 2 +
      (D * (12 * q D e + 17 * K₁ D + 6 * K₂ D e + 37) + 2 * (K₁ D + K₂ D e) + 16) *
        uN (Zd D e bi) := by
  obtain ⟨Dm, hDm0, htot, hmd, hma, hmc, hph, hphv, hcd, hZ1, hZ2, hcX, hcR, h2Z⟩ :=
    cost_facts (e := e) y bi hy
  simp only [genC, Cnt.cost_mk]
  rw [totC_val]
  have hm : ((Enum.labels (Fin D)).map fun x => massC D y (tot D y) x).map Cnt.cost =
      (Enum.labels (Fin D)).map fun x => (massC D y (tot D y) x).cost := by
    rw [List.map_map]; rfl
  have hv : ((Enum.labels (Fin D)).map fun x => massC D y (tot D y) x).map Cnt.val =
      (Enum.labels (Fin D)).map fun x => (massC D y (tot D y) x).val := by
    rw [List.map_map]; rfl
  rw [hm, hv]
  set Z := Zd D e bi with hZ
  set X0 := Enum.card (Fin D) * (Qn D e * (Enum.card (Fin D) * 1 + 1)) + Qn D e + Bn e +
    Enum.card (Fin D) + 2 with hX0
  have hcard : Enum.card (Fin D) = D := rfl
  have hD1 : 1 ≤ D := NeZero.one_le
  -- the masses and the lengths
  obtain ⟨hld, hls⟩ := map_labels_facts (X := Fin D) (massC := massC D y (tot D y)) hmd hma
  have hMm : 1 ≤ Enum.card (Fin D) * 1 + 1 := by omega
  have hlen : ((Enum.labels (Fin D)).map fun x => (massC D y (tot D y) x).val).length = D := by
    rw [List.length_map, labels_length]; rfl
  have hb : |(0 : ℚ)| + ((((Enum.labels (Fin D)).map fun x => (massC D y (tot D y) x).val).map
      fun x => |x|).sum) ≤ ((Enum.card (Fin D) * 1 + 1 : ℕ) : ℚ) := by
    simp only [abs_zero, zero_add]; push_cast at hls ⊢; linarith
  have c1 := list_sum_map_le (Enum.labels (Fin D)) (fun x => (massC D y (tot D y) x).cost)
    (4 * uN Z) (fun x _ => hmc x)
  rw [labels_length, hcard] at c1
  have c4 := lensC_cost_le (Qn D e) Dm (Enum.card (Fin D) * 1 + 1) hDm0 hMm _ 0 (by simp) hld hb
  rw [hlen] at c4
  have c4' := Nat.mul_le_mul_left (D * 4) (uN_mono hZ1)
  have hlsum := lensC_sum_le (Qn D e) (Enum.card (Fin D) * 1 + 1) _ 0 hb
  rw [hlen] at hlsum
  have hll := lensC_length (Qn D e)
    ((Enum.labels (Fin D)).map fun x => (massC D y (tot D y) x).val) 0
  rw [hlen] at hll
  set ls := (lensC (Qn D e) ((Enum.labels (Fin D)).map fun x => (massC D y (tot D y) x).val)
    0).val with hls_def
  have hlsX : ls.sum + Qn D e + 1 + Bn e ≤ X0 := by
    rw [hX0, hcard]; rw [hcard] at hlsum
    omega
  -- the sum and the entries
  have c5 := sumNC_cost_le hZ2 ls 0 (by omega)
  rw [hll] at c5
  have c6 : cN (sumNC ls 0).val (Qn D e) ≤ uN Z :=
    cN_le_of (by rw [sumNC_val]; omega) (by omega) hZ2
  have c7 := entsC_cost_le (e := e) y hZ2 (by omega) hcR h2Z hph hphv hcd (Enum.labels (Fin D)) ls
    0 (by omega)
  rw [labels_length, hcard] at c7
  have hmem := entsC_mem (e := e) y (Enum.labels (Fin D)) ls 0 (X0 := X0) (by omega)
  have hlenE := entsC_length_le (e := e) y (Enum.labels (Fin D)) ls 0
  rw [labels_length, hcard] at hlenE
  -- the emission
  have hn : (nIn D e).size ≤ Z := by
    have h1 : (nIn D e).size ≤ nIn D e := Nat.size_le.2 Nat.lt_two_pow_self
    have h2 := nIn_eq D e
    rw [hZ, Zd]
    omega
  set es := (entsC D e y (Enum.labels (Fin D)) ls 0).val with hes_def
  have c8 := emitCost_le es (form D e es (decide ((sumNC ls 0).val = Qn D e))) hZ2
    (by omega) hmem (by rw [hX0, hcard]; omega) (by omega) hn
  have c9 := size_form es (decide ((sumNC ls 0).val = Qn D e))
  have c8' : es.length * ((4 * q D e + 2 * K₁ D + 3) * uN Z) ≤
      D * ((4 * q D e + 2 * K₁ D + 3) * uN Z) :=
    Nat.mul_le_mul_right _ hlenE
  have c9' : (form D e es (decide ((sumNC ls 0).val = Qn D e))).size * uN Z ≤
      (D * (8 * q D e + 6 * K₁ D + 4 * (K₁ D + K₂ D e) + 13) + 2 * (K₁ D + K₂ D e) + 15) *
        uN Z := by
    refine Nat.mul_le_mul_right _ (c9.trans ?_)
    have := Nat.mul_le_mul_right (8 * q D e + 6 * K₁ D + 4 * (K₁ D + K₂ D e) + 13) hlenE
    omega
  -- the total
  have e1 : (D * (12 * q D e + 17 * K₁ D + 6 * K₂ D e + 37) + 2 * (K₁ D + K₂ D e) + 16) * uN Z =
      4 * D * uN Z + D * (4 * uN Z) + D * 4 * uN Z + D * uN Z + uN Z +
        D * ((5 * K₁ D * uN Z) + (2 * K₂ D e + 8) * uN Z) +
        D * ((4 * q D e + 2 * K₁ D + 3) * uN Z) +
          (D * (8 * q D e + 6 * K₁ D + 4 * (K₁ D + K₂ D e) + 13) + 2 * (K₁ D + K₂ D e) + 15) *
            uN Z := by ring
  have e2 : D * (angCost (prec e) (bP e) (2 ^ bi) 2 + 5 * K₁ D * uN Z +
      (2 * K₂ D e + 8) * uN Z) = D * angCost (prec e) (bP e) (2 ^ bi) 2 +
        D * ((5 * K₁ D * uN Z) + (2 * K₂ D e + 8) * uN Z) := by ring
  have e3 : D * (4 * uN (Zof ((Qn D e + 1) * (Enum.card (Fin D) * 1 + 1)) Dm)) =
      D * 4 * uN (Zof ((Qn D e + 1) * (Enum.card (Fin D) * 1 + 1)) Dm) := by ring
  omega

omit [NeZero D] in
/-- A phase-residue search of the dense evaluator costs `O(W⁵)` (as in `bitC_cost_le`). -/
theorem angCost_dense (bi : ℕ) :
    angCost (prec e) (bP e) (2 ^ bi) 2 ≤ cAngW 422 20 5 * (Nat.clog 2 D + e + bi + 1) ^ 5 := by
  set W := Nat.clog 2 D + e + bi + 1 with hW
  have hW1 : 1 ≤ W := by omega
  have hZ : Zof (2 * 2 ^ bP e) (2 ^ bi * 2 ^ (prec e * bP e)) ≤ 422 * W ^ 2 := by
    refine (Zof_le' _ _).trans ?_
    have s1 : (2 * 2 ^ bP e).size = bP e + 2 := by
      rw [show 2 * 2 ^ bP e = 2 ^ (bP e + 1) by ring, size_two_pow]
    have s2 : (2 ^ bi * 2 ^ (prec e * bP e)).size = bi + prec e * bP e + 1 := by
      rw [← pow_add, size_two_pow]
    rw [s1, s2]
    have hpb : prec e * bP e ≤ (20 * W) * (5 * W) :=
      Nat.mul_le_mul (by unfold prec; omega) (by unfold bP; omega)
    have hWW : W ≤ W ^ 2 := pow_ge_T hW1 (by norm_num)
    have e2 : (20 * W) * (5 * W) = 100 * W ^ 2 := by ring
    unfold bP at *
    omega
  exact angCost_le_W (A := 422) (cp := 20) (cb := 5) (W := W) hW1 (by unfold prec; omega)
    (by unfold bP; omega) hZ

/-- The constant of the generator. -/
def cGen : ℕ := 21633300 + cAngW 422 20 5

/-- **The uniform construction of the dense oracle** (acceptance test 1): for every supplied vector
`y` with denominators dividing `2^{bi}` and entries of modulus at most `2`, the generator emits one
Boolean circuit (a formula of `NOT`, `AND`, `XOR` gates and constants) that

* computes the oracle bit `Dense.oracle y a` from the binary encoding `inBits a` of **every**
  address `a`,
* reads only the `nIn = 5⌈log₂ D⌉ + 7e + 32` input bits,
* has at most `224 D (⌈log₂ D⌉ + e + 1)` nodes,

and the generation costs at most `cGen · D · W⁵` bit operations, `W = ⌈log₂ D⌉ + e + bi + 1`:
size and generation time `D poly(log D + e + bi)`. -/
theorem generator (y : Fin D → QC) (bi : ℕ) (hy : ∀ x, Bd (2 ^ bi) 2 (y x)) :
    (∀ a, (genC D e y).val.eval (inBits D e a) = oracle D e y a) ∧
      (genC D e y).val.VarsLt (nIn D e) ∧
      (genC D e y).val.size ≤ 224 * D * (Nat.clog 2 D + e + 1) ∧
      (genC D e y).cost ≤ cGen * D * (Nat.clog 2 D + e + bi + 1) ^ 5 := by
  have hD1 : 1 ≤ D := NeZero.one_le
  have hq : q D e = K₁ D + 2 * e + 8 := rfl
  have hk : K₂ D e = 2 * K₁ D + 5 * e + 22 := by unfold K₂ q bP K₁; ring
  have hK1 : K₁ D = Nat.clog 2 D := rfl
  refine ⟨fun a => by rw [genC_val]; exact eval_form y a, by rw [genC_val]; exact varsLt_form _ _,
    ?_, ?_⟩
  · rw [genC_val]
    have h := size_form (ents D e y) (valid D e y)
    have hl : (ents D e y).length = D := by simp [ents]
    rw [hl, hq, hk, hK1] at h
    have e1 : 224 * D * (Nat.clog 2 D + e + 1) = D * (224 * Nat.clog 2 D + 224 * e + 224) := by
      ring
    have a1 : D * (8 * (Nat.clog 2 D + 2 * e + 8) + 6 * Nat.clog 2 D +
        4 * (Nat.clog 2 D + (2 * Nat.clog 2 D + 5 * e + 22)) + 13) ≤
        D * (218 * Nat.clog 2 D + 214 * e + 165) := Nat.mul_le_mul_left _ (by omega)
    have a2 : 2 * (Nat.clog 2 D + (2 * Nat.clog 2 D + 5 * e + 22)) + 15 ≤
        D * (6 * Nat.clog 2 D + 10 * e + 59) := by
      have := Nat.mul_le_mul_right (6 * Nat.clog 2 D + 10 * e + 59) hD1
      omega
    have a3 : D * (218 * Nat.clog 2 D + 214 * e + 165) + D * (6 * Nat.clog 2 D + 10 * e + 59) =
        D * (224 * Nat.clog 2 D + 224 * e + 224) := by ring
    omega
  · obtain ⟨W, hW⟩ : ∃ W, W = Nat.clog 2 D + e + bi + 1 := ⟨_, rfl⟩
    have hW1 : 1 ≤ W := by omega
    have hT : D * (12 * q D e + 17 * K₁ D + 6 * K₂ D e + 37) + 2 * (K₁ D + K₂ D e) + 16 ≤
        325 * (D * W) := by
      rw [hq, hk]
      have a1 : 12 * (K₁ D + 2 * e + 8) + 17 * K₁ D + 6 * (2 * K₁ D + 5 * e + 22) + 37 ≤
          265 * W := by rw [hW, ← hK1]; omega
      have a2 := Nat.mul_le_mul_left D a1
      have a3 : W ≤ D * W := Nat.le_mul_of_pos_left _ hD1
      have a4 : 2 * (K₁ D + (2 * K₁ D + 5 * e + 22)) + 16 ≤ 60 * W := by rw [hW, ← hK1]; omega
      have e1 : D * (265 * W) = 265 * (D * W) := by ring
      linarith
    have hang := angCost_dense (D := D) (e := e) bi
    have hu : uN (Zd D e bi) ≤ 66564 * (Nat.clog 2 D + e + bi + 1) ^ 2 := by
      unfold uN Zd
      calc 4 * (2 * (64 * (Nat.clog 2 D + e + bi + 1)) + 1) ^ 2 ≤
          4 * (129 * (Nat.clog 2 D + e + bi + 1)) ^ 2 := by gcongr; omega
        _ = 66564 * (Nat.clog 2 D + e + bi + 1) ^ 2 := by ring
    rw [← hW] at hang hu ⊢
    have k1 : (D * (12 * q D e + 17 * K₁ D + 6 * K₂ D e + 37) + 2 * (K₁ D + K₂ D e) + 16) *
        uN (Zd D e bi) ≤ 21633300 * (D * W ^ 5) := by
      calc _ ≤ (325 * (D * W)) * (66564 * W ^ 2) := Nat.mul_le_mul hT hu
        _ = 21633300 * (D * W ^ 3) := by ring
        _ ≤ 21633300 * (D * W ^ 5) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by norm_num)))
    obtain ⟨cA, hcA⟩ : ∃ c, c = cAngW 422 20 5 := ⟨_, rfl⟩
    rw [← hcA] at hang
    have k2 : D * angCost (prec e) (bP e) (2 ^ bi) 2 ≤ cA * (D * W ^ 5) :=
      (Nat.mul_le_mul_left D hang).trans (le_of_eq (Nat.mul_left_comm _ _ _))
    have hge : cGen * D * W ^ 5 = cA * (D * W ^ 5) + 21633300 * (D * W ^ 5) := by
      unfold cGen; rw [← hcA]; ring
    refine (genC_cost (e := e) y bi hy).trans ?_
    rw [hge]
    exact Nat.add_le_add k2 k1

/-- **The uniform construction for Corollary D.2**: for a unit vector `v` supplied to
`bIn = ⌈log₂ D⌉ + e + 4` bits per real coordinate, the generator emits a Boolean circuit of at most
`224 D (⌈log₂ D⌉ + e + 1)` nodes on `nIn` input bits that computes the oracle of the rounded vector
on every encoded address, in at most `cGen · D · (2⌈log₂ D⌉ + 2e + 5)⁵` bit operations. -/
theorem generator_round (v : Fin D → ℂ) (hv : ∑ x, ‖v x‖ ^ 2 = 1) :
    (∀ a, (genC D e fun x => roundC (bIn D e) (v x)).val.eval (inBits D e a) =
        oracle D e (fun x => roundC (bIn D e) (v x)) a) ∧
      (genC D e fun x => roundC (bIn D e) (v x)).val.VarsLt (nIn D e) ∧
      (genC D e fun x => roundC (bIn D e) (v x)).val.size ≤ 224 * D * (Nat.clog 2 D + e + 1) ∧
      (genC D e fun x => roundC (bIn D e) (v x)).cost ≤
        cGen * D * (2 * Nat.clog 2 D + 2 * e + 5) ^ 5 := by
  obtain ⟨hbd, -⟩ := round_input D e v hv
  have h := generator (e := e) _ (bIn D e) hbd
  rwa [show Nat.clog 2 D + e + bIn D e + 1 = 2 * Nat.clog 2 D + 2 * e + 5 by unfold bIn; ring]
    at h

end Dense

end LinearQuerySynthesis
